/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.SemistableFormalScheme
import LogPrismatic.Examples.StrictSite

/-!
# Tests for framed charts and semistable formal schemes

These are tests for the definitions of `proofs.md`, 7.9, 9.12 and 11.15.
-/

@[expose] public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure FormalFunctor SpfCat FormalScheme

attribute [local instance] CompleteRing.topology

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] {J : Type u}

/-! ### The standard semistable ring -/

/-- **The equation of the semistable ring**: the product of the `T j` for `j ∈ s` is a root of `E`. So it is a uniformizer of `W(k)[u] / E(u)`. -/
theorem aeval_prod_semistableCoord (E : Polynomial (WittVector p k)) (s : Finset J) :
    E.eval₂ ((semistableHom E s).comp ((Ideal.Quotient.mk _).comp MvPolynomial.C)) (∏ j ∈ s, semistableCoord E s j) = 0 := by
  have h : (semistableHom E s).comp (Ideal.Quotient.mk _) (Polynomial.aeval (∏ j ∈ s, MvPolynomial.X j) E) = 0 :=
    (congrArg (semistableHom E s) (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (semistableEquation E s)))).trans (map_zero _)
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_prod] at h
  exact h

/-- For `E = u - p` this is the equation `∏ T j = p` of a semistable scheme over `W(k)`. -/
example (s : Finset J) : ∏ j ∈ s, semistableCoord (Polynomial.X - Polynomial.C (p : WittVector p k)) s j = p := by
  have h := aeval_prod_semistableCoord (Polynomial.X - Polynomial.C (p : WittVector p k)) s
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, map_natCast, sub_eq_zero] at h
  exact h

/-- The polynomial `u - p` is an Eisenstein polynomial of positive degree. -/
example [CharP k p] [PerfectRing k p] : (Polynomial.X - Polynomial.C (p : WittVector p k)).IsEisensteinAt (Ideal.span {(p : WittVector p k)}) ∧
    0 < (Polynomial.X - Polynomial.C (p : WittVector p k)).natDegree := by
  have hp : Irreducible (p : WittVector p k) := WittVector.irreducible p
  refine ⟨⟨?_, fun {n} hn ↦ ?_, ?_⟩, by rw [Polynomial.natDegree_X_sub_C]; exact one_pos⟩
  · rw [Polynomial.leadingCoeff_X_sub_C, Ideal.mem_span_singleton]
    exact fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h)
  · rw [Polynomial.natDegree_X_sub_C, Nat.lt_one_iff] at hn
    subst hn
    simp
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub, neg_mem_iff, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact fun h ↦ hp.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hp.ne_zero).mp (by rwa [mul_one, ← sq])))

/-- **The ring of the standard semistable formal scheme is not zero**: it has the point `T j = 0` over `k`. -/
theorem nontrivial_semistableRing {E : Polynomial (WittVector p k)} [CharP k p] (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)}))
    (hE₀ : 0 < E.natDegree) {s : Finset J} (hs : s.Nonempty) : Nontrivial (semistableRing E s).ring := by
  let f : MvPolynomial J (WittVector p k) →+* k := MvPolynomial.eval₂Hom WittVector.constantCoeff fun _ ↦ 0
  have h1 : f (semistableEquation E s) = 0 := by
    obtain ⟨j, hj⟩ := hs
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (hE.mem hE₀)
    rw [semistableEquation, Polynomial.aeval_def, Polynomial.hom_eval₂, map_prod, Finset.prod_eq_zero hj (by simp [f]), Polynomial.eval₂_at_zero, ha, map_mul,
      map_natCast, CharP.cast_eq_zero, zero_mul]
  let g : SemistableModel E s →+* k := Ideal.Quotient.lift _ f fun x hx ↦ by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, h1, zero_mul]
  refine not_subsingleton_iff_nontrivial.mp fun h ↦ one_ne_zero (α := k) ?_
  have h2 : (1 : SemistableModel E s) ∈ Ideal.span {(p : SemistableModel E s)} := by
    have h3 := (isAdicDense_semistableHom (E := E) (s := s)).comap_map_le 1
    have h4 : semistableHom E s 1 = 0 := Subsingleton.elim _ _
    rw [pow_one] at h3
    exact h3 (Ideal.mem_comap.mpr (by rw [h4]; exact zero_mem _))
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp h2
  rw [← map_one g, ha, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]

/-! ### Semistable log structures -/

/-- Every étale algebra over the ring of the standard semistable formal scheme has a log structure with a semistable chart. -/
theorem exists_hasSemistableChart [Finite J] {E : Polynomial (WittVector p k)} {s : Finset J} (hs : s.Nonempty) {R : CompleteRing.{u} p}
    {f : semistableRing E s ⟶ R} (hf : CompleteRing.isEtale p f) :
    ∃ 𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R), HasSemistableChart E 𝓛 := by
  obtain ⟨𝓛, h⟩ := exists_hasCoordChart fun j ↦ ((CompleteRing.toRing p).map f).hom (semistableCoord E s j)
  exact ⟨𝓛, J, inferInstance, s, hs, f, hf, h⟩

/-- **The formal scheme `Spf R` of an étale algebra over the standard semistable ring is semistable**, for the log structure of the coordinates. -/
theorem exists_isSemistable_spf [Finite J] {E : Polynomial (WittVector p k)} {s : Finset J} (hs : s.Nonempty) {R : CompleteRing.{u} p}
    {f : semistableRing E s ⟶ R} (hf : CompleteRing.isEtale p f) : ∃ M : EtaleLog p R.spf, IsSemistable E M := by
  obtain ⟨L, hL⟩ := exists_hasSemistableChart hs hf
  obtain ⟨𝓛, r, hr⟩ := LogPrismOverFunctor.exists_isInverseImage_of_bijective (bijective_ofPoint_spf R) L
  have hv : IsEtalePoint p R.spf (𝟙 R.spf) := @isEtalePoint_of_isOpenImmersion _ _ _ _ R (𝟙 R.spf) (by rw [CategoryTheory.Functor.map_id]; infer_instance)
  have h1 := hL.of_isInverseImage (f := 𝟙 R) (CompleteRing.isEtale_of_isIso _) hr
  refine ⟨(toEtaleLog p R.spf).obj 𝓛, fun x ↦ ⟨R, 𝟙 _, hv, ⟨x, rfl⟩, ?_⟩⟩
  exact h1.of_isInverseImage (f := 𝟙 R) (CompleteRing.isEtale_of_isIso _) ((isInverseImage_id (𝓛.isLogStructure _)).postcomp_iso
    ((toEtaleLog p R.spf).obj 𝓛 |>.isLogStructure (etaleObj (𝟙 R.spf) hv)) (EtalePoints.atPointIso 𝓛 _) (EtalePoints.atPointIso_strHom 𝓛 _))

end TauCeti
