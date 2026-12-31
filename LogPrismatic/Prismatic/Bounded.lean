/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Flat.Adic
public import LogPrismatic.Prismatic.NoTorsion
public import TauCeti.RingTheory.Prismatic.Flat.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Bounded prisms

This file contains `proofs.md`, 5.2. By 5.1 a map of bounded prisms is flat, or faithfully
flat, if and only if all its reductions `A / K ^ n → B / K ^ n B` are, where `K = (p) + I`. This is the form in which flatness
is used in the rest of the theory.

## Main definitions

* `TauCeti.Prism.adicIdeal P`: the ideal `(p) + I`.
* `TauCeti.Prism.Hom.reduction f n`: the map `A / K ^ n → B / K ^ n B`.

## Main results

* `TauCeti.Prism.Hom.isFlat_iff_forall_reduction`, `TauCeti.Prism.Hom.isFaithfullyFlat_iff_forall_reduction`.
* `TauCeti.Prism.IsBounded.flatBaseChange`: a completely flat algebra over a bounded prism is a bounded prism.

## Tau Ceti

Roadmap PrismaticCohomology, §0.81 and §1.1.
-/

public section

universe u

open CategoryTheory TauCeti.DerivedDeRham

open scoped TensorProduct

namespace TauCeti

section Quotient

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {L : Ideal A} {L' : Ideal B}

/-- The reduction of an algebra as a tensor product. -/
private noncomputable def quotientTensorEquiv (h : L.map (algebraMap A B) = L') (h' : L ≤ L'.comap (algebraMap A B)) :
    letI := (Ideal.quotientMap L' (algebraMap A B) h').toAlgebra
    ((A ⧸ L) ⊗[A] B) ≃ₗ[A ⧸ L] B ⧸ L' :=
  letI := (Ideal.quotientMap L' (algebraMap A B) h').toAlgebra
  haveI : IsScalarTower A (A ⧸ L) (B ⧸ L') := .of_algebraMap_eq fun _ ↦ rfl
  ((TensorProduct.quotTensorEquivQuotSMul B L).trans
    ((Submodule.quotEquivOfEq _ (L'.restrictScalars A) (by rw [Ideal.smul_top_eq_map, h])).trans
      (Submodule.Quotient.restrictScalarsEquiv A L'))).extendScalarsOfSurjective Ideal.Quotient.mk_surjective

theorem flat_quotientMap_iff (h : L.map (algebraMap A B) = L') (h' : L ≤ L'.comap (algebraMap A B)) :
    (Ideal.quotientMap L' (algebraMap A B) h').Flat ↔ Module.Flat (A ⧸ L) ((A ⧸ L) ⊗[A] B) := by
  let := (Ideal.quotientMap L' (algebraMap A B) h').toAlgebra
  exact (Module.Flat.equiv_iff (quotientTensorEquiv h h')).symm

theorem faithfullyFlat_quotientMap_iff (h : L.map (algebraMap A B) = L') (h' : L ≤ L'.comap (algebraMap A B)) :
    (Ideal.quotientMap L' (algebraMap A B) h').FaithfullyFlat ↔ Module.FaithfullyFlat (A ⧸ L) ((A ⧸ L) ⊗[A] B) := by
  let := (Ideal.quotientMap L' (algebraMap A B) h').toAlgebra
  exact ⟨fun (h1 : Module.FaithfullyFlat (A ⧸ L) (B ⧸ L')) ↦ .of_linearEquiv _ _ (quotientTensorEquiv h h'),
    fun _ ↦ Module.FaithfullyFlat.of_linearEquiv _ _ (quotientTensorEquiv h h').symm⟩

end Quotient

section Torsion

variable {A : Type u} [CommRing A] {M : Type u} [AddCommGroup M] [Module A M]

/-- **The torsion of a completely flat module is as bounded as that of the ring**: if `x ^ c` kills the `x`-power torsion of
`A / I`, then it kills that of `M / I M`. This is `proofs.md`, 5.2. -/
theorem pow_smul_mem_of_isCompletelyFlatModule {x : A} {I : Ideal A} {c : ℕ}
    (hc : ∀ m a, x ^ m * a ∈ I → x ^ c * a ∈ I)
    (hM : IsCompletelyFlatModule A (Ideal.span {x} ⊔ I) (ModuleCat.of A M)) {m : ℕ} {y : M}
    (hy : x ^ m • y ∈ I • (⊤ : Submodule A M)) : x ^ c • y ∈ I • (⊤ : Submodule A M) := by
  let J : Ideal A := Submodule.comap (LinearMap.mulLeft A (x ^ c)) I
  have hJ {a : A} : a ∈ J ↔ x ^ c * a ∈ I := Iff.rfl
  have hIJ : I ≤ J := fun a ha ↦ I.mul_mem_left _ ha
  -- Multiplication by `x` is injective on `A / J`, so it is on `M / J M`.
  have hinj : Function.Injective ((LinearMap.lsmul A (A ⧸ J) x).rTensor M) := by
    refine rTensor_injective_of_isCompletelyFlatModule hM ((injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_) 1
      fun r hr y ↦ ?_
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      have h1 : x * a ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp ha
      refine Ideal.Quotient.eq_zero_iff_mem.mpr (hc (c + 1) a ?_)
      rw [pow_succ, mul_assoc]
      exact h1
    · rw [pow_one] at hr
      obtain ⟨s, hs, i, hi, rfl⟩ := Submodule.mem_sup.mp hr
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hs
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨b • Ideal.Quotient.mk J y, ?_⟩
      have h1 : i • Ideal.Quotient.mk J y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right y (hIJ hi))
      rw [add_smul, h1, add_zero, mul_smul]
      rfl
  have hinj' : ∀ y : M, x • y ∈ J • (⊤ : Submodule A M) → y ∈ J • (⊤ : Submodule A M) := fun y h ↦ by
    let e := TensorProduct.quotTensorEquivQuotSMul M J
    have h1 : (LinearMap.lsmul A (A ⧸ J) x).rTensor M (1 ⊗ₜ y) = 0 := by
      rw [LinearMap.rTensor_tmul, LinearMap.lsmul_apply, TensorProduct.smul_tmul]
      refine e.injective ?_
      rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mpr h
    have h2 := congrArg e (hinj (h1.trans (map_zero _).symm))
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero] at h2
    exact (Submodule.Quotient.mk_eq_zero _).mp h2
  have h1 : y ∈ J • (⊤ : Submodule A M) := by
    have h2 : x ^ m • y ∈ J • (⊤ : Submodule A M) := Submodule.smul_mono_left hIJ hy
    clear hy
    induction m with
    | zero => simpa using h2
    | succ m ih =>
      rw [pow_succ', mul_smul] at h2
      exact ih (hinj' _ h2)
  clear hy
  induction h1 using Submodule.smul_induction_on' with
  | smul a ha z _ => rw [smul_smul]; exact Submodule.smul_mem_smul (hJ.mp ha) trivial
  | add y _ z _ hy hz => rw [smul_add]; exact add_mem hy hz

end Torsion

namespace Prism

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B]

/-- The ideal `(p) + I` of a prism `(A, I)`. -/
abbrev adicIdeal (P : Prism p A) : Ideal A := Ideal.span {(p : A)} ⊔ P.ideal

theorem fg_adicIdeal (P : Prism p A) : P.adicIdeal.FG := (Submodule.fg_span_singleton _).sup P.fg_ideal

/-- **A completely flat algebra over a bounded prism is a bounded prism.** -/
theorem IsBounded.flatBaseChange [Algebra A B] {P : Prism p A} (hP : P.IsBounded)
    (hf : DeltaRing.IsDeltaMap p (algebraMap A B))
    (hB : IsDerivedComplete (Ideal.span {(p : B)} ⊔ P.ideal.map (algebraMap A B)) B)
    (hflat : IsCompletelyFlatModule A P.adicIdeal (ModuleCat.of A B)) :
    (P.flatBaseChange hP hf hB hflat).IsBounded := by
  obtain ⟨c, hc⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.mp hP
  refine isBounded_iff_exists_forall_pow_mul_mem _ |>.mpr ⟨c, fun m y hy ↦ ?_⟩
  have h1 (n : ℕ) : (p : B) ^ n * y = (p : A) ^ n • y := by rw [Algebra.smul_def, map_pow, map_natCast]
  rw [ideal_flatBaseChange, h1, ← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map] at hy ⊢
  exact pow_smul_mem_of_isCompletelyFlatModule hc hflat hy

namespace Hom

variable {P : Prism p A} {Q : Prism p B} (f : Hom P Q)

theorem map_adicIdeal : P.adicIdeal.map f.toRingHom = Q.adicIdeal := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, f.map_ideal_eq]

theorem map_adicIdeal_pow (n : ℕ) : (P.adicIdeal ^ n).map f.toRingHom = Q.adicIdeal ^ n := by
  rw [Ideal.map_pow, f.map_adicIdeal]

/-- The reduction of a map of prisms modulo a power of `(p) + I`. -/
@[expose] def reduction (n : ℕ) : A ⧸ P.adicIdeal ^ n →+* B ⧸ Q.adicIdeal ^ n :=
  Ideal.quotientMap _ f.toRingHom (Ideal.map_le_iff_le_comap.mp (f.map_adicIdeal_pow n).le)

@[simp]
theorem reduction_mk (n : ℕ) (a : A) : f.reduction n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := (rfl)

private theorem isAdicComplete_module (hQ : Q.IsBounded) : IsAdicComplete P.adicIdeal f.module := by
  let := f.toRingHom.toAlgebra
  have h := hQ.isAdicComplete
  have h1 : IsAdicComplete (P.adicIdeal.map (algebraMap A B)) B := (congrArg (IsAdicComplete · B) f.map_adicIdeal).mpr h
  have h2 : IsAdicComplete P.adicIdeal B :=
    { toIsHausdorff := IsHausdorff.map_algebraMap_iff.mp h1.toIsHausdorff
      toIsPrecomplete := IsPrecomplete.map_algebraMap_iff.mp h1.toIsPrecomplete }
  exact h2

theorem isFlat_iff_isAdicallyFlat (hP : P.IsBounded) (hQ : Q.IsBounded) :
    f.IsFlat ↔ IsAdicallyFlat P.adicIdeal f.module :=
  f.isFlat_iff.trans (hP.isCompletelyFlatModule_iff (M := f.module) (f.isAdicComplete_module hQ))

/-- A flat map is faithfully flat if and only if no proper ideal that contains `(p) + I` generates the unit ideal. -/
theorem isFaithfullyFlat_iff_forall_ideal (hP : P.IsBounded) (hQ : Q.IsBounded) :
    f.IsFaithfullyFlat ↔ f.IsFlat ∧ ∀ J : Ideal A, P.adicIdeal ≤ J → J.map f.toRingHom = ⊤ → J = ⊤ := by
  rw [f.isFlat_iff_isAdicallyFlat hP hQ, f.isFaithfullyFlat_iff,
    hP.isCompletelyFaithfullyFlatModule_iff (f.isAdicComplete_module hQ), isAdicallyFaithfullyFlat_iff_forall_ideal]
  refine and_congr_right' (forall_congr' fun J ↦ imp_congr_right fun _ ↦ imp_congr_left ?_)
  let := f.toRingHom.toAlgebra
  have h : J • (⊤ : Submodule A B) = (J.map (algebraMap A B)).restrictScalars A := Ideal.smul_top_eq_map J
  exact (Eq.congr_left h).trans (@Submodule.restrictScalars_eq_top_iff A B B _ _ _ Algebra.toModule Semiring.toModule _ _ _)

/-- **Flatness of a map of bounded prisms** is flatness of its reductions. -/
theorem isFlat_iff_forall_reduction (hP : P.IsBounded) (hQ : Q.IsBounded) :
    f.IsFlat ↔ ∀ n, (f.reduction n).Flat := by
  refine f.isFlat_iff.trans ((hP.isCompletelyFlatModule_iff (f.isAdicComplete_module hQ)).trans (forall_congr' fun n ↦ ?_))
  let := f.toRingHom.toAlgebra
  exact (flat_quotientMap_iff (f.map_adicIdeal_pow n) _).symm

/-- **Faithful flatness of a map of bounded prisms** is faithful flatness of its reductions. -/
theorem isFaithfullyFlat_iff_forall_reduction (hP : P.IsBounded) (hQ : Q.IsBounded) :
    f.IsFaithfullyFlat ↔ ∀ n, (f.reduction n).FaithfullyFlat := by
  refine f.isFaithfullyFlat_iff.trans ((hP.isCompletelyFaithfullyFlatModule_iff (f.isAdicComplete_module hQ)).trans (forall_congr' fun n ↦ ?_))
  let := f.toRingHom.toAlgebra
  exact (faithfullyFlat_quotientMap_iff (f.map_adicIdeal_pow n) _).symm

end Hom

end Prism

end TauCeti
