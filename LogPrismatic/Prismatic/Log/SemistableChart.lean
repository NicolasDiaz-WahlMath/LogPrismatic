/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.BreuilKisinExtension
public import LogPrismatic.Prismatic.Log.FramedChart
public import LogPrismatic.Flat.DensePermanence
import LogPrismatic.Flat.ProductOfVariables
import LogPrismatic.Prismatic.Orientable

/-!
# Smooth and semistable charts

Let `𝒪 = W(k)[u] / E(u)` for an Eisenstein polynomial `E`, with uniformizer `π = u`. Let `s` be a nonempty finite subset of a set `J`. The
`p`-completion `R₀` of `W(k)[T_j : j ∈ J] / E(∏ T_j)`, with the product over `j ∈ s`, is the ring `𝒪⟨T_j : j ∈ J⟩ / (∏ T_j - π)` of the standard
semistable formal scheme. If `s` has one element, `R₀` is the ring of an affine space with the log structure of its special fibre.

## Main definitions

* `TauCeti.semistableRing`: the ring `R₀`.

## Main results

* `TauCeti.isFramedChart_semistable`: the `T_j` are a framed chart of `R₀`, and of every étale algebra over `R₀`.
* `TauCeti.isFramedChart_of_isAdicDense`: the same for any description of the completion.

## Tau Ceti

BreuilKisinModules, Layer 4.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem delta_prod_eq_zero {A J : Type*} [CommRing A] [DeltaRing p A] (s : Finset J) {t : J → A} (h : ∀ j, DeltaRing.delta p (t j) = 0) :
    DeltaRing.delta p (∏ j ∈ s, t j) = 0 :=
  Finset.prod_induction _ (fun a ↦ DeltaRing.delta p a = 0) (fun a b ha hb ↦ by simp [DeltaRing.delta_mul, ha, hb]) DeltaRing.delta_one fun j _ ↦ h j

variable {k : Type u} [Field k] [CharP k p] [PerfectRing k p] {J : Type u}

/-- The element `E(∏ T_j)` of `W(k)[T_j : j ∈ J]`. -/
noncomputable def semistableEquation (E : Polynomial (WittVector p k)) (s : Finset J) : MvPolynomial J (WittVector p k) :=
  Polynomial.aeval (∏ j ∈ s, MvPolynomial.X j) E

/-- The algebraic model `W(k)[T_j : j ∈ J] / E(∏ T_j)`. -/
abbrev SemistableModel (E : Polynomial (WittVector p k)) (s : Finset J) : Type u :=
  MvPolynomial J (WittVector p k) ⧸ Ideal.span {semistableEquation E s}

variable {E : Polynomial (WittVector p k)} (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree)
  {s : Finset J} (hs : s.Nonempty)

include hE hE₀ hs in
/-- **Semistable charts are framed charts**, for any description of the `p`-completion of `W(k)[T_j : j ∈ J] / E(∏ T_j)`. -/
theorem isFramedChart_of_isAdicDense {R : CompleteRing.{u} p} (l : SemistableModel E s →+* R.ring)
    (hl : IsAdicDense l (Ideal.span {(p : SemistableModel E s)})) :
    IsFramedChart p fun j ↦ l (Ideal.Quotient.mk _ (.X j)) := by
  let Λ := MvPolynomial J (WittVector p k)
  let u : Λ := ∏ j ∈ s, .X j
  let e : Λ := semistableEquation E s
  have hX (j : J) : DeltaRing.delta p (.X j : Λ) = 0 := DeltaRing.delta_X_mvPolynomial WittVector.isRegular_natCast j
  obtain ⟨D, _, _, S, hS, i, q, -, hq, -, -, hSI, hd⟩ := Prism.exists_breuilKisin_extension hE hE₀ (Λ := Λ)
    (DeltaRing.isDeltaMap_C_mvPolynomial WittVector.isRegular_natCast) (DeltaRing.isRegular_natCast_mvPolynomial WittVector.isRegular_natCast) u
    (delta_prod_eq_zero s hX) (flat_prodVariables hs PUnit.{u + 1})
  have hmap : (Ideal.span {e}).map q = S.ideal := by rw [Ideal.map_span, Set.image_singleton, hSI]; rfl
  have hO : S.IsOrientable :=
    BoundedPrismCat.isOrientable_of_hom (X := .of _ (Prism.isBounded_breuilKisin hE hE₀)) (Y := .of S hS) (BoundedPrismCat.homMk i)
      (Prism.isOrientable_breuilKisin hE hE₀)
  have h1 := S.isFramedChart hS (k := k) (E := Λ) hO (fun j ↦ q (.X j)) (fun j ↦ by rw [← hq.map_delta, hX, map_zero]) q (fun _ ↦ rfl) _
    (by rw [Prism.map_eisensteinIdeal, Prism.adicIdeal, hSI]) hd
  let l' : Λ ⧸ Ideal.span {e} →+* D ⧸ S.ideal := Ideal.quotientMap S.ideal q (Ideal.map_le_iff_le_comap.mp hmap.le)
  have hl' : IsAdicDense l' (Ideal.span {(p : Λ ⧸ Ideal.span {e})}) := by
    refine hd.quotientMap hmap (fun n ↦ ⟨n, ?_⟩) _
    rw [Ideal.map_pow, Prism.map_eisensteinIdeal]
    refine Ideal.pow_right_mono (sup_le le_rfl ?_) n
    have h : Ideal.Quotient.mk (Ideal.span {e}) (Polynomial.aeval u E) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self e)
    rw [h, Ideal.span_singleton_le_iff_mem]
    exact zero_mem _
  let R₁ : CompleteRing.{u} p := ⟨.of (D ⧸ S.ideal), SpfCat.isAdicComplete_quotientRing (.of S hS)⟩
  have : IsAdicComplete ((Ideal.span {(p : Λ ⧸ Ideal.span {e})}).map l') (D ⧸ S.ideal) := (CompleteRing.map_span_natCast l' p).symm ▸ R₁.isAdicComplete
  have : IsAdicComplete ((Ideal.span {(p : Λ ⧸ Ideal.span {e})}).map l) R.ring := (CompleteRing.map_span_natCast l p).symm ▸ R.isAdicComplete
  obtain ⟨g, hg⟩ := hl'.exists_ringEquiv hl
  let f : R₁ ⟶ R := CommRingCat.ofHom g.toRingHom
  have : IsIso f := CompleteRing.isIso_of_bijective f g.bijective
  have h2 := IsFramedChart.of_isEtale h1 (CompleteRing.isEtale_of_isIso f)
  refine (congrArg (IsFramedChart p) (funext fun j ↦ ?_)).mpr h2
  exact (RingHom.congr_fun hg (Ideal.Quotient.mk _ (.X j))).symm

variable (E s) in
/-- **The ring of the standard semistable formal scheme**: the `p`-completion of `W(k)[T_j : j ∈ J] / E(∏ T_j)`, with the product over `s`. -/
noncomputable def semistableRing : CompleteRing.{u} p where
  ring := .of (AdicCompletion (Ideal.span {(p : SemistableModel E s)}) (SemistableModel E s))
  isAdicComplete := (congrArg (IsAdicComplete · _) (CompleteRing.map_span_natCast (algebraMap (SemistableModel E s) _) p)).mp
    (isAdicComplete_map_adicCompletion (Submodule.fg_span_singleton _))

variable (E s) in
/-- The map from the algebraic model to its completion. -/
noncomputable def semistableHom : SemistableModel E s →+* (semistableRing E s).ring :=
  algebraMap (SemistableModel E s) (AdicCompletion (Ideal.span {(p : SemistableModel E s)}) (SemistableModel E s))

omit [CharP k p] [PerfectRing k p] in
theorem isAdicDense_semistableHom : IsAdicDense (semistableHom E s) (Ideal.span {(p : SemistableModel E s)}) :=
  isAdicDense_adicCompletion (Submodule.fg_span_singleton _)

variable (E s) in
/-- The coordinates `T_j` of the standard semistable formal scheme. -/
noncomputable def semistableCoord (j : J) : (semistableRing E s).ring := semistableHom E s (Ideal.Quotient.mk _ (.X j))

include hE hE₀ hs in
/-- **The ring of the standard semistable formal scheme has a framed chart.** -/
theorem isFramedChart_semistableRing : IsFramedChart p (semistableCoord E s) :=
  isFramedChart_of_isAdicDense hE hE₀ hs _ isAdicDense_semistableHom

include hE hE₀ hs in
/-- **Semistable charts are framed charts** (`proofs.md`, 7.9, item 2): every étale algebra over the ring of the standard semistable formal
scheme has a framed chart, given by the images of the coordinates. -/
theorem isFramedChart_semistable {R : CompleteRing.{u} p} {f : semistableRing E s ⟶ R} (hf : CompleteRing.isEtale p f) :
    IsFramedChart p fun j ↦ ((CompleteRing.toRing p).map f).hom (semistableCoord E s j) :=
  (isFramedChart_semistableRing hE hE₀ hs).of_isEtale hf

end TauCeti
