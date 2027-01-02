/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.RingTheory.DeltaRing.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.DeltaRing.Torsion
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Polynomial rings as `δ`-rings

Let `A` be a `δ`-ring such that `p` is a nonzerodivisor on `A`. The polynomial ring `A[X_j : j ∈ J]` is a `δ`-ring over `A` with `δ X_j = 0`
for all `j`. Its Frobenius sends `X_j` to `X_j ^ p`.

## Main definitions

* `TauCeti.DeltaRing.mvPolynomial`: the `δ`-structure.

## Main results

* `TauCeti.DeltaRing.delta_X_mvPolynomial`, `TauCeti.DeltaRing.isDeltaMap_C_mvPolynomial`: `δ X_j = 0`, and `A` is a `δ`-subring.
* `TauCeti.DeltaRing.isDeltaMap_mvPolynomial`: a ring map to a `p`-torsion-free `δ`-ring is a `δ`-map if it is one on `A` and if `δ` is `0` on
  the images of the variables.

## Tau Ceti

The version for several variables of `TauCeti.DeltaRing.powerSeries`.
-/

public section

open MvPolynomial

namespace TauCeti.DeltaRing

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] {J : Type*}

theorem isRegular_natCast_mvPolynomial {n : ℕ} (hA : IsRegular (n : A)) : IsRegular (n : MvPolynomial J A) := by
  have key : IsLeftRegular (n : MvPolynomial J A) := fun f g h ↦ MvPolynomial.ext _ _ fun m ↦ hA.left ?_
  · exact ⟨key, fun f g h ↦ key (by simpa only [mul_comm] using h)⟩
  have h1 := congrArg (fun x ↦ x.coeff m) h
  simpa only [← map_natCast (C (R := A) (σ := J)), MvPolynomial.coeff_C_mul] using h1

/-- If `σ` is a Frobenius lift on `A`, then `∑ a_m X ^ m ↦ ∑ σ(a_m) X ^ (p m)` is a Frobenius lift on the polynomial ring. -/
theorem IsFrobeniusLift.mvPolynomial {σ : A →+* A} (hσ : IsFrobeniusLift p σ) :
    IsFrobeniusLift p (eval₂Hom (C.comp σ) fun j : J ↦ (X j : MvPolynomial J A) ^ p) := by
  refine isFrobeniusLift_of_closure_eq_top (s := Set.range C ∪ Set.range X) ?_ _ ?_
  · rw [← algebraMap_eq (R := A), ← Algebra.adjoin_eq_ring_closure, adjoin_range_X]
    exact Algebra.top_toSubring
  · rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · rw [eval₂Hom_C, RingHom.comp_apply]
      simpa only [map_natCast, map_sub, map_pow] using map_dvd (C (σ := J)) (hσ.dvd_sub_pow a)
    · simp

variable (p A J) in
/-- **The polynomial ring as a `δ`-ring**, with `δ X_j = 0`. -/
@[instance_reducible]
noncomputable def mvPolynomial [DeltaRing p A] (hA : IsRegular (p : A)) : DeltaRing p (MvPolynomial J A) :=
  ofFrobeniusLift (isRegular_natCast_mvPolynomial hA) _ (isFrobeniusLift_frobenius p A).mvPolynomial

section

variable [DeltaRing p A] (hA : IsRegular (p : A))

theorem frobenius_mvPolynomial :
    letI := mvPolynomial p A J hA
    frobenius p (MvPolynomial J A) = eval₂Hom (C.comp (frobenius p A)) fun j ↦ X j ^ p :=
  frobenius_ofFrobeniusLift _ _ _

theorem delta_X_mvPolynomial (j : J) :
    letI := mvPolynomial p A J hA
    delta p (X j : MvPolynomial J A) = 0 := by
  apply (isRegular_natCast_mvPolynomial (J := J) hA).left
  dsimp only
  rw [mul_zero]
  exact (natCast_mul_delta_ofFrobeniusLift _ _ _ _).trans (by simp)

theorem isDeltaMap_C_mvPolynomial :
    letI := mvPolynomial p A J hA
    IsDeltaMap p (C : A →+* MvPolynomial J A) := by
  let := mvPolynomial p A J hA
  rw [isDeltaMap_iff_comp_frobenius (isRegular_natCast_mvPolynomial hA), frobenius_mvPolynomial]
  exact RingHom.ext fun a ↦ by simp

/-- Maps of `δ`-rings out of a polynomial ring. -/
theorem isDeltaMap_mvPolynomial {B : Type*} [CommRing B] [DeltaRing p B] (hB : IsRegular (p : B)) {f : MvPolynomial J A →+* B}
    (hf : IsDeltaMap p (f.comp C)) (hX : ∀ j, delta p (f (X j)) = 0) :
    letI := mvPolynomial p A J hA
    IsDeltaMap p f := by
  let := mvPolynomial p A J hA
  rw [isDeltaMap_iff_comp_frobenius hB, frobenius_mvPolynomial]
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun j ↦ ?_
  · simpa using hf.map_frobenius a
  · simp [frobenius_apply, hX]

end

end TauCeti.DeltaRing
