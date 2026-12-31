/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.Flat
public import TauCeti.RingTheory.DeltaRing.PadicInt

/-!
# Tests for prelog prisms

Each test fails if a definition is wrong, see `proofs.md`, section 3 (3) and (4).
-/

namespace TauCeti

open DeltaRing Logification

variable {p : ℕ} [Fact p.Prime]

/-! ### The monoid `R(A)` -/

/-- The chart `1 ↦ p` over `ℤ_p` has no `δ_log`, since `p ^ p` does not divide `δ p = 1 - p ^ (p - 1)`. -/
theorem isEmpty_deltaLogStructure_powersHom : IsEmpty (DeltaLogStructure p (powersHom ℤ_[p] p)) := ⟨fun D ↦ by
  have h := D.pow_mul_deltaLog (.ofAdd 1)
  have h1 : powersHom ℤ_[p] p (.ofAdd 1) = p := by simp
  rw [h1, delta_natCast_self] at h
  have hp := (Fact.out : p.Prime).two_le
  refine PadicInt.prime_p.not_isUnit (isUnit_of_dvd_one (α := ℤ_[p]) ?_)
  have h2 : (p : ℤ_[p]) ∣ p ^ p := dvd_pow_self _ (by omega)
  have h3 : (p : ℤ_[p]) ∣ p ^ (p - 1) := dvd_pow_self _ (by omega)
  have h4 : (1 : ℤ_[p]) = p ^ p * D.deltaLog (.ofAdd 1) + p ^ (p - 1) := by linear_combination -h
  exact h4 ▸ dvd_add (h2.mul_right _) h3⟩

/-- So no element of `R(ℤ_p)` lies over `p`. -/
example (x : LogPair p ℤ_[p]) : x.fst ≠ p := fun h ↦ by
  refine isEmpty_deltaLogStructure_powersHom.false (.ofLogPair (powersHom _ x) (MonoidHom.ext_mnat ?_))
  simp [h]

/-! ### `δ_log` on the associated log ring -/

/-- For the zero chart `1 ↦ 0`, the value of `δ_log` on `(n, u)` is the one on `u`. -/
example {A : Type*} [CommRing A] [DeltaRing p A] (P : Prism p A) (n : Multiplicative ℕ) (u : Aˣ) :
    (PrelogPrism.zeroChart P).logify.deltaLog (of _ n * unit _ u) = delta p (u : A) * ((u⁻¹ : Aˣ) : A) ^ p := by
  rw [PrelogPrism.toDeltaLogStructure_logify, DeltaLogStructure.deltaLog_logification, PrelogPrism.deltaLog_zeroChart]
  simp

/-- `δ_log` does not vanish on units: over `ℤ_p` it is not zero at `1 + p`. -/
example (u : ℤ_[p]ˣ) (hu : (u : ℤ_[p]) = (1 + p : ℕ)) : (DeltaLogStructure.units p ℤ_[p]).deltaLog u ≠ 0 := fun h ↦ by
  have h1 := (DeltaLogStructure.units p ℤ_[p]).pow_mul_deltaLog u
  have hp := (Fact.out : p.Prime).two_le
  have h2 := frobenius_apply (p := p) (u : ℤ_[p])
  rw [h, mul_zero, Units.coeHom_apply] at h1
  rw [← h1, mul_zero, add_zero, hu, map_natCast] at h2
  have h3 : 1 + p = (1 + p) ^ p := by exact_mod_cast h2
  have h4 : (1 + p) ^ 1 < (1 + p) ^ p := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [pow_one] at h4
  omega

/-! ### Trivial log structures -/

/-- There is no map from the zero chart to a trivial log structure, also if there is a map of prisms. So the functor to prisms
is not full. -/
example {A B : Type*} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B] [Nontrivial B] (P : Prism p A)
    (Q : Prism p B) : IsEmpty (PrelogPrism.Hom (PrelogPrism.zeroChart P) (PrelogPrism.units Q)) := ⟨fun f ↦ by
  have h := f.apply_monoidHom (.ofAdd 1)
  have h1 : powersHom A 0 (.ofAdd 1) = 0 := by simp
  exact (f.monoidHom (.ofAdd 1)).ne_zero (h.trans ((congrArg f.ringHom h1).trans (map_zero _)))⟩

/-- In the other direction there is one, for the associated log ring. -/
example (X : PrismCat p) : Nonempty (PrelogPrismCat.trivObj X ⟶ .of (PrelogPrism.zeroChart X.prism).logify) :=
  ⟨PrelogPrismCat.homOfUnits (isLogRing_toRing _)
    { toRingHom := .id X
      isDeltaMap := isDeltaMap_id p X
      map_ideal_le := (Ideal.map_id _).trans_le
        (congrArg (fun Q ↦ Q.ideal) (PrelogPrism.toPrism_zeroChart X.prism)).ge }⟩

/-! ### Pushforward -/

/-- The map to the pushforward is the identity on the monoid, so `δ_log` is the image of `δ_log`. -/
example {A B M : Type*} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B] [CommMonoid M] {α : M →* A}
    (P : PrelogPrism p α) {Q : Prism p B} (f : Prism.Hom P.toPrism Q) (m : M) :
    (P.pushforward f).deltaLog m = f.toRingHom (P.deltaLog m) := by simp

end TauCeti
