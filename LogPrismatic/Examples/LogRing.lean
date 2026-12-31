/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.Chart
public import LogPrismatic.Log.Strict
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Tests for log rings

Each test fails if a definition is wrong, see `proofs.md`, section 3 (1), (2) and (5).
-/

namespace TauCeti

open Logification

/-! ### Log rings: both halves of the definition are needed -/

/-- The monoid `{1}` over `ℤ_p` is not a log ring: the unit `-1` is missing. -/
example (p : ℕ) [Fact p.Prime] : ¬IsLogRing (1 : Unit →* ℤ_[p]) := fun h ↦ by
  obtain ⟨_, h1, -⟩ := isLogRing_iff_existsUnique.mp h (-1)
  have h1' : (1 : ℤ_[p]) = -1 := by simpa using h1
  have h2 : (2 : ℤ_[p]) = 0 := by linear_combination h1'
  exact two_ne_zero h2

/-- The monoid `ℕ × Aˣ` with `(n, u) ↦ u` is not a log ring: `(0, 1)` and `(1, 1)` both lie over `1`. -/
example {A : Type*} [CommRing A] :
    ¬IsLogRing ((Units.coeHom A).comp (.snd (Multiplicative ℕ) Aˣ)) := fun h ↦ by
  have h1 := h.eq_of_apply_eq (x := (1, 1)) (y := (.ofAdd 1, 1)) rfl (by simp)
  exact absurd (congrArg (fun x ↦ x.1.toAdd) h1) (by simp)

/-! ### The associated log ring -/

/-- For `ℕ → ℤ_p` with `1 ↦ p`, the generator is not a unit of the associated log ring. -/
example (p : ℕ) [Fact p.Prime] : ¬IsUnit (of (coordChart fun _ : Unit ↦ (p : ℤ_[p])) (coord ())) := fun h ↦ by
  have h1 := h.map (toRing _)
  rw [toRing_of, coordChart_coord] at h1
  exact PadicInt.prime_p.not_isUnit h1

/-- For `ℕ → ℤ_p` with `1 ↦ 1 + p`, the associated log ring is `ℤ_pˣ`. -/
example (p : ℕ) [Fact p.Prime] : Function.Bijective (unit (coordChart fun _ : Unit ↦ (1 + p : ℤ_[p]))) := by
  have h : IsUnit (1 + p : ℤ_[p]) := by
    have h1 := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(p : ℤ_[p]))
      (by simpa using PadicInt.prime_p.not_isUnit)
    simpa using h1
  refine bijective_unit_iff.mpr fun m ↦ ?_
  have h2 : coordChart (fun _ : Unit ↦ (1 + p : ℤ_[p])) =
      (Units.coeHom _).comp (coordChart fun _ ↦ h.unit) := coordChart_hom_ext fun _ ↦ by simp
  rw [h2]
  exact (coordChart (fun _ ↦ h.unit) m).isUnit

/-- The structure map of an associated log ring need not be injective: for the chart `1 ↦ 0`, the elements `1` and `2` of `ℕ`
have the same image `0` and are different. -/
example {A : Type*} [CommRing A] [Nontrivial A] : ¬Function.Injective (toRing (powersHom A 0)) := fun h ↦ by
  have h1 : of (powersHom A 0) (.ofAdd 1) = of (powersHom A 0) (.ofAdd 2) := h (by simp)
  have h2 := (of_mul_unit_eq_iff (u := 1) (v := 1)).mp (congrArg (· * unit _ 1) h1)
  obtain ⟨s, t, h3, -⟩ := h2
  have h4 (s : unitPart (powersHom A 0)) : (s : Multiplicative ℕ).toAdd = 0 := by
    by_contra h5
    exact not_isUnit_zero (M₀ := A) (by simpa [h5] using mem_unitPart.mp s.2)
  have h6 := congrArg Multiplicative.toAdd h3
  rw [toAdd_mul, toAdd_mul, h4, h4] at h6
  simp at h6

/-! ### Strict maps -/

/-- The map `n ↦ 2 n` from the chart `1 ↦ t ^ 2` to the chart `1 ↦ t` is not strict, if `t` is not a unit. -/
example {A : Type*} [CommRing A] {t : A} (ht : ¬IsUnit t) :
    ¬IsStrict (α := powersHom A (t ^ 2)) (β := powersHom A t) (.id A) (powMonoidHom 2)
      (MonoidHom.ext fun n ↦ by simp [← pow_mul]) := fun h ↦ by
  obtain ⟨x, hx⟩ := h.2 (of _ (.ofAdd 1))
  obtain ⟨m, u, rfl⟩ := exists_eq x
  rw [map_mul, map_of, map_unit] at hx
  obtain ⟨s, r, h1, -⟩ := (of_mul_unit_eq_iff (n := .ofAdd 1) (v := 1)).mp (hx.trans (by simp))
  have h2 (s : unitPart (powersHom A t)) : (s : Multiplicative ℕ).toAdd = 0 := by
    by_contra h3
    exact ht ((isUnit_pow_iff h3).mp (by simpa using mem_unitPart.mp s.2))
  have h4 := congrArg Multiplicative.toAdd h1
  rw [toAdd_mul, toAdd_mul, h2, h2, powMonoidHom_apply, toAdd_pow] at h4
  simp only [toAdd_ofAdd, smul_eq_mul] at h4
  omega

/-- If `t` is a unit, the same map is strict, since both associated log rings are `Aˣ`. -/
example {A : Type*} [CommRing A] {t : A} (ht : IsUnit t) :
    IsStrict (α := powersHom A (t ^ 2)) (β := powersHom A t) (.id A) (powMonoidHom 2)
      (MonoidHom.ext fun n ↦ by simp [← pow_mul]) :=
  (isStrict_iff_forall_isUnit fun n ↦ by simpa using (ht.pow 2).pow n.toAdd).mpr fun n ↦ by simpa using ht.pow n.toAdd

end TauCeti
