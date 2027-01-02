/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.Logification
public import Mathlib.Data.Finsupp.Order
public import Mathlib.GroupTheory.Finiteness
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Saturated monoids

A commutative monoid `M` is saturated if it is integral, that is, cancellative, and contains every element `g` of its group completion with `g ^ n ∈ M` for
some `n ≥ 1`. We state the second condition without the group completion: if `y ^ n` divides `x ^ n`, then `y` divides `x`.

## Main definitions

* `IsSaturatedMonoid M`, and `IsFsMonoid M`: finitely generated and saturated monoids.

## Main results

* `Logification.isSaturatedMonoid`: the log ring associated with a saturated prelog ring is saturated.
* `isFsMonoid_coord`: the monoid `ℕ ^ J` is finitely generated and saturated.
* `IsSaturatedMonoid.of_bijective`: saturation is invariant under isomorphisms.

## Tau Ceti

Roadmap CrystallineCohomology, CR.5:log-algebra.1, together with `LogPrismatic.Log.Logification`.

## References

* K. Kato, *Logarithmic structures of Fontaine–Illusie*, §2.
-/

@[expose] public section

namespace TauCeti

variable {M N A : Type*} [CommMonoid M] [CommMonoid N] [CommRing A]

variable (M) in
/-- **Saturated monoids** (`proofs.md`, 11.14). -/
structure IsSaturatedMonoid : Prop where
  isCancelMul : IsCancelMul M
  dvd_of_pow_dvd_pow {n : ℕ} (hn : n ≠ 0) {x y : M} (h : y ^ n ∣ x ^ n) : y ∣ x

variable (M) in
/-- **Finitely generated saturated monoids**, called fs in the literature. -/
structure IsFsMonoid : Prop where
  fg : Monoid.FG M
  isSaturatedMonoid : IsSaturatedMonoid M

theorem IsSaturatedMonoid.of_bijective (h : IsSaturatedMonoid N) {f : M →* N} (hf : Function.Bijective f) : IsSaturatedMonoid M where
  isCancelMul := have := h.isCancelMul; hf.1.isCancelMul f (map_mul f)
  dvd_of_pow_dvd_pow {n} hn {x y} hxy := by
    obtain ⟨z, hz⟩ := h.dvd_of_pow_dvd_pow hn (x := f x) (y := f y) (by simpa only [map_pow] using map_dvd f hxy)
    obtain ⟨z, rfl⟩ := hf.2 z
    exact ⟨z, hf.1 (hz.trans (map_mul f y z).symm)⟩

/-- The monoid `ℕ ^ J` for a finite set `J` is finitely generated and saturated. -/
theorem isFsMonoid_coord (J : Type*) [Finite J] : IsFsMonoid (Multiplicative (J →₀ ℕ)) where
  fg := have : AddMonoid.FG (J →₀ ℕ) := Module.Finite.iff_addMonoid_fg.mp inferInstance; inferInstance
  isSaturatedMonoid :=
    { isCancelMul := inferInstance
      dvd_of_pow_dvd_pow {n} hn {x y} h := by
        obtain ⟨z, hz⟩ := h
        have h1 : y.toAdd ≤ x.toAdd := fun j ↦ by
          have h2 : n * x.toAdd j = n * y.toAdd j + z.toAdd j := DFunLike.congr_fun (congrArg Multiplicative.toAdd hz) j
          exact Nat.le_of_mul_le_mul_left (h2 ▸ Nat.le_add_right _ _) (Nat.pos_of_ne_zero hn)
        exact ⟨.ofAdd (x.toAdd - y.toAdd), congrArg Multiplicative.ofAdd (add_tsub_cancel_of_le h1).symm⟩ }

namespace Logification

variable {α : M →* A}

/-- **The log ring associated with a saturated prelog ring is saturated.** -/
theorem isSaturatedMonoid (h : IsSaturatedMonoid M) : IsSaturatedMonoid (Logification α) where
  isCancelMul := have := h.isCancelMul; isCancelMul
  dvd_of_pow_dvd_pow {n} hn {x y} hxy := by
    obtain ⟨m, u, rfl⟩ := exists_eq x
    obtain ⟨m', u', rfl⟩ := exists_eq y
    obtain ⟨z, hz⟩ := hxy
    obtain ⟨k, v, rfl⟩ := exists_eq z
    have h1 : of α (m ^ n) * unit α (u ^ n) = of α (m' ^ n * k) * unit α (u' ^ n * v) := by
      simpa only [map_mul, map_pow, mul_pow, mul_mul_mul_comm] using hz
    obtain ⟨s, t, h2, -⟩ := of_mul_unit_eq_iff.mp h1
    obtain ⟨r, hr⟩ : m' ∣ m * s := h.dvd_of_pow_dvd_pow hn ⟨k * t * s ^ (n - 1), by
      rw [mul_pow, ← mul_pow_sub_one hn (s : M), ← mul_assoc, h2, mul_assoc, mul_assoc, mul_assoc]⟩
    refine ⟨of α r * unit α (u * u'⁻¹ * (unitPartHom α s)⁻¹), ?_⟩
    have h3 : of α m * of α s = of α m' * of α r := by rw [← map_mul, ← map_mul, hr]
    rw [of_eq_unit] at h3
    have h4 : of α m = of α m' * of α r * unit α (unitPartHom α s)⁻¹ := by
      rw [← h3, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    have h5 : (unitPartHom α s)⁻¹ * u = u' * (u * u'⁻¹ * (unitPartHom α s)⁻¹) := by
      rw [mul_comm u u'⁻¹, mul_assoc, mul_inv_cancel_left, mul_comm]
    rw [h4, mul_assoc, ← map_mul (unit α), h5, map_mul (unit α), mul_mul_mul_comm]

end Logification

end TauCeti
