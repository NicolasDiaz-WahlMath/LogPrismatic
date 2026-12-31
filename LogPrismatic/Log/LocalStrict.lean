/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.Strict

/-!
# Strictness modulo an ideal in the radical

Let `f : M → N` be a homomorphism over a ring `A` and `A → B` a surjective ring map whose kernel lies in the Jacobson radical. If `N` is
integral and `f` induces an isomorphism of the associated log rings over `B`, then it does so over `A`. So strictness over `A / I` can be
tested over `A / ((p) + I)`, if `p` lies in the radical.

## Main results

* `Logification.exists_eq_mul_unit_of_map_eq`: elements of a log ring with the same image over `B` differ by a unit with image `1`.
* `Logification.bijective_map_of_surjective`: the statement above.

## Tau Ceti

Roadmap CrystallineCohomology, CR.5:log-algebra.1. This file is about rings and monoids only.
-/

@[expose] public section

namespace TauCeti

namespace Logification

variable {A B M N : Type*} [CommRing A] [CommRing B] [CommMonoid M] [CommMonoid N] {α : M →* A} {β : N →* A} {q : A →+* B}

/-- Elements of an associated log ring with the same image over `B` differ by a unit of `A` with image `1`. -/
theorem exists_eq_mul_unit_of_map_eq (hq : ∀ a, IsUnit (q a) → IsUnit a) {x y : Logification α}
    (h : map (β := (q : A →* B).comp α) q (.id M) rfl x = map (β := (q : A →* B).comp α) q (.id M) rfl y) :
    ∃ v : Aˣ, q v = 1 ∧ y = x * unit α v := by
  obtain ⟨m, u, rfl⟩ := exists_eq x
  obtain ⟨n, v, rfl⟩ := exists_eq y
  rw [map_mul, map_mul, map_of, map_of, map_unit, map_unit] at h
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩, h1, h2⟩ := of_mul_unit_eq_iff.mp h
  have hs' : IsUnit (α s) := hq _ (mem_unitPart (α := (q : A →* B).comp α).mp hs)
  have ht' : IsUnit (α t) := hq _ (mem_unitPart (α := (q : A →* B).comp α).mp ht)
  have h3 : q u * q (α t) = q v * q (α s) := by
    have h3 := congrArg Units.val h2
    rwa [Units.val_mul, Units.val_mul, coe_unitPartHom, coe_unitPartHom] at h3
  refine ⟨v * hs'.unit * (u * ht'.unit)⁻¹, ?_, ?_⟩
  · have h4 : Units.map (q : A →* B) (v * hs'.unit) = Units.map (q : A →* B) (u * ht'.unit) :=
      Units.ext (by simpa using h3.symm)
    have h5 : Units.map (q : A →* B) (v * hs'.unit * (u * ht'.unit)⁻¹) = 1 := by rw [map_mul, map_inv, h4, mul_inv_cancel]
    exact congrArg Units.val h5
  · rw [mul_assoc, ← map_mul]
    refine of_mul_unit_eq_iff.mpr ⟨⟨t, mem_unitPart.mpr ht'⟩, ⟨s, mem_unitPart.mpr hs'⟩, h1.symm, ?_⟩
    have h4 : unitPartHom α ⟨s, mem_unitPart.mpr hs'⟩ = hs'.unit := Units.ext (coe_unitPartHom _ _)
    have h5 : unitPartHom α ⟨t, mem_unitPart.mpr ht'⟩ = ht'.unit := Units.ext (coe_unitPartHom _ _)
    rw [h4, h5, mul_right_comm u, mul_comm (u * _), inv_mul_cancel_right]

/-- **Strictness can be tested modulo an ideal in the radical.** -/
theorem bijective_map_of_surjective [IsCancelMul N] (hq : Function.Surjective q) (hq' : ∀ a, IsUnit (q a) → IsUnit a) {f : M →* N}
    (w : β.comp f = (MonoidHom.id A).comp α) (w' : ((q : A →* B).comp β).comp f = (MonoidHom.id B).comp ((q : A →* B).comp α))
    (H : Function.Bijective (map (.id B) f w')) : Function.Bijective (map (.id A) f w) := by
  let r : Logification α →* Logification ((q : A →* B).comp α) := map q (.id M) rfl
  let r' : Logification β →* Logification ((q : A →* B).comp β) := map q (.id N) rfl
  have h1 (x : Logification α) : r' (map (.id A) f w x) = map (.id B) f w' (r x) := by
    obtain ⟨m, u, rfl⟩ := exists_eq x
    simp [r, r', map_of, map_unit]
  have hr : Function.Surjective r := fun x ↦ by
    obtain ⟨m, u, rfl⟩ := exists_eq x
    obtain ⟨a, ha⟩ := hq u
    refine ⟨of α m * unit α (hq' a (ha ▸ u.isUnit)).unit, ?_⟩
    rw [map_mul, map_of, map_unit]
    exact congrArg (of _ m * unit _ ·) (Units.ext ha)
  refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨v, -, rfl⟩ := exists_eq_mul_unit_of_map_eq hq' (x := x) (y := y) (H.1 (by rw [← h1, ← h1, h]))
    have := isCancelMul (α := β)
    rw [map_mul, map_unit, left_eq_mul] at h
    have h2 := congrArg (toRing β) h
    rw [toRing_unit, map_one] at h2
    have h3 : v = 1 := Units.ext h2
    rw [h3, map_one, mul_one]
  · obtain ⟨x, hx⟩ := H.2 (r' y)
    obtain ⟨x, rfl⟩ := hr x
    obtain ⟨v, -, rfl⟩ := exists_eq_mul_unit_of_map_eq hq' (x := map (.id A) f w x) (y := y) ((h1 x).trans hx)
    exact ⟨x * unit α v, by rw [map_mul, map_unit]; rfl⟩

end Logification

end TauCeti
