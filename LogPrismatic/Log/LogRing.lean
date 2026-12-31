/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Tactic.Ring

/-!
# Log rings

A prelog ring is a commutative ring `A` with a homomorphism `α : M →* A` from a commutative monoid to its multiplicative
monoid. It is a *log ring* if `α` restricts to a bijection from `α ⁻¹ (Aˣ)` to `Aˣ`. This is `proofs.md`, 1.1.

## Main definitions

* `TauCeti.IsLogRing α`: the prelog ring `α` is a log ring.
* `TauCeti.IsLogRing.unitsHom`: the inclusion `Aˣ →* M` of the units into the monoid of a log ring.

## Main results

* `TauCeti.isLogRing_iff_existsUnique`: the definition above agrees with the one in terms of `Mˣ`.
* `TauCeti.IsLogRing.eq_of_apply_eq`: elements with the same image are equal, if the image is a unit.
* `TauCeti.isLogRing_units`: the trivial log structure `Aˣ → A` is a log ring.

## Tau Ceti

Roadmap CrystallineCohomology, CR.5:log-algebra.1. The field `bijective_units` is the hypothesis of
`TauCeti.DeltaLogStructure.monoidFrobenius`.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037, §2.
-/

@[expose] public section

namespace TauCeti

variable {A M N : Type*} [CommRing A] [CommMonoid M] [CommMonoid N]

/-- A prelog ring `α : M →* A` is a **log ring** if the elements of `M` with invertible image are the units of `M`, and
these are identified with the units of `A`. -/
structure IsLogRing (α : M →* A) : Prop where
  isUnit_of_apply {m : M} : IsUnit (α m) → IsUnit m
  bijective_units : Function.Bijective (Units.map α)

namespace IsLogRing

variable {α : M →* A} (h : IsLogRing α)
include h

/-- In a log ring, two elements with the same image are equal, if this image is a unit. -/
theorem eq_of_apply_eq {x y : M} (hxy : α x = α y) (hx : IsUnit (α x)) : x = y :=
  congrArg Units.val (h.bijective_units.1 (a₁ := (h.isUnit_of_apply hx).unit)
    (a₂ := (h.isUnit_of_apply (hxy ▸ hx)).unit) (Units.ext hxy))

/-- The inclusion of the units of `A` into the monoid of a log ring. -/
noncomputable def unitsHom : Aˣ →* M :=
  (Units.coeHom M).comp (MulEquiv.ofBijective _ h.bijective_units).symm.toMonoidHom

@[simp]
theorem apply_unitsHom (u : Aˣ) : α (h.unitsHom u) = u :=
  congrArg Units.val ((MulEquiv.ofBijective _ h.bijective_units).apply_symm_apply u)

theorem eq_unitsHom {x : M} {u : Aˣ} (hx : α x = u) : x = h.unitsHom u :=
  h.eq_of_apply_eq (by rw [hx, apply_unitsHom]) (hx ▸ u.isUnit)

/-- Two homomorphisms from the same monoid to the monoid of a log ring are equal if they agree after composition with `α`
and all images are units. -/
theorem hom_ext_of_isUnit {f g : N →* M} (hfg : α.comp f = α.comp g) (hf : ∀ n, IsUnit (α (f n))) : f = g :=
  MonoidHom.ext fun n ↦ h.eq_of_apply_eq (DFunLike.congr_fun hfg n) (hf n)

end IsLogRing

/-- A prelog ring is a log ring if and only if `α ⁻¹ (Aˣ) → Aˣ` is bijective. -/
theorem isLogRing_iff_existsUnique {α : M →* A} : IsLogRing α ↔ ∀ u : Aˣ, ∃! m, α m = u := by
  refine ⟨fun h u ↦ ⟨h.unitsHom u, h.apply_unitsHom u, fun m hm ↦ h.eq_unitsHom hm⟩, fun h ↦ ?_⟩
  have h1 {m : M} (hm : IsUnit (α m)) : IsUnit m := by
    obtain ⟨u, hu⟩ := hm
    obtain ⟨n, hn, -⟩ := h u⁻¹
    refine .of_mul_eq_one n ((h 1).unique ?_ (map_one α))
    rw [map_mul, hn, ← hu, Units.mul_inv, Units.val_one]
  refine ⟨h1, fun x y hxy ↦ Units.ext ((h (Units.map α y)).unique (congrArg Units.val hxy) rfl), fun u ↦ ?_⟩
  obtain ⟨m, hm, -⟩ := h u
  exact ⟨(h1 (hm ▸ u.isUnit)).unit, Units.ext hm⟩

/-- **The trivial log structure** `Aˣ → A` is a log ring. -/
theorem isLogRing_units : IsLogRing (Units.coeHom A) :=
  isLogRing_iff_existsUnique.mpr fun u ↦ ⟨u, rfl, fun _ h ↦ Units.ext h⟩

/-- A log ring stays one if its ring is replaced by an isomorphic one. -/
theorem IsLogRing.comp_of_bijective {B : Type*} [CommRing B] {α : M →* A} (h : IsLogRing α) {f : A →* B}
    (hf : Function.Bijective f) : IsLogRing (f.comp α) :=
  isLogRing_iff_existsUnique.mpr fun u ↦ by
    let e := MulEquiv.ofBijective f hf
    have he (a : A) : f a = u ↔ a = (Units.mapEquiv e.symm u : A) := (e.symm_apply_eq.trans eq_comm).symm.trans eq_comm
    simpa only [MonoidHom.comp_apply, he] using isLogRing_iff_existsUnique.mp h (Units.mapEquiv e.symm u)

theorem IsLogRing.comp_mulEquiv {α : M →* A} (h : IsLogRing α) (e : N ≃* M) : IsLogRing (α.comp e.toMonoidHom) :=
  isLogRing_iff_existsUnique.mpr fun u ↦ by
    obtain ⟨m, hm, hu⟩ := isLogRing_iff_existsUnique.mp h u
    exact ⟨e.symm m, by simpa using hm, fun n hn ↦ e.eq_symm_apply.mpr (hu _ hn)⟩

end TauCeti
