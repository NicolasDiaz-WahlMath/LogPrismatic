/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.Logification
public import Mathlib.Data.Finsupp.Order

/-!
# Charts given by coordinates

For elements `t j` of a ring `A` let `ℕ ^ J → A` be the prelog ring with `e j ↦ t j`. Its associated log ring is
`ℕ ^ J' × Aˣ`, where `J'` is the set of all `j` for which `t j` is not a unit. This is `proofs.md`, 1.3.

## Main definitions

* `TauCeti.coordChart t`: the prelog ring. The monoid `ℕ ^ J` is `Multiplicative (J →₀ ℕ)`, since prelog rings are written
  multiplicatively.
* `TauCeti.Logification.coordEquiv t`: the isomorphism.

## Main results

* `TauCeti.isLogRing_coprod_units`: if only `1 : M` has an invertible image, then `M × Aˣ` is a log ring.

## Tau Ceti

Roadmap CrystallineCohomology, CR.5:log-algebra.1. This file is about rings and monoids only.
-/

public section

namespace TauCeti

variable {A M J : Type*} [CommRing A] [CommMonoid M]

/-- If only the unit element of `M` has an invertible image, then `M × Aˣ` is a log ring. -/
theorem isLogRing_coprod_units {α : M →* A} (h : ∀ m, IsUnit (α m) → m = 1) :
    IsLogRing (α.coprod (Units.coeHom A)) := by
  refine isLogRing_iff_existsUnique.mpr fun u ↦ ⟨(1, u), by simp, fun ⟨m, v⟩ hm ↦ ?_⟩
  have h1 : α m * v = u := hm
  obtain rfl : m = 1 := h m (isUnit_of_mul_isUnit_left (h1 ▸ u.isUnit))
  exact Prod.ext rfl (Units.ext (by simpa using h1))

/-- The homomorphism `ℕ ^ J → A` with `e j ↦ t j`. -/
noncomputable def coordChart (t : J → M) : Multiplicative (J →₀ ℕ) →* M :=
  AddMonoidHom.toMultiplicativeLeft (Finsupp.liftAddHom fun j ↦ (powersHom M (t j)).toAdditiveRight)

/-- The generator `e j` of `ℕ ^ J`. -/
noncomputable def coord (j : J) : Multiplicative (J →₀ ℕ) := .ofAdd (.single j 1)

theorem coord_eq (j : J) : coord j = .ofAdd (.single j 1) := (rfl)

@[simp]
theorem coordChart_coord (t : J → M) (j : J) : coordChart t (coord j) = t j := by
  change Additive.toMul (Finsupp.liftAddHom _ (Finsupp.single j 1)) = t j
  rw [Finsupp.liftAddHom_apply_single]
  change t j ^ 1 = t j
  exact pow_one _

theorem coordChart_hom_ext {f g : Multiplicative (J →₀ ℕ) →* M} (h : ∀ j, f (coord j) = g (coord j)) : f = g := by
  refine MonoidHom.toAdditiveRight.injective (Finsupp.addHom_ext' fun j ↦ AddMonoidHom.ext_nat ?_)
  exact congrArg Additive.ofMul (h j)

/-- If no `t j` is a unit, then `t ^ m` is a unit only for `m = 0`. -/
theorem eq_one_of_isUnit_coordChart {t : J → A} (ht : ∀ j, ¬IsUnit (t j)) (m : Multiplicative (J →₀ ℕ))
    (hm : IsUnit (coordChart t m)) : m = 1 := by
  by_contra h
  obtain ⟨j, hj⟩ : ∃ j, m.toAdd j ≠ 0 := by
    by_contra! h'
    exact h (Multiplicative.toAdd.injective (Finsupp.ext h'))
  obtain ⟨c, hc⟩ : ∃ c, m = coord j * c := by
    refine ⟨.ofAdd (m.toAdd - .single j 1), Multiplicative.toAdd.injective ?_⟩
    exact (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj))).symm
  rw [hc, map_mul, coordChart_coord] at hm
  exact ht j (isUnit_of_mul_isUnit_left hm)

namespace Logification

/-- The log ring `ℕ ^ J' × Aˣ`, where `J'` is the set of the coordinates that are not units. -/
noncomputable def coordLogRing (t : J → A) : Multiplicative ({j // ¬IsUnit (t j)} →₀ ℕ) × Aˣ →* A :=
  (coordChart fun j ↦ t j.1).coprod (Units.coeHom A)

@[simp]
theorem coordLogRing_apply (t : J → A) (x) : coordLogRing t x = coordChart (fun j ↦ t j.1) x.1 * x.2 := (rfl)

theorem isLogRing_coordLogRing (t : J → A) : IsLogRing (coordLogRing t) :=
  isLogRing_coprod_units (eq_one_of_isUnit_coordChart fun j ↦ j.2)

open Classical in
/-- The map `ℕ ^ J → ℕ ^ J' × Aˣ`, with `e j ↦ (0, t j)` if `t j` is a unit and `e j ↦ (e j, 1)` otherwise. -/
noncomputable def coordHom (t : J → A) :
    Multiplicative (J →₀ ℕ) →* Multiplicative ({j // ¬IsUnit (t j)} →₀ ℕ) × Aˣ :=
  coordChart fun j ↦ if h : IsUnit (t j) then (1, h.unit) else (coord ⟨j, h⟩, 1)

theorem coordHom_coord_of_isUnit (t : J → A) {j : J} (h : IsUnit (t j)) : coordHom t (coord j) = (1, h.unit) := by
  simp [coordHom, h]

theorem coordHom_coord (t : J → A) (j : {j // ¬IsUnit (t j)}) : coordHom t (coord j.1) = (coord j, 1) := by
  simp [coordHom, j.2]

theorem coordLogRing_comp_coordHom (t : J → A) :
    (coordLogRing t).comp (coordHom t) = (MonoidHom.id A).comp (coordChart t) := by
  refine coordChart_hom_ext fun j ↦ ?_
  by_cases h : IsUnit (t j)
  · simp [coordHom_coord_of_isUnit t h]
  · simp [coordHom_coord t ⟨j, h⟩]

/-- **The associated log ring of a chart by coordinates** is `ℕ ^ J' × Aˣ`: coordinates that are units can be left out. -/
noncomputable def coordEquiv (t : J → A) :
    Logification (coordChart t) ≃* Multiplicative ({j // ¬IsUnit (t j)} →₀ ℕ) × Aˣ :=
  MonoidHom.toMulEquiv
    (lift (isLogRing_coordLogRing t) (.id A) (coordHom t) (coordLogRing_comp_coordHom t))
    ((coordChart fun j ↦ of (coordChart t) (coord j.1)).coprod (unit _))
    (by
      refine hom_ext_of_isLogRing (isLogRing_toRing _) (f := .id A) ?_ rfl (coordChart_hom_ext fun j ↦ ?_)
      · refine hom_ext (coordChart_hom_ext fun j ↦ ?_) (MonoidHom.ext fun u ↦ ?_)
        · by_cases h : IsUnit (t j)
          · simp [coordHom_coord_of_isUnit t h]
          · simp [coordHom_coord t ⟨j, h⟩]
        · have h := apply_lift (isLogRing_coordLogRing t) (.id A) (coordHom t) (coordLogRing_comp_coordHom t) (unit _ u)
          have h1 := (isLogRing_coordLogRing t).eq_of_apply_eq (y := (1, u)) (h.trans (by simp)) (h ▸ by simp)
          simp [h1]
      · by_cases h : IsUnit (t j)
        · simp only [MonoidHom.comp_apply, lift_of, coordHom_coord_of_isUnit t h, MonoidHom.id_apply]
          exact (isLogRing_toRing _).eq_of_apply_eq (by simp) (by simpa using h)
        · simp [coordHom_coord t ⟨j, h⟩])
    (by
      have h1 (u : Aˣ) : lift (isLogRing_coordLogRing t) (.id A) (coordHom t) (coordLogRing_comp_coordHom t) (unit _ u) =
          (1, u) := by
        have h := apply_lift (isLogRing_coordLogRing t) (.id A) (coordHom t) (coordLogRing_comp_coordHom t) (unit _ u)
        exact (isLogRing_coordLogRing t).eq_of_apply_eq (h.trans (by simp)) (h ▸ by simp)
      refine MonoidHom.ext fun ⟨m, u⟩ ↦ ?_
      have h2 : (lift (isLogRing_coordLogRing t) (.id A) (coordHom t) (coordLogRing_comp_coordHom t)).comp
          (coordChart fun j ↦ of (coordChart t) (coord j.1)) = .inl _ _ :=
        coordChart_hom_ext fun j ↦ by simp [coordHom_coord t j]
      have h3 := DFunLike.congr_fun h2 m
      simp only [MonoidHom.comp_apply, MonoidHom.inl_apply] at h3
      simp [h1, h3])

theorem coordEquiv_of (t : J → A) (m : Multiplicative (J →₀ ℕ)) : coordEquiv t (of _ m) = coordHom t m := lift_of ..

theorem coordEquiv_unit (t : J → A) (u : Aˣ) : coordEquiv t (unit _ u) = (1, u) := by
  have h := apply_lift (isLogRing_coordLogRing t) (.id A) (coordHom t) (coordLogRing_comp_coordHom t) (unit _ u)
  exact (isLogRing_coordLogRing t).eq_of_apply_eq (h.trans (by simp)) (h ▸ by simp)

theorem coordLogRing_coordEquiv (t : J → A) (x : Logification (coordChart t)) :
    coordLogRing t (coordEquiv t x) = toRing _ x := apply_lift ..

end Logification

end TauCeti
