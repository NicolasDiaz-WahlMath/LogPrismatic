/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.Chart
public import LogPrismatic.Log.LiftChart
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Monoids with a free group completion

Let `P` be a commutative monoid whose group completion `P^gp` is a free abelian group. If `P` is integral, then the monoid of lifts of
every chart of `P` has a section, and the homomorphisms from `P` to a group `G` are the families of elements of `G`. This is condition
(P1) of `proofs.md`, 7.5, and the first part of 7.5(a).

A basis of `P^gp` is described by numerators and denominators in `P`, so that `P^gp` itself does not appear.

## Main definitions

* `TauCeti.GroupBasis P N`: a basis `num j / den j` of the group completion of `P`, for `j` in `N`.
* `TauCeti.GroupBasis.value`: the values of a homomorphism `P → G` at the basis.
* `TauCeti.GroupBasis.ofBasis`, `coord`, `int`, `trivial`: the basis for a basis of `P^gp`, for `ℕ ^ N`, for `ℤ` and for `P = 1`.

## Main results

* `TauCeti.IsLiftChart.exists_section`: a monoid of lifts has a section that is a homomorphism.

## Tau Ceti

This file is about monoids only. Roadmap CrystallineCohomology, CR.5:log-algebra.1.
-/

@[expose] public section

universe u v

namespace TauCeti

open Algebra (GrothendieckGroup)

theorem GrothendieckGroup.exists_eq_div {M : Type*} [CommMonoid M] (x : GrothendieckGroup M) :
    ∃ a c, x = GrothendieckGroup.of a / GrothendieckGroup.of c := by
  induction x using Localization.ind with
  | _ y =>
    refine ⟨y.1, y.2, ?_⟩
    change _ = Localization.monoidOf ⊤ _ / Localization.monoidOf ⊤ _
    rw [← Localization.mk_one_eq_monoidOf_mk, ← Localization.mk_one_eq_monoidOf_mk, GrothendieckGroup.mk_div_mk]
    simp

theorem GrothendieckGroup.lift_of {M G : Type*} [CommMonoid M] [CommGroup G] (f : M →* G) (m : M) :
    GrothendieckGroup.lift f (GrothendieckGroup.of m) = f m :=
  DFunLike.congr_fun (GrothendieckGroup.lift.symm_apply_apply f) m

/-- **A basis of the group completion** of a commutative monoid `P`: elements `num j / den j` such that a homomorphism from `P` to a
group is the same as a family of elements of the group, its values at the `num j / den j`. -/
structure GroupBasis (P : Type u) [CommMonoid P] (N : Type v) where
  /-- The numerators. -/
  num : N → P
  /-- The denominators. -/
  den : N → P
  bijective (G : Type u) [CommGroup G] : Function.Bijective fun (f : P →* G) (j : N) ↦ f (num j) / f (den j)

namespace GroupBasis

variable {P : Type u} [CommMonoid P] {N : Type v} (b : GroupBasis P N) {G H : Type u} [CommGroup G] [CommGroup H]

/-- The value of a homomorphism `P → G` at an element of the basis. -/
def value (f : P →* G) (j : N) : G := f (b.num j) / f (b.den j)

theorem value_comp (g : G →* H) (f : P →* G) (j : N) : b.value (g.comp f) j = g (b.value f j) := (map_div g _ _).symm

@[simp] theorem value_one (j : N) : b.value (1 : P →* G) j = 1 := div_one _

@[simp] theorem value_mul (f g : P →* G) (j : N) : b.value (f * g) j = b.value f j * b.value g j := mul_div_mul_comm _ _ _ _

theorem hom_ext {f g : P →* G} (h : ∀ j, b.value f j = b.value g j) : f = g := (b.bijective G).1 (funext h)

theorem exists_hom (x : N → G) : ∃ f : P →* G, ∀ j, b.value f j = x j :=
  ((b.bijective G).2 x).imp fun _ h ↦ congrFun h

/-- A `ℤ`-basis of the group completion. -/
noncomputable def ofBasis (b : Module.Basis N ℤ (Additive (GrothendieckGroup P))) : GroupBasis P N where
  num j := (GrothendieckGroup.exists_eq_div (b j).toMul).choose
  den j := (GrothendieckGroup.exists_eq_div (b j).toMul).choose_spec.choose
  bijective G _ := by
    have h (f : P →* G) (j : N) : f (GrothendieckGroup.exists_eq_div (b j).toMul).choose /
        f (GrothendieckGroup.exists_eq_div (b j).toMul).choose_spec.choose = GrothendieckGroup.lift f (b j).toMul := by
      have h1 := (GrothendieckGroup.exists_eq_div (b j).toMul).choose_spec.choose_spec
      conv_rhs => rw [h1]
      rw [map_div, GrothendieckGroup.lift_of, GrothendieckGroup.lift_of]
    simp only [h]
    refine ⟨fun f g hfg ↦ GrothendieckGroup.lift.injective ?_, fun x ↦ ?_⟩
    · have h1 : (GrothendieckGroup.lift f).toAdditive.toIntLinearMap = (GrothendieckGroup.lift g).toAdditive.toIntLinearMap :=
        b.ext fun j ↦ congrArg Additive.ofMul (congrFun hfg j)
      exact MonoidHom.ext fun y ↦ congrArg Additive.toMul (LinearMap.congr_fun h1 (.ofMul y))
    · let l := b.constr ℤ fun j ↦ Additive.ofMul (x j)
      let g : GrothendieckGroup P →* G := MonoidHom.toAdditive.symm l.toAddMonoidHom
      refine ⟨GrothendieckGroup.lift.symm g, funext fun j ↦ ?_⟩
      change GrothendieckGroup.lift (GrothendieckGroup.lift.symm g) (b j).toMul = x j
      rw [Equiv.apply_symm_apply]
      exact congrArg Additive.toMul (b.constr_basis ℤ (fun j ↦ Additive.ofMul (x j)) j)

/-- The standard basis for `ℕ ^ N`. -/
noncomputable def coord (N : Type u) : GroupBasis (Multiplicative (N →₀ ℕ)) N where
  num := TauCeti.coord
  den _ := 1
  bijective G _ := by
    simp only [map_one, div_one]
    exact ⟨fun f g h ↦ coordChart_hom_ext (congrFun h), fun x ↦ ⟨coordChart x, funext fun j ↦ coordChart_coord x j⟩⟩

/-- The basis `1` of `ℤ`. -/
def int : GroupBasis (Multiplicative ℤ) PUnit.{v + 1} where
  num _ := .ofAdd 1
  den _ := 1
  bijective G _ := by
    simp only [map_one, div_one]
    exact ⟨fun f g h ↦ MonoidHom.ext_mint (congrFun h ⟨⟩), fun x ↦ ⟨zpowersHom G (x ⟨⟩), funext fun _ ↦ by simp⟩⟩

/-- The empty basis of the trivial monoid. -/
def trivial : GroupBasis PUnit.{u + 1} PEmpty.{v + 1} where
  num := PEmpty.elim
  den := PEmpty.elim
  bijective _ _ := ⟨fun f g _ ↦ MonoidHom.ext fun _ ↦ (map_one f).trans (map_one g).symm, fun _ ↦ ⟨1, funext fun j ↦ j.elim⟩⟩

end GroupBasis

/-- The standard basis of the free abelian group on `N`. -/
noncomputable def GroupBasis.free (N : Type u) : GroupBasis (Multiplicative (N →₀ ℤ)) N where
  num j := .ofAdd (.single j 1)
  den _ := 1
  bijective G _ := by
    simp only [map_one, div_one]
    refine ⟨fun f g h ↦ MonoidHom.toAdditiveRight.injective (Finsupp.addHom_ext' fun j ↦ AddMonoidHom.ext_int (congrFun h j)), fun x ↦ ?_⟩
    refine ⟨MonoidHom.toAdditiveRight.symm (Finsupp.liftAddHom fun j ↦ zmultiplesHom (Additive G) (.ofMul (x j))), funext fun j ↦ ?_⟩
    change (Finsupp.liftAddHom (fun j ↦ zmultiplesHom (Additive G) (.ofMul (x j))) (Finsupp.single j 1)).toMul = x j
    simp

/-- A section of `M → P` exists if there is a section on group completions. -/
theorem IsLiftChart.exists_section_of_hom {A : Type*} {M P : Type u} [CommRing A] [CommMonoid M] [CommMonoid P] [IsCancelMul P] {I : Ideal A}
    {α : M →* A} {θ : P →* A ⧸ I} {π : M →* P} (h : IsLiftChart I α θ π) (hI : I ≤ Ring.jacobson A) (f : P →* GrothendieckGroup M)
    (hf : (GrothendieckGroup.lift ((GrothendieckGroup.of (M := P)).comp π)).comp f = GrothendieckGroup.of) :
    ∃ s : P →* M, (∀ q, π (s q) = q) ∧ ∀ q, GrothendieckGroup.of (s q) = f q := by
  have hM : IsCancelMul M := h.isCancelMul hI
  let ι := GrothendieckGroup.of (M := M)
  let ι' := GrothendieckGroup.of (M := P)
  have hι : Function.Injective ι := GrothendieckGroup.of_injective
  have hι' : Function.Injective ι' := GrothendieckGroup.of_injective
  let π' : GrothendieckGroup M →* GrothendieckGroup P := GrothendieckGroup.lift (ι'.comp π)
  have hπ' (m : M) : π' (ι m) = ι' (π m) := GrothendieckGroup.lift_of _ m
  choose σ hσ using h.surjective
  have h1 (q : P) : π' (f q) = ι' q := DFunLike.congr_fun hf q
  have h2 (q : P) : ∃ m, π m = q ∧ ι m = f q := by
    obtain ⟨a, c, hac⟩ := GrothendieckGroup.exists_eq_div (f q / ι (σ q))
    have h3 : f q * ι c = ι (a * σ q) := by rw [map_mul, ← div_eq_div_iff_mul_eq_mul]; exact hac
    have h4 : π (a * σ q) = q * π c := hι' (by rw [← hπ', ← h3, map_mul, h1, hπ', map_mul])
    obtain ⟨u, hu⟩ := h.exists_unitHom_mul hI (m := σ q * c) (m' := a * σ q) (by rw [h4, map_mul, hσ])
    refine ⟨h.unitHom u * σ q, by rw [map_mul, h.proj_unitHom, one_mul, hσ], ?_⟩
    rw [hu, ← mul_assoc, map_mul ι _ c] at h3
    exact (mul_right_cancel h3).symm
  choose s hs hs' using h2
  refine ⟨⟨⟨s, hι (by rw [hs', map_one, map_one])⟩, fun x y ↦ hι ?_⟩, hs, hs'⟩
  rw [map_mul, hs', hs', hs', map_mul]

/-- **Sections of monoids of lifts** (`proofs.md`, 7.5(a)). -/
theorem IsLiftChart.exists_section {A : Type*} {M P : Type u} [CommRing A] [CommMonoid M] [CommMonoid P] [IsCancelMul P] {I : Ideal A}
    {α : M →* A} {θ : P →* A ⧸ I} {π : M →* P} (h : IsLiftChart I α θ π) (hI : I ≤ Ring.jacobson A) {N : Type*} (b : GroupBasis P N) :
    ∃ s : P →* M, ∀ q, π (s q) = q := by
  choose σ hσ using h.surjective
  obtain ⟨f, hf⟩ := b.exists_hom fun j ↦ GrothendieckGroup.of (σ (b.num j)) / GrothendieckGroup.of (σ (b.den j))
  obtain ⟨s, hs, -⟩ := h.exists_section_of_hom hI f (b.hom_ext fun j ↦ by
    rw [b.value_comp, hf, map_div, GrothendieckGroup.lift_of, GrothendieckGroup.lift_of, MonoidHom.comp_apply, MonoidHom.comp_apply, hσ, hσ]
    rfl)
  exact ⟨s, hs⟩

end TauCeti
