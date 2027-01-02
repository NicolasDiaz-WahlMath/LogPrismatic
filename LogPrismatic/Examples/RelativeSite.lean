/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Examples.Cohomology
public import LogPrismatic.Prismatic.Cohomology.RelativeBaseChange
public import LogPrismatic.Prismatic.Log.ChangeOfChart

/-!
# Tests for relative log sites

These are tests of `proofs.md`, 10.8 to 10.10. Each of them would fail if a definition had a condition too much or too little.

* *Semistable reduction.* The diagonal `ℕ → ℕ²` has a relative basis with one element, and the empty family is not one. Multiplication by `2` on
  `ℕ` has no relative basis, because the cokernel on group completions has torsion.
* *Absolute and relative.* If the base carries the whole log structure, then the relative cohomology in positive degrees vanishes. Over the log
  point the absolute cohomology in degree `1` with the same coefficients does not.
* *The structure of the base is fixed.* All maps in the relative category agree on the image of the monoid of the base.
* *Base change* sends an initial object to an initial object.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat ChartedLogPrism OModule

/-! ### Relative bases -/

/-- The map `ℕ → ℕ²`, `1 ↦ e₁ + e₂`. -/
noncomputable abbrev diagonal : Multiplicative (PUnit.{1} →₀ ℕ) →* Multiplicative (Bool →₀ ℕ) := coordChart fun _ ↦ coord true * coord false

/-- The chart of semistable reduction has the relative basis `e₂`. -/
noncomputable example : RelativeGroupBasis diagonal PUnit.{1} where
  num _ := coord false
  den _ := 1
  existsUnique {G} _ v₀ x := by
    refine ⟨coordChart fun i ↦ if i then v₀ (coord ⟨⟩) / x ⟨⟩ else x ⟨⟩, ⟨coordChart_hom_ext fun _ ↦ ?_, fun _ ↦ ?_⟩, fun v ⟨h1, h2⟩ ↦ ?_⟩
    · rw [MonoidHom.comp_apply, coordChart_coord, map_mul, coordChart_coord, coordChart_coord]
      simp
    · rw [map_one, div_one, coordChart_coord]
      simp
    · have h3 : v (coord false) = x ⟨⟩ := by simpa using h2 ⟨⟩
      have h4 : v (coord true) * v (coord false) = v₀ (coord ⟨⟩) := by
        rw [← map_mul, ← h1, MonoidHom.comp_apply, coordChart_coord]
      refine coordChart_hom_ext fun i ↦ ?_
      rw [coordChart_coord]
      cases i
      · simpa using h3
      · simpa [← h3] using eq_div_of_mul_eq' h4

/-- The empty family is not a relative basis. -/
example : IsEmpty (RelativeGroupBasis diagonal PEmpty.{1}) := ⟨fun b ↦ by
  let v : Multiplicative (Bool →₀ ℕ) →* Multiplicative ℤ := coordChart fun i ↦ if i then .ofAdd 1 else .ofAdd (-1)
  have h : v.comp diagonal = 1 := coordChart_hom_ext fun _ ↦ by
    rw [MonoidHom.comp_apply, coordChart_coord, map_mul, coordChart_coord, coordChart_coord]
    rfl
  have h1 : v = 1 := (b.existsUnique 1 PEmpty.elim).unique ⟨h, fun j ↦ j.elim⟩ ⟨rfl, fun j ↦ j.elim⟩
  have h2 : v (coord true) = .ofAdd 1 := by rw [coordChart_coord]; rfl
  rw [h1] at h2
  exact absurd h2 (by decide)⟩

/-- Multiplication by `2` has no relative basis. -/
example {N : Type*} : IsEmpty (RelativeGroupBasis (powMonoidHom 2 : Multiplicative (PUnit.{1} →₀ ℕ) →* _) N) := ⟨fun b ↦ by
  obtain ⟨v, ⟨h, -⟩, -⟩ := b.existsUnique (G := Multiplicative (ZMod 2)) (coordChart fun _ ↦ .ofAdd 1) fun _ ↦ 1
  have h1 := DFunLike.congr_fun h (coord ⟨⟩)
  rw [coordChart_coord, MonoidHom.comp_apply, powMonoidHom_apply, map_pow] at h1
  generalize v (coord ⟨⟩) = y at h1
  revert y
  decide⟩

/-! ### Absolute and relative cohomology -/

variable {p : ℕ} [Fact p.Prime]

/-- **If the base carries the whole log structure, then the relative site has an initial object.** -/
theorem exists_isInitial_of_id {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] [IsCancelMul P] {θ : P →* R}
    (B : ChartedLogPrism p θ) : ∃ X : RelativeLogPrism (p := p) (r := 𝟙 R) (j := .id P) (θ := θ) rfl B, Nonempty (IsInitial X) := by
  have : (ChartedLogPrism.restrict (p := p) (r := 𝟙 R) (j := .id P) (θ := θ) (θ' := θ) rfl).IsEquivalence :=
    isEquivalence_restrict (.of_bijective Function.bijective_id rfl)
  exact nonempty_isInitial_structuredArrow _

/-- The relative cohomology over every log prism `B` over the log point vanishes in degree `1`, for the coefficients of `LogPoint.nontrivial_H_one`. -/
example (B : LogPoint.Site p) : Subsingleton (Sheaf.H.{1} (PrismaticVectorBundle.isCoverAcyclic_quotient_prismIdeal
    (U := RelativeLogPrism.toPrism (p := p) (R₀ := .of (ZMod p)) (R := .of (ZMod p)) (r := 𝟙 _) (j := .id _) (θ₀ := LogPoint.chart p)
      (θ := LogPoint.chart p) rfl B)
      ⟨unit _, isVectorBundle_unit⟩ 1).toSheaf 1) :=
  let ⟨_, ⟨h⟩⟩ := exists_isInitial_of_id B
  IsCoverAcyclic.subsingleton_H_of_isInitial _ h 0

/-! ### The base is fixed -/

section

variable {R₀ R₀' R R' : CommRingCat.{u}} {P₀ P : Type u} [CommMonoid P₀] [CommMonoid P] {θ₀ : P₀ →* R₀} {θ₀' : P₀ →* R₀'} {θ : P →* R}
  {θ' : P →* R'} {r : R₀ ⟶ R} {r₀ : R₀ ⟶ R₀'} {ρ : R ⟶ R'} {r' : R₀' ⟶ R'} {j : P₀ →* P} {hr : IsPushout r r₀ ρ r'}
  {w : θ.comp j = (r.hom : R₀ →* R).comp θ₀} {w' : θ'.comp j = (r'.hom : R₀' →* R').comp θ₀'}
  {w₀ : θ₀'.comp (.id P₀) = (r₀.hom : R₀ →* R₀').comp θ₀} {wρ : θ'.comp (.id P) = (ρ.hom : R →* R').comp θ}
  {B : ChartedLogPrism p θ₀} {B' : ChartedLogPrism p θ₀'} {β : B ⟶ (ChartedLogPrism.restrict w₀).obj B'}

/-- In the absolute site the two maps from a framed log prism to its self-coproduct differ on the monoid. Here they agree on the image of `P₀`. -/
example {X Y : RelativeLogPrism w B} (f g : X ⟶ Y) (s₀ : P₀ →* B.monoid) (q : P₀) :
    Hom.monoidHom f.right (RelativeLogPrism.baseSec s₀ X q) = Hom.monoidHom g.right (RelativeLogPrism.baseSec s₀ X q) :=
  DFunLike.congr_fun ((RelativeLogPrism.monoidHom_comp_baseSec f).trans (RelativeLogPrism.monoidHom_comp_baseSec g).symm) q

/-- The base change of an initial object is initial. -/
example {S : RelativeLogPrism w B} {S' : RelativeLogPrism w' B'} {φ : S ⟶ (RelativeLogPrism.changeBase hr w' wρ β).obj S'}
    (hφ : RelativeLogPrism.IsBaseChange φ) (hS : IsInitial S) : Nonempty (IsInitial S') :=
  ⟨IsInitial.ofUniqueHom (fun Y ↦ (hφ.existsUnique Y (hS.to _)).choose) fun Y f ↦ (hφ.existsUnique Y (hS.to _)).choose_spec.2 f (hS.hom_ext _ _)⟩

end

end TauCeti
