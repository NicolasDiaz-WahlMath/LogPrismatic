/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Pullback.BaseChange

/-!
# Modules over a functor of rings, and crystals

Let `𝒪` be a functor from a category `𝒟` to commutative rings. A *module* over `𝒪` consists of an `𝒪 X`-module
`M X` for every object `X`, and of semilinear maps `M X → M Y` for the maps `X ⟶ Y`, compatible with composition. It is a
*crystal* if `M Y` is the base change of `M X` along every map `X ⟶ Y`. This is `proofs.md`, 5.6.

In the application `𝒟` is a category of prisms, that is, the opposite of the site. A crystal is a presheaf of
modules on the site by definition. That it is a sheaf is shown in `Crystal/Sheaf.lean`.

## Main definitions

* `OModule 𝒪`: modules over `𝒪`, as a category.
* `OModule.IsCrystal`, `Crystal 𝒪`: the full subcategory of crystals.
* `OModule.restrict`, `Crystal.restrict`: restriction along a functor `𝒟' ⥤ 𝒟`.

## Mathlib

`OModule 𝒪` is Mathlib's `PresheafOfModules` for commutative rings and with the variance of `𝒟`. When Mathlib has base change
for the terms of a presheaf of modules along maps of the site, it can replace this file.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.1. Tau Ceti has no prismatic crystals yet.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w v' w'

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒟' : Type w'} [Category.{v'} 𝒟']

section

variable {𝒪 : 𝒟 ⥤ CommRingCat.{u}}

theorem hom_id (X : 𝒟) (a : 𝒪.obj X) : (𝒪.map (𝟙 X)).hom a = a := by
  rw [𝒪.map_id]; rfl

theorem hom_comp {X Y Z : 𝒟} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (𝒪.map b).hom.comp (𝒪.map a).hom = (𝒪.map (a ≫ b)).hom := by
  rw [𝒪.map_comp]; rfl

theorem hom_comp_eq {X Y Y' Z : 𝒟} {a : X ⟶ Y} {b : Y ⟶ Z} {a' : X ⟶ Y'} {b' : Y' ⟶ Z} (h : a ≫ b = a' ≫ b') :
    (𝒪.map b).hom.comp (𝒪.map a).hom = (𝒪.map b').hom.comp (𝒪.map a').hom := by
  rw [hom_comp, hom_comp, h]

end

/-- A module over a functor `𝒪` from `𝒟` to commutative rings. -/
structure OModule (𝒪 : 𝒟 ⥤ CommRingCat.{u}) where
  /-- The module over `𝒪 X`. -/
  obj : 𝒟 → Type u
  [addCommGroup : ∀ X, AddCommGroup (obj X)]
  [module : ∀ X, Module (𝒪.obj X) (obj X)]
  /-- The transition maps. -/
  map : ∀ {X Y : 𝒟} (a : X ⟶ Y), obj X →ₛₗ[(𝒪.map a).hom] obj Y
  map_id : ∀ (X : 𝒟) (x : obj X), map (𝟙 X) x = x
  map_comp : ∀ {X Y Z : 𝒟} (a : X ⟶ Y) (b : Y ⟶ Z) (x : obj X), map (a ≫ b) x = map b (map a x)

namespace OModule

variable {𝒪 : 𝒟 ⥤ CommRingCat.{u}}

attribute [instance] addCommGroup module
attribute [simp] map_id

/-- A morphism of modules over `𝒪`. -/
@[ext]
structure Hom (M N : OModule 𝒪) where
  /-- The linear maps. -/
  app : ∀ X, M.obj X →ₗ[𝒪.obj X] N.obj X
  naturality : ∀ {X Y : 𝒟} (a : X ⟶ Y) (x : M.obj X), app Y (M.map a x) = N.map a (app X x)

instance : Category (OModule 𝒪) where
  Hom := Hom
  id M := ⟨fun _ ↦ LinearMap.id, fun _ _ ↦ rfl⟩
  comp f g := ⟨fun X ↦ g.app X ∘ₗ f.app X, fun a x ↦ by
    simp only [LinearMap.comp_apply, f.naturality, g.naturality]⟩

variable {M N P : OModule 𝒪}

theorem hom_ext {f g : M ⟶ N} (h : ∀ X x, f.app X x = g.app X x) : f = g :=
  Hom.ext (funext fun X ↦ LinearMap.ext (h X))

@[simp] theorem id_app (X : 𝒟) (x : M.obj X) : Hom.app (𝟙 M) X x = x := rfl

@[simp] theorem comp_app (f : M ⟶ N) (g : N ⟶ P) (X : 𝒟) (x : M.obj X) :
    (f ≫ g).app X x = g.app X (f.app X x) := rfl

/-- A morphism that is bijective on every object is an isomorphism. -/
noncomputable def isoOfBijective (f : M ⟶ N) (hf : ∀ X, Function.Bijective (f.app X)) : M ≅ N where
  hom := f
  inv := ⟨fun X ↦ (LinearEquiv.ofBijective (f.app X) (hf X)).symm.toLinearMap, fun {X Y} a x ↦ by
    obtain ⟨x, rfl⟩ := (LinearEquiv.ofBijective (f.app X) (hf X)).surjective x
    refine ((LinearEquiv.ofBijective (f.app Y) (hf Y)).symm_apply_eq).mpr ?_
    refine Eq.trans ?_ (congrArg (f.app Y) (congrArg (M.map a)
      (((LinearEquiv.ofBijective (f.app X) (hf X)).symm_apply_apply x)).symm))
    exact (f.naturality a x).symm⟩
  hom_inv_id := hom_ext fun X x ↦ (LinearEquiv.ofBijective (f.app X) (hf X)).symm_apply_apply x
  inv_hom_id := hom_ext fun X x ↦ (LinearEquiv.ofBijective (f.app X) (hf X)).apply_symm_apply x

theorem bijective_app (e : M ≅ N) (X : 𝒟) : Function.Bijective (e.hom.app X) :=
  Function.bijective_iff_has_inverse.mpr ⟨e.inv.app X, fun x ↦ by rw [← comp_app, e.hom_inv_id, id_app],
    fun x ↦ by rw [← comp_app, e.inv_hom_id, id_app]⟩

/-- The module `𝒪` over itself. -/
def unit (𝒪 : 𝒟 ⥤ CommRingCat.{u}) : OModule 𝒪 where
  obj X := 𝒪.obj X
  map a := (𝒪.map a).hom.toSemilinearMap
  map_id X x := by
    change (𝒪.map (𝟙 X)).hom x = x
    rw [𝒪.map_id]; rfl
  map_comp a b x := by
    change (𝒪.map (a ≫ b)).hom x = _
    rw [𝒪.map_comp]; rfl

/-- Restriction along a functor `G : 𝒟' ⥤ 𝒟`. -/
def restrictObj (G : 𝒟' ⥤ 𝒟) (M : OModule 𝒪) : OModule (G ⋙ 𝒪) where
  obj X := M.obj (G.obj X)
  addCommGroup X := M.addCommGroup (G.obj X)
  module X := M.module (G.obj X)
  map a := M.map (G.map a)
  map_id X x := by
    change M.map (G.map (𝟙 X)) x = x
    rw [G.map_id, M.map_id]
  map_comp a b x := by
    change M.map (G.map (a ≫ b)) x = _
    rw [G.map_comp, M.map_comp]

/-- Restriction along a functor, as a functor. -/
def restrict (G : 𝒟' ⥤ 𝒟) : OModule 𝒪 ⥤ OModule (G ⋙ 𝒪) where
  obj := restrictObj G
  map f := ⟨fun X ↦ f.app (G.obj X), fun a x ↦ f.naturality (G.map a) x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (𝒪) in
/-- A module over `𝒪` is a *crystal* if its transition maps are base change maps. -/
def IsCrystal : ObjectProperty (OModule 𝒪) :=
  fun M ↦ ∀ ⦃X Y : 𝒟⦄ (a : X ⟶ Y), IsBaseChangeMap (𝒪.map a).hom (M.map a)

theorem isCrystal_unit : IsCrystal 𝒪 (unit 𝒪) := fun X Y a ↦ by
  have h : Pullback.lift (𝒪.map a).hom.toSemilinearMap =
      (Pullback.selfEquiv (𝒪.map a).hom).toLinearMap := by
    ext; simp
  change Function.Bijective (Pullback.lift (𝒪.map a).hom.toSemilinearMap)
  rw [h]
  exact LinearEquiv.bijective _

/-- An isomorphism preserves base change maps. -/
theorem IsCrystal.of_iso (e : M ≅ N) (hM : IsCrystal 𝒪 M) : IsCrystal 𝒪 N := fun X Y a ↦ by
  have hX := (IsBaseChangeMap.iff_bijective (f := RingHom.id _) (l := e.hom.app X) Function.bijective_id).mpr
    (bijective_app e X)
  have hY := (IsBaseChangeMap.iff_bijective (f := RingHom.id _) (l := e.hom.app Y) Function.bijective_id).mpr
    (bijective_app e Y)
  let c : M.obj X →ₛₗ[(𝒪.map a).hom] N.obj Y := (e.hom.app Y).comp (M.map a)
  have h1 : IsBaseChangeMap (𝒪.map a).hom c :=
    ((hM a).trans_iff (RingHom.id_comp _) (l' := e.hom.app Y) (l'' := c) fun _ ↦ rfl).mpr hY
  exact (hX.trans_iff (RingHom.comp_id _) (l' := N.map a) (l'' := c) fun x ↦ e.hom.naturality a x).mp h1

instance : (IsCrystal 𝒪).IsClosedUnderIsomorphisms := ⟨fun e h ↦ h.of_iso e⟩

theorem IsCrystal.restrict (G : 𝒟' ⥤ 𝒟) (hM : IsCrystal 𝒪 M) :
    IsCrystal (G ⋙ 𝒪) ((OModule.restrict G).obj M) := fun _ _ a ↦ hM (G.map a)

end OModule

/-- The category of crystals of modules over `𝒪`. -/
abbrev Crystal (𝒪 : 𝒟 ⥤ CommRingCat.{u}) := (OModule.IsCrystal 𝒪).FullSubcategory

namespace Crystal

variable {𝒪 : 𝒟 ⥤ CommRingCat.{u}}

/-- Restriction of crystals along a functor. -/
def restrict (G : 𝒟' ⥤ 𝒟) : Crystal 𝒪 ⥤ Crystal (G ⋙ 𝒪) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ OModule.restrict G) fun M ↦ M.property.restrict G

end Crystal

end TauCeti
