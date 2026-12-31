/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Basic
public import LogPrismatic.Pullback.Flat

/-!
# Change of coefficients, and vector bundles

A natural map `α : 𝒪 ⟶ 𝒪'` of functors to commutative rings sends a module `F` over `𝒪` to the module
`X ↦ 𝒪' X ⊗ F X` over `𝒪'`. Crystals go to crystals, and vector bundles to vector bundles (`proofs.md`, 5.6). Reductions modulo an
ideal, the Frobenius pullback `φ^* F` and the localization `F[1/I]` are examples.

## Main definitions

* `OModule.baseChange α`: change of coefficients.
* `OModule.toBaseChange`: the map `m ↦ 1 ⊗ m`.
* `OModule.IsVectorBundle`, `VectorBundle 𝒪`: crystals with finite projective values.
* `Crystal.baseChange`, `VectorBundle.baseChange`, `VectorBundle.restrict`: the functors on crystals and vector bundles.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.1.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w v' w'

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒟' : Type w'} [Category.{v'} 𝒟'] {𝒪 𝒪' : 𝒟 ⥤ CommRingCat.{u}} (α : 𝒪 ⟶ 𝒪')

theorem naturality_hom {X Y : 𝒟} (a : X ⟶ Y) :
    (𝒪'.map a).hom.comp (α.app X).hom = (α.app Y).hom.comp (𝒪.map a).hom :=
  congrArg CommRingCat.Hom.hom (α.naturality a).symm

namespace OModule

variable (F : OModule 𝒪)

/-- The transition maps of `F`, followed by `m ↦ 1 ⊗ m`. -/
def baseChangeAux {X Y : 𝒟} (a : X ⟶ Y) :
    F.obj X →ₛₗ[(𝒪'.map a).hom.comp (α.app X).hom] Pullback (α.app Y).hom (F.obj Y) where
  toFun m := Pullback.mk _ _ (F.map a m)
  map_add' x y := by rw [map_add, map_add]
  map_smul' r x := by
    rw [map_smulₛₗ, map_smulₛₗ, naturality_hom]
    rfl

/-- The module `X ↦ 𝒪' X ⊗ F X`. -/
def baseChangeObj : OModule 𝒪' where
  obj X := Pullback (α.app X).hom (F.obj X)
  map a := Pullback.liftₛₗ (F.baseChangeAux α a)
  map_id X x := by
    induction x using Pullback.induction with
    | smul_mk b m =>
      rw [map_smulₛₗ, Pullback.liftₛₗ_mk, hom_id]
      exact congrArg (fun m ↦ b • Pullback.mk _ _ m) (F.map_id X m)
    | add x y hx hy => rw [map_add, hx, hy]
  map_comp {X Y Z} a b x := by
    induction x using Pullback.induction with
    | smul_mk r m =>
      rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, Pullback.liftₛₗ_mk, Pullback.liftₛₗ_mk, ← RingHom.comp_apply, hom_comp]
      refine congrArg (_ • ·) ?_
      refine Eq.trans ?_ (Pullback.liftₛₗ_mk (F.baseChangeAux α b) (F.map a m)).symm
      exact congrArg (Pullback.mk _ _) (F.map_comp a b m)
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

/-- The map `m ↦ 1 ⊗ m`. -/
def toBaseChange (X : 𝒟) : F.obj X →ₛₗ[(α.app X).hom] (F.baseChangeObj α).obj X := Pullback.mk _ _

theorem toBaseChange_map {X Y : 𝒟} (a : X ⟶ Y) (m : F.obj X) :
    F.toBaseChange α Y (F.map a m) = (F.baseChangeObj α).map a (F.toBaseChange α X m) :=
  (Pullback.liftₛₗ_mk (F.baseChangeAux α a) m).symm

theorem isBaseChangeMap_toBaseChange (X : 𝒟) : IsBaseChangeMap (α.app X).hom (F.toBaseChange α X) :=
  isBaseChangeMap_mk

/-- The linear maps of the change of coefficients. -/
def baseChangeApp {F G : OModule 𝒪} (f : F ⟶ G) (X : 𝒟) : (F.baseChangeObj α).obj X →ₗ[𝒪'.obj X] (G.baseChangeObj α).obj X :=
  Pullback.map (α.app X).hom (f.app X)

theorem baseChangeApp_toBaseChange {F G : OModule 𝒪} (f : F ⟶ G) (X : 𝒟) (m : F.obj X) :
    baseChangeApp α f X (F.toBaseChange α X m) = G.toBaseChange α X (f.app X m) := Pullback.map_mk _ _ _

/-- **Change of coefficients** along `α : 𝒪 ⟶ 𝒪'`. -/
def baseChange : OModule 𝒪 ⥤ OModule 𝒪' where
  obj F := F.baseChangeObj α
  map {F G} f := ⟨baseChangeApp α f, fun {X Y} a ↦ DFunLike.congr_fun (Pullback.semilinear_ext (f := (α.app X).hom)
    (l := (baseChangeApp α f Y).comp ((F.baseChangeObj α).map a)) (l' := ((G.baseChangeObj α).map a).comp (baseChangeApp α f X))
    fun m ↦ by
      change baseChangeApp α f Y ((F.baseChangeObj α).map a (F.toBaseChange α X m)) =
        (G.baseChangeObj α).map a (baseChangeApp α f X (F.toBaseChange α X m))
      rw [← toBaseChange_map, baseChangeApp_toBaseChange, baseChangeApp_toBaseChange, ← toBaseChange_map, f.naturality])⟩
  map_id F := hom_ext fun X x ↦ congrArg (fun k ↦ k x) (Pullback.map_id (α.app X).hom)
  map_comp f g := hom_ext fun X x ↦ congrArg (fun k ↦ k x) (Pullback.map_comp (α.app X).hom (g.app X) (f.app X))

theorem baseChange_map_mk {F G : OModule 𝒪} (f : F ⟶ G) (X : 𝒟) (m : F.obj X) :
    ((baseChange α).map f).app X (F.toBaseChange α X m) = G.toBaseChange α X (f.app X m) := Pullback.map_mk _ _ _

variable {F}

/-- Two morphisms out of `𝒪' ⊗ F` agree if they agree on the elements `1 ⊗ m`. -/
theorem baseChange_hom_ext {G : OModule 𝒪'} {f g : (baseChange α).obj F ⟶ G}
    (h : ∀ X m, f.app X (F.toBaseChange α X m) = g.app X (F.toBaseChange α X m)) : f = g :=
  Hom.ext (funext fun X ↦ Pullback.hom_ext (h X))

/-- The map out of `𝒪' ⊗ F` given by compatible semilinear maps. -/
def baseChangeDesc {G : OModule 𝒪'} (l : ∀ X, F.obj X →ₛₗ[(α.app X).hom] G.obj X)
    (hl : ∀ {X Y : 𝒟} (a : X ⟶ Y) (m : F.obj X), l Y (F.map a m) = G.map a (l X m)) : (baseChange α).obj F ⟶ G where
  app X := Pullback.lift (l X)
  naturality {X Y} a := DFunLike.congr_fun (Pullback.semilinear_ext (f := (α.app X).hom) (M := F.obj X)
    (l := (Pullback.lift (l Y)).comp ((F.baseChangeObj α).map a)) (l' := (G.map a).comp (Pullback.lift (l X))) fun m ↦ by
      change Pullback.lift (l Y) ((F.baseChangeObj α).map a (F.toBaseChange α X m)) = G.map a (Pullback.lift (l X) (Pullback.mk _ _ m))
      rw [← toBaseChange_map, Pullback.lift_mk, ← hl]
      exact Pullback.lift_mk _ _)

theorem baseChangeDesc_toBaseChange {G : OModule 𝒪'} (l : ∀ X, F.obj X →ₛₗ[(α.app X).hom] G.obj X)
    (hl : ∀ {X Y : 𝒟} (a : X ⟶ Y) (m : F.obj X), l Y (F.map a m) = G.map a (l X m)) (X : 𝒟) (m : F.obj X) :
    (baseChangeDesc α l hl).app X (F.toBaseChange α X m) = l X m := Pullback.lift_mk _ _

theorem IsCrystal.baseChange (hF : IsCrystal 𝒪 F) : IsCrystal 𝒪' ((OModule.baseChange α).obj F) := fun {X Y} a ↦ by
  let c : F.obj X →ₛₗ[(𝒪'.map a).hom.comp (α.app X).hom] (F.baseChangeObj α).obj Y := F.baseChangeAux α a
  have h1 : IsBaseChangeMap _ c := ((hF a).trans_iff (naturality_hom α a).symm (l' := F.toBaseChange α Y) (l'' := c) fun _ ↦ rfl).mpr
    (F.isBaseChangeMap_toBaseChange α Y)
  exact ((F.isBaseChangeMap_toBaseChange α X).trans_iff rfl (l' := (F.baseChangeObj α).map a) (l'' := c)
    fun m ↦ F.toBaseChange_map α a m).mp h1

/-- A *vector bundle* is a crystal whose values are finite projective modules. -/
structure IsVectorBundle (F : OModule 𝒪) : Prop where
  isCrystal : IsCrystal 𝒪 F
  finite : ∀ X, Module.Finite (𝒪.obj X) (F.obj X)
  projective : ∀ X, Module.Projective (𝒪.obj X) (F.obj X)

theorem isVectorBundle_unit : IsVectorBundle (unit 𝒪) where
  isCrystal := isCrystal_unit
  finite X := inferInstanceAs (Module.Finite (𝒪.obj X) (𝒪.obj X))
  projective X := inferInstanceAs (Module.Projective (𝒪.obj X) (𝒪.obj X))

theorem IsVectorBundle.baseChange (hF : F.IsVectorBundle) : ((OModule.baseChange α).obj F).IsVectorBundle where
  isCrystal := hF.isCrystal.baseChange α
  finite X := by
    have := hF.finite X
    exact inferInstanceAs (Module.Finite (𝒪'.obj X) (Pullback (α.app X).hom (F.obj X)))
  projective X := by
    have := hF.projective X
    exact inferInstanceAs (Module.Projective (𝒪'.obj X) (Pullback (α.app X).hom (F.obj X)))

theorem IsVectorBundle.restrict (G : 𝒟' ⥤ 𝒟) (hF : F.IsVectorBundle) : ((OModule.restrict G).obj F).IsVectorBundle where
  isCrystal := hF.isCrystal.restrict G
  finite X := hF.finite (G.obj X)
  projective X := hF.projective (G.obj X)

/-- The linear equivalence given by an isomorphism of modules over `𝒪`. -/
noncomputable def appEquiv {F G : OModule 𝒪} (e : F ≅ G) (X : 𝒟) : F.obj X ≃ₗ[𝒪.obj X] G.obj X :=
  LinearEquiv.ofBijective (e.hom.app X) (bijective_app e X)

theorem IsVectorBundle.of_iso {G : OModule 𝒪} (e : F ≅ G) (hF : F.IsVectorBundle) : G.IsVectorBundle where
  isCrystal := hF.isCrystal.of_iso e
  finite X := have := hF.finite X; .equiv (appEquiv e X)
  projective X := have := hF.projective X; .of_equiv (appEquiv e X)

/-- If a crystal has a finite projective value at `X`, then also at every object under `X`. -/
theorem IsCrystal.finite_projective (hF : IsCrystal 𝒪 F) {X Y : 𝒟} (a : X ⟶ Y) [Module.Finite (𝒪.obj X) (F.obj X)]
    [Module.Projective (𝒪.obj X) (F.obj X)] : Module.Finite (𝒪.obj Y) (F.obj Y) ∧ Module.Projective (𝒪.obj Y) (F.obj Y) :=
  ⟨.equiv (hF a).equiv, .of_equiv (hF a).equiv⟩

end OModule

variable (𝒪) in
/-- **The category of vector bundles** over `𝒪`. -/
abbrev VectorBundle := ObjectProperty.FullSubcategory (OModule.IsVectorBundle (𝒪 := 𝒪))

/-- Change of coefficients for crystals. -/
def Crystal.baseChange : Crystal 𝒪 ⥤ Crystal 𝒪' :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ OModule.baseChange α) fun F ↦ F.property.baseChange α

namespace VectorBundle

/-- A vector bundle is a crystal. -/
abbrev toCrystal : VectorBundle 𝒪 ⥤ Crystal 𝒪 := ObjectProperty.ιOfLE fun _ h ↦ h.isCrystal

/-- Change of coefficients for vector bundles. -/
def baseChange : VectorBundle 𝒪 ⥤ VectorBundle 𝒪' :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ OModule.baseChange α) fun F ↦ F.property.baseChange α

/-- Restriction of vector bundles along a functor. -/
def restrict (G : 𝒟' ⥤ 𝒟) : VectorBundle 𝒪 ⥤ VectorBundle (G ⋙ 𝒪) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ OModule.restrict G) fun F ↦ F.property.restrict G

instance (F : VectorBundle 𝒪) (X : 𝒟) : Module.Finite (𝒪.obj X) (F.obj.obj X) := F.property.finite X

instance (F : VectorBundle 𝒪) (X : 𝒟) : Module.Projective (𝒪.obj X) (F.obj.obj X) := F.property.projective X

end VectorBundle

end TauCeti
