/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Coproduct
public import LogPrismatic.Crystal.VectorBundle
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# The Čech description of crystals and vector bundles

Let `S` be an object of `𝒟` such that every object `X` has a cover `X ⟶ C` with a map `S ⟶ C`. Then crystals and vector bundles on `𝒟` are the
same as modules over `𝒪 S` with a descent datum over the self-coproducts of `S` (`proofs.md`, 5.7(b) and 5.9). For vector bundles the rings `𝒪 X`
only have to be complete for ideals `J X`, and the covers faithfully flat modulo the powers of `J X`.

## Main definitions

* `isUnder S`: the property of objects of receiving a map from `S`.
* `CosimplicialRing.VectorBundleDatum R`: finite projective modules with a descent datum.
* `SelfCoproducts.toVectorBundle`: the vector bundle of a descent datum.

## Main results

* `SelfCoproducts.isEquivalence_toVectorBundle`: the case in which `S` maps to every object.
* `Crystal.equivalenceDescentDatum`, `VectorBundle.equivalenceVectorBundleDatum`: the general case.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w

variable {𝒟 : Type w} [Category.{v} 𝒟]

/-- The objects that receive a map from `S`. -/
def isUnder (S : 𝒟) : ObjectProperty 𝒟 := fun X ↦ Nonempty (S ⟶ X)

theorem isUnder.of_hom {S X Y : 𝒟} (f : X ⟶ Y) (h : isUnder S X) : isUnder S Y := h.map (· ≫ f)

/-- `S` as an object of the category of objects that receive a map from `S`. -/
abbrev isUnder.self (S : 𝒟) : (isUnder S).FullSubcategory := ⟨S, ⟨𝟙 S⟩⟩

theorem isUnder.nonempty_hom {S : 𝒟} (X : (isUnder S).FullSubcategory) : Nonempty (isUnder.self S ⟶ X) :=
  X.property.map fun f ↦ ObjectProperty.homMk f

namespace CosimplicialRing

variable {A A₁ A₂ : Type u} [CommRing A] [CommRing A₁] [CommRing A₂] (R : CosimplicialRing A A₁ A₂)

/-- The property of a module with descent datum of being finite projective. -/
abbrev IsVectorBundleDatum : ObjectProperty (DescentContext.Datum R.context) := fun D ↦ Module.Finite A D.obj ∧ Module.Projective A D.obj

/-- The category of finite projective modules with descent datum. -/
abbrev VectorBundleDatum := (R.IsVectorBundleDatum).FullSubcategory

variable {R} {𝒪 : 𝒟 ⥤ CommRingCat.{u}} {H : R.Points 𝒪} {D : DescentContext.Datum R.context}

theorem Points.Realization.isVectorBundle {F : OModule 𝒪} (r : H.Realization D F) (hF : OModule.IsCrystal 𝒪 F)
    (hD : R.IsVectorBundleDatum D) : F.IsVectorBundle := by
  obtain ⟨_, _⟩ := hD
  exact ⟨hF, fun X ↦ .equiv (r.isBaseChangeMap (H.nonempty X).some).equiv, fun X ↦ .of_equiv (r.isBaseChangeMap (H.nonempty X).some).equiv⟩

end CosimplicialRing

namespace SelfCoproducts

variable {S : 𝒟} (T : SelfCoproducts S) {𝒪 : 𝒟 ⥤ CommRingCat.{u}} (hS : ∀ X : 𝒟, Nonempty (S ⟶ X))

/-- The module of a descent datum is the value at `S` of the crystal. -/
noncomputable def evalEquiv {D : DescentContext.Datum (T.ring 𝒪).context} {F : OModule 𝒪} (r : (T.points 𝒪 hS).Realization D F) :
    D.obj ≃ₗ[𝒪.obj S] F.obj S :=
  LinearEquiv.ofBijective
    ({ toFun := r.l (𝟙 S), map_add' := map_add _, map_smul' := fun a m ↦ (map_smulₛₗ (r.l (𝟙 S)) a m).trans (congrArg (· • r.l (𝟙 S) m) (hom_id S a)) } : D.obj →ₗ[𝒪.obj S] F.obj S)
    ((IsBaseChangeMap.iff_bijective ⟨fun a b h ↦ by rwa [hom_id, hom_id] at h, fun a ↦ ⟨a, hom_id _ a⟩⟩).mp (r.isBaseChangeMap (𝟙 S)))

/-- The vector bundle of a finite projective module with descent datum. -/
noncomputable def toVectorBundle : (T.ring 𝒪).VectorBundleDatum ⥤ VectorBundle 𝒪 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (T.points 𝒪 hS).toCrystal ⋙ ObjectProperty.ι _) fun D ↦
    ((T.points 𝒪 hS).realization D.obj).isVectorBundle ((T.points 𝒪 hS).toCrystal.obj D.obj).property D.property

include hS in
theorem exists_vectorBundleDatum {F : OModule 𝒪} (hF : F.IsVectorBundle) :
    ∃ D, (T.ring 𝒪).IsVectorBundleDatum D ∧ Nonempty ((T.points 𝒪 hS).toCrystal.obj D ≅ ⟨F, hF.isCrystal⟩) := by
  obtain ⟨D, ⟨r⟩⟩ := T.exists_realization hS ⟨F, hF.isCrystal⟩
  have h1 := hF.finite S
  have h2 := hF.projective S
  exact ⟨D, ⟨.equiv (T.evalEquiv hS r).symm, .of_equiv (T.evalEquiv hS r).symm⟩, (T.points 𝒪 hS).nonempty_iso r⟩

/-- **Vector bundles are finite projective modules with descent datum**, if `S` maps to every object. -/
theorem isEquivalence_toVectorBundle : (T.toVectorBundle (𝒪 := 𝒪) hS).IsEquivalence := by
  have h0 := T.isEquivalence_toCrystal (𝒪 := 𝒪) hS
  exact
  { faithful := ⟨fun h ↦ ObjectProperty.hom_ext _ ((T.points 𝒪 hS).toCrystal.map_injective
      (ObjectProperty.hom_ext _ (congrArg (fun k ↦ k.hom) h)))⟩
    full := ⟨fun f ↦ by
      obtain ⟨g, hg⟩ := (T.points 𝒪 hS).toCrystal.map_surjective (ObjectProperty.homMk f.hom)
      exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ (congrArg (fun k ↦ k.hom) hg)⟩⟩
    essSurj := ⟨fun F ↦ by
      obtain ⟨D, hD, ⟨e⟩⟩ := T.exists_vectorBundleDatum hS F.property
      exact ⟨⟨D, hD⟩, ⟨ObjectProperty.isoMk _ ((ObjectProperty.ι _).mapIso e)⟩⟩⟩ }

end SelfCoproducts

variable {𝒪 : 𝒟 ⥤ CommRingCat.{u}} {K : MorphismProperty 𝒟} {S : 𝒟} (T : SelfCoproducts (isUnder.self S))
  (hK : ∀ X : 𝒟, ∃ (C : 𝒟) (f : X ⟶ C), K f ∧ isUnder S C)

include T hK in
/-- **Čech description of crystals** (`proofs.md`, 5.7(b)). -/
noncomputable def Crystal.equivalenceDescentDatum (HK : IsCoverClass 𝒪 K) :
    Crystal 𝒪 ≌ DescentContext.Datum (T.ring ((isUnder S).ι ⋙ 𝒪)).context :=
  have := Crystal.isEquivalence_restrict (𝒪 := 𝒪) (P := isUnder S) HK (fun f h ↦ isUnder.of_hom f h) hK
  (Crystal.restrict (isUnder S).ι).asEquivalence.trans (T.equivalence isUnder.nonempty_hom).symm

/-- The module of the descent datum of a crystal is its value at `S`. -/
theorem Crystal.nonempty_equivalenceDescentDatum_obj_iso (HK : IsCoverClass 𝒪 K) (F : Crystal 𝒪) :
    Nonempty (((Crystal.equivalenceDescentDatum T hK HK).functor.obj F).obj ≅ ModuleCat.of (𝒪.obj S) (F.obj.obj S)) := by
  let E := T.equivalence (𝒪 := (isUnder S).ι ⋙ 𝒪) isUnder.nonempty_hom
  let G : Crystal ((isUnder S).ι ⋙ 𝒪) := (Crystal.restrict (isUnder S).ι).obj F
  exact ⟨LinearEquiv.toModuleIso ((T.evalEquiv isUnder.nonempty_hom ((T.points _ isUnder.nonempty_hom).realization (E.inverse.obj G))).trans
    (OModule.appEquiv ((ObjectProperty.ι _).mapIso (E.counitIso.app G)) (isUnder.self S)))⟩

/-- **Čech description of vector bundles** (`proofs.md`, 5.9). -/
noncomputable def VectorBundle.equivalenceVectorBundleDatum {J : IdealOn 𝒪} [J.IsComplete] (HK : IsAdicCoverClass J K) :
    VectorBundle 𝒪 ≌ (T.ring ((isUnder S).ι ⋙ 𝒪)).VectorBundleDatum :=
  have := VectorBundle.isEquivalence_restrict (P := isUnder S) (𝒪 := 𝒪) (fun f h ↦ h.of_hom f) hK HK
  have := T.isEquivalence_toVectorBundle (𝒪 := (isUnder S).ι ⋙ 𝒪) isUnder.nonempty_hom
  (VectorBundle.restrict (isUnder S).ι).asEquivalence.trans (T.toVectorBundle isUnder.nonempty_hom).asEquivalence.symm

/-- The module of the descent datum of a vector bundle is its value at `S`. -/
theorem VectorBundle.nonempty_equivalenceVectorBundleDatum_obj_iso {J : IdealOn 𝒪} [J.IsComplete] (HK : IsAdicCoverClass J K)
    (F : VectorBundle 𝒪) :
    Nonempty (((VectorBundle.equivalenceVectorBundleDatum T hK HK).functor.obj F).obj.obj ≅ ModuleCat.of (𝒪.obj S) (F.obj.obj S)) := by
  have := T.isEquivalence_toVectorBundle (𝒪 := (isUnder S).ι ⋙ 𝒪) isUnder.nonempty_hom
  let E := (T.toVectorBundle (𝒪 := (isUnder S).ι ⋙ 𝒪) isUnder.nonempty_hom).asEquivalence
  let G : VectorBundle ((isUnder S).ι ⋙ 𝒪) := (VectorBundle.restrict (isUnder S).ι).obj F
  exact ⟨LinearEquiv.toModuleIso ((T.evalEquiv isUnder.nonempty_hom ((T.points _ isUnder.nonempty_hom).realization (E.inverse.obj G).obj)).trans
    (OModule.appEquiv ((ObjectProperty.ι _).mapIso (E.counitIso.app G)) (isUnder.self S)))⟩

end TauCeti
