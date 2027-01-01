/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.CechObject
public import LogPrismatic.Prismatic.Etale.SiteProduct
import LogPrismatic.Prismatic.Orientable

/-!
# Čech objects on the pieces of a cover

Let `U : 𝒞 ⥤ BoundedPrismCat p` be a functor, for example from log prisms to prisms, and let `F i : 𝒞 ⥤ Type` be finitely many functors. Here `F i`
stands for a piece of the base: an element of `F i` for an object `Z` says that `Z` lies over this piece. Suppose that every object `Y` has a
universal map to an object over each piece, and that these maps cover `Y`. If `S i` is a Čech object among the objects over the `i`-th piece, then
the product of the `S i` is a Čech object of `𝒞` (`proofs.md`, 9.11 and 11.9). The objects `S i` need not be related to each other.

## Main definitions

* `TauCeti.IsUniversalLift F a y`: the map `a : Y ⟶ Y'` is universal among the maps from `Y` to objects with an element of `F`.

## Main results

* `TauCeti.IsUniversalLift.existsUnique`: coproducts with an object over a piece.
* `TauCeti.IsCechObject.exists_coproduct_of_isUniversalLift`: coproducts with a Čech object over a piece exist.
* `TauCeti.IsCechObject.of_pieces`: the product of Čech objects on the pieces is a Čech object.
* `TauCeti.IsCechObject.obj_of_isEquivalence`, `TauCeti.IsCechObject.of_iso`.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
-/

@[expose] public section

universe u v w w'

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat

section Lift

variable {𝒞 : Type w} [Category.{v} 𝒞] {F : 𝒞 ⥤ Type w'}

/-- **Universal lifts**: the map `a : Y ⟶ Y'` with the element `y` of `F` at `Y'` is universal among the maps from `Y` to objects with an element
of `F`. -/
def IsUniversalLift (F : 𝒞 ⥤ Type w') {Y Y' : 𝒞} (a : Y ⟶ Y') (y : F.obj Y') : Prop :=
  ∀ (Z : 𝒞) (z : F.obj Z) (k : Y ⟶ Z), ∃! l : Y' ⟶ Z, a ≫ l = k ∧ F.map l y = z

/-- **Coproducts with an object over a piece** are coproducts over the piece with the universal lift. -/
theorem IsUniversalLift.existsUnique {Y : 𝒞} {Y' S C : F.Elements} {a : Y ⟶ Y'.obj} (ha : IsUniversalLift F a Y'.val) {i : Y' ⟶ C} {j : S ⟶ C}
    (hC : ∀ (Z : F.Elements) (k : Y' ⟶ Z) (k' : S ⟶ Z), ∃! l : C ⟶ Z, i ≫ l = k ∧ j ≫ l = k') (Z : 𝒞) (k : Y ⟶ Z) (k' : S.obj ⟶ Z) :
    ∃! l : C.obj ⟶ Z, (a ≫ i.hom) ≫ l = k ∧ j.hom ≫ l = k' := by
  let Z' : F.Elements := F.elementsMk Z (F.map k' S.val)
  obtain ⟨k₂, ⟨h1, h2⟩, h3⟩ := ha Z (F.map k' S.val) k
  obtain ⟨l, ⟨h4, h5⟩, h6⟩ := hC Z' ⟨k₂, h2⟩ ⟨k', rfl⟩
  have h4' : i.hom ≫ l.hom = k₂ := congrArg Functor.Elements.Hom.hom h4
  have h5' : j.hom ≫ l.hom = k' := congrArg Functor.Elements.Hom.hom h5
  refine ⟨l.hom, ⟨by rw [Category.assoc, h4', h1], h5'⟩, fun m ⟨h7, h8⟩ ↦ ?_⟩
  have h9 : F.map m C.val = F.map k' S.val := by rw [← j.map_val, ← h8, F.map_comp_apply]
  refine congrArg Functor.Elements.Hom.hom (h6 (⟨m, h9⟩ : C ⟶ Z') ⟨Functor.Elements.hom_ext (h3 _ ⟨?_, ?_⟩), Functor.Elements.hom_ext h8⟩)
  · exact (Category.assoc _ _ _).symm.trans h7
  · exact (i ≫ (⟨m, h9⟩ : C ⟶ Z')).map_val

end Lift

variable {p : ℕ} [Fact p.Prime] {𝒞 : Type w} [Category.{v} 𝒞]

namespace IsCechObject

/-- Čech objects only depend on the functor to prisms up to isomorphism. -/
theorem of_iso {U U' : 𝒞 ⥤ BoundedPrismCat.{u} p} {S : 𝒞} (hS : IsCechObject U S) (e : U ≅ U') : IsCechObject U' S where
  isOrientable := isOrientable_of_hom (e.hom.app S) hS.isOrientable
  exists_coproduct Y hY := by
    obtain ⟨C, f, g, hf, H⟩ := hS.exists_coproduct Y (isOrientable_of_hom (e.inv.app Y) hY)
    refine ⟨C, f, g, ?_, H⟩
    change isCover p (U'.map f)
    rw [← NatIso.naturality_1 e f]
    exact (isCover p).comp_mem _ _ (isCover_of_isIso _) ((isCover p).comp_mem _ _ hf (isCover_of_isIso _))

/-- The image of a Čech object under an equivalence. -/
theorem obj_of_isEquivalence {𝒟 : Type*} [Category* 𝒟] {U : 𝒞 ⥤ BoundedPrismCat.{u} p} (E : 𝒟 ⥤ 𝒞) [E.IsEquivalence] {S : 𝒟}
    (hS : IsCechObject (E ⋙ U) S) : IsCechObject U (E.obj S) :=
  (hS.of_isEquivalence E.inv (E.asEquivalence.unitIso.symm.app S)).of_iso
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.asEquivalence.counitIso U ≪≫ U.leftUnitor)

/-- **The coproduct with a Čech object over a piece** exists and lies over the piece (`proofs.md`, 9.11 and 11.9 (b)). The map from `Y` to it is the
universal lift followed by a cover. -/
theorem exists_coproduct_of_isUniversalLift {U : 𝒞 ⥤ BoundedPrismCat.{u} p} {F : 𝒞 ⥤ Type w'} {S : F.Elements}
    (hS : IsCechObject (Functor.Elements.π F ⋙ U) S) {Y : 𝒞} (hY : (U.obj Y).prism.IsOrientable) {Y' : F.Elements} {a : Y ⟶ Y'.obj}
    (ha : IsUniversalLift F a Y'.val) : ∃ (C : F.Elements) (b : Y' ⟶ C) (j : S ⟶ C), isCover p (U.map b.hom) ∧
      ∀ (Z : 𝒞) (k : Y ⟶ Z) (k' : S.obj ⟶ Z), ∃! l : C.obj ⟶ Z, (a ≫ b.hom) ≫ l = k ∧ j.hom ≫ l = k' :=
  let ⟨C, b, j, hb, hC⟩ := hS.exists_coproduct Y' (isOrientable_of_hom (U.map a) hY)
  ⟨C, b, j, hb, ha.existsUnique hC⟩

variable {U : 𝒞 ⥤ BoundedPrismCat.{u} p} [HasFiniteProducts 𝒞] [PreservesFiniteProducts U] [U.ReflectsIsomorphisms] [HasFlatPushouts U]
  [HasEpiProjections U] {ι : Type} [Finite ι] {F : ι → 𝒞 ⥤ Type w'}

/-- **Čech objects on the pieces of a cover** give a Čech object, their product (`proofs.md`, 9.11 and 11.9 (a)). -/
theorem of_pieces (H : ∀ Y : 𝒞, ∃ (Y' : ∀ i, (F i).Elements) (a : ∀ i, Y ⟶ (Y' i).obj),
      isCover p (BoundedPrismCat.lift fun i ↦ U.map (a i)) ∧ ∀ i, IsUniversalLift (F i) (a i) (Y' i).val)
    {S : ∀ i, (F i).Elements} (hS : ∀ i, IsCechObject (Functor.Elements.π (F i) ⋙ U) (S i)) {P : 𝒞} {π : ∀ i, P ⟶ (S i).obj}
    (hP : IsLimit (Fan.mk P π)) : IsCechObject U P where
  isOrientable := by
    have h1 := isLimitFanMkObjOfIsLimit U _ _ hP
    exact isOrientable_of_hom (h1.conePointUniqueUpToIso (isLimitPi fun i ↦ U.obj (S i).obj)).inv
      (isOrientable_pi fun i ↦ (hS i).isOrientable)
  exists_coproduct Y hY := by
    obtain ⟨Y', a, ha, ha'⟩ := H Y
    choose C b c hb hC using fun i ↦ (hS i).exists_coproduct_of_isUniversalLift hY (ha' i)
    have h1 : isCover p (BoundedPrismCat.lift fun i ↦ U.map (a i ≫ (b i).hom)) := by
      have h2 := isCover_lift_comp ha hb
      rwa [show (fun i ↦ U.map (a i) ≫ U.map (b i).hom) = fun i ↦ U.map (a i ≫ (b i).hom) from funext fun i ↦ (U.map_comp _ _).symm] at h2
    let D : 𝒞 := ∏ᶜ fun i ↦ (C i).obj
    let hD : IsLimit (Fan.mk D fun i ↦ Pi.π (fun i ↦ (C i).obj) i) := productIsProduct fun i ↦ (C i).obj
    refine ⟨D, Fan.IsLimit.lift hD fun i ↦ a i ≫ (b i).hom, Fan.IsLimit.lift hD fun i ↦ π i ≫ (c i).hom,
      prismCover_of_isLimit U hD h1 (Fan.IsLimit.fac hD _), ?_⟩
    exact existsUnique_of_isLimit U hP hD hC (Fan.IsLimit.fac hD _) (Fan.IsLimit.fac hD _)

end IsCechObject

end TauCeti
