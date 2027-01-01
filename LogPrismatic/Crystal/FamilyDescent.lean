/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.FiberDescent
public import LogPrismatic.Crystal.Product

/-!
# Descent of crystals along covering families

Let `P` be a property of objects of `𝒟`. In `LogPrismatic.Crystal.Extension` crystals are extended from the objects with property `P` if every
object `X` has a cover `X ⟶ C` with `P C`. Here it is enough that every object `X` has a cover `X ⟶ C` such that `C` is a finite product of
objects with property `P`. In geometric terms: every `X` has a finite covering family by objects with property `P`.

This is applied to the property that `F X` is not empty, for a functor `F` from `𝒟` to sets. For `F X = Σ i, F i X` a crystal on the category of
elements of `F` is a family of crystals on the categories of elements of the `F i`, and a descent datum is a family of isomorphisms on the
categories of elements of the `F i × F j` with a cocycle condition (`proofs.md`, 11.6 and 11.10 (c)).

## Main definitions

* `IsFamilyCovered 𝒪 K P`: every object has a cover by a finite product of objects with property `P`.

## Main results

* `Crystal.isEquivalence_restrict_of_isFamilyCovered`, and the same for `VectorBundle` and `FCrystal`.
* `Fiber.isEquivalence_crystalToDatum_of_isFamilyCovered`, and the same for vector bundles and F-crystals.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2. No prisms occur.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w t

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 L : 𝒟 ⥤ CommRingCat.{u}} {K : MorphismProperty 𝒟} {P : ObjectProperty 𝒟}

/-- The objects that are finite products of objects with property `P`, as far as the rings `𝒪 X` can see. -/
def productsOf (𝒪 : 𝒟 ⥤ CommRingCat.{u}) (P : ObjectProperty 𝒟) : ObjectProperty 𝒟 := fun X ↦
  ∃ (ι : Type) (_ : Finite ι) (C : ι → 𝒟) (q : ∀ i, X ⟶ C i), (∀ i, P (C i)) ∧ IsProductFamily 𝒪 q

/-- Every object has a cover by a finite product of objects with property `P`. -/
def IsFamilyCovered (𝒪 : 𝒟 ⥤ CommRingCat.{u}) (K : MorphismProperty 𝒟) (P : ObjectProperty 𝒟) : Prop :=
  ∀ X : 𝒟, ∃ (C : 𝒟) (f : X ⟶ C), K f ∧ productsOf 𝒪 P C

theorem IsProductFamily.of_isPushout {ι : Type} {X : 𝒟} {C : ι → 𝒟} {q : ∀ i, X ⟶ C i} (H : IsProductFamily 𝒪 q) {Y : 𝒟} (g : X ⟶ Y) :
    ∃ (D : ι → 𝒟) (_ : ∀ i, C i ⟶ D i) (r : ∀ i, Y ⟶ D i), IsProductFamily 𝒪 r := by
  obtain ⟨D, h, r, sq, -⟩ := H g
  refine ⟨D, h, r, fun {Z} g' ↦ ?_⟩
  obtain ⟨E, h', r', sq', hb⟩ := H (g ≫ g')
  have w (i : ι) : q i ≫ h' i = g ≫ g' ≫ r' i := (sq' i).w.trans (Category.assoc _ _ _)
  refine ⟨E, fun i ↦ (sq i).desc (h' i) (g' ≫ r' i) (w i), r', fun i ↦ ?_, hb⟩
  exact (IsPushout.of_left (by rw [(sq i).inl_desc]; exact (sq' i).flip) ((sq i).inr_desc _ _ _).symm (sq i).flip).flip

variable (hP : ∀ {X Y : 𝒟}, (X ⟶ Y) → P X → P Y)

include hP in
theorem productsOf.of_hom {X Y : 𝒟} (f : X ⟶ Y) (h : productsOf 𝒪 P X) : productsOf 𝒪 P Y := by
  obtain ⟨ι, hι, C, q, hC, hq⟩ := h
  obtain ⟨D, c, r, hr⟩ := hq.of_isPushout f
  exact ⟨ι, hι, D, r, fun i ↦ hP (c i) (hC i), hr⟩

theorem IsFamilyCovered.level {K : MorphismProperty 𝒟} (hK : IsFamilyCovered 𝒪 K P) (J : IdealOn 𝒪) (n : ℕ) :
    IsFamilyCovered (J.level n) K P := fun X ↦ by
  obtain ⟨C, f, hf, ι, hι, D, q, hD, hq⟩ := hK X
  exact ⟨C, f, hf, ι, hι, D, q, hD, hq.level J n⟩

theorem le_productsOf : P ≤ productsOf 𝒪 P := fun X hX ↦ ⟨Unit, inferInstance, fun _ ↦ X, fun _ ↦ 𝟙 X, fun _ ↦ hX, fun {Y} g ↦
  ⟨fun _ ↦ Y, fun _ ↦ g, fun _ ↦ 𝟙 Y, fun _ ↦ IsPushout.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩, by
    refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨y (), funext fun _ ↦ ?_⟩⟩
    · have h1 := congrFun h ()
      simpa using h1
    · simp⟩⟩

/-! ### Products of objects with property `P` -/

section

variable (𝒪 P)

/-- The property `P` on the full subcategory of the finite products of objects with property `P`. -/
abbrev onProducts : ObjectProperty (productsOf 𝒪 P).FullSubcategory := P.inverseImage (productsOf 𝒪 P).ι

/-- The objects with property `P`, as objects of the category of the products of such objects. -/
def toOnProducts : P.FullSubcategory ⥤ (onProducts 𝒪 P).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ιOfLE le_productsOf) fun X ↦ X.property

instance : (toOnProducts 𝒪 P).IsEquivalence where
  faithful := ⟨fun h ↦ ObjectProperty.hom_ext _ (congrArg (fun k ↦ k.hom.hom) h)⟩
  full := ⟨fun f ↦ ⟨ObjectProperty.homMk f.hom.hom, rfl⟩⟩
  essSurj := ⟨fun X ↦ ⟨⟨X.obj.obj, X.property⟩, ⟨Iso.refl _⟩⟩⟩

end

include hP in
theorem isProductCovered_onProducts : IsProductCovered ((productsOf 𝒪 P).ι ⋙ 𝒪) (onProducts 𝒪 P) := fun X ↦ by
  obtain ⟨ι, hι, C, q, hC, hq⟩ := X.property
  refine ⟨ι, hι, fun i ↦ ⟨C i, le_productsOf _ (hC i)⟩, fun i ↦ ObjectProperty.homMk (q i), hC, fun {Y} g ↦ ?_⟩
  obtain ⟨D, h, r, sq, hb⟩ := hq g.hom
  refine ⟨fun i ↦ ⟨D i, le_productsOf _ (hP (h i) (hC i))⟩, fun i ↦ ObjectProperty.homMk (h i), fun i ↦ ObjectProperty.homMk (r i), fun i ↦ ?_, hb⟩
  exact IsPushout.of_map (productsOf 𝒪 P).ι (ObjectProperty.hom_ext _ (sq i).w) (sq i)

/-! ### Descent -/

include hP

/-- **Descent for crystals** along covering families, for faithfully flat covers. -/
theorem Crystal.isEquivalence_restrict_of_isFamilyCovered (hK : IsFamilyCovered 𝒪 K P) (HK : IsCoverClass 𝒪 K) :
    (Crystal.restrict (𝒪 := 𝒪) P.ι).IsEquivalence := by
  have h1 := Crystal.isEquivalence_restrict (𝒪 := 𝒪) (P := productsOf 𝒪 P) HK (fun f h ↦ h.of_hom hP f) hK
  have h2 := Crystal.isEquivalence_restrict_of_isProductCovered (𝒪 := (productsOf 𝒪 P).ι ⋙ 𝒪) (onProducts 𝒪 P) (fun f h ↦ hP f.hom h)
    (isProductCovered_onProducts hP)
  have h3 := Crystal.isEquivalence_restrict_of_isEquivalence (𝒪 := (onProducts 𝒪 P).ι ⋙ (productsOf 𝒪 P).ι ⋙ 𝒪) (toOnProducts 𝒪 P)
  have h4 := Functor.isEquivalence_trans (Crystal.restrict (𝒪 := (productsOf 𝒪 P).ι ⋙ 𝒪) (onProducts 𝒪 P).ι) (Crystal.restrict (𝒪 := (onProducts 𝒪 P).ι ⋙ (productsOf 𝒪 P).ι ⋙ 𝒪) (toOnProducts 𝒪 P))
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ (Crystal.restrict (𝒪 := 𝒪) (productsOf 𝒪 P).ι) _ h1 h4

/-- **Descent for vector bundles** along covering families, for complete rings. -/
theorem VectorBundle.isEquivalence_restrict_of_isFamilyCovered (hK : IsFamilyCovered 𝒪 K P) {J : IdealOn 𝒪} [J.IsComplete]
    (HK : IsAdicCoverClass J K) : (VectorBundle.restrict (𝒪 := 𝒪) P.ι).IsEquivalence := by
  have h1 := VectorBundle.isEquivalence_restrict (𝒪 := 𝒪) (P := productsOf 𝒪 P) (fun f h ↦ h.of_hom hP f) hK HK
  have h2 := VectorBundle.isEquivalence_restrict_of_isProductCovered (𝒪 := (productsOf 𝒪 P).ι ⋙ 𝒪) (onProducts 𝒪 P) (fun f h ↦ hP f.hom h)
    (isProductCovered_onProducts hP)
  have h3 := VectorBundle.isEquivalence_restrict_of_isEquivalence (𝒪 := (onProducts 𝒪 P).ι ⋙ (productsOf 𝒪 P).ι ⋙ 𝒪) (toOnProducts 𝒪 P)
  have h4 := Functor.isEquivalence_trans (VectorBundle.restrict (𝒪 := (productsOf 𝒪 P).ι ⋙ 𝒪) (onProducts 𝒪 P).ι)
    (VectorBundle.restrict (𝒪 := (onProducts 𝒪 P).ι ⋙ (productsOf 𝒪 P).ι ⋙ 𝒪) (toOnProducts 𝒪 P))
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ (VectorBundle.restrict (𝒪 := 𝒪) (productsOf 𝒪 P).ι) _ h1 h4

/-- **Descent for F-crystals** along covering families. -/
theorem FCrystal.isEquivalence_restrict_of_isFamilyCovered (hK : IsFamilyCovered 𝒪 K P) {J I : IdealOn 𝒪} [J.IsComplete]
    (HK : IsAdicCoverClass J K) (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L) (hα : I.IsAway α) (hI : ∀ X, Function.Injective (α.app X).hom) :
    (FCrystal.restrict (φ := φ) (α := α) P.ι).IsEquivalence := by
  let ι₁ := (productsOf 𝒪 P).ι
  let ι₂ := (onProducts 𝒪 P).ι
  have h1 := FCrystal.isEquivalence_restrict (φ := φ) (P := productsOf 𝒪 P) HK (fun f h ↦ h.of_hom hP f) hK hα hI
  have h0 : IsProductCovered (ι₁ ⋙ 𝒪) (onProducts 𝒪 P) := isProductCovered_onProducts hP
  have h2 := FCrystal.isEquivalence_restrict_of_isProductCovered (𝒪 := ι₁ ⋙ 𝒪) (L := ι₁ ⋙ L) (onProducts 𝒪 P) (fun f h ↦ hP f.hom h)
    h0 (h0.of_isAway (I := I.restrict ι₁) (α := Functor.whiskerLeft ι₁ α) (fun X ↦ hα X.obj) fun X ↦ hI X.obj)
    (Functor.whiskerLeft ι₁ φ) (Functor.whiskerLeft ι₁ α)
  have h3 := FCrystal.isEquivalence_restrict_of_isEquivalence (𝒪 := ι₂ ⋙ ι₁ ⋙ 𝒪) (L := ι₂ ⋙ ι₁ ⋙ L) (toOnProducts 𝒪 P)
    (Functor.whiskerLeft ι₂ (Functor.whiskerLeft ι₁ φ)) (Functor.whiskerLeft ι₂ (Functor.whiskerLeft ι₁ α))
  have h4 := Functor.isEquivalence_trans (FCrystal.restrict (φ := Functor.whiskerLeft ι₁ φ) (α := Functor.whiskerLeft ι₁ α) ι₂)
    (FCrystal.restrict (φ := Functor.whiskerLeft ι₂ (Functor.whiskerLeft ι₁ φ)) (α := Functor.whiskerLeft ι₂ (Functor.whiskerLeft ι₁ α))
      (toOnProducts 𝒪 P))
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ (FCrystal.restrict (φ := φ) (α := α) ι₁) _ h1 h4

namespace Fiber

omit hP

variable (F : 𝒟 ⥤ Type t) (hK : IsFamilyCovered 𝒪 K (isInhabited F))
include hK

/-- **Descent of crystals along `F`** (`proofs.md`, 11.6): every object has a finite covering family by objects `C` with `F C` not empty. -/
theorem isEquivalence_crystalToDatum_of_isFamilyCovered (HK : IsCoverClass 𝒪 K) : (crystalToDatum F (𝒪 := 𝒪)).IsEquivalence :=
  have := Crystal.isEquivalence_restrict_of_isFamilyCovered (fun f h ↦ h.of_hom f) hK HK
  have := isEquivalence_toDatum (F := F) (𝒪 := 𝒪) (P := OModule.IsCrystal _)
    (Q := OModule.IsCrystal (Functor.Elements.π F ⋙ 𝒪)) fun _ ↦ isCrystal_restrict_iff
  Functor.isEquivalence_trans _ _

/-- **Descent of vector bundles along `F`** (`proofs.md`, 11.6). -/
theorem isEquivalence_vectorBundleToDatum_of_isFamilyCovered {J : IdealOn 𝒪} [J.IsComplete] (HK : IsAdicCoverClass J K) :
    (vectorBundleToDatum F (𝒪 := 𝒪)).IsEquivalence :=
  have := VectorBundle.isEquivalence_restrict_of_isFamilyCovered (fun f h ↦ h.of_hom f) hK HK
  have := isEquivalence_toDatum (F := F) (𝒪 := 𝒪) (P := OModule.IsVectorBundle)
    (Q := OModule.IsVectorBundle (𝒪 := Functor.Elements.π F ⋙ 𝒪)) fun _ ↦ isVectorBundle_restrict_iff
  Functor.isEquivalence_trans _ _

/-- **Descent of F-crystals along `F`** (`proofs.md`, 11.6). -/
theorem isEquivalence_fCrystalToDatum_of_isFamilyCovered (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L) {J I : IdealOn 𝒪} [J.IsComplete]
    (HK : IsAdicCoverClass J K) (hα : I.IsAway α) (hI : ∀ X, Function.Injective (α.app X).hom) :
    (fCrystalToDatum F φ α).IsEquivalence :=
  have := FCrystal.isEquivalence_restrict_of_isFamilyCovered (fun f h ↦ h.of_hom f) hK HK φ α hα hI
  have := isEquivalence_toFDatum (F := F) φ α
  Functor.isEquivalence_trans _ _

end Fiber

end TauCeti
