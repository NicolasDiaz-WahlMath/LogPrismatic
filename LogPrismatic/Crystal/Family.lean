/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Disjoint
import LogPrismatic.Crystal.Inserter

/-!
# Families of crystals

Let `F i` and `G` be functors from `𝒟` to sets with a bijection `Σ i, F i X → G X`, and let `E i` be equivalences from categories `𝒞 i` to the
categories of elements of the `F i`. Then crystals on the elements of `G` are families of crystals on the `𝒞 i`. This holds for crystals of modules, for
vector bundles and for F-crystals. Homomorphisms of modules on the elements of `G` are families of homomorphisms.

In the application the `𝒞 i` are the categories of log prisms over the members of a cover, or over their fibre products. So the descent data for a
cover are families of crystals `𝓕 i` with isomorphisms `ε i j` (`proofs.md`, 11.10 (c)).

## Main definitions

* `Fiber.member E η i`: the functor from `𝒞 i` to the elements of `G`.

## Main results

* `Fiber.bijective_restrict_member`: homomorphisms of modules are families of homomorphisms.
* `Fiber.isEquivalence_crystal_member`, `Fiber.isEquivalence_vectorBundle_member`, `Fiber.isEquivalence_fCrystal_member`.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2. No prisms occur.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v v' w w' t

/-- Restricting F-crystals in two steps, first along `P` and then to the members of a family. The functors `R i` are any functors equal to the
composites, so that no large functors have to be compared when this is applied. -/
theorem FCrystal.isEquivalence_pi_of_comp {𝒟 : Type*} [Category* 𝒟] {𝒪 L : 𝒟 ⥤ CommRingCat.{u}} (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L) {𝒟' : Type*} [Category* 𝒟'] (P : 𝒟' ⥤ 𝒟)
    {ι : Type*} {E : ι → Type*} [∀ i, Category* (E i)] (G : ∀ i, E i ⥤ 𝒟') {R : ∀ i, E i ⥤ 𝒟} (hR : ∀ i, G i ⋙ P = R i) (h1 : (FCrystal.restrict (φ := φ) (α := α) P).IsEquivalence)
    (h2 : (Functor.pi' fun i ↦ FCrystal.restrict (φ := Functor.whiskerLeft P φ) (α := Functor.whiskerLeft P α) (G i)).IsEquivalence) :
    (Functor.pi' fun i ↦ FCrystal.restrict (φ := φ) (α := α) (R i)).IsEquivalence := by
  obtain rfl := funext hR
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 h2

namespace Fiber

/-- An equivalence to a product of categories restricts to full subcategories. -/
theorem isEquivalence_pi_lift {κ : Type*} {A : Type*} [Category* A] {B : κ → Type*} [∀ i, Category* (B i)] (S : A ⥤ ∀ i, B i) [S.IsEquivalence]
    {P : ObjectProperty A} {Q : ∀ i, ObjectProperty (B i)} [P.IsClosedUnderIsomorphisms] [∀ i, (Q i).IsClosedUnderIsomorphisms]
    (h : ∀ x, P x ↔ ∀ i, Q i (S.obj x i)) :
    (Functor.pi' fun i ↦ (Q i).lift (P.ι ⋙ S ⋙ Pi.eval B i) fun x ↦ (h x.obj).mp x.property i).IsEquivalence where
  faithful := ⟨fun {x y f g} e ↦ ObjectProperty.hom_ext _ (S.map_injective (funext fun i ↦ congrArg (fun k ↦ (k i).hom) e))⟩
  full := ⟨fun {x y} f ↦ by
    obtain ⟨g, hg⟩ := S.map_surjective (X := x.obj) (Y := y.obj) fun i ↦ (f i).hom
    exact ⟨ObjectProperty.homMk g, funext fun i ↦ ObjectProperty.hom_ext _ (congrFun hg i)⟩⟩
  essSurj := ⟨fun y ↦ by
    let y' : ∀ i, B i := fun i ↦ (y i).obj
    let e : S.obj (S.objPreimage y') ≅ y' := S.objObjPreimageIso y'
    exact ⟨⟨S.objPreimage y', (h _).mpr fun i ↦ (Q i).prop_of_iso (Pi.isoApp e i).symm (y i).property⟩,
      ⟨Pi.isoMk fun i ↦ ObjectProperty.isoMk _ (Pi.isoApp e i)⟩⟩⟩

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 L : 𝒟 ⥤ CommRingCat.{u}} {κ : Type t} {F : κ → 𝒟 ⥤ Type t}

theorem isEquivalence_crystal_sigma :
    (Functor.pi' fun i ↦ Crystal.restrict (𝒪 := Functor.Elements.π (sigma F) ⋙ 𝒪) (sigmaι F i).mapElements).IsEquivalence :=
  have := isEquivalence_sigmaRestrict (𝒪 := 𝒪) (F := F)
  isEquivalence_pi_lift (sigmaRestrict (𝒪 := 𝒪) F) fun _ ↦ isCrystal_iff_sigma

theorem isEquivalence_vectorBundle_sigma :
    (Functor.pi' fun i ↦ VectorBundle.restrict (𝒪 := Functor.Elements.π (sigma F) ⋙ 𝒪) (sigmaι F i).mapElements).IsEquivalence :=
  have := isEquivalence_sigmaRestrict (𝒪 := 𝒪) (F := F)
  isEquivalence_pi_lift (sigmaRestrict (𝒪 := 𝒪) F) fun _ ↦ isVectorBundle_iff_sigma

/-- F-crystals on the elements of `sigma F` are families of F-crystals. -/
theorem isEquivalence_fCrystal_sigma (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L) :
    (Functor.pi' fun i ↦ FCrystal.restrict (φ := Functor.whiskerLeft (Functor.Elements.π (sigma F)) φ)
      (α := Functor.whiskerLeft (Functor.Elements.π (sigma F)) α) (sigmaι F i).mapElements).IsEquivalence := by
  have h𝒪 := isEquivalence_sigmaRestrict (𝒪 := 𝒪) (F := F)
  have hL := isEquivalence_sigmaRestrict (𝒪 := L) (F := F)
  let φ' := Functor.whiskerLeft (Functor.Elements.π (sigma F)) φ
  let α' := Functor.whiskerLeft (Functor.Elements.π (sigma F)) α
  let φi (i : κ) := Functor.whiskerLeft (Functor.Elements.π (F i)) φ
  let αi (i : κ) := Functor.whiskerLeft (Functor.Elements.π (F i)) α
  let F' : (∀ i, OModule (Functor.Elements.π (F i) ⋙ 𝒪)) ⥤ ∀ i, OModule (Functor.Elements.π (F i) ⋙ L) :=
    Functor.pi fun i ↦ OModule.baseChange (φi i ≫ αi i)
  let G' : (∀ i, OModule (Functor.Elements.π (F i) ⋙ 𝒪)) ⥤ ∀ i, OModule (Functor.Elements.π (F i) ⋙ L) :=
    Functor.pi fun i ↦ OModule.baseChange (αi i)
  let e : OModule.baseChange (φ' ≫ α') ⋙ sigmaRestrict F ≅ sigmaRestrict F ⋙ F' := NatIso.ofComponents fun M ↦ Pi.isoMk fun i ↦ Iso.refl _
  let e' : OModule.baseChange α' ⋙ sigmaRestrict F ≅ sigmaRestrict F ⋙ G' := NatIso.ofComponents fun M ↦ Pi.isoMk fun i ↦ Iso.refl _
  let Q' : ObjectProperty (Inserter F' G') := fun x ↦ (∀ i, (x.obj i).IsVectorBundle) ∧ IsIso x.hom
  have hP (x : Inserter (OModule.baseChange (φ' ≫ α')) (OModule.baseChange α')) (hx : OModule.IsFCrystal φ' α' x) :
      Q' ((Inserter.mapFunctor _ _ e e').obj x) := by
    have := hx.2
    refine ⟨isVectorBundle_iff_sigma.mp hx.1, ?_⟩
    change IsIso (e.inv.app x.obj ≫ (sigmaRestrict F).map x.hom ≫ e'.hom.app x.obj)
    infer_instance
  have h1 := Inserter.isEquivalence_lift (sigmaRestrict (𝒪 := 𝒪) F) (sigmaRestrict (𝒪 := L) F) e e' (Q := OModule.IsFCrystal φ' α') (Q' := Q')
    (P := OModule.IsVectorBundle) (P' := fun x ↦ ∀ i, (x i).IsVectorBundle) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) hP
    (fun x y _ _ ↦ Functor.FullyFaithful.map_bijective (.ofFullyFaithful _) x y) (fun x y _ _ ↦ Functor.FullyFaithful.map_bijective (.ofFullyFaithful _) _ _)
    (fun _ _ h _ ↦ isIso_of_reflects_iso h (sigmaRestrict F)) fun x hx ↦ by
      let i : (sigmaRestrict F).obj ((sigmaRestrict F).objPreimage x) ≅ x := (sigmaRestrict F).objObjPreimageIso x
      exact ⟨_, isVectorBundle_iff_sigma.mpr fun j ↦ (hx j).of_iso (Pi.isoApp i j).symm, ⟨i⟩⟩
  -- the objects with an isomorphism in the product are families of F-crystals
  let T : Q'.FullSubcategory ⥤ ∀ i, FCrystal (φi i) (αi i) := Functor.pi' fun i ↦ {
    obj := fun x ↦ ⟨⟨x.obj.hom i⟩, x.property.1 i, have := x.property.2; inferInstanceAs (IsIso ((Pi.eval _ i).map x.obj.hom))⟩
    map := fun f ↦ ObjectProperty.homMk ⟨f.hom.hom i, congrFun f.hom.comm i⟩ }
  have h2 : T.IsEquivalence := {
    faithful := ⟨fun {x y f g} h ↦ ObjectProperty.hom_ext _ (Inserter.hom_ext (funext fun i ↦ congrArg (fun k ↦ (k i).hom.hom) h))⟩
    full := ⟨fun {x y} f ↦ ⟨ObjectProperty.homMk ⟨fun i ↦ (f i).hom.hom, funext fun i ↦ (f i).hom.comm⟩, rfl⟩⟩
    essSurj := ⟨fun y ↦ ⟨⟨⟨fun i ↦ (y i).obj.hom⟩, fun i ↦ (y i).property.1, by
      have (i : κ) := (y i).property.2
      exact ⟨fun i ↦ inv (y i).obj.hom, funext fun i ↦ IsIso.hom_inv_id (y i).obj.hom, funext fun i ↦ IsIso.inv_hom_id (y i).obj.hom⟩⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ T h1 h2

/-! ### Categories equivalent to the categories of elements -/

variable {G : 𝒟 ⥤ Type t} {𝒞 : κ → Type w'} [∀ i, Category.{v'} (𝒞 i)] (E : ∀ i, 𝒞 i ⥤ (F i).Elements) (η : sigma F ⟶ G)

/-- The functor from `𝒞 i` to the category of elements of `G`. -/
abbrev member (i : κ) : 𝒞 i ⥤ G.Elements := E i ⋙ (sigmaι F i ≫ η).mapElements

variable [∀ i, (E i).IsEquivalence] (hη : ∀ X, Function.Bijective (η.app X))
include hη

/-- **Homomorphisms of modules on the elements of `G` are families of homomorphisms.** -/
theorem bijective_restrict_member (N M : OModule (Functor.Elements.π G ⋙ 𝒪)) :
    Function.Bijective fun (f : N ⟶ M) i ↦ (OModule.restrict (𝒪 := Functor.Elements.π G ⋙ 𝒪) (member E η i)).map f := by
  have := isEquivalence_mapElements η hη
  have := isEquivalence_sigmaRestrict (𝒪 := 𝒪) (F := F)
  have h1 := OModule.bijective_restrict (𝒪 := Functor.Elements.π G ⋙ 𝒪) η.mapElements N M
  have h2 := Functor.FullyFaithful.map_bijective (.ofFullyFaithful (sigmaRestrict (𝒪 := 𝒪) F))
    ((OModule.restrict (𝒪 := Functor.Elements.π G ⋙ 𝒪) η.mapElements).obj N) ((OModule.restrict (𝒪 := Functor.Elements.π G ⋙ 𝒪) η.mapElements).obj M)
  have h3 := Function.Bijective.piMap fun i ↦ OModule.bijective_restrict (𝒪 := Functor.Elements.π (F i) ⋙ 𝒪) (E i)
    ((sigmaRestrict (𝒪 := 𝒪) F).obj ((OModule.restrict (𝒪 := Functor.Elements.π G ⋙ 𝒪) η.mapElements).obj N) i)
    ((sigmaRestrict (𝒪 := 𝒪) F).obj ((OModule.restrict (𝒪 := Functor.Elements.π G ⋙ 𝒪) η.mapElements).obj M) i)
  exact h3.comp (h2.comp h1)

/-- **Crystals on the elements of `G` are families of crystals.** -/
theorem isEquivalence_crystal_member :
    (Functor.pi' fun i ↦ Crystal.restrict (𝒪 := Functor.Elements.π G ⋙ 𝒪) (member E η i)).IsEquivalence := by
  have := isEquivalence_mapElements η hη
  have h1 := Crystal.isEquivalence_restrict_of_isEquivalence (𝒪 := Functor.Elements.π G ⋙ 𝒪) η.mapElements
  have h2 := isEquivalence_crystal_sigma (𝒪 := 𝒪) (F := F)
  have h3 : (Functor.pi fun i ↦ Crystal.restrict (𝒪 := Functor.Elements.π (F i) ⋙ 𝒪) (E i)).IsEquivalence := inferInstance
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h2 h3)

/-- **Vector bundles on the elements of `G` are families of vector bundles.** -/
theorem isEquivalence_vectorBundle_member :
    (Functor.pi' fun i ↦ VectorBundle.restrict (𝒪 := Functor.Elements.π G ⋙ 𝒪) (member E η i)).IsEquivalence := by
  have := isEquivalence_mapElements η hη
  have h1 := VectorBundle.isEquivalence_restrict_of_isEquivalence (𝒪 := Functor.Elements.π G ⋙ 𝒪) η.mapElements
  have h2 := isEquivalence_vectorBundle_sigma (𝒪 := 𝒪) (F := F)
  have h3 : (Functor.pi fun i ↦ VectorBundle.restrict (𝒪 := Functor.Elements.π (F i) ⋙ 𝒪) (E i)).IsEquivalence := inferInstance
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h2 h3)

/-- **F-crystals on the elements of `G` are families of F-crystals.** -/
theorem isEquivalence_fCrystal_member (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L) :
    (Functor.pi' fun i ↦ FCrystal.restrict (φ := Functor.whiskerLeft (Functor.Elements.π G) φ)
      (α := Functor.whiskerLeft (Functor.Elements.π G) α) (member E η i)).IsEquivalence := by
  have := isEquivalence_mapElements η hη
  have h1 := FCrystal.isEquivalence_restrict_of_isEquivalence (𝒪 := Functor.Elements.π G ⋙ 𝒪) η.mapElements
    (Functor.whiskerLeft (Functor.Elements.π G) φ) (Functor.whiskerLeft (Functor.Elements.π G) α)
  have h2 := isEquivalence_fCrystal_sigma (F := F) φ α
  have h3 : (Functor.pi fun i ↦ FCrystal.restrict (φ := Functor.whiskerLeft (Functor.Elements.π (F i)) φ)
    (α := Functor.whiskerLeft (Functor.Elements.π (F i)) α) (E i)).IsEquivalence := inferInstance
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h2 h3)

end Fiber

end TauCeti
