/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Equivalence

/-!
# Functors between inserter categories

An object of Mathlib's `Inserter F G` is an object `x` with a map `F x ⟶ G x`. Tau Ceti defines F-crystals over a prism as a full
subcategory of an inserter, and we do the same for F-crystals on a category of prisms. This file has the comparison of two such
categories: if `x ↦ E x` is an equivalence on the underlying objects, and the maps `F x ⟶ G y` correspond to the maps `F' (E x) ⟶ G' (E y)`,
then the inserters are equivalent.

## Main definitions

* `CategoryTheory.Inserter.mapFunctor`: the functor between inserters given by a square of functors.

## Main results

* `CategoryTheory.Inserter.isEquivalence_lift`: the criterion, for full subcategories of objects whose map is an isomorphism.

## Mathlib

Suitable for Mathlib.
-/

@[expose] public section

namespace CategoryTheory

namespace Inserter

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] {F G : A ⥤ B} {F' G' : A' ⥤ B'}
  (E : A ⥤ A') (E' : B ⥤ B') (e : F ⋙ E' ≅ E ⋙ F') (e' : G ⋙ E' ≅ E ⋙ G')

/-- The functor between inserters given by functors on the source and the target. -/
@[simps]
def mapFunctor : Inserter F G ⥤ Inserter F' G' where
  obj x := ⟨e.inv.app x.obj ≫ E'.map x.hom ≫ e'.hom.app x.obj⟩
  map {x y} f := ⟨E.map f.hom, by
    have h1 := e.inv.naturality f.hom
    have h2 := e'.hom.naturality f.hom
    simp only [Functor.comp_map] at h1 h2
    rw [reassoc_of% h1, ← E'.map_comp_assoc, f.comm, E'.map_comp_assoc, h2, Category.assoc, Category.assoc]⟩

variable {Q : ObjectProperty (Inserter F G)} {Q' : ObjectProperty (Inserter F' G')} {P : ObjectProperty A} {P' : ObjectProperty A'}

/-- **A criterion for an equivalence of inserters.** The objects of the full subcategories `Q` and `Q'` are those with an underlying object in
`P` or `P'` and with an invertible map. -/
theorem isEquivalence_lift (hQ : ∀ x, Q x ↔ P x.obj ∧ IsIso x.hom) (hQ' : ∀ x, Q' x ↔ P' x.obj ∧ IsIso x.hom)
    (hP : ∀ x, Q x → Q' ((mapFunctor E E' e e').obj x))
    (hE : ∀ x y, P x → P y → Function.Bijective (E.map : (x ⟶ y) → (E.obj x ⟶ E.obj y)))
    (hE' : ∀ x y, P x → P y → Function.Bijective (E'.map : (F.obj x ⟶ G.obj y) → (E'.obj (F.obj x) ⟶ E'.obj (G.obj y))))
    (hiso : ∀ x, P x → ∀ h : F.obj x ⟶ G.obj x, IsIso (E'.map h) → IsIso h)
    (hsurj : ∀ x', P' x' → ∃ x, P x ∧ Nonempty (E.obj x ≅ x')) :
    (Q'.lift (Q.ι ⋙ mapFunctor E E' e e') fun x ↦ hP _ x.property).IsEquivalence where
  faithful := ⟨fun {x y f g} h ↦ ObjectProperty.hom_ext _ (hom_ext ((hE _ _ ((hQ _).mp x.property).1 ((hQ _).mp y.property).1).1
    (congrArg (fun k ↦ k.hom.hom) h)))⟩
  full := ⟨fun {x y} f ↦ by
    have hx := ((hQ _).mp x.property).1
    have hy := ((hQ _).mp y.property).1
    obtain ⟨g, hg⟩ := (hE _ _ hx hy).2 f.hom.hom
    refine ⟨ObjectProperty.homMk ⟨g, (hE' _ _ hx hy).1 ?_⟩, ObjectProperty.hom_ext _ (hom_ext hg)⟩
    have h1 : F'.map (E.map g) ≫ e.inv.app y.obj.obj ≫ E'.map y.obj.hom ≫ e'.hom.app y.obj.obj =
      (e.inv.app x.obj.obj ≫ E'.map x.obj.hom ≫ e'.hom.app x.obj.obj) ≫ G'.map (E.map g) := hg ▸ f.hom.comm
    have h2 := e.inv.naturality g
    have h3 := e'.hom.naturality g
    simp only [Functor.comp_map] at h2 h3
    rw [reassoc_of% h2, Category.assoc, Category.assoc, ← h3, cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono] at h1
    rw [E'.map_comp, E'.map_comp, h1]⟩
  essSurj := ⟨fun y ↦ by
    obtain ⟨hy, _⟩ := (hQ' _).mp y.property
    obtain ⟨x, hx, ⟨i⟩⟩ := hsurj _ hy
    obtain ⟨h, hh⟩ := (hE' x x hx hx).2 (e.hom.app x ≫ F'.map i.hom ≫ y.obj.hom ≫ G'.map i.inv ≫ e'.inv.app x)
    have h1 : IsIso h := hiso x hx h (hh ▸ inferInstance)
    refine ⟨⟨⟨h⟩, (hQ _).mpr ⟨hx, h1⟩⟩, ⟨ObjectProperty.isoMk _ (mkIso i ?_)⟩⟩
    change F'.map i.hom ≫ y.obj.hom = (e.inv.app x ≫ E'.map h ≫ e'.hom.app x) ≫ G'.map i.hom
    rw [hh]
    simp [← Functor.map_comp]⟩

end Inserter

end CategoryTheory
