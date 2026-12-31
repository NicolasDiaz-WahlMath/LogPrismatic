/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.EqToHom

/-!
# Descent data

Let `C → C₁ → C₂` be the start of a cosimplicial category, for example modules over a cosimplicial
ring. A descent datum on an object `X` of `C` is an isomorphism between its two base changes to `C₁`
that satisfies the cocycle condition in `C₂`. For the cocycle condition one only needs, for `i < j`, the
base change of a morphism `p₀ X ⟶ p₁ Y` along the edge `(i, j)`, as a morphism `w i X ⟶ w j Y` between
the base changes along the vertices. This is how the notion is formulated here, so that the edges need
not define functors `C₁ ⥤ C₂`.

## Main definitions

* `DescentContext`, `DescentContext.Datum`: the category of objects with descent datum.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2. This file is category theory without modules.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe v v₁ v₂ v' v₁' v₂' w w₁ w₂ w' w₁' w₂'

/-- The base changes along the vertices and the edges of a cosimplicial object, in degrees `≤ 2`. -/
structure DescentContext (C : Type w) [Category.{v} C] (C₁ : Type w₁) [Category.{v₁} C₁]
    (C₂ : Type w₂) [Category.{v₂} C₂] where
  /-- Base change along the vertices of the `1`-simplex. -/
  p : Fin 2 → C ⥤ C₁
  /-- Base change along the vertices of the `2`-simplex. -/
  w : Fin 3 → C ⥤ C₂
  /-- Base change along the edges of the `2`-simplex. -/
  res : ∀ {i j : Fin 3}, i < j → ∀ {X Y : C}, ((p 0).obj X ⟶ (p 1).obj Y) → ((w i).obj X ⟶ (w j).obj Y)
  res_naturality : ∀ {i j : Fin 3} (hij : i < j) {X X' Y Y' : C} (f : X ⟶ X')
    (g : (p 0).obj X' ⟶ (p 1).obj Y) (f' : Y ⟶ Y'),
      res hij ((p 0).map f ≫ g ≫ (p 1).map f') = (w i).map f ≫ res hij g ≫ (w j).map f'

variable {C : Type w} [Category.{v} C] {C₁ : Type w₁} [Category.{v₁} C₁] {C₂ : Type w₂}
  [Category.{v₂} C₂] {D : Type w'} [Category.{v'} D] {D₁ : Type w₁'} [Category.{v₁'} D₁]
  {D₂ : Type w₂'} [Category.{v₂'} D₂]

/-- The cocycle condition. -/
def DescentContext.IsCocycle (𝒞 : DescentContext C C₁ C₂) {X : C}
    (ε : (𝒞.p 0).obj X ⟶ (𝒞.p 1).obj X) : Prop :=
  𝒞.res (show (0 : Fin 3) < 1 by decide) ε ≫ 𝒞.res (show (1 : Fin 3) < 2 by decide) ε =
    𝒞.res (show (0 : Fin 3) < 2 by decide) ε

/-- An object with descent datum. -/
structure DescentContext.Datum (𝒞 : DescentContext C C₁ C₂) where
  /-- The object. -/
  obj : C
  /-- The gluing isomorphism. -/
  iso : (𝒞.p 0).obj obj ≅ (𝒞.p 1).obj obj
  cocycle : 𝒞.IsCocycle iso.hom

namespace DescentContext.Datum

variable {𝒞 : DescentContext C C₁ C₂}

/-- A morphism of objects with descent datum. -/
@[ext]
structure Hom (X Y : DescentContext.Datum 𝒞) where
  /-- The morphism of the objects. -/
  hom : X.obj ⟶ Y.obj
  comm : (𝒞.p 0).map hom ≫ Y.iso.hom = X.iso.hom ≫ (𝒞.p 1).map hom

instance : Category (DescentContext.Datum 𝒞) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, g.comm, reassoc_of% f.comm]⟩

@[ext]
theorem hom_ext {X Y : DescentContext.Datum 𝒞} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] theorem id_hom (X : DescentContext.Datum 𝒞) : Hom.hom (𝟙 X) = 𝟙 X.obj := rfl

@[simp] theorem comp_hom {X Y Z : DescentContext.Datum 𝒞} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.hom (f ≫ g) = f.hom ≫ g.hom := rfl

/-- An isomorphism of the objects that is compatible with the descent data. -/
def isoMk {X Y : DescentContext.Datum 𝒞} (e : X.obj ≅ Y.obj)
    (he : (𝒞.p 0).map e.hom ≫ Y.iso.hom = X.iso.hom ≫ (𝒞.p 1).map e.hom) : X ≅ Y where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, by
    rw [← cancel_epi ((𝒞.p 0).map e.hom), ← Functor.map_comp_assoc, e.hom_inv_id, Functor.map_id,
      Category.id_comp, reassoc_of% he, ← Functor.map_comp, e.hom_inv_id, Functor.map_id,
      Category.comp_id]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

end DescentContext.Datum

end TauCeti
