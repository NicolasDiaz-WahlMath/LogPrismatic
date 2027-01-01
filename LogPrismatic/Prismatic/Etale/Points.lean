/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.Functor
public import LogPrismatic.Prismatic.Etale.Spf

/-!
# Points of a functor with values in bounded prisms

Let `X` be a functor from `p`-complete rings to sets, for example the functor of points of a `p`-adic formal scheme. Its points with values in
`Spf R` and `Spf (A / I)` are the elements of `X R` and `X (A / I)`. The category of the pairs of a bounded prism `(A, I)` and an element of
`X (A / I)` is the opposite of the prismatic site of `X` (`proofs.md`, 11.3).

## Main definitions

* `SpfCat.completeRing p`: the functor `R ↦ R`, `(A, I) ↦ A / I` to `p`-complete rings.
* `FormalFunctor.onSpf X`, `FormalFunctor.onPrism X`: the points of `X` as functors on `SpfCat p` and on bounded prisms.

## Tau Ceti

Roadmap PrismaticCohomology, §6.1: the prismatic site of a formal scheme.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat

variable {p : ℕ} [Fact p.Prime]

namespace SpfCat

variable (p) in
/-- **The ring of functions** as a complete ring: the functor `R ↦ R`, `(A, I) ↦ A / I`. -/
def completeRing : SpfCat.{u} p ⥤ CompleteRing.{u} p where
  obj
    | ring R => R
    | quot X => ⟨(quotientRing p).obj X, isAdicComplete_quotientRing X⟩
  map {X Y} := match X, Y with
    | ring _, ring _ => fun f ↦ f
    | ring _, quot _ => fun f ↦ f
    | quot _, quot _ => fun f ↦ (quotientRing p).map f
    | quot _, ring _ => fun f ↦ f.elim
  map_id
    | ring _ => rfl
    | quot X => (quotientRing p).map_id X
  map_comp {X Y Z} f g := by
    obtain R | X := X <;> obtain S | Y := Y <;> obtain T | Z := Z
    all_goals first | exact f.elim | exact g.elim | rfl | exact (quotientRing p).map_comp f g

/-- **Maps out of `Spf R`** are maps of rings out of `R`. -/
def homOfRing {R : CompleteRing.{u} p} : ∀ {X : SpfCat.{u} p} (_ : R ⟶ (completeRing p).obj X), ring R ⟶ X
  | ring _, f => f
  | quot _, f => f

theorem homOfRing_comp {R : CompleteRing.{u} p} {X X' : SpfCat.{u} p} (f : R ⟶ (completeRing p).obj X) (g : X ⟶ X') :
    homOfRing f ≫ g = homOfRing (f ≫ (completeRing p).map g) := by
  obtain S | A := X <;> obtain S' | A' := X'
  · rfl
  · rfl
  · exact g.elim
  · rfl

end SpfCat

namespace FormalFunctor

open SpfCat

/-- The points of `X` with values in the objects of `SpfCat p`. -/
abbrev onSpf (X : FormalFunctor.{u} p) : SpfCat.{u} p ⥤ Type u := completeRing p ⋙ X

/-- The points `Spf (A / I) → X` for bounded prisms `(A, I)`. -/
abbrev onPrism (X : FormalFunctor.{u} p) : BoundedPrismCat.{u} p ⥤ Type u := ofPrism p ⋙ X.onSpf

/-- The map on points for a map `X' ⟶ X`. -/
abbrev onSpfMap {X X' : FormalFunctor.{u} p} (u : X' ⟶ X) : X'.onSpf ⟶ X.onSpf := Functor.whiskerLeft (completeRing p) u

/-- The map on points for a map `X' ⟶ X`. -/
abbrev onPrismMap {X X' : FormalFunctor.{u} p} (u : X' ⟶ X) : X'.onPrism ⟶ X.onPrism := Functor.whiskerLeft (ofPrism p) (onSpfMap u)

end FormalFunctor

end TauCeti
