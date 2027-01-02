/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.Algebra.Category.MonCat.Basic
public import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Colimits of commutative monoids

The category of commutative monoids has all small colimits. Mathlib has the filtered ones. The colimit of a functor `F` is the free commutative
monoid on all elements of the `F j`, modulo the relations of the `F j` and those of the maps.

## Main results

* The instance `HasColimitsOfSize.{u, u} CommMonCat.{u}`.

Suitable for Mathlib.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

namespace CommMonColimit

variable {J : Type u} [SmallCategory J] (F : J ⥤ CommMonCat.{u})

/-- The generators of the colimit. -/
private noncomputable abbrev gen (j : J) (x : F.obj j) : Multiplicative ((Σ j, F.obj j) →₀ ℕ) := .ofAdd (.single ⟨j, x⟩ 1)

/-- The relations of the colimit. -/
private inductive Rel : Multiplicative ((Σ j, F.obj j) →₀ ℕ) → Multiplicative ((Σ j, F.obj j) →₀ ℕ) → Prop
  | one (j : J) : Rel (gen F j 1) 1
  | mul (j : J) (x y : F.obj j) : Rel (gen F j (x * y)) (gen F j x * gen F j y)
  | map {i j : J} (f : i ⟶ j) (x : F.obj i) : Rel (gen F j ((F.map f).hom x)) (gen F i x)

private theorem hasColimit : HasColimit F := by
  let c := conGen (Rel F)
  have hc {x y} (h : Rel F x y) : (x : c.Quotient) = y := c.eq.mpr (ConGen.Rel.of _ _ h)
  let C : Cocone F := {
    pt := .of c.Quotient
    ι := {
      app j := CommMonCat.ofHom {
        toFun x := (gen F j x : c.Quotient)
        map_one' := hc (.one j)
        map_mul' x y := hc (.mul j x y) }
      naturality i j f := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ hc (.map f x)) } }
  let d (s : Cocone F) : Multiplicative ((Σ j, F.obj j) →₀ ℕ) →* s.pt :=
    AddMonoidHom.toMultiplicativeLeft (Finsupp.liftAddHom fun z ↦ multiplesHom _ (.ofMul ((s.ι.app z.1).hom z.2)))
  have hd (s : Cocone F) (j : J) (x : F.obj j) : d s (gen F j x) = (s.ι.app j).hom x := by
    simp [d]
  have hr (s : Cocone F) : c ≤ Con.ker (d s) := Con.conGen_le.mpr fun x y h ↦ by
    refine (Con.ker_rel _).mpr ?_
    cases h with
    | one j => rw [hd, map_one, map_one]
    | mul j x y => rw [map_mul, hd, hd, hd, map_mul]
    | map f x => rw [hd, hd]; exact ConcreteCategory.congr_hom (s.w f) x
  refine ⟨⟨C, ⟨fun s ↦ CommMonCat.ofHom (c.lift (d s) (hr s)), fun s j ↦ CommMonCat.hom_ext (MonoidHom.ext fun x ↦ hd s j x), fun s m hm ↦ ?_⟩⟩⟩
  refine CommMonCat.hom_ext (Con.hom_ext ?_)
  refine AddMonoidHom.toMultiplicativeLeft.symm.injective (Finsupp.addHom_ext' fun z ↦ AddMonoidHom.ext_nat ?_)
  exact congrArg Additive.ofMul ((ConcreteCategory.congr_hom (hm z.1) z.2).trans (hd s z.1 z.2).symm)

end CommMonColimit

instance : HasColimitsOfSize.{u, u} CommMonCat.{u} := ⟨fun _ _ ↦ ⟨CommMonColimit.hasColimit⟩⟩

end TauCeti
