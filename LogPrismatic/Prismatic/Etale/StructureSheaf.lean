/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Etale.Reduction
public import LogPrismatic.Etale.LogStructure
public import LogPrismatic.Prismatic.Sheaves

/-!
# The structure sheaves on the étale site of a bounded prism

The functors `(B, J) ↦ B` and `(B, J) ↦ B / J` are sheaves of rings on the étale sites of all bounded prisms (`proofs.md`, 8.2 (b)).

## Main results

* The instances `IsEtaleSheaf (ring p)` and `IsEtaleSheaf (quotientRing p)`.

## Tau Ceti

Together with `LogPrismatic.Prismatic.Etale.Basic`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

namespace BoundedPrismCat

variable {p : ℕ} [Fact p.Prime]

/-- The structure sheaf `(B, J) ↦ B`. -/
instance : IsEtaleSheaf (ring.{u} p) := ⟨fun X ↦
  have h : HasUniqueGluing (EtalePrism.toPrism X) (EtalePrism.toPrism X ⋙ ring p ⋙ forget CommRingCat) :=
    hasUniqueGluing_of_isSheaf (isSheaf_ring (EtalePrism.toPrism X))
  h⟩

/-- The structure sheaf `(B, J) ↦ B / J`. -/
instance : IsEtaleSheaf (quotientRing.{u} p) := ⟨fun X ↦
  have h : HasUniqueGluing (EtalePrism.toPrism X) (EtalePrism.toPrism X ⋙ quotientRing p ⋙ forget CommRingCat) :=
    hasUniqueGluing_of_isSheaf (isSheaf_quotient (EtalePrism.toPrism X))
  h⟩

end BoundedPrismCat

/-- On the étale site of a prism, `𝒪(X)` is literally the ring of the object `self X`. -/
theorem EtaleGeometry.toSelf_eq {p : ℕ} [Fact p.Prime] {𝒪 : BoundedPrismCat.{u} p ⥤ CommRingCat.{u}} (X : BoundedPrismCat.{u} p)
    (x : 𝒪.obj X) : toSelf (𝒪 := 𝒪) X x = x :=
  RingHom.congr_fun (congrArg CommRingCat.Hom.hom (𝒪.map_id X)) x

/-- On the étale sites of prisms, the map `self X ⟶ self X'` of a map `g : X ⟶ X'` is `g`. -/
theorem EtaleGeometry.selfMap_eq {p : ℕ} [Fact p.Prime] {X X' : BoundedPrismCat.{u} p} (g : X ⟶ X') : selfMap g = g :=
  (Category.id_comp _).symm.trans ((ofBase_selfMap g).trans (Category.comp_id g))

/-- On the étale sites of prisms, the map `self X ⟶ B` is the structure map of `B`. -/
theorem EtaleGeometry.map_fromSelf_eq {p : ℕ} [Fact p.Prime] {X : BoundedPrismCat.{u} p} (B : EtalePrism X) :
    ((EtalePrism.toPrism X).map (fromSelf (X := X) B) : X ⟶ (EtalePrism.toPrism X).obj B) = B.str :=
  (Category.id_comp _).symm.trans (EtalePrism.str_map (fromSelf (X := X) B))

end TauCeti
