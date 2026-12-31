/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.InverseImage
public import LogPrismatic.Prismatic.Etale.Spf

/-!
# Log structures on `Spf (A / I)`

For a bounded prism `(A, I)` there are two ways to speak about log structures on `Spf (A / I)`: prelog structures on the étale site of
`(A, I)` for the sheaf of rings `(A, I) ↦ A / I`, and prelog structures on the étale site of the object `quot (A, I)` of `SpfCat p` for its
structure sheaf. The sites and the sheaves are the same, so the two notions agree. The second one can be compared with log structures on
`Spf R` for a map `R → A / I`.

## Main definitions

* `EtaleGeometry.PrelogStructure.toSpf`: the translation for prelog structures.
* `EtaleGeometry.HomOver.toSpf`, `EtaleGeometry.HomOver.ofSpf`: the translation for homomorphisms.

## Main results

* `EtaleGeometry.PrelogStructure.isInverseImage_toSpf_iff`: the two notions of strictness agree.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.0a. With an étale site of formal schemes the translation is not needed.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat SpfCat

variable {p : ℕ} [Fact p.Prime]

namespace EtaleGeometry

variable {X X' X'' : BoundedPrismCat.{u} p} {g : X ⟶ X'} {g' : X' ⟶ X''} {g'' : X ⟶ X''}

namespace HomOver

variable {F : EtalePrism X ⥤ CommMonCat.{u}} {F' G' : EtalePrism X' ⥤ CommMonCat.{u}} {F'' : EtalePrism X'' ⥤ CommMonCat.{u}}

/-- A homomorphism over a map of prisms, as a homomorphism on the étale sites of `Spf (A / I)`. -/
def toSpf (h : HomOver g F F') : HomOver (𝒜 := SpfCat.{u} p) ((ofPrism p).map g) F F' where
  app k w := h.app k w
  map_app k w f' x := h.map_app k w f' x
  app_map f k w x := h.app_map f k w x

/-- The inverse of `toSpf`. -/
def ofSpf (h : HomOver (𝒜 := SpfCat.{u} p) ((ofPrism p).map g) F F') : HomOver g F F' where
  app k w := h.app k w
  map_app k w f' x := h.map_app k w f' x
  app_map f k w x := h.app_map f k w x

theorem toSpf_ofSpf (h : HomOver (𝒜 := SpfCat.{u} p) ((ofPrism p).map g) F F') : (ofSpf h).toSpf = h := rfl

theorem ofSpf_toSpf (h : HomOver g F F') : ofSpf h.toSpf = h := rfl

theorem isComp_toSpf_iff {h : HomOver g F F'} {h' : HomOver g' F' F''} {h'' : HomOver g'' F F''} :
    IsComp h.toSpf h'.toSpf h''.toSpf ↔ IsComp h h' h'' := Iff.rfl

theorem toSpf_id : (HomOver.id F).toSpf = HomOver.id (𝒜 := SpfCat.{u} p) (X := quot X) F := rfl

end HomOver

namespace PrelogStructure

/-- A prelog structure for `(A, I) ↦ A / I`, as a prelog structure on the étale site of `Spf (A / I)`. -/
def toSpf (N : PrelogStructure (quotientRing p) X) : PrelogStructure (structureRing p) (quot X) where
  monoid := N.monoid
  str := N.str
  str_map := N.str_map

/-- The inverse of `toSpf`. -/
def ofSpf (N : PrelogStructure (structureRing p) (quot X)) : PrelogStructure (quotientRing p) X where
  monoid := N.monoid
  str := N.str
  str_map := N.str_map

theorem toSpf_ofSpf (N : PrelogStructure (structureRing p) (quot X)) : N.ofSpf.toSpf = N := rfl

variable {N : PrelogStructure (quotientRing p) X} {N' : PrelogStructure (quotientRing p) X'}

theorem isLogStructure_toSpf_iff : N.toSpf.IsLogStructure ↔ N.IsLogStructure := ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

theorem isOver_toSpf_iff {h : HomOver g N.monoid N'.monoid} :
    IsOver (M := N.toSpf) (M' := N'.toSpf) ((ofPrism p).map g) h.toSpf ↔ IsOver g h := Iff.rfl

/-- **The two notions of strictness agree.** -/
theorem isInverseImage_toSpf_iff {h : HomOver g N.monoid N'.monoid} :
    IsInverseImage (L := N.toSpf) (L' := N'.toSpf) h.toSpf ↔ IsInverseImage h := by
  refine ⟨fun H ↦ ⟨isLogStructure_toSpf_iff.mp H.isLogStructure, H.isOver, fun {M} hM t ht ↦ ?_⟩,
    fun H ↦ ⟨isLogStructure_toSpf_iff.mpr H.isLogStructure, H.isOver, fun {M} hM t ht ↦ ?_⟩⟩
  · obtain ⟨s, ⟨h1, h2⟩, h3⟩ := H.existsUnique_factor (L'' := M.toSpf) (isLogStructure_toSpf_iff.mpr hM) t.toSpf ht
    exact ⟨s, ⟨h1, congrArg HomOver.ofSpf h2⟩, fun s' ⟨h4, h5⟩ ↦ h3 s' ⟨h4, congrArg HomOver.toSpf h5⟩⟩
  · obtain ⟨s, ⟨h1, h2⟩, h3⟩ := H.existsUnique_factor (L'' := M.ofSpf) (isLogStructure_toSpf_iff.mp hM) (HomOver.ofSpf t) ht
    exact ⟨s, ⟨h1, congrArg HomOver.toSpf h2⟩, fun s' ⟨h4, h5⟩ ↦ h3 s' ⟨h4, congrArg HomOver.ofSpf h5⟩⟩

/-- The two notions of charts agree. -/
theorem isChart_toSpf_iff {P : Type u} [CommMonoid P] {φ : P →* (quotientRing p).obj X} (hN : N.IsLogStructure) (ψ : P →* N.monoid.obj (self X))
    (h : ∀ x, N.str (self X) (ψ x) = toSelf (𝒪 := quotientRing p) X (φ x)) :
    IsChart (𝒪 := structureRing p) (X := quot X) (L := N.toSpf) (φ := φ) (isLogStructure_toSpf_iff.mpr hN) ψ h ↔ IsChart hN ψ h := Iff.rfl

end PrelogStructure

end EtaleGeometry

end TauCeti
