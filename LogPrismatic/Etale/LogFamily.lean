/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.InverseImage
public import LogPrismatic.Etale.LocallyCharted
public import LogPrismatic.Etale.Trivial

/-!
# Families of log structures

Let `𝒜` be a category with étale sites and `Y` a functor from `𝒜` to sets. A *log structure* on `Y` is a family of log structures, one on the étale
site of `X` for every `X` in `𝒜` and every `y ∈ Y X`, with strict homomorphisms for all maps of `𝒜` (`proofs.md`, 11.2). If `Y` is the functor of
points of a formal scheme, the log structure at `y` is the inverse image along `y` of a log structure on the formal scheme.

The pullback of such a family along a map `Y' ⟶ Y` is given by composition. So pullbacks are strictly functorial, and no inverse images have to be
chosen. This is the reason for using families.

## Main definitions

* `EtaleGeometry.LogFamily 𝒪 Y`.
* `EtaleGeometry.LogFamily.pullback`.
* `EtaleGeometry.LogFamily.unit 𝒪 Y`: the family of the trivial log structures.
* `EtaleGeometry.LogFamily.IsIntegral`, `EtaleGeometry.LogFamily.IsLocallyCharted`.

## Main results

* `EtaleGeometry.LogFamily.exists_of_logStructure`: a log structure on `X` gives a log structure on the functor `Hom(X, -)`.

## Tau Ceti

Roadmap CrystallineCohomology, CR.5:log-algebra.1. No prisms occur.
-/

@[expose] public section

universe u w

open CategoryTheory Opposite

namespace TauCeti

namespace EtaleGeometry

open PrelogStructure HomOver

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {𝒪 : 𝒜 ⥤ CommRingCat.{u}}

/-! ### Trivial log structures -/

namespace PrelogStructure

section Trivial

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {𝒪 : 𝒜 ⥤ CommRingCat.{u}} [IsEtaleSheaf 𝒪] {X X' : 𝒜} {g : X ⟶ X'}
  {L : PrelogStructure 𝒪 X} {L' : PrelogStructure 𝒪 X'} {h : HomOver g L.monoid L'.monoid}

/-- There is a homomorphism from a trivial log structure to every log structure. -/
theorem IsTrivial.exists_isOver (h1 : L.IsTrivial) (hL : L.IsLogStructure) (hL' : L'.IsLogStructure) :
    ∃ h : HomOver g L.monoid L'.monoid, IsOver g h := by
  obtain ⟨h, ⟨hh, -⟩, -⟩ := (hL.isChart_one h1).isAssociated.existsUnique_of_const (g := g) hL' 1 fun _ ↦
    (map_one _).trans ((congrArg _ (map_one (𝒪.map g).hom)).trans (map_one _)).symm
  exact ⟨h, hh⟩

/-- The inverse image of a trivial log structure is trivial. -/
theorem IsTrivial.of_isInverseImage (h1 : L.IsTrivial) (hL : L.IsLogStructure) (H : IsInverseImage h) : L'.IsTrivial := by
  have hc := ((hL.isChart_one h1).isInverseImage_iff H.isLogStructure H.isOver
    (str_sections_comp (fun _ ↦ (map_one _).trans (map_one _).symm) H.isOver)).mp H
  refine hc.isAssociated.isUnit fun B (x : PUnit) ↦ ?_
  have hx : IsUnit x := isUnit_one
  exact hx.map ((const ((𝒪.map g).hom.toMonoidHom.comp (1 : PUnit.{u + 1} →* 𝒪.obj X))).str B)

/-- Every homomorphism over `𝒪` between trivial log structures is strict. -/
theorem IsTrivial.isInverseImage (h1 : L.IsTrivial) (hL : L.IsLogStructure) (h1' : L'.IsTrivial) (hL' : L'.IsLogStructure) (hh : IsOver g h) :
    IsInverseImage h := by
  refine ((hL.isChart_one h1).isInverseImage_iff hL' hh (str_sections_comp (fun _ ↦ (map_one _).trans (map_one _).symm) hh)).mpr ?_
  exact (hL'.isChart_one h1').congr _ (MonoidHom.ext fun _ ↦ (map_one (𝒪.map g).hom).symm) (MonoidHom.ext fun _ ↦ (map_one h.sections).symm) _

end Trivial

end PrelogStructure

section

variable {X X' : 𝒜} (g : X ⟶ X')

variable (𝒪) in
/-- The homomorphism of the trivial log structures for a map `g`. -/
def unitMap : HomOver g (unitLog 𝒪 X).monoid (unitLog 𝒪 X').monoid where
  app k _ := Units.map (𝒪.map k).hom.toMonoidHom
  map_app {_ _ _} k _ _ x := Units.ext (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (𝒪.map_comp k _)).symm (x : (𝒪.obj _)ˣ).val)
  app_map {_ _ _} _ k _ x := Units.ext (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (𝒪.map_comp _ k)).symm (x : (𝒪.obj _)ˣ).val)

theorem isOver_unitMap : IsOver (M := unitLog 𝒪 X) (M' := unitLog 𝒪 X') g (unitMap 𝒪 g) := fun _ _ _ ↦ rfl

end

variable (𝒪) in
/-- **Log structures on a functor `Y`** from `𝒜` to sets (`proofs.md`, 11.2). -/
structure LogFamily (Y : 𝒜 ⥤ Type w) where
  /-- The log structure at the point `y`. -/
  log {X : 𝒜} (y : Y.obj X) : PrelogStructure 𝒪 X
  isLogStructure {X : 𝒜} (y : Y.obj X) : (log y).IsLogStructure
  /-- The homomorphism for a map `f` that maps the point `y` to `y'`. -/
  map {X X' : 𝒜} (f : X ⟶ X') {y : Y.obj X} {y' : Y.obj X'} (h : Y.map f y = y') : HomOver f (log y).monoid (log y').monoid
  isInverseImage {X X' : 𝒜} (f : X ⟶ X') {y : Y.obj X} {y' : Y.obj X'} (h : Y.map f y = y') : IsInverseImage (map f h)
  map_id {X : 𝒜} (y : Y.obj X) : map (𝟙 X) (Y.map_id_apply X y) = HomOver.id (log y).monoid
  isComp {X X' X'' : 𝒜} {f : X ⟶ X'} {f' : X' ⟶ X''} {f'' : X ⟶ X''} (_ : f ≫ f' = f'') {y : Y.obj X} {y' : Y.obj X'} {y'' : Y.obj X''}
    (h : Y.map f y = y') (h' : Y.map f' y' = y'') (h'' : Y.map f'' y = y'') : IsComp (map f h) (map f' h') (map f'' h'')

namespace LogFamily

variable {Y Y' Y'' : 𝒜 ⥤ Type w} (𝓛 : LogFamily 𝒪 Y)

/-- **The pullback** of a log structure along a map of functors. -/
def pullback (u : Y' ⟶ Y) : LogFamily 𝒪 Y' where
  log y := 𝓛.log (u.app _ y)
  isLogStructure _ := 𝓛.isLogStructure _
  map f _ _ h := 𝓛.map f ((NatTrans.naturality_apply u f _).symm.trans (congrArg (u.app _) h))
  isInverseImage f _ _ _ := 𝓛.isInverseImage f _
  map_id _ := 𝓛.map_id _
  isComp hf _ _ _ _ _ _ := 𝓛.isComp hf _ _ _

theorem pullback_pullback (u : Y' ⟶ Y) (v : Y'' ⟶ Y') : (𝓛.pullback u).pullback v = 𝓛.pullback (v ≫ u) := rfl

theorem pullback_id : 𝓛.pullback (𝟙 Y) = 𝓛 := rfl

/-- All log structures of the family are trivial. -/
def IsTrivial : Prop := ∀ {X : 𝒜} (y : Y.obj X), (𝓛.log y).IsTrivial

variable (𝒪 Y) in
/-- **The trivial log structure**: the units of the structure sheaf, for every point. -/
def unit [IsEtaleSheaf 𝒪] : LogFamily 𝒪 Y where
  log {X} _ := unitLog 𝒪 X
  isLogStructure _ := isLogStructure_unitLog
  map f _ _ _ := unitMap 𝒪 f
  isInverseImage _ _ _ _ := isTrivial_unitLog.isInverseImage isLogStructure_unitLog isTrivial_unitLog isLogStructure_unitLog (by exact fun _ _ _ ↦ rfl)
  map_id {X} _ := by
    ext B B' k w x
    have h1 : k = (incl X).map (homMk k (w.trans (Category.id_comp _))) := (map_homMk _ _).symm
    rw [(HomOver.id _).app_congr h1, id_app]
    exact Units.ext (congrArg (fun k ↦ (𝒪.map k).hom x.val) h1)
  isComp _ _ _ _ _ _ _ := fun u v _ _ _ x ↦ Units.ext (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (𝒪.map_comp u v)) (x : (𝒪.obj _)ˣ).val)

theorem isTrivial_unit [IsEtaleSheaf 𝒪] : (unit 𝒪 Y).IsTrivial := fun _ ↦ isTrivial_unitLog

theorem pullback_unit [IsEtaleSheaf 𝒪] (u : Y' ⟶ Y) : (unit 𝒪 Y).pullback u = unit 𝒪 Y' := rfl

/-- **A log structure on `X` gives a log structure on every functor `Y` with a map to `Hom(X, -)`** (`proofs.md`, 11.2 (a)): the inverse images of the
given one. The map is given by the function `e`. -/
theorem exists_of_logStructure [IsEtaleSheaf 𝒪] {X : 𝒜} (L : PrelogStructure 𝒪 X) (e : ∀ {X' : 𝒜}, Y.obj X' → (X ⟶ X'))
    (he : ∀ {X' X'' : 𝒜} (f : X' ⟶ X'') (y : Y.obj X'), e y ≫ f = e (Y.map f y)) :
    ∃ (𝓛 : LogFamily 𝒪 Y) (h : ∀ {X' : 𝒜} (y : Y.obj X'), HomOver (e y) L.monoid (𝓛.log y).monoid), (∀ {X' : 𝒜} (y : Y.obj X'), IsInverseImage (h y)) ∧
      ∀ {X' X'' : 𝒜} (f : X' ⟶ X'') {y : Y.obj X'} {y' : Y.obj X''} (w : Y.map f y = y'), IsComp (h y) (𝓛.map f w) (h y') := by
  choose M h H using fun {X' : 𝒜} (y : Y.obj X') ↦ exists_isInverseImage L (e y)
  have he' {X' X'' : 𝒜} (f : X' ⟶ X'') {y : Y.obj X'} {y' : Y.obj X''} (w : Y.map f y = y') : e y ≫ f = e y' := (he f y).trans (congrArg _ w)
  choose m hm hm' using fun {X' X'' : 𝒜} (f : X' ⟶ X'') {y : Y.obj X'} {y' : Y.obj X''} (w : Y.map f y = y') ↦ (H y).exists_factor (he' f w) (H y')
  have hu {X' X'' : 𝒜} {f : X' ⟶ X''} {y : Y.obj X'} {y' : Y.obj X''} (w : Y.map f y = y') {s s' : HomOver f (M y).monoid (M y').monoid}
      (hs : IsOver f s) (hs' : IsOver f s') (h1 : IsComp (h y) s (h y')) (h2 : IsComp (h y) s' (h y')) : s = s' :=
    ((H y).existsUnique_factor_over (he' f w) (H y').isLogStructure _ (H y').isOver).unique ⟨hs, h1⟩ ⟨hs', h2⟩
  let 𝓛 : LogFamily 𝒪 Y := {
    log := M
    isLogStructure := fun y ↦ (H y).isLogStructure
    map := m
    isInverseImage := hm
    map_id := fun y ↦ hu (Y.map_id_apply _ y) (hm _ _).isOver (isOver_id _) (hm' _ _) (isComp_id_right _)
    isComp := fun {X₁ X₂ X₃ f f' f''} hf {y y' y''} w w' w'' ↦ by
      obtain ⟨t, ht⟩ := exists_isComp (m f w) (m f' w') hf
      have h1 : t = m f'' w'' := hu w'' (IsOver.of_isComp hf (hm f w).isOver (hm f' w').isOver ht) (hm _ _).isOver
        (IsComp.assoc (he' f w) hf (hm' f w) ht (hm' f' w')) (hm' _ _)
      rw [← h1]
      exact @ht }
  exact ⟨𝓛, h, H, hm'⟩

/-- All log structures of the family are integral. -/
def IsIntegral : Prop := ∀ {X : 𝒜} (y : Y.obj X) (B : Et X), IsCancelMul ((𝓛.log y).monoid.obj B)

/-- All log structures of the family have charts étale locally. -/
def IsLocallyCharted : Prop := ∀ {X : 𝒜} (y : Y.obj X), (𝓛.log y).IsLocallyCharted

end LogFamily

end EtaleGeometry

end TauCeti
