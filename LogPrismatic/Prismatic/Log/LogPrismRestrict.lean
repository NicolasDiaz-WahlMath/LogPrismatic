/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.LogPrismBaseChange
public import Mathlib.CategoryTheory.Elements

/-!
# Change of the base ring

Let `f : R ⟶ R'` be a map of `p`-complete rings, `𝓛` a log structure on `Spf R` and `𝓛'` its inverse image on `Spf R'`. A log prism over
`(R', 𝓛')` is the same as a log prism `X` over `(R, 𝓛)` with a map `R' ⟶ A / I` of `R`-algebras (`proofs.md`, 9.7 (c)).

## Main definitions

* `TauCeti.LogPrismOver.restrict h`: the functor from `𝒞(R', 𝓛')` to `𝒞(R, 𝓛)` for a homomorphism `h` from `𝓛` to `𝓛'`.
* `TauCeti.LogPrismOver.lifts f 𝓛`: the functor that sends `X` to the set of the maps `R' ⟶ A / I` of `R`-algebras.
* `TauCeti.LogPrismOver.toElements h`: the functor from `𝒞(R', 𝓛')` to the category of the pairs.

## Main results

* `TauCeti.LogPrismOver.isEquivalence_toElements`

## Tau Ceti

[PrismaticCohomologyPartIV], §8.0a and §8.20.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure EtaleGeometry.HomOver PrismsOver

open SpfCat (structureRing ofPrism ofRing)

variable {p : ℕ} [Fact p.Prime] {R R' : CompleteRing.{u} p} {f : R ⟶ R'}

namespace LogPrismOver

variable {𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)} {𝓛' : PrelogStructure (structureRing p) (SpfCat.ring R')}
  {h : HomOver ((ofRing p).map f) 𝓛.monoid 𝓛'.monoid} (H : IsInverseImage h)

/-- The composition of a homomorphism `𝓛 ⟶ 𝓛'` with the homomorphism of a log prism over `𝓛'`. -/
noncomputable def restrictStrMap (h : HomOver ((ofRing p).map f) 𝓛.monoid 𝓛'.monoid) (Y : LogPrismOver 𝓛') :
    HomOver (spfMap ((PrismsOver.restrict (p := p) ((CompleteRing.toRing p).map f)).obj Y.base)) 𝓛.monoid Y.log.reduction.toSpf.monoid :=
  h.comp Y.strMap

theorem isComp_restrictStrMap (Y : LogPrismOver 𝓛') : IsComp h Y.strMap (restrictStrMap h Y) := isComp_comp _ _

include H in
/-- A log prism over `(R', 𝓛')`, as a log prism over `(R, 𝓛)`. -/
noncomputable def restrictObj (Y : LogPrismOver 𝓛') : LogPrismOver 𝓛 where
  base := (PrismsOver.restrict (p := p) ((CompleteRing.toRing p).map f)).obj Y.base
  log := Y.log
  isLogStructure := Y.isLogStructure
  isCancelMul := Y.isCancelMul
  deltaLog := Y.deltaLog
  strMap := restrictStrMap h Y
  isInverseImage := (H.comp_iff rfl Y.isInverseImage.isOver (isComp_restrictStrMap Y)).mp Y.isInverseImage

/-- **The functor from log prisms over `(R', 𝓛')` to log prisms over `(R, 𝓛)`.** -/
noncomputable def restrict : LogPrismOver 𝓛' ⥤ LogPrismOver 𝓛 where
  obj := restrictObj H
  map {X Y} g := ⟨(PrismsOver.restrict (p := p) ((CompleteRing.toRing p).map f)).map (Hom.base g), Hom.log g, Hom.isOver g, Hom.isCompatible g, by
    have h1 : IsComp (restrictStrMap h X) (reductionHomOver (Hom.log g) (Hom.isOver g)).toSpf (restrictStrMap h Y) :=
      IsComp.assoc' (h := h) (h' := X.strMap) (h₁₃ := Y.strMap) rfl (spfMap_comp (Hom.base g)) (isComp_restrictStrMap X) (Hom.isComp g)
        (isComp_restrictStrMap Y)
    exact @h1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The maps `R' ⟶ A / I` of `R`-algebras, for a log prism `X` over `(R, 𝓛)`. -/
@[ext]
structure Lift (f : R ⟶ R') (X : LogPrismOver 𝓛) where
  /-- The map. -/
  hom : R'.ring ⟶ (quotientRing p).obj X.base.right
  w : (CompleteRing.toRing p).map f ≫ hom = X.base.hom

/-- The composition of a lift with a map of log prisms. -/
@[simps]
def Lift.map {X Y : LogPrismOver 𝓛} (r : Lift f X) (g : X ⟶ Y) : Lift f Y where
  hom := r.hom ≫ (quotientRing p).map (Hom.base g).right
  w := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (quotientRing p).map (Hom.base g).right) r.w).trans (StructuredArrow.w (Hom.base g)))

variable (f 𝓛) in
/-- **The functor `X ↦ {maps `R' ⟶ A / I` of `R`-algebras}`.** -/
def lifts : LogPrismOver 𝓛 ⥤ Type u where
  obj X := Lift f X
  map g := TypeCat.ofHom fun r ↦ r.map g
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun r ↦ ?_
    exact Lift.ext ((congrArg (r.hom ≫ ·) ((quotientRing p).map_id _)).trans (Category.comp_id _))
  map_comp g g' := by
    refine ConcreteCategory.hom_ext _ _ fun r ↦ ?_
    exact Lift.ext ((congrArg (r.hom ≫ ·) ((quotientRing p).map_comp _ _)).trans (Category.assoc _ _ _).symm)

/-- The functor from log prisms over `(R', 𝓛')` to pairs of a log prism over `(R, 𝓛)` and a map `R' ⟶ A / I`. -/
noncomputable def toElements : LogPrismOver 𝓛' ⥤ (lifts f 𝓛).Elements where
  obj Y := (lifts f 𝓛).elementsMk (restrictObj H Y) (Lift.mk (f := f) (X := restrictObj H Y) Y.base.hom rfl)
  map g := ⟨(restrict H).map g, Lift.ext (StructuredArrow.w (Hom.base g))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem toElements_comp_π : toElements H ⋙ Functor.Elements.π _ = restrict H := rfl

theorem log_app_congr {X Y : LogPrismOver 𝓛} {a b : X ⟶ Y} (e : a = b) {B : EtalePrism X.base.right} {B' : EtalePrism Y.base.right}
    (k : (EtalePrism.toPrism _).obj B ⟶ (EtalePrism.toPrism _).obj B') (w : B.str ≫ k = (Hom.base a).right ≫ B'.str)
    (w' : B.str ≫ k = (Hom.base b).right ≫ B'.str) (x : X.log.monoid.obj B) : (Hom.log a).app k w x = (Hom.log b).app k w' x := by
  subst e
  rfl

instance : (restrict H).Faithful where
  map_injective {X Y a b} e := by
    have e' : (restrict H).map a = (restrict H).map b := e
    exact hom_ext (StructuredArrow.hom_ext _ _ (congrArg (fun k ↦ (Hom.base (𝓛 := 𝓛) k).right) e')) fun k w w' x ↦ log_app_congr e' k w w' x

instance : (toElements H).Faithful where
  map_injective e := (restrict H).map_injective (congrArg Functor.Elements.Hom.hom e)

/-- A map of log prisms over `(R, 𝓛)` that is compatible with the maps from `R'` is a map over `(R', 𝓛')`. -/
theorem exists_restrict_map {X Y : LogPrismOver 𝓛'} (g : restrictObj H X ⟶ restrictObj H Y)
    (hg : X.base.hom ≫ (quotientRing p).map (Hom.base g).right = Y.base.hom) : ∃ g' : X ⟶ Y, (restrict H).map g' = g := by
  let b : X.base ⟶ Y.base := StructuredArrow.homMk (Hom.base g).right hg
  obtain ⟨s, hs⟩ := exists_isComp X.strMap (reductionHomOver (Hom.log g) (Hom.isOver g)).toSpf (spfMap_comp b)
  have h1 : IsComp (restrictStrMap h X) (reductionHomOver (Hom.log g) (Hom.isOver g)).toSpf (restrictStrMap h Y) := Hom.isComp g
  have h2 : IsComp h s (restrictStrMap h Y) := IsComp.assoc (h := h) (h' := X.strMap) (h₃ := (reductionHomOver (Hom.log g) (Hom.isOver g)).toSpf) (h₁₃ := s) (h₀₃ := restrictStrMap h Y)
    rfl (spfMap_comp b) (isComp_restrictStrMap X) hs h1
  have h3 : IsOver (M := 𝓛') (M' := Y.log.reduction.toSpf) (spfMap Y.base) s := IsOver.of_isComp
    (L := 𝓛') (L' := X.log.reduction.toSpf) (L'' := Y.log.reduction.toSpf) (spfMap_comp b) X.isInverseImage.isOver
    (isOver_toSpf_iff.mpr (isOver_reductionHomOver _ _)) hs
  obtain rfl : s = Y.strMap := (H.existsUnique_factor_over rfl Y.isInverseImage.isLogStructure _
    (restrictObj H Y).isInverseImage.isOver).unique ⟨h3, h2⟩ ⟨Y.isInverseImage.isOver, isComp_restrictStrMap Y⟩
  exact ⟨⟨b, Hom.log g, Hom.isOver g, Hom.isCompatible g, @hs⟩, rfl⟩

instance : (toElements H).Full where
  map_surjective {X Y} g := by
    obtain ⟨g', hg'⟩ := exists_restrict_map H g.hom (congrArg Lift.hom g.map_val)
    exact ⟨g', Functor.Elements.hom_ext hg'⟩

/-- A log prism over `(R, 𝓛)` with a map from `R'` is a log prism over `(R', 𝓛')`. -/
theorem exists_toElements_obj (X : LogPrismOver 𝓛) (r : Lift f X) : ∃ Y : LogPrismOver 𝓛', (toElements H).obj Y = (lifts f 𝓛).elementsMk X r := by
  obtain ⟨⟨l, A, a⟩, L, h1, h2, δ, t, ht⟩ := X
  obtain ⟨r, hr⟩ := r
  change R'.ring ⟶ (quotientRing p).obj A at r
  obtain rfl : (CompleteRing.toRing p).map f ≫ r = a := hr
  let S : PrismsOver p R'.ring := StructuredArrow.mk r
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := H.existsUnique_factor_over (g' := spfMap S) rfl ht.isLogStructure t ht.isOver
  have h3 : IsInverseImage s := (H.comp_iff rfl hs hs').mpr ht
  obtain rfl : h.comp s = t := IsComp.unique rfl (isComp_comp _ _) hs'
  exact ⟨⟨S, L, h1, h2, δ, s, h3⟩, rfl⟩

/-- **Log prisms over `(R', 𝓛')` are log prisms over `(R, 𝓛)` with a map from `R'`** (`proofs.md`, 9.7 (c)). -/
theorem isEquivalence_toElements : (toElements H).IsEquivalence where
  essSurj := ⟨fun z ↦ by
    obtain ⟨Y, hY⟩ := exists_toElements_obj H z.1 z.2
    exact ⟨Y, ⟨eqToIso hY⟩⟩⟩

/-! ### Composition -/

section

variable {R₂ : CompleteRing.{u} p} {q : R' ⟶ R₂} {g : R ⟶ R₂} (w : f ≫ q = g) {𝓛₂ : PrelogStructure (structureRing p) (SpfCat.ring R₂)}
  {hq : HomOver ((ofRing p).map q) 𝓛'.monoid 𝓛₂.monoid} (Hq : IsInverseImage hq) {h₂ : HomOver ((ofRing p).map g) 𝓛.monoid 𝓛₂.monoid}
  (H₂ : IsInverseImage h₂) (hc : IsComp h hq h₂)

/-- The composition with a map `R' ⟶ R₂`. -/
def liftMap : lifts g 𝓛 ⟶ lifts f 𝓛 where
  app X := TypeCat.ofHom fun r ↦ ⟨(CompleteRing.toRing p).map q ≫ r.hom, (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k ↦ (CompleteRing.toRing p).map k ≫ r.hom) w).trans r.w)⟩
  naturality X Y k := by
    refine ConcreteCategory.hom_ext _ _ fun r ↦ ?_
    exact Lift.ext (Category.assoc _ _ _).symm

include w hc in
theorem isComp_restrictStrMap_id (Y : LogPrismOver 𝓛₂) : IsComp (restrictStrMap h (restrictObj Hq Y))
    (reductionHomOver (HomOver.id Y.log.monoid) (isOver_id _)).toSpf (restrictStrMap h₂ Y) := by
  have h1 : reductionHomOver (HomOver.id Y.log.monoid) (isOver_id _) = HomOver.id Y.log.reduction.monoid :=
    reduction_hom_ext (by ext B B' k w x; rfl)
  have h2 : IsComp (restrictStrMap hq Y) (HomOver.id (𝒜 := SpfCat.{u} p) Y.log.reduction.toSpf.monoid) (restrictStrMap hq Y) := isComp_id_right _
  have h3 : IsComp h (restrictStrMap hq Y) (restrictStrMap h₂ Y) :=
    IsComp.assoc (h := h) (h' := hq) (h₃ := Y.strMap) (h₀₂ := h₂) (congrArg (ofRing p).map w) rfl hc (isComp_restrictStrMap Y) (isComp_restrictStrMap Y)
  have h4 : IsComp (restrictStrMap h (restrictObj Hq Y)) (HomOver.id (𝒜 := SpfCat.{u} p) Y.log.reduction.toSpf.monoid) (restrictStrMap h₂ Y) :=
    IsComp.assoc' (h := h) (h' := restrictStrMap hq Y) (h₁₃ := restrictStrMap hq Y) rfl (Category.comp_id _) (isComp_restrictStrMap (restrictObj Hq Y)) h2 h3
  rw [h1]
  exact @h4

/-- The comparison map in `toElementsCompIso`. -/
noncomputable def restrictCompHom (Y : LogPrismOver 𝓛₂) : restrictObj H (restrictObj Hq Y) ⟶ restrictObj H₂ Y where
  base := StructuredArrow.homMk (𝟙 _) (by
    refine (congrArg (_ ≫ ·) ((quotientRing p).map_id _)).trans ((Category.comp_id _).trans ((Category.assoc _ _ _).symm.trans ?_))
    exact congrArg (fun k ↦ (CompleteRing.toRing p).map k ≫ Y.base.hom) w)
  log := HomOver.id _
  isOver := isOver_id _
  isCompatible := Y.deltaLog.isCompatible_id
  isComp := isComp_restrictStrMap_id w Hq hc Y

theorem restrictCompHom_naturality {Y Z : LogPrismOver 𝓛₂} (k : Y ⟶ Z) :
    (restrict H).map ((restrict Hq).map k) ≫ restrictCompHom H w Hq H₂ hc Z = restrictCompHom H w Hq H₂ hc Y ≫ (restrict H₂).map k := by
  refine hom_ext (StructuredArrow.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)) fun {B B'} κ w₁ w₂ x ↦ ?_
  have h1 : B.str ≫ κ = (Hom.base k).right ≫ B'.str := w₁.trans (congrArg (· ≫ B'.str) (Category.comp_id (Hom.base k).right))
  have h0 : B'.str ≫ 𝟙 _ = (Hom.base (restrictCompHom H w Hq H₂ hc Z)).right ≫ B'.str := comp_id_eq (X := Z.base.right) B'
  have h0' : B.str ≫ 𝟙 _ = (Hom.base (restrictCompHom H w Hq H₂ hc Y)).right ≫ B.str := comp_id_eq (X := Y.base.right) B
  have h2 := isComp_log_comp ((restrict H).map ((restrict Hq).map k)) (restrictCompHom H w Hq H₂ hc Z) (B := B) (B' := B') (B'' := B') κ (𝟙 _) h1
    h0 ((congrArg (B.str ≫ ·) (Category.comp_id κ)).trans w₁) x
  have h3 := isComp_log_comp (restrictCompHom H w Hq H₂ hc Y) ((restrict H₂).map k) (B := B) (B' := B) (B'' := B') (𝟙 _) κ h0' h1
    ((congrArg (B.str ≫ ·) (Category.id_comp κ)).trans w₂) x
  refine (app_congr _ (Category.comp_id κ).symm w₁ x).trans (h2.trans (Eq.trans ?_ (h3.symm.trans (app_congr _ (Category.id_comp κ) _ x))))
  exact (id_app_id (F := Z.log.monoid) B' _).trans (congrArg ((Hom.log k).app κ h1) (id_app_id (F := Y.log.monoid) B x).symm)

theorem isIso_restrictCompHom (Y : LogPrismOver 𝓛₂) : IsIso (restrictCompHom H w Hq H₂ hc Y) := (isIso_iff _).mpr (by
  have h1 : IsIso ((StructuredArrow.proj _ _).map (Hom.base (restrictCompHom H w Hq H₂ hc Y))) := inferInstanceAs (IsIso (𝟙 Y.base.right))
  exact isIso_of_reflects_iso _ (StructuredArrow.proj _ _))

/-- **Compatibility with composition**: for maps `R ⟶ R' ⟶ R₂` the functors from log prisms over `R₂` to log prisms over `R` with a map from `R'`
agree. -/
noncomputable def toElementsCompIso : restrict Hq ⋙ toElements H ≅ toElements H₂ ⋙ (liftMap (𝓛 := 𝓛) w).mapElements :=
  NatIso.ofComponents (fun Y ↦ Functor.Elements.isoMk (@asIso _ _ _ _ _ (isIso_restrictCompHom H w Hq H₂ hc Y))
    (Lift.ext ((congrArg (_ ≫ ·) ((quotientRing p).map_id _)).trans (Category.comp_id _)))) fun k ↦
      Functor.Elements.hom_ext (restrictCompHom_naturality H w Hq H₂ hc k)

end

end LogPrismOver

end TauCeti
