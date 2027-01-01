/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.LogPrismOverFunctor

/-!
# Change of the base functor

Let `𝓛` be a log structure on `X`. Log prisms over a functor `X'` with a map `u : X' ⟶ X` and the pullback of `𝓛` are log prisms over `(X, 𝓛)` with
a lift of the point of `X` to a point of `X'` (`proofs.md`, 11.4 (a)). Log prisms over `(Spf T, 𝓛 x)`, for a complete ring `T` and a point
`x ∈ X T`, are log prisms over `(X, 𝓛)` with a map from `T` that sends `x` to the point of `X` (`proofs.md`, 11.4 (b)). So statements on maps out of a
log prism over `(X, 𝓛)` follow from those over `Spf T`. For `X = Spf R` the categories `LogPrismOver` and `LogPrismOverFunctor` are equivalent
(`proofs.md`, 11.3).

## Main definitions

* `LogPrismOverFunctor.restrict 𝓛 u`, `LogPrismOverFunctor.lifts 𝓛 u`, `LogPrismOverFunctor.toElements 𝓛 u`.
* `LogPrismOverFunctor.ofPoint 𝓛 x`: the functor from log prisms over `(Spf T, 𝓛 x)` to log prisms over `(X, 𝓛)`.
* `LogPrismOverFunctor.pointToElements 𝓛 x`.

## Main results

* `LogPrismOverFunctor.isEquivalence_toElements`, `LogPrismOverFunctor.isEquivalence_pointToElements`.
* `LogPrismOverFunctor.isEquivalence_ofPoint_of_bijective`, `LogPrismOverFunctor.isEquivalence_ofPoint_id`: the comparison for `X = Spf R`.
* `LogPrismOverFunctor.exists_isInverseImage_of_bijective`: log structures on `Spf R` come from log structures on `X`.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.0a and §8.20.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure EtaleGeometry.HomOver FormalFunctor PrismsOver

open SpfCat (structureRing ofPrism)

variable {p : ℕ} [Fact p.Prime] {X X' X'' : FormalFunctor.{u} p}

namespace LogPrismOverFunctor

/-! ### The pullback along a map of functors -/

variable (𝓛 : LogFamily (structureRing p) X.onSpf) (u : X' ⟶ X)

/-- A log prism over `X'`, as a log prism over `X`. -/
def restrictObj (Z : LogPrismOverFunctor (𝓛.pullback (onSpfMap u))) : LogPrismOverFunctor 𝓛 where
  base := (onPrismMap u).mapElements.obj Z.base
  log := Z.log
  isLogStructure := Z.isLogStructure
  isCancelMul := Z.isCancelMul
  deltaLog := Z.deltaLog
  strMap := Z.strMap
  isInverseImage := Z.isInverseImage

/-- **The functor from log prisms over `X'` to log prisms over `X`.** -/
noncomputable def restrict : LogPrismOverFunctor (𝓛.pullback (onSpfMap u)) ⥤ LogPrismOverFunctor 𝓛 where
  obj := restrictObj 𝓛 u
  map f := ⟨(onPrismMap u).mapElements.map (Hom.base f), Hom.log f, Hom.isOver f, Hom.isCompatible f, Hom.isComp f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The lifts of the points of `X` to points of `X'`**: the functor `Z ↦ {x' ∈ X' (A / I) | u x' = ρ}`. -/
def lifts : LogPrismOverFunctor 𝓛 ⥤ Type u where
  obj Z := {x : X'.onPrism.obj Z.base.obj // (onPrismMap u).app _ x = Z.base.val}
  map f := TypeCat.ofHom fun x ↦ ⟨X'.onPrism.map (Hom.base f).hom x.1, (NatTrans.naturality_apply (onPrismMap u) (Hom.base f).hom x.1).trans
    ((congrArg _ x.2).trans (Hom.base f).map_val)⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (X'.onPrism.map_id_apply _ _)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (X'.onPrism.map_comp_apply _ _ _)

/-- The functor from log prisms over `X'` to pairs of a log prism over `X` and a lift of its point. -/
noncomputable def toElements : LogPrismOverFunctor (𝓛.pullback (onSpfMap u)) ⥤ (lifts 𝓛 u).Elements where
  obj Z := (lifts 𝓛 u).elementsMk (restrictObj 𝓛 u Z) ⟨Z.base.val, rfl⟩
  map f := ⟨(restrict 𝓛 u).map f, Subtype.ext (Hom.base f).map_val⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem toElements_comp_π : toElements 𝓛 u ⋙ Functor.Elements.π _ = restrict 𝓛 u := rfl

/-- **Log prisms over `X'` are log prisms over `X` with a lift of the point** (`proofs.md`, 11.4 (a)). -/
instance isEquivalence_toElements : (toElements 𝓛 u).IsEquivalence where
  faithful := ⟨fun {_ _ f g} h ↦ by
    obtain ⟨⟨a, ha⟩, l, h1, h2, h3⟩ := f
    obtain ⟨⟨b, hb⟩, m, h4, h5, h6⟩ := g
    have h7 := congrArg Functor.Elements.Hom.hom h
    obtain rfl : a = b := congrArg (fun k ↦ (Hom.base (𝓛 := 𝓛) k).hom) h7
    have h8 := Hom.mk.inj h7
    obtain rfl : l = m := eq_of_heq h8.2
    rfl⟩
  full := ⟨fun f ↦ ⟨⟨⟨(Hom.base f.hom).hom, congrArg Subtype.val f.map_val⟩, Hom.log f.hom, Hom.isOver f.hom, Hom.isCompatible f.hom,
    Hom.isComp f.hom⟩, rfl⟩⟩
  essSurj := ⟨fun z ↦ by
    obtain @⟨⟨@⟨A, a⟩, L, h1, h2, δ, s, hs⟩, x, hx⟩ := z
    change X'.onPrism.obj A at x
    change (onPrismMap u).app A x = a at hx
    subst hx
    exact ⟨⟨X'.onPrism.elementsMk A x, L, h1, h2, δ, s, hs⟩, ⟨Iso.refl _⟩⟩⟩

variable {𝓛 u} in
/-- The functor of lifts for a composition, as a functor on the lifts. -/
def liftsMap (v : X'' ⟶ X') : lifts 𝓛 (v ≫ u) ⟶ lifts 𝓛 u where
  app _ := TypeCat.ofHom fun x ↦ ⟨(onPrismMap v).app _ x.1, x.2⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (NatTrans.naturality_apply (onPrismMap v) (Hom.base f).hom x.1)

/-! ### Log prisms over the ring of a point -/

section Point

variable {T : CompleteRing.{u} p} (x : X.obj T)

/-- The point `x` as a point of `X` with values in the object `Spf T` of `SpfCat p`. -/
abbrev spfPoint : X.onSpf.obj (SpfCat.ring T) := x

variable {𝓛 x}

/-- The structure homomorphism of a log prism over `(Spf T, 𝓛 x)`, as an isomorphism with the log structure `𝓛 ρ`. -/
theorem exists_pointStrMap (Z : LogPrismOver (𝓛.log (spfPoint x))) :
    ∃ s : HomOver (𝟙 ((ofPrism p).obj Z.base.right)) (𝓛.log (X.onSpf.map (spfMap Z.base) x)).monoid Z.log.reduction.toSpf.monoid,
      IsInverseImage s ∧ IsComp (𝓛.map (spfMap Z.base) rfl) s Z.strMap :=
  (𝓛.isInverseImage (spfMap Z.base) rfl).exists_factor (Category.comp_id _) Z.isInverseImage

/-- A log prism over `(Spf T, 𝓛 x)`, as a log prism over `(X, 𝓛)`. -/
noncomputable def ofPointObj (Z : LogPrismOver (𝓛.log (spfPoint x))) : LogPrismOverFunctor 𝓛 where
  base := X.onPrism.elementsMk Z.base.right (X.onSpf.map (spfMap Z.base) x)
  log := Z.log
  isLogStructure := Z.isLogStructure
  isCancelMul := Z.isCancelMul
  deltaLog := Z.deltaLog
  strMap := (exists_pointStrMap Z).choose
  isInverseImage := (exists_pointStrMap Z).choose_spec.1

theorem isComp_ofPointObj (Z : LogPrismOver (𝓛.log (spfPoint x))) : IsComp (𝓛.map (spfMap Z.base) rfl) (ofPointObj Z).strMap Z.strMap :=
  (exists_pointStrMap Z).choose_spec.2

/-- **The two conditions on maps agree** (`proofs.md`, 11.3). Here `f` is a map of bounded prisms over `T`. -/
theorem isComp_iff_of_point {Z Y : LogPrismOver (𝓛.log (spfPoint x))} (f : Z.base ⟶ Y.base)
    (h : X.onPrism.map f.right (X.onSpf.map (spfMap Z.base) x) = X.onSpf.map (spfMap Y.base) x)
    {l : HomOver f.right Z.log.monoid Y.log.monoid} (hl : IsOver f.right l) :
    (∃ t : HomOver ((ofPrism p).map f.right) (𝓛.log (ofPointObj Z).base.val).monoid Y.log.reduction.toSpf.monoid,
      IsComp (𝓛.map ((ofPrism p).map f.right) h) (ofPointObj Y).strMap t ∧ IsComp (ofPointObj Z).strMap (reductionHomOver l hl).toSpf t) ↔
      IsComp Z.strMap (reductionHomOver l hl).toSpf Y.strMap := by
  have h1 : IsComp (𝓛.map (spfMap Z.base) rfl) (𝓛.map ((ofPrism p).map f.right) h) (𝓛.map (spfMap Y.base) rfl) := 𝓛.isComp (spfMap_comp f) _ _ _
  have hZ : IsComp (𝓛.map (spfMap Z.base) rfl) (ofPointObj Z).strMap Z.strMap := isComp_ofPointObj Z
  have hY : IsComp (𝓛.map (spfMap Y.base) rfl) (ofPointObj Y).strMap Y.strMap := isComp_ofPointObj Y
  constructor
  · rintro ⟨t, h2, h3⟩
    have h4 : IsComp (𝓛.map (spfMap Z.base) rfl) t Y.strMap := IsComp.assoc (spfMap_comp f) (Category.comp_id _) h1 h2 hY
    have h5 : IsComp Z.strMap (reductionHomOver l hl).toSpf Y.strMap := IsComp.assoc' (Category.comp_id _) (Category.id_comp _) hZ h3 h4
    exact @h5
  · intro h2
    obtain ⟨t, ht⟩ := exists_isComp (𝓛.map ((ofPrism p).map f.right) h) (ofPointObj Y).strMap (Category.comp_id _)
    obtain ⟨t', ht'⟩ := exists_isComp (ofPointObj Z).strMap (reductionHomOver l hl).toSpf (Category.id_comp ((ofPrism p).map f.right))
    have h3 : IsComp (𝓛.map (spfMap Z.base) rfl) t Y.strMap := IsComp.assoc (spfMap_comp f) (Category.comp_id _) h1 ht hY
    have h4 : IsComp (𝓛.map (spfMap Z.base) rfl) t' Y.strMap := IsComp.assoc (Category.comp_id _) (Category.id_comp _) hZ ht' h2
    have ho : IsOver (M := 𝓛.log (ofPointObj Z).base.val) (M' := Y.log.reduction.toSpf) _ t := IsOver.of_isComp
      (L := 𝓛.log (ofPointObj Z).base.val) (L' := 𝓛.log (ofPointObj Y).base.val) (L'' := Y.log.reduction.toSpf) (Category.comp_id _)
      (𝓛.isInverseImage _ _).isOver (ofPointObj Y).isInverseImage.isOver ht
    have ho' : IsOver (M := 𝓛.log (ofPointObj Z).base.val) (M' := Y.log.reduction.toSpf) _ t' := IsOver.of_isComp
      (L := 𝓛.log (ofPointObj Z).base.val) (L' := Z.log.reduction.toSpf) (L'' := Y.log.reduction.toSpf) (Category.id_comp _)
      (ofPointObj Z).isInverseImage.isOver (isOver_toSpf_iff.mpr (isOver_reductionHomOver _ hl)) ht'
    obtain rfl : t = t' := ((𝓛.isInverseImage (spfMap Z.base) rfl).existsUnique_factor_over (spfMap_comp f) Y.isInverseImage.isLogStructure
      Y.strMap Y.isInverseImage.isOver).unique ⟨ho, h3⟩ ⟨ho', h4⟩
    exact ⟨t, ht, ht'⟩

theorem map_point {S S' : PrismsOver p T.ring} (f : S ⟶ S') : X.onPrism.map f.right (X.onSpf.map (spfMap S) x) = X.onSpf.map (spfMap S') x :=
  (X.onSpf.map_comp_apply (spfMap S) ((ofPrism p).map f.right) (spfPoint x)).symm.trans
    (congrArg (fun k ↦ X.onSpf.map k (spfPoint x)) (spfMap_comp f))

variable (𝓛 x)

/-- **The functor from log prisms over `(Spf T, 𝓛 x)` to log prisms over `(X, 𝓛)`** (`proofs.md`, 11.4 (b)). -/
noncomputable def ofPoint : LogPrismOver (𝓛.log (spfPoint x)) ⥤ LogPrismOverFunctor 𝓛 where
  obj := ofPointObj
  map f := ⟨⟨(LogPrismOver.Hom.base f).right, map_point (LogPrismOver.Hom.base f)⟩, LogPrismOver.Hom.log f, LogPrismOver.Hom.isOver f,
    LogPrismOver.Hom.isCompatible f, (isComp_iff_of_point (LogPrismOver.Hom.base f) (map_point _) _).mpr (LogPrismOver.Hom.isComp f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The maps `T ⟶ A / I` that send `x` to the point of a log prism over `(X, 𝓛)`. -/
abbrev pointLifts : LogPrismOverFunctor 𝓛 ⥤ Type u := lifts 𝓛 (FormalFunctor.ofPoint x)

/-- The functor from log prisms over `(Spf T, 𝓛 x)` to pairs of a log prism over `(X, 𝓛)` and a map `T ⟶ A / I` that sends `x` to its point. -/
noncomputable def pointToElements : LogPrismOver (𝓛.log (spfPoint x)) ⥤ (pointLifts 𝓛 x).Elements where
  obj Z := (pointLifts 𝓛 x).elementsMk (ofPointObj Z) ⟨spfMap Z.base, rfl⟩
  map f := ⟨(ofPoint 𝓛 x).map f, Subtype.ext (spfMap_comp (LogPrismOver.Hom.base f))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem pointToElements_comp_π : pointToElements 𝓛 x ⋙ Functor.Elements.π _ = ofPoint 𝓛 x := rfl

variable {𝓛 x} in
/-- A log prism over `(X, 𝓛)` with a map from `T` is a log prism over `(Spf T, 𝓛 x)`. -/
theorem exists_ofPointObj_eq (Z : LogPrismOverFunctor 𝓛) (r : SpfCat.ring T ⟶ (ofPrism p).obj Z.base.obj) (hr : X.onSpf.map r x = Z.base.val) :
    ∃ Z' : LogPrismOver (𝓛.log (spfPoint x)), ∃ e : ofPointObj Z' = Z, spfMap Z'.base ≫ (ofPrism p).map (eqToHom (congrArg (·.base.obj) e)) = r := by
  obtain ⟨@⟨A, a⟩, L, h1, h2, δ, s, hs⟩ := Z
  change SpfCat.ring T ⟶ (ofPrism p).obj A at r
  change X.onSpf.map r x = a at hr
  subst hr
  obtain ⟨t, ht, ht'⟩ := (𝓛.isInverseImage r rfl).exists_comp (Category.comp_id r) hs
  let Z' : LogPrismOver (𝓛.log (spfPoint x)) := ⟨StructuredArrow.mk (Y := A) r, L, h1, h2, δ, t, ht⟩
  have h3 : (ofPointObj Z').strMap = s := ((𝓛.isInverseImage (spfMap Z'.base) rfl).existsUnique_factor_over (Category.comp_id _) ht.isLogStructure
    t ht.isOver).unique ⟨(ofPointObj Z').isInverseImage.isOver, isComp_ofPointObj Z'⟩ ⟨hs.isOver, ht'⟩
  refine ⟨Z', ?_, ?_⟩
  · subst h3
    rfl
  · exact Category.comp_id r

/-- **Log prisms over `(Spf T, 𝓛 x)` are log prisms over `(X, 𝓛)` with a map from `T`** (`proofs.md`, 11.4 (b)). -/
instance isEquivalence_pointToElements : (pointToElements 𝓛 x).IsEquivalence where
  faithful := ⟨fun {_ _ f g} h ↦ by
    have h7 := congrArg Functor.Elements.Hom.hom h
    obtain ⟨a, l, h1, h2, h3⟩ := f
    obtain ⟨b, m, h4, h5, h6⟩ := g
    obtain rfl : a = b := StructuredArrow.hom_ext _ _ (congrArg (fun k ↦ (Hom.base (𝓛 := 𝓛) k).hom) h7)
    have h8 := Hom.mk.inj h7
    obtain rfl : l = m := eq_of_heq h8.2
    rfl⟩
  full := ⟨fun {Z Y} f ↦ by
    let b : Z.base ⟶ Y.base := StructuredArrow.homMk (Hom.base f.hom).hom (congrArg Subtype.val f.map_val)
    exact ⟨⟨b, Hom.log f.hom, Hom.isOver f.hom, Hom.isCompatible f.hom,
      (isComp_iff_of_point b (Hom.base f.hom).map_val (Hom.isOver f.hom)).mp (Hom.isComp f.hom)⟩, rfl⟩⟩
  essSurj := ⟨fun z ↦ by
    obtain @⟨Z, r, hr⟩ := z
    obtain ⟨Z', rfl, h⟩ := exists_ofPointObj_eq (x := x) Z r hr
    have h1 : spfMap Z'.base = r := (Category.comp_id _).symm.trans h
    exact ⟨Z', ⟨Functor.Elements.isoMk (Iso.refl _) (Subtype.ext (((spf T).onPrism.map_id_apply _ _).trans h1))⟩⟩⟩

instance : (ofPoint 𝓛 x).Faithful where
  map_injective h := (pointToElements 𝓛 x).map_injective (Functor.Elements.hom_ext h)

variable {𝓛 x} in
/-- A map of log prisms over `(X, 𝓛)` that is compatible with the maps from `T` is a map over `(Spf T, 𝓛 x)`. -/
theorem exists_ofPoint_map {Z Y : LogPrismOver (𝓛.log (spfPoint x))} (f : ofPointObj Z ⟶ ofPointObj Y)
    (h : spfMap Z.base ≫ (ofPrism p).map (Hom.base f).hom = spfMap Y.base) : ∃ f' : Z ⟶ Y, (ofPoint 𝓛 x).map f' = f := by
  obtain ⟨f', hf'⟩ := (pointToElements 𝓛 x).map_surjective (X := Z) (Y := Y) ⟨f, Subtype.ext h⟩
  exact ⟨f', congrArg Functor.Elements.Hom.hom hf'⟩

end Point

/-- **The comparison in the affine case** (`proofs.md`, 11.3). If `x` identifies `Spf T` with `X`, then log prisms over `(X, 𝓛)` are log prisms over
`(Spf T, 𝓛 x)`. -/
theorem isEquivalence_ofPoint_of_bijective {T : CompleteRing.{u} p} {x : X.obj T} (hx : ∀ S, Function.Bijective ((FormalFunctor.ofPoint x).app S)) :
    (ofPoint 𝓛 x).IsEquivalence := by
  have h (Z : LogPrismOverFunctor 𝓛) (r r' : (pointLifts 𝓛 x).obj Z) : r = r' := Subtype.ext ((hx _).1 (r.2.trans r'.2.symm))
  have h1 : (Functor.Elements.π (pointLifts 𝓛 x)).IsEquivalence := {
    full := ⟨fun {z z'} f ↦ ⟨⟨f, h _ _ _⟩, rfl⟩⟩
    essSurj := ⟨fun Z ↦
      let ⟨r, hr⟩ := (hx _).2 Z.base.val
      ⟨(pointLifts 𝓛 x).elementsMk Z ⟨r, hr⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact Functor.isEquivalence_trans (pointToElements 𝓛 x) (Functor.Elements.π _)

/-- **Log structures in the affine case** (`proofs.md`, 11.2 (a)). If `x` identifies `Spf T` with `X`, then every log structure on `Spf T` comes from
one on `X`. -/
theorem exists_isInverseImage_of_bijective {T : CompleteRing.{u} p} {x : X.obj T} (hx : ∀ S, Function.Bijective ((FormalFunctor.ofPoint x).app S))
    (L : PrelogStructure (structureRing p) (SpfCat.ring T)) :
    ∃ (𝓛 : LogFamily (structureRing p) X.onSpf) (h : HomOver (𝟙 (SpfCat.ring T)) L.monoid (𝓛.log (spfPoint x)).monoid), IsInverseImage h := by
  choose e he using fun S ↦ (hx S).2
  have he' {Y Y' : SpfCat.{u} p} (f : Y ⟶ Y') (y : X.onSpf.obj Y) : SpfCat.homOfRing (e _ y) ≫ f = SpfCat.homOfRing (e _ (X.onSpf.map f y)) := by
    have h1 : e _ y ≫ (SpfCat.completeRing p).map f = e _ (X.onSpf.map f y) := (hx _).1
      ((NatTrans.naturality_apply (FormalFunctor.ofPoint x) ((SpfCat.completeRing p).map f) (e _ y)).trans
        ((congrArg (X.map ((SpfCat.completeRing p).map f)) (he _ y)).trans (he _ _).symm))
    exact (SpfCat.homOfRing_comp _ f).trans (congrArg SpfCat.homOfRing h1)
  obtain ⟨𝓛, h, H, -⟩ := LogFamily.exists_of_logStructure (Y := X.onSpf) L (fun {Y} y ↦ SpfCat.homOfRing (e ((SpfCat.completeRing p).obj Y) y)) he'
  have h1 : SpfCat.homOfRing (X := SpfCat.ring T) (e T x) = 𝟙 (SpfCat.ring T) := (hx T).1 ((he _ _).trans (FormalFunctor.ofPoint_id x).symm)
  have h2 : ∃ k : HomOver (SpfCat.homOfRing (X := SpfCat.ring T) (e T x)) L.monoid (𝓛.log (spfPoint x)).monoid, IsInverseImage k := ⟨_, H (spfPoint x)⟩
  rw [h1] at h2
  exact ⟨𝓛, h2⟩

/-- **The comparison for `X = Spf R`** (`proofs.md`, 11.3). -/
theorem isEquivalence_ofPoint_id {R : CompleteRing.{u} p} (𝓛 : LogFamily (structureRing p) (spf R).onSpf) :
    (ofPoint 𝓛 (X := spf R) (𝟙 R)).IsEquivalence :=
  isEquivalence_ofPoint_of_bijective 𝓛 fun S ↦ by
    convert Function.bijective_id (α := (R ⟶ S)) using 1
    exact funext fun f ↦ Category.id_comp (obj := CompleteRing.{u} p) f

end LogPrismOverFunctor

end TauCeti
