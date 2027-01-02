/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.PointFamily
public import LogPrismatic.Prismatic.Log.LogPrismOverFunctor

/-!
# Log prisms over a log structure on the étale site

Let `X` be a functor on complete rings with étale points, for example the functor of points of a `p`-adic formal scheme, and let `M` be a log structure on
the affine étale site of `X`. A log prism over `(X, M)` is a bounded prism `(A, I)` with an integral log structure, an operation `δ_log`, a map
`ρ : Spf (A / I) → X` and a strict homomorphism from the inverse image of `M` to the restriction of the log structure to `Spf (A / I)`. This is the
definition in the literature, where `M` is given on the étale site of `X` only and no inverse images are chosen (`proofs.md`, 11.13 and 11.14).

If `𝓛` is the log structure on the functor `X` that is given by all inverse images of `M`, then the category of log prisms over `(X, M)` is equivalent to
the category of log prisms over `(X, 𝓛)` from `LogPrismatic.Prismatic.Log.LogPrismOverFunctor`.

## Main definitions

* `LogPrismOverSite M`: log prisms over `(X, M)`.
* `LogPrismOverSite.ofFamily N`: the functor from log prisms over `(X, 𝓛)`, for a choice `N` of inverse images.

## Main results

* `LogPrismOverSite.isEquivalence_ofFamily`.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037, 3.3 and 4.1.
* H. Du, T. Liu, Y. S. Moon, K. Shimizu, *Log prismatic F-crystals and purity*, 2.3.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure EtaleGeometry.HomOver EtaleGeometry.EtalePoints FormalFunctor

open SpfCat (structureRing ofPrism)

variable {p : ℕ} [Fact p.Prime] {X : FormalFunctor.{u} p} {𝔼 : EtalePoints X.onSpf}

/-- **Log prisms over `(X, M)`**, for a log structure `M` on the affine étale site of `X` (`proofs.md`, 11.14). -/
structure LogPrismOverSite (M : SiteLog 𝔼 (structureRing p)) where
  /-- The bounded prism `(A, I)` with the point `ρ` of `X` with values in `A / I`. -/
  base : X.onPrism.Elements
  /-- The log structure on the étale site of `Spf A`. -/
  log : PrelogStructure (ring p) base.obj
  isLogStructure : log.IsLogStructure
  isCancelMul (B : EtalePrism base.obj) : IsCancelMul (log.monoid.obj B)
  /-- The operation `δ_log`. -/
  deltaLog : log.DeltaLog
  /-- The homomorphism from the inverse image of `M` along `ρ` to the restriction of the log structure to `Spf (A / I)`. -/
  strMap : PointHom (T := (ofPrism p).obj base.obj) base.val M.monoid log.reduction.toSpf.monoid
  /-- The homomorphism is strict. -/
  isInverseImageAt : SiteLog.IsInverseImageAt strMap

namespace LogPrismOverSite

variable {M : SiteLog 𝔼 (structureRing p)}

/-- Maps: maps `(A, I) → (A', I')` of prisms that send `ρ` to `ρ'`, with a homomorphism of log structures that is compatible with `δ_log` and with
the homomorphisms from the inverse images of `M`. -/
structure Hom (Z Y : LogPrismOverSite M) where
  /-- The map of prisms with points of `X`. -/
  base : Z.base ⟶ Y.base
  /-- The homomorphism of log structures. -/
  log : HomOver base.hom Z.log.monoid Y.log.monoid
  isOver : IsOver base.hom log
  isCompatible : Z.deltaLog.IsCompatible Y.deltaLog log
  comp_strMap : Z.strMap.comp (reductionHomOver log isOver).toSpf Y.strMap base.map_val

variable {Z Y W : LogPrismOverSite M}

theorem Hom.ext' {f g : Hom Z Y} (h : f.base = g.base) (h' : ∀ {B : EtalePrism Z.base.obj} {B' : EtalePrism Y.base.obj}
    (k : (EtalePrism.toPrism _).obj B ⟶ (EtalePrism.toPrism _).obj B') (w : B.str ≫ k = f.base.hom ≫ B'.str)
      (w' : B.str ≫ k = g.base.hom ≫ B'.str) (x : Z.log.monoid.obj B), f.log.app k w x = g.log.app k w' x) : f = g := by
  obtain ⟨a, l, _, _, _⟩ := f
  obtain ⟨b, m, _, _, _⟩ := g
  obtain rfl : a = b := h
  have h1 : l = m := by
    ext B B' k w x
    exact h' k w w x
  subst h1
  rfl

/-- The identity. -/
def Hom.id (Z : LogPrismOverSite M) : Hom Z Z where
  base := 𝟙 _
  log := HomOver.id _
  isOver := isOver_id _
  isCompatible := Z.deltaLog.isCompatible_id
  comp_strMap := by
    have h1 : reductionHomOver (HomOver.id Z.log.monoid) (isOver_id _) = HomOver.id Z.log.reduction.monoid :=
      reduction_hom_ext (by ext B B' k w x; rfl)
    have h2 : Z.strMap.comp (HomOver.id (𝒜 := SpfCat.{u} p) Z.log.reduction.toSpf.monoid) Z.strMap (X.onSpf.map_id_apply _ _) :=
      PointHom.comp_ofNatTrans_iff.mpr rfl
    rw [h1]
    exact @h2

/-- The composition. -/
noncomputable def Hom.comp (f : Hom Z Y) (g : Hom Y W) : Hom Z W where
  base := f.base ≫ g.base
  log := f.log.comp g.log
  isOver := IsOver.comp f.isOver g.isOver
  isCompatible := DeltaLog.IsCompatible.comp f.isCompatible g.isCompatible
  comp_strMap := by
    have h1 : IsComp (reductionHomOver f.log f.isOver).toSpf (reductionHomOver g.log g.isOver).toSpf
      (reductionHomOver (f.log.comp g.log) (IsOver.comp f.isOver g.isOver)).toSpf :=
        isComp_toSpf_iff.mpr (isComp_reductionHomOver (isComp_comp f.log g.log) _ _ _)
    exact PointHom.comp_trans ((ofPrism p).map_comp _ _).symm _ _ _ f.comp_strMap g.comp_strMap h1

noncomputable instance : Category (LogPrismOverSite M) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext' (Category.id_comp f.base) fun k w w' x ↦ f.log.id_comp_app k w w' x
  comp_id f := Hom.ext' (Category.comp_id f.base) fun k w w' x ↦ f.log.comp_id_app k w w' x
  assoc f g h := Hom.ext' (Category.assoc f.base g.base h.base) fun k w w' x ↦ f.log.comp_assoc_app g.log h.log k w w' x

variable (M) in
/-- The functor to bounded prisms. -/
noncomputable def toPrism : LogPrismOverSite M ⥤ BoundedPrismCat.{u} p where
  obj Z := Z.base.obj
  map f := (Hom.base f).hom

/-! ### The comparison -/

variable (N : M.InverseImages)

/-- The log prism over `(X, M)` of a log prism over `(X, 𝓛)`. -/
noncomputable def ofFamilyObj (Z : LogPrismOverFunctor N.family) : LogPrismOverSite M where
  base := Z.base
  log := Z.log
  isLogStructure := Z.isLogStructure
  isCancelMul := Z.isCancelMul
  deltaLog := Z.deltaLog
  strMap := (N.hom (T := (ofPrism p).obj Z.base.obj) Z.base.val).postcomp Z.strMap.toNatTrans
  isInverseImageAt := (N.isInverseImageAt (T := (ofPrism p).obj Z.base.obj) _).of_comp Z.isInverseImage (PointHom.comp_toNatTrans _ _)

theorem comp_strMap_ofFamilyObj (Z : LogPrismOverFunctor N.family) :
    (N.hom (T := (ofPrism p).obj Z.base.obj) Z.base.val).comp Z.strMap (ofFamilyObj N Z).strMap (X.onSpf.map_id_apply _ _) := PointHom.comp_toNatTrans _ _

/-- The condition on maps of log prisms over `(X, 𝓛)` is the condition on maps of log prisms over `(X, M)`. -/
theorem isComp_iff {Z Y : LogPrismOverFunctor N.family} (f : Z.base ⟶ Y.base) {l : HomOver f.hom Z.log.monoid Y.log.monoid} (hl : IsOver f.hom l) :
    (∃ t : HomOver ((ofPrism p).map f.hom) (N.family.log Z.base.val).monoid Y.log.reduction.toSpf.monoid,
      IsComp (N.family.map ((ofPrism p).map f.hom) f.map_val) Y.strMap t ∧ IsComp Z.strMap (reductionHomOver l hl).toSpf t) ↔
      (ofFamilyObj N Z).strMap.comp (reductionHomOver l hl).toSpf (ofFamilyObj N Y).strMap f.map_val := by
  have h1 := N.comp_map ((ofPrism p).map f.hom) f.map_val
  have h2 := comp_strMap_ofFamilyObj N Z
  have h3 := comp_strMap_ofFamilyObj N Y
  constructor
  · rintro ⟨t, h4, h5⟩
    exact PointHom.comp_of_isComp h2 f.map_val (PointHom.comp_trans (Category.comp_id ((ofPrism p).map f.hom)) f.map_val (X.onSpf.map_id_apply _ _) f.map_val h1 h3 h4) h5
  · intro h
    obtain ⟨t, ht⟩ := exists_isComp (N.family.map ((ofPrism p).map f.hom) f.map_val) Y.strMap (Category.comp_id _)
    obtain ⟨t', ht'⟩ := exists_isComp Z.strMap (reductionHomOver l hl).toSpf (Category.id_comp ((ofPrism p).map f.hom))
    have h6 : IsOver (M := N.family.log Z.base.val) (M' := Y.log.reduction.toSpf) _ t := IsOver.of_isComp
      (L := N.family.log Z.base.val) (L' := N.family.log Y.base.val) (L'' := Y.log.reduction.toSpf) (Category.comp_id _)
      (N.family.isInverseImage _ _).isOver Y.isInverseImage.isOver ht
    have h7 : IsOver (M := N.family.log Z.base.val) (M' := Y.log.reduction.toSpf) _ t' := IsOver.of_isComp
      (L := N.family.log Z.base.val) (L' := Z.log.reduction.toSpf) (L'' := Y.log.reduction.toSpf) (Category.id_comp _) Z.isInverseImage.isOver
      (isOver_toSpf_iff.mpr (isOver_reductionHomOver _ hl)) ht'
    obtain rfl : t = t' := ((N.isInverseImageAt (T := (ofPrism p).obj Z.base.obj) Z.base.val).existsUnique _ f.map_val
      (isLogStructure_toSpf_iff.mpr (Y.isLogStructure.reduction Y.isCancelMul)) (ofFamilyObj N Y).strMap (ofFamilyObj N Y).isInverseImageAt.isOver).unique
      ⟨h6, PointHom.comp_trans (Category.comp_id ((ofPrism p).map f.hom)) f.map_val (X.onSpf.map_id_apply _ _) f.map_val h1 h3 ht⟩
      ⟨h7, PointHom.comp_trans (Category.id_comp ((ofPrism p).map f.hom)) (X.onSpf.map_id_apply _ _) f.map_val f.map_val h2 h ht'⟩
    exact ⟨t, ht, ht'⟩

/-- **The functor** from log prisms over `(X, 𝓛)` to log prisms over `(X, M)`. -/
noncomputable def ofFamily : LogPrismOverFunctor N.family ⥤ LogPrismOverSite M where
  obj := ofFamilyObj N
  map f := {
    base := LogPrismOverFunctor.Hom.base f
    log := LogPrismOverFunctor.Hom.log f
    isOver := LogPrismOverFunctor.Hom.isOver f
    isCompatible := LogPrismOverFunctor.Hom.isCompatible f
    comp_strMap := (isComp_iff N _ _).mp (LogPrismOverFunctor.Hom.isComp f) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor does not change the prism. -/
theorem ofFamily_comp_toPrism : ofFamily N ⋙ toPrism M = LogPrismOverFunctor.toPrism N.family := rfl

/-- **The comparison** (`proofs.md`, 11.14): log prisms over `(X, M)` are log prisms over `(X, 𝓛)`, if `𝓛` is the log structure on the functor `X` that
consists of inverse images of `M`. -/
theorem isEquivalence_ofFamily [EssentiallySmall.{u} 𝔼.Site] : (ofFamily N).IsEquivalence where
  faithful := ⟨fun {Z Y f g} h ↦ LogPrismOverFunctor.Hom.ext' (congrArg Hom.base h) fun k w w' x ↦ by
    have h1 {f' g' : ofFamilyObj N Z ⟶ ofFamilyObj N Y} (e : f' = g') (w : _ ≫ k = (Hom.base f').hom ≫ _) (w' : _ ≫ k = (Hom.base g').hom ≫ _) :
      (Hom.log f').app k w x = (Hom.log g').app k w' x := by subst e; rfl
    exact h1 h w w'⟩
  full := ⟨fun {Z Y} f ↦ ⟨{
    base := Hom.base f
    log := Hom.log f
    isOver := Hom.isOver f
    isCompatible := Hom.isCompatible f
    isComp := (isComp_iff N _ _).mpr (Hom.comp_strMap f) }, rfl⟩⟩
  essSurj := ⟨fun Z ↦ by
    have hm := N.isInverseImageAt (T := (ofPrism p).obj Z.base.obj) Z.base.val
    obtain ⟨s, ⟨h1, h2⟩, -⟩ := hm.existsUnique (𝟙 _) (X.onSpf.map_id_apply _ _) Z.isInverseImageAt.isLogStructure Z.strMap Z.isInverseImageAt.isOver
    let Z' : LogPrismOverFunctor N.family := ⟨Z.base, Z.log, Z.isLogStructure, Z.isCancelMul, Z.deltaLog, s,
      SiteLog.isInverseImage_of_comp hm Z.isInverseImageAt _ h1 h2⟩
    have h3 : (ofFamilyObj N Z').strMap = Z.strMap := by
      have h4 := PointHom.comp_ofNatTrans_iff.mp (show (N.hom (T := (ofPrism p).obj Z.base.obj) Z.base.val).comp (ofNatTrans s.toNatTrans) Z.strMap
        (X.onSpf.map_id_apply _ _) from (ofNatTrans_toNatTrans s).symm ▸ h2)
      exact h4
    have h4 (a) (ha : SiteLog.IsInverseImageAt a) (h : (ofFamilyObj N Z').strMap = a) :
        ofFamilyObj N Z' = ⟨Z.base, Z.log, Z.isLogStructure, Z.isCancelMul, Z.deltaLog, a, ha⟩ := by
      subst h
      rfl
    exact ⟨Z', ⟨eqToIso (h4 _ Z.isInverseImageAt h3)⟩⟩⟩

/-- All maps of log prisms over `(X, M)` are strict. -/
theorem isInverseImage_log [EssentiallySmall.{u} 𝔼.Site] {Z Y : LogPrismOverSite M} (f : Z ⟶ Y) : IsInverseImage (Hom.log f) :=
  (isInverseImage_reductionHomOver_iff Y.isLogStructure Z.isCancelMul Y.isCancelMul (Hom.isOver f)).mp (isInverseImage_toSpf_iff.mp
    (SiteLog.isInverseImage_of_comp Z.isInverseImageAt Y.isInverseImageAt (Hom.base f).map_val (isOver_toSpf_iff.mpr (isOver_reductionHomOver _ (Hom.isOver f)))
      (Hom.comp_strMap f)))

end LogPrismOverSite

end TauCeti
