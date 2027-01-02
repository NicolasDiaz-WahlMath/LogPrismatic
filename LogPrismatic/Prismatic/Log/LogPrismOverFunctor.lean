/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.LogFamily
public import LogPrismatic.Prismatic.Etale.Points
public import LogPrismatic.Prismatic.Log.LogPrismBaseChange

/-!
# The log prismatic site over a functor

Let `X` be a functor from `p`-complete rings to sets with a log structure `𝓛`, for example a `p`-adic formal scheme. A *log prism over `(X, 𝓛)`* is
a bounded prism `(A, I)` with a point `ρ ∈ X (A / I)`, an integral log structure `𝓜` on the étale site of `Spf A` with a `δ_log`-structure, and an
isomorphism of the log structure `𝓛 ρ` with the restriction of `𝓜` to `Spf (A / I)` (`proofs.md`, 11.3). The opposite category is the absolute log
prismatic site of `(X, 𝓛)`. The theory is the same as for `X = Spf R` in `LogPrismOver.lean`: the map `Spf (A / I) → X` occurs only through the log
structure `𝓛 ρ`.

## Main definitions

* `LogPrismOverFunctor 𝓛`, with its structure of category.
* `LogPrismOverFunctor.toPoints 𝓛`: the functor to the pairs of a bounded prism `(A, I)` and an element of `X (A / I)`.
* `LogPrismOverFunctor.toPrism 𝓛`: the functor to bounded prisms.

## Main results

* `LogPrismOverFunctor.isInverseImage_log`: all maps of log prisms are strict.
* `LogPrismOverFunctor.exists_baseChange`, `LogPrismOverFunctor.existsUnique_desc`, and the instance of `IsOpfiberedInGroupoids`.
* `LogPrismOverFunctor.isIso_iff`.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.0a and §8.20.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure EtaleGeometry.HomOver FormalFunctor

open SpfCat (structureRing ofPrism)

variable {p : ℕ} [Fact p.Prime] {X : FormalFunctor.{u} p}

/-- **Log prisms over `(X, 𝓛)`** (`proofs.md`, 11.3). -/
structure LogPrismOverFunctor (𝓛 : LogFamily (structureRing p) X.onSpf) where
  /-- The bounded prism `(A, I)` with the point `ρ` of `X` with values in `A / I`. -/
  base : X.onPrism.Elements
  /-- The log structure on the étale site of `Spf A`. -/
  log : PrelogStructure (ring p) base.obj
  isLogStructure : log.IsLogStructure
  isCancelMul (B : EtalePrism base.obj) : IsCancelMul (log.monoid.obj B)
  /-- The operation `δ_log`. -/
  deltaLog : log.DeltaLog
  /-- The homomorphism from `𝓛 ρ` to the restriction of the log structure to `Spf (A / I)`. -/
  strMap : HomOver (𝟙 ((ofPrism p).obj base.obj)) (𝓛.log base.val).monoid log.reduction.toSpf.monoid
  /-- The homomorphism is an isomorphism, or equivalently strict. -/
  isInverseImage : IsInverseImage strMap

namespace LogPrismOverFunctor

variable {𝓛 : LogFamily (structureRing p) X.onSpf}

/-- Maps: maps `(A, I) → (A', I')` of prisms that send `ρ` to `ρ'`, with a homomorphism of log structures that is compatible with `δ_log` and with
the homomorphisms from `𝓛`. In the last condition `t` is the common value of the two compositions. -/
structure Hom (Z Y : LogPrismOverFunctor 𝓛) where
  /-- The map of prisms with points of `X`. -/
  base : Z.base ⟶ Y.base
  /-- The homomorphism of log structures. -/
  log : HomOver base.hom Z.log.monoid Y.log.monoid
  isOver : IsOver base.hom log
  isCompatible : Z.deltaLog.IsCompatible Y.deltaLog log
  isComp : ∃ t : HomOver ((ofPrism p).map base.hom) (𝓛.log Z.base.val).monoid Y.log.reduction.toSpf.monoid,
    IsComp (𝓛.map ((ofPrism p).map base.hom) base.map_val) Y.strMap t ∧ IsComp Z.strMap (reductionHomOver log isOver).toSpf t

variable {Z Y W : LogPrismOverFunctor 𝓛}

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
def Hom.id (Z : LogPrismOverFunctor 𝓛) : Hom Z Z where
  base := 𝟙 _
  log := HomOver.id _
  isOver := isOver_id _
  isCompatible := Z.deltaLog.isCompatible_id
  isComp := by
    have h1 : reductionHomOver (HomOver.id Z.log.monoid) (isOver_id _) = HomOver.id Z.log.reduction.monoid :=
      reduction_hom_ext (by ext B B' k w x; rfl)
    rw [h1]
    have h2 : IsComp Z.strMap (HomOver.id (𝒜 := SpfCat.{u} p) Z.log.reduction.toSpf.monoid) Z.strMap := isComp_id_right _
    have h3 : IsComp (HomOver.id (𝓛.log Z.base.val).monoid) Z.strMap Z.strMap := isComp_id_left _
    rw [← 𝓛.map_id] at h3
    exact ⟨Z.strMap, @h3, @h2⟩

/-- The composition. -/
noncomputable def Hom.comp (f : Hom Z Y) (g : Hom Y W) : Hom Z W where
  base := f.base ≫ g.base
  log := f.log.comp g.log
  isOver := IsOver.comp f.isOver g.isOver
  isCompatible := DeltaLog.IsCompatible.comp f.isCompatible g.isCompatible
  isComp := by
    obtain ⟨t₁, h1, h2⟩ := f.isComp
    obtain ⟨t₂, h3, h4⟩ := g.isComp
    have e : (ofPrism p).map f.base.hom ≫ (ofPrism p).map g.base.hom = (ofPrism p).map (f.base ≫ g.base).hom := ((ofPrism p).map_comp _ _).symm
    obtain ⟨t, h5⟩ := exists_isComp t₁ (reductionHomOver g.log g.isOver).toSpf e
    have h6 : IsComp (reductionHomOver f.log f.isOver).toSpf (reductionHomOver g.log g.isOver).toSpf
      (reductionHomOver (f.log.comp g.log) (IsOver.comp f.isOver g.isOver)).toSpf :=
        isComp_toSpf_iff.mpr (isComp_reductionHomOver (isComp_comp f.log g.log) _ _ _)
    have h7 : IsComp (𝓛.map ((ofPrism p).map f.base.hom) f.base.map_val) t₂ t :=
      IsComp.assoc (Category.comp_id _) (Category.id_comp _) h1 h4 h5
    have h8 : IsComp (𝓛.map _ f.base.map_val) (𝓛.map _ g.base.map_val) (𝓛.map _ (f.base ≫ g.base).map_val) := 𝓛.isComp e _ _ _
    exact ⟨t, IsComp.assoc' e (Category.comp_id _) h8 h3 h7, IsComp.assoc (Category.id_comp _) e h2 h6 h5⟩

noncomputable instance : Category (LogPrismOverFunctor 𝓛) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp {Z Y} f := Hom.ext' (Category.id_comp f.base) fun {B B'} k w w' x ↦ by
    have h1 : B.str ≫ 𝟙 _ = 𝟙 Z.base.obj ≫ B.str := (Category.comp_id _).trans (Category.id_comp _).symm
    refine (HomOver.comp_app (HomOver.id _) f.log (𝟙 _) k h1 w' (Category.id_comp k) w x).trans (congrArg _ ?_)
    exact (HomOver.id_app (F := Z.log.monoid) (𝟙 B) h1 x).trans (map_id_apply Z.log.monoid B x)
  comp_id {Z Y} f := Hom.ext' (Category.comp_id f.base) fun {B B'} k w w' x ↦ by
    have h1 : B'.str ≫ 𝟙 _ = 𝟙 Y.base.obj ≫ B'.str := (Category.comp_id _).trans (Category.id_comp _).symm
    refine (HomOver.comp_app f.log (HomOver.id _) k (𝟙 _) w' h1 (Category.comp_id k) w x).trans ?_
    exact (HomOver.id_app (F := Y.log.monoid) (𝟙 B') h1 _).trans (map_id_apply Y.log.monoid B' _)
  assoc {_ _ _ _} f g h := Hom.ext' (Category.assoc f.base g.base h.base) fun {B B'} k w w' x ↦ by
    obtain ⟨C, a, b, sq, hb, rfl⟩ := HomOver.exists_factor (g := f.base.hom) (g' := g.base.hom ≫ h.base.hom) k w'
    obtain ⟨D, c, d, sq', hd, rfl⟩ := HomOver.exists_factor (g := g.base.hom) (g' := h.base.hom) b hb
    have h1 : ofBase B ≫ a ≫ c = (f.base.hom ≫ g.base.hom) ≫ ofBase D := by rw [reassoc_of% sq.w, sq'.w, Category.assoc]
    refine (HomOver.comp_app (f.log.comp g.log) h.log (a ≫ c) d h1 hd (Category.assoc _ _ _) w x).trans ?_
    refine Eq.trans ?_ (HomOver.comp_app f.log (g.log.comp h.log) a (c ≫ d) sq.w hb rfl w' x).symm
    exact (congrArg _ (HomOver.comp_app f.log g.log a c sq.w sq'.w rfl h1 x)).trans
      (HomOver.comp_app g.log h.log c d sq'.w hd rfl hb _).symm

variable (𝓛) in
/-- The functor `U` to bounded prisms `(A, I)` with an element of `X (A / I)`. -/
noncomputable def toPoints : LogPrismOverFunctor 𝓛 ⥤ X.onPrism.Elements where
  obj Z := Z.base
  map f := Hom.base f

variable (𝓛) in
/-- The functor to bounded prisms. -/
noncomputable abbrev toPrism : LogPrismOverFunctor 𝓛 ⥤ BoundedPrismCat.{u} p := toPoints 𝓛 ⋙ Functor.Elements.π X.onPrism

/-- The values of a composition. -/
theorem isComp_log_comp (f : Z ⟶ Y) (g : Y ⟶ W) : IsComp (Hom.log f) (Hom.log g) (Hom.log (f ≫ g)) := isComp_comp _ _

/-- A composition is determined by its two parts. -/
theorem comp_eq_of_isComp {f : Z ⟶ Y} {g : Y ⟶ W} {h : Z ⟶ W} (H : Hom.base f ≫ Hom.base g = Hom.base h)
    (H' : IsComp (Hom.log f) (Hom.log g) (Hom.log h)) : f ≫ g = h := by
  obtain ⟨b, m, h1, h2, h3⟩ := h
  obtain rfl : Hom.base f ≫ Hom.base g = b := H
  have h4 : IsComp (Hom.log f) (Hom.log g) m := H'
  obtain rfl : (Hom.log f).comp (Hom.log g) = m := IsComp.unique rfl (isComp_comp _ _) h4
  rfl

/-- Maps with the same map of prisms are equal if their compositions with a strict map are. -/
theorem hom_ext_of_isComp {e : W ⟶ Z} {f g : Z ⟶ Y} (h : Hom.base f = Hom.base g) (H : IsInverseImage (Hom.log e)) (h' : e ≫ f = e ≫ g) :
    f = g := by
  obtain ⟨a, l, h1, h2, h3⟩ := f
  obtain ⟨b, m, h4, h5, h6⟩ := g
  obtain rfl : a = b := h
  have h7 : IsComp (Hom.log e) l (Hom.log (Hom.comp e ⟨a, l, h1, h2, h3⟩)) := isComp_comp _ _
  have h8 : IsComp (Hom.log e) m (Hom.log (Hom.comp e ⟨a, m, h4, h5, h6⟩)) := isComp_comp _ _
  have h9 : IsComp (Hom.log e) m (Hom.log (Hom.comp e ⟨a, l, h1, h2, h3⟩)) := by
    have h10 : Hom.comp e ⟨a, l, h1, h2, h3⟩ = Hom.comp e ⟨a, m, h4, h5, h6⟩ := h'
    rw [h10]
    exact @h8
  obtain rfl : l = m := (H.existsUnique_factor_over rfl Y.isLogStructure _ (IsOver.comp (Hom.isOver e) h1)).unique ⟨h1, h7⟩ ⟨h4, h9⟩
  rfl

/-! ### Strictness and base change -/

/-- **All maps of log prisms are strict** (`proofs.md`, 11.5 (a)). -/
theorem isInverseImage_log (f : Z ⟶ Y) : IsInverseImage (Hom.log f) := by
  obtain ⟨t, h1, h2⟩ := Hom.isComp f
  have h3 := 𝓛.isInverseImage ((ofPrism p).map (Hom.base f).hom) (Hom.base f).map_val
  have h4 : IsInverseImage t := (h3.comp_iff (Category.comp_id _) Y.isInverseImage.isOver h1).mp Y.isInverseImage
  have h5 : IsInverseImage (L := Z.log.reduction.toSpf) (L' := Y.log.reduction.toSpf)
      (reductionHomOver (Hom.log f) (Hom.isOver f)).toSpf :=
    (Z.isInverseImage.comp_iff (Category.id_comp _) (isOver_toSpf_iff.mpr (isOver_reductionHomOver _ (Hom.isOver f))) h2).mpr h4
  exact (isInverseImage_reductionHomOver_iff Y.isLogStructure Z.isCancelMul Y.isCancelMul (Hom.isOver f)).mp (isInverseImage_toSpf_iff.mp h5)

/-- **Base change** (`proofs.md`, 11.5 (b)). -/
theorem exists_baseChange (Z : LogPrismOverFunctor 𝓛) {S : X.onPrism.Elements} (g : Z.base ⟶ S) :
    ∃ (Y : LogPrismOverFunctor 𝓛) (f : Z ⟶ Y) (e : Y.base = S), Hom.base f ≫ eqToHom e = g := by
  obtain ⟨L, h, H⟩ := exists_isInverseImage Z.log g.hom
  obtain ⟨D, hD⟩ := H.exists_deltaLog Z.deltaLog
  have hc := H.isCancelMul Z.isCancelMul
  have H' : IsInverseImage (L := Z.log.reduction.toSpf) (L' := L.reduction.toSpf) (reductionHomOver h H.isOver).toSpf :=
    isInverseImage_toSpf_iff.mpr (H.reduction hc)
  obtain ⟨t, ht, ht'⟩ := Z.isInverseImage.exists_comp (Category.id_comp ((ofPrism p).map g.hom)) H'
  obtain ⟨σ, hσ, hσ'⟩ := (𝓛.isInverseImage ((ofPrism p).map g.hom) g.map_val).exists_factor (Category.comp_id _) ht
  let Y : LogPrismOverFunctor 𝓛 := ⟨S, L, H.isLogStructure, hc, D, σ, hσ⟩
  let f : Hom Z Y := ⟨g, h, H.isOver, hD, t, hσ', ht'⟩
  exact ⟨Y, f, rfl, Category.comp_id g⟩

theorem existsUnique_desc (f : Z ⟶ Y) (g : Z ⟶ W) (k : Y.base ⟶ W.base) (hk : Hom.base f ≫ k = Hom.base g) :
    ∃! h : Y ⟶ W, Hom.base h = k ∧ f ≫ h = g := by
  have H := isInverseImage_log f
  have hk' : (Hom.base f).hom ≫ k.hom = (Hom.base g).hom := congrArg Functor.Elements.Hom.hom hk
  have e : (ofPrism p).map (Hom.base f).hom ≫ (ofPrism p).map k.hom = (ofPrism p).map (Hom.base g).hom :=
    ((ofPrism p).map_comp _ _).symm.trans (congrArg (ofPrism p).map hk')
  obtain ⟨l, ⟨h1, h2⟩, -⟩ := H.existsUnique_factor_over hk' W.isLogStructure (Hom.log g) (Hom.isOver g)
  have h3 : ∃ t : HomOver ((ofPrism p).map k.hom) (𝓛.log Y.base.val).monoid W.log.reduction.toSpf.monoid,
      IsComp (𝓛.map ((ofPrism p).map k.hom) k.map_val) W.strMap t ∧ IsComp Y.strMap (reductionHomOver l h1).toSpf t := by
    have h4 : IsComp (reductionHomOver (Hom.log f) (Hom.isOver f)).toSpf (reductionHomOver l h1).toSpf (reductionHomOver (Hom.log g) (Hom.isOver g)).toSpf :=
      isComp_toSpf_iff.mpr (isComp_reductionHomOver h2 _ _ _)
    obtain ⟨a, ha, ha'⟩ := Hom.isComp f
    obtain ⟨b, hb, hb'⟩ := Hom.isComp g
    have hf := 𝓛.isInverseImage ((ofPrism p).map (Hom.base f).hom) (Hom.base f).map_val
    -- both compositions have the same composition with the strict homomorphism that belongs to `f`
    obtain ⟨t, ht⟩ := exists_isComp (𝓛.map ((ofPrism p).map k.hom) k.map_val) W.strMap (Category.comp_id _)
    obtain ⟨t', ht'⟩ := exists_isComp Y.strMap (reductionHomOver l h1).toSpf (Category.id_comp ((ofPrism p).map k.hom))
    have h5 : IsComp (𝓛.map ((ofPrism p).map (Hom.base f).hom) (Hom.base f).map_val) t b :=
      IsComp.assoc e (Category.comp_id _) (𝓛.isComp e (Hom.base f).map_val k.map_val (Hom.base g).map_val) ht hb
    have h6 : IsComp a (reductionHomOver l h1).toSpf b := IsComp.assoc' (Category.id_comp _) e ha' h4 hb'
    have h7 : IsComp (𝓛.map ((ofPrism p).map (Hom.base f).hom) (Hom.base f).map_val) t' b :=
      IsComp.assoc (Category.comp_id _) (Category.id_comp _) ha ht' h6
    have ho : IsOver (M := 𝓛.log Y.base.val) (M' := W.log.reduction.toSpf) _ t := IsOver.of_isComp
      (L := 𝓛.log Y.base.val) (L' := 𝓛.log W.base.val) (L'' := W.log.reduction.toSpf) (Category.comp_id _) (𝓛.isInverseImage _ _).isOver W.isInverseImage.isOver ht
    have ho' : IsOver (M := 𝓛.log Y.base.val) (M' := W.log.reduction.toSpf) _ t' := IsOver.of_isComp
      (L := 𝓛.log Y.base.val) (L' := Y.log.reduction.toSpf) (L'' := W.log.reduction.toSpf) (Category.id_comp _) Y.isInverseImage.isOver
      (isOver_toSpf_iff.mpr (isOver_reductionHomOver _ h1)) ht'
    have ho'' : IsOver (M := 𝓛.log Z.base.val) (M' := W.log.reduction.toSpf) _ b := IsOver.of_isComp
      (L := 𝓛.log Z.base.val) (L' := 𝓛.log Y.base.val) (L'' := W.log.reduction.toSpf) e hf.isOver ho h5
    obtain rfl : t = t' := (hf.existsUnique_factor_over e W.isInverseImage.isLogStructure b ho'').unique ⟨ho, h5⟩ ⟨ho', h7⟩
    exact ⟨t, ht, ht'⟩
  let h : Hom Y W := ⟨k, l, h1, H.isCompatible hk' h1 h2 (Hom.isCompatible f) (Hom.isCompatible g), h3⟩
  have h6 : f ≫ h = g := comp_eq_of_isComp (g := h) hk h2
  exact ⟨h, ⟨rfl, h6⟩, fun h' ⟨h7, h8⟩ ↦ hom_ext_of_isComp (e := f) h7 H (h8.trans h6.symm)⟩

noncomputable instance : IsOpfiberedInGroupoids (toPoints 𝓛) where
  exists_lift {Z S} g := by
    obtain ⟨Y, f, e, h⟩ := Z.exists_baseChange g
    exact ⟨Y, f, eqToIso e, h⟩
  existsUnique_desc f g k hk := existsUnique_desc f g k hk

/-- **A map of log prisms is an isomorphism if and only if the map of prisms is one** (`proofs.md`, 11.5 (a)). -/
theorem isIso_iff (f : Z ⟶ Y) : IsIso f ↔ IsIso ((toPrism 𝓛).map f) :=
  (IsOpfiberedInGroupoids.isIso_iff (toPoints 𝓛) f).trans (isIso_iff_of_reflects_iso _ (Functor.Elements.π X.onPrism)).symm

end LogPrismOverFunctor

end TauCeti
