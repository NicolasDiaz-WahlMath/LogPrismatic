/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Etale.DeltaLog
public import LogPrismatic.Prismatic.Etale.QuotientLog
public import LogPrismatic.Prismatic.Etale.StrictReduction
public import LogPrismatic.Prismatic.PrismsOver

/-!
# Log prisms over a log structure

Let `R` be a `p`-complete ring and `𝓛` a log structure on the étale site of `Spf R`. We define the category `𝒞(R, 𝓛)` of log prisms over
`(R, 𝓛)` (`proofs.md`, 9.6). An object is a bounded prism `(A, I)` with a ring map `ρ : R → A / I`, an integral log structure `M` on the étale
site of `Spf A` with a `δ_log`-structure, and a strict homomorphism from `𝓛` to the restriction of `M` to `Spf (A / I)`. So this restriction is
the inverse image of `𝓛`. No chart is needed, neither for `𝓛` nor for `M`.

## Main definitions

* `TauCeti.LogPrismOver 𝓛`: the category `𝒞(R, 𝓛)`.
* `TauCeti.LogPrismOver.toPrismsOver 𝓛`: the functor `U` to bounded prisms over `R`.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.0a and §8.20.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure SpfCat EtaleGeometry.HomOver

variable {p : ℕ} [Fact p.Prime] {R : CompleteRing.{u} p}

namespace PrismsOver

/-- The map `Spf (A / I) → Spf R` of a prism over `R`. -/
def spfMap (S : PrismsOver p R.ring) : SpfCat.ring R ⟶ SpfCat.quot S.right := SpfCat.homMk S.hom

theorem spfMap_comp {S T : PrismsOver p R.ring} (f : S ⟶ T) : spfMap S ≫ (ofPrism p).map f.right = spfMap T := StructuredArrow.w f

end PrismsOver

open PrismsOver (spfMap spfMap_comp)

/-- **Log prisms over `(R, 𝓛)`** (`proofs.md`, 9.6). -/
structure LogPrismOver (𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)) where
  /-- The bounded prism `(A, I)` with the map `ρ : R → A / I`. -/
  base : PrismsOver p R.ring
  /-- The log structure on the étale site of `Spf A`. -/
  log : PrelogStructure (ring p) base.right
  isLogStructure : log.IsLogStructure
  isCancelMul (B : EtalePrism base.right) : IsCancelMul (log.monoid.obj B)
  /-- The operation `δ_log`. -/
  deltaLog : log.DeltaLog
  /-- The homomorphism from `𝓛` to the restriction of the log structure to `Spf (A / I)`. -/
  strMap : HomOver (spfMap base) 𝓛.monoid log.reduction.toSpf.monoid
  /-- The restriction is the inverse image of `𝓛`. -/
  isInverseImage : IsInverseImage strMap

namespace LogPrismOver

variable {𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)}

/-- Maps: maps `(A, I) → (A', I')` of prisms over `R` with a homomorphism of log structures that is compatible with `δ_log` and with the
homomorphisms from `𝓛`. -/
structure Hom (X Y : LogPrismOver 𝓛) where
  /-- The map of prisms over `R`. -/
  base : X.base ⟶ Y.base
  /-- The homomorphism of log structures. -/
  log : HomOver base.right X.log.monoid Y.log.monoid
  isOver : IsOver base.right log
  isCompatible : X.deltaLog.IsCompatible Y.deltaLog log
  isComp : IsComp X.strMap (reductionHomOver log isOver).toSpf Y.strMap

variable {X Y Z : LogPrismOver 𝓛}

theorem Hom.ext' {f g : Hom X Y} (h : f.base = g.base) (h' : ∀ {B : EtalePrism X.base.right} {B' : EtalePrism Y.base.right}
    (k : (EtalePrism.toPrism _).obj B ⟶ (EtalePrism.toPrism _).obj B') (w : B.str ≫ k = f.base.right ≫ B'.str)
      (w' : B.str ≫ k = g.base.right ≫ B'.str) (x : X.log.monoid.obj B), f.log.app k w x = g.log.app k w' x) : f = g := by
  obtain ⟨a, l, _, _, _⟩ := f
  obtain ⟨b, m, _, _, _⟩ := g
  obtain rfl : a = b := h
  have h1 : l = m := by
    ext B B' k w x
    exact h' k w w x
  subst h1
  rfl

/-- The identity. -/
def Hom.id (X : LogPrismOver 𝓛) : Hom X X where
  base := 𝟙 _
  log := HomOver.id _
  isOver := isOver_id _
  isCompatible := X.deltaLog.isCompatible_id
  isComp := by
    have h1 : reductionHomOver (HomOver.id X.log.monoid) (isOver_id _) = HomOver.id X.log.reduction.monoid :=
      reduction_hom_ext (by ext B B' k w x; rfl)
    rw [h1]
    have h2 : IsComp X.strMap (HomOver.ofNatTrans (𝒜 := SpfCat.{u} p) (𝟙 X.log.reduction.toSpf.monoid))
      (X.strMap.postcomp (𝟙 X.log.reduction.toSpf.monoid)) := isComp_postcomp _ _
    exact @h2

/-- The composition. -/
noncomputable def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  base := f.base ≫ g.base
  log := f.log.comp g.log
  isOver := IsOver.comp f.isOver g.isOver
  isCompatible := DeltaLog.IsCompatible.comp f.isCompatible g.isCompatible
  isComp := by
    have h2 : IsComp (reductionHomOver f.log f.isOver).toSpf (reductionHomOver g.log g.isOver).toSpf
      (reductionHomOver (f.log.comp g.log) (IsOver.comp f.isOver g.isOver)).toSpf :=
        isComp_toSpf_iff.mpr (isComp_reductionHomOver (isComp_comp f.log g.log) _ _ _)
    have h3 : IsComp X.strMap (reductionHomOver (f.log.comp g.log) (IsOver.comp f.isOver g.isOver)).toSpf Z.strMap :=
      IsComp.assoc (spfMap_comp f.base) ((ofPrism p).map_comp _ _).symm f.isComp h2 g.isComp
    exact @h3

noncomputable instance : Category (LogPrismOver 𝓛) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp {X Y} f := Hom.ext' (Category.id_comp f.base) fun {B B'} k w w' x ↦ by
    have h1 : B.str ≫ 𝟙 _ = 𝟙 X.base.right ≫ B.str := (Category.comp_id _).trans (Category.id_comp _).symm
    refine (HomOver.comp_app (HomOver.id _) f.log (𝟙 _) k h1 w' (Category.id_comp k) w x).trans (congrArg _ ?_)
    exact (HomOver.id_app (F := X.log.monoid) (𝟙 B) h1 x).trans (map_id_apply X.log.monoid B x)
  comp_id {X Y} f := Hom.ext' (Category.comp_id f.base) fun {B B'} k w w' x ↦ by
    have h1 : B'.str ≫ 𝟙 _ = 𝟙 Y.base.right ≫ B'.str := (Category.comp_id _).trans (Category.id_comp _).symm
    refine (HomOver.comp_app f.log (HomOver.id _) k (𝟙 _) w' h1 (Category.comp_id k) w x).trans ?_
    exact (HomOver.id_app (F := Y.log.monoid) (𝟙 B') h1 _).trans (map_id_apply Y.log.monoid B' _)
  assoc {X Y Z W} f g h := Hom.ext' (Category.assoc f.base g.base h.base) fun {B B'} k w w' x ↦ by
    obtain ⟨C, a, b, sq, hb, rfl⟩ := HomOver.exists_factor (g := f.base.right) (g' := g.base.right ≫ h.base.right) k w'
    obtain ⟨D, c, d, sq', hd, rfl⟩ := HomOver.exists_factor (g := g.base.right) (g' := h.base.right) b hb
    have h1 : ofBase B ≫ a ≫ c = (f.base.right ≫ g.base.right) ≫ ofBase D := by rw [reassoc_of% sq.w, sq'.w, Category.assoc]
    refine (HomOver.comp_app (f.log.comp g.log) h.log (a ≫ c) d h1 hd (Category.assoc _ _ _) w x).trans ?_
    refine Eq.trans ?_ (HomOver.comp_app f.log (g.log.comp h.log) a (c ≫ d) sq.w hb rfl w' x).symm
    exact (congrArg _ (HomOver.comp_app f.log g.log a c sq.w sq'.w rfl h1 x)).trans
      (HomOver.comp_app g.log h.log c d sq'.w hd rfl hb _).symm

variable (𝓛) in
/-- The functor `U` to bounded prisms over `R`. -/
noncomputable def toPrismsOver : LogPrismOver 𝓛 ⥤ PrismsOver p R.ring where
  obj X := X.base
  map f := Hom.base f

variable (𝓛) in
/-- The functor to bounded prisms. -/
noncomputable abbrev toPrism : LogPrismOver 𝓛 ⥤ BoundedPrismCat.{u} p := toPrismsOver 𝓛 ⋙ PrismsOver.toPrism p R.ring

theorem hom_ext {f g : X ⟶ Y} (h : Hom.base f = Hom.base g) (h' : ∀ {B : EtalePrism X.base.right} {B' : EtalePrism Y.base.right}
    (k : (EtalePrism.toPrism _).obj B ⟶ (EtalePrism.toPrism _).obj B') (w : B.str ≫ k = (Hom.base f).right ≫ B'.str)
      (w' : B.str ≫ k = (Hom.base g).right ≫ B'.str) (x : X.log.monoid.obj B), (Hom.log f).app k w x = (Hom.log g).app k w' x) : f = g :=
  Hom.ext' h h'

/-- The values of a composition. -/
theorem isComp_log_comp (f : X ⟶ Y) (g : Y ⟶ Z) : IsComp (Hom.log f) (Hom.log g) (Hom.log (f ≫ g)) := isComp_comp _ _

/-- A composition is determined by its two parts. -/
theorem comp_eq_of_isComp {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (H : Hom.base f ≫ Hom.base g = Hom.base h)
    (H' : IsComp (Hom.log f) (Hom.log g) (Hom.log h)) : f ≫ g = h := by
  obtain ⟨b, m, h1, h2, h3⟩ := h
  obtain rfl : Hom.base f ≫ Hom.base g = b := H
  have h4 : IsComp (Hom.log f) (Hom.log g) m := H'
  obtain rfl : (Hom.log f).comp (Hom.log g) = m := IsComp.unique rfl (isComp_comp _ _) h4
  rfl

/-- Maps with the same map of prisms are equal if their compositions with a strict map are. -/
theorem hom_ext_of_isComp {W : LogPrismOver 𝓛} {e : W ⟶ X} {f g : X ⟶ Y} (h : Hom.base f = Hom.base g) (H : IsInverseImage (Hom.log e)) (h' : e ≫ f = e ≫ g) :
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

end LogPrismOver

end TauCeti
