/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Etale.ChartLift
public import LogPrismatic.Prismatic.Etale.DeltaLog
public import LogPrismatic.Prismatic.Log.Charted

/-!
# Log prisms with log structures as sheaves

Let `θ : P → R` be a homomorphism from an integral monoid to the multiplicative monoid of a ring. We define the log prisms over
`(R, P)` with a log structure on the étale site of `Spf A` (`proofs.md`, 8.7). An object is a bounded prism `(A, I)` with a ring map
`R → A / I`, an integral log structure `L` on its étale site with a `δ_log`-structure, and a homomorphism from `P` to the global sections
of the restriction of `L` to `A / I` that is a chart. The lifts of the chart form a log prism over a chart in the sense of
`LogPrismatic.Prismatic.Log.Charted`. This functor is an equivalence, see `LogPrismatic.Prismatic.Log.SheafEquivalence`.

## Main definitions

* `SheafLogPrism p θ`: the category of log prisms over `(R, P)` with log structures as sheaves.
* `SheafLogPrism.toPrismsOver`: the functor to prisms over `R`.
* `SheafLogPrism.toCharted`: the functor to log prisms over a chart, which sends `L` to the monoid `L(A) ×_{L(A) / (1 + I)} P`.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.5 and §8.20.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037, 3.3.
* H. Du, T. Liu, Y. S. Moon, K. Shimizu, *Log prismatic F-crystals and purity*, arXiv:2404.19603, 2.3.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure

open EtalePrism (toPrism isFlat_map)

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P]

variable (p) in
/-- **Log prisms over `(R, P)` with log structures as sheaves** (`proofs.md`, 8.7). -/
structure SheafLogPrism (θ : P →* R) where
  /-- The bounded prism `(A, I)` with the map `R → A / I`. -/
  base : PrismsOver p R
  /-- The log structure on the étale site of `Spf A`. -/
  log : PrelogStructure (ring p) base.right
  isLogStructure : log.IsLogStructure
  isCancelMul (B : EtalePrism base.right) : IsCancelMul (log.monoid.obj B)
  /-- The operation `δ_log`. -/
  deltaLog : log.DeltaLog
  /-- The map from `P` to the global sections of the log structure on `Spf (A / I)`. -/
  chart : P →* log.reduction.monoid.obj (self base.right)
  str_chart (q : P) : log.reduction.str (self base.right) (chart q) = toSelf (𝒪 := quotientRing p) base.right (base.chart θ q)
  /-- The log structure on `Spf (A / I)` is the one associated with `P`. -/
  isChart : IsChart (isLogStructure.reduction isCancelMul) chart str_chart

namespace SheafLogPrism

variable {θ : P →* R}

/-- Maps: maps `(A, I) → (A', I')` of prisms over `R` with a homomorphism of log structures that is compatible with `δ_log` and with the
maps from `P`. -/
structure Hom (X Y : SheafLogPrism p θ) where
  /-- The map of prisms over `R`. -/
  base : X.base ⟶ Y.base
  /-- The homomorphism of log structures. -/
  log : HomOver base.right X.log.monoid Y.log.monoid
  isOver : IsOver base.right log
  isCompatible : X.deltaLog.IsCompatible Y.deltaLog log
  sections_chart (q : P) : (reductionHomOver log isOver).sections (X.chart q) = Y.chart q

variable {X Y Z : SheafLogPrism p θ}

theorem Hom.ext' {f g : Hom X Y} (h : f.base = g.base) (h' : ∀ {B : EtalePrism X.base.right} {B' : EtalePrism Y.base.right}
    (k : (EtalePrism.toPrism _).obj B ⟶ (EtalePrism.toPrism _).obj B') (w : B.str ≫ k = f.base.right ≫ B'.str)
      (w' : B.str ≫ k = g.base.right ≫ B'.str)
      (x : X.log.monoid.obj B), f.log.app k w x = g.log.app k w' x) : f = g := by
  obtain ⟨a, l, _, _, _⟩ := f
  obtain ⟨b, m, _, _, _⟩ := g
  obtain rfl : a = b := h
  have h1 : l = m := by
    ext B B' k w x
    exact h' k w w x
  subst h1
  rfl

/-- The identity. -/
def Hom.id (X : SheafLogPrism p θ) : Hom X X where
  base := 𝟙 _
  log := HomOver.id _
  isOver := isOver_id _
  isCompatible := X.deltaLog.isCompatible_id
  sections_chart q := by
    obtain ⟨m, hm⟩ := X.log.toReduction_surjective _ (X.chart q)
    rw [← hm]
    exact congrArg (X.log.toReduction _) (HomOver.sections_id m)

theorem sections_chart_comp (f : Hom X Y) (g : Hom Y Z) (q : P) :
    (reductionHomOver (f.log.comp g.log) (IsOver.comp f.isOver g.isOver)).sections (X.chart q) = Z.chart q := by
  obtain ⟨m, hm⟩ := X.log.toReduction_surjective _ (X.chart q)
  rw [← g.sections_chart q, ← f.sections_chart q, ← hm]
  exact congrArg (Z.log.toReduction _) (HomOver.sections_comp f.log g.log m)

/-- The composition. -/
noncomputable def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  base := f.base ≫ g.base
  log := f.log.comp g.log
  isOver := IsOver.comp f.isOver g.isOver
  isCompatible := DeltaLog.IsCompatible.comp f.isCompatible g.isCompatible
  sections_chart := sections_chart_comp f g

noncomputable instance : Category (SheafLogPrism p θ) where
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

variable (p θ) in
/-- The functor to bounded prisms over `R`. -/
noncomputable def toPrismsOver : SheafLogPrism p θ ⥤ PrismsOver p R where
  obj X := X.base
  map f := Hom.base f

variable (p θ) in
/-- The functor to bounded prisms. -/
noncomputable abbrev toPrism : SheafLogPrism p θ ⥤ BoundedPrismCat.{u} p := toPrismsOver p θ ⋙ PrismsOver.toPrism p R

/-! ### The functor to log prisms over a chart -/

/-- The lifts of the chart: the monoid `L(A) ×_{L(A) / (1 + I)} P`. -/
noncomputable abbrev lifts (X : SheafLogPrism p θ) : Submonoid (X.log.monoid.obj (self X.base.right) × P) :=
  IsLiftChart.fiberProduct (X.log.toReduction (self X.base.right)) X.chart

/-- The log prism over a chart of a log prism with a sheaf (`proofs.md`, 8.8). -/
noncomputable def toChartedObj (X : SheafLogPrism p θ) : ChartedLogPrism p θ where
  base := X.base
  monoid := X.lifts
  str := (X.log.ringStr (self X.base.right)).comp ((MonoidHom.fst _ _).comp X.lifts.subtype)
  deltaLogStructure :=
    { deltaLog := fun x ↦ (X.deltaLog.val (self X.base.right)).deltaLog x.1.1
      deltaLog_one := (X.deltaLog.val _).deltaLog_one
      pow_mul_deltaLog := fun x ↦ (X.deltaLog.val _).pow_mul_deltaLog x.1.1
      deltaLog_mul := fun x y ↦ (X.deltaLog.val _).deltaLog_mul x.1.1 y.1.1 }
  proj := (MonoidHom.snd _ _).comp X.lifts.subtype
  isLiftChart := by
    have h : X.base.chart θ = (X.log.reduction.str (self X.base.right)).comp X.chart := MonoidHom.ext fun q ↦
      ((X.str_chart q).trans (toSelf_eq (𝒪 := quotientRing p) X.base.right _)).symm
    rw [h]
    exact (X.isLogStructure.isLiftChart_toReduction X.isCancelMul (self X.base.right)).restrict X.chart

/-- The map on the lifts of the chart. -/
noncomputable def toChartedMap (f : X ⟶ Y) : toChartedObj X ⟶ toChartedObj Y where
  base := Hom.base f
  monoidHom := (((Hom.log f).sections.prodMap (.id P)).comp X.lifts.subtype).codRestrict Y.lifts fun x ↦
    IsLiftChart.mem_fiberProduct.mpr (by
      refine Eq.trans ?_ (Hom.sections_chart f x.1.2)
      exact congrArg (reductionHomOver (Hom.log f) (Hom.isOver f)).sections (IsLiftChart.mem_fiberProduct.mp x.2))
  str_monoidHom x := IsOver.ringStr_sections (Hom.isOver f) x.1.1
  deltaLog_monoidHom x := DeltaLog.IsCompatible.deltaLog_sections (Hom.isCompatible f) x.1.1
  proj_monoidHom _ := rfl

variable (p θ) in
/-- **The functor to log prisms over a chart** (`proofs.md`, 8.8). -/
noncomputable def toCharted : SheafLogPrism p θ ⥤ ChartedLogPrism p θ where
  obj := toChartedObj
  map := toChartedMap
  map_id _ := ChartedLogPrism.hom_ext rfl (MonoidHom.ext fun x ↦ Subtype.ext (Prod.ext (HomOver.sections_id x.1.1) rfl))
  map_comp f g := ChartedLogPrism.hom_ext rfl (MonoidHom.ext fun x ↦ Subtype.ext
    (Prod.ext (HomOver.sections_comp (Hom.log f) (Hom.log g) x.1.1) rfl))

theorem toCharted_comp_toPrismsOver : toCharted p θ ⋙ ChartedLogPrism.toPrismsOver p θ = toPrismsOver p θ := rfl

end SheafLogPrism

end TauCeti
