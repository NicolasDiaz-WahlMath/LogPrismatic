/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.Reduction
public import LogPrismatic.Prismatic.Log.ChartedBaseChange

/-!
# Log prisms over a chart, and prisms with a log ring

Let `P` be cancellative. A log prism over the chart `P → R` is the same as a prism `(A, I)` over `R` with a log ring `N → A`, a
`δ_log`-structure and a *strict* map from `P → R` to the reduction `N / (1 + I) → A / I` (`proofs.md`, 6.10). This second description
does not mention lifts of the chart. It is the affine version of the strict log prismatic site.

## Main definitions

* `TauCeti.StrictLogPrism p θ`: the category of the prisms with a log ring and a strict map.
* `TauCeti.StrictLogPrism.toCharted`: the functor `N ↦ N ×_{N / (1 + I)} P` to log prisms over the chart.
* `TauCeti.ChartedLogPrism.logify`: the associated log ring, as an object of the first category.

## Main results

* `TauCeti.StrictLogPrism.toCharted` is an equivalence of categories.

## Tau Ceti

There is no exact counterpart on the roadmaps. The nearest item is PrismaticCohomologyPartIV, §8.9.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open Logification

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R}

variable (p θ) in
/-- **A prism over `R` with a log ring and a strict map from the chart** `P → R` (`proofs.md`, 6.10): a bounded prism `(A, I)` with a
ring map `R → A / I`, a cancellative log ring `N → A` with a `δ_log`-structure, and a strict map from `P → R` to the reduction
`N / (1 + I) → A / I`. -/
structure StrictLogPrism where
  /-- The prism over `R`. -/
  base : PrismsOver p R
  /-- The monoid of the log ring. -/
  monoid : Type u
  [commMonoid : CommMonoid monoid]
  [isCancelMul : IsCancelMul monoid]
  /-- The map to `A`. -/
  str : monoid →* base.ring
  isLogRing : IsLogRing str
  /-- The `δ_log`-structure. -/
  deltaLogStructure : DeltaLogStructure p str
  /-- The map from the chart to the reduction. -/
  chartHom : P →* Reduction base.ideal str
  toRing_chartHom : (Reduction.toRing base.ideal str).comp chartHom = (base.structureMap : R →* base.ring ⧸ base.ideal).comp θ
  isStrict : IsStrict (α := θ) (base.structureMap : R →* base.ring ⧸ base.ideal) chartHom toRing_chartHom

namespace StrictLogPrism

attribute [instance] commMonoid isCancelMul

/-- Maps of prisms with a log ring and a strict map from a chart. The last condition says that the map of the reductions is compatible
with the maps from `P`. -/
structure Hom (X Y : StrictLogPrism p θ) where
  /-- The map of prisms over `R`. -/
  base : X.base ⟶ Y.base
  /-- The map of monoids. -/
  monoidHom : X.monoid →* Y.monoid
  str_monoidHom (n : X.monoid) : Y.str (monoidHom n) = PrismsOver.ringHom base (X.str n)
  deltaLog_monoidHom (n : X.monoid) :
    Y.deltaLogStructure.deltaLog (monoidHom n) = PrismsOver.ringHom base (X.deltaLogStructure.deltaLog n)
  mk_monoidHom {n : X.monoid} {q : P} : Reduction.mk _ _ n = X.chartHom q → Reduction.mk _ _ (monoidHom n) = Y.chartHom q

theorem Hom.ext' {X Y : StrictLogPrism p θ} {f g : Hom X Y} (h : f.base = g.base) (h' : f.monoidHom = g.monoidHom) :
    f = g := by
  cases f
  cases g
  cases h
  cases h'
  rfl

@[simps]
instance : Category (StrictLogPrism p θ) where
  Hom := Hom
  id X :=
    { base := 𝟙 _
      monoidHom := .id _
      str_monoidHom := fun _ ↦ (RingHom.congr_fun (PrismsOver.ringHom_id X.base) _).symm
      deltaLog_monoidHom := fun _ ↦ (RingHom.congr_fun (PrismsOver.ringHom_id X.base) _).symm
      mk_monoidHom := id }
  comp f g :=
    { base := f.base ≫ g.base
      monoidHom := g.monoidHom.comp f.monoidHom
      str_monoidHom := fun m ↦ (g.str_monoidHom _).trans ((congrArg _ (f.str_monoidHom m)).trans
        (RingHom.congr_fun (PrismsOver.ringHom_comp f.base g.base) _).symm)
      deltaLog_monoidHom := fun m ↦ (g.deltaLog_monoidHom _).trans ((congrArg _ (f.deltaLog_monoidHom m)).trans
        (RingHom.congr_fun (PrismsOver.ringHom_comp f.base g.base) _).symm)
      mk_monoidHom := fun h ↦ g.mk_monoidHom (f.mk_monoidHom h) }
  id_comp f := Hom.ext' (Category.id_comp f.base) rfl
  comp_id f := Hom.ext' (Category.comp_id f.base) rfl
  assoc f g h := Hom.ext' (Category.assoc f.base g.base h.base) rfl

variable {X Y Z : StrictLogPrism p θ}

theorem hom_ext {f g : X ⟶ Y} (h : Hom.base f = Hom.base g) (h' : Hom.monoidHom f = Hom.monoidHom g) : f = g :=
  Hom.ext' h h'

/-- The monoid `N ×_{N / (1 + I)} P`. -/
noncomputable abbrev chartedMonoid (X : StrictLogPrism p θ) : Submonoid (X.monoid × P) :=
  IsLiftChart.fiberProduct (Reduction.mk X.base.ideal X.str) X.chartHom

/-- The projection of `N ×_{N / (1 + I)} P` to `N`. -/
noncomputable abbrev chartedFst (X : StrictLogPrism p θ) : X.chartedMonoid →* X.monoid := (MonoidHom.fst _ P).comp X.chartedMonoid.subtype

/-- The log prism over the chart, with the monoid `N ×_{N / (1 + I)} P`. -/
noncomputable def toChartedObj (X : StrictLogPrism p θ) : ChartedLogPrism p θ where
  base := X.base
  monoid := X.chartedMonoid
  str := X.str.comp X.chartedFst
  deltaLogStructure :=
    { deltaLog := fun x ↦ X.deltaLogStructure.deltaLog x.1.1
      deltaLog_one := X.deltaLogStructure.deltaLog_one
      pow_mul_deltaLog := fun x ↦ X.deltaLogStructure.pow_mul_deltaLog x.1.1
      deltaLog_mul := fun x y ↦ X.deltaLogStructure.deltaLog_mul x.1.1 y.1.1 }
  proj := (MonoidHom.snd _ P).comp X.chartedMonoid.subtype
  isLiftChart := by
    have h := (Reduction.isLiftChart X.isLogRing X.base.ideal_le_jacobson).restrict X.chartHom
    rw [X.toRing_chartHom] at h
    exact h

variable (p θ) in
/-- **The functor `N ↦ N ×_{N / (1 + I)} P`** to log prisms over the chart. -/
noncomputable def toCharted : StrictLogPrism p θ ⥤ ChartedLogPrism p θ where
  obj := toChartedObj
  map {X Y} f :=
    { base := Hom.base f
      monoidHom := (((Hom.monoidHom f).comp X.chartedFst).prod ((MonoidHom.snd _ P).comp X.chartedMonoid.subtype)).codRestrict
        Y.chartedMonoid fun x ↦ Hom.mk_monoidHom f x.2
      str_monoidHom := fun x ↦ Hom.str_monoidHom f x.1.1
      deltaLog_monoidHom := fun x ↦ Hom.deltaLog_monoidHom f x.1.1
      proj_monoidHom := fun _ ↦ rfl }

theorem bijective_lift_chartedFst [IsCancelMul P] (X : StrictLogPrism p θ) :
    Function.Bijective (lift (α := X.str.comp X.chartedFst) X.isLogRing (.id X.base.ring) X.chartedFst rfl) :=
  IsLiftChart.bijective_lift_fst (θ := (X.base.structureMap : R →* _).comp θ) (w := X.toRing_chartHom) X.isLogRing
    X.base.ideal_le_jacobson
    ((IsStrict.id_iff _).mpr X.isStrict)

instance [IsCancelMul P] : (toCharted p θ).Faithful where
  map_injective {X Y f g} h := by
    refine hom_ext (congrArg ChartedLogPrism.Hom.base h) ((MonoidHom.cancel_right X.bijective_lift_chartedFst.2).mp ?_)
    refine hom_ext_of_isLogRing Y.isLogRing (f := (PrismsOver.ringHom (Hom.base f) : X.base.ring →* Y.base.ring))
      (MonoidHom.ext fun x ↦ ?_) (MonoidHom.ext fun x ↦ ?_) (MonoidHom.ext fun x ↦ ?_)
    · exact (Hom.str_monoidHom f _).trans (congrArg (PrismsOver.ringHom (Hom.base f)) (apply_lift ..))
    · refine (Hom.str_monoidHom g _).trans ((congrArg (PrismsOver.ringHom (Hom.base g)) (apply_lift ..)).trans ?_)
      rw [show Hom.base f = Hom.base g from congrArg ChartedLogPrism.Hom.base h]
      rfl
    · refine (congrArg (Hom.monoidHom f) (lift_of X.isLogRing (.id _) X.chartedFst rfl x)).trans
        (Eq.trans ?_ (congrArg (Hom.monoidHom g) (lift_of X.isLogRing (.id _) X.chartedFst rfl x)).symm)
      exact congrArg (fun y : Y.chartedMonoid ↦ y.1.1) (DFunLike.congr_fun (congrArg ChartedLogPrism.Hom.monoidHom h) x)

instance [IsCancelMul P] : (toCharted p θ).Full where
  map_surjective {X Y} k := by
    let g : X.base ⟶ Y.base := ChartedLogPrism.Hom.base k
    let e := MulEquiv.ofBijective _ X.bijective_lift_chartedFst
    have he (x : X.chartedMonoid) : e (of _ x) = x.1.1 := lift_of X.isLogRing (.id _) X.chartedFst rfl x
    let ψ : Logification (X.str.comp X.chartedFst) →* Y.monoid := lift Y.isLogRing (PrismsOver.ringHom g : X.base.ring →* Y.base.ring)
      (Y.chartedFst.comp (ChartedLogPrism.Hom.monoidHom k)) (MonoidHom.ext (ChartedLogPrism.Hom.str_monoidHom k))
    have hψ (x : X.chartedMonoid) : ψ (of _ x) = (ChartedLogPrism.Hom.monoidHom k x : Y.chartedMonoid).1.1 := lift_of ..
    have h1 (z) : Y.str (ψ z) = PrismsOver.ringHom g (X.str (e z)) :=
      (apply_lift Y.isLogRing _ _ _ z).trans (congrArg (PrismsOver.ringHom g) (apply_lift X.isLogRing (.id _) _ rfl z).symm)
    have h2 : Y.deltaLogStructure.toLogPair.comp ψ = (LogPair.map (PrismsOver.ringHom g) (PrismsOver.map_delta g)).comp
        (X.deltaLogStructure.toLogPair.comp e.toMonoidHom) := by
      refine hom_ext_of_isLogRing LogPair.isLogRing_proj (f := (PrismsOver.ringHom g : X.base.ring →* Y.base.ring))
        (MonoidHom.ext fun z ↦ apply_lift Y.isLogRing _ _ _ z)
        (MonoidHom.ext fun z ↦ congrArg (PrismsOver.ringHom g) (apply_lift X.isLogRing (.id _) _ rfl z)) (MonoidHom.ext fun x ↦ ?_)
      refine LogPair.ext (h1 _) ?_
      refine (congrArg Y.deltaLogStructure.deltaLog (hψ x)).trans ((ChartedLogPrism.Hom.deltaLog_monoidHom k x).trans ?_)
      exact congrArg (fun n ↦ PrismsOver.ringHom g (X.deltaLogStructure.deltaLog n)) (he x).symm
    refine ⟨⟨g, ψ.comp e.symm.toMonoidHom, fun n ↦ ?_, fun n ↦ ?_, fun {n q} hn ↦ ?_⟩, ChartedLogPrism.hom_ext rfl
      (MonoidHom.ext fun x ↦ Subtype.ext (Prod.ext ?_ (ChartedLogPrism.Hom.proj_monoidHom k x).symm))⟩
    · obtain ⟨z, rfl⟩ := e.surjective n
      exact (congrArg (fun z ↦ Y.str (ψ z)) (e.symm_apply_apply z)).trans (h1 z)
    · obtain ⟨z, rfl⟩ := e.surjective n
      exact (congrArg (fun z ↦ Y.deltaLogStructure.deltaLog (ψ z)) (e.symm_apply_apply z)).trans
        (congrArg LogPair.snd (DFunLike.congr_fun h2 z))
    · let x : X.chartedMonoid := ⟨(n, q), hn⟩
      have h3 : e.symm n = of _ x := e.symm_apply_eq.mpr (he x).symm
      refine (congrArg (fun z ↦ Reduction.mk _ _ (ψ z)) h3).trans ((congrArg (Reduction.mk _ _) (hψ x)).trans ?_)
      exact (ChartedLogPrism.Hom.monoidHom k x : Y.chartedMonoid).2.trans
        (congrArg Y.chartHom (ChartedLogPrism.Hom.proj_monoidHom k x))
    · have h3 : e.symm x.1.1 = of _ x := e.symm_apply_eq.mpr (he x).symm
      exact (congrArg ψ h3).trans (hψ x)

end StrictLogPrism

namespace ChartedLogPrism

variable [IsCancelMul P] (X : ChartedLogPrism p θ)

theorem isLiftChart_logify : IsLiftChart X.base.ideal (toRing X.str) (toRing (X.base.chart θ))
    (Logification.map (Ideal.Quotient.mk X.base.ideal : _ →* _) X.proj (MonoidHom.ext X.isLiftChart.apply_eq)) :=
  X.isLiftChart.logification X.base.ideal_le_jacobson _

/-- The reduction of the associated log ring is the associated log ring of the chart `P → A / I`. -/
noncomputable def logifyEquiv : Reduction X.base.ideal (toRing X.str) ≃* Logification (X.base.chart θ) :=
  X.isLiftChart_logify.reductionEquiv (isLogRing_toRing _) X.base.ideal_le_jacobson

theorem toRing_logifyEquiv_symm : (Reduction.toRing X.base.ideal (toRing X.str)).comp (X.logifyEquiv.symm.toMonoidHom.comp (of _)) =
    X.base.chart θ := MonoidHom.ext fun q ↦
  (X.isLiftChart_logify.apply_reductionEquiv (isLogRing_toRing _) X.base.ideal_le_jacobson _).symm.trans
    ((congrArg (toRing _) (X.logifyEquiv.apply_symm_apply _)).trans (toRing_of q))

theorem mk_of (m : X.monoid) :
    Reduction.mk X.base.ideal (toRing X.str) (of _ m) = X.logifyEquiv.symm (of _ (X.proj m)) := by
  refine (X.logifyEquiv.symm_apply_eq.mpr (Eq.symm ?_)).symm
  exact (X.isLiftChart_logify.reductionEquiv_mk (isLogRing_toRing _) X.base.ideal_le_jacobson _).trans (map_of ..)

/-- **The associated log ring** of a log prism over a chart, with the strict map from the chart (`proofs.md`, 6.10 (b)). -/
noncomputable def logify : StrictLogPrism p θ where
  base := X.base
  monoid := Logification X.str
  isCancelMul := have := X.isLiftChart.isCancelMul X.base.ideal_le_jacobson; Logification.isCancelMul
  str := toRing X.str
  isLogRing := isLogRing_toRing _
  deltaLogStructure := X.deltaLogStructure.logification
  chartHom := X.logifyEquiv.symm.toMonoidHom.comp (of _)
  toRing_chartHom := X.toRing_logifyEquiv_symm
  isStrict := by
    refine (IsStrict.id_iff X.toRing_logifyEquiv_symm).mp ?_
    refine IsStrict.comp (f := .id _) (g := .id _) (w' := MonoidHom.ext fun x ↦ ?_) (.of_bijective X.logifyEquiv.symm.bijective _)
      (IsStrict.of _) _
    exact (X.isLiftChart_logify.apply_reductionEquiv (isLogRing_toRing _) X.base.ideal_le_jacobson _).symm.trans
      (congrArg (toRing _) (X.logifyEquiv.apply_symm_apply x))

/-- The map from a log prism over the chart to the one given by its associated log ring. -/
noncomputable def toLogify : X ⟶ (StrictLogPrism.toCharted p θ).obj X.logify where
  base := 𝟙 X.base
  monoidHom := ((of _).prod X.proj).codRestrict X.logify.chartedMonoid X.mk_of
  str_monoidHom m := (toRing_of m).trans (RingHom.congr_fun (PrismsOver.ringHom_id X.base) _).symm
  deltaLog_monoidHom m := (X.deltaLogStructure.deltaLog_logification_toLogification m).trans (RingHom.congr_fun (PrismsOver.ringHom_id X.base) _).symm
  proj_monoidHom _ := rfl

instance : IsIso X.toLogify := (isIso_iff _).mpr (inferInstanceAs (IsIso (𝟙 X.base)))

end ChartedLogPrism

/-- **Log prisms over a chart are the same as prisms with a log ring and a strict map from the chart** (`proofs.md`, 6.10 (b)). -/
instance [IsCancelMul P] : (StrictLogPrism.toCharted p θ).IsEquivalence where
  essSurj := ⟨fun X ↦ ⟨X.logify, ⟨(asIso X.toLogify).symm⟩⟩⟩

end TauCeti
