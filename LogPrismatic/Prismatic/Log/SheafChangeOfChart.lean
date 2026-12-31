/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.ChangeOfChart
public import LogPrismatic.Prismatic.Log.SheafEquivalence
public import LogPrismatic.Prismatic.Log.ChangeOfChart

/-!
# Charts that agree étale locally

Let `(R, P) → (R', Q)` be a map of charts with integral monoids such that `R → R'` is an isomorphism. We show that the categories of log
prisms over `(R', Q)` and over `(R, P)` are equivalent if `P → Q` induces an isomorphism of the associated log rings étale locally on `R'`
(`proofs.md`, 8.11). This is stronger than the result in `LogPrismatic.Prismatic.Log.ChangeOfChart`, where the associated log rings over
`R'` itself are isomorphic. The proof uses log structures as sheaves: for these the statement holds because sheaves can be compared
locally.

## Main definitions

* `IsLocallyStrict p w`: the map of charts induces, for every prism over `R'`, an isomorphism of the log structures on `Spf (A / I)`.
* `SheafLogPrism.restrict`: restriction of log prisms with sheaves along a map of charts with this property.

## Main results

* `SheafLogPrism.isEquivalence_restrict`, `ChartedLogPrism.isEquivalence_restrict_of_isLocallyStrict`: the equivalences.

## Tau Ceti

There is no exact counterpart on the roadmaps. The nearest item is PrismaticCohomologyPartIV, §8.20.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure

open EtalePrism (toPrism isFlat_map)

variable {p : ℕ} [Fact p.Prime] {R R' : CommRingCat.{u}} {P Q : Type u} [CommMonoid P] [CommMonoid Q] {θ : P →* R} {θ' : Q →* R'}
  {r : R ⟶ R'} {j : P →* Q} (w : θ'.comp j = (r.hom : R →* R').comp θ)

include w in
theorem PrismsOver.chart_comp (S : PrismsOver p R') : (S.chart θ').comp j = ((PrismsOver.restrict p r).obj S).chart θ :=
  MonoidHom.ext fun q ↦ congrArg S.structureMap (DFunLike.congr_fun w q)

variable (p) in
/-- The map of charts `(R, P) → (R', Q)` induces an isomorphism of the associated log structures on `Spf (A / I)`, for every bounded prism
`(A, I)` over `R'`. -/
def IsLocallyStrict : Prop := ∀ S : PrismsOver p R', IsLocallyBijective (covers S.right)
  (constMap (𝒪 := quotientRing p) (X := S.right) (φ := ((PrismsOver.restrict p r).obj S).chart θ) (φ' := S.chart θ') (f := j)
    (PrismsOver.chart_comp w S))

namespace SheafLogPrism

variable {w} (H : IsLocallyStrict p w)

/-- Restriction along a map of charts, on objects. The log structure does not change. -/
noncomputable def restrictObj (X : SheafLogPrism p θ') : SheafLogPrism p θ where
  base := (PrismsOver.restrict p r).obj X.base
  log := X.log
  isLogStructure := X.isLogStructure
  isCancelMul := X.isCancelMul
  deltaLog := X.deltaLog
  chart := X.chart.comp j
  str_chart q := (X.str_chart (j q)).trans
    (congrArg (toSelf (𝒪 := quotientRing p) X.base.right) (DFunLike.congr_fun (PrismsOver.chart_comp w X.base) q))
  isChart := (isChart_comp_iff (PrismsOver.chart_comp w X.base) (X.isLogStructure.reduction X.isCancelMul) (H X.base) X.str_chart _).mpr
    X.isChart

/-- **Restriction** of log prisms with sheaves along a map of charts. -/
noncomputable def restrict : SheafLogPrism p θ' ⥤ SheafLogPrism p θ where
  obj := restrictObj H
  map f :=
    { base := (PrismsOver.restrict p r).map (Hom.base f)
      log := Hom.log f
      isOver := Hom.isOver f
      isCompatible := Hom.isCompatible f
      sections_chart := fun q ↦ Hom.sections_chart f (j q) }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem restrict_comp_toPrismsOver : restrict H ⋙ toPrismsOver p θ = toPrismsOver p θ' ⋙ PrismsOver.restrict p r := rfl

theorem str_sections_chart {X Y : SheafLogPrism p θ'} (g : X.base ⟶ Y.base) (t : HomOver g.right X.log.monoid Y.log.monoid) (ht : IsOver g.right t)
    (q : Q) : Y.log.reduction.str (self Y.base.right) ((reductionHomOver t ht).sections (X.chart q)) =
      toSelf (𝒪 := quotientRing p) Y.base.right (Y.base.chart θ' q) := by
  obtain ⟨m, hm⟩ := X.log.toReduction_surjective _ (X.chart q)
  refine Eq.trans ?_ (toSelf_eq (𝒪 := quotientRing p) Y.base.right _).symm
  refine Eq.trans ?_ (PrismsOver.quotientMap_structureMap g (θ' q))
  refine Eq.trans ?_ (congrArg (Ideal.quotientMap _ _ (PrismsOver.ideal_le_comap g))
    ((X.str_chart q).trans (toSelf_eq (𝒪 := quotientRing p) X.base.right _)))
  rw [← hm]
  exact congrArg (Ideal.Quotient.mk _) (IsOver.ringStr_sections ht m)

instance : (restrict H).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨a, l, _, _, _⟩ := f
    obtain ⟨b, m, _, _, _⟩ := g
    have h1 : a.right = b.right := congrArg (fun k : restrictObj H X ⟶ restrictObj H Y ↦ (Hom.base k).right) h
    obtain rfl : a = b := StructuredArrow.ext _ _ h1
    have h2 : l = m := by
      injection h
    subst h2
    rfl

theorem full_restrict [IsIso r] : (restrict H).Full where
  map_surjective {X Y} (k : restrictObj H X ⟶ restrictObj H Y) := by
    obtain ⟨a, l, h1, h2, h3⟩ := k
    obtain ⟨g, rfl⟩ := (PrismsOver.restrict p r).map_surjective a
    let l' : HomOver g.right X.log.monoid Y.log.monoid := l
    have h1' : IsOver g.right l' := h1
    have h4 : (reductionHomOver l' h1').sections.comp X.chart = Y.chart :=
      eq_of_comp_eq (PrismsOver.chart_comp w Y.base) (Y.isLogStructure.reduction Y.isCancelMul) (H Y.base) (str_sections_chart g l' h1') Y.str_chart
        (MonoidHom.ext h3)
    exact ⟨(⟨g, l', h1', h2, DFunLike.congr_fun h4⟩ : Hom X Y), rfl⟩

/-- A map with invertible map of prisms is an isomorphism. -/
theorem isIso_iff {X Y : SheafLogPrism p θ} (f : X ⟶ Y) : IsIso f ↔ IsIso (Hom.base f) := by
  rw [← isIso_iff_of_reflects_iso f (toCharted p θ)]
  exact ChartedLogPrism.isIso_iff _

theorem essSurj_restrict [IsIso r] : (restrict H).EssSurj where
  mem_essImage Y := by
    let S : PrismsOver p R' := (PrismsOver.restrict p (inv r)).obj Y.base
    have hS (a : R) : S.structureMap (r.hom a) = Y.base.structureMap a :=
      congrArg Y.base.structureMap (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (IsIso.hom_inv_id r)) a)
    have hφ (q : P) : ((PrismsOver.restrict p r).obj S).chart θ q = Y.base.chart θ q := hS (θ q)
    obtain ⟨σ, h1, h2⟩ := exists_extension (PrismsOver.chart_comp w S) (Y.isLogStructure.reduction Y.isCancelMul) (H S) Y.chart
      fun q ↦ (Y.str_chart q).trans (congrArg (toSelf (𝒪 := quotientRing p) Y.base.right) (hφ q).symm)
    have h3 : IsChart (φ := S.chart θ') (Y.isLogStructure.reduction Y.isCancelMul) σ h2 :=
      (isChart_comp_iff (PrismsOver.chart_comp w S) (Y.isLogStructure.reduction Y.isCancelMul) (H S) h2
        fun q ↦ (h2 (j q)).trans (congrArg (toSelf (𝒪 := quotientRing p) S.right) (DFunLike.congr_fun (PrismsOver.chart_comp w S) q))).mp
          (Y.isChart.congr _ (MonoidHom.ext hφ).symm h1.symm _)
    let X : SheafLogPrism p θ' := ⟨S, Y.log, Y.isLogStructure, Y.isCancelMul, Y.deltaLog, σ, h2, h3⟩
    let e : (PrismsOver.restrict p r).obj S ≅ Y.base := StructuredArrow.isoMk (Iso.refl _) (CommRingCat.hom_ext (RingHom.ext fun a ↦ by
      refine Eq.trans ?_ (hS a)
      exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom ((BoundedPrismCat.quotientRing p).map_id Y.base.right)) _))
    let k : restrictObj H X ⟶ Y := (⟨e.hom, HomOver.id Y.log.monoid, isOver_id Y.log, Y.deltaLog.isCompatible_id, fun q ↦ by
      obtain ⟨m, hm⟩ := Y.log.toReduction_surjective _ (Y.chart q)
      have h4 : (restrictObj H X).chart q = Y.log.toReduction _ m := (DFunLike.congr_fun h1 q).trans hm.symm
      refine (congrArg _ h4).trans (Eq.trans ?_ hm)
      exact congrArg (Y.log.toReduction _) (HomOver.sections_id m)⟩ : Hom (restrictObj H X) Y)
    have : IsIso k := (isIso_iff k).mpr (inferInstanceAs (IsIso e.hom))
    exact ⟨X, ⟨@asIso _ _ _ _ k this⟩⟩

/-- **Restriction of log prisms with sheaves along charts that agree étale locally is an equivalence** (`proofs.md`, 8.11). -/
theorem isEquivalence_restrict [IsIso r] : (restrict H).IsEquivalence where
  full := full_restrict H
  essSurj := essSurj_restrict H

/-- The lifts of the chart `P` are the fibre product of the lifts of the chart `Q` with `P` over `Q`. -/
noncomputable def restrictHom (X : SheafLogPrism p θ') : toChartedObj (restrictObj H X) ⟶ ChartedLogPrism.restrictObj w (toChartedObj X) where
  base := 𝟙 ((PrismsOver.restrict p r).obj X.base)
  monoidHom :=
    { toFun := fun x ↦ ⟨(⟨(x.1.1, j x.1.2), x.2⟩, x.1.2), rfl⟩
      map_one' := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (map_one j))) rfl)
      map_mul' := fun x y ↦ Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (map_mul j x.1.2 y.1.2))) rfl) }
  str_monoidHom _ := (RingHom.congr_fun (PrismsOver.ringHom_id _) _).symm
  deltaLog_monoidHom _ := (RingHom.congr_fun (PrismsOver.ringHom_id _) _).symm
  proj_monoidHom _ := rfl

theorem isIso_restrictHom (X : SheafLogPrism p θ') : IsIso (restrictHom H X) :=
  (ChartedLogPrism.isIso_iff _).mpr (inferInstanceAs (IsIso (𝟙 ((PrismsOver.restrict p r).obj X.base))))

/-- Restriction of log prisms with sheaves corresponds to restriction of log prisms over a chart. -/
noncomputable def restrictIso : restrict H ⋙ toCharted p θ ≅ toCharted p θ' ⋙ ChartedLogPrism.restrict w :=
  NatIso.ofComponents (fun X ↦ @asIso _ _ _ _ (restrictHom H X) (isIso_restrictHom H X)) fun {_ _} _ ↦ ChartedLogPrism.hom_ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (MonoidHom.ext fun _ ↦ Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl rfl)) rfl))

end SheafLogPrism

/-- **Charts that agree étale locally give equivalent categories of log prisms** (`proofs.md`, 8.11). By
`ChartedLogPrism.restrict_comp_toPrismsOver` the equivalence is compatible with the maps to prisms. -/
theorem ChartedLogPrism.isEquivalence_restrict_of_isLocallyStrict (H : IsLocallyStrict p w) [IsIso r] [IsCancelMul P] [IsCancelMul Q] :
    (ChartedLogPrism.restrict (p := p) w).IsEquivalence := by
  have := SheafLogPrism.isEquivalence_restrict H
  have h : (SheafLogPrism.toCharted p θ' ⋙ ChartedLogPrism.restrict w).IsEquivalence :=
    Functor.isEquivalence_of_iso (SheafLogPrism.restrictIso H)
  exact Functor.isEquivalence_of_comp_left (SheafLogPrism.toCharted p θ') _

end TauCeti
