/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.StrictLogRing

/-!
# Independence of the chart

Let `(R, P) → (R', P')` be a strict map of prelog rings with `R ≅ R'` and with cancellative monoids. Then restriction is an
equivalence from log prisms over the chart `P' → R'` to log prisms over the chart `P → R` (`proofs.md`, 6.11). So the category only
depends on the log ring over `R` that is associated with the chart. The proof passes to prisms with a log ring and a strict map
(`StrictLogPrism`), for which the statement is the universal property of the associated log ring.

## Main definitions

* `TauCeti.StrictLogPrism.restrict`: restriction of prisms with a log ring along a strict map of charts.

## Main results

* `TauCeti.ChartedLogPrism.isEquivalence_restrict`: restriction along a strict map of charts is an equivalence.
* `TauCeti.ChartedLogPrism.logificationEquivalence`: a chart can be replaced by its associated log ring.
* `TauCeti.ChartedLogPrism.addUnitsEquivalence`: units of `R` can be added to a chart, or removed.
* `TauCeti.ChartedLogPrism.mulUnitsEquivalence`: two charts that agree up to units of `R` give equivalent categories.

## Tau Ceti

There is no exact counterpart on the roadmaps. The nearest item is PrismaticCohomologyPartIV, §8.9.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open Logification

variable {p : ℕ} [Fact p.Prime] {R R' : CommRingCat.{u}} {P P' : Type u} [CommMonoid P] [CommMonoid P'] {θ : P →* R} {θ' : P' →* R'}
  {r : R ⟶ R'} {j : P →* P'} {w : θ'.comp j = (r.hom : R →* R').comp θ}

instance [IsIso r] : (PrismsOver.restrict p r).IsEquivalence :=
  Functor.isEquivalence_of_iso (F := (StructuredArrow.mapIso (T := BoundedPrismCat.quotientRing p) (asIso r).symm).functor)
    (G := PrismsOver.restrict p r) (NatIso.ofComponents fun S ↦ StructuredArrow.isoMk (Iso.refl _))

namespace StrictLogPrism

variable (H : IsStrict (r.hom : R →* R') j w)

/-- Restriction of prisms with a log ring along a strict map of charts, on objects. The log ring does not change. -/
noncomputable def restrictObj (X : StrictLogPrism p θ') : StrictLogPrism p θ where
  base := (PrismsOver.restrict p r).obj X.base
  monoid := X.monoid
  str := X.str
  isLogRing := X.isLogRing
  deltaLogStructure := X.deltaLogStructure
  chartHom := X.chartHom.comp j
  toRing_chartHom := MonoidHom.ext fun q ↦
    (DFunLike.congr_fun X.toRing_chartHom (j q)).trans (congrArg X.base.structureMap (DFunLike.congr_fun w q))
  isStrict := X.isStrict.comp H _

/-- **Restriction** of prisms with a log ring along a strict map of charts. -/
noncomputable def restrict : StrictLogPrism p θ' ⥤ StrictLogPrism p θ where
  obj := restrictObj H
  map {X Y} f :=
    { base := (PrismsOver.restrict p r).map (Hom.base f)
      monoidHom := (Hom.monoidHom f : X.monoid →* Y.monoid)
      str_monoidHom := Hom.str_monoidHom f
      deltaLog_monoidHom := Hom.deltaLog_monoidHom f
      mk_monoidHom := fun h ↦ Hom.mk_monoidHom f h }
  map_id X := hom_ext ((PrismsOver.restrict p r).map_id X.base) rfl
  map_comp f g := hom_ext ((PrismsOver.restrict p r).map_comp (Hom.base f) (Hom.base g)) rfl

instance : (restrict (p := p) H).Faithful where
  map_injective {X Y _ _} h := hom_ext
    (StructuredArrow.ext _ _ (congrArg (fun k : restrictObj H X ⟶ restrictObj H Y ↦ (Hom.base k).right) h))
    (congrArg (fun k : restrictObj H X ⟶ restrictObj H Y ↦ Hom.monoidHom k) h)

theorem full_restrict [IsIso r] : (restrict (p := p) H).Full where
  map_surjective {X Y} (k : restrictObj H X ⟶ restrictObj H Y) := by
    obtain ⟨g, hg⟩ := (PrismsOver.restrict p r).map_surjective (Hom.base k)
    have h1 : PrismsOver.ringHom g = PrismsOver.ringHom (Hom.base k) := congrArg PrismsOver.ringHom hg
    let h : X.monoid →* Y.monoid := Hom.monoidHom (X := restrictObj H X) (Y := restrictObj H Y) k
    have hs (n : X.monoid) : Y.str (h n) = PrismsOver.ringHom g (X.str n) := by
      rw [h1]
      exact Hom.str_monoidHom k n
    let m := Reduction.map (PrismsOver.ringHom g) (PrismsOver.ideal_le_comap g) h hs
    have hm : m.comp X.chartHom = Y.chartHom := by
      refine H.hom_ext (Reduction.isLogRing_toRing Y.isLogRing Y.base.ideal_le_jacobson)
        (ρ := (Y.base.structureMap : R' →* Y.base.ring ⧸ Y.base.ideal)) (MonoidHom.ext fun q ↦ ?_) Y.toRing_chartHom
        (MonoidHom.ext fun q ↦ ?_)
      · refine Eq.trans ?_ (PrismsOver.quotientMap_structureMap g (θ' q))
        obtain ⟨n, hn⟩ := Reduction.mk_surjective _ _ (X.chartHom q)
        have h2 := DFunLike.congr_fun X.toRing_chartHom q
        refine Eq.trans ?_ (congrArg (Ideal.quotientMap _ _ (PrismsOver.ideal_le_comap g)) h2)
        change Reduction.toRing _ _ (m (X.chartHom q)) = Ideal.quotientMap _ _ _ (Reduction.toRing _ _ (X.chartHom q))
        rw [← hn]
        exact congrArg (Ideal.Quotient.mk _) (hs n)
      · obtain ⟨n, hn⟩ := Reduction.mk_surjective _ _ (X.chartHom (j q))
        exact (congrArg m hn.symm).trans (Hom.mk_monoidHom (X := restrictObj H X) (Y := restrictObj H Y) k hn)
    refine ⟨⟨g, h, hs, fun n ↦ ?_, fun {n q} e ↦ (congrArg m e).trans (DFunLike.congr_fun hm q)⟩,
      hom_ext (X := restrictObj H X) (Y := restrictObj H Y) hg rfl⟩
    rw [h1]
    exact Hom.deltaLog_monoidHom k n

theorem essSurj_restrict [IsIso r] : (restrict (p := p) H).EssSurj where
  mem_essImage Y := by
    let S : PrismsOver p R' := (PrismsOver.restrict p (inv r)).obj Y.base
    have hS (a : R) : S.structureMap (r.hom a) = Y.base.structureMap a :=
      congrArg Y.base.structureMap (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (IsIso.hom_inv_id r)) a)
    have hS' : (S.structureMap : R' →* S.ring ⧸ S.ideal).comp (r.hom : R →* R') =
        (Y.base.structureMap : R →* Y.base.ring ⧸ Y.base.ideal) := MonoidHom.ext hS
    obtain ⟨σ, h1, h2⟩ := H.exists_extension (Reduction.isLogRing_toRing Y.isLogRing Y.base.ideal_le_jacobson)
      (ρ := (S.structureMap : R' →* S.ring ⧸ S.ideal)) (a := Y.chartHom)
      (by rw [Y.toRing_chartHom, ← hS']; rfl)
    let X : StrictLogPrism p θ' :=
      { base := S
        monoid := Y.monoid
        str := Y.str
        isLogRing := Y.isLogRing
        deltaLogStructure := Y.deltaLogStructure
        chartHom := σ
        toRing_chartHom := h1
        isStrict := (H.comp_iff (by rw [h2, hS']; exact Y.toRing_chartHom)).mp ((IsStrict.congr hS'.symm h2.symm _ _).mp Y.isStrict) }
    have h3 (a : Y.base.ring) : (BoundedPrismCat.toHom (𝟙 Y.base.right)).toRingHom a = a :=
      RingHom.congr_fun (PrismCat.id_toRingHom Y.base.right.obj) a
    let e : (PrismsOver.restrict p r).obj S ≅ Y.base := StructuredArrow.isoMk (Iso.refl _) (CommRingCat.hom_ext (RingHom.ext fun a ↦ by
      refine Eq.trans ?_ (hS a)
      exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom ((BoundedPrismCat.quotientRing p).map_id Y.base.right)) _))
    exact ⟨X, ⟨
      { hom := ⟨e.hom, .id _, fun _ ↦ (h3 _).symm, fun _ ↦ (h3 _).symm, fun {_ q} h ↦ h.trans (DFunLike.congr_fun h2 q)⟩
        inv := ⟨e.inv, .id _, fun _ ↦ (h3 _).symm, fun _ ↦ (h3 _).symm, fun {_ q} h ↦ h.trans (DFunLike.congr_fun h2 q).symm⟩
        hom_inv_id := hom_ext e.hom_inv_id rfl
        inv_hom_id := hom_ext e.inv_hom_id rfl }⟩⟩

/-- Restriction of prisms with a log ring along a strict map of charts is an equivalence. -/
theorem isEquivalence_restrict [IsIso r] : (restrict (p := p) H).IsEquivalence where
  full := full_restrict H
  essSurj := essSurj_restrict H

end StrictLogPrism

namespace ChartedLogPrism

section Restrict

variable (H : IsStrict (r.hom : R →* R') j w)

/-- For a prism with a log ring `N`, the monoids `N ×_{N / (1 + I)} P` and `(N ×_{N / (1 + I)} P') ×_{P'} P` agree. -/
noncomputable def restrictHom (X : StrictLogPrism p θ') :
    StrictLogPrism.toChartedObj (StrictLogPrism.restrictObj H X) ⟶ restrictObj w (StrictLogPrism.toChartedObj X) where
  base := 𝟙 ((PrismsOver.restrict p r).obj X.base)
  monoidHom :=
    { toFun := fun x ↦ ⟨(⟨(x.1.1, j x.1.2), x.2⟩, x.1.2), rfl⟩
      map_one' := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (map_one j))) rfl)
      map_mul' := fun x y ↦ Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (map_mul j x.1.2 y.1.2))) rfl) }
  str_monoidHom _ := (RingHom.congr_fun (PrismsOver.ringHom_id _) _).symm
  deltaLog_monoidHom _ := (RingHom.congr_fun (PrismsOver.ringHom_id _) _).symm
  proj_monoidHom _ := rfl

theorem isIso_restrictHom (X : StrictLogPrism p θ') : IsIso (restrictHom H X) :=
  (isIso_iff _).mpr (inferInstanceAs (IsIso (𝟙 ((PrismsOver.restrict p r).obj X.base))))

/-- Restriction of log prisms over a chart corresponds to restriction of prisms with a log ring. -/
noncomputable def restrictIso : StrictLogPrism.restrict (p := p) H ⋙ StrictLogPrism.toCharted p θ ≅
    StrictLogPrism.toCharted p θ' ⋙ restrict w :=
  NatIso.ofComponents (fun X ↦ @asIso _ _ _ _ (restrictHom H X) (isIso_restrictHom H X)) fun {_ _} _ ↦ hom_ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (MonoidHom.ext fun _ ↦ Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl rfl)) rfl))

include H in
/-- **Independence of the chart** (`proofs.md`, 6.11): restriction along a strict map of charts with cancellative monoids is an
equivalence of categories. By `restrict_comp_toPrismsOver` it is compatible with the maps to prisms, so that covers, crystals and
F-crystals correspond. -/
theorem isEquivalence_restrict [IsIso r] [IsCancelMul P] [IsCancelMul P'] : (restrict (p := p) w).IsEquivalence := by
  have := StrictLogPrism.isEquivalence_restrict (p := p) H
  have h : (StrictLogPrism.toCharted p θ' ⋙ restrict w).IsEquivalence := Functor.isEquivalence_of_iso (restrictIso H)
  exact Functor.isEquivalence_of_comp_left (StrictLogPrism.toCharted p θ') _

end Restrict

section Corollaries

variable (p) [IsCancelMul P] [IsCancelMul P']

/-- **A chart can be replaced by its associated log ring** (`proofs.md`, 6.11, corollary 1). -/
noncomputable def logificationEquivalence (θ : P →* R) : ChartedLogPrism p (toRing θ) ≌ ChartedLogPrism p θ :=
  have : IsCancelMul (Logification θ) := Logification.isCancelMul
  have := isEquivalence_restrict (p := p) (r := 𝟙 R) (IsStrict.of θ)
  (restrict (r := 𝟙 R) (j := of θ) (toRing_comp_of (α := θ))).asEquivalence

/-- **Units of `R` can be added to a chart, or removed** (`proofs.md`, 6.11, corollary 2). -/
noncomputable def addUnitsEquivalence (θ : P →* R) (v : P' →* Rˣ) :
    ChartedLogPrism p (θ.coprod ((Units.coeHom R).comp v)) ≌ ChartedLogPrism p θ :=
  have w : (θ.coprod ((Units.coeHom R).comp v)).comp (.inl P P') = (MonoidHom.id R).comp θ := by ext; simp
  have := isEquivalence_restrict (p := p) (r := 𝟙 R) (IsStrict.inl θ v w)
  (restrict (r := 𝟙 R) (j := .inl P P') w).asEquivalence

/-- **Charts that agree up to units of `R` give equivalent categories** (`proofs.md`, 6.11, corollary 3). -/
noncomputable def mulUnitsEquivalence (θ : P →* R) (v : P →* Rˣ) :
    ChartedLogPrism p (θ * (Units.coeHom R).comp v) ≌ ChartedLogPrism p θ :=
  have w : (θ.coprod ((Units.coeHom R).comp v)).comp ((MonoidHom.id P).prod (.id P)) =
    (MonoidHom.id R).comp (θ * (Units.coeHom R).comp v) := by ext; simp
  have := isEquivalence_restrict (p := p) (r := 𝟙 R) (IsStrict.prod_units (.id P) v w)
  (restrict (r := 𝟙 R) (j := (MonoidHom.id P).prod (.id P)) w).asEquivalence.symm.trans (addUnitsEquivalence p θ v)

end Corollaries

end ChartedLogPrism

end TauCeti
