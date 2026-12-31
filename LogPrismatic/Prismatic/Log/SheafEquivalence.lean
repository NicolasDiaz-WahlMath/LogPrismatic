/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.SheafLogPrism
public import LogPrismatic.Prismatic.Log.ChartedBaseChange

/-!
# Log prisms with sheaves are log prisms over a chart

For an integral monoid `P`, the functor that sends a log prism with a log structure on the étale site to the monoid of lifts of its
chart is an equivalence (`proofs.md`, 8.8). It commutes with the functors to prisms over `R`.

## Main results

* `SheafLogPrism.isChart_lifts`: the log structure of an object is the one associated with the lifts of its chart.
* The instance `(SheafLogPrism.toCharted p θ).IsEquivalence`.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.

## References

* H. Du, T. Liu, Y. S. Moon, K. Shimizu, *Log prismatic F-crystals and purity*, arXiv:2404.19603, 2.1.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure

open EtalePrism (toPrism isFlat_map)

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R}

namespace SheafLogPrism

variable (X : SheafLogPrism p θ) {Y : SheafLogPrism p θ}

/-- The homomorphism from the lifts of the chart to the global sections. -/
noncomputable def liftsFst : X.lifts →* X.log.monoid.obj (self X.base.right) := (MonoidHom.fst _ _).comp X.lifts.subtype

theorem toReduction_liftsFst (x : X.lifts) :
    X.log.toReduction (self X.base.right) (X.liftsFst x) = X.chart ((toChartedObj X).proj x) := IsLiftChart.mem_fiberProduct.mp x.2

theorem ringStr_liftsFst (x : X.lifts) :
    X.log.ringStr (self X.base.right) (X.liftsFst x) = toSelf (𝒪 := ring p) X.base.right ((toChartedObj X).str x) :=
  (toSelf_eq (𝒪 := ring p) X.base.right ((toChartedObj X).str x)).symm

/-- **The log structure of an object is associated with the lifts of its chart** (`proofs.md`, step 3 of 8.8). -/
theorem isChart_lifts : IsChart (𝒪 := ring p) (φ := (toChartedObj X).str) X.isLogStructure X.liftsFst X.ringStr_liftsFst :=
  X.isChart.lift (toChartedObj X).isLiftChart X.isLogStructure X.isCancelMul X.ringStr_liftsFst X.str_chart X.toReduction_liftsFst

/-- Homomorphisms of log structures over a map of prisms are determined by the lifts of the chart. -/
theorem existsUnique_homOver {Z : BoundedPrismCat.{u} p} {g : X.base.right ⟶ Z} {L : PrelogStructure (ring p) Z} (hL : L.IsLogStructure)
    (ψ : X.lifts →* L.monoid.obj (self Z)) (h : ∀ x, L.ringStr (self Z) (ψ x) = (toHom g).toRingHom ((toChartedObj X).str x)) :
    ∃! t : HomOver g X.log.monoid L.monoid, IsOver g t ∧ ∀ x, t.sections (X.liftsFst x) = ψ x := by
  have h1 := X.isChart_lifts.isAssociated.existsUnique_of_const (g := g) hL ψ fun x ↦
    (h x).trans (toSelf_eq (𝒪 := ring p) Z _).symm
  refine (existsUnique_congr fun t ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_).mpr h1
  exact iff_of_eq (congrArg (t.sections · = ψ x) (constSections_constHom X.isLogStructure X.liftsFst X.ringStr_liftsFst x).symm)

instance : (toCharted p θ).Faithful where
  map_injective {X Y} f g h := by
    have h1 : Hom.base f = Hom.base g := congrArg ChartedLogPrism.Hom.base h
    have h2 (x : X.lifts) : (Hom.log f).sections (X.liftsFst x) = (Hom.log g).sections (X.liftsFst x) :=
      congrArg (fun k : toChartedObj X ⟶ toChartedObj Y ↦ (ChartedLogPrism.Hom.monoidHom k x).1.1) h
    obtain ⟨a, l, hl, _, _⟩ := f
    obtain ⟨b, m, hm, _, _⟩ := g
    obtain rfl : a = b := h1
    have h3 : l = m := (X.existsUnique_homOver Y.isLogStructure (m.sections.comp X.liftsFst) fun x ↦
      IsOver.ringStr_sections hm x.1.1).unique (y₁ := l) (y₂ := m) ⟨hl, h2⟩ ⟨hm, fun _ ↦ rfl⟩
    subst h3
    rfl

instance : (toCharted p θ).Full where
  map_surjective {X Y} f := by
    let g : X.base ⟶ Y.base := ChartedLogPrism.Hom.base f
    let j : X.lifts →* Y.lifts := ChartedLogPrism.Hom.monoidHom f
    obtain ⟨t, ⟨ht, h1⟩, -⟩ := X.existsUnique_homOver (g := g.right) Y.isLogStructure (Y.liftsFst.comp j) fun x ↦
      ChartedLogPrism.Hom.str_monoidHom f x
    have h2 : X.deltaLog.IsCompatible Y.deltaLog t := by
      refine X.isChart_lifts.isAssociated.isCompatible X.deltaLog Y.deltaLog t ht fun {B B'} k w (x : X.lifts) ↦ ?_
      have e : (((const (𝒪 := ring p) (toChartedObj X).str).toLogify ≫ constHom X.isLogStructure X.liftsFst X.ringStr_liftsFst).app B).hom x =
          (X.log.monoid.map (fromSelf B)).hom (X.liftsFst x) := constHom_of ..
      have e₁ : t.app k w ((X.log.monoid.map (fromSelf B)).hom (X.liftsFst x)) =
          (Y.log.monoid.map (fromSelf B')).hom (Y.liftsFst (j x)) :=
        (t.app_map_fromSelf k w _).trans (congrArg _ (h1 x))
      have e₂ := ChartedLogPrism.Hom.deltaLog_monoidHom f x
      refine (congrArg (fun a ↦ (Y.deltaLog.val B').deltaLog (t.app k w a)) e).trans (Eq.trans ?_
        (congrArg (fun a ↦ (toHom k).toRingHom ((X.deltaLog.val B).deltaLog a)) e).symm)
      refine (congrArg (Y.deltaLog.val B').deltaLog e₁).trans ((Y.deltaLog.val_fromSelf B' _).trans ?_)
      refine Eq.trans ?_ (congrArg (toHom k).toRingHom (X.deltaLog.val_fromSelf B _)).symm
      refine (congrArg (toHom B'.str).toRingHom e₂).trans ?_
      refine (RingHom.congr_fun (toRingHom_comp g.right B'.str) _).symm.trans (Eq.trans ?_ (RingHom.congr_fun (toRingHom_comp B.str k) _))
      exact congrArg (fun a ↦ (toHom a).toRingHom _) w.symm
    have h3 (q : P) : (reductionHomOver t ht).sections (X.chart q) = Y.chart q := by
      obtain ⟨x, rfl⟩ := (toChartedObj X).isLiftChart.surjective q
      rw [← X.toReduction_liftsFst x]
      refine (congrArg (Y.log.toReduction _) (h1 x)).trans ((Y.toReduction_liftsFst (j x)).trans (congrArg Y.chart ?_))
      exact ChartedLogPrism.Hom.proj_monoidHom f x
    refine ⟨(⟨g, t, ht, h2, h3⟩ : Hom X Y), ChartedLogPrism.hom_ext rfl (MonoidHom.ext fun x ↦ Subtype.ext (Prod.ext (h1 x) ?_))⟩
    exact (ChartedLogPrism.Hom.proj_monoidHom f x).symm

instance [IsCancelMul P] : (toCharted p θ).EssSurj where
  mem_essImage Y := by
    have hI := Y.base.ideal_le_jacobson
    have hM : IsCancelMul Y.monoid := Y.isLiftChart.isCancelMul hI
    obtain ⟨L, η, hη⟩ := exists_isAssociated (constRing (X := Y.base.right) Y.str)
    have hc : ∀ B, IsCancelMul (L.monoid.obj B) := hη.isCancelMul fun _ ↦ hM
    let ψ : Y.monoid →* L.monoid.obj (self Y.base.right) := constSections η
    have hψ (m : Y.monoid) : L.ringStr (self Y.base.right) (ψ m) = toSelf (𝒪 := ring p) Y.base.right (Y.str m) := hη.str_constSections m
    obtain ⟨σ, hψσ, hσ⟩ := exists_chart ψ hψ Y.isLiftChart
    obtain ⟨D, hD, -⟩ := hη.existsUnique_deltaLog (constDeltaLog (X := Y.base.right) Y.deltaLogStructure)
    let X : SheafLogPrism p θ := ⟨Y.base, L, hη.isLogStructure, hc, D, σ, hσ, hη.isChart.reduction Y.isLiftChart hη.isLogStructure hc hψ hσ hψσ⟩
    let f : Y ⟶ toChartedObj X := ChartedLogPrism.Hom.mk (𝟙 _) ((ψ.prod Y.proj).codRestrict X.lifts hψσ)
      (fun m ↦ ((hψ m).trans (toSelf_eq (𝒪 := ring p) Y.base.right _)).trans (RingHom.congr_fun (PrismsOver.ringHom_id Y.base) _).symm)
      (fun m ↦ ((hD (self Y.base.right) m).trans ?_)) fun m ↦ rfl
    · have : IsIso f := (ChartedLogPrism.isIso_iff f).mpr (inferInstanceAs (IsIso (𝟙 Y.base)))
      exact ⟨X, ⟨(asIso f).symm⟩⟩
    · rfl

/-- **Log prisms with log structures as sheaves are the same as log prisms over a chart** (`proofs.md`, 8.8). -/
instance [IsCancelMul P] : (toCharted p θ).IsEquivalence where

end SheafLogPrism

end TauCeti
