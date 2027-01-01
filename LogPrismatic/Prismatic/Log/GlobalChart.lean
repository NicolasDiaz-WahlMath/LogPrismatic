/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.LocallyCharted
public import LogPrismatic.Prismatic.Log.EtaleDescent
public import LogPrismatic.Prismatic.Log.LogPrismChart
public import LogPrismatic.Prismatic.Etale.SiteProduct
public import LogPrismatic.Prismatic.Log.LogPrismSite

/-!
# Log prisms with a global chart

Let `𝓛` be a locally charted log structure on `Spf R`. The log structure of a log prism `(A, I, M)` over `(R, 𝓛)` need not have a chart on `Spf A`,
but it has one after a cover. So crystals on `𝒞(R, 𝓛)` are the same as crystals on the full subcategory of the objects with a chart
(`proofs.md`, 9.10). In the literature only the objects of this subcategory are called log prisms.

## Main definitions

* `TauCeti.LogPrismOver.hasGlobalChart 𝓛`: the property that the log structure has a chart by an integral monoid.

## Main results

* `TauCeti.LogPrismOver.exists_prismCover_hasGlobalChart`: every log prism has a cover with this property.
* `TauCeti.LogPrismOver.isEquivalence_restrict_hasGlobalChart`, and the same for vector bundles and F-crystals.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, 3.3.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure EtaleGeometry.HomOver

open PrismsOver (spfMap spfMap_comp)

open SpfCat (structureRing ofPrism ofRing)

variable {p : ℕ} [Fact p.Prime]

/-- The log structure of a log prism over an integral chart has a chart by an integral monoid, the lifts of the chart. -/
theorem SheafLogPrism.hasIntegralChart {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] [IsCancelMul P] {θ : P →* R} (X : SheafLogPrism p θ) :
    X.log.HasIntegralChart :=
  ⟨X.lifts, inferInstance, (toChartedObj X).isLiftChart.isCancelMul (toChartedObj X).base.ideal_le_jacobson, _, _, _, _, X.isChart_lifts⟩

variable {R : CompleteRing.{u} p}

namespace LogPrismOver

variable {𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)}

/-- **An object that lies over a ring on which `𝓛` has a chart has a chart itself.** -/
theorem hasIntegralChart_of_lift {R' : CompleteRing.{u} p} {f : R ⟶ R'} {𝓛' : PrelogStructure (structureRing p) (SpfCat.ring R')}
    {h : HomOver ((ofRing p).map f) 𝓛.monoid 𝓛'.monoid} (H : IsInverseImage h) (hc : 𝓛'.HasIntegralChart) {X : LogPrismOver 𝓛} (r : Lift f X) :
    X.log.HasIntegralChart := by
  obtain ⟨Y, hY⟩ := exists_toElements_obj H X r
  obtain rfl : restrictObj H Y = X := congrArg Functor.Elements.obj hY
  obtain ⟨P, _, _, θ, h𝓛, ψ, hψ, hc⟩ := hc
  exact (show SheafLogPrism p (R := R'.ring) θ from toSheafLogPrismObj hc Y).hasIntegralChart

variable (𝓛) in
/-- **The log prisms with a global chart** (`proofs.md`, 9.10). -/
def hasGlobalChart : ObjectProperty (LogPrismOver 𝓛) := fun X ↦ X.log.HasIntegralChart

/-- Objects with a global chart are closed under maps, because all maps are strict. -/
theorem hasGlobalChart.of_hom {X Y : LogPrismOver 𝓛} (f : X ⟶ Y) (h : hasGlobalChart 𝓛 X) : hasGlobalChart 𝓛 Y :=
  HasIntegralChart.of_isInverseImage h (isInverseImage_log f)

variable (h𝓛 : 𝓛.IsLogStructure) (hc : 𝓛.IsLocallyCharted)
include h𝓛 hc

/-- **Every log prism has a cover with a global chart** (`proofs.md`, 9.10 (a)). -/
theorem exists_prismCover_hasGlobalChart (X : LogPrismOver 𝓛) : ∃ (C : LogPrismOver 𝓛) (f : X ⟶ C), prismCover (toPrism 𝓛) f ∧ hasGlobalChart 𝓛 C := by
  obtain ⟨ι, _, B, hB, H⟩ := hc
  obtain ⟨Y, f, -, h2, h3⟩ := X.exists_etaleCover (B := B) hB
  obtain ⟨P, π, ⟨hP⟩, -⟩ := exists_isLimit_pi Y
  have hY (i : ι) : (Y i).log.HasIntegralChart :=
    hasIntegralChart_of_lift (isInverseImage_restrictHom (isEt_ofBase (X := SpfCat.ring R) (B i)) h𝓛) (H i) (h3 i).some
  exact ⟨P, Fan.IsLimit.lift hP f, prismCover_of_isLimit (toPrism 𝓛) hP h2 (Fan.IsLimit.fac hP f),
    ((isDisjointCover_iff (toPrism 𝓛)).mpr ⟨hP⟩).hasIntegralChart P.isLogStructure (fun i ↦ isInverseImage_log (π i)) hY⟩

/-- **Crystals of modules** over the rings `A / ((p) + I) ^ n` only depend on the objects with a global chart (`proofs.md`, 9.10 (a)). -/
theorem isEquivalence_restrict_hasGlobalChart (n : ℕ) :
    (Crystal.restrict (𝒪 := ((adicIdeal p).restrict (toPrism 𝓛)).level n) (hasGlobalChart 𝓛).ι).IsEquivalence :=
  Crystal.isEquivalence_restrict (P := hasGlobalChart 𝓛) ((isAdicCoverClass_prismCover (toPrism 𝓛)).level n) (fun f ↦ hasGlobalChart.of_hom f)
    (exists_prismCover_hasGlobalChart h𝓛 hc)

/-- **Crystals in vector bundles** only depend on the objects with a global chart (`proofs.md`, 9.10 (a)). -/
theorem isEquivalence_restrict_vectorBundle_hasGlobalChart :
    (VectorBundle.restrict (𝒪 := toPrism 𝓛 ⋙ ring p) (hasGlobalChart 𝓛).ι).IsEquivalence :=
  VectorBundle.isEquivalence_restrict (fun f ↦ hasGlobalChart.of_hom f) (exists_prismCover_hasGlobalChart h𝓛 hc)
    (isAdicCoverClass_prismCover (toPrism 𝓛))

/-- **F-crystals** only depend on the objects with a global chart (`proofs.md`, 9.10 (a)). -/
theorem isEquivalence_restrict_fCrystal_hasGlobalChart : (FCrystal.restrict (φ := Functor.whiskerLeft (toPrism 𝓛) (frobenius p))
    (α := Functor.whiskerLeft (toPrism 𝓛) (toAwayRing p)) (hasGlobalChart 𝓛).ι).IsEquivalence :=
  FCrystal.isEquivalence_restrict (isAdicCoverClass_prismCover (toPrism 𝓛)) (fun f ↦ hasGlobalChart.of_hom f)
    (exists_prismCover_hasGlobalChart h𝓛 hc) (isAway_whiskerLeft _) fun X ↦ toAwayRing_injective p ((toPrism 𝓛).obj X)

end LogPrismOver

end TauCeti
