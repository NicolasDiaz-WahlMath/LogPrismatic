/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.FunctorSite
public import LogPrismatic.Prismatic.Log.GlobalChart

/-!
# Log prisms over a functor whose log structure has a chart

Let `𝓛` be a log structure on a functor `X` on complete rings that has charts étale locally. The log prisms over `(X, 𝓛)` whose log structure has a
chart by an integral monoid suffice to compute crystals (`proofs.md`, 11.8).

## Main definitions

* `LogPrismOverFunctor.hasGlobalChart 𝓛`: the property that the log structure has a chart by an integral monoid.

## Main results

* `LogPrismOverFunctor.exists_prismCover_hasGlobalChart`: every log prism has a cover with this property.
* `LogPrismOverFunctor.isEquivalence_restrict_hasGlobalChart`, and the same for vector bundles and F-crystals.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure EtaleGeometry.HomOver FormalFunctor

open SpfCat (structureRing ofPrism completeRing)

variable {p : ℕ} [Fact p.Prime] {X : FormalFunctor.{u} p}

namespace LogPrismOverFunctor

variable (𝓛 : LogFamily (structureRing p) X.onSpf)

/-- **The log prisms with a global chart** (`proofs.md`, 11.8). -/
def hasGlobalChart : ObjectProperty (LogPrismOverFunctor 𝓛) := fun Z ↦ Z.log.HasIntegralChart

variable {𝓛}

/-- Objects with a global chart are closed under maps, because all maps are strict. -/
theorem hasGlobalChart.of_hom {Z Y : LogPrismOverFunctor 𝓛} (f : Z ⟶ Y) (h : hasGlobalChart 𝓛 Z) : hasGlobalChart 𝓛 Y :=
  HasIntegralChart.of_isInverseImage h (isInverseImage_log f)

variable (hc : 𝓛.IsLocallyCharted)
include hc

/-- **Every log prism has a cover with a global chart** (`proofs.md`, 11.8). It is a log prism over the ring `A / I`, so this is the affine case. -/
theorem exists_prismCover_hasGlobalChart (Z : LogPrismOverFunctor 𝓛) :
    ∃ (C : LogPrismOverFunctor 𝓛) (f : Z ⟶ C), prismCover (toPrism 𝓛) f ∧ hasGlobalChart 𝓛 C := by
  let R : CompleteRing.{u} p := (completeRing p).obj ((ofPrism p).obj Z.base.obj)
  let t : X.obj R := Z.base.val
  obtain ⟨Z', h, -⟩ := exists_ofPointObj_eq (x := t) Z (SpfCat.homMk (𝟙 _)) (X.map_id_apply _ _)
  obtain ⟨C, f, hf, hC⟩ := LogPrismOver.exists_prismCover_hasGlobalChart (𝓛.isLogStructure _) (hc _) Z'
  rw [← h]
  exact ⟨ofPointObj C, (ofPoint 𝓛 t).map f, hf, hC⟩

/-- **Crystals of modules** over the rings `A / ((p) + I) ^ n` only depend on the objects with a global chart (`proofs.md`, 11.8). -/
theorem isEquivalence_restrict_hasGlobalChart (n : ℕ) :
    (Crystal.restrict (𝒪 := ((adicIdeal p).restrict (toPrism 𝓛)).level n) (hasGlobalChart 𝓛).ι).IsEquivalence :=
  Crystal.isEquivalence_restrict (P := hasGlobalChart 𝓛) ((isAdicCoverClass_prismCover (toPrism 𝓛)).level n) (fun f ↦ hasGlobalChart.of_hom f)
    (exists_prismCover_hasGlobalChart hc)

/-- **Crystals in vector bundles** only depend on the objects with a global chart (`proofs.md`, 11.8). -/
theorem isEquivalence_restrict_vectorBundle_hasGlobalChart :
    (VectorBundle.restrict (𝒪 := toPrism 𝓛 ⋙ ring p) (hasGlobalChart 𝓛).ι).IsEquivalence :=
  VectorBundle.isEquivalence_restrict (fun f ↦ hasGlobalChart.of_hom f) (exists_prismCover_hasGlobalChart hc)
    (isAdicCoverClass_prismCover (toPrism 𝓛))

/-- **F-crystals** only depend on the objects with a global chart (`proofs.md`, 11.8). -/
theorem isEquivalence_restrict_fCrystal_hasGlobalChart : (FCrystal.restrict (φ := Functor.whiskerLeft (toPrism 𝓛) (frobenius p))
    (α := Functor.whiskerLeft (toPrism 𝓛) (toAwayRing p)) (hasGlobalChart 𝓛).ι).IsEquivalence :=
  FCrystal.isEquivalence_restrict (isAdicCoverClass_prismCover (toPrism 𝓛)) (fun f ↦ hasGlobalChart.of_hom f)
    (exists_prismCover_hasGlobalChart hc) (isAway_whiskerLeft _) fun Z ↦ toAwayRing_injective p ((toPrism 𝓛).obj Z)

end LogPrismOverFunctor

end TauCeti
