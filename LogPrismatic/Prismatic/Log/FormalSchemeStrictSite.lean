/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.FormalScheme.LogStructure
public import LogPrismatic.Prismatic.Log.StrictSite

/-!
# The strict site of a `p`-adic formal scheme

Let `X` be a `p`-adic formal scheme and `M` a log structure on its étale site. Suppose that there are étale maps `Spf R k → X` that cover `X` such that `M`
has a chart by a finitely generated saturated monoid on every `Spf R k`, that is, `M` is fine and saturated. Then the strict site of `(X, M)` is the
category of log prisms over `(X, 𝓛)` with a global chart, where `𝓛` is the log structure on the functor of points of `X` that belongs to `M`. It has the same
F-crystals as the category of all log prisms (`proofs.md`, 11.14).

## Main results

* `FormalScheme.hasLocalCharts`: the hypothesis on `M` in `LogPrismatic.Prismatic.Log.StrictSite` holds.
* `FormalScheme.isEquivalence_restrict_fCrystal_strictSite`.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
-/

public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.EtalePoints LogPrismOverSite SpfCat

variable {p : ℕ} [Fact p.Prime]

attribute [local instance] CompleteRing.topology

namespace FormalScheme

variable {X : FormalScheme.{u}} [IsPAdic p X] {M : EtaleLog p X} {κ : Type*} {R : κ → CompleteRing.{u} p} {v : ∀ k, (R k).spf ⟶ X}
  (hv : ∀ k, IsEtalePoint p X (v k)) (hc : ∀ x : X, ∃ k, x ∈ Set.range (v k).hom.base)
include hc

/-- Charts on an étale cover of `X` give local charts at every map `Spf T → X`. -/
theorem hasLocalCharts {C : ∀ (P : Type u) [CommMonoid P], Prop} (h : ∀ k, (M.atPoint (etaleObj (v k) (hv k))).HasChartIn C) {T : SpfCat.{u} p}
    (t : (X.points p).onSpf.obj T) : M.HasLocalCharts C t := SiteLog.hasLocalCharts_of_isPointCover (isPointCover hv hc) h

variable (h : ∀ k, (M.atPoint (etaleObj (v k) (hv k))).HasChartIn fun P _ ↦ IsFsMonoid P)
include hv h

/-- **The strict site of a fine and saturated `(X, M)`** is the category of the log prisms over `(X, 𝓛)` that have a global chart. -/
theorem isEquivalence_strictSiteFunctor (N : M.InverseImages) : (strictSiteFunctor (hasLocalCharts hv hc h) N).IsEquivalence :=
  LogPrismOverSite.isEquivalence_strictSiteFunctor _ N

/-- **F-crystals on the strict site of a fine and saturated `(X, M)`** are F-crystals on the category of all log prisms over `(X, M)`. -/
theorem isEquivalence_restrict_fCrystal_strictSite : (FCrystal.restrict (φ := Functor.whiskerLeft (toPrism M) (frobenius p))
    (α := Functor.whiskerLeft (toPrism M) (toAwayRing p)) (strictSite M).ι).IsEquivalence :=
  LogPrismOverSite.isEquivalence_restrict_fCrystal_strictSite (hasLocalCharts hv hc h)

end FormalScheme

end TauCeti
