/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.SiteLogCharts
public import LogPrismatic.FormalScheme.Etale

/-!
# Log structures on the étale site of a `p`-adic formal scheme

Let `X` be a `p`-adic formal scheme. A log structure on the étale site of `X` is a sheaf of monoids `M` with a homomorphism to the structure sheaf whose
values are log rings. It is given by its values on the étale maps `Spf S → X`. Log structures on the étale site of `X` are the same as log structures on the
functor of points of `X`, which have a value at every map `Spf T → X` (`proofs.md`, 11.13).

## Main definitions

* `FormalScheme.EtaleLog p X`: log structures on the étale site of `X`.

## Main results

* `FormalScheme.isEquivalence_toEtaleLog`: the equivalence.
* `FormalScheme.isPointCover`: étale maps `Spf R k → X` that cover `X` are a cover by étale points.
* `FormalScheme.isLocallyCharted_of_cover`: a log structure with charts on an étale cover of `X` is locally charted.

That objects of `EtaleLog p X` are sheaves of monoids with values in log rings is `EtaleGeometry.EtalePoints.forall_isLogStructure_iff`.

## Tau Ceti

Roadmaps PrismaticCohomology, §1.0, and CrystallineCohomology, CR.5:log-algebra.1.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open EtaleGeometry EtaleGeometry.EtalePoints SpfCat

variable {p : ℕ} [Fact p.Prime]

attribute [local instance] CompleteRing.topology

namespace FormalScheme

variable {X : FormalScheme.{u}} [IsPAdic p X]

variable (p X) in
/-- **Log structures on the étale site of `X`** (`proofs.md`, 11.13). -/
abbrev EtaleLog : Type _ := SiteLog (etalePoints p X) (structureRing p)

variable (p X) in
/-- The functor from log structures on the functor of points of `X` to log structures on the étale site of `X`. -/
noncomputable abbrev toEtaleLog : LogFamily (structureRing p) (X.points p).onSpf ⥤ EtaleLog p X := siteLogFunctor (etalePoints p X) (structureRing p)

variable (p X) in
/-- **Log structures on the functor of points of `X` are log structures on the étale site of `X`** (`proofs.md`, 11.13). -/
theorem isEquivalence_toEtaleLog : (toEtaleLog p X).IsEquivalence := isEquivalence_siteLogFunctor _ _

/-- The object of the étale site of `X` given by an étale map `Spf R → X`. -/
noncomputable abbrev etaleObj {R : CompleteRing.{u} p} (v : R.spf ⟶ X) (hv : IsEtalePoint p X v) : (etalePoints p X).Site := .mk (S := ring R) v hv

variable {κ : Type*} {R : κ → CompleteRing.{u} p} {v : ∀ k, (R k).spf ⟶ X} (hv : ∀ k, IsEtalePoint p X (v k))
  (hc : ∀ x : X, ∃ k, x ∈ Set.range (v k).hom.base)
include hc

/-- **Étale covers of `X` are étale locally surjective** (`proofs.md`, 11.11 (d)). -/
theorem isPointCover : IsPointCover fun k ↦ etaleObj (v k) (hv k) := SpecialFibre.isPointCover_of_surjective _ fun x ↦ by
  obtain ⟨k, hk⟩ := hc ((specialFibreι p X).hom.base x)
  exact ⟨k, (range_redPoint (T := ring (R k)) (v k)).ge hk⟩

/-- **Charts on an étale cover of `X`** make the log structure on the functor of points locally charted (`proofs.md`, 11.13). -/
theorem isLocallyCharted_of_cover {𝓛 : LogFamily (structureRing p) (X.points p).onSpf}
    (h : ∀ k, (((toEtaleLog p X).obj 𝓛).atPoint (etaleObj (v k) (hv k))).IsLocallyCharted) : 𝓛.IsLocallyCharted :=
  isLocallyCharted_of_isPointCover (isPointCover hv hc) h

end FormalScheme

end TauCeti
