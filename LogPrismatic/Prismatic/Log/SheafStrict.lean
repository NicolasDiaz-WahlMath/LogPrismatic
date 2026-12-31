/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.InverseImage
public import LogPrismatic.Prismatic.Log.SheafEquivalence

/-!
# All maps of log prisms over a chart are strict

A map `X ⟶ Y` of log prisms over `(R, P)` with log structures as sheaves makes the log structure of `Y` an inverse image of the log
structure of `X` (`proofs.md`, 8.9). So the condition that covers are strict, which is part of the definition of the strict site, holds
automatically.

## Main results

* `SheafLogPrism.isInverseImage_log`: all maps are strict.
* `SheafLogPrism.exists_isInverseImage`: the log structure of an object has an inverse image along every map of bounded prisms.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure

open EtalePrism (toPrism isFlat_map)

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R}

namespace SheafLogPrism

/-- **All maps are strict** (`proofs.md`, 8.9 (b)): the log structure of `Y` is an inverse image of the log structure of `X`. -/
theorem isInverseImage_log {X Y : SheafLogPrism p θ} (f : X ⟶ Y) : IsInverseImage (Hom.log f) := by
  let k : toChartedObj X ⟶ toChartedObj Y := toChartedMap f
  refine X.isChart_lifts.isAssociated.isInverseImage Y.isChart_lifts.isAssociated (j := ChartedLogPrism.Hom.monoidHom k)
    (w := MonoidHom.ext (ChartedLogPrism.Hom.str_monoidHom k)) (ChartedLogPrism.strict_toPrelog_map k) (Hom.isOver f) fun x ↦ ?_
  refine (congrArg (Hom.log f).sections (constSections_constHom X.isLogStructure X.liftsFst X.ringStr_liftsFst x)).trans ?_
  exact (constSections_constHom Y.isLogStructure Y.liftsFst Y.ringStr_liftsFst (ChartedLogPrism.Hom.monoidHom k x)).symm

/-- The log structure of an object has an inverse image along every map `g` of bounded prisms (`proofs.md`, 8.9 (a)). It is the log
structure associated with the lifts of the chart, mapped to the ring of the target of `g`. -/
theorem exists_isInverseImage (X : SheafLogPrism p θ) {Z : BoundedPrismCat.{u} p} (g : X.base.right ⟶ Z) :
    ∃ (L : PrelogStructure (ring p) Z) (h : HomOver g X.log.monoid L.monoid), IsInverseImage h :=
  let ⟨L, _, h, _, hh, _⟩ := X.isChart_lifts.isAssociated.exists_isInverseImage g
  ⟨L, h, hh⟩

end SheafLogPrism

end TauCeti
