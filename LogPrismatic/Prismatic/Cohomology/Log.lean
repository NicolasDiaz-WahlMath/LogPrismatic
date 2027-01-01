/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl
-/
module

public import LogPrismatic.Prismatic.Cohomology.Crystal
public import LogPrismatic.Prismatic.Log.CechObjectCover

/-!
# Log prismatic cohomology and framed log prisms

The Čech theorem for the two categories of log prisms (`proofs.md`, 10.6): log prisms over a chart `P → R`, where framed log prisms are Čech
objects, and log prisms over a ring with a log structure on its étale site, where products of framed log prisms on the pieces of an étale cover
are Čech objects, see `LogPrismOver.exists_isCechObject_of_isFramed`. For the trivial chart this is prismatic cohomology.

## Main results

* `ChartedLogPrism.IsFramed.cohomologyEquiv`: the cohomology in terms of a framed log prism.
* `ChartedLogPrism.IsFramed.cohomologyEquivOfIsFramed`: two framed log prisms give complexes with the same cohomology.
* `LogPrismOver.cohomologyEquiv`: the cohomology in terms of a Čech object, for a log structure on the étale site.

## Tau Ceti

Roadmap PrismaticCohomology, Part IV, §§8.18 to 8.20.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u

variable {p : ℕ} [Fact p.Prime]

namespace ChartedLogPrism.IsFramed

variable {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] [IsCancelMul P] {θ : P →* R} {N N' N₂' : Type u} (b : GroupBasis P N)
  {x : N' → R} {S : ChartedLogPrism p θ} {σ : Framing x S} (hS : IsFramed σ) (T : CoproductNerve S)
  {F : ChartedLogPrism p θ ⥤ AddCommGrpCat.{u}} (hF : IsCoverAcyclic (toPrism p θ) F)

/-- **The cohomology of the site of log prisms over a chart** is that of the Čech complex of a framed log prism (`proofs.md`, 10.6 (b)). -/
noncomputable def cohomologyEquiv (n : ℕ) : (CechNerve.complex T F).homology n ≃+ Sheaf.H.{u + 1} hF.toSheaf n :=
  (hS.isCechObject b).cohomologyEquiv exists_isCover_isOrientable T hF n

/-- **Independence of the framing** (`proofs.md`, 10.6 (d)). -/
noncomputable def cohomologyEquivOfIsFramed {x₂ : N₂' → R} {S₂ : ChartedLogPrism p θ} {σ₂ : Framing x₂ S₂} (hS₂ : IsFramed σ₂)
    (T₂ : CoproductNerve S₂) (n : ℕ) : (CechNerve.complex T F).homology n ≃+ (CechNerve.complex T₂ F).homology n :=
  (hS.cohomologyEquiv b T hF n).trans (hS₂.cohomologyEquiv b T₂ hF n).symm

end ChartedLogPrism.IsFramed

/-- **The cohomology of the site of log prisms over a ring with a log structure** is that of the Čech complex of a Čech object (`proofs.md`,
10.6 (c)). -/
noncomputable def LogPrismOver.cohomologyEquiv {R : CompleteRing.{u} p}
    {𝓛 : EtaleGeometry.PrelogStructure (SpfCat.structureRing p) (SpfCat.ring R)} {S : LogPrismOver 𝓛} (hS : IsCechObject (toPrism 𝓛) S)
    (T : CoproductNerve S) {F : LogPrismOver 𝓛 ⥤ AddCommGrpCat.{u}} (hF : IsCoverAcyclic (toPrism 𝓛) F) (n : ℕ) :
    (CechNerve.complex T F).homology n ≃+ Sheaf.H.{u + 1} hF.toSheaf n :=
  hS.cohomologyEquiv exists_isCover_isOrientable T hF n

end TauCeti
