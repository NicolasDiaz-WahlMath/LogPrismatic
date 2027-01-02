/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Cohomology.Crystal
public import LogPrismatic.Prismatic.Log.CechObjectCover
public import LogPrismatic.Prismatic.Log.ChangeOfChart
public import LogPrismatic.Prismatic.Log.Subcategory

/-!
# Log prismatic cohomology and framed log prisms

The Čech theorem for the two categories of log prisms (`proofs.md`, 10.6): log prisms over a chart `P → R`, where framed log prisms are Čech
objects, and log prisms over a ring with a log structure on its étale site, where products of framed log prisms on the pieces of an étale cover
are Čech objects, see `LogPrismOver.exists_isCechObject_of_isFramed`. For the trivial chart this is prismatic cohomology.

## Main results

* `ChartedLogPrism.IsFramed.cohomologyEquiv`: the cohomology in terms of a framed log prism.
* `ChartedLogPrism.IsFramed.cohomologyEquivOfIsFramed`: two framed log prisms give complexes with the same cohomology.
* `ChartedLogPrism.IsFramed.cohomologyEquivRestrict`: independence of the chart.
* `ChartedLogPrism.IsFramed.cohomologyEquivOfIsClosedUnderFlat`: a full subcategory that is closed under flat maps and contains `S`.
* `LogPrismOver.cohomologyEquiv`: the cohomology in terms of a Čech object, for a log structure on the étale site.

## Tau Ceti

Roadmap PrismaticCohomology, Part IV, §§8.18 to 8.20.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v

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

/-- **Independence of the chart** (`proofs.md`, 10.6 (d)): a strict map of charts of the same ring gives the same cohomology. -/
noncomputable def cohomologyEquivRestrict {R' : CommRingCat.{u}} {P' : Type u} [CommMonoid P'] [IsCancelMul P'] {θ' : P' →* R'} {r : R ⟶ R'}
    [IsIso r] {j : P →* P'} {w : θ'.comp j = (r.hom : R →* R').comp θ} (H : IsStrict (r.hom : R →* R') j w)
    (hF' : IsCoverAcyclic (toPrism p θ') (restrict w ⋙ F)) (n : ℕ) : Sheaf.H.{u + 1} hF'.toSheaf n ≃+ Sheaf.H.{u + 1} hF.toSheaf n :=
  have := ChartedLogPrism.isEquivalence_restrict (p := p) H
  let e := (restrict (p := p) w).objObjPreimageIso S
  IsCechObject.cohomologyEquivOfIsEquivalence exists_isCover_isOrientable hF (restrict w) exists_isCover_isOrientable
    ((hS.isCechObject b).of_isEquivalence (restrict w) e) ((hS.isCechObject b).of_isEquivalence (𝟭 _) e) hF' n

/-- **Full subcategories** (`proofs.md`, 10.6 (d)): if `𝒟` is closed under flat maps, contains a framed log prism and has only log prisms with
a principal ideal, then its cohomology is that of all log prisms over the chart. -/
noncomputable def cohomologyEquivOfIsClosedUnderFlat {𝒟 : Type (u + 1)} [Category.{v} 𝒟] {G : 𝒟 ⥤ ChartedLogPrism p θ} [G.Full] [G.Faithful]
    (hG : IsClosedUnderFlat (toPrism p θ) G) (hO : ∀ X, (G.obj X).IsOrientable) [HasFlatPushouts (G ⋙ toPrism p θ)]
    [Limits.HasFiniteProducts 𝒟] [Limits.PreservesFiniteProducts (G ⋙ toPrism p θ)] [HasEpiProjections (G ⋙ toPrism p θ)] {S : 𝒟}
    {σ : Framing x (G.obj S)} (hS : IsFramed σ) (hF' : IsCoverAcyclic (G ⋙ toPrism p θ) (G ⋙ F)) (n : ℕ) :
    Sheaf.H.{max (u + 1) v} hF'.toSheaf n ≃+ Sheaf.H.{u + 1} hF.toSheaf n :=
  have hS' : IsCechObject (G ⋙ toPrism p θ) S :=
    { isOrientable := hS.isOrientable
      exists_coproduct := fun Y hY ↦
        let ⟨C, f, g, hf, h⟩ := hS.exists_coproduct_obj b hG Y hY
        ⟨C, f, g, hf, fun Z k k' ↦
          let ⟨l, ⟨h1, h2⟩, h3⟩ := h (G.obj Z) (G.map k) (G.map k')
          ⟨G.preimage l, ⟨G.map_injective (by rw [G.map_comp, G.map_preimage, h1]), G.map_injective (by rw [G.map_comp, G.map_preimage, h2])⟩,
            fun m ⟨h4, h5⟩ ↦ G.map_injective (by rw [G.map_preimage, ← h3 (G.map m) ⟨by rw [← h4, G.map_comp], by rw [← h5, G.map_comp]⟩])⟩⟩ }
  IsCechObject.cohomologyEquivOfFunctor exists_isCover_isOrientable hF G
    (fun Y ↦ ⟨Y, 𝟙 Y, (prismCover _).id_mem Y, hO Y⟩) hS' (hS.isCechObject b) hF' hS'.coproductNerve
    (fun m Z a ↦ (hS.existsUnique_of_selfCoproduct b hG fun Z k ↦ hS'.coproductNerve.existsUnique k fun _ _ ↦ trivial).2 Z a) n

end ChartedLogPrism.IsFramed

/-- **The cohomology of the site of log prisms over a ring with a log structure** is that of the Čech complex of a Čech object (`proofs.md`,
10.6 (c)). -/
noncomputable def LogPrismOver.cohomologyEquiv {R : CompleteRing.{u} p}
    {𝓛 : EtaleGeometry.PrelogStructure (SpfCat.structureRing p) (SpfCat.ring R)} {S : LogPrismOver 𝓛} (hS : IsCechObject (toPrism 𝓛) S)
    (T : CoproductNerve S) {F : LogPrismOver 𝓛 ⥤ AddCommGrpCat.{u}} (hF : IsCoverAcyclic (toPrism 𝓛) F) (n : ℕ) :
    (CechNerve.complex T F).homology n ≃+ Sheaf.H.{u + 1} hF.toSheaf n :=
  hS.cohomologyEquiv exists_isCover_isOrientable T hF n

end TauCeti
