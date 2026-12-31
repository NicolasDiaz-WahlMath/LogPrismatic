/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Site
public import TauCeti.RingTheory.Prismatic.Site.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism

/-!
# Comparison with Tau Ceti's site of bounded prisms

Tau Ceti has the flat topology on the category of all bounded prisms (`TauCeti.BoundedPrismCat.flatTopology`). The topology
`TauCeti.flatTopology U` of this package is defined for categories with a functor `U` to bounded prisms, for example for prisms over a
ring and for log prisms. For the identity functor both are the same (`proofs.md`, 5.5).

## Main results

* `TauCeti.BoundedPrismCat.isCover_lift_iff_jointlyFaithfullyFlat`: the finite covering families are the same.
* `TauCeti.flatTopology_id`: the topologies are the same.

## Tau Ceti

Roadmap PrismaticCohomology, §1.1.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

theorem BoundedPrismCat.isCover_lift_iff_jointlyFaithfullyFlat {ι : Type} [Finite ι] {X : BoundedPrismCat.{u} p}
    {Y : ι → BoundedPrismCat.{u} p} (f : ∀ i, X ⟶ Y i) :
    isCover p (lift f) ↔ Prism.Hom.JointlyFaithfullyFlat fun i ↦ (f i).hom := by
  rw [isCover_lift_iff, Prism.Hom.jointlyFaithfullyFlat_iff_forall_isMaximal]
  refine and_congr_right fun _ ↦ ⟨fun h 𝔪 h𝔪 ↦ ?_, fun h J _ hJ ↦ ?_⟩
  · by_contra! H
    exact h𝔪.ne_top (h 𝔪 (X.prism.isDerivedComplete.le_jacobson.trans (Ring.jacobson_le_of_isMaximal 𝔪)) H)
  · by_contra H
    obtain ⟨𝔪, h𝔪, hJ𝔪⟩ := J.exists_le_maximal H
    obtain ⟨i, hi⟩ := h 𝔪 h𝔪
    exact hi (top_le_iff.mp ((hJ i).ge.trans (Ideal.map_mono hJ𝔪)))

instance : HasFlatPushouts (𝟭 (BoundedPrismCat.{u} p)) where
  exists_isPushout f g hf := by
    obtain ⟨B, h, i, sq, -⟩ := BoundedPrismCat.exists_isPushout f g hf
    exact ⟨B, h, i, sq, sq⟩

/-- **The flat topology on all bounded prisms** is the one of Tau Ceti. -/
theorem flatTopology_id : flatTopology (𝟭 (BoundedPrismCat.{u} p)) = BoundedPrismCat.flatTopology p := by
  refine le_antisymm (fun X S hS ↦ ?_) (BoundedPrismCat.flatTopology_le_iff.mpr fun X ι _ Y f hf ↦ ?_)
  · obtain ⟨ι, _, Y, f, hf, hc⟩ := mem_flatTopology_iff.mp hS
    refine GrothendieckTopology.superset_covering _ ?_
      (BoundedPrismCat.ofArrows_mem_flatTopology ((BoundedPrismCat.isCover_lift_iff_jointlyFaithfullyFlat f).mp hc))
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact hf i
  · exact mem_flatTopology_iff.mpr ⟨ι, inferInstance, Y, f, fun i ↦ Sieve.ofArrows_mk _ _ i,
      (BoundedPrismCat.isCover_lift_iff_jointlyFaithfullyFlat f).mpr hf⟩

end TauCeti
