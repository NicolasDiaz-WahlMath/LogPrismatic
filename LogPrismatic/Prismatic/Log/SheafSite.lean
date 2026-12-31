/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Equivalence
public import LogPrismatic.Prismatic.Log.SheafEquivalence
public import LogPrismatic.Prismatic.Log.Subcategory
public import LogPrismatic.Prismatic.Log.UnitChart

/-!
# The site and the crystals for log prisms with sheaves

Let `P` be an integral monoid. The equivalence between log prisms with log structures as sheaves and log prisms over a chart commutes with
the functors to bounded prisms. So the pushouts, products, covers and crystals are the same for both categories (`proofs.md`, 8.10 (a)).
In particular the results on framed objects hold for log prisms with sheaves. If the chart takes values in units, the log structures are
trivial, and the category is the category of prisms over `R` (`proofs.md`, 8.12).

## Main results

* The instances of `HasFlatPushouts`, `HasFiniteProducts`, `PreservesFiniteProducts` and `HasEpiProjections`, which give the topology
  `flatTopology (SheafLogPrism.toPrism p θ)`.
* `SheafLogPrism.isEquivalence_restrict_crystal`, and the same for vector bundles and F-crystals: crystals on both categories agree.
* `SheafLogPrism.isUnit`, `SheafLogPrism.isEquivalence_toPrismsOver`: trivial log structures.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20, and Part III, §7.5.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure

open EtalePrism (toPrism isFlat_map)

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R}

namespace SheafLogPrism

/-- The equivalence commutes with the functors to bounded prisms. So a map of log prisms with sheaves is a cover if and only if its image is
a cover. -/
theorem toCharted_comp_toPrism : toCharted p θ ⋙ ChartedLogPrism.toPrism p θ = toPrism p θ := rfl

/-! ### The site -/

section Site

variable [IsCancelMul P]

instance : HasFlatPushouts (toPrism p θ) :=
  (IsClosedUnderFlat.of_essSurj (ChartedLogPrism.toPrism p θ) (toCharted p θ)).hasFlatPushouts

instance : HasFiniteProducts (SheafLogPrism p θ) := ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (toCharted p θ)⟩

instance : PreservesFiniteProducts (toPrismsOver p θ) :=
  inferInstanceAs (PreservesFiniteProducts (toCharted p θ ⋙ ChartedLogPrism.toPrismsOver p θ))

instance : PreservesFiniteProducts (toPrism p θ) := comp_preservesFiniteProducts _ _

instance : HasEpiProjections (toPrism p θ) where
  eq_of_comp_eq {_ _ _ _ _} hπ {_ _ _ _} h := (toCharted p θ).map_injective
    (HasEpiProjections.eq_of_comp_eq (U := ChartedLogPrism.toPrism p θ) (isLimitFanMkObjOfIsLimit (toCharted p θ) _ _ hπ)
      (((toCharted p θ).map_comp _ _).symm.trans ((congrArg _ h).trans ((toCharted p θ).map_comp _ _))))

/-! ### Crystals -/

variable (𝒪 : BoundedPrismCat.{u} p ⥤ CommRingCat.{u})

/-- **Crystals of modules** on log prisms with sheaves and on log prisms over a chart are the same (`proofs.md`, 8.10 (a)). -/
theorem isEquivalence_restrict_crystal :
    (Crystal.restrict (𝒪 := ChartedLogPrism.toPrism p θ ⋙ 𝒪) (toCharted p θ) : _ ⥤ Crystal (toPrism p θ ⋙ 𝒪)).IsEquivalence :=
  Crystal.isEquivalence_restrict_of_isEquivalence (𝒪 := ChartedLogPrism.toPrism p θ ⋙ 𝒪) (toCharted p θ)

/-- **Crystals in vector bundles** on log prisms with sheaves and on log prisms over a chart are the same (`proofs.md`, 8.10 (a)). -/
theorem isEquivalence_restrict_vectorBundle :
    (VectorBundle.restrict (𝒪 := ChartedLogPrism.toPrism p θ ⋙ 𝒪) (toCharted p θ) : _ ⥤ VectorBundle (toPrism p θ ⋙ 𝒪)).IsEquivalence :=
  VectorBundle.isEquivalence_restrict_of_isEquivalence (𝒪 := ChartedLogPrism.toPrism p θ ⋙ 𝒪) (toCharted p θ)

/-- **F-crystals** on log prisms with sheaves and on log prisms over a chart are the same (`proofs.md`, 8.10 (a)). -/
theorem isEquivalence_restrict_fCrystal {L : ChartedLogPrism p θ ⥤ CommRingCat.{u}} (φ : ChartedLogPrism.toPrism p θ ⋙ 𝒪 ⟶ _)
    (α : ChartedLogPrism.toPrism p θ ⋙ 𝒪 ⟶ L) : (FCrystal.restrict (φ := φ) (α := α) (toCharted p θ)).IsEquivalence :=
  FCrystal.isEquivalence_restrict_of_isEquivalence (toCharted p θ) φ α

end Site

/-! ### Trivial log structures -/

section Unit

variable (hθ : ∀ q, IsUnit (θ q))
include hθ

/-- If the chart takes values in units, all sections of the log structure are units (`proofs.md`, 8.12). So the log structure is the sheaf of
units of the structure sheaf. -/
theorem isUnit (X : SheafLogPrism p θ) (B : EtalePrism X.base.right) (x : X.log.monoid.obj B) : IsUnit x :=
  X.isChart_lifts.isAssociated.isUnit (fun B m ↦ (ChartedLogPrism.isUnit_str hθ (toChartedObj X) m).map ((ring p).map B.str).hom) B x

/-- **Trivial log structures give the theory without log structures** (`proofs.md`, 8.12). -/
theorem isEquivalence_toPrismsOver [IsCancelMul P] : (toPrismsOver p θ).IsEquivalence :=
  have := ChartedLogPrism.isEquivalence_toPrismsOver (p := p) hθ
  inferInstanceAs (toCharted p θ ⋙ ChartedLogPrism.toPrismsOver p θ).IsEquivalence

end Unit

end SheafLogPrism

end TauCeti
