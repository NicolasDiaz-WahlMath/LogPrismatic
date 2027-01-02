/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.ChartedSite
public import LogPrismatic.Prismatic.Log.FramedCover
public import LogPrismatic.Prismatic.SiteUnder

/-!
# Log prisms over a chart and a base log prism

Let `(R₀, P₀) → (R, P)` be a map of charts and `B` a log prism over `(R₀, P₀)`. We define the category of log prisms over `(R, P)` with a map
from `B`, and its topology (`proofs.md`, 10.8).

## Main definitions

* `TauCeti.RelativeLogPrism w B`: log prisms `X` over `(R, P)` with a map from `B` to the restriction of `X` to `(R₀, P₀)`.
* `TauCeti.RelativeLogPrism.toPrism`: the functor to bounded prisms. The topology is `flatTopology (toPrism w B)`.

## Main results

* Restriction along a map of charts preserves finite products. So the relative category has finite products and pushouts along flat maps.
* `TauCeti.RelativeLogPrism.isEquivalence_toCharted`: the relative category for an initial `B`.

## Tau Ceti

Roadmap PrismaticCohomology, Part IV, §8.18.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {R₀ R : CommRingCat.{u}} {P₀ P : Type u} [CommMonoid P₀] [CommMonoid P] {θ₀ : P₀ →* R₀} {θ : P →* R}
  {r : R₀ ⟶ R} {j : P₀ →* P} (w : θ.comp j = (r.hom : R₀ →* R).comp θ₀)

namespace ChartedLogPrism

/-- **Restriction along a map of charts preserves finite products.** -/
instance preservesFiniteProducts_restrict : PreservesFiniteProducts (restrict (p := p) w) := ⟨fun n ↦ ⟨fun {K} ↦ by
  let X : Fin n → ChartedLogPrism p θ := K.obj ∘ Discrete.mk
  let Y : Fin n → ChartedLogPrism p θ₀ := fun i ↦ (restrict w).obj (X i)
  let l : (restrict w).obj (pi X) ⟶ pi Y := lift fun i ↦ (restrict w).map (piProj X i)
  have hl : IsIso l := by
    rw [isIso_iff]
    have h : IsIso ((PrismsOver.toPrism p R₀).map (Hom.base l)) := by
      have h1 : (PrismsOver.toPrism p R₀).map (Hom.base l) = 𝟙 _ := BoundedPrismCat.hom_ext
        ((RingHom.ext fun _ ↦ rfl : PrismsOver.ringHom (Hom.base l) = .id _).trans (PrismCat.id_toRingHom _).symm)
      rw [h1]
      exact IsIso.id _
    exact isIso_of_reflects_iso _ (PrismsOver.toPrism p R₀)
  have hl' (i) : l ≫ piProj Y i = (restrict w).map (piProj X i) :=
    hom_ext (PrismsOver.lift_proj (fun i ↦ (Y i).base) (fun i ↦ Hom.base ((restrict w).map (piProj X i))) i) rfl
  have h1 : PreservesLimit (Discrete.functor X) (restrict (p := p) w) := by
    refine preservesLimit_of_preserves_limit_cone (isLimitPi X) ((isLimitMapConeFanMkEquiv _ _ _).symm ?_)
    exact (isLimitPi Y).ofIsoLimit (Fan.ext (c₁ := Fan.mk (pi Y) (piProj Y))
      (c₂ := Fan.mk ((restrict w).obj (pi X)) fun i ↦ (restrict w).map (piProj X i)) (asIso l).symm fun i ↦ (IsIso.eq_inv_comp l).mpr (hl' i))
  exact preservesLimit_of_iso_diagram _ (Discrete.natIsoFunctor (F := K)).symm⟩⟩

end ChartedLogPrism

/-- **Log prisms over a chart `(R, P)` with a map from a log prism `B`** over `(R₀, P₀)` (`proofs.md`, 10.8). -/
abbrev RelativeLogPrism (B : ChartedLogPrism p θ₀) := StructuredArrow B (ChartedLogPrism.restrict (p := p) w)

namespace RelativeLogPrism

variable (B : ChartedLogPrism p θ₀)

/-- The functor to log prisms over the chart. -/
abbrev toCharted : RelativeLogPrism w B ⥤ ChartedLogPrism p θ := StructuredArrow.proj B _

/-- The functor to bounded prisms. -/
abbrev toPrism : RelativeLogPrism w B ⥤ BoundedPrismCat.{u} p := toCharted w B ⋙ ChartedLogPrism.toPrism p θ

/-- The properties that the flat topology needs. -/
example : HasFlatPushouts (toPrism w B) ∧ HasFiniteProducts (RelativeLogPrism w B) ∧ HasEpiProjections (toPrism w B) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

noncomputable example : PreservesFiniteProducts (toPrism w B) := inferInstance

/-- Every object has a cover whose prism has a principal ideal. -/
theorem exists_isCover_isOrientable (Y : RelativeLogPrism w B) : ∃ (C : RelativeLogPrism w B) (f : Y ⟶ C),
    prismCover (toPrism w B) f ∧ ((toPrism w B).obj C).prism.IsOrientable :=
  exists_isCover_isOrientable_structuredArrow _ B _ ChartedLogPrism.exists_isCover_isOrientable Y

variable {B} in
/-- **The relative category for an initial object** `B` is the category of all log prisms over the chart (`proofs.md`, 10.8). -/
theorem isEquivalence_toCharted (hB : IsInitial B) : (toCharted w B).IsEquivalence := isEquivalence_proj_of_isInitial _ hB

end RelativeLogPrism

end TauCeti
