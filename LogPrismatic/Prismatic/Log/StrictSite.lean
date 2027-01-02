/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.SiteLogCharts
public import LogPrismatic.Prismatic.Etale.PrelogPrismChart
public import LogPrismatic.Prismatic.Log.FunctorChart
public import LogPrismatic.Prismatic.Log.LogPrismOverSite

/-!
# The strict log prismatic site

Let `M` be a log structure on the affine étale site of `X`. The opposite of the strict site of Du, Liu, Moon and Shimizu is the category of the log prisms
over `(X, M)` with the following properties: the log structure is saturated, it comes from a prelog prism, and the map to `(X, M)` has charts by finitely
generated saturated monoids étale locally.

If `M` has such charts étale locally on `X`, then the first and the third property always hold, and the second one says that the log structure has a
chart by an integral monoid. So the strict site is the full subcategory of log prisms over `(X, 𝓛)` from `LogPrismatic.Prismatic.Log.FunctorChart`, and it
has the same crystals as the category of all log prisms (`proofs.md`, 11.14).

## Main definitions

* `LogPrismOverSite.strictSite M`.
* `LogPrismOverSite.strictSiteFunctor N`: the functor from the log prisms over `(X, 𝓛)` with a global chart to the strict site.

## Main results

* `LogPrismOverSite.strictSite_iff`.
* `LogPrismOverSite.isEquivalence_strictSiteFunctor`.
* `LogPrismOverSite.isEquivalence_restrict_strictSite`, and the same for vector bundles and F-crystals.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.

## References

* H. Du, T. Liu, Y. S. Moon, K. Shimizu, *Log prismatic F-crystals and purity*, 2.3, 3.2 and 3.3.
* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037, 3.3 and 4.6.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure EtaleGeometry.EtalePoints FormalFunctor

open SpfCat (structureRing ofPrism)

variable {p : ℕ} [Fact p.Prime]

/-- **Saturation can be tested modulo `I`** (`proofs.md`, 8.10 (b)). -/
theorem EtaleGeometry.PrelogStructure.IsLogStructure.isSaturated_of_reduction {A : BoundedPrismCat.{u} p} {L : PrelogStructure (ring p) A} (hL : L.IsLogStructure)
    (hc : ∀ B, IsCancelMul (L.monoid.obj B)) (h : L.reduction.IsSaturated) : L.IsSaturated := fun B ↦ by
  refine ⟨hc B, fun {n} hn {x y} hxy ↦ ?_⟩
  obtain ⟨z, hz⟩ := (h B).dvd_of_pow_dvd_pow hn (x := L.toReduction B x) (y := L.toReduction B y) (by
    simpa only [map_pow] using map_dvd (L.toReduction B) hxy)
  obtain ⟨z, rfl⟩ := L.toReduction_surjective B z
  obtain ⟨v, -, hv⟩ := hL.exists_eq_mul (x := y * z) (y := x) ((map_mul _ _ _).trans hz.symm)
  exact ⟨v * z, by rw [hv, mul_left_comm]⟩

variable {X : FormalFunctor.{u} p} {𝔼 : EtalePoints X.onSpf}

namespace LogPrismOverSite

variable (M : SiteLog 𝔼 (structureRing p))

/-- **The strict site** (its opposite, in our convention), as a property of log prisms over `(X, M)` (`proofs.md`, 11.14). -/
def strictSite : ObjectProperty (LogPrismOverSite M) := fun Z ↦ Z.log.IsSaturated ∧ IsFromPrelogPrism Z.deltaLog ∧
  M.HasLocalCharts (fun P _ ↦ IsFsMonoid P) (T := (ofPrism p).obj Z.base.obj) Z.base.val

variable {M} [EssentiallySmall.{u} 𝔼.Site] (hM : ∀ {T : SpfCat.{u} p} (t : X.onSpf.obj T), M.HasLocalCharts (fun P _ ↦ IsFsMonoid P) t)
include hM

/-- **The conditions of the strict site**: if `M` is fine and saturated, they say that there is a global chart. -/
theorem strictSite_iff (Z : LogPrismOverSite M) : strictSite M Z ↔ Z.log.HasIntegralChart := by
  refine ⟨fun h ↦ (isFromPrelogPrism_iff Z.isCancelMul Z.deltaLog).mp h.2.1, fun h ↦
    ⟨Z.isLogStructure.isSaturated_of_reduction Z.isCancelMul ?_, (isFromPrelogPrism_iff Z.isCancelMul Z.deltaLog).mpr h, hM _⟩⟩
  obtain ⟨ι, hι, D, c, hc, H⟩ := hM (T := (ofPrism p).obj Z.base.obj) Z.base.val
  exact Z.isInverseImageAt.isSaturated ⟨ι, hι, D, c, hc, fun i ↦ by
    obtain ⟨z, a, ha, h⟩ := H i; exact ⟨z, a, ha, h.mono fun P _ h ↦ h.isSaturatedMonoid⟩⟩

variable (N : M.InverseImages)

theorem isLocallyCharted_family : N.family.IsLocallyCharted := fun t ↦ by
  obtain ⟨ι, hι, D, c, hc, H⟩ := (hM t).exists_hasChartIn (N.isInverseImageAt t)
  choose L' h hh hL using H
  exact isLocallyCharted_of_cover (N.family.isLogStructure t) hc hh fun i ↦
    HasIntegralChart.isLocallyCharted ((hL i).mono fun P _ h ↦ h.isSaturatedMonoid.isCancelMul)

theorem hasGlobalChart_iff_strictSite (Z : LogPrismOverFunctor N.family) :
    LogPrismOverFunctor.hasGlobalChart N.family Z ↔ strictSite M ((ofFamily N).obj Z) := (strictSite_iff hM ((ofFamily N).obj Z)).symm

theorem isClosedUnderIsomorphisms_strictSite : (strictSite M).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ (strictSite_iff hM _).mpr (((strictSite_iff hM _).mp h).of_isInverseImage (isInverseImage_log e.hom))⟩

/-- The functor from the log prisms over `(X, 𝓛)` with a global chart to the strict site. -/
noncomputable def strictSiteFunctor : (LogPrismOverFunctor.hasGlobalChart N.family).FullSubcategory ⥤ (strictSite M).FullSubcategory :=
  liftProperty (ofFamily N) (hasGlobalChart_iff_strictSite hM N)

/-- **The strict site is the category of log prisms over `(X, 𝓛)` with a global chart** (`proofs.md`, 11.14). -/
theorem isEquivalence_strictSiteFunctor : (strictSiteFunctor hM N).IsEquivalence :=
  have := isEquivalence_ofFamily N
  have := isClosedUnderIsomorphisms_strictSite hM
  isEquivalence_liftProperty _ _

/-! ### Crystals -/

/-- **Crystals on the strict site** are crystals on the category of all log prisms over `(X, M)` (`proofs.md`, 11.14), for modules over the rings
`A / ((p) + I) ^ n`. -/
theorem isEquivalence_restrict_strictSite (n : ℕ) :
    (Crystal.restrict (𝒪 := ((adicIdeal p).restrict (toPrism M)).level n) (strictSite M).ι).IsEquivalence := by
  obtain ⟨N⟩ := M.nonempty_inverseImages
  have := isEquivalence_ofFamily N
  have := isClosedUnderIsomorphisms_strictSite hM
  exact Crystal.isEquivalence_restrict_of_property (ofFamily N) (hasGlobalChart_iff_strictSite hM N)
    (LogPrismOverFunctor.isEquivalence_restrict_hasGlobalChart (isLocallyCharted_family hM N) n)

/-- **Vector bundles on the strict site** are vector bundles on the category of all log prisms over `(X, M)` (`proofs.md`, 11.14). -/
theorem isEquivalence_restrict_vectorBundle_strictSite : (VectorBundle.restrict (𝒪 := toPrism M ⋙ ring p) (strictSite M).ι).IsEquivalence := by
  obtain ⟨N⟩ := M.nonempty_inverseImages
  have := isEquivalence_ofFamily N
  have := isClosedUnderIsomorphisms_strictSite hM
  exact VectorBundle.isEquivalence_restrict_of_property (ofFamily N) (hasGlobalChart_iff_strictSite hM N)
    (LogPrismOverFunctor.isEquivalence_restrict_vectorBundle_hasGlobalChart (isLocallyCharted_family hM N))

/-- **F-crystals on the strict site** are F-crystals on the category of all log prisms over `(X, M)` (`proofs.md`, 11.14). -/
theorem isEquivalence_restrict_fCrystal_strictSite : (FCrystal.restrict (φ := Functor.whiskerLeft (toPrism M) (frobenius p))
    (α := Functor.whiskerLeft (toPrism M) (toAwayRing p)) (strictSite M).ι).IsEquivalence := by
  obtain ⟨N⟩ := M.nonempty_inverseImages
  have := isEquivalence_ofFamily N
  have := isClosedUnderIsomorphisms_strictSite hM
  exact FCrystal.isEquivalence_restrict_of_property (ofFamily N) (hasGlobalChart_iff_strictSite hM N)
    (LogPrismOverFunctor.isEquivalence_restrict_fCrystal_hasGlobalChart (isLocallyCharted_family hM N))

end LogPrismOverSite

end TauCeti
