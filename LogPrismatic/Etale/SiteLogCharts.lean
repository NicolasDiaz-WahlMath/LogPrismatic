/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.PointCover
public import LogPrismatic.Etale.PointEquivalence
public import LogPrismatic.Etale.Saturated

/-!
# Integral and locally charted log structures on the affine étale site

Let `Y` be a functor with étale points, `𝓛` a log structure on `Y` and `M` the corresponding log structure on the affine étale site of `Y`. Then `𝓛` is
integral if and only if `M` is, and `𝓛` is locally charted if and only if `M` is (`proofs.md`, 11.13).

## Main definitions

* `EtaleGeometry.EtalePoints.SiteLog.IsIntegral`, `EtaleGeometry.EtalePoints.SiteLog.IsLocallyCharted`.
* `EtaleGeometry.EtalePoints.SiteLog.HasLocalCharts M C t`: étale locally the point `t` factors through étale points on which `M` has a chart by a monoid
  with the property `C`.

## Main results

* `EtaleGeometry.EtalePoints.isIntegral_toSiteLog_iff`, `EtaleGeometry.EtalePoints.isLocallyCharted_toSiteLog_iff`.
* `EtaleGeometry.EtalePoints.isLocallyCharted_of_isPointCover`: it is enough to have charts on a family of étale points that covers `Y`.
* `EtaleGeometry.EtalePoints.SiteLog.HasLocalCharts.exists_hasChartIn`: the inverse image of `M` along `t` has these charts étale locally.

## Tau Ceti

Roadmap CrystallineCohomology, CR.5:log-algebra.1, together with `LogPrismatic.Etale.LogStructure`.
-/

@[expose] public section

universe u w

open CategoryTheory

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜]

namespace EtalePoints

open PrelogStructure

variable {Y : 𝒜 ⥤ Type w} {𝔼 : EtalePoints Y} {𝒪 : 𝒜 ⥤ CommRingCat.{u}}

/-- **Integral log structures** on the affine étale site. -/
def SiteLog.IsIntegral (M : SiteLog 𝔼 𝒪) : Prop := ∀ z : 𝔼.Site, IsCancelMul (M.monoid.obj z)

/-- **Locally charted log structures** on the affine étale site: there are charts by integral monoids étale locally on every étale point. -/
def SiteLog.IsLocallyCharted (M : SiteLog 𝔼 𝒪) : Prop := ∀ z : 𝔼.Site, (M.atPoint z).IsLocallyCharted

variable {𝓛 : LogFamily 𝒪 Y}

/-- A log structure on `Y` is integral if and only if the log structure on the affine étale site is. -/
theorem isIntegral_toSiteLog_iff [IsEtaleSheaf 𝒪] : (toSiteLog 𝔼 𝓛).IsIntegral ↔ 𝓛.IsIntegral := by
  refine ⟨fun h ↦ IsPointCover.isIntegral (isPointCover_id 𝔼) fun z B ↦ ?_, fun h z ↦ h z.pt (self z.src)⟩
  have h1 : IsCancelMul (((toSitePrelog 𝔼 𝓛).atPoint z).monoid.obj B) := h ((under z).obj B)
  exact Function.Injective.isCancelMul ((atPointIso 𝓛 z).app B).commMonCatIsoToMulEquiv (MulEquiv.injective _) (map_mul _)

variable [IsEtaleSheaf 𝒪] [EssentiallySmall.{u} 𝔼.Site]

/-- At an étale point the log structure on the affine étale site is the log structure on `Y`. -/
theorem isInverseImage_restrict_pointHom_self (z : 𝔼.Site) :
    IsInverseImage (L := (toSiteLog 𝔼 𝓛).atPoint z) (L' := 𝓛.log z.pt) ((pointHom 𝓛 z.pt).restrict (Y.map_id_apply _ _)) :=
  (isInverseImageAt_pointHom 𝓛 z.pt).restrict _

/-- **Charts on a cover by étale points** make the log structure on `Y` locally charted (`proofs.md`, 11.13). -/
theorem isLocallyCharted_of_isPointCover {J : Type*} {z : J → 𝔼.Site} (hz : IsPointCover z) (h : ∀ j, ((toSiteLog 𝔼 𝓛).atPoint (z j)).IsLocallyCharted) :
    𝓛.IsLocallyCharted :=
  hz.isLocallyCharted fun j ↦ (h j).of_isInverseImage ((toSiteLog 𝔼 𝓛).isLogStructure _) (isInverseImage_restrict_pointHom_self (z j))

/-- A log structure on `Y` is locally charted if and only if the log structure on the affine étale site is. -/
theorem isLocallyCharted_toSiteLog_iff : (toSiteLog 𝔼 𝓛).IsLocallyCharted ↔ 𝓛.IsLocallyCharted := by
  refine ⟨isLocallyCharted_of_isPointCover (isPointCover_id 𝔼), fun h z ↦ ?_⟩
  exact (h z.pt).of_isInverseImage (𝓛.isLogStructure _)
    ((isInverseImage_id (𝓛.isLogStructure _)).postcomp_iso ((toSiteLog 𝔼 𝓛).isLogStructure z) (atPointIso 𝓛 z) (atPointIso_strHom 𝓛 z))

/-! ### Local charts at a point -/

namespace SiteLog

variable {M : SiteLog 𝔼 𝒪} {C : ∀ (P : Type u) [CommMonoid P], Prop} {T : 𝒜} {t : Y.obj T}

variable (M C t) in
/-- **Local charts of `M` at a point `t`** (`proofs.md`, 11.14): étale locally on `T` the point `t : T → Y` factors through étale points on which `M` has a
chart by a monoid with the property `C`. -/
def HasLocalCharts : Prop := ∃ (ι : Type) (_ : Finite ι) (D : ι → 𝒜) (c : ∀ i, T ⟶ D i), IsEtaleCover c ∧
  ∀ i, ∃ (z : 𝔼.Site) (a : z.src ⟶ D i), Y.map a z.pt = Y.map (c i) t ∧ (M.atPoint z).HasChartIn C

omit [IsEtaleSheaf 𝒪] [EssentiallySmall.{u} 𝔼.Site] in
/-- If `M` has charts on a family of étale points that covers `Y`, then it has local charts at every point. -/
theorem hasLocalCharts_of_isPointCover {J : Type*} {z : J → 𝔼.Site} (hz : IsPointCover z) (h : ∀ j, (M.atPoint (z j)).HasChartIn C) :
    M.HasLocalCharts C t := by
  obtain ⟨ι, hι, D, c, hc, H⟩ := hz t
  exact ⟨ι, hι, D, c, hc, fun i ↦ by obtain ⟨j, a, ha⟩ := H i; exact ⟨z j, a, ha, h j⟩⟩

/-- **The inverse image of `M` along `t` has the local charts of `M`.** So a chart of `M` is a chart of both sides of the homomorphism. -/
theorem HasLocalCharts.exists_hasChartIn (H : M.HasLocalCharts C t) {L : PrelogStructure 𝒪 T} {m : PointHom t M.monoid L.monoid} (hm : IsInverseImageAt m) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → 𝒜) (c : ∀ i, T ⟶ D i), IsEtaleCover c ∧
      ∀ i, ∃ (L' : PrelogStructure 𝒪 (D i)) (h : HomOver (c i) L.monoid L'.monoid), IsInverseImage h ∧ L'.HasChartIn C := by
  obtain ⟨ι, hι, D, c, hc, H⟩ := H
  obtain ⟨N⟩ := M.nonempty_inverseImages
  obtain ⟨s, ⟨h1, h2⟩, -⟩ := (N.isInverseImageAt t).existsUnique (𝟙 T) (Y.map_id_apply T t) hm.isLogStructure m hm.isOver
  have hs : IsInverseImage s := isInverseImage_of_comp (N.isInverseImageAt t) hm _ h1 h2
  refine ⟨ι, hι, D, c, hc, fun i ↦ ?_⟩
  obtain ⟨z, a, ha, hz⟩ := H i
  obtain ⟨h, hh, -⟩ := hs.exists_factor (Category.id_comp (c i)) (N.family.isInverseImage (c i) rfl)
  exact ⟨_, h, hh, hz.of_isInverseImage ((N.isInverseImageAt _).restrict ha)⟩

/-- Inverse images of log structures with saturated local charts are saturated. -/
theorem IsInverseImageAt.isSaturated {L : PrelogStructure 𝒪 T} {m : PointHom t M.monoid L.monoid} (hm : IsInverseImageAt m)
    (H : M.HasLocalCharts (fun P _ ↦ IsSaturatedMonoid P) t) : L.IsSaturated := by
  obtain ⟨ι, _, D, c, hc, H⟩ := H.exists_hasChartIn hm
  choose L' h hh hL using H
  exact isSaturated_of_cover hm.isLogStructure hc hh fun i ↦ (hL i).isSaturated

end SiteLog

end EtalePoints

end EtaleGeometry

end TauCeti
