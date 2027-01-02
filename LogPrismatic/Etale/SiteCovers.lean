/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.PointCover

/-!
# The coverings of the affine étale site of a functor

Let `Y` be a functor with a class of étale points. The coverings of its affine étale site are the finite étale covers. We show that a functor on the site is a
sheaf if and only if its restriction to the étale site of every étale point is a sheaf (`proofs.md`, 11.11 (c)). So a log structure on the affine étale site
in the sense of `EtalePoints.SiteLog` is a sheaf of monoids with a homomorphism to the sheaf of rings whose values are log rings.

## Main definitions

* `EtaleGeometry.EtalePoints.covers 𝔼`: the coverings.

## Main results

* `EtaleGeometry.EtalePoints.isMonoidSheaf_iff`: the sheaf condition.
* `EtaleGeometry.EtalePoints.forall_isLogStructure_iff`: the description of log structures.

## Tau Ceti

Together with `LogPrismatic.Etale.Geometry`.
-/

@[expose] public section

universe u w

open CategoryTheory Opposite

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜]

theorem isEtaleCover_id (T : 𝒜) : IsEtaleCover fun _ : Unit ↦ 𝟙 T where
  isEt _ := isEt_of_isIso _
  eq_top J hJ := by
    have h := hJ ()
    rwa [red.map_id, CommRingCat.hom_id, Ideal.map_id] at h

namespace EtalePoints

variable {Y : 𝒜 ⥤ Type w} {𝔼 : EtalePoints Y}

variable (𝔼) in
/-- **The coverings of the affine étale site**: finite families of maps that are jointly surjective. -/
def covers : CoveringFamilies 𝔼.Site where
  IsCovering f := IsEtaleCover fun i ↦ Site.base (f i)
  isCovering_id z := isEtaleCover_id z.src
  isCovering_sigma hf _ _ _ _ hg := hf.trans hg
  exists_baseChange {ι _ z z' w f} hf g := by
    obtain ⟨C, c, k, hc, sq⟩ := hf.exists_isPushout (Site.base g)
    have h1 (i : ι) : Y.map (k i) (w i).pt = Y.map (c i) z'.pt := by
      rw [← Site.map_pt (f i), ← Site.map_pt g, ← Y.map_comp_apply, ← Y.map_comp_apply, (sq i).w]
    exact ⟨fun i ↦ .mk (Y.map (c i) z'.pt) (𝔼.mem_map (hc.isEt i) z'.property), fun i ↦ Site.homMk (k i) (h1 i), fun i ↦ Site.homMk (c i) rfl,
      fun i ↦ Site.hom_ext (sq i).w, hc⟩

theorem covers_isCovering_iff {ι : Type} [Finite ι] {z : 𝔼.Site} {w : ι → 𝔼.Site} {f : ∀ i, z ⟶ w i} :
    𝔼.covers.IsCovering f ↔ IsEtaleCover fun i ↦ Site.base (f i) := Iff.rfl

instance (z : 𝔼.Site) : (under z).Faithful where
  map_injective h := EtaleGeometry.hom_ext (congrArg Site.base h)

/-- Maps under `z` between objects that are étale over `z` come from maps of these objects. -/
theorem exists_under_map {z : 𝔼.Site} {B C : Et z.src} (g : (under z).obj B ⟶ (under z).obj C) (h : toUnder z B ≫ g = toUnder z C) :
    ∃ f : B ⟶ C, (under z).map f = g :=
  ⟨homMk (Site.base g) (congrArg Site.base h), Site.hom_ext (map_homMk _ _)⟩

variable {F : 𝔼.Site ⥤ CommMonCat.{u}}

/-- An étale point is isomorphic to the point given by the final object of its étale site. -/
noncomputable def selfIso (z : 𝔼.Site) : z ≅ (under z).obj (self z.src) where
  hom := toUnder z (self z.src)
  inv := Site.homMk (retr z.src) (by rw [← Y.map_comp_apply, ofBase_retr, Y.map_id_apply])
  hom_inv_id := Site.hom_ext (ofBase_retr z.src)
  inv_hom_id := Site.hom_ext (retr_ofBase z.src)

/-- **The sheaf condition** can be checked on the étale sites of the étale points (`proofs.md`, 11.11 (c)). -/
theorem isMonoidSheaf_iff : IsMonoidSheaf 𝔼.covers F ↔ ∀ z : 𝔼.Site, IsMonoidSheaf (EtaleGeometry.covers z.src) (under z ⋙ F) := by
  refine ⟨fun h z {ι _ B C} f hf s hs ↦ ?_, fun h {ι _ z w} f hf s hs ↦ ?_⟩
  · refine h (fun i ↦ (under z).map (f i)) (isEtaleCover_of_isCovering hf) s fun i j W a b e ↦ ?_
    obtain ⟨D, e', he'⟩ := exists_under (toUnder z B ≫ (under z).map (f i) ≫ a)
    obtain ⟨a', ha'⟩ := exists_under_map (a ≫ e'.inv) (C := D) (by
      rw [← toUnder_map z (f i), Category.assoc, ← Category.assoc ((under z).map _), ← Category.assoc, Iso.comp_inv_eq, he'])
    obtain ⟨b', hb'⟩ := exists_under_map (b ≫ e'.inv) (C := D) (by
      rw [← toUnder_map z (f j), Category.assoc, ← Category.assoc ((under z).map _), ← Category.assoc, Iso.comp_inv_eq, he', e])
    have h1 := hs i j a' b' ((under z).map_injective (by
      rw [Functor.map_comp, Functor.map_comp, ha', hb', ← Category.assoc, ← Category.assoc, e]))
    have h2 : a = (under z).map a' ≫ e'.hom := by rw [ha', Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h3 : b = (under z).map b' ≫ e'.hom := by rw [hb', Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h2, h3, Functor.map_comp_apply, Functor.map_comp_apply]
    exact congrArg _ h1
  · choose D e he using fun i ↦ exists_under (f i)
    have h1 : (EtaleGeometry.covers z.src).IsCovering fun i ↦ fromSelf (D i) := isCovering_fromSelf hf.eq_top
      (fun i ↦ ⟨Site.base (e i).hom, Site.base (e i).inv, congrArg Site.base (e i).hom_inv_id, congrArg Site.base (e i).inv_hom_id⟩)
      fun i ↦ congrArg Site.base (he i)
    have h2 (i : ι) : toUnder z (self z.src) ≫ (under z).map (fromSelf (D i)) = f i ≫ (e i).inv := by
      rw [toUnder_map, Iso.eq_comp_inv, he]
    obtain ⟨x, hx, hu⟩ := h z (fun i ↦ fromSelf (D i)) h1 (fun i ↦ (F.map (e i).inv).hom (s i)) fun i j W a b w ↦ by
      refine (map_comp_apply F _ _ _).symm.trans (.trans ?_ (map_comp_apply F _ _ _))
      refine hs i j _ _ ?_
      rw [← Category.assoc, ← Category.assoc, ← h2, ← h2, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, w]
    let r : (under z).obj (self z.src) ⟶ z := (selfIso z).inv
    have hr : toUnder z (self z.src) ≫ r = 𝟙 z := (selfIso z).hom_inv_id
    have hr' : r ≫ toUnder z (self z.src) = 𝟙 _ := (selfIso z).inv_hom_id
    have h3 (i : ι) : r ≫ f i = (under z).map (fromSelf (D i)) ≫ (e i).hom := by
      rw [← Iso.comp_inv_eq, Category.assoc, ← h2, ← Category.assoc, hr', Category.id_comp]
    refine ⟨(F.map r).hom x, fun i ↦ ?_, fun y hy ↦ ?_⟩
    · refine (map_comp_apply F _ _ _).symm.trans ?_
      rw [h3, map_comp_apply]
      refine (congrArg (F.map (e i).hom).hom (hx i)).trans ((map_comp_apply F _ _ _).symm.trans ?_)
      rw [Iso.inv_hom_id, map_id_apply]
    · rw [← hu ((F.map (toUnder z (self z.src))).hom y) fun i ↦ ?_, ← map_comp_apply, hr, map_id_apply]
      refine (map_comp_apply F _ _ _).symm.trans ?_
      rw [h2, map_comp_apply]
      exact congrArg (F.map (e i).inv).hom (hy i)

variable {𝒪 : 𝒜 ⥤ CommRingCat.{u}}

/-- **Log structures on the affine étale site** are sheaves of monoids with a homomorphism to the sheaf of rings whose values are log rings. -/
theorem forall_isLogStructure_iff {M : SitePrelog 𝔼 𝒪} :
    (∀ z, (M.atPoint z).IsLogStructure) ↔ IsMonoidSheaf 𝔼.covers M.monoid ∧ ∀ z, IsLogRing (M.str z) := by
  refine ⟨fun h ↦ ⟨isMonoidSheaf_iff.mpr fun z ↦ (h z).isMonoidSheaf, fun z ↦ ?_⟩, fun h z ↦ ⟨isMonoidSheaf_iff.mp h.1 z, fun B ↦ h.2 _⟩⟩
  have h1 := ((h z).isLogRing (self z.src)).comp_mulEquiv (M.monoid.mapIso (selfIso z)).commMonCatIsoToMulEquiv
  let f : 𝒪.obj ((incl z.src).obj (self z.src)) →* 𝒪.obj z.src := (𝒪.map (retr z.src)).hom
  have hf : Function.Bijective f := ConcreteCategory.bijective_of_isIso (𝒪.map (retr z.src))
  have h2 := h1.comp_of_bijective hf
  refine (congrArg IsLogRing (MonoidHom.ext fun x ↦ ?_)).mp h2
  refine (congrArg (𝒪.map (retr z.src)).hom (M.str_map (selfIso z).hom x)).trans ?_
  refine (ring_map_comp (ofBase (self z.src)) (retr z.src) _).symm.trans ?_
  rw [ofBase_retr, 𝒪.map_id]
  rfl

end EtalePoints

end EtaleGeometry

end TauCeti
