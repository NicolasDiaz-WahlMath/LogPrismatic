/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.LogFamilyHom
public import LogPrismatic.Etale.PointFamily

/-!
# Log structures on a functor are log structures on its affine étale site

Let `Y` be a functor with a class of étale points. A log structure `𝓛` on `Y` in the sense of `LogFamily` gives a log structure on the affine étale site
of `Y`, with the value `𝓛_s(S)` at an étale point `s ∈ Y S`. We show that this is an equivalence of categories (`proofs.md`, 11.13).

## Main definitions

* `EtaleGeometry.EtalePoints.SiteLog.Hom`, with the category structure on `SiteLog 𝔼 𝒪`.
* `EtaleGeometry.EtalePoints.toSiteLog 𝔼 𝓛`: the log structure on the affine étale site.
* `EtaleGeometry.EtalePoints.siteLogFunctor 𝔼 𝒪`: the functor `𝓛 ↦ toSiteLog 𝔼 𝓛`.

## Main results

* `EtaleGeometry.EtalePoints.isInverseImageAt_pointHom`: `𝓛_t` is the inverse image along `t` of the log structure on the affine étale site.
* `EtaleGeometry.EtalePoints.isEquivalence_siteLogFunctor`: the functor is an equivalence.

## Tau Ceti

Together with `LogPrismatic.Etale.Geometry`.
-/

@[expose] public section

universe u w

open CategoryTheory Limits

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜]

namespace EtalePoints

open PrelogStructure

variable {Y : 𝒜 ⥤ Type w} {𝔼 : EtalePoints Y} {𝒪 : 𝒜 ⥤ CommRingCat.{u}}

namespace SiteLog

/-- Homomorphisms of log structures on the affine étale site, over the sheaf of rings. -/
@[ext]
structure Hom (M M' : SiteLog 𝔼 𝒪) where
  /-- The map of functors. -/
  hom : M.monoid ⟶ M'.monoid
  str_hom (z : 𝔼.Site) (x : M.monoid.obj z) : M'.str z ((hom.app z).hom x) = M.str z x

instance : Category (SiteLog 𝔼 𝒪) where
  Hom := Hom
  id _ := ⟨𝟙 _, fun _ _ ↦ rfl⟩
  comp φ ψ := ⟨φ.hom ≫ ψ.hom, fun z x ↦ (ψ.str_hom z _).trans (φ.str_hom z x)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[ext]
theorem hom_ext {M M' : SiteLog 𝔼 𝒪} {φ ψ : M ⟶ M'} (h : Hom.hom φ = Hom.hom ψ) : φ = ψ := Hom.ext h

/-- A homomorphism with bijective values is an isomorphism. -/
theorem isIso_of_bijective {M M' : SiteLog 𝔼 𝒪} (φ : M ⟶ M') (h : ∀ z, Function.Bijective ((Hom.hom φ).app z).hom) : IsIso φ := by
  have (z : 𝔼.Site) : IsIso ((Hom.hom φ).app z) := (ConcreteCategory.isIso_iff_bijective _).mpr (h z)
  have : IsIso (Hom.hom φ) := NatIso.isIso_of_isIso_app _
  refine ⟨⟨inv (Hom.hom φ), fun z x ↦ ?_⟩, hom_ext (IsIso.hom_inv_id _), hom_ext (IsIso.inv_hom_id _)⟩
  refine ((Hom.str_hom φ z _).symm.trans ?_)
  exact congrArg (M'.str z) (congrArg (fun t : M'.monoid ⟶ M'.monoid ↦ (t.app z).hom x) (IsIso.inv_hom_id (Hom.hom φ)))

end SiteLog

section ToSiteLog

variable (𝓛 : LogFamily 𝒪 Y)

variable (𝔼) in
/-- The prelog structure on the affine étale site with the values `𝓛_s(S)`. -/
def toSitePrelog : SitePrelog 𝔼 𝒪 where
  monoid := {
    obj z := (𝓛.log z.pt).monoid.obj (self z.src)
    map f := CommMonCat.ofHom (𝓛.map (Site.base f) (Site.map_pt f)).sections
    map_id z := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ by
      refine (congrArg (fun t : HomOver (𝟙 z.src) (𝓛.log z.pt).monoid (𝓛.log z.pt).monoid ↦ t.sections x) (𝓛.map_id z.pt)).trans ?_
      exact sections_ofNatTrans (𝟙 _) x)
    map_comp f g := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ HomOver.IsComp.sections (Site.base_comp f g).symm
      (𝓛.isComp (Site.base_comp f g).symm (Site.map_pt f) (Site.map_pt g) (Site.map_pt (f ≫ g))) x) }
  str z := (𝒪.map (retr z.src)).hom.toMonoidHom.comp ((𝓛.log z.pt).str (self z.src))
  str_map {z z'} f x := by
    refine (congrArg (𝒪.map (retr z'.src)).hom (IsOver.str_sections (𝓛.isInverseImage _ (Site.map_pt f)).isOver x)).trans ?_
    refine (ring_map_comp _ _ _).symm.trans (Eq.trans ?_ (ring_map_comp _ _ _))
    rw [selfMap, Category.assoc, Category.assoc, ofBase_retr, Category.comp_id]

/-- The restriction of `toSitePrelog` to an étale point is the log structure at this point. -/
noncomputable def atPointIso (z : 𝔼.Site) : (𝓛.log z.pt).monoid ≅ ((toSitePrelog 𝔼 𝓛).atPoint z).monoid :=
  NatIso.ofComponents (fun B ↦ (𝓛.localEquiv z.pt B).toCommMonCatIso) fun {_ _} f ↦ CommMonCat.hom_ext (MonoidHom.ext fun x ↦
    𝓛.localEquiv_map f _ x)

theorem atPointIso_strHom (z : 𝔼.Site) : (atPointIso 𝓛 z).hom ≫ ((toSitePrelog 𝔼 𝓛).atPoint z).strHom = (𝓛.log z.pt).strHom := by
  ext B x
  refine (congrArg (𝒪.map (retr _)).hom (𝓛.str_localEquiv B x)).trans ((ring_map_comp _ _ _).symm.trans ?_)
  rw [ofBase_retr, 𝒪.map_id]
  rfl

variable (𝔼) in
/-- **The log structure on the affine étale site** that is given by a log structure on `Y` (`proofs.md`, 11.13). -/
def toSiteLog : SiteLog 𝔼 𝒪 where
  toSitePrelog := toSitePrelog 𝔼 𝓛
  isLogStructure z := (𝓛.isLogStructure z.pt).of_iso (atPointIso 𝓛 z) (atPointIso_strHom 𝓛 z)

/-! ### The values are inverse images -/

variable {T T' : 𝒜} (t : Y.obj T) {t' : Y.obj T'}

/-- The homomorphism from the inverse image of `toSiteLog 𝔼 𝓛` along `t` to `𝓛_t`. -/
noncomputable def pointHom : PointHom t (toSiteLog 𝔼 𝓛).monoid (𝓛.log t).monoid where
  app {z B} b h := (𝓛.localEquiv t B).symm.toMonoidHom.comp (𝓛.map (y := z.pt) b h).sections
  map_app {z B C} b h f x := by
    have h1 : Y.map ((incl T).map f) (Y.map (ofBase B) t) = Y.map (ofBase C) t := by rw [← Y.map_comp_apply, ofBase_map]
    refine (𝓛.localEquiv t C).injective ((𝓛.localEquiv_map f h1 _).trans ?_)
    refine (congrArg (𝓛.map _ h1).sections (MulEquiv.apply_symm_apply _ _)).trans (Eq.trans ?_ (MulEquiv.apply_symm_apply _ _).symm)
    exact (HomOver.IsComp.sections rfl (𝓛.isComp rfl h h1 (map_comp_incl h f)) x).symm
  app_map {z z' B} f b h x := congrArg (𝓛.localEquiv t B).symm
    (HomOver.IsComp.sections rfl (𝓛.isComp rfl (Site.map_pt f) h ((map_base_comp f b).trans h)) x).symm

theorem localEquiv_pointHom {z : 𝔼.Site} {B : Et T} (b : z.src ⟶ (incl T).obj B) (h : Y.map b z.pt = Y.map (ofBase B) t)
    (x : (𝓛.log z.pt).monoid.obj (self z.src)) : 𝓛.localEquiv t B ((pointHom (𝔼 := 𝔼) 𝓛 t).app b h x) = (𝓛.map b h).sections x :=
  MulEquiv.apply_symm_apply _ _

variable {t} in
theorem comp_pointHom {g : T ⟶ T'} (ht : Y.map g t = t') : (pointHom (𝔼 := 𝔼) 𝓛 t).comp (𝓛.map g ht) (pointHom 𝓛 t') ht := fun z B B' b h k w x ↦ by
  have h1 : Y.map k (Y.map (ofBase B) t) = Y.map (ofBase B') t' := by rw [← Y.map_comp_apply, w, Y.map_comp_apply, ht]
  refine (𝓛.localEquiv t' B').injective ((𝓛.localEquiv_app ht k w h1 _).trans ?_)
  refine (congrArg (𝓛.map k h1).sections (localEquiv_pointHom 𝓛 t b h x)).trans (Eq.trans ?_ (localEquiv_pointHom 𝓛 t' _ _ x).symm)
  exact (HomOver.IsComp.sections rfl (𝓛.isComp rfl h h1 (map_comp_over ht h w)) x).symm

theorem isOver_pointHom : SiteLog.IsOver (M := toSiteLog 𝔼 𝓛) (pointHom 𝓛 t) := fun {z B} b h x ↦ by
  have h1 (y : (𝓛.log t).monoid.obj B) : (𝓛.log t).str B y = (𝒪.map (retr _)).hom ((𝓛.log _).str _ (𝓛.localEquiv t B y)) := by
    rw [𝓛.str_localEquiv, ← ring_map_comp, ofBase_retr, 𝒪.map_id]
    rfl
  refine ((h1 _).trans (congrArg (fun y ↦ (𝒪.map (retr _)).hom ((𝓛.log _).str _ y)) (localEquiv_pointHom 𝓛 t b h x))).trans ?_
  refine (congrArg (𝒪.map (retr _)).hom (IsOver.str_sections (𝓛.isInverseImage b h).isOver x)).trans ?_
  refine (ring_map_comp _ _ _).symm.trans (Eq.trans ?_ (ring_map_comp _ _ _))
  rw [selfMap, Category.assoc, Category.assoc, ofBase_retr, Category.comp_id]

variable {t} in
private theorem isInverseImage_restrict_pointHom [IsEtaleSheaf 𝒪] {z : 𝔼.Site} {a : z.src ⟶ T} (ha : Y.map a z.pt = t) :
    IsInverseImage (L := (toSiteLog 𝔼 𝓛).atPoint z) (L' := 𝓛.log t) ((pointHom 𝓛 t).restrict ha) := by
  have h1 : IsInverseImage (L := (toSiteLog 𝔼 𝓛).atPoint z) (L' := 𝓛.log z.pt) ((pointHom 𝓛 z.pt).restrict (Y.map_id_apply _ _)) := by
    refine (isInverseImage_iff_bijective (isEt_of_isIso _) ((toSiteLog 𝔼 𝓛).isLogStructure z) (𝓛.isLogStructure _) fun {B B'} k w x ↦
      isOver_pointHom 𝓛 z.pt (z := (under z).obj B) k (map_under (Y.map_id_apply _ _) w) x).mpr fun {B B'} k w hk ↦ ?_
    refine (𝓛.localEquiv z.pt B').symm.bijective.comp ?_
    exact (isInverseImage_iff_bijective (isEt_of_isIso k) (𝓛.isLogStructure _) (𝓛.isLogStructure _) (𝓛.isInverseImage k _).isOver).mp
      (𝓛.isInverseImage k _) (selfMap k) (ofBase_selfMap k) inferInstance
  refine (h1.comp_iff (Category.id_comp a) (𝓛.isInverseImage a ha).isOver fun {B B' B''} u v hu hv w x ↦ ?_).mp (𝓛.isInverseImage a ha)
  exact (comp_pointHom 𝓛 ha (z := (under z).obj B) u (map_under (Y.map_id_apply _ _) hu) v hv x).symm

/-- **The values of `𝓛` are inverse images** of the log structure on the affine étale site (`proofs.md`, 11.13). -/
theorem isInverseImageAt_pointHom [IsEtaleSheaf 𝒪] [EssentiallySmall.{u} 𝔼.Site] : SiteLog.IsInverseImageAt (M := toSiteLog 𝔼 𝓛) (pointHom 𝓛 t) := by
  obtain ⟨𝓛', m, hm, hm'⟩ := (toSiteLog 𝔼 𝓛).nonempty_inverseImages
  choose s hs using fun {T : 𝒜} (t : Y.obj T) ↦
    ((hm t).existsUnique (𝟙 T) (Y.map_id_apply T t) (𝓛.isLogStructure t) (pointHom 𝓛 t) (isOver_pointHom 𝓛 t)).exists
  have h1 {T : 𝒜} {t : Y.obj T} {z : 𝔼.Site} {a : z.src ⟶ T} (ha : Y.map a z.pt = t) : IsInverseImage (s t) :=
    (((hm t).restrict ha).comp_iff (Category.comp_id a) (hs t).1 fun {B B' B''} u v hu hv w x ↦
      ((hs t).2 (z := (under z).obj B) u (map_under ha hu) v hv x).symm).mpr (isInverseImage_restrict_pointHom 𝓛 ha)
  have h2 : IsInverseImage (s t) := by
    obtain ⟨ι, _, C, c, hc, H⟩ := 𝔼.exists_point t
    choose S z a hS ha using H
    choose r hr using fun i ↦ HomOver.exists_isComp (s t) (𝓛.map (c i) rfl) (Category.id_comp (c i))
    choose r' hr' using fun i ↦ HomOver.exists_isComp (𝓛'.map (c i) rfl) (s (Y.map (c i) t)) (Category.comp_id (c i))
    have h3 (i : ι) : r i = r' i := ((hm t).existsUnique (c i) rfl (𝓛.isLogStructure _) (pointHom 𝓛 _) (isOver_pointHom 𝓛 _)).unique
      ⟨IsOver.of_isComp (Category.id_comp (c i)) (hs t).1 (𝓛.isInverseImage _ _).isOver (hr i),
        PointHom.comp_trans (Category.id_comp (c i)) (Y.map_id_apply T t) rfl rfl (hs t).2 (comp_pointHom 𝓛 rfl) (hr i)⟩
      ⟨IsOver.of_isComp (Category.comp_id (c i)) (𝓛'.isInverseImage _ _).isOver (hs _).1 (hr' i),
        PointHom.comp_trans (Category.comp_id (c i)) rfl (Y.map_id_apply _ _) rfl (hm' (c i) rfl) (hs _).2 (hr' i)⟩
    refine isInverseImage_of_cover (𝓛.isLogStructure t) (hs t).1 hc.isEt hc.eq_top (fun i ↦ 𝓛.isInverseImage (c i) rfl)
      (fun i ↦ Category.id_comp (c i)) (h₂ := r) (fun i ↦ hr i) fun i ↦ ?_
    rw [h3 i]
    exact ((𝓛'.isInverseImage (c i) rfl).comp_iff (Category.comp_id (c i)) (hs _).1 (hr' i)).mp (h1 (z := .mk (z i) (hS i)) (a := a i) (ha i))
  have h3 : IsIso (s t).toNatTrans := isIso_of_bijective (h2.bijective_of_id (𝓛'.isLogStructure t))
  have h4 : (s t).toNatTrans ≫ (𝓛.log t).strHom = (𝓛'.log t).strHom :=
    isOver_ofNatTrans_iff.mp (show PrelogStructure.IsOver _ (HomOver.ofNatTrans (s t).toNatTrans) by rw [HomOver.ofNatTrans_toNatTrans]; exact (hs t).1)
  exact (hm t).of_iso (𝓛.isLogStructure t) (asIso (s t).toNatTrans) h4 (PointHom.comp_ofNatTrans_iff.mp (by
    rw [asIso_hom, HomOver.ofNatTrans_toNatTrans]; exact (hs t).2))

/-- The log structure `𝓛` on `Y` is a choice of inverse images of `toSiteLog 𝔼 𝓛`. -/
noncomputable def inverseImages [IsEtaleSheaf 𝒪] [EssentiallySmall.{u} 𝔼.Site] : (toSiteLog 𝔼 𝓛).InverseImages where
  family := 𝓛
  hom := pointHom 𝓛
  isInverseImageAt t := isInverseImageAt_pointHom 𝓛 t
  comp_map _ _ _ ht := comp_pointHom 𝓛 ht

end ToSiteLog

/-! ### The equivalence -/

variable (𝔼 𝒪) in
/-- **The functor** from log structures on `Y` to log structures on the affine étale site. -/
def siteLogFunctor : LogFamily 𝒪 Y ⥤ SiteLog 𝔼 𝒪 where
  obj 𝓛 := toSiteLog 𝔼 𝓛
  map {𝓛 𝓛'} φ := {
    hom := {
      app z := (LogFamily.Hom.app φ z.pt).app (self z.src)
      naturality z z' f := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ LogFamily.Hom.naturality_apply φ _ _ _ _ x) }
    str_hom z x := congrArg (𝒪.map (retr _)).hom (str_app_of_comp_strHom (LogFamily.Hom.app_strHom φ z.pt) _ x) }

theorem siteLogFunctor_map_app {𝓛 𝓛' : LogFamily 𝒪 Y} (φ : 𝓛 ⟶ 𝓛') (z : 𝔼.Site) (x : (𝓛.log z.pt).monoid.obj (self z.src)) :
    ((SiteLog.Hom.hom ((siteLogFunctor 𝔼 𝒪).map φ)).app z).hom x = ((LogFamily.Hom.app φ z.pt).app (self z.src)).hom x := rfl

/-- The homomorphism `pointHom` is the identity on global sections at étale points. -/
theorem pointHom_self (𝓛 : LogFamily 𝒪 Y) (z : 𝔼.Site) (x : (𝓛.log z.pt).monoid.obj (self z.src)) :
    (pointHom (𝔼 := 𝔼) 𝓛 z.pt).app (ofBase (self z.src)) rfl x = x := by
  refine (𝓛.localEquiv z.pt (self z.src)).injective ((localEquiv_pointHom 𝓛 z.pt _ rfl x).trans ?_)
  refine HomOver.app_congr _ ?_ _ x
  rw [selfMap, ← Category.assoc, retr_ofBase, Category.id_comp]

theorem pointHom_postcomp {𝓛 𝓛' : LogFamily 𝒪 Y} (φ : 𝓛 ⟶ 𝓛') {T : 𝒜} (t : Y.obj T) {z : 𝔼.Site} {B : Et T} (b : z.src ⟶ (incl T).obj B)
    (h : Y.map b z.pt = Y.map (ofBase B) t) (x : (𝓛.log z.pt).monoid.obj (self z.src)) :
    ((LogFamily.Hom.app φ t).app B).hom ((pointHom (𝔼 := 𝔼) 𝓛 t).app b h x) =
      (pointHom (𝔼 := 𝔼) 𝓛' t).app b h (((LogFamily.Hom.app φ z.pt).app (self z.src)).hom x) := by
  refine (𝓛'.localEquiv t B).injective ((LogFamily.localEquiv_hom φ B _).trans ?_)
  refine (congrArg _ (localEquiv_pointHom 𝓛 t b h x)).trans (Eq.trans ?_ (localEquiv_pointHom 𝓛' t b h _).symm)
  exact LogFamily.Hom.naturality_apply φ _ _ _ _ x

variable [IsEtaleSheaf 𝒪] [EssentiallySmall.{u} 𝔼.Site]

variable (𝔼 𝒪) in
/-- **Log structures on `Y` are log structures on its affine étale site** (`proofs.md`, 11.13). -/
theorem isEquivalence_siteLogFunctor : (siteLogFunctor 𝔼 𝒪).IsEquivalence where
  faithful := ⟨fun {𝓛 𝓛' φ ψ} h ↦ LogFamily.hom_ext fun {T} t ↦ by
    have key (χ : 𝓛 ⟶ 𝓛') (hχ : (siteLogFunctor 𝔼 𝒪).map φ = (siteLogFunctor 𝔼 𝒪).map χ) :
        (pointHom (𝔼 := 𝔼) 𝓛 t).postcomp (LogFamily.Hom.app φ t) = (pointHom 𝓛 t).postcomp (LogFamily.Hom.app χ t) := by
      ext z B b hb x
      refine (pointHom_postcomp φ t b hb x).trans (Eq.trans ?_ (pointHom_postcomp χ t b hb x).symm)
      exact congrArg (fun r : SiteLog.Hom (toSiteLog 𝔼 𝓛) (toSiteLog 𝔼 𝓛') ↦ (pointHom 𝓛' t).app b hb ((r.hom.app z).hom x)) hχ
    have h1 := ((isInverseImageAt_pointHom (𝔼 := 𝔼) 𝓛 t).existsUnique (𝟙 T) (Y.map_id_apply T t) (𝓛'.isLogStructure t)
      ((pointHom 𝓛 t).postcomp (LogFamily.Hom.app φ t)) fun b hb x ↦ (str_app_of_comp_strHom (LogFamily.Hom.app_strHom φ t) _ _).trans
        (isOver_pointHom 𝓛 t b hb x)).unique
      ⟨isOver_ofNatTrans_iff.mpr (LogFamily.Hom.app_strHom φ t), PointHom.comp_ofNatTrans_iff.mpr rfl⟩
      ⟨isOver_ofNatTrans_iff.mpr (LogFamily.Hom.app_strHom ψ t), PointHom.comp_ofNatTrans_iff.mpr (key ψ h).symm⟩
    rw [← HomOver.toNatTrans_ofNatTrans (LogFamily.Hom.app φ t), h1, HomOver.toNatTrans_ofNatTrans]⟩
  full := ⟨fun {𝓛 𝓛'} ψ ↦ by
    let c {T : 𝒜} (t : Y.obj T) : PointHom t (toSiteLog 𝔼 𝓛).monoid (𝓛'.log t).monoid := (pointHom 𝓛' t).precomp (SiteLog.Hom.hom ψ)
    have hc {T : 𝒜} (t : Y.obj T) : SiteLog.IsOver (M := toSiteLog 𝔼 𝓛) (c t) := fun b h x ↦
      (isOver_pointHom 𝓛' t b h _).trans (congrArg (𝒪.map b).hom (SiteLog.Hom.str_hom ψ _ x))
    choose s hs using fun {T : 𝒜} (t : Y.obj T) ↦
      ((isInverseImageAt_pointHom (𝔼 := 𝔼) 𝓛 t).existsUnique (𝟙 T) (Y.map_id_apply T t) (𝓛'.isLogStructure t) (c t) (hc t)).exists
    have h1 {T : 𝒜} (t : Y.obj T) : (s t).toNatTrans ≫ (𝓛'.log t).strHom = (𝓛.log t).strHom :=
      isOver_ofNatTrans_iff.mp (show PrelogStructure.IsOver _ (HomOver.ofNatTrans (s t).toNatTrans) by
        rw [HomOver.ofNatTrans_toNatTrans]; exact (hs t).1)
    have h2 {T : 𝒜} (t : Y.obj T) : (pointHom 𝓛 t).postcomp (s t).toNatTrans = c t :=
      PointHom.comp_ofNatTrans_iff.mp (by rw [HomOver.ofNatTrans_toNatTrans]; exact (hs t).2)
    have h3 {T : 𝒜} (t : Y.obj T) {z : 𝔼.Site} {B : Et T} (b : z.src ⟶ (incl T).obj B) (h : Y.map b z.pt = Y.map (ofBase B) t)
        (x : (toSiteLog 𝔼 𝓛).monoid.obj z) : ((s t).toNatTrans.app B).hom ((pointHom 𝓛 t).app b h x) = (c t).app b h x :=
      congrArg (fun r : PointHom t (toSiteLog 𝔼 𝓛).monoid (𝓛'.log t).monoid ↦ r.app b h x) (h2 t)
    refine ⟨{
      app t := (s t).toNatTrans
      app_strHom t := h1 t
      naturality {T T'} f {t t'} h := ((isInverseImageAt_pointHom (𝔼 := 𝔼) 𝓛 t).existsUnique f h (𝓛'.isLogStructure t') (c t') (hc t')).unique
        ⟨IsOver.postcomp (𝓛.isInverseImage f h).isOver (h1 t'), fun _ _ _ b hb k w x ↦
          (congrArg ((s t').toNatTrans.app _).hom (comp_pointHom 𝓛 h b hb k w x)).trans (h3 t' _ _ x)⟩
        ⟨IsOver.precomp (𝓛'.isInverseImage f h).isOver (h1 t), fun _ _ _ b hb k w x ↦
          (congrArg ((𝓛'.map f h).app k w) (h3 t b hb x)).trans (comp_pointHom 𝓛' h b hb k w _)⟩ }, SiteLog.hom_ext (by
      ext z x
      refine (congrArg ((s z.pt).toNatTrans.app _).hom (pointHom_self (𝔼 := 𝔼) 𝓛 z x).symm).trans ((h3 z.pt _ rfl x).trans ?_)
      exact pointHom_self (𝔼 := 𝔼) 𝓛' z _)⟩⟩
  essSurj := ⟨fun M ↦ by
    obtain ⟨𝓛, m, hm, hm'⟩ := M.nonempty_inverseImages
    let φ : SiteLog.Hom M (toSiteLog 𝔼 𝓛) := {
      hom := {
        app z := CommMonCat.ofHom ((m z.pt).app (ofBase (self z.src)) rfl)
        naturality z z' f := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ by
          refine ((m z'.pt).app_map f _ rfl x).trans (Eq.trans ?_ (hm' (Site.base f) (Site.map_pt f) (ofBase (self z.src)) rfl
            (selfMap (Site.base f)) (ofBase_selfMap _) x).symm)
          exact (m z'.pt).app_congr (ofBase_selfMap _).symm _ x) }
      str_hom z x := by
        refine (congrArg (𝒪.map (retr _)).hom ((hm z.pt).isOver _ rfl x)).trans ((ring_map_comp _ _ _).symm.trans ?_)
        rw [ofBase_retr, 𝒪.map_id]
        rfl }
    have h1 (z : 𝔼.Site) : Function.Bijective (φ.hom.app z).hom := by
      have h2 := (isInverseImage_iff_bijective (isEt_of_isIso _) (M.isLogStructure z) (𝓛.isLogStructure _)
        ((hm z.pt).restrict (Y.map_id_apply _ _)).isOver).mp ((hm z.pt).restrict (Y.map_id_apply _ _)) (𝟙 ((incl _).obj (self z.src)))
          (by rw [Category.comp_id, Category.id_comp]) inferInstance
      have h3 : IsIso (toUnder z (self z.src)) := ⟨Site.homMk (retr _) (by
        rw [← Y.map_comp_apply, ofBase_retr, Y.map_id_apply]), Site.hom_ext (ofBase_retr _), Site.hom_ext (retr_ofBase _)⟩
      have h4 := h2.comp (ConcreteCategory.bijective_of_isIso (M.monoid.map (toUnder z (self z.src))))
      refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mp h4
      refine ((m z.pt).app_map (toUnder z (self z.src)) _ _ x).trans ((m z.pt).app_congr (Category.comp_id _) _ x)
    have := SiteLog.isIso_of_bijective (M := M) (M' := toSiteLog 𝔼 𝓛) φ h1
    exact ⟨𝓛, ⟨(asIso (C := SiteLog 𝔼 𝒪) (X := M) (Y := toSiteLog 𝔼 𝓛) φ).symm⟩⟩⟩

end EtalePoints

end EtaleGeometry

end TauCeti
