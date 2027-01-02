/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.LogFamily
public import LogPrismatic.Etale.PointExtension
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.EssentiallySmall

/-!
# Log structures on étale points and their inverse images

Let `Y` be a functor with a class of étale points. A log structure on the affine étale site of `Y` is a functor `M` from étale points to commutative
monoids with a map to the sheaf of rings, such that its restriction to the étale site of the source of every étale point is a log structure. For a point
`t ∈ Y T` we construct the inverse image of `M` along `t`, and show that it is an inverse image of the restriction of `M` to an étale point `z` whenever
`t` is the image of `z` (`proofs.md`, 11.13).

## Main definitions

* `EtaleGeometry.EtalePoints.SiteLog 𝔼 𝒪`: log structures on the affine étale site of `Y`.
* `EtaleGeometry.EtalePoints.SitePrelog.atPoint`: the restriction to the étale site of the source of an étale point.
* `EtaleGeometry.EtalePoints.SiteLog.IsInverseImageAt`: inverse images along a point.

## Main results

* `EtaleGeometry.EtalePoints.exists_presheafInverseImage`: the presheaf inverse image and its universal property.
* `EtaleGeometry.EtalePoints.SiteLog.exists_isInverseImageAt`: inverse images exist.
* `EtaleGeometry.EtalePoints.SiteLog.IsInverseImageAt.restrict`: comparison with the inverse image along a map from an étale point.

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

variable {Y : 𝒜 ⥤ Type w} {𝔼 : EtalePoints Y} {T T' : 𝒜} {t : Y.obj T} {t' : Y.obj T'}

section Presheaf

variable {M : 𝔼.Site ⥤ CommMonCat.{u}} {F G : Et T ⥤ CommMonCat.{u}} {F' : Et T' ⥤ CommMonCat.{u}}

/-- The point of an object over `T'`, as an image of a point of an object over `T`. -/
theorem map_comp_over {g : T ⟶ T'} (ht : Y.map g t = t') {z : 𝔼.Site} {B : Et T} {B' : Et T'} {b : z.src ⟶ (incl T).obj B}
    (h : Y.map b z.pt = Y.map (ofBase B) t) {k : (incl T).obj B ⟶ (incl T').obj B'} (w : ofBase B ≫ k = g ≫ ofBase B') :
    Y.map (b ≫ k) z.pt = Y.map (ofBase B') t' := by
  rw [Y.map_comp_apply, h, ← Y.map_comp_apply, w, Y.map_comp_apply, ht]

/-- The composition of a homomorphism from the inverse image along `t` with a homomorphism over `g`. -/
def PointHom.comp (m : PointHom t M F) {g : T ⟶ T'} (s : HomOver g F F') (m' : PointHom t' M F') (ht : Y.map g t = t') : Prop :=
  ∀ ⦃z : 𝔼.Site⦄ ⦃B : Et T⦄ ⦃B' : Et T'⦄ (b : z.src ⟶ (incl T).obj B) (h : Y.map b z.pt = Y.map (ofBase B) t) (k : (incl T).obj B ⟶ (incl T').obj B')
    (w : ofBase B ≫ k = g ≫ ofBase B') (x : M.obj z), s.app k w (m.app b h x) = m'.app (b ≫ k) (map_comp_over ht h w) x

/-- The composition with a map `F ⟶ G`. -/
def PointHom.postcomp (m : PointHom t M F) (s : F ⟶ G) : PointHom t M G where
  app b h := (s.app _).hom.comp (m.app b h)
  map_app b h f x := (app_map_apply s f _).symm.trans (congrArg (s.app _).hom (m.map_app b h f x))
  app_map f b h x := congrArg (s.app _).hom (m.app_map f b h x)

/-- The composition with a map `M ⟶ M'`. -/
def PointHom.precomp {M' : 𝔼.Site ⥤ CommMonCat.{u}} (m : PointHom t M' F) (s : M ⟶ M') : PointHom t M F where
  app b h := (m.app b h).comp (s.app _).hom
  map_app b h f _ := m.map_app b h f _
  app_map f b h x := (congrArg (m.app b h) (app_map_apply s f x)).trans (m.app_map f b h _)

theorem PointHom.comp_ofNatTrans_iff {m : PointHom t M F} {s : F ⟶ G} {m' : PointHom t M G} :
    m.comp (HomOver.ofNatTrans s) m' (Y.map_id_apply T t) ↔ m.postcomp s = m' := by
  refine ⟨fun H ↦ ?_, ?_⟩
  · ext z B b h x
    have h1 := H b h ((incl T).map (𝟙 B)) (HomOver.ofBase_map_id _) x
    rw [HomOver.ofNatTrans_app, map_id_apply] at h1
    refine h1.trans (m'.app_congr ?_ _ x)
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id b
  · rintro rfl z B B' b h k w x
    have h1 : k = (incl T).map (homMk k (w.trans (Category.id_comp _))) := (map_homMk _ _).symm
    rw [(HomOver.ofNatTrans s).app_congr h1 w, HomOver.ofNatTrans_app, ← app_map_apply, m.map_app]
    exact congrArg (s.app _).hom (m.app_congr (congrArg (b ≫ ·) h1.symm) _ x)

variable (t M) in
/-- **The presheaf inverse image** (`proofs.md`, 11.13 (1)), with its universal property. -/
theorem exists_presheafInverseImage [EssentiallySmall.{u} 𝔼.Site] : ∃ (N : Et T ⥤ CommMonCat.{u}) (m : PointHom t M N),
    ∀ {T' : 𝒜} (g : T ⟶ T') {t' : Y.obj T'} (ht : Y.map g t = t') {F' : Et T' ⥤ CommMonCat.{u}} (m' : PointHom t' M F'),
      ∃! s : HomOver g N F', m.comp s m' ht := by
  let ι : 𝔼.Site ⥤ Y.Elements := ObjectProperty.ι _
  have : LocallySmall.{u} Y.Elements := ⟨fun a b ↦ small_of_injective (f := fun f : a ⟶ b ↦ f.hom) fun _ _ h ↦ Functor.Elements.Hom.ext h⟩
  have (y : Y.Elements) : HasColimitsOfShape (CostructuredArrow ι y) CommMonCat.{u} := hasColimitsOfShape_of_essentiallySmall.{u} _ _
  let N := ι.pointwiseLeftKanExtension M
  let α := ι.pointwiseLeftKanExtensionUnit M
  let hN (B : Et T) := ι.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension M ((overPoint t).obj B)
  let f {z : 𝔼.Site} {B : Et T} (b : z.src ⟶ (incl T).obj B) (h : Y.map b z.pt = Y.map (ofBase B) t) : ι.obj z ⟶ (overPoint t).obj B :=
    Functor.Elements.homMk b h
  let m : PointHom t M (overPoint t ⋙ N) := {
    app b h := (α.app _ ≫ N.map (f b h)).hom
    map_app b h f' x := by
      refine (map_comp_apply N (f b h) ((overPoint t).map f') _).symm.trans ?_
      exact congrArg (fun l ↦ (N.map l).hom ((α.app _).hom x)) (Functor.Elements.hom_ext rfl)
    app_map {z z' B} g b h x := by
      have h1 := congrArg (N.map (f b h)).hom (app_map_apply α g x)
      refine h1.trans ((map_comp_apply N (ι.map g) (f b h) _).symm.trans ?_)
      exact congrArg (fun l ↦ (N.map l).hom ((α.app _).hom x)) (Functor.Elements.hom_ext rfl) }
  have hext {B : Et T} {P : Type u} [CommMonoid P] {r r' : N.obj ((overPoint t).obj B) →* P}
      (H : ∀ {z : 𝔼.Site} (b : z.src ⟶ (incl T).obj B) (h : Y.map b z.pt = Y.map (ofBase B) t) (x : M.obj z), r (m.app b h x) = r' (m.app b h x)) :
      r = r' := by
    refine congrArg CommMonCat.Hom.hom ((hN B).hom_ext (f := CommMonCat.ofHom r) (f' := CommMonCat.ofHom r') fun j ↦ CommMonCat.hom_ext
      (MonoidHom.ext fun x ↦ ?_))
    exact H (z := j.left) j.hom.hom j.hom.map_val x
  refine ⟨overPoint t ⋙ N, m, fun {T'} g {t'} ht {F'} m' ↦ ?_⟩
  let c {B : Et T} {B' : Et T'} (k : (incl T).obj B ⟶ (incl T').obj B') (w : ofBase B ≫ k = g ≫ ofBase B') :
      Cocone (CostructuredArrow.proj ι ((overPoint t).obj B) ⋙ M) := {
    pt := F'.obj B'
    ι := {
      app j := CommMonCat.ofHom (m'.app (z := j.left) (j.hom.hom ≫ k) (map_comp_over ht j.hom.map_val w))
      naturality j j' l := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ by
        refine (m'.app_map l.left _ _ x).trans (m'.app_congr ?_ _ x)
        exact (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ k) (congrArg Functor.Elements.Hom.hom (CostructuredArrow.w l))) } }
  have hd {B : Et T} {B' : Et T'} (k : (incl T).obj B ⟶ (incl T').obj B') (w : ofBase B ≫ k = g ≫ ofBase B') {z : 𝔼.Site}
      (b : z.src ⟶ (incl T).obj B) (h : Y.map b z.pt = Y.map (ofBase B) t) (x : M.obj z) :
      ((hN B).desc (c k w)).hom (m.app b h x) = m'.app (b ≫ k) (map_comp_over ht h w) x :=
    congrArg (fun l ↦ l.hom x) ((hN B).fac (c k w) (CostructuredArrow.mk (f b h)))
  refine ⟨{
    app k w := ((hN _).desc (c k w)).hom
    map_app {B B' C'} k w f' x := by
      have w' : ofBase B ≫ k ≫ (incl T').map f' = g ≫ ofBase C' := by rw [reassoc_of% w, ofBase_map]
      refine DFunLike.congr_fun (hext (r := (F'.map f').hom.comp ((hN _).desc (c k w)).hom) (r' := ((hN _).desc (c (k ≫ (incl T').map f') w')).hom)
        fun b h y ↦ ?_) x
      refine (congrArg (F'.map f').hom (hd k w b h y)).trans ((m'.map_app _ _ f' y).trans (Eq.trans ?_ (hd _ w' b h y).symm))
      exact m'.app_congr (Category.assoc _ _ _) _ y
    app_map {B C B'} f' k w x := by
      have w' : ofBase B ≫ (incl T).map f' ≫ k = g ≫ ofBase B' := by rw [ofBase_map_assoc, w]
      refine DFunLike.congr_fun (hext (r := ((hN _).desc (c k w)).hom.comp ((overPoint t ⋙ N).map f').hom)
        (r' := ((hN _).desc (c ((incl T).map f' ≫ k) w')).hom) fun b h y ↦ ?_) x
      refine (congrArg ((hN _).desc (c k w)).hom (m.map_app b h f' y)).trans ((hd k w _ (map_comp_incl h f') y).trans (Eq.trans ?_ (hd _ w' b h y).symm))
      exact m'.app_congr (Category.assoc _ _ _) _ y }, fun _ _ _ b h k w x ↦ hd k w b h x, fun s hs ↦ ?_⟩
  ext B B' k w x
  exact DFunLike.congr_fun (hext (r := s.app k w) (r' := ((hN _).desc (c k w)).hom) fun b h y ↦ (hs b h k w y).trans (hd k w b h y).symm) x

end Presheaf

variable (𝒪 : 𝒜 ⥤ CommRingCat.{u})

variable (𝔼) in
/-- Prelog structures on the affine étale site of `Y`: functors from étale points to commutative monoids with a map to the sheaf of rings. -/
structure SitePrelog where
  /-- The functor of monoids. -/
  monoid : 𝔼.Site ⥤ CommMonCat.{u}
  /-- The structure map. -/
  str (z : 𝔼.Site) : monoid.obj z →* 𝒪.obj z.src
  str_map {z z' : 𝔼.Site} (f : z ⟶ z') (x : monoid.obj z) : str z' ((monoid.map f).hom x) = (𝒪.map (Site.base f)).hom (str z x)

variable {𝒪} in
/-- The restriction to the étale site of the source of an étale point. -/
@[reducible] def SitePrelog.atPoint (M : SitePrelog 𝔼 𝒪) (z : 𝔼.Site) : PrelogStructure 𝒪 z.src where
  monoid := under z ⋙ M.monoid
  str B := M.str ((under z).obj B)
  str_map f x := M.str_map ((under z).map f) x

variable (𝔼) in
/-- **Log structures on the affine étale site** of `Y` (`proofs.md`, 11.13): prelog structures whose restriction to the étale site of the source of
every étale point is a log structure. -/
structure SiteLog extends SitePrelog 𝔼 𝒪 where
  isLogStructure (z : 𝔼.Site) : (toSitePrelog.atPoint z).IsLogStructure

namespace SiteLog

variable {𝒪} (M : SiteLog 𝔼 𝒪)

variable {M} {L : PrelogStructure 𝒪 T} {L' : PrelogStructure 𝒪 T'}

/-- A homomorphism from the inverse image of `M` is compatible with the structure maps. -/
def IsOver (m : PointHom t M.monoid L.monoid) : Prop :=
  ∀ {z : 𝔼.Site} {B : Et T} (b : z.src ⟶ (incl T).obj B) (h : Y.map b z.pt = Y.map (ofBase B) t) (x : M.monoid.obj z),
    L.str B (m.app b h x) = (𝒪.map b).hom (M.str z x)

/-- **Inverse images along a point** (`proofs.md`, 11.13 (1)): `m` makes the log structure `L` an inverse image of `M` along `t`. -/
structure IsInverseImageAt (m : PointHom t M.monoid L.monoid) : Prop where
  isLogStructure : L.IsLogStructure
  isOver : IsOver m
  existsUnique {T' : 𝒜} (g : T ⟶ T') {t' : Y.obj T'} (ht : Y.map g t = t') {L' : PrelogStructure 𝒪 T'} (_ : L'.IsLogStructure)
    (m' : PointHom t' M.monoid L'.monoid) (_ : IsOver m') : ∃! s : HomOver g L.monoid L'.monoid, PrelogStructure.IsOver g s ∧ m.comp s m' ht

/-- A log structure that is isomorphic to an inverse image along `t` is one. -/
theorem IsInverseImageAt.of_iso {m : PointHom t M.monoid L.monoid} (hm : IsInverseImageAt m) {L₁ : PrelogStructure 𝒪 T} (hL₁ : L₁.IsLogStructure)
    (e : L.monoid ≅ L₁.monoid) (he : e.hom ≫ L₁.strHom = L.strHom) {m₁ : PointHom t M.monoid L₁.monoid} (h : m.postcomp e.hom = m₁) :
    IsInverseImageAt m₁ where
  isLogStructure := hL₁
  isOver := by
    subst h
    exact fun b h x ↦ (str_app_of_comp_strHom he _ _).trans (hm.isOver b h x)
  existsUnique {T'} g {t'} ht {L'} hL' m' hm' := by
    subst h
    obtain ⟨s, ⟨h1, h2⟩, h3⟩ := hm.existsUnique g ht hL' m' hm'
    have he' : e.inv ≫ L.strHom = L₁.strHom := by rw [Iso.inv_comp_eq, he]
    have h4 (B : Et T) (x : L.monoid.obj B) : (e.inv.app B).hom ((e.hom.app B).hom x) = x :=
      congrArg (fun t : L.monoid ⟶ L.monoid ↦ (t.app B).hom x) e.hom_inv_id
    have h5 (B : Et T) (x : L₁.monoid.obj B) : (e.hom.app B).hom ((e.inv.app B).hom x) = x :=
      congrArg (fun t : L₁.monoid ⟶ L₁.monoid ↦ (t.app B).hom x) e.inv_hom_id
    refine ⟨s.precomp e.inv, ⟨h1.precomp he', fun _ _ _ b h k w x ↦ (congrArg (s.app k w) (h4 _ _)).trans (h2 b h k w x)⟩, fun s' ⟨h6, h7⟩ ↦ ?_⟩
    rw [← h3 (s'.precomp e.hom) ⟨h6.precomp he, fun _ _ _ b h k w x ↦ h7 b h k w x⟩]
    ext B B' k w x
    exact (congrArg (s'.app k w) (h5 _ _)).symm

variable (M) in
/-- The structure map of `M`, as a homomorphism to the sheaf of rings. -/
def ringPointHom (t : Y.obj T) : PointHom t M.monoid (ringMonoid 𝒪 T) where
  app {z _} b _ := (𝒪.map b).hom.toMonoidHom.comp (M.str z)
  map_app b _ f _ := (ring_map_comp b ((incl T).map f) _).symm
  app_map f b _ x := (congrArg (𝒪.map b).hom (M.str_map f x)).trans (ring_map_comp _ b _).symm

variable (M) in
/-- **Existence of inverse images along points.** -/
theorem exists_isInverseImageAt [IsEtaleSheaf 𝒪] [EssentiallySmall.{u} 𝔼.Site] (t : Y.obj T) :
    ∃ (L : PrelogStructure 𝒪 T) (m : PointHom t M.monoid L.monoid), IsInverseImageAt m := by
  obtain ⟨N, m₀, hN⟩ := exists_presheafInverseImage t M.monoid
  obtain ⟨r, hr, -⟩ := hN (𝟙 T) (Y.map_id_apply T t) (M.ringPointHom t)
  let N' : PrelogStructure 𝒪 T := {
    monoid := N
    str B := (r.toNatTrans.app B).hom
    str_map f x := app_map_apply r.toNatTrans f x }
  have h0 : IsOver (L := N') m₀ := fun {z B} b h x ↦ by
    have h1 := PointHom.comp_ofNatTrans_iff.mp (show m₀.comp (HomOver.ofNatTrans r.toNatTrans) _ _ by rwa [HomOver.ofNatTrans_toNatTrans])
    exact congrArg (fun c : PointHom t M.monoid (ringMonoid 𝒪 T) ↦ c.app b h x) h1
  obtain ⟨L, η, hη⟩ := exists_isAssociated N'
  have hstr (B : Et T) (x : N.obj B) : L.str B (((N'.toLogify ≫ η).app B).hom x) = N'.str B x := (hη.str_app B _).trans (Logification.toRing_of x)
  let m : PointHom t M.monoid L.monoid := m₀.postcomp (N'.toLogify ≫ η)
  refine ⟨L, m, hη.isLogStructure, fun b h x ↦ (hstr _ _).trans (h0 b h x), fun {T'} g {t'} ht {L'} hL' m' hm' ↦ ?_⟩
  obtain ⟨s, hs, hs'⟩ := hN g ht m'
  have h1 : PrelogStructure.IsOver (M := N') g s := isOver_iff.mpr ((hN g ht (M.ringPointHom t')).unique
    (y₁ := s.postcomp L'.strHom) (y₂ := (ringHomOver 𝒪 g).precomp N'.strHom) (fun _ _ _ b h k w x ↦ (congrArg (L'.str _) (hs b h k w x)).trans (hm' _ _ x))
    (fun _ _ _ b h k w x ↦ (congrArg (𝒪.map k).hom (h0 b h x)).trans (ring_map_comp b k _).symm))
  obtain ⟨s₁, ⟨h2, h3⟩, h4⟩ := hη.existsUnique_extend hL' s h1
  refine ⟨s₁, ⟨h2, fun _ _ _ b h k w x ↦ ?_⟩, fun s₂ ⟨h5, h6⟩ ↦ h4 s₂ ⟨h5, hs' _ fun _ _ _ b h k w x ↦ h6 b h k w x⟩⟩
  rw [← hs b h k w x, ← h3]
  rfl

/-- **Comparison with inverse images along maps** (`proofs.md`, 11.13): if `t` is the image of the étale point `z` under `a`, the inverse image of `M` along
`t` is the inverse image along `a` of the restriction of `M` to `z`. -/
theorem IsInverseImageAt.restrict [IsEtaleSheaf 𝒪] {m : PointHom t M.monoid L.monoid} (hm : IsInverseImageAt m) {z : 𝔼.Site} {a : z.src ⟶ T}
    (ha : Y.map a z.pt = t) : IsInverseImage (L := M.atPoint z) (L' := L) (m.restrict ha) where
  isLogStructure := hm.isLogStructure
  isOver k w x := hm.isOver (z := (under z).obj _) k (map_under ha w) x
  existsUnique_factor {L''} hL'' n hn := by
    obtain ⟨m', hm', hu⟩ := existsUnique_pointHom ha hL''.isMonoidSheaf n
    have h0 : IsOver (L := L'') m' := by
      let c : PointHom t M.monoid (ringMonoid 𝒪 T) := {
        app b h := (L''.str _).comp (m'.app b h)
        map_app b h f x := (L''.str_map f _).symm.trans (congrArg (L''.str _) (m'.map_app b h f x))
        app_map f b h x := congrArg (L''.str _) (m'.app_map f b h x) }
      have h1 : c = M.ringPointHom t := (existsUnique_pointHom ha (isMonoidSheaf_ringMonoid 𝒪) ((M.ringPointHom t).restrict ha)).unique (by
        ext B B' k w x
        refine (congrArg (fun r : HomOver a (under z ⋙ M.monoid) L''.monoid ↦ L''.str _ (r.app k w x)) hm').trans (hn k w x)) rfl
      exact fun {z B} b h x ↦ congrArg (fun r : PointHom t M.monoid (ringMonoid 𝒪 T) ↦ r.app b h x) h1
    obtain ⟨s, ⟨h1, h2⟩, h3⟩ := hm.existsUnique (𝟙 T) (Y.map_id_apply T t) hL'' m' h0
    have h4 (s : L.monoid ⟶ L''.monoid) : m.comp (HomOver.ofNatTrans s) m' (Y.map_id_apply T t) ↔ (m.restrict ha).postcomp s = n := by
      rw [PointHom.comp_ofNatTrans_iff]
      exact ⟨fun h ↦ (congrArg (fun r : PointHom t M.monoid L''.monoid ↦ r.restrict ha) h).trans hm', fun h ↦ hu _ h⟩
    refine ⟨s.toNatTrans, ⟨isOver_ofNatTrans_iff.mp (by rwa [HomOver.ofNatTrans_toNatTrans]), ?_⟩, fun s₁ ⟨h5, h6⟩ ↦ ?_⟩
    · rw [← h4, HomOver.ofNatTrans_toNatTrans]
      exact h2
    · rw [← h3 (HomOver.ofNatTrans s₁) ⟨isOver_ofNatTrans_iff.mpr h5, (h4 s₁).mpr h6⟩, HomOver.toNatTrans_ofNatTrans]

end SiteLog

end EtalePoints

end EtaleGeometry

end TauCeti
