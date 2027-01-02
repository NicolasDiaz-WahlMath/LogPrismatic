/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.PointInverseImage
public import LogPrismatic.Etale.Restriction

/-!
# The family of inverse images of a log structure on étale points

Let `M` be a log structure on the affine étale site of a functor `Y`. Its inverse images along all points of `Y` form a log structure on `Y` in the sense
of `LogFamily` (`proofs.md`, 11.13). The main point is that the homomorphisms between the inverse images are strict.

## Main results

* `EtaleGeometry.EtalePoints.SiteLog.isInverseImage_of_comp`: the homomorphisms between the inverse images are strict.
* `EtaleGeometry.EtalePoints.SiteLog.nonempty_inverseImages`: the log structure on `Y` with inverse images of `M` as its values.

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

variable {Y : 𝒜 ⥤ Type w} {𝔼 : EtalePoints Y} {T T' T'' : 𝒜} {t : Y.obj T} {t' : Y.obj T'} {t'' : Y.obj T''} {𝒪 : 𝒜 ⥤ CommRingCat.{u}}

theorem PointHom.comp_trans {M : 𝔼.Site ⥤ CommMonCat.{u}} {F : Et T ⥤ CommMonCat.{u}} {F' : Et T' ⥤ CommMonCat.{u}} {F'' : Et T'' ⥤ CommMonCat.{u}}
    {m : PointHom t M F} {m' : PointHom t' M F'} {m'' : PointHom t'' M F''} {g : T ⟶ T'} {g' : T' ⟶ T''} {g'' : T ⟶ T''} (hg : g ≫ g' = g'')
    {s : HomOver g F F'} {s' : HomOver g' F' F''} {s'' : HomOver g'' F F''} (ht : Y.map g t = t') (ht' : Y.map g' t' = t'') (ht'' : Y.map g'' t = t'')
    (h : m.comp s m' ht) (h' : m'.comp s' m'' ht') (hs : HomOver.IsComp s s' s'') : m.comp s'' m'' ht'' := fun {z B B''} b hb k w x ↦ by
  subst hg
  obtain ⟨B', u, v, sq, hv, rfl⟩ := HomOver.exists_factor k w
  rw [hs u v sq.w hv, h b hb u sq.w, h' _ _ v hv]
  exact m''.app_congr (Category.assoc _ _ _) _ x

theorem PointHom.comp_toNatTrans {M : 𝔼.Site ⥤ CommMonCat.{u}} {F G : Et T ⥤ CommMonCat.{u}} (m : PointHom t M F) (s : HomOver (𝟙 T) F G) :
    m.comp s (m.postcomp s.toNatTrans) (Y.map_id_apply T t) := by
  have h : m.comp (HomOver.ofNatTrans s.toNatTrans) (m.postcomp s.toNatTrans) (Y.map_id_apply T t) := PointHom.comp_ofNatTrans_iff.mpr rfl
  rw [HomOver.ofNatTrans_toNatTrans] at h
  exact @h

/-- If `m₁` is the composition of `m` with a homomorphism over the identity, then compositions with `m₁` can be tested for `m`. -/
theorem PointHom.comp_of_isComp {M : 𝔼.Site ⥤ CommMonCat.{u}} {F G : Et T ⥤ CommMonCat.{u}} {F' : Et T' ⥤ CommMonCat.{u}} {m : PointHom t M F}
    {m₁ : PointHom t M G} {m' : PointHom t' M F'} {g : T ⟶ T'} {s : HomOver (𝟙 T) F G} {s' : HomOver g G F'} {s'' : HomOver g F F'}
    (h : m.comp s m₁ (Y.map_id_apply T t)) (ht : Y.map g t = t') (h'' : m.comp s'' m' ht) (hs : HomOver.IsComp s s' s'') : m₁.comp s' m' ht :=
  fun z B B' b hb k w x ↦ by
    have h1 := h b hb ((incl T).map (𝟙 B)) (HomOver.ofBase_map_id _) x
    have e1 : b ≫ (incl T).map (𝟙 B) = b := by rw [CategoryTheory.Functor.map_id, Category.comp_id]
    have e2 : (incl T).map (𝟙 B) ≫ k = k := by rw [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← m₁.app_congr e1 (by rw [e1, hb]), ← h1, ← hs _ k (HomOver.ofBase_map_id _) w (by rw [e2, w]), s''.app_congr e2]
    exact h'' b hb k w x

namespace SiteLog

variable {M : SiteLog 𝔼 𝒪} {L : PrelogStructure 𝒪 T} {L' : PrelogStructure 𝒪 T'} {m : PointHom t M.monoid L.monoid} {m' : PointHom t' M.monoid L'.monoid}

/-- A strict homomorphism over the identity from an inverse image along `t` gives an inverse image along `t`. -/
theorem IsInverseImageAt.of_comp (hm : IsInverseImageAt m) {L₁ : PrelogStructure 𝒪 T} {m₁ : PointHom t M.monoid L₁.monoid}
    {s : HomOver (𝟙 T) L.monoid L₁.monoid} (hs : IsInverseImage s) (h : m.comp s m₁ (Y.map_id_apply T t)) : IsInverseImageAt m₁ := by
  obtain ⟨e, he, he'⟩ := (isInverseImage_id hm.isLogStructure).exists_iso hs
  refine hm.of_iso hs.isLogStructure e he (PointHom.comp_ofNatTrans_iff.mp ?_)
  have h1 : HomOver.ofNatTrans e.hom = s := .trans (by ext B B' k w x; exact (app_map_apply e.hom (homMk k (w.trans (Category.id_comp _))) x).symm) he'
  rw [h1]
  exact @h

/-- The homomorphism between the inverse images for an étale map is strict. -/
private theorem isInverseImage_of_isEt (hm : IsInverseImageAt m) (hm' : IsInverseImageAt m') {g : T ⟶ T'} (hg : TauCeti.EtaleGeometry.isEt g) (ht : Y.map g t = t')
    {s : HomOver g L.monoid L'.monoid} (hs : PrelogStructure.IsOver g s) (hs' : m.comp s m' ht) : IsInverseImage s where
  isLogStructure := hm'.isLogStructure
  isOver := hs
  existsUnique_factor {L''} hL'' q hq := by
    have hb {z : 𝔼.Site} {B : Et T'} {b : z.src ⟶ (incl T').obj B} (h : Y.map b z.pt = Y.map (ofBase B) t') :
        Y.map (b ≫ (resIso hg B).inv) z.pt = Y.map (ofBase (resObj hg B)) t := by
      rw [Y.map_comp_apply, h, ← ht, ← Y.map_comp_apply, ← Y.map_comp_apply, ofBase_resIso_inv]
    let c : PointHom t' M.monoid L''.monoid := {
      app {z B} b h := (q.app (resIso hg B).hom (ofBase_resIso hg B)).comp (m.app (b ≫ (resIso hg B).inv) (hb h))
      map_app {z B C} b h f x := by
        refine (q.map_app _ (ofBase_resIso hg B) f _).trans ?_
        refine ((q.app_congr (res_map_resIso hg f).symm _ _).trans (q.app_map ((res hg).map f) _ (ofBase_resIso hg C) _).symm).trans ?_
        refine congrArg (q.app _ (ofBase_resIso hg C)) ((m.map_app _ (hb h) _ x).trans (m.app_congr ?_ _ x))
        rw [res_map, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
      app_map {z z' B} f b h x := congrArg (q.app _ (ofBase_resIso hg B)) ((m.app_map f _ (hb h) x).trans (m.app_congr (Category.assoc _ _ _).symm _ x)) }
    have hc : IsOver (L := L'') c := fun {z B} b h x ↦ by
      refine (hq _ (ofBase_resIso hg B) _).trans ((congrArg (𝒪.map (resIso hg B).hom).hom (hm.isOver _ (hb h) x)).trans ?_)
      rw [← ring_map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hqc : m.comp q c ht := fun z B B' b h k w x ↦ by
      have w' : ofBase B ≫ k ≫ (resIso hg B').inv = ofBase (resObj hg B') := by rw [← Category.assoc, w, Category.assoc, ofBase_resIso_inv]
      have h1 := (m.map_app b h (homMk (C := resObj hg B') (k ≫ (resIso hg B').inv) w') x).symm
      refine Eq.trans ?_ (congrArg (q.app _ (ofBase_resIso hg B')) (h1.symm.trans (m.app_congr (by
        rw [map_homMk, Category.assoc]) _ x)))
      refine Eq.trans ?_ (q.app_map _ _ (ofBase_resIso hg B') _).symm
      exact q.app_congr (by rw [map_homMk, Category.assoc, Iso.inv_hom_id, Category.comp_id]) w _
    have key (r : L'.monoid ⟶ L''.monoid) (hr : r ≫ L''.strHom = L'.strHom) : s.postcomp r = q ↔ m'.postcomp r = c := by
      constructor
      · rintro rfl
        ext z B b h x
        refine congrArg (r.app B).hom ?_
        refine Eq.trans ?_ (hs' _ (hb h) _ (ofBase_resIso hg B) x).symm
        exact m'.app_congr (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]) _ x
      · intro h
        refine (hm.existsUnique g ht hL'' c hc).unique ⟨hs.postcomp hr, fun _ _ _ b hb k w x ↦ ?_⟩ ⟨hq, hqc⟩
        rw [← h]
        exact congrArg (r.app _).hom (hs' b hb k w x)
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ := hm'.existsUnique (𝟙 T') (Y.map_id_apply T' t') hL'' c hc
    have h4 := isOver_ofNatTrans_iff.mp (show PrelogStructure.IsOver _ (HomOver.ofNatTrans r.toNatTrans) by rwa [HomOver.ofNatTrans_toNatTrans])
    refine ⟨r.toNatTrans, ⟨h4, (key _ h4).mpr (PointHom.comp_ofNatTrans_iff.mp (by rwa [HomOver.ofNatTrans_toNatTrans]))⟩, fun r' ⟨h5, h6⟩ ↦ ?_⟩
    rw [← h3 (HomOver.ofNatTrans r') ⟨isOver_ofNatTrans_iff.mpr h5, PointHom.comp_ofNatTrans_iff.mpr ((key r' h5).mp h6)⟩,
      HomOver.toNatTrans_ofNatTrans]

/-- If `t` is the image of an étale point, the homomorphisms between the inverse images at `t` and at its images are strict. -/
private theorem isInverseImage_of_point [IsEtaleSheaf 𝒪] (hm : IsInverseImageAt m) (hm' : IsInverseImageAt m') {g : T ⟶ T'} (ht : Y.map g t = t')
    {s : HomOver g L.monoid L'.monoid} (hs : PrelogStructure.IsOver g s) (hs' : m.comp s m' ht) {z : 𝔼.Site} {a : z.src ⟶ T} (ha : Y.map a z.pt = t) :
    IsInverseImage s :=
  ((hm.restrict ha).comp_iff (L'' := L') (h'' := m'.restrict ((Y.map_comp_apply _ _ _).trans ((congrArg _ ha).trans ht))) rfl hs fun u v hu hv _ x ↦
    (hs' (z := (under z).obj _) u (map_under ha hu) v hv x).symm).mpr (hm'.restrict _)

/-- **The homomorphisms between the inverse images are strict** (`proofs.md`, 11.13). -/
theorem isInverseImage_of_comp [IsEtaleSheaf 𝒪] [EssentiallySmall.{u} 𝔼.Site] (hm : IsInverseImageAt m) (hm' : IsInverseImageAt m') {g : T ⟶ T'}
    (ht : Y.map g t = t') {s : HomOver g L.monoid L'.monoid} (hs : PrelogStructure.IsOver g s) (hs' : m.comp s m' ht) : IsInverseImage s := by
  obtain ⟨ι, _, C, c, hc, H⟩ := 𝔼.exists_point t
  obtain ⟨C', c', g', hc', sq⟩ := hc.exists_isPushout g
  choose S z a hS ha using H
  choose N n hn using fun i ↦ M.exists_isInverseImageAt (Y.map (c i) t)
  choose N' n' hn' using fun i ↦ M.exists_isInverseImageAt (Y.map (c' i) t')
  have h1 (i : ι) : Y.map (g' i) (Y.map (c i) t) = Y.map (c' i) t' := by
    rw [← Y.map_comp_apply, (sq i).w, Y.map_comp_apply, ht]
  choose r hr using fun i ↦ (hm.existsUnique (c i) rfl (hn i).isLogStructure (n i) (hn i).isOver).exists
  choose r' hr' using fun i ↦ (hm'.existsUnique (c' i) rfl (hn' i).isLogStructure (n' i) (hn' i).isOver).exists
  choose q hq using fun i ↦ ((hn i).existsUnique (g' i) (h1 i) (hn' i).isLogStructure (n' i) (hn' i).isOver).exists
  have h2 (i : ι) : IsInverseImage (q i) :=
    isInverseImage_of_point (hn i) (hn' i) (h1 i) (hq i).1 (hq i).2 (z := .mk (z i) (hS i)) (a := a i) (ha i)
  choose e he using fun i ↦ HomOver.exists_isComp (r i) (q i) (sq i).w
  choose e' he' using fun i ↦ HomOver.exists_isComp s (r' i) (g'' := g ≫ c' i) rfl
  have h3 (i : ι) : Y.map (g ≫ c' i) t = Y.map (c' i) t' := by rw [Y.map_comp_apply, ht]
  have h4 (i : ι) : e i = e' i := (hm.existsUnique (g ≫ c' i) (h3 i) (hn' i).isLogStructure (n' i) (hn' i).isOver).unique
    ⟨IsOver.of_isComp (sq i).w (hr i).1 (hq i).1 (he i), PointHom.comp_trans (sq i).w rfl (h1 i) (h3 i) (hr i).2 (hq i).2 (he i)⟩
    ⟨IsOver.of_isComp rfl hs (hr' i).1 (he' i), PointHom.comp_trans rfl ht rfl (h3 i) hs' (hr' i).2 (he' i)⟩
  refine isInverseImage_of_cover hm'.isLogStructure hs hc'.isEt hc'.eq_top (h₁ := r')
    (fun i ↦ isInverseImage_of_isEt (hm') (hn' i) (hc'.isEt i) rfl (hr' i).1 (hr' i).2) (fun i ↦ rfl) (h₂ := e') (fun i ↦ he' i) fun i ↦ ?_
  rw [← h4 i]
  exact ((isInverseImage_of_isEt hm (hn i) (hc.isEt i) rfl (hr i).1 (hr i).2).comp_iff (sq i).w (hq i).1 (he i)).mp (h2 i)

variable (M) in
/-- **A choice of inverse images** of a log structure `M` on the affine étale site of `Y`: a log structure on `Y` whose value at every point `t` is an
inverse image of `M` along `t`. -/
structure InverseImages where
  /-- The log structure on `Y`. -/
  family : LogFamily 𝒪 Y
  /-- The homomorphisms from the inverse images. -/
  hom {T : 𝒜} (t : Y.obj T) : PointHom t M.monoid (family.log t).monoid
  isInverseImageAt {T : 𝒜} (t : Y.obj T) : IsInverseImageAt (hom t)
  comp_map {T T' : 𝒜} (g : T ⟶ T') {t : Y.obj T} {t' : Y.obj T'} (ht : Y.map g t = t') : (hom t).comp (family.map g ht) (hom t') ht

variable (M) in
/-- **Inverse images can be chosen compatibly** (`proofs.md`, 11.13). -/
theorem nonempty_inverseImages [IsEtaleSheaf 𝒪] [EssentiallySmall.{u} 𝔼.Site] : Nonempty M.InverseImages := by
  choose L m hm using fun {T : 𝒜} (t : Y.obj T) ↦ M.exists_isInverseImageAt t
  choose s hs using fun {T T' : 𝒜} (g : T ⟶ T') {t : Y.obj T} {t' : Y.obj T'} (ht : Y.map g t = t') ↦
    ((hm t).existsUnique g ht (hm t').isLogStructure (m t') (hm t').isOver).exists
  have hu {T T' : 𝒜} {g : T ⟶ T'} {t : Y.obj T} {t' : Y.obj T'} (ht : Y.map g t = t') {r r' : HomOver g (L t).monoid (L t').monoid}
      (h1 : PrelogStructure.IsOver g r) (h2 : (m t).comp r (m t') ht) (h1' : PrelogStructure.IsOver g r') (h2' : (m t).comp r' (m t') ht) : r = r' :=
    ((hm t).existsUnique g ht (hm t').isLogStructure (m t') (hm t').isOver).unique ⟨h1, h2⟩ ⟨h1', h2'⟩
  exact ⟨⟨{
    log := L
    isLogStructure t := (hm t).isLogStructure
    map := s
    isInverseImage g _ _ ht := isInverseImage_of_comp (hm _) (hm _) ht (hs g ht).1 (hs g ht).2
    map_id {T} t := hu (Y.map_id_apply T t) (hs _ _).1 (hs _ _).2 (isOver_id _) (PointHom.comp_ofNatTrans_iff.mpr rfl)
    isComp {T T' T'' g g' g''} hg {t t' t''} ht ht' ht'' := by
      obtain ⟨r, hr⟩ := HomOver.exists_isComp (s g ht) (s g' ht') hg
      have h1 : r = s g'' ht'' := hu ht'' (IsOver.of_isComp hg (hs g ht).1 (hs g' ht').1 hr) (PointHom.comp_trans hg ht ht' ht'' (hs g ht).2 (hs g' ht').2 hr)
        (hs _ _).1 (hs _ _).2
      rw [← h1]
      exact @hr }, m, hm, fun {T T'} g {t t'} ht ↦ (hs g ht).2⟩⟩

end SiteLog

end EtalePoints

end EtaleGeometry

end TauCeti
