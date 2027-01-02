/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Category.CommMonColimit
public import LogPrismatic.Etale.EtalePoints
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-!
# The presheaf inverse image along a point

Let `M` be a functor to commutative monoids on the affine étale site of a functor `Y`. For a point `t ∈ Y T` the *presheaf inverse image* of `M` is the
functor on `Et T` whose value at `B` is the colimit of the monoids `M z` over all maps from étale points `z` to `B` that send `z` to the image of `t`
(`proofs.md`, 11.13). We define it for all points at once, by a left Kan extension from the étale points to all points.

If `t` is the image of an étale point `z` under a map `a : S ⟶ T`, then a homomorphism from the presheaf inverse image to a sheaf is determined by its
values on the objects that are étale over `S`. So the sheaf inverse image along `t` is the inverse image along `a` of the restriction of `M` to
`Et S`. This uses the conditions on étale points.

## Main definitions

* `EtaleGeometry.EtalePoints.PointHom t M F`: homomorphisms from the inverse image of `M` along `t` to `F`, as families of homomorphisms.
* `EtaleGeometry.EtalePoints.ext M`: the left Kan extension of `M` to all points.

## Main results

* `EtaleGeometry.EtalePoints.existsUnique_pointHom`: extension from the objects that are étale over `S`.
* `EtaleGeometry.EtalePoints.existsUnique_ext_hom`: the universal property of the presheaf inverse image.

## Tau Ceti

Together with `LogPrismatic.Etale.Geometry`.
-/

@[expose] public section

universe u w

open CategoryTheory Limits

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜]

/-- The objects that are étale over `T`, as points of `Y`. -/
@[reducible] def overPoint {Y : 𝒜 ⥤ Type w} {T : 𝒜} (t : Y.obj T) : Et T ⥤ Y.Elements where
  obj B := Y.elementsMk ((incl T).obj B) (Y.map (ofBase B) t)
  map f := Functor.Elements.homMk ((incl T).map f) ((Y.map_comp_apply _ _ _).symm.trans (congrArg (fun k ↦ Y.map k t) (ofBase_map f)))
  map_id B := Functor.Elements.hom_ext ((incl _).map_id B)
  map_comp f g := Functor.Elements.hom_ext ((incl _).map_comp f g)

namespace EtalePoints

variable {Y : 𝒜 ⥤ Type w} {𝔼 : EtalePoints Y} {T : 𝒜} {t : Y.obj T} {M : 𝔼.Site ⥤ CommMonCat.{u}} {F : Et T ⥤ CommMonCat.{u}}

theorem map_base_comp {z z' : 𝔼.Site} (f : z ⟶ z') {U : 𝒜} (b : z'.src ⟶ U) : Y.map (Site.base f ≫ b) z.pt = Y.map b z'.pt :=
  (Y.map_comp_apply _ _ _).trans (congrArg _ (Site.map_pt f))

theorem map_comp_incl {z : 𝔼.Site} {B C : Et T} {b : z.src ⟶ (incl T).obj B} (h : Y.map b z.pt = Y.map (ofBase B) t) (f : B ⟶ C) :
    Y.map (b ≫ (incl T).map f) z.pt = Y.map (ofBase C) t :=
  (Y.map_comp_apply _ _ _).trans ((congrArg _ h).trans ((Y.map_comp_apply _ _ _).symm.trans (congrArg (fun k ↦ Y.map k t) (ofBase_map f))))

variable (t M F) in
/-- **Homomorphisms from the inverse image of `M` along `t` to `F`**: compatible homomorphisms `M z → F B` for all maps from étale points `z` to
objects `B` of `Et T` over `Y`. -/
@[ext]
structure PointHom where
  /-- The homomorphism for a map `b`. -/
  app {z : 𝔼.Site} {B : Et T} (b : z.src ⟶ (incl T).obj B) (h : Y.map b z.pt = Y.map (ofBase B) t) : M.obj z →* F.obj B
  map_app {z : 𝔼.Site} {B C : Et T} (b : z.src ⟶ (incl T).obj B) (h : Y.map b z.pt = Y.map (ofBase B) t) (f : B ⟶ C) (x : M.obj z) :
    (F.map f).hom (app b h x) = app (b ≫ (incl T).map f) (map_comp_incl h f) x
  app_map {z z' : 𝔼.Site} {B : Et T} (f : z ⟶ z') (b : z'.src ⟶ (incl T).obj B) (h : Y.map b z'.pt = Y.map (ofBase B) t) (x : M.obj z) :
    app b h ((M.map f).hom x) = app (Site.base f ≫ b) ((map_base_comp f b).trans h) x

namespace PointHom

theorem app_congr (m : PointHom t M F) {z : 𝔼.Site} {B : Et T} {b b' : z.src ⟶ (incl T).obj B} (e : b = b') (h : Y.map b z.pt = Y.map (ofBase B) t)
    (x : M.obj z) : m.app b h x = m.app b' (e ▸ h) x := by
  subst e; rfl

end PointHom

section Restrict

variable {z : 𝔼.Site} {a : z.src ⟶ T} (ha : Y.map a z.pt = t)

include ha in
theorem map_under {B : Et z.src} {B' : Et T} {k : (incl z.src).obj B ⟶ (incl T).obj B'} (w : ofBase B ≫ k = a ≫ ofBase B') :
    Y.map k ((under z).obj B).pt = Y.map (ofBase B') t :=
  (Y.map_comp_apply _ _ _).symm.trans ((congrArg (fun k ↦ Y.map k z.pt) w).trans ((Y.map_comp_apply _ _ _).trans (congrArg _ ha)))

/-- The values on the objects that are étale over the source of an étale point `z`. -/
def PointHom.restrict (m : PointHom t M F) : HomOver a (under z ⋙ M) F where
  app {B _} k w := m.app (z := (under z).obj B) k (map_under ha w)
  map_app {B _ _} k w f' x := m.map_app (z := (under z).obj B) k (map_under ha w) f' x
  app_map f k w x := m.app_map ((under z).map f) k (map_under ha w) x

section Value

variable (n : HomOver a (under z ⋙ M) F)

/-- `v` is the value at `x` and `b` of the extension of `n`. -/
private def IsValue {w : 𝔼.Site} {B : Et T} (b : w.src ⟶ (incl T).obj B) (x : M.obj w) (v : F.obj B) : Prop :=
  ∀ {C : Et T} (f : B ⟶ C) (D : Et z.src) (p : w ⟶ (under z).obj D) (k : (incl _).obj D ⟶ (incl T).obj C) (hk : ofBase D ≫ k = a ≫ ofBase C)
    (_ : Site.base p ≫ k = b ≫ (incl T).map f), (F.map f).hom v = n.app k hk ((M.map p).hom x)

variable (hF : IsMonoidSheaf (covers T) F)
include hF

/-- The value does not depend on the chosen object over `S`. -/
private theorem agree {w : 𝔼.Site} (x : M.obj w) {C : Et T} {D D' : Et z.src} (p : w ⟶ (under z).obj D) (p' : w ⟶ (under z).obj D')
    (k : (incl _).obj D ⟶ (incl T).obj C) (k' : (incl _).obj D' ⟶ (incl T).obj C) (hk : ofBase D ≫ k = a ≫ ofBase C)
    (hk' : ofBase D' ≫ k' = a ≫ ofBase C) (h : Site.base p ≫ k = Site.base p' ≫ k') :
    n.app k hk ((M.map p).hom x) = n.app k' hk' ((M.map p').hom x) := by
  have h0 : (incl z.src).map (fromSelf D) ≫ k = (incl z.src).map (fromSelf D') ≫ k' := eq_of_ofBase_self (by
    rw [ofBase_map_assoc, ofBase_map_assoc, hk, hk'])
  obtain ⟨D₁, i, i', d, -, rfl, rfl⟩ := EtaleGeometry.exists_common (fromSelf D) (fromSelf D') k k' h0
  have hd : ofBase D₁ ≫ d = a ≫ ofBase C := by rw [← hk, ofBase_map_assoc]
  obtain ⟨ι, _, U, c, hc, H⟩ := 𝔼.exists_equalizer (f := Site.base (p ≫ (under z).map i)) (g := Site.base (p' ≫ (under z).map i')) w.property
    ((Site.map_pt (p ≫ (under z).map i)).symm ▸ ((under z).obj D₁).property)
    ((Site.map_pt (p ≫ (under z).map i)).trans (Site.map_pt (p' ≫ (under z).map i')).symm) d (by
      rw [Site.base_comp, Site.base_comp, Category.assoc, Category.assoc]; exact h)
  obtain ⟨C', f, e, hf, he⟩ := hc.exists_isCovering
  refine hF.ext hf fun j ↦ ?_
  obtain ⟨S, b, c', hb, hb', hb''⟩ := H j
  obtain ⟨D₂, j₀, e', he'⟩ := exists_map b hb
  have h1 : p ≫ (under z).map (i ≫ j₀) = p' ≫ (under z).map (i' ≫ j₀) := Site.hom_ext (by
    have h2 : (Site.base (p ≫ (under z).map i) ≫ (incl _).map j₀) ≫ e'.hom = (Site.base (p' ≫ (under z).map i') ≫ (incl _).map j₀) ≫ e'.hom := by
      rw [Category.assoc, Category.assoc, he', hb']
    have h3 := (cancel_mono e'.hom).mp h2
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc]
    exact h3)
  let l : (incl _).obj D₂ ⟶ (incl T).obj (C' j) := e'.hom ≫ c' ≫ (e j).inv
  have hl : (incl _).map j₀ ≫ l = d ≫ (incl T).map (f j) := by
    rw [reassoc_of% he', reassoc_of% hb'', ← he j, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hl' : ofBase D₂ ≫ l = a ≫ ofBase (C' j) := by
    rw [← ofBase_map j₀, Category.assoc, hl, reassoc_of% hd, ofBase_map]
  have key {D₀ : Et z.src} (q : w ⟶ (under z).obj D₀) (i₀ : D₀ ⟶ D₁) (hq : ofBase D₀ ≫ (incl _).map i₀ ≫ d = a ≫ ofBase C) :
      (F.map (f j)).hom (n.app ((incl _).map i₀ ≫ d) hq ((M.map q).hom x)) = n.app l hl' ((M.map (q ≫ (under z).map (i₀ ≫ j₀))).hom x) := by
    rw [n.map_app, map_comp_apply]
    refine Eq.trans ?_ (n.app_map (i₀ ≫ j₀) l hl' _).symm
    exact n.app_congr (by rw [Functor.map_comp, Category.assoc, Category.assoc, hl]) _ _
  rw [key, key, h1]

omit hF in
/-- Étale locally on `B`, a map from an étale point to `B` factors through an object over `S`. -/
private theorem exists_local (ha : Y.map a z.pt = t) {w : 𝔼.Site} {B : Et T} (b : w.src ⟶ (incl T).obj B)
    (h : Y.map b w.pt = Y.map (ofBase B) t) : ∃ (ι : Type) (_ : Finite ι) (C : ι → Et T) (f : ∀ j, B ⟶ C j), (covers T).IsCovering f ∧
      ∀ j, ∃ (D : Et z.src) (p : w ⟶ (under z).obj D) (k : (incl _).obj D ⟶ (incl T).obj (C j)), ofBase D ≫ k = a ≫ ofBase (C j) ∧
        Site.base p ≫ k = b ≫ (incl T).map (f j) := by
  have h0 : Y.map b w.pt = Y.map (a ≫ ofBase B) z.pt := h.trans ((Y.map_comp_apply _ _ _).trans (congrArg _ ha)).symm
  obtain ⟨ι, hι, U, c, hc, H⟩ := 𝔼.exists_common w.property z.property b (a ≫ ofBase B) h0
  obtain ⟨C, f, e, hf, he⟩ := hc.exists_isCovering
  refine ⟨ι, hι, C, f, hf, fun j ↦ ?_⟩
  obtain ⟨S, b₁, b₂, c', hS, hb, h1, h2⟩ := H j
  let w' : 𝔼.Site := .mk _ hS
  obtain ⟨D, e', he'⟩ := exists_under (z := z) (z' := w') (Site.homMk b₂ hb.symm)
  have he₁ : ofBase D ≫ Site.base e'.hom = b₂ := congrArg Site.base he'
  have he₂ : Site.base e'.inv ≫ Site.base e'.hom = 𝟙 _ := congrArg Site.base e'.inv_hom_id
  have h3 : c j ≫ (e j).inv = (incl T).map (f j) := by rw [← he j, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨D, Site.homMk (z' := w') b₁ rfl ≫ e'.inv, Site.base e'.hom ≫ c' ≫ (e j).inv, ?_, ?_⟩
  · rw [reassoc_of% he₁, reassoc_of% h2, h3, ofBase_map]
  · rw [Site.base_comp, Category.assoc, reassoc_of% he₂, Site.base_homMk, reassoc_of% h1, h3]

/-- The condition on a value can be checked on a cover. -/
private theorem isValue_of_cover {w : 𝔼.Site} {B : Et T} {b : w.src ⟶ (incl T).obj B} {x : M.obj w} {v : F.obj B} {ι : Type} [Finite ι]
    {C : ι → Et T} {f : ∀ j, B ⟶ C j} (hf : (covers T).IsCovering f)
    (hv : ∀ j, ∃ (D : Et z.src) (p : w ⟶ (under z).obj D) (k : (incl _).obj D ⟶ (incl T).obj (C j)) (hk : ofBase D ≫ k = a ≫ ofBase (C j)),
      Site.base p ≫ k = b ≫ (incl T).map (f j) ∧ (F.map (f j)).hom v = n.app k hk ((M.map p).hom x)) : IsValue n b x v := by
  intro C₀ g D₀ p₀ k₀ hk₀ hp₀
  obtain ⟨E, g', f', hg, hE⟩ := (covers T).exists_baseChange hf g
  refine hF.ext hE fun j ↦ ?_
  obtain ⟨D, p, k, hk, hp, hj⟩ := hv j
  rw [← map_comp_apply, ← hg j, map_comp_apply, hj, n.map_app, n.map_app]
  exact agree n hF x _ _ _ _ _ _ (by rw [reassoc_of% hp, reassoc_of% hp₀, ← Functor.map_comp, ← Functor.map_comp, hg])

private theorem exists_isValue (ha : Y.map a z.pt = t) {w : 𝔼.Site} {B : Et T} (b : w.src ⟶ (incl T).obj B) (h : Y.map b w.pt = Y.map (ofBase B) t)
    (x : M.obj w) : ∃ v, IsValue n b x v := by
  obtain ⟨ι, _, C, f, hf, H⟩ := exists_local ha b h
  choose D p k hk hp using H
  obtain ⟨v, hv, -⟩ := hF.existsUnique hf (fun j ↦ n.app (k j) (hk j) ((M.map (p j)).hom x)) fun i j Z c₁ c₂ hc ↦ by
    rw [n.map_app, n.map_app]
    exact agree n hF x _ _ _ _ _ _ (by rw [reassoc_of% hp i, reassoc_of% hp j, ← Functor.map_comp, ← Functor.map_comp, hc])
  exact ⟨v, isValue_of_cover n hF hf fun j ↦ ⟨D j, p j, k j, hk j, hp j, hv j⟩⟩

omit hF in
private theorem IsValue.map {w : 𝔼.Site} {B C : Et T} {b : w.src ⟶ (incl T).obj B} {x : M.obj w} {v : F.obj B} (hv : IsValue n b x v) (f : B ⟶ C) :
    IsValue n (b ≫ (incl T).map f) x ((F.map f).hom v) := fun f' D p k hk hp ↦ by
  rw [← map_comp_apply]
  exact hv (f ≫ f') D p k hk (by rw [hp, Category.assoc, Functor.map_comp])

private theorem IsValue.precomp (ha : Y.map a z.pt = t) {w w' : 𝔼.Site} (g : w ⟶ w') {B : Et T} {b : w'.src ⟶ (incl T).obj B}
    (h : Y.map b w'.pt = Y.map (ofBase B) t) {x : M.obj w} {v : F.obj B} (hv : IsValue n b ((M.map g).hom x) v) :
    IsValue n (Site.base g ≫ b) x v := by
  obtain ⟨ι, _, C, f, hf, H⟩ := exists_local ha b h
  choose D p k hk hp using H
  exact isValue_of_cover n hF hf fun j ↦ ⟨D j, g ≫ p j, k j, hk j, by rw [Site.base_comp, Category.assoc, hp, Category.assoc], by
    rw [hv (f j) (D j) (p j) (k j) (hk j) (hp j), map_comp_apply]⟩

private theorem isValue_unique (ha : Y.map a z.pt = t) {w : 𝔼.Site} {B : Et T} {b : w.src ⟶ (incl T).obj B} (h : Y.map b w.pt = Y.map (ofBase B) t)
    {x : M.obj w} {v v' : F.obj B} (hv : IsValue n b x v) (hv' : IsValue n b x v') : v = v' := by
  obtain ⟨ι, _, C, f, hf, H⟩ := exists_local ha b h
  choose D p k hk hp using H
  exact hF.ext hf fun j ↦ (hv (f j) _ _ _ (hk j) (hp j)).trans (hv' (f j) _ _ _ (hk j) (hp j)).symm

end Value

/-- **Extension of homomorphisms** (`proofs.md`, 11.13). If `t` is the image of an étale point `z` under `a`, a homomorphism from the inverse image of `M`
along `t` to a sheaf is determined by its values on the objects that are étale over the source of `z`, and all values are possible. -/
theorem existsUnique_pointHom (hF : IsMonoidSheaf (covers T) F) (n : HomOver a (under z ⋙ M) F) : ∃! m : PointHom t M F, m.restrict ha = n := by
  choose v hv using fun {w : 𝔼.Site} {B : Et T} (b : w.src ⟶ (incl T).obj B) (h : Y.map b w.pt = Y.map (ofBase B) t) (x : M.obj w) ↦
    exists_isValue n hF ha b h x
  have hu {w : 𝔼.Site} {B : Et T} {b : w.src ⟶ (incl T).obj B} (h : Y.map b w.pt = Y.map (ofBase B) t) {x : M.obj w} {y : F.obj B}
      (hy : IsValue n b x y) : v b h x = y := isValue_unique n hF ha h (hv b h x) hy
  refine ⟨{
    app {w B} b h := {
      toFun := v b h
      map_one' := hu h fun f D p k hk _ ↦ by rw [map_one, map_one, map_one]
      map_mul' x y := hu h fun f D p k hk hp ↦ by
        rw [map_mul, map_mul, map_mul, hv b h x f D p k hk hp, hv b h y f D p k hk hp] }
    map_app b h f x := (hu _ (IsValue.map n (hv b h x) f)).symm
    app_map g b h x := (hu _ (IsValue.precomp n hF ha g h (hv b h _))).symm }, ?_, fun m hm ↦ ?_⟩
  · ext B B' k w x
    refine hu _ fun f D p k' hk' hp ↦ ?_
    rw [n.map_app]
    have h1 := agree n hF x (𝟙 _) p (k ≫ (incl T).map f) k' (by rw [reassoc_of% w, ofBase_map]) hk' (by
      rw [Site.base_id, Category.id_comp]; exact hp.symm)
    rwa [M.map_id] at h1
  · ext w B b h x
    refine (hu h fun f D p k hk hp ↦ ?_).symm
    rw [← hm]
    refine (m.map_app b h f x).trans (Eq.trans ?_ (m.app_map p k _ x).symm)
    exact m.app_congr hp.symm _ x

end Restrict

end EtalePoints

end EtaleGeometry

end TauCeti
