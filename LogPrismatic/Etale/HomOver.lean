/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.Geometry
public import LogPrismatic.Category.AssociatedSheaf

/-!
# Homomorphisms of sheaves of monoids over a map of the base

Let `𝒜` be a category with étale sites (`EtaleGeometry 𝒜`), and let `g : X ⟶ X'` be a map of `𝒜`. The pushout along `g` sends objects of
`Et X` to objects of `Et X'` and covering families to covering families (`proofs.md`, 8.2 (c)). For sheaves of monoids `F` on `Et X` and
`F'` on `Et X'` one needs the homomorphisms `F ⟶ g_* F'`. We define them without choosing pushouts, as compatible families of
homomorphisms `F(B) → F'(B')`, one for each map `B ⟶ B'` over `g`, where `B` is étale over `X` and `B'` over `X'`. The value for
`B ⟶ g^* B` determines all others, so this is the same thing.

## Main definitions

* `EtaleGeometry.HomOver g F F'`: homomorphisms `F ⟶ g_* F'`.
* `EtaleGeometry.HomOver.comp`: their composition.
* `EtaleGeometry.HomOver.IsComp`: the condition that a homomorphism is the composition of two others.

## Main results

* `EtaleGeometry.HomOver.existsUnique_extend`: homomorphisms into a sheaf extend uniquely along locally bijective maps.

## Tau Ceti

Together with `LogPrismatic.Etale.Geometry`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {X X' X'' : 𝒜} {g : X ⟶ X'} {g' : X' ⟶ X''}

/-- Extending a commutative square over `g` on the side of `X'`. -/
theorem square_map {B C : Et X} {B' C' D' : Et X'} {f : B ⟶ C} {k : (incl X).obj B ⟶ (incl X').obj B'}
    {h : (incl X).obj C ⟶ (incl X').obj C'} {f' : B' ⟶ C'} (sq : (incl X).map f ≫ h = k ≫ (incl X').map f') (a : C' ⟶ D') :
    (incl X).map f ≫ h ≫ (incl X').map a = k ≫ (incl X').map (f' ≫ a) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (incl X').map a) sq).trans ((Category.assoc _ _ _).trans
    (congrArg (k ≫ ·) ((incl X').map_comp f' a).symm)))

/-- Composition of commutative squares over `g`. -/
theorem square_comp {B C D : Et X} {B' C' D' : Et X'} {f : B ⟶ C} {f₁ : C ⟶ D}
    {k : (incl X).obj B ⟶ (incl X').obj B'} {h : (incl X).obj C ⟶ (incl X').obj C'}
    {m : (incl X).obj D ⟶ (incl X').obj D'} {f' : B' ⟶ C'} {f₁' : C' ⟶ D'} (sq : (incl X).map f ≫ h = k ≫ (incl X').map f')
    (sq₁ : (incl X).map f₁ ≫ m = h ≫ (incl X').map f₁') : (incl X).map (f ≫ f₁) ≫ m = k ≫ (incl X').map (f' ≫ f₁') :=
  ((congrArg (· ≫ m) ((incl X).map_comp f f₁)).trans (Category.assoc _ _ _)).trans
    ((congrArg ((incl X).map f ≫ ·) sq₁).trans (square_map sq f₁'))

variable (g) in
/-- **Homomorphisms `F ⟶ g_* F'`** for a map `g : X ⟶ X'` of bounded prisms and functors `F` on `E(X)` and `F'` on `E(X')`: compatible
homomorphisms `F(B) → F'(B')` for all maps `B ⟶ B'` over `g`. -/
@[ext]
structure HomOver (F : Et X ⥤ CommMonCat.{u}) (F' : Et X' ⥤ CommMonCat.{u}) where
  /-- The homomorphism for a map `k : B ⟶ B'` over `g`. -/
  app {B : Et X} {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B') :
    F.obj B →* F'.obj B'
  map_app {B : Et X} {B' C' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B')
    (f' : B' ⟶ C') (x : F.obj B) : (F'.map f').hom (app k w x) =
      app (k ≫ (incl X').map f') 
      (by rw [reassoc_of% w, ofBase_map]) x
  app_map {B C : Et X} {B' : Et X'} (f : B ⟶ C) (k : (incl X).obj C ⟶ (incl X').obj B')
    (w : ofBase C ≫ k = g ≫ ofBase B') (x : F.obj B) : app k w ((F.map f).hom x) = app ((incl X).map f ≫ k) ((ofBase_map_assoc f k).trans w) x

namespace HomOver

variable {F G : Et X ⥤ CommMonCat.{u}} {F' G' : Et X' ⥤ CommMonCat.{u}} {F'' : Et X'' ⥤ CommMonCat.{u}}

theorem app_congr (t : HomOver g F F') {B : Et X} {B' : Et X'} {k k' : (incl X).obj B ⟶ (incl X').obj B'}
    (h : k = k') (w : ofBase B ≫ k = g ≫ ofBase B') (x : F.obj B) : t.app k w x = t.app k' (h ▸ w) x := by
  subst h; rfl

/-- The restriction along a map `F ⟶ G`. -/
def precomp (η : F ⟶ G) (t : HomOver g G F') : HomOver g F F' where
  app k w := (t.app k w).comp (η.app _).hom
  map_app k w f' _ := t.map_app k w f' _
  app_map f k w x := (congrArg (t.app k w) (app_map_apply η f x)).trans (t.app_map f k w _)

/-- The composition with a map `F' ⟶ G'`. -/
def postcomp (t : HomOver g F F') (η : F' ⟶ G') : HomOver g F G' where
  app k w := (η.app _).hom.comp (t.app k w)
  map_app k w f' x := (app_map_apply η f' _).symm.trans (congrArg (η.app _).hom (t.map_app k w f' x))
  app_map f k w x := congrArg (η.app _).hom (t.app_map f k w x)

@[simp]
theorem precomp_app (η : F ⟶ G) (t : HomOver g G F') {B : Et X} {B' : Et X'}
    (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B') (x : F.obj B) :
    (precomp η t).app k w x = t.app k w ((η.app B).hom x) := rfl

@[simp]
theorem postcomp_app (t : HomOver g F F') (η : F' ⟶ G') {B : Et X} {B' : Et X'}
    (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B') (x : F.obj B) :
    (postcomp t η).app k w x = (η.app B').hom (t.app k w x) := rfl

section Extend

variable {η : F ⟶ G} (hη : IsLocallyBijective (covers X) η) (hF' : IsMonoidSheaf (covers X') F')
include hη hF'

/-- Equality in a sheaf on `E(X')` can be tested where a given section of `G` comes from `F`. -/
private theorem ext_of_local {B : Et X} {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B')
    (w : ofBase B ≫ k = g ≫ ofBase B') (s : G.obj B) {z z' : F'.obj B'}
    (H : ∀ {C : Et X} {C' : Et X'} (f : B ⟶ C) (f' : B' ⟶ C') (h : (incl X).obj C ⟶ (incl X').obj C')
      (_ : ofBase C ≫ h = g ≫ ofBase C') (_ : (incl X).map f ≫ h = k ≫ (incl X').map f') (x : F.obj C)
      (_ : (η.app C).hom x = (G.map f).hom s), (F'.map f').hom z = (F'.map f').hom z') : z = z' := by
  obtain ⟨ι, _, C, f, hf, hs⟩ := hη.exists_app_eq s
  choose x hx using hs
  obtain ⟨C', f', h, hf', H'⟩ := exists_isCovering_over hf k w
  exact hF'.ext hf' fun i ↦ H (f i) (f' i) (h i) (H' i).2 (H' i).1 (x i) (hx i)

/-- The value of `t` on a local section only depends on its image in `G`. -/
private theorem agree (t : HomOver g F F') {B C₁ C₂ : Et X} {T : Et X'} (f₁ : B ⟶ C₁) (f₂ : B ⟶ C₂) (s : G.obj B)
    {x₁ : F.obj C₁} {x₂ : F.obj C₂} (hx₁ : (η.app C₁).hom x₁ = (G.map f₁).hom s) (hx₂ : (η.app C₂).hom x₂ = (G.map f₂).hom s)
    (h₁ : (incl X).obj C₁ ⟶ (incl X').obj T) (h₂ : (incl X).obj C₂ ⟶ (incl X').obj T) (w₁ : ofBase C₁ ≫ h₁ = g ≫ ofBase T)
    (w₂ : ofBase C₂ ≫ h₂ = g ≫ ofBase T) (h : (incl X).map f₁ ≫ h₁ = (incl X).map f₂ ≫ h₂) : t.app h₁ w₁ x₁ = t.app h₂ w₂ x₂ := by
  obtain ⟨D, a₁, a₂, d, ha, rfl, rfl⟩ := exists_common f₁ f₂ h₁ h₂ h
  have hd : ofBase D ≫ d = g ≫ ofBase T := (ofBase_map_assoc a₁ d).symm.trans w₁
  have h3 : (η.app D).hom ((F.map a₁).hom x₁) = (η.app D).hom ((F.map a₂).hom x₂) := by
    rw [app_map_apply, app_map_apply, hx₁, hx₂, ← map_comp_apply, ← map_comp_apply, ha]
  obtain ⟨ι, _, E, e, he, H⟩ := hη.exists_map_eq h3
  obtain ⟨E', e', m, he', H'⟩ := exists_isCovering_over he d hd
  refine hF'.ext he' fun i ↦ ?_
  rw [← t.app_map a₁ d hd, ← t.app_map a₂ d hd, t.map_app, t.map_app, t.app_congr (H' i).1.symm, t.app_congr (H' i).1.symm,
    ← t.app_map (e i) (m i) (H' i).2, ← t.app_map (e i) (m i) (H' i).2, H i]

/-- `z` is the value of the extension of `t` at the section `s` and the map `k`. -/
private def IsValue (η : F ⟶ G) (t : HomOver g F F') {B : Et X} {B' : Et X'}
    (k : (incl X).obj B ⟶ (incl X').obj B') (s : G.obj B) (z : F'.obj B') : Prop :=
  ∀ {C : Et X} {C' : Et X'} (f : B ⟶ C) (f' : B' ⟶ C') (h : (incl X).obj C ⟶ (incl X').obj C')
    (w : ofBase C ≫ h = g ≫ ofBase C') (_ : (incl X).map f ≫ h = k ≫ (incl X').map f') (x : F.obj C)
    (_ : (η.app C).hom x = (G.map f).hom s), (F'.map f').hom z = t.app h w x

private theorem exists_isValue (t : HomOver g F F') {B : Et X} {B' : Et X'}
    (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B') (s : G.obj B) : ∃ z, IsValue η t k s z := by
  obtain ⟨ι, _, C, f, hf, hs⟩ := hη.exists_app_eq s
  choose x hx using hs
  obtain ⟨C', f', h, hf', H'⟩ := exists_isCovering_over hf k w
  obtain ⟨z, hz, -⟩ := hF'.existsUnique hf' (fun i ↦ t.app (h i) (H' i).2 (x i)) fun i j Z a b e ↦ by
    rw [t.map_app, t.map_app]
    refine agree hη hF' t (f i) (f j) s (hx i) (hx j) _ _ _ _ ?_
    exact (square_map (H' i).1 a).trans (e ▸ (square_map (H' j).1 b).symm)
  refine ⟨z, fun {D D'} e e' m wm hm y hy ↦ ?_⟩
  obtain ⟨E, q, r, hqr, hr⟩ := (covers X').exists_baseChange hf' e'
  refine hF'.ext hr fun i ↦ ?_
  rw [← map_comp_apply, ← hqr i, map_comp_apply, hz, t.map_app, t.map_app]
  refine agree hη hF' t (f i) e s (hx i) hy _ _ _ _ ?_
  exact (square_map (H' i).1 (q i)).trans (hqr i ▸ (square_map hm (r i)).symm)

private theorem IsValue.unique {t : HomOver g F F'} {B : Et X} {B' : Et X'}
    {k : (incl X).obj B ⟶ (incl X').obj B'} (w : ofBase B ≫ k = g ≫ ofBase B') {s : G.obj B} {z z' : F'.obj B'}
    (h : IsValue η t k s z) (h' : IsValue η t k s z') : z = z' :=
  ext_of_local hη hF' k w s fun f f' h₁ wh hc x hx ↦ (h f f' h₁ wh hc x hx).trans (h' f f' h₁ wh hc x hx).symm

private theorem IsValue.mul {t : HomOver g F F'} {B : Et X} {B' : Et X'}
    {k : (incl X).obj B ⟶ (incl X').obj B'} {s₁ s₂ : G.obj B} {z₁ z₂ : F'.obj B'}
    (h₁ : IsValue η t k s₁ z₁) (h₂ : IsValue η t k s₂ z₂) : IsValue η t k (s₁ * s₂) (z₁ * z₂) := fun {C C'} f f' h w hc x hx ↦ by
  refine ext_of_local hη hF' h w ((G.map f).hom s₁) fun {C₁ C₁'} f₁ f₁' m₁ w₁ hc₁ x₁ hx₁ ↦ ?_
  refine ext_of_local hη hF' m₁ w₁ ((G.map (f ≫ f₁)).hom s₂) fun {C₂ C₂'} f₂ f₂' m₂ w₂ hc₂ x₂ hx₂ ↦ ?_
  have hc₃ : (incl X).map (f ≫ f₁ ≫ f₂) ≫ m₂ = k ≫ (incl X').map (f' ≫ f₁' ≫ f₂') := square_comp hc (square_comp hc₁ hc₂)
  have e₁ := h₁ _ _ m₂ w₂ hc₃ ((F.map f₂).hom x₁) (by rw [app_map_apply, hx₁, ← map_comp_apply, ← map_comp_apply])
  have e₂ := h₂ _ _ m₂ w₂ hc₃ x₂ (by rw [hx₂, ← map_comp_apply, Category.assoc])
  rw [← map_comp_apply, ← map_comp_apply, map_mul, e₁, e₂, ← map_mul, t.map_app, t.map_app]
  refine (agree hη hF' t (𝟙 C) (f₁ ≫ f₂) ((G.map f).hom (s₁ * s₂)) ?_ ?_ _ _ _ _ ?_).symm
  · rw [hx, map_id_apply]
  · rw [map_mul, app_map_apply, hx₁, hx₂, map_mul, map_mul]
    simp only [← map_comp_apply, Category.assoc]
  · rw [square_comp hc₁ hc₂, (incl X).map_id, Category.id_comp, (incl X').map_comp, Category.assoc]

/-- **Extension along locally bijective maps** (`proofs.md`, 8.5 (b)): every homomorphism from `F` to a sheaf on `E(X')` extends to
exactly one homomorphism from `G`. -/
theorem existsUnique_extend (t : HomOver g F F') : ∃! t' : HomOver g G F', precomp η t' = t := by
  have huniq : ∀ t' : HomOver g G F', precomp η t' = t → ∀ {B : Et X} {B' : Et X'}
      (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B') (s : G.obj B), IsValue η t k s (t'.app k w s) := by
    rintro t' rfl B B' k w s C C' f f' h wh hc x hx
    rw [precomp_app, hx, t'.map_app, t'.app_map, t'.app_congr hc]
  choose! v hv using fun B B' k (w : _ ≫ k = _) s ↦ exists_isValue hη hF' t (B := B) (B' := B') k w s
  let t' : HomOver g G F' := {
    app {B B'} k w := {
      toFun := v B B' k
      map_one' := IsValue.unique hη hF' w (hv _ _ k w 1) fun f f' h wh hc x hx ↦ by
        rw [map_one] at hx ⊢
        have := agree hη hF' t (𝟙 _) (𝟙 _) 1 (x₁ := x) (x₂ := 1) (by rw [hx, map_one]) (by rw [map_one, map_one]) h h wh wh rfl
        rw [this, map_one]
      map_mul' s₁ s₂ := IsValue.unique hη hF' w (hv _ _ k w _) (IsValue.mul hη hF' (hv _ _ k w s₁) (hv _ _ k w s₂)) }
    map_app {B B' C'} k w f' s := by
      refine IsValue.unique hη hF' (by rw [reassoc_of% w, ofBase_map]) (fun {D D'} e e' h wh hc x hx ↦ ?_)
        (hv B C' (k ≫ (incl X').map f') (by rw [reassoc_of% w, ofBase_map]) s)
      exact (map_comp_apply F' f' e' _).symm.trans (hv B B' k w s e (f' ≫ e') h wh (by rw [hc, Functor.map_comp, Category.assoc]) x hx)
    app_map {B C B'} f k w s := by
      refine IsValue.unique hη hF' w (hv C B' k w _) fun {D D'} e e' h wh hc x hx ↦ ?_
      exact hv B B' ((incl X).map f ≫ k) (by rw [ofBase_map_assoc, w]) s (f ≫ e) e' h wh
        (by rw [Functor.map_comp, Category.assoc, hc, Category.assoc]) x (by rw [hx, map_comp_apply]) }
  refine ⟨t', ?_, fun t₁ ht₁ ↦ ?_⟩
  · ext B B' k w x
    have h1 := hv B B' k w ((η.app B).hom x) (𝟙 _) (𝟙 _) k w (by rw [(incl X).map_id, (incl X').map_id, Category.id_comp, Category.comp_id])
      x (map_id_apply _ _ _).symm
    rwa [map_id_apply] at h1
  · ext B B' k w s
    exact IsValue.unique hη hF' w (huniq t₁ ht₁ k w s) (hv B B' k w s)

end Extend

section Comp

theorem comp_id_eq (B : Et X) : ofBase B ≫ 𝟙 _ = 𝟙 X ≫ ofBase B := (Category.comp_id _).trans (Category.id_comp _).symm

theorem ofBase_map_id {B B' : Et X} (f : B ⟶ B') : ofBase B ≫ (incl X).map f = 𝟙 X ≫ ofBase B' := (ofBase_map f).trans (Category.id_comp _).symm

/-- A homomorphism of functors on `Et X`, as a homomorphism over the identity of `X`. -/
def ofNatTrans (η : F ⟶ G) : HomOver (𝟙 X) F G where
  app k w := ((G.map (homMk k (w.trans (Category.id_comp _)))).hom).comp (η.app _).hom
  map_app k w f' _ := (map_comp_apply G _ f' _).symm.trans
    (congrArg (fun a ↦ (G.map a).hom _) (homMk_comp k (w.trans (Category.id_comp _)) f'))
  app_map f k w x := (congrArg _ (app_map_apply η f x)).trans ((map_comp_apply G f _ _).symm.trans
    (congrArg (fun a ↦ (G.map a).hom _) (comp_homMk f k (w.trans (Category.id_comp _)))))

theorem ofNatTrans_app (η : F ⟶ G) {B B' : Et X} (f : B ⟶ B') (w : ofBase B ≫ (incl X).map f = 𝟙 X ≫ ofBase B') (x : F.obj B) :
    (ofNatTrans η).app ((incl X).map f) w x = (G.map f).hom ((η.app B).hom x) :=
  congrArg (fun a ↦ (G.map a).hom ((η.app B).hom x)) (hom_ext (map_homMk _ _))

/-- Homomorphisms over the identity of `X` are maps of functors on `Et X`. -/
def toNatTrans (t : HomOver (𝟙 X) F G) : F ⟶ G where
  app B := CommMonCat.ofHom (t.app (𝟙 _) (comp_id_eq B))
  naturality _ B' f := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ ((t.app_map f _ (comp_id_eq B') x).trans
    (t.app_congr ((Category.comp_id _).trans (Category.id_comp _).symm) _ x)).trans (t.map_app _ (comp_id_eq _) f x).symm)

theorem toNatTrans_app (t : HomOver (𝟙 X) F G) (B : Et X) (x : F.obj B) : (t.toNatTrans.app B).hom x =
    t.app (𝟙 _) (comp_id_eq B) x := rfl

/-- The values of a homomorphism over the identity. -/
theorem app_eq_toNatTrans (t : HomOver (𝟙 X) F G) {B B' : Et X} (k : (incl X).obj B ⟶ (incl X).obj B') (w : ofBase B ≫ k = 𝟙 X ≫ ofBase B')
    (x : F.obj B) : t.app k w x = (G.map (homMk k (w.trans (Category.id_comp _)))).hom ((t.toNatTrans.app B).hom x) :=
  ((t.map_app _ (comp_id_eq B) _ x).trans (t.app_congr ((Category.id_comp _).trans (map_homMk k (w.trans (Category.id_comp _)))) _ x)).symm

theorem ofNatTrans_toNatTrans (t : HomOver (𝟙 X) F G) : ofNatTrans t.toNatTrans = t := by
  ext _ _ k w x
  exact (app_eq_toNatTrans t k w x).symm

theorem toNatTrans_ofNatTrans (η : F ⟶ G) : (ofNatTrans η).toNatTrans = η := by
  ext B x
  refine (congrArg (fun a ↦ (G.map a).hom ((η.app B).hom x)) (hom_ext ?_)).trans (map_id_apply G B ((η.app B).hom x))
  exact (map_homMk _ _).trans ((incl X).map_id B).symm

variable (F) in
/-- The identity. -/
def id : HomOver (𝟙 X) F F := ofNatTrans (𝟙 F)

theorem id_app {B B' : Et X} (f : B ⟶ B') (w : ofBase B ≫ (incl X).map f = 𝟙 X ≫ ofBase B') (x : F.obj B) :
    (id F).app ((incl X).map f) w x = (F.map f).hom x := ofNatTrans_app (𝟙 F) f w x

theorem id_app_id (B : Et X) (x : F.obj B) : (id F).app (𝟙 _) (comp_id_eq B) x = x :=
  ((id F).app_congr ((incl X).map_id B).symm _ x).trans ((id_app (𝟙 B) (ofBase_map_id _) x).trans (map_id_apply F B x))

variable (h : HomOver g F F') (h' : HomOver g' F' F'')

/-- Every map over `g ≫ g'` factors through a pushout along `g`. -/
theorem exists_factor {B : Et X} {B'' : Et X''} (k : (incl X).obj B ⟶ (incl X'').obj B'')
    (w : ofBase B ≫ k = (g ≫ g') ≫ ofBase B'') : ∃ (B' : Et X') (u : (incl X).obj B ⟶ (incl X').obj B')
      (v : (incl X').obj B' ⟶ (incl X'').obj B''), IsPushout (ofBase B) g u (ofBase B') ∧ ofBase B' ≫ v = g' ≫ ofBase B'' ∧ u ≫ v = k := by
  obtain ⟨B', u, sq⟩ := exists_isPushout_ofBase g B
  have hw : ofBase B ≫ k = g ≫ g' ≫ ofBase B'' := w.trans (Category.assoc _ _ _)
  exact ⟨B', u, sq.desc _ _ hw, sq, sq.inr_desc _ _ hw, sq.inl_desc _ _ hw⟩

private theorem comp_aux {B : Et X} {B₁ B₂ : Et X'} {B'' : Et X''} {u₁ : (incl X).obj B ⟶ (incl X').obj B₁}
    {u₂ : (incl X).obj B ⟶ (incl X').obj B₂} {v₁ : (incl X').obj B₁ ⟶ (incl X'').obj B''}
    {v₂ : (incl X').obj B₂ ⟶ (incl X'').obj B''} (sq : IsPushout (ofBase B) g u₁ (ofBase B₁)) (hv₁ : ofBase B₁ ≫ v₁ = g' ≫ ofBase B'')
    (hu₂ : ofBase B ≫ u₂ = g ≫ ofBase B₂) (hv₂ : ofBase B₂ ≫ v₂ = g' ≫ ofBase B'') (e : u₁ ≫ v₁ = u₂ ≫ v₂) (x : F.obj B) :
    h'.app v₁ hv₁ (h.app u₁ sq.w x) = h'.app v₂ hv₂ (h.app u₂ hu₂ x) := by
  let c : B₁ ⟶ B₂ := homMk (sq.desc _ _ hu₂) (sq.inr_desc _ _ hu₂)
  have hc : (incl X').map c = sq.desc _ _ hu₂ := map_homMk _ _
  have hc₁ : u₁ ≫ (incl X').map c = u₂ := (congrArg (u₁ ≫ ·) hc).trans (sq.inl_desc _ _ hu₂)
  have hc₂ : v₁ = (incl X').map c ≫ v₂ := sq.hom_ext
    (e.trans ((congrArg (· ≫ v₂) hc₁).symm.trans (Category.assoc _ _ _))) (hv₁.trans (hv₂.symm.trans (ofBase_map_assoc c v₂).symm))
  rw [h'.app_congr hc₂, ← h'.app_map c v₂ hv₂, h.map_app, h.app_congr hc₁]

/-- The value of the composition, see `comp`. -/
noncomputable def compApp {B : Et X} {B'' : Et X''} (k : (incl X).obj B ⟶ (incl X'').obj B'')
    (w : ofBase B ≫ k = (g ≫ g') ≫ ofBase B'') : F.obj B →* F''.obj B'' :=
  (h'.app _ (exists_factor k w).choose_spec.choose_spec.choose_spec.2.1).comp
    (h.app _ (exists_factor k w).choose_spec.choose_spec.choose_spec.1.w)

theorem compApp_eq {B : Et X} {B' : Et X'} {B'' : Et X''} (u : (incl X).obj B ⟶ (incl X').obj B')
    (v : (incl X').obj B' ⟶ (incl X'').obj B'') (hu : ofBase B ≫ u = g ≫ ofBase B') (hv : ofBase B' ≫ v = g' ≫ ofBase B'')
    {k : (incl X).obj B ⟶ (incl X'').obj B''} (e : u ≫ v = k) (w : ofBase B ≫ k = (g ≫ g') ≫ ofBase B'') (x : F.obj B) :
    compApp h h' k w x = h'.app v hv (h.app u hu x) :=
  comp_aux h h' (exists_factor k w).choose_spec.choose_spec.choose_spec.1 _ hu hv
    ((exists_factor k w).choose_spec.choose_spec.choose_spec.2.2.trans e.symm) x

/-- **The composition** of homomorphisms `F ⟶ g_* F'` and `F' ⟶ g'_* F''`. The value at `k : B ⟶ B''` is computed with any
factorization of `k` over an étale prism over `X'`, see `comp_app`. -/
noncomputable def comp : HomOver (g ≫ g') F F'' where
  app k w := compApp h h' k w
  map_app k w f' x := by
    obtain ⟨B', u, v, sq, hv, e⟩ := exists_factor k w
    rw [compApp_eq h h' u v sq.w hv e, h'.map_app, compApp_eq h h' u (v ≫ (incl X'').map f') sq.w _ (by rw [← e, Category.assoc])]
  app_map f k w x := by
    obtain ⟨B', u, v, sq, hv, e⟩ := exists_factor k w
    rw [compApp_eq h h' u v sq.w hv e, h.app_map, compApp_eq h h' ((incl X).map f ≫ u) v _ hv (by rw [← e, Category.assoc])]

theorem comp_app {B : Et X} {B' : Et X'} {B'' : Et X''} (u : (incl X).obj B ⟶ (incl X').obj B')
    (v : (incl X').obj B' ⟶ (incl X'').obj B'') (hu : ofBase B ≫ u = g ≫ ofBase B') (hv : ofBase B' ≫ v = g' ≫ ofBase B'')
    {k : (incl X).obj B ⟶ (incl X'').obj B''} (e : u ≫ v = k) (w : ofBase B ≫ k = (g ≫ g') ≫ ofBase B'') (x : F.obj B) :
    (comp h h').app k w x = h'.app v hv (h.app u hu x) := compApp_eq h h' u v hu hv e w x

/-! ### Compositions over maps that are only equal to a composition -/

/-- The homomorphism `h''` is **the composition** of `h` and `h'`. Here the map `X ⟶ X''` that belongs to `h''` need not be written as a
composition. -/
def IsComp (h : HomOver g F F') (h' : HomOver g' F' F'') {g'' : X ⟶ X''} (h'' : HomOver g'' F F'') : Prop :=
  ∀ {B : Et X} {B' : Et X'} {B'' : Et X''} (u : (incl X).obj B ⟶ (incl X').obj B') (v : (incl X').obj B' ⟶ (incl X'').obj B'')
    (hu : ofBase B ≫ u = g ≫ ofBase B') (hv : ofBase B' ≫ v = g' ≫ ofBase B'') (w : ofBase B ≫ u ≫ v = g'' ≫ ofBase B'') (x : F.obj B),
      h''.app (u ≫ v) w x = h'.app v hv (h.app u hu x)

theorem isComp_comp : IsComp h h' (h.comp h') := fun u v hu hv w x ↦ comp_app h h' u v hu hv rfl w x

variable {h h'}

/-- The composition is unique. -/
theorem IsComp.unique {g'' : X ⟶ X''} (hg : g ≫ g' = g'') {t₁ t₂ : HomOver g'' F F''} (h₁ : IsComp h h' t₁) (h₂ : IsComp h h' t₂) : t₁ = t₂ := by
  ext B B'' k w x
  obtain ⟨B', u, v, sq, hv, rfl⟩ := exists_factor k (w.trans (congrArg (· ≫ ofBase B'') hg.symm))
  rw [h₁ u v sq.w hv, h₂ u v sq.w hv]

/-- The composition exists over every map that is equal to `g ≫ g'`. -/
theorem exists_isComp (h : HomOver g F F') (h' : HomOver g' F' F'') {g'' : X ⟶ X''} (hg : g ≫ g' = g'') : ∃ t : HomOver g'' F F'', IsComp h h' t := by
  subst hg
  exact ⟨_, isComp_comp h h'⟩

/-- A homomorphism between functors on `Et X'` can be composed on the right. -/
theorem isComp_postcomp (h : HomOver g F F') (η : F' ⟶ G') : IsComp h (ofNatTrans η) (h.postcomp η) := fun u v hu hv w x ↦ by
  have h1 : v = (incl X').map (homMk v (hv.trans (Category.id_comp _))) := (map_homMk _ _).symm
  rw [(ofNatTrans η).app_congr h1 hv, ofNatTrans_app, postcomp_app, ← app_map_apply, h.map_app]
  exact congrArg (η.app _).hom (h.app_congr (congrArg (u ≫ ·) h1) w x)

theorem IsComp.eq_postcomp {s : HomOver (𝟙 X') F' G'} {t : HomOver g F G'} (H : IsComp h s t) : t = h.postcomp s.toNatTrans :=
  H.unique (Category.comp_id g) (by
    have h1 : IsComp h _ (h.postcomp s.toNatTrans) := isComp_postcomp h s.toNatTrans
    rwa [ofNatTrans_toNatTrans] at h1)

/-- The identity is neutral on the right. -/
theorem isComp_id_right (h : HomOver g F F') : IsComp h (id F') h := fun u v hu hv w x ↦ by
  have h1 : (incl X').map (homMk v (hv.trans (Category.id_comp _))) = v := map_homMk _ _
  rw [(id F').app_congr h1.symm hv, id_app, h.map_app]
  exact h.app_congr (congrArg (u ≫ ·) h1.symm) w x

/-- The identity is neutral on the left. -/
theorem isComp_id_left (h : HomOver g F F') : IsComp (id F) h h := fun u v hu hv w x ↦ by
  have h1 : (incl X).map (homMk u (hu.trans (Category.id_comp _))) = u := map_homMk _ _
  rw [(id F).app_congr h1.symm hu, id_app, h.app_map]
  exact h.app_congr (congrArg (· ≫ v) h1.symm) w x

/-- **Associativity**, part one. -/
theorem IsComp.assoc {X₃ : 𝒜} {g₃ : X'' ⟶ X₃} {F₃ : Et X₃ ⥤ CommMonCat.{u}} {h₃ : HomOver g₃ F'' F₃} {g₀₂ : X ⟶ X''} {g₁₃ : X' ⟶ X₃} {g₀₃ : X ⟶ X₃}
    {h₀₂ : HomOver g₀₂ F F''} {h₁₃ : HomOver g₁₃ F' F₃} {h₀₃ : HomOver g₀₃ F F₃} (hg : g ≫ g' = g₀₂) (hg' : g' ≫ g₃ = g₁₃)
    (h₁ : IsComp h h' h₀₂) (h₂ : IsComp h' h₃ h₁₃) (H : IsComp h₀₂ h₃ h₀₃) : IsComp h h₁₃ h₀₃ := fun {B B' B₃} u v hu hv w x ↦ by
  obtain ⟨B'', a, b, sq, hb, rfl⟩ := exists_factor v (hv.trans (congrArg (· ≫ ofBase B₃) hg'.symm))
  have h3 : ofBase B ≫ u ≫ a = g₀₂ ≫ ofBase B'' := by rw [reassoc_of% hu, sq.w, ← hg, Category.assoc]
  rw [h₂ a b sq.w hb, ← h₁ u a hu sq.w h3, ← H (u ≫ a) b h3 hb (by rw [Category.assoc, w])]
  exact h₀₃.app_congr (Category.assoc _ _ _).symm w x

/-- **Associativity**, part two. -/
theorem IsComp.assoc' {X₃ : 𝒜} {g₃ : X'' ⟶ X₃} {F₃ : Et X₃ ⥤ CommMonCat.{u}} {h₃ : HomOver g₃ F'' F₃} {g₀₂ : X ⟶ X''} {g₁₃ : X' ⟶ X₃} {g₀₃ : X ⟶ X₃}
    {h₀₂ : HomOver g₀₂ F F''} {h₁₃ : HomOver g₁₃ F' F₃} {h₀₃ : HomOver g₀₃ F F₃} (hg : g ≫ g' = g₀₂) (hg' : g' ≫ g₃ = g₁₃)
    (h₁ : IsComp h h' h₀₂) (h₂ : IsComp h' h₃ h₁₃) (H : IsComp h h₁₃ h₀₃) : IsComp h₀₂ h₃ h₀₃ := fun {B B'' B₃} u v hu hv w x ↦ by
  obtain ⟨B', a, b, sq, hb, rfl⟩ := exists_factor u (hu.trans (congrArg (· ≫ ofBase B'') hg.symm))
  have h3 : ofBase B' ≫ b ≫ v = g₁₃ ≫ ofBase B₃ := by rw [reassoc_of% hb, hv, ← hg', Category.assoc]
  rw [h₁ a b sq.w hb, ← h₂ b v hb hv h3, ← H a (b ≫ v) sq.w h3 (by rw [← w, Category.assoc])]
  exact h₀₃.app_congr (Category.assoc _ _ _) w x

/-! ### The laws of a category

They are stated for the values, because the two sides are homomorphisms over different maps. -/

theorem id_comp_app (h : HomOver g F F') {B : Et X} {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B')
    (w : ofBase B ≫ k = (𝟙 X ≫ g) ≫ ofBase B') (w' : ofBase B ≫ k = g ≫ ofBase B') (x : F.obj B) : ((id F).comp h).app k w x = h.app k w' x :=
  (comp_app (id F) h (𝟙 _) k (comp_id_eq B) w' (Category.id_comp k) w x).trans (congrArg _ (id_app_id B x))

theorem comp_id_app (h : HomOver g F F') {B : Et X} {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B')
    (w : ofBase B ≫ k = (g ≫ 𝟙 X') ≫ ofBase B') (w' : ofBase B ≫ k = g ≫ ofBase B') (x : F.obj B) : (h.comp (id F')).app k w x = h.app k w' x :=
  (comp_app h (id F') k (𝟙 _) w' (comp_id_eq B') (Category.comp_id k) w x).trans (id_app_id B' _)

theorem comp_assoc_app {X₃ : 𝒜} {g₃ : X'' ⟶ X₃} {F₃ : Et X₃ ⥤ CommMonCat.{u}} (h : HomOver g F F') (h' : HomOver g' F' F'') (h₃ : HomOver g₃ F'' F₃)
    {B : Et X} {B₃ : Et X₃} (k : (incl X).obj B ⟶ (incl X₃).obj B₃) (w : ofBase B ≫ k = ((g ≫ g') ≫ g₃) ≫ ofBase B₃)
    (w' : ofBase B ≫ k = (g ≫ g' ≫ g₃) ≫ ofBase B₃) (x : F.obj B) : ((h.comp h').comp h₃).app k w x = (h.comp (h'.comp h₃)).app k w' x := by
  have h1 : IsComp h (h'.comp h₃) (h.comp (h'.comp h₃)) := isComp_comp _ _
  have h2 : IsComp h (h'.comp h₃) ((h.comp h').comp h₃) := IsComp.assoc rfl rfl (isComp_comp h h') (isComp_comp h' h₃) (isComp_comp _ h₃)
  obtain ⟨B', a, b, sq, hb, rfl⟩ := exists_factor k w'
  rw [h1 a b sq.w hb, ← h2 a b sq.w hb]

end Comp

end HomOver

end EtaleGeometry

end TauCeti
