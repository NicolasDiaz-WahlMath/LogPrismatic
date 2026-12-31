/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Basic
public import LogPrismatic.Crystal.Datum
public import LogPrismatic.Pullback.Edge
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Crystals from modules with descent data

Let `A → A₁ → A₂` be the start of a cosimplicial ring, and `𝒪` a functor from `𝒟` to commutative rings. Suppose that every object
`X` has *points*: maps `A → 𝒪 X`, such that two points define a map `A₁ → 𝒪 X`, and three points a map `A₂ → 𝒪 X`,
functorially. Then an `A`-module with descent datum defines a crystal over `𝒪`, whose value at `X` is the base change of the
module along any point of `X`. This is the general part of `proofs.md`, 5.7 (b).

In the application `A = 𝒪 S`, `A₁ = 𝒪 S₁` and `A₂ = 𝒪 S₂` for the self-coproducts of an object `S` in `𝒟`,
the points of `X` are the maps `S ⟶ X`, and all crystals arise in this way (`Crystal/Coproduct.lean`).

## Main definitions

* `CosimplicialRing`, `CosimplicialRing.context`: modules with descent datum.
* `CosimplicialRing.Points`: the points of the objects of `𝒟`.
* `CosimplicialRing.Points.Realization`: a crystal together with an isomorphism to the one defined by a descent datum.
* `CosimplicialRing.Points.toCrystal`: the functor from modules with descent datum to crystals.

## Main results

* `CosimplicialRing.Points.exists_realization`, `CosimplicialRing.Points.existsUnique_hom`.
* `CosimplicialRing.Points.Realization.comm_of_forall`: a sufficient condition for a linear map to commute with the
  descent data.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w t

/-! ### Modules with descent datum -/

/-- The degrees `≤ 2` of a cosimplicial ring: the maps along the vertices, and along the edges of the `2`-simplex. -/
structure CosimplicialRing (A A₁ A₂ : Type u) [CommRing A] [CommRing A₁] [CommRing A₂] where
  /-- The vertex maps `A → A₁`. -/
  a : Fin 2 → A →+* A₁
  /-- The vertex maps `A → A₂`. -/
  c : Fin 3 → A →+* A₂
  /-- The edge maps `A₁ → A₂`. -/
  δ : ∀ {i j : Fin 3}, i < j → A₁ →+* A₂
  δ_zero : ∀ {i j : Fin 3} (hij : i < j), (δ hij).comp (a 0) = c i
  δ_one : ∀ {i j : Fin 3} (hij : i < j), (δ hij).comp (a 1) = c j

namespace CosimplicialRing

variable {A A₁ A₂ : Type u} [CommRing A] [CommRing A₁] [CommRing A₂] (R : CosimplicialRing A A₁ A₂)

/-- Base change of modules as a functor. -/
def pullbackFunctor {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) : ModuleCat.{u} A ⥤ ModuleCat.{u} B where
  obj M := .of B (Pullback f M)
  map l := ModuleCat.ofHom (Pullback.map f l.hom)
  map_id _ := ModuleCat.hom_ext (Pullback.map_id f)
  map_comp _ _ := ModuleCat.hom_ext (Pullback.map_comp f _ _)

/-- Base change of `A`-modules along the vertices and edges. -/
def context : DescentContext (ModuleCat.{u} A) (ModuleCat.{u} A₁) (ModuleCat.{u} A₂) where
  p ν := pullbackFunctor (R.a ν)
  w i := pullbackFunctor (R.c i)
  res := fun {_ _} hij {M N} g ↦ ModuleCat.ofHom (Pullback.res (M := M) (N := N) (R.δ_zero hij) (R.δ_one hij) g.hom)
  res_naturality := fun {_ _} hij {_ _ _ _} f g f' ↦
    ModuleCat.hom_ext (Pullback.res_naturality (R.δ_zero hij) (R.δ_one hij) f.hom g.hom f'.hom)

variable {R}

/-- The gluing map of a descent datum. -/
def ε (D : DescentContext.Datum R.context) : Pullback (R.a 0) D.obj →ₗ[A₁] Pullback (R.a 1) D.obj := D.iso.hom.hom

/-- The inverse of the gluing map. -/
def ε' (D : DescentContext.Datum R.context) : Pullback (R.a 1) D.obj →ₗ[A₁] Pullback (R.a 0) D.obj := D.iso.inv.hom

theorem ε'_comp_ε (D : DescentContext.Datum R.context) : ε' D ∘ₗ ε D = LinearMap.id :=
  congrArg ModuleCat.Hom.hom D.iso.hom_inv_id

theorem ε_comp_ε' (D : DescentContext.Datum R.context) : ε D ∘ₗ ε' D = LinearMap.id :=
  congrArg ModuleCat.Hom.hom D.iso.inv_hom_id

theorem ε_cocycle (D : DescentContext.Datum R.context) :
    Pullback.res (R.δ_zero (show (1 : Fin 3) < 2 by decide)) (R.δ_one (show (1 : Fin 3) < 2 by decide)) (ε D) ∘ₗ
      Pullback.res (R.δ_zero (show (0 : Fin 3) < 1 by decide)) (R.δ_one (show (0 : Fin 3) < 1 by decide)) (ε D) =
    Pullback.res (R.δ_zero (show (0 : Fin 3) < 2 by decide)) (R.δ_one (show (0 : Fin 3) < 2 by decide)) (ε D) :=
  congrArg ModuleCat.Hom.hom D.cocycle

theorem ε_comm {D D' : DescentContext.Datum R.context} (α : D ⟶ D') (x : Pullback (R.a 0) D.obj) :
    ε D' (Pullback.map (R.a 0) α.hom.hom x) = Pullback.map (R.a 1) α.hom.hom (ε D x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom α.comm) x

variable {𝒟 : Type w} [Category.{v} 𝒟]

variable (R) in
/-- Points of the objects of `𝒟` with values in the cosimplicial ring `R`: every point of `X` defines a map
`A → 𝒪 X`, every pair of points a map `A₁ → 𝒪 X`, and every triple a map `A₂ → 𝒪 X`. -/
structure Points (𝒪 : 𝒟 ⥤ CommRingCat.{u}) where
  /-- The points of `X`. -/
  pt : 𝒟 ⥤ Type t
  /-- The map attached to a point. -/
  ev : ∀ {X : 𝒟}, pt.obj X → A →+* 𝒪.obj X
  /-- The map attached to two points. -/
  ev₁ : ∀ {X : 𝒟}, pt.obj X → pt.obj X → A₁ →+* 𝒪.obj X
  ev₁_zero : ∀ {X : 𝒟} (f f' : pt.obj X), (ev₁ f f').comp (R.a 0) = ev f
  ev₁_one : ∀ {X : 𝒟} (f f' : pt.obj X), (ev₁ f f').comp (R.a 1) = ev f'
  map_ev : ∀ {X Y : 𝒟} (g : X ⟶ Y) (f : pt.obj X), (𝒪.map g).hom.comp (ev f) = ev (pt.map g f)
  map_ev₁ : ∀ {X Y : 𝒟} (g : X ⟶ Y) (f f' : pt.obj X),
    (𝒪.map g).hom.comp (ev₁ f f') = ev₁ (pt.map g f) (pt.map g f')
  exists_ev₂ : ∀ {X : 𝒟} (f : Fin 3 → pt.obj X), ∃ e : A₂ →+* 𝒪.obj X,
    ∀ {i j : Fin 3} (hij : i < j), e.comp (R.δ hij) = ev₁ (f i) (f j)
  nonempty : ∀ X, Nonempty (pt.obj X)

namespace Points

variable {𝒪 : 𝒟 ⥤ CommRingCat.{u}} (H : R.Points 𝒪) (D : DescentContext.Datum R.context)

/-- The isomorphism between the base changes along two points. -/
def glue {X : 𝒟} (f f' : H.pt.obj X) : Pullback (H.ev f) D.obj →ₗ[𝒪.obj X] Pullback (H.ev f') D.obj :=
  Pullback.res (H.ev₁_zero f f') (H.ev₁_one f f') (ε D)

theorem glue_glue {X : 𝒟} (f f' f'' : H.pt.obj X) (x : Pullback (H.ev f) D.obj) :
    H.glue D f' f'' (H.glue D f f' x) = H.glue D f f'' x := by
  obtain ⟨e, he⟩ := H.exists_ev₂ ![f, f', f'']
  have h0 : e.comp (R.c 0) = H.ev f := by
    rw [← R.δ_zero (show (0 : Fin 3) < 1 by decide), ← RingHom.comp_assoc, he]
    exact H.ev₁_zero f f'
  have h1 : e.comp (R.c 1) = H.ev f' := by
    rw [← R.δ_one (show (0 : Fin 3) < 1 by decide), ← RingHom.comp_assoc, he]
    exact H.ev₁_one f f'
  have h2 : e.comp (R.c 2) = H.ev f'' := by
    rw [← R.δ_one (show (0 : Fin 3) < 2 by decide), ← RingHom.comp_assoc, he]
    exact H.ev₁_one f f''
  have key := congrArg (Pullback.res h0 h2) (ε_cocycle D)
  rw [Pullback.res_comp h0 h1 h2, Pullback.res_res _ _ h1 h2 (he _) (H.ev₁_zero f' f'') (H.ev₁_one f' f''),
    Pullback.res_res _ _ h0 h1 (he _) (H.ev₁_zero f f') (H.ev₁_one f f'),
    Pullback.res_res _ _ h0 h2 (he _) (H.ev₁_zero f f'') (H.ev₁_one f f'')] at key
  exact LinearMap.congr_fun key x

@[simp]
theorem glue_self {X : 𝒟} (f : H.pt.obj X) (x : Pullback (H.ev f) D.obj) : H.glue D f f x = x := by
  have h : ∀ y, Pullback.res (H.ev₁_one f f) (H.ev₁_zero f f) (ε' D) (H.glue D f f y) = y := fun y ↦ by
    have := Pullback.res_comp (H.ev₁_zero f f) (H.ev₁_one f f) (H.ev₁_zero f f) (ε D) (ε' D)
    rw [ε'_comp_ε, Pullback.res_id] at this
    exact (LinearMap.congr_fun this y).symm
  rw [← h (H.glue D f f x), H.glue_glue, h]

/-- The gluing isomorphisms are compatible with the maps of `𝒟`. -/
theorem trans_glue {X Y : 𝒟} (g : X ⟶ Y) (f f' : H.pt.obj X) (x : Pullback (H.ev f) D.obj) :
    Pullback.trans D.obj (H.map_ev g f') (H.glue D f f' x) =
      H.glue D (H.pt.map g f) (H.pt.map g f') (Pullback.trans D.obj (H.map_ev g f) x) := by
  rw [glue, glue, ← Pullback.res_res (H.ev₁_zero f f') (H.ev₁_one f f') (H.map_ev g f) (H.map_ev g f')
    (H.map_ev₁ g f f'), Pullback.res_trans]

theorem glue_map {D' : DescentContext.Datum R.context} (α : D ⟶ D') {X : 𝒟} (f f' : H.pt.obj X)
    (x : Pullback (H.ev f) D.obj) : H.glue D' f f' (Pullback.map (H.ev f) α.hom.hom x) =
      Pullback.map (H.ev f') α.hom.hom (H.glue D f f' x) := by
  refine LinearMap.congr_fun (f := H.glue D' f f' ∘ₗ Pullback.map (H.ev f) α.hom.hom)
    (g := Pullback.map (H.ev f') α.hom.hom ∘ₗ H.glue D f f') (Pullback.hom_ext fun m ↦ ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Pullback.map_mk, glue, glue, Pullback.res_mk, Pullback.res_mk,
    ← Pullback.trans_map, ← ε_comm, Pullback.map_mk]

/-- A crystal `F` *realizes* the descent datum `D` if its value at every object is identified with the base change of `D` along every
point, compatibly with the transition maps and with the gluing isomorphisms. -/
structure Realization (F : OModule 𝒪) where
  /-- The map from the module to the value of the crystal, for a point. -/
  l : ∀ {X : 𝒟} (f : H.pt.obj X), D.obj →ₛₗ[H.ev f] F.obj X
  map_l : ∀ {X Y : 𝒟} (g : X ⟶ Y) (f : H.pt.obj X) (m : D.obj), F.map g (l f m) = l (H.pt.map g f) m
  isBaseChangeMap : ∀ {X : 𝒟} (f : H.pt.obj X), IsBaseChangeMap (H.ev f) (l f)
  lift_glue : ∀ {X : 𝒟} (f f' : H.pt.obj X) (x : Pullback (H.ev f) D.obj),
    Pullback.lift (l f') (H.glue D f f' x) = Pullback.lift (l f) x

/-- The transition maps of the crystal defined by `D`, for given points of `X` and `Y`. -/
def transition {X Y : 𝒟} (g : X ⟶ Y) (f : H.pt.obj X) (f' : H.pt.obj Y) :
    Pullback (H.ev f) D.obj →ₛₗ[(𝒪.map g).hom] Pullback (H.ev f') D.obj :=
  (H.glue D (H.pt.map g f) f').comp (Pullback.trans D.obj (H.map_ev g f))

theorem transition_apply {X Y : 𝒟} (g : X ⟶ Y) (f : H.pt.obj X) (f' : H.pt.obj Y) (x : Pullback (H.ev f) D.obj) :
    H.transition D g f f' x = H.glue D (H.pt.map g f) f' (Pullback.trans D.obj (H.map_ev g f) x) := rfl

theorem transition_mk {X Y : 𝒟} (g : X ⟶ Y) (f : H.pt.obj X) (f' : H.pt.obj Y) {f'' : H.pt.obj Y}
    (h : H.pt.map g f = f'') (m : D.obj) :
    H.transition D g f f' (Pullback.mk _ _ m) = H.glue D f'' f' (Pullback.mk _ _ m) := by
  subst h
  rw [transition_apply, Pullback.trans_mk]

theorem transition_id {X : 𝒟} (f : H.pt.obj X) (x : Pullback (H.ev f) D.obj) : H.transition D (𝟙 X) f f x = x := by
  induction x using Pullback.induction with
  | add x y hx hy => rw [map_add, hx, hy]
  | smul_mk r m =>
    rw [map_smulₛₗ, H.transition_mk D (𝟙 X) f f (f'' := f) (by rw [H.pt.map_id]; rfl), glue_self]
    exact congrArg (· • _) (by rw [𝒪.map_id]; rfl)

theorem transition_comp {X Y Z : 𝒟} (g : X ⟶ Y) (g' : Y ⟶ Z) (f : H.pt.obj X) (f' : H.pt.obj Y) (f'' : H.pt.obj Z)
    (x : Pullback (H.ev f) D.obj) :
    H.transition D (g ≫ g') f f'' x = H.transition D g' f' f'' (H.transition D g f f' x) := by
  induction x using Pullback.induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_mk r m =>
    rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, H.transition_mk D g f f' rfl, H.transition_apply D g',
      trans_glue, glue_glue, Pullback.trans_mk,
      H.transition_mk D (g ≫ g') f f'' (f'' := H.pt.map g' (H.pt.map g f)) (by rw [H.pt.map_comp]; rfl)]
    exact congrArg (· • _) (by rw [𝒪.map_comp]; rfl)

theorem isBaseChangeMap_glue {X : 𝒟} (f f' : H.pt.obj X) : IsBaseChangeMap (RingHom.id _) (H.glue D f f') :=
  (IsBaseChangeMap.iff_bijective Function.bijective_id).mpr (Function.bijective_iff_has_inverse.mpr
    ⟨H.glue D f' f, fun x ↦ by rw [glue_glue, glue_self], fun x ↦ by rw [glue_glue, glue_self]⟩)

theorem isBaseChangeMap_transition {X Y : 𝒟} (g : X ⟶ Y) (f : H.pt.obj X) (f' : H.pt.obj Y) :
    IsBaseChangeMap (𝒪.map g).hom (H.transition D g f f') :=
  ((Pullback.isBaseChangeMap_trans (H.map_ev g f)).trans_iff (RingHom.id_comp _)
    (l' := H.glue D (H.pt.map g f) f') (l'' := H.transition D g f f') fun _ ↦ rfl).mpr (H.isBaseChangeMap_glue D _ _)

/-- **Every descent datum is realized by a crystal.** -/
theorem exists_realization : ∃ F : Crystal 𝒪, Nonempty (H.Realization D F.obj) := by
  let f := fun X ↦ (H.nonempty X).some
  let F : OModule 𝒪 :=
    { obj := fun X ↦ Pullback (H.ev (f X)) D.obj
      map := fun g ↦ H.transition D g _ _
      map_id := fun X x ↦ H.transition_id D _ x
      map_comp := fun g g' x ↦ H.transition_comp D g g' _ _ _ x }
  let l : ∀ {X : 𝒟} (f' : H.pt.obj X), D.obj →ₛₗ[H.ev f'] Pullback (H.ev (f X)) D.obj :=
    fun {X} f' ↦ (H.glue D f' (f X)).comp (Pullback.mk (H.ev f') D.obj)
  have hl : ∀ {X : 𝒟} (f' : H.pt.obj X) (x : Pullback (H.ev f') D.obj), Pullback.lift (l f') x = H.glue D f' (f X) x :=
    fun f' x ↦ LinearMap.congr_fun (Pullback.hom_ext fun m ↦ Pullback.lift_mk _ m) x
  refine ⟨⟨F, fun X Y g ↦ H.isBaseChangeMap_transition D g _ _⟩, ⟨⟨l, fun {X Y} g f' m ↦ ?_, fun {X} f' ↦ ?_,
    fun f₁ f₂ x ↦ ?_⟩⟩⟩
  · change H.transition D g _ _ (H.glue D _ _ (Pullback.mk _ _ m)) = H.glue D _ _ (Pullback.mk _ _ m)
    rw [transition_apply, trans_glue, glue_glue, Pullback.trans_mk]
  · exact (isBaseChangeMap_mk.trans_iff (RingHom.id_comp _) (l' := H.glue D f' (f X)) (l'' := l f') fun _ ↦ rfl).mpr
      (H.isBaseChangeMap_glue D _ _)
  · exact (hl _ _).trans ((H.glue_glue D _ _ _ _).trans (hl _ _).symm)

variable {H D} {D' : DescentContext.Datum R.context} {F F' : OModule 𝒪} (r : H.Realization D F) (r' : H.Realization D' F')

/-- **Morphisms** of descent data induce morphisms of crystals. -/
theorem existsUnique_hom (α : D ⟶ D') :
    ∃! β : F ⟶ F', ∀ {X : 𝒟} (f : H.pt.obj X) (m : D.obj), β.app X (r.l f m) = r'.l f (α.hom m) := by
  let f := fun X ↦ (H.nonempty X).some
  let β : ∀ X, F.obj X →ₗ[𝒪.obj X] F'.obj X := fun X ↦ Pullback.lift (r'.l (f X)) ∘ₗ
    Pullback.map (H.ev (f X)) α.hom.hom ∘ₗ (r.isBaseChangeMap (f X)).equiv.symm.toLinearMap
  have hβ : ∀ X (x : Pullback (H.ev (f X)) D.obj), β X (Pullback.lift (r.l (f X)) x) =
      Pullback.lift (r'.l (f X)) (Pullback.map (H.ev (f X)) α.hom.hom x) := fun X x ↦
    congrArg (fun y ↦ Pullback.lift (r'.l (f X)) (Pullback.map (H.ev (f X)) α.hom.hom y))
      ((r.isBaseChangeMap (f X)).equiv.symm_apply_apply x)
  have hl : ∀ {X : 𝒟} (f' : H.pt.obj X) (m : D.obj), β X (r.l f' m) = r'.l f' (α.hom m) := fun {X} f' m ↦ by
    rw [← Pullback.lift_mk (r.l f') m, ← r.lift_glue f' (f X), hβ, ← glue_map, r'.lift_glue, Pullback.map_mk,
      Pullback.lift_mk]
  refine ⟨⟨β, fun {X Y} g x ↦ ?_⟩, fun f' m ↦ hl f' m, fun β' hβ' ↦ OModule.hom_ext fun X x ↦ ?_⟩
  · refine LinearMap.congr_fun ((r.isBaseChangeMap (f X)).hom_ext (u := (β Y).comp (F.map g))
      (u' := (F'.map g).comp (β X)) fun m ↦ ?_) x
    change β Y (F.map g (r.l (f X) m)) = F'.map g (β X (r.l (f X) m))
    rw [r.map_l, hl, hl, r'.map_l]
  · exact LinearMap.congr_fun ((r.isBaseChangeMap (f X)).hom_ext (u := β'.app X) (u' := β X) fun m ↦ by
      rw [hβ', hl]) x

/-- The gluing condition for all pairs of points follows from the one in a universal case. -/
theorem Realization.lift_ε {X : 𝒟} (f f' : H.pt.obj X) (x : Pullback (R.a 0) D.obj) :
    Pullback.lift (r.l f') (Pullback.trans D.obj (H.ev₁_one f f') (ε D x)) =
      Pullback.lift (r.l f) (Pullback.trans D.obj (H.ev₁_zero f f') x) := by
  rw [← r.lift_glue f f', glue, Pullback.res_trans]

/-- A linear map `α` that induces a morphism of the crystals commutes with the descent data, if the base change of the second module
to `A₁` embeds into the values of the crystal. -/
theorem Realization.comm_of_forall
    (hr' : ∀ y y' : Pullback (R.a 1) D'.obj, (∀ {X : 𝒟} (f f' : H.pt.obj X),
      Pullback.lift (r'.l f') (Pullback.trans D'.obj (H.ev₁_one f f') y) =
        Pullback.lift (r'.l f') (Pullback.trans D'.obj (H.ev₁_one f f') y')) → y = y')
    (β : F ⟶ F') (α : D.obj ⟶ D'.obj)
    (h : ∀ {X : 𝒟} (f : H.pt.obj X) (m : D.obj), β.app X (r.l f m) = r'.l f (α m)) :
    (R.context.p 0).map α ≫ D'.iso.hom = D.iso.hom ≫ (R.context.p 1).map α := by
  have h1 : ∀ {X : 𝒟} (f : H.pt.obj X) (x : Pullback (H.ev f) D.obj),
      Pullback.lift (r'.l f) (Pullback.map (H.ev f) α.hom x) = β.app X (Pullback.lift (r.l f) x) := fun {X} f x ↦
    LinearMap.congr_fun (f := Pullback.lift (r'.l f) ∘ₗ Pullback.map (H.ev f) α.hom)
      (g := β.app X ∘ₗ Pullback.lift (r.l f)) (Pullback.hom_ext fun m ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, Pullback.map_mk, Pullback.lift_mk, Pullback.lift_mk, h]) x
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : Pullback (R.a 0) D.obj) ↦ hr' _ _ fun {X} f f' ↦ ?_)
  change Pullback.lift _ (Pullback.trans _ _ (ε D' (Pullback.map (R.a 0) α.hom x))) =
    Pullback.lift _ (Pullback.trans _ _ (Pullback.map (R.a 1) α.hom (ε D x)))
  rw [r'.lift_ε]
  refine (congrArg _ (Pullback.trans_map (H.ev₁_zero f f') α.hom x)).trans (Eq.trans ?_
    (congrArg _ (Pullback.trans_map (H.ev₁_one f f') α.hom (ε D x))).symm)
  rw [h1, h1, r.lift_ε]

/-! ### The functor -/

variable (H)

/-- The crystal of a module with descent datum. -/
noncomputable def toCrystalObj (D : DescentContext.Datum R.context) : Crystal 𝒪 := (H.exists_realization D).choose

/-- The crystal `H.toCrystalObj D` realizes `D`. -/
noncomputable def realization (D : DescentContext.Datum R.context) : H.Realization D (H.toCrystalObj D).obj :=
  (H.exists_realization D).choose_spec.some

/-- **The functor from modules with descent datum to crystals.** Only the realization should be used, not the construction. -/
noncomputable def toCrystal : DescentContext.Datum R.context ⥤ Crystal 𝒪 where
  obj := H.toCrystalObj
  map {D D'} α := ObjectProperty.homMk (existsUnique_hom (H.realization D) (H.realization D') α).choose
  map_id D := ObjectProperty.hom_ext _ ((existsUnique_hom (H.realization D) (H.realization D) (𝟙 D)).unique
    (existsUnique_hom (H.realization D) (H.realization D) (𝟙 D)).choose_spec.1 fun _ _ ↦ rfl)
  map_comp {D D' D''} α α' := ObjectProperty.hom_ext _
    ((existsUnique_hom (H.realization D) (H.realization D'') (α ≫ α')).unique
      (existsUnique_hom (H.realization D) (H.realization D'') (α ≫ α')).choose_spec.1 fun f m ↦ by
        have h1 := (existsUnique_hom (H.realization D) (H.realization D') α).choose_spec.1 f m
        have h2 := (existsUnique_hom (H.realization D') (H.realization D'') α').choose_spec.1 f (α.hom m)
        exact (congrArg _ h1).trans h2)

theorem toCrystal_map_app {D D' : DescentContext.Datum R.context} (α : D ⟶ D') {X : 𝒟} (f : H.pt.obj X) (m : D.obj) :
    (H.toCrystal.map α).hom.app X ((H.realization D).l f m) = (H.realization D').l f (α.hom m) :=
  (existsUnique_hom (H.realization D) (H.realization D') α).choose_spec.1 f m

/-- A crystal that realizes `D` is isomorphic to the crystal of `D`. -/
theorem exists_iso {F : Crystal 𝒪} (r : H.Realization D F.obj) : ∃ e : H.toCrystal.obj D ≅ F,
    ∀ {X : 𝒟} (f : H.pt.obj X) (m : D.obj), e.hom.hom.app X ((H.realization D).l f m) = r.l f m := by
  obtain ⟨β, hβ, -⟩ := existsUnique_hom (H.realization D) r (𝟙 D)
  obtain ⟨β', hβ', -⟩ := existsUnique_hom r (H.realization D) (𝟙 D)
  exact ⟨⟨ObjectProperty.homMk β, ObjectProperty.homMk β',
    ObjectProperty.hom_ext _ ((existsUnique_hom (H.realization D) (H.realization D) (𝟙 D)).unique
      (fun f m ↦ (congrArg _ (hβ f m)).trans (hβ' f m)) fun _ _ ↦ rfl),
    ObjectProperty.hom_ext _ ((existsUnique_hom r r (𝟙 D)).unique
      (fun f m ↦ (congrArg _ (hβ' f m)).trans (hβ f m)) fun _ _ ↦ rfl)⟩, hβ⟩

theorem nonempty_iso {F : Crystal 𝒪} (r : H.Realization D F.obj) : Nonempty (H.toCrystal.obj D ≅ F) :=
  ⟨(H.exists_iso r).choose⟩

end Points

end CosimplicialRing

end TauCeti
