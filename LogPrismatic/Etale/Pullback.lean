/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.HomOver
public import Mathlib.Algebra.Category.MonCat.FilteredColimits
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-!
# Pushing étale objects forward, and inverse images of presheaves of monoids

Let `g : X ⟶ X'` be a map in a category with étale sites. The pushout along `g` is a functor from `Et X` to `Et X'`. The *presheaf
inverse image* of a functor `F` on `Et X` is the functor `N` on `Et X'` whose value at `B'` is the colimit of the monoids `F(B)` over all
maps `B ⟶ B'` over `g`, where `B` is étale over `X` (`proofs.md`, 9.3 (a)). These colimits are filtered. So `N` consists of integral
monoids if `F` does, which is the reason why inverse images of integral log structures are integral.

## Main definitions

* `EtaleGeometry.push g`: the functor from `Et X` to `Et X'`.

## Main results

* `EtaleGeometry.exists_pullback`: the presheaf inverse image and its universal property, also for homomorphisms over a second map
  `X' ⟶ X''`.

## Tau Ceti

Together with `LogPrismatic.Etale.Geometry`. The inverse image is a left Kan extension, and it is taken from Mathlib.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {X X' X'' : 𝒜} (g : X ⟶ X') (g' : X' ⟶ X'')

/-! ### Pushing forward -/

/-- The pushout of an object of `Et X` along `g`. -/
noncomputable def pushObj (B : Et X) : Et X' := (exists_isPushout_ofBase g B).choose

/-- The map from `B` to its pushout. -/
noncomputable def toPush (B : Et X) : (incl X).obj B ⟶ (incl X').obj (pushObj g B) := (exists_isPushout_ofBase g B).choose_spec.choose

theorem isPushout_toPush (B : Et X) : IsPushout (ofBase B) g (toPush g B) (ofBase (pushObj g B)) :=
  (exists_isPushout_ofBase g B).choose_spec.choose_spec

variable {g}

/-- The map out of the pushout that is given by a map over `g`. -/
noncomputable def pushDesc {B : Et X} {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B') :
    pushObj g B ⟶ B' := homMk ((isPushout_toPush g B).desc _ _ w) ((isPushout_toPush g B).inr_desc _ _ w)

@[reassoc]
theorem toPush_pushDesc {B : Et X} {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B') :
    toPush g B ≫ (incl X').map (pushDesc k w) = k := by
  rw [pushDesc, map_homMk, IsPushout.inl_desc]

theorem push_hom_ext {B : Et X} {B' : Et X'} {a b : pushObj g B ⟶ B'} (h : toPush g B ≫ (incl X').map a = toPush g B ≫ (incl X').map b) :
    a = b := hom_ext ((isPushout_toPush g B).hom_ext h (by rw [ofBase_map, ofBase_map]))

theorem ofBase_toPush_map {B : Et X} {B' : Et X'} (a : pushObj g B ⟶ B') : ofBase B ≫ toPush g B ≫ (incl X').map a = g ≫ ofBase B' := by
  rw [reassoc_of% (isPushout_toPush g B).w, ofBase_map]

theorem ofBase_map_toPush {B C : Et X} (f : B ⟶ C) : ofBase B ≫ (incl X).map f ≫ toPush g C = g ≫ ofBase (pushObj g C) := by
  rw [ofBase_map_assoc, (isPushout_toPush g C).w]

variable (g) in
/-- **Pushing forward** along `g`. -/
noncomputable abbrev push : Et X ⥤ Et X' where
  obj := pushObj g
  map {_ C} f := pushDesc ((incl X).map f ≫ toPush g C) (ofBase_map_toPush f)
  map_id B := push_hom_ext (by rw [toPush_pushDesc, CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id])
  map_comp f f' := push_hom_ext (by
    rw [toPush_pushDesc, Functor.map_comp, Functor.map_comp, toPush_pushDesc_assoc, Category.assoc, Category.assoc, toPush_pushDesc])

@[reassoc]
theorem toPush_map_push {B C : Et X} (f : B ⟶ C) : toPush g B ≫ (incl X').map ((push g).map f) = (incl X).map f ≫ toPush g C :=
  toPush_pushDesc _ (ofBase_map_toPush f)

theorem isPushout_push {B C : Et X} (f : B ⟶ C) :
    IsPushout ((incl X).map f) (toPush g B) (toPush g C) ((incl X').map ((push g).map f)) := by
  refine IsPushout.of_left ?_ (toPush_map_push f).symm (isPushout_toPush g B)
  rw [ofBase_map, ofBase_map]
  exact isPushout_toPush g C

theorem isCovering_push {ι : Type} [Finite ι] {B : Et X} {C : ι → Et X} {f : ∀ i, B ⟶ C i} (hf : (covers X).IsCovering f) :
    (covers X').IsCovering fun i ↦ (push g).map (f i) := isCovering_of_isPushout hf fun i ↦ isPushout_push (f i)

variable (g) in
/-- The composition of a sheaf with the functor `push g` is a sheaf. -/
theorem isMonoidSheaf_push {G : Et X' ⥤ CommMonCat.{u}} (hG : IsMonoidSheaf (covers X') G) : IsMonoidSheaf (covers X) (push g ⋙ G) :=
  fun {ι _ B C} f hf s hs ↦ by
    refine hG _ (isCovering_push (g := g) hf) s fun i j Z b c e ↦ ?_
    obtain ⟨D, a₁, a₂, d, w, h₁, h₂⟩ := exists_common (f i) (f j) (toPush g _ ≫ (incl X').map b) (toPush g _ ≫ (incl X').map c) (by
      rw [← toPush_map_push_assoc, ← toPush_map_push_assoc, ← Functor.map_comp, e, Functor.map_comp])
    have hd : ofBase D ≫ d = g ≫ ofBase Z := by rw [← ofBase_map a₁, Category.assoc, h₁, ofBase_toPush_map]
    have hb : (push g).map a₁ ≫ pushDesc d hd = b := push_hom_ext (by
      rw [Functor.map_comp, toPush_map_push_assoc, toPush_pushDesc, h₁])
    have hc : (push g).map a₂ ≫ pushDesc d hd = c := push_hom_ext (by
      rw [Functor.map_comp, toPush_map_push_assoc, toPush_pushDesc, h₂])
    rw [← hb, ← hc]
    exact (map_comp_apply G _ _ _).trans ((congrArg (G.map (pushDesc d hd)).hom (hs i j a₁ a₂ w)).trans (map_comp_apply G _ _ _).symm)

/-! ### Homomorphisms over `g` as maps of functors -/

section

variable {F : Et X ⥤ CommMonCat.{u}} {F' : Et X' ⥤ CommMonCat.{u}} {F'' : Et X'' ⥤ CommMonCat.{u}}

/-- A homomorphism over `g`, as a map to the composition of `F'` with the functor `push g`. -/
noncomputable def HomOver.toPushHom (t : HomOver g F F') : F ⟶ push g ⋙ F' where
  app B := CommMonCat.ofHom (t.app (toPush g B) (isPushout_toPush g B).w)
  naturality B C f := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ (t.app_map f _ (isPushout_toPush g C).w x).trans
    ((t.app_congr (toPush_map_push f).symm _ x).trans (t.map_app (toPush g B) (isPushout_toPush g B).w ((push g).map f) x).symm))

/-- A map to the composition of `F'` with the functor `push g`, as a homomorphism over `g`. -/
noncomputable def HomOver.ofPushHom (η : F ⟶ push g ⋙ F') : HomOver g F F' where
  app {B _} k w := (F'.map (pushDesc k w)).hom.comp (η.app B).hom
  map_app k w f' x := (map_comp_apply F' _ f' _).symm.trans (congrArg (fun a ↦ (F'.map a).hom _) (push_hom_ext (by
    rw [Functor.map_comp, toPush_pushDesc_assoc, toPush_pushDesc])))
  app_map f k w x := (congrArg _ (app_map_apply η f x)).trans ((map_comp_apply F' _ _ _).symm.trans
    (congrArg (fun a ↦ (F'.map a).hom _) (push_hom_ext (by
      rw [Functor.map_comp, ← Category.assoc, toPush_map_push, Category.assoc, toPush_pushDesc, toPush_pushDesc]))))

theorem HomOver.ofPushHom_toPushHom (t : HomOver g F F') : ofPushHom t.toPushHom = t := by
  ext B B' k w x
  exact (t.map_app (toPush g B) (isPushout_toPush g B).w (pushDesc k w) x).trans (t.app_congr (toPush_pushDesc k w) _ x)

theorem HomOver.toPushHom_ofPushHom (η : F ⟶ push g ⋙ F') : (ofPushHom η).toPushHom = η := by
  ext B x
  refine (congrArg (fun a ↦ (F'.map a).hom ((η.app B).hom x)) (push_hom_ext ?_)).trans (map_id_apply F' _ ((η.app B).hom x))
  rw [toPush_pushDesc, CategoryTheory.Functor.map_id, Category.comp_id]

theorem HomOver.toPushHom_injective : Function.Injective (toPushHom : HomOver g F F' → _) :=
  Function.LeftInverse.injective ofPushHom_toPushHom

/-- Homomorphisms over a composition, as homomorphisms over the first map. -/
noncomputable def HomOver.toPushHomOver {g'' : X ⟶ X''} (hg : g ≫ g' = g'') (t : HomOver g'' F F'') : HomOver g F (push g' ⋙ F'') where
  app {B B'} k w := t.app (k ≫ toPush g' B') (by rw [reassoc_of% w, (isPushout_toPush g' B').w, ← hg, Category.assoc])
  map_app {B B' C'} k w f' x := (t.map_app _ _ ((push g').map f') x).trans (t.app_congr (by
    rw [Category.assoc, toPush_map_push, Category.assoc]) _ x)
  app_map f k w x := (t.app_map f _ _ x).trans (t.app_congr (Category.assoc _ _ _).symm _ x)

/-- Compositions in terms of homomorphisms over the first map. -/
theorem HomOver.isComp_iff {g' : X' ⟶ X''} {g'' : X ⟶ X''} (hg : g ≫ g' = g'') (h : HomOver g F F') (s : HomOver g' F' F'')
    (t : HomOver g'' F F'') : IsComp h s t ↔ h.postcomp s.toPushHom = t.toPushHomOver g' hg := by
  constructor
  · intro H
    ext B B' k w x
    exact (H k (toPush g' B') w (isPushout_toPush g' B').w _ x).symm
  · intro H B B' B'' a b ha hb w x
    have h1 := congrArg (fun r : HomOver g F (push g' ⋙ F'') ↦ (F''.map (pushDesc b hb)).hom (r.app a ha x)) H
    have h2 : (F''.map (pushDesc b hb)).hom (s.app (toPush g' B') (isPushout_toPush g' B').w (h.app a ha x)) = s.app b hb (h.app a ha x) :=
      (s.map_app _ _ _ _).trans (s.app_congr (toPush_pushDesc b hb) _ _)
    refine Eq.trans ?_ (h1.symm.trans h2)
    refine Eq.trans ?_ (t.map_app _ _ (pushDesc b hb) x).symm
    exact t.app_congr (by rw [Category.assoc, toPush_pushDesc]) _ x

end

/-! ### The presheaf inverse image -/

section Filtered

variable (g) (T : Et X')

/-- Maps from `B` to `T` over `g`. -/
private noncomputable abbrev arrowMk {B : Et X} (k : (incl X).obj B ⟶ (incl X').obj T) (w : ofBase B ≫ k = g ≫ ofBase T) :
    CostructuredArrow (push g) T := CostructuredArrow.mk (Y := B) (pushDesc k w)

private theorem map_pushDesc {B C : Et X} (f : B ⟶ C) (k : (incl X).obj C ⟶ (incl X').obj T) (w : ofBase C ≫ k = g ≫ ofBase T) {a : pushObj g B ⟶ T}
    (h : (incl X).map f ≫ k = toPush g B ≫ (incl X').map a) : (push g).map f ≫ pushDesc k w = a :=
  push_hom_ext (by rw [Functor.map_comp, ← Category.assoc, toPush_map_push, Category.assoc, toPush_pushDesc, h])

instance : IsFiltered (CostructuredArrow (push g) T) where
  nonempty := ⟨arrowMk g T (retr X ≫ g ≫ ofBase T) (by rw [← Category.assoc, ofBase_retr, Category.id_comp])⟩
  cocone_objs S₁ S₂ := by
    obtain ⟨D, a₁, a₂, d, -, h₁, h₂⟩ := exists_common (fromSelf S₁.left) (fromSelf S₂.left) (toPush g _ ≫ (incl X').map S₁.hom)
      (toPush g _ ≫ (incl X').map S₂.hom) (eq_of_ofBase_self (by rw [ofBase_map_assoc, ofBase_map_assoc, ofBase_toPush_map, ofBase_toPush_map]))
    have hd : ofBase D ≫ d = g ≫ ofBase T := by rw [← ofBase_map a₁, Category.assoc, h₁, ofBase_toPush_map]
    exact ⟨arrowMk g T d hd, CostructuredArrow.homMk a₁ (map_pushDesc g T a₁ d hd h₁), CostructuredArrow.homMk a₂ (map_pushDesc g T a₂ d hd h₂), trivial⟩
  cocone_maps S₁ S₂ a b := by
    obtain ⟨W, i₁, i₂, -, sq⟩ := exists_isPushout_map (fromSelf S₁.left) (fromSelf S₁.left)
    have hW {Y : Et X} (c₁ c₂ : S₁.left ⟶ Y) : ∃ c : W ⟶ Y, i₁ ≫ c = c₁ ∧ i₂ ≫ c = c₂ := by
      have h1 : (incl X).map (fromSelf S₁.left) ≫ (incl X).map c₁ = (incl X).map (fromSelf S₁.left) ≫ (incl X).map c₂ := by
        rw [← Functor.map_comp, ← Functor.map_comp, self_hom_ext (_ ≫ c₁)]
      have h2 : ofBase W ≫ sq.desc _ _ h1 = ofBase Y := by rw [← ofBase_map i₁, Category.assoc, sq.inl_desc, ofBase_map]
      exact ⟨homMk _ h2, hom_ext (by rw [Functor.map_comp, map_homMk, sq.inl_desc]), hom_ext (by rw [Functor.map_comp, map_homMk, sq.inr_desc])⟩
    obtain ⟨c, hc₁, hc₂⟩ := hW a.left b.left
    obtain ⟨c', hc₁', hc₂'⟩ := hW (𝟙 _) (𝟙 _)
    have key (f : S₁ ⟶ S₂) : (incl X).map f.left ≫ toPush g _ ≫ (incl X').map S₂.hom = toPush g _ ≫ (incl X').map S₁.hom := by
      rw [← CostructuredArrow.w f, Functor.map_comp, ← Category.assoc, ← Category.assoc, toPush_map_push]
    obtain ⟨D, a₁, a₂, d, e, h₁, -⟩ := exists_common c c' (toPush g _ ≫ (incl X').map S₂.hom) (toPush g _ ≫ (incl X').map S₁.hom)
      (sq.hom_ext (by rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hc₁, hc₁', key, CategoryTheory.Functor.map_id, Category.id_comp])
        (by rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hc₂, hc₂', key, CategoryTheory.Functor.map_id, Category.id_comp]))
    have hd : ofBase D ≫ d = g ≫ ofBase T := by rw [← ofBase_map a₁, Category.assoc, h₁, ofBase_toPush_map]
    refine ⟨arrowMk g T d hd, CostructuredArrow.homMk a₁ (map_pushDesc g T a₁ d hd h₁), CostructuredArrow.hom_ext _ _ ?_⟩
    change a.left ≫ a₁ = b.left ≫ a₁
    rw [← hc₁, ← hc₂, Category.assoc, Category.assoc, e, reassoc_of% hc₁', reassoc_of% hc₂']

end Filtered

private theorem hasColimitsOfShape {J : Type (u + 1)} [Category.{u} J] [EssentiallySmall.{u} J] [IsFiltered J] :
    HasColimitsOfShape J CommMonCat.{u} ∧ PreservesColimitsOfShape J (forget CommMonCat.{u}) := by
  let e := equivSmallModel.{u} J
  have : IsFiltered (SmallModel.{u} J) := IsFiltered.of_equivalence e
  have h1 : HasColimitsOfShape (SmallModel.{u} J) CommMonCat.{u} := ⟨fun F ↦ ⟨_, CommMonCat.FilteredColimits.colimitCoconeIsColimit F⟩⟩
  exact ⟨hasColimitsOfShape_of_equivalence e.symm, preservesColimitsOfShape_of_equiv e.symm _⟩

/-- **The presheaf inverse image** (`proofs.md`, 9.3 (a)): a functor `N` on `Et X'` with a homomorphism `F ⟶ g_* N`, such that the
homomorphisms from `N` over any map `g' : X' ⟶ X''` are those from `F` over `g ≫ g'`. If `F` consists of integral monoids, so does `N`. -/
theorem exists_pullback (g : X ⟶ X') (F : Et X ⥤ CommMonCat.{u}) : ∃ (N : Et X' ⥤ CommMonCat.{u}) (h : HomOver g F N),
    (∀ {X'' : 𝒜} {g' : X' ⟶ X''} {g'' : X ⟶ X''} (_ : g ≫ g' = g'') {F'' : Et X'' ⥤ CommMonCat.{u}} (t : HomOver g'' F F''),
      ∃! s : HomOver g' N F'', HomOver.IsComp h s t) ∧ ((∀ B, IsCancelMul (F.obj B)) → ∀ B', IsCancelMul (N.obj B')) := by
  have h1 (T : Et X') := hasColimitsOfShape (J := CostructuredArrow (push g) T)
  have (T : Et X') := (h1 T).1
  have (T : Et X') := (h1 T).2
  have : (push g).HasPointwiseLeftKanExtension F := fun T ↦ inferInstance
  let N := (push g).pointwiseLeftKanExtension F
  let α : F ⟶ push g ⋙ N := (push g).pointwiseLeftKanExtensionUnit F
  have : N.IsLeftKanExtension α := inferInstance
  refine ⟨N, .ofPushHom α, fun {X'' g' g''} hg F'' t ↦ ?_, fun hF T ↦ ?_⟩
  · have key (s : HomOver g' N F'') : HomOver.IsComp (.ofPushHom α) s t ↔
        (N.homEquivOfIsLeftKanExtension α (push g' ⋙ F'')) s.toPushHom = (t.toPushHomOver g' hg).toPushHom := by
      rw [HomOver.isComp_iff hg]
      refine ⟨fun h ↦ ?_, fun h ↦ HomOver.toPushHom_injective (Eq.trans ?_ h)⟩
      · rw [← h]
        ext B x
        exact congrArg (s.toPushHom.app _).hom (ConcreteCategory.congr_hom (NatTrans.congr_app (HomOver.toPushHom_ofPushHom α) B) x).symm
      · ext B x
        exact congrArg (s.toPushHom.app _).hom (ConcreteCategory.congr_hom (NatTrans.congr_app (HomOver.toPushHom_ofPushHom α) B) x)
    let s := (N.homEquivOfIsLeftKanExtension α (push g' ⋙ F'')).symm (t.toPushHomOver g' hg).toPushHom
    refine ⟨.ofPushHom s, (key _).mpr ?_, fun s' hs' ↦ HomOver.toPushHom_injective ?_⟩
    · rw [HomOver.toPushHom_ofPushHom, Equiv.apply_symm_apply]
    · rw [HomOver.toPushHom_ofPushHom, Equiv.eq_symm_apply, ← (key s').mp hs']
  · let c := (Functor.LeftExtension.mk N α).coconeAt T
    have hc : IsColimit c := (push g).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F T
    have h2 : IsLeftCancelMul (N.obj T) := ⟨fun a b b' (e : a * b = a * b') ↦ by
      obtain ⟨S₁, a₁, rfl⟩ := Concrete.isColimit_exists_rep _ hc a
      obtain ⟨S₂, b₁, rfl⟩ := Concrete.isColimit_exists_rep _ hc b
      obtain ⟨S₃, b₂, rfl⟩ := Concrete.isColimit_exists_rep _ hc b'
      let S := IsFiltered.max₃ S₁ S₂ S₃
      let D := CostructuredArrow.proj (push g) T ⋙ F
      have hι {S₀ : CostructuredArrow (push g) T} (f : S₀ ⟶ S) (x : D.obj S₀) : (c.ι.app S).hom ((D.map f).hom x) = (c.ι.app S₀).hom x :=
        ConcreteCategory.congr_hom (c.w f) x
      let a' := (D.map (IsFiltered.firstToMax₃ S₁ S₂ S₃)).hom a₁
      let b₁' := (D.map (IsFiltered.secondToMax₃ S₁ S₂ S₃)).hom b₁
      let b₂' := (D.map (IsFiltered.thirdToMax₃ S₁ S₂ S₃)).hom b₂
      have e' : (c.ι.app S).hom (a' * b₁') = (c.ι.app S).hom (a' * b₂') := by
        rw [map_mul, map_mul, hι, hι, hι]; exact e
      obtain ⟨S₀, f₀, f₁, h⟩ := Concrete.isColimit_exists_of_rep_eq _ hc _ _ e'
      let S' := IsFiltered.coeq f₀ f₁
      let f := f₀ ≫ IsFiltered.coeqHom f₀ f₁
      have h3 : (D.map f).hom (a' * b₁') = (D.map f).hom (a' * b₂') := by
        have h6 := congrArg (D.map (IsFiltered.coeqHom f₀ f₁)).hom h
        refine (ConcreteCategory.congr_hom (D.map_comp f₀ _) _).trans (h6.trans ((ConcreteCategory.congr_hom (D.map_comp f₁ _) _).symm.trans ?_))
        rw [← IsFiltered.coeq_condition]
      rw [map_mul, map_mul] at h3
      have : IsCancelMul (D.obj S') := hF _
      have h4 : (c.ι.app S').hom ((D.map f).hom b₁') = (c.ι.app S').hom ((D.map f).hom b₂') := congrArg _ (mul_left_cancel h3)
      have h5 (x : D.obj S) : (c.ι.app S').hom ((D.map f).hom x) = (c.ι.app S).hom x := ConcreteCategory.congr_hom (c.w f) x
      rw [h5, h5, hι, hι] at h4
      exact h4⟩
    exact { h2 with mul_right_cancel := fun a b c e ↦ mul_left_cancel (a := a) (by simpa only [mul_comm] using e) }

end EtaleGeometry

end TauCeti
