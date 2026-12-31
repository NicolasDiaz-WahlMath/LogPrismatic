/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.DescentData
public import Mathlib.CategoryTheory.Yoneda

/-!
# Crystals and descent data for the self-coproducts of an object

Let `S` be an object of `𝒟` that maps to every object, with self-coproducts `S₁` of two and `S₂` of three copies.
Then crystals over `𝒪` are the same as modules over `𝒪 S` with a descent datum over `𝒪 S₁` and `𝒪 S₂`. This is part of
`proofs.md`, 5.7 (b). The proof is formal: it needs no flatness, completeness or finiteness.

## Main definitions

* `SelfCoproducts S`: the self-coproducts, given by the part of their universal property that is used.
* `SelfCoproducts.ring`, `SelfCoproducts.points`: the cosimplicial ring `𝒪 S → 𝒪 S₁ → 𝒪 S₂`, and its points.

## Main results

* `SelfCoproducts.isEquivalence_toCrystal`, `SelfCoproducts.equivalence`.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w

variable {𝒟 : Type w} [Category.{v} 𝒟]

/-- The coproducts of two and of three copies of `S`, with the maps along the edges. -/
structure SelfCoproducts (S : 𝒟) where
  /-- The coproduct of two copies. -/
  S₁ : 𝒟
  /-- The coproduct of three copies. -/
  S₂ : 𝒟
  /-- The injections into `S₁`. -/
  p : Fin 2 → (S ⟶ S₁)
  /-- The injections into `S₂`. -/
  c : Fin 3 → (S ⟶ S₂)
  /-- The map `S₁ ⟶ S₂` along an edge. -/
  δ : ∀ {i j : Fin 3}, i < j → (S₁ ⟶ S₂)
  zero_δ : ∀ {i j : Fin 3} (hij : i < j), p 0 ≫ δ hij = c i
  one_δ : ∀ {i j : Fin 3} (hij : i < j), p 1 ≫ δ hij = c j
  existsUnique : ∀ {X : 𝒟} (f f' : S ⟶ X), ∃! g : S₁ ⟶ X, p 0 ≫ g = f ∧ p 1 ≫ g = f'
  exists_desc : ∀ {X : 𝒟} (f : Fin 3 → (S ⟶ X)), ∃ g : S₂ ⟶ X, ∀ i, c i ≫ g = f i

namespace SelfCoproducts

variable {S : 𝒟} (T : SelfCoproducts S) (𝒪 : 𝒟 ⥤ CommRingCat.{u})

/-- The cosimplicial ring `𝒪 S → 𝒪 S₁ → 𝒪 S₂`. -/
def ring : CosimplicialRing (𝒪.obj S) (𝒪.obj T.S₁) (𝒪.obj T.S₂) where
  a ν := (𝒪.map (T.p ν)).hom
  c i := (𝒪.map (T.c i)).hom
  δ hij := (𝒪.map (T.δ hij)).hom
  δ_zero hij := by rw [hom_comp, T.zero_δ]
  δ_one hij := by rw [hom_comp, T.one_δ]

/-- The map out of `S₁` given by two maps out of `S`. -/
noncomputable def desc {X : 𝒟} (f f' : S ⟶ X) : T.S₁ ⟶ X := (T.existsUnique f f').choose

@[reassoc (attr := simp)]
theorem zero_desc {X : 𝒟} (f f' : S ⟶ X) : T.p 0 ≫ T.desc f f' = f := (T.existsUnique f f').choose_spec.1.1

@[reassoc (attr := simp)]
theorem one_desc {X : 𝒟} (f f' : S ⟶ X) : T.p 1 ≫ T.desc f f' = f' := (T.existsUnique f f').choose_spec.1.2

theorem eq_desc {X : 𝒟} {f f' : S ⟶ X} {g : T.S₁ ⟶ X} (h₀ : T.p 0 ≫ g = f) (h₁ : T.p 1 ≫ g = f') :
    g = T.desc f f' := (T.existsUnique f f').choose_spec.2 g ⟨h₀, h₁⟩

variable (hS : ∀ X : 𝒟, Nonempty (S ⟶ X))

/-- The points of `X` are the maps `S ⟶ X`. -/
noncomputable def points : (T.ring 𝒪).Points 𝒪 where
  pt := coyoneda.obj (Opposite.op S)
  ev {X} (f : S ⟶ X) := (𝒪.map f).hom
  ev₁ {X} (f f' : S ⟶ X) := (𝒪.map (T.desc f f')).hom
  ev₁_zero {X} (f f' : S ⟶ X) := by
    change (𝒪.map (T.desc f f')).hom.comp (𝒪.map (T.p 0)).hom = _
    rw [hom_comp, T.zero_desc]
  ev₁_one {X} (f f' : S ⟶ X) := by
    change (𝒪.map (T.desc f f')).hom.comp (𝒪.map (T.p 1)).hom = _
    rw [hom_comp, T.one_desc]
  map_ev {X Y} g (f : S ⟶ X) := hom_comp f g
  map_ev₁ {X Y} g (f f' : S ⟶ X) := by
    rw [hom_comp]
    change _ = (𝒪.map (T.desc (f ≫ g) (f' ≫ g))).hom
    rw [T.eq_desc (T.zero_desc_assoc f f' g) (T.one_desc_assoc f f' g)]
  exists_ev₂ {X} (f : Fin 3 → (S ⟶ X)) := by
    obtain ⟨g, hg⟩ := T.exists_desc f
    refine ⟨(𝒪.map g).hom, fun {i j} hij ↦ ?_⟩
    change (𝒪.map g).hom.comp (𝒪.map (T.δ hij)).hom = _
    rw [hom_comp]
    exact congrArg (fun k ↦ (𝒪.map k).hom) (T.eq_desc (by rw [← Category.assoc, T.zero_δ, hg])
      (by rw [← Category.assoc, T.one_δ, hg]))
  nonempty := hS

variable {𝒪}

/-- The descent datum of a crystal. -/
theorem exists_realization (F : Crystal 𝒪) :
    ∃ D : DescentContext.Datum (T.ring 𝒪).context, Nonempty ((T.points 𝒪 hS).Realization D F.obj) := by
  let R := T.ring 𝒪
  let l : ∀ {X : 𝒟} (f : S ⟶ X), F.obj.obj S →ₛₗ[(𝒪.map f).hom] F.obj.obj X := fun f ↦ F.obj.map f
  let e : ∀ ν, Pullback (R.a ν) (F.obj.obj S) ≃ₗ[𝒪.obj T.S₁] F.obj.obj T.S₁ := fun ν ↦ (F.property (T.p ν)).equiv
  let ε : Pullback (R.a 0) (F.obj.obj S) ≃ₗ[𝒪.obj T.S₁] Pullback (R.a 1) (F.obj.obj S) := e 0 ≪≫ₗ (e 1).symm
  have hε : ∀ x, Pullback.lift (l (T.p 1)) (ε x) = Pullback.lift (l (T.p 0)) x := fun x ↦ (e 1).apply_symm_apply (e 0 x)
  -- the base change of `ε` corresponds to the identity
  have key : ∀ {X : 𝒟} (g : T.S₁ ⟶ X) (f f' : S ⟶ X) (h₀ : T.p 0 ≫ g = f) (h₁ : T.p 1 ≫ g = f')
      (h₀' : (𝒪.map g).hom.comp (R.a 0) = (𝒪.map f).hom) (h₁' : (𝒪.map g).hom.comp (R.a 1) = (𝒪.map f').hom) (x),
      Pullback.lift (l f') (Pullback.res h₀' h₁' ε.toLinearMap x) = Pullback.lift (l f) x := by
    intro X g f f' h₀ h₁ h₀' h₁' x
    exact Pullback.lift_res h₀' h₁' (n := F.obj.map g) (fun m ↦ by subst h₀; exact (F.obj.map_comp (T.p 0) g m).symm)
      (fun m ↦ by subst h₁; exact (F.obj.map_comp (T.p 1) g m).symm) hε x
  let D : DescentContext.Datum R.context :=
    { obj := .of _ (F.obj.obj S)
      iso := ε.toModuleIso
      cocycle := ModuleCat.hom_ext (LinearMap.ext fun x ↦ (F.property (T.c 2)).1 (by
        refine (key (T.δ (show (1 : Fin 3) < 2 by decide)) _ _ (T.zero_δ _) (T.one_δ _) (R.δ_zero _) (R.δ_one _) _).trans ?_
        refine (key (T.δ (show (0 : Fin 3) < 1 by decide)) _ _ (T.zero_δ _) (T.one_δ _) (R.δ_zero _) (R.δ_one _) _).trans ?_
        exact (key (T.δ (show (0 : Fin 3) < 2 by decide)) _ _ (T.zero_δ _) (T.one_δ _) (R.δ_zero _) (R.δ_one _) x).symm)) }
  exact ⟨D, ⟨⟨fun f ↦ l f, fun g f m ↦ (F.obj.map_comp f g m).symm, fun f ↦ F.property f,
    fun f f' x ↦ key (T.desc f f') f f' (T.zero_desc f f') (T.one_desc f f') _ _ x⟩⟩⟩

/-- **Crystals are modules with descent datum** (`proofs.md`, 5.7 (b)). -/
theorem isEquivalence_toCrystal : (T.points 𝒪 hS).toCrystal.IsEquivalence := by
  let H := T.points 𝒪 hS
  have hinj : ∀ (D : DescentContext.Datum (T.ring 𝒪).context), Function.Bijective ((H.realization D).l (𝟙 S)) := fun D ↦
    (IsBaseChangeMap.iff_bijective ⟨fun a b h ↦ by rwa [hom_id, hom_id] at h, fun a ↦ ⟨a, hom_id _ a⟩⟩).mp
      ((H.realization D).isBaseChangeMap (𝟙 S))
  have hid : T.desc (T.p 0) (T.p 1) = 𝟙 _ := (T.eq_desc (Category.comp_id _) (Category.comp_id _)).symm
  exact
  { faithful := ⟨fun {D D' α α'} h ↦ DescentContext.Datum.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun m ↦
      (hinj D').1 (by
        have h1 := H.toCrystal_map_app α (𝟙 S) m
        have h2 := H.toCrystal_map_app α' (𝟙 S) m
        rw [h] at h1
        exact h1.symm.trans h2)))⟩
    full := ⟨fun {D D'} β ↦ by
      let r := H.realization D
      let r' := H.realization D'
      let e' := LinearEquiv.ofBijective
        ({ toFun := r'.l (𝟙 S), map_add' := map_add _, map_smul' := fun a m ↦
            (map_smulₛₗ (r'.l (𝟙 S)) a m).trans (congrArg (· • r'.l (𝟙 S) m) (hom_id S a)) } :
          D'.obj →ₗ[𝒪.obj S] (H.toCrystalObj D').obj.obj S) (hinj D')
      let e : D.obj →ₗ[𝒪.obj S] (H.toCrystalObj D).obj.obj S :=
        { toFun := r.l (𝟙 S), map_add' := map_add _, map_smul' := fun a m ↦
            (map_smulₛₗ (r.l (𝟙 S)) a m).trans (congrArg (· • r.l (𝟙 S) m) (hom_id S a)) }
      let α : D.obj ⟶ D'.obj := ModuleCat.ofHom (e'.symm.toLinearMap ∘ₗ β.hom.app S ∘ₗ e)
      have hα₀ : ∀ m, β.hom.app S (r.l (𝟙 S) m) = r'.l (𝟙 S) (α m) := fun m ↦
        (e'.apply_symm_apply (β.hom.app S (e m))).symm
      have hα : ∀ {X : 𝒟} (f : S ⟶ X) (m : D.obj), β.hom.app X (r.l f m) = r'.l f (α m) := fun {X} f m ↦ by
        have h1 : ∀ {D₀ : DescentContext.Datum (T.ring 𝒪).context} {F₀ : OModule 𝒪} (r₀ : H.Realization D₀ F₀) (m : D₀.obj),
            F₀.map f (r₀.l (𝟙 S) m) = r₀.l f m := fun r₀ m ↦
          (r₀.map_l f (𝟙 S) m).trans (congrArg (fun g : S ⟶ X ↦ r₀.l g m) (Category.id_comp f))
        exact (congrArg (β.hom.app X) (h1 r m)).symm.trans ((β.hom.naturality f _).trans
          ((congrArg _ (hα₀ m)).trans (h1 r' (α m))))
      refine ⟨⟨α, r.comm_of_forall r' (fun y y' h ↦ ?_) β.hom α hα⟩, ObjectProperty.hom_ext _
        ((CosimplicialRing.Points.existsUnique_hom r r' _).unique (H.toCrystal_map_app _) hα)⟩
      have h1 := h (T.p 0) (T.p 1)
      have h2 : H.ev₁ (T.p 0) (T.p 1) = RingHom.id _ := by
        change (𝒪.map (T.desc (T.p 0) (T.p 1))).hom = _
        rw [hid, 𝒪.map_id]; rfl
      have h3 := (r'.isBaseChangeMap (T.p 1)).1 h1
      exact (Pullback.trans_of_eq_id h2 _ y).symm.trans (h3.trans (Pullback.trans_of_eq_id h2 _ y'))⟩
    essSurj := ⟨fun F ↦ by
      obtain ⟨D, ⟨r⟩⟩ := T.exists_realization hS F
      exact ⟨D, H.nonempty_iso r⟩⟩ }

/-- The equivalence between modules with descent datum and crystals. -/
noncomputable def equivalence : DescentContext.Datum (T.ring 𝒪).context ≌ Crystal 𝒪 :=
  have := T.isEquivalence_toCrystal (𝒪 := 𝒪) hS
  (T.points 𝒪 hS).toCrystal.asEquivalence

end SelfCoproducts

end TauCeti
