/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Sites.CechNerve
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Existence and base change of Čech nerves

Let `K` be a class of maps that is closed under composition and has pushouts along all maps, which are again in `K`. Then the pushouts `Y ^ (n)` of
`n + 1` copies of `Y` over `X` exist for `f : X ⟶ Y` in `K`, and the maps `X ⟶ Y ^ (n)` are in `K`. The pushout of `Y ^ (n)` along a map `X ⟶ X'` is
the corresponding object for the pushout of `f`.

## Main definitions

* `PushoutNerve.ofIsPushout`: the base change of a Čech nerve.

## Main results

* `PushoutNerve.exists_baseChange`: the base change, with the maps to it.
* `PushoutNerve.exists_of_isPushout`: existence.
-/

@[expose] public section

open CategoryTheory Limits

namespace TauCeti

universe v w

variable {𝒟 : Type w} [Category.{v} 𝒟]

namespace PushoutNerve

variable {X Y : 𝒟} {f : X ⟶ Y}

/-- **Čech nerves of covers exist.** -/
theorem exists_of_isPushout {K : MorphismProperty 𝒟} [K.IsStableUnderComposition]
    (hK : ∀ {X Y X' : 𝒟} (f : X ⟶ Y) (g : X ⟶ X'), K f → ∃ (B : 𝒟) (h : Y ⟶ B) (i : X' ⟶ B), IsPushout f g h i ∧ K i) (hf : K f) :
    ∃ T : PushoutNerve f, ∀ n, K (T.base n) := by
  have h (n : ℕ) : ∃ (C : 𝒟) (q : Fin (n + 1) → (Y ⟶ C)), (∀ i j, f ≫ q i = f ≫ q j) ∧ K (f ≫ q 0) ∧
      ∀ {Z : 𝒟} (a : Fin (n + 1) → (Y ⟶ Z)), (∀ i j, f ≫ a i = f ≫ a j) → ∃! b : C ⟶ Z, ∀ i, q i ≫ b = a i := by
    induction n with
    | zero =>
      refine ⟨Y, fun _ ↦ 𝟙 Y, fun _ _ ↦ rfl, by rwa [Category.comp_id], fun {Z} a _ ↦ ⟨a 0, fun i ↦ ?_, fun b hb ↦ ?_⟩⟩
      · rw [Fin.fin_one_eq_zero i, Category.id_comp]
      · rw [← hb 0, Category.id_comp]
    | succ n ih =>
      obtain ⟨C, q, hq, hC, H⟩ := ih
      obtain ⟨C', h, i, sq, hi⟩ := hK f (f ≫ q 0) hf
      have hq' (k : Fin (n + 1 + 1)) : f ≫ Fin.cons (α := fun _ ↦ Y ⟶ C') h (fun k ↦ q k ≫ i) k = f ≫ h := by
        induction k using Fin.cases with
        | zero => rw [Fin.cons_zero]
        | succ k => rw [Fin.cons_succ, sq.w, ← Category.assoc, hq k 0]
      refine ⟨C', Fin.cons h fun k ↦ q k ≫ i, fun k l ↦ by rw [hq', hq'], ?_, fun {Z} a ha ↦ ?_⟩
      · rw [Fin.cons_zero, sq.w]
        exact K.comp_mem _ _ hC hi
      · obtain ⟨b, hb, hu⟩ := H (fun k ↦ a k.succ) fun _ _ ↦ ha _ _
        refine ⟨sq.desc (a 0) b (by rw [Category.assoc, hb]; exact ha _ _), fun k ↦ ?_, fun c hc ↦ sq.hom_ext ?_ ?_⟩
        · induction k using Fin.cases with
          | zero => rw [Fin.cons_zero, sq.inl_desc]
          | succ k => rw [Fin.cons_succ, Category.assoc, sq.inr_desc, hb]
        · rw [sq.inl_desc, ← hc 0, Fin.cons_zero]
        · rw [sq.inr_desc]
          exact hu _ fun k ↦ by rw [← Category.assoc, ← hc k.succ, Fin.cons_succ]
  choose C q hq hC H using h
  exact ⟨⟨C, q, hq, H _⟩, hC⟩

variable (T : PushoutNerve f) {X' Y' : 𝒟} {g : X ⟶ X'} {t : Y ⟶ Y'} {f' : X' ⟶ Y'} (sq : IsPushout f g t f')
  {obj : ℕ → 𝒟} {h : ∀ n, T.obj n ⟶ obj n} {b : ∀ n, X' ⟶ obj n} (sq' : ∀ n, IsPushout (T.base n) g (h n) (b n))

/-- **The base change of a Čech nerve** along `g : X ⟶ X'`. -/
noncomputable def ofIsPushout : PushoutNerve f' where
  obj := obj
  ι n k := sq.desc (T.ι n k ≫ h n) (b n) (by rw [T.comp_ι_assoc, (sq' n).w])
  rel n i j := by rw [sq.inr_desc, sq.inr_desc]
  existsUnique {n Z} a ha := by
    have h1 (i j : Fin (n + 1)) : f ≫ t ≫ a i = f ≫ t ≫ a j := by rw [sq.w_assoc, sq.w_assoc, ha i j]
    refine ⟨(sq' n).desc (CechNerve.desc T (fun k ↦ t ≫ a k) h1) (f' ≫ a 0) (by
      rw [← T.comp_ι 0, Category.assoc, CechNerve.ι_desc, sq.w_assoc]), fun k ↦ sq.hom_ext ?_ ?_, fun c hc ↦ (sq' n).hom_ext ?_ ?_⟩
    · rw [sq.inl_desc_assoc, Category.assoc, (sq' n).inl_desc, CechNerve.ι_desc]
    · rw [sq.inr_desc_assoc, (sq' n).inr_desc, ha k 0]
    · rw [(sq' n).inl_desc]
      refine T.hom_ext fun k ↦ ?_
      rw [CechNerve.ι_desc, ← hc k, sq.inl_desc_assoc, Category.assoc]
    · rw [(sq' n).inr_desc, ← hc 0, sq.inr_desc_assoc]

omit sq' in
/-- The compatibility with the maps that leave out an index. -/
theorem comp_δ {T' : PushoutNerve f'} {h : ∀ n, T.obj n ⟶ T'.obj n} (hh : ∀ n k, T.ι n k ≫ h n = t ≫ T'.ι n k) {n : ℕ} (i : Fin (n + 2)) :
    CechNerve.δ T i ≫ h (n + 1) = h n ≫ CechNerve.δ T' i := T.hom_ext fun k ↦ by
  rw [CechNerve.ι_δ_assoc, hh, ← Category.assoc, hh, Category.assoc, CechNerve.ι_δ]

/-- **The base change of a Čech nerve**, with a property `Q` of the pushout squares. -/
theorem exists_baseChange {Q : ∀ (n : ℕ) {B : 𝒟}, (T.obj n ⟶ B) → (X' ⟶ B) → Prop} (g : X ⟶ X')
    (sq : IsPushout f g t f') (H : ∀ n, ∃ (B : 𝒟) (h : T.obj n ⟶ B) (i : X' ⟶ B), IsPushout (T.base n) g h i ∧ Q n h i) :
    ∃ (T' : PushoutNerve f') (h : ∀ n, T.obj n ⟶ T'.obj n), (∀ n, IsPushout (T.base n) g (h n) (T'.base n)) ∧ (∀ n, Q n (h n) (T'.base n)) ∧
      ∀ {n} (i : Fin (n + 2)), CechNerve.δ T i ≫ h (n + 1) = h n ≫ CechNerve.δ T' i := by
  choose obj h b sq' hQ using H
  have h1 (n : ℕ) : (T.ofIsPushout sq sq').base n = b n := sq.inr_desc _ _ _
  exact ⟨T.ofIsPushout sq sq', h, fun n ↦ h1 n ▸ sq' n, fun n ↦ h1 n ▸ hQ n, fun i ↦ T.comp_δ (T' := T.ofIsPushout sq sq') (h := h)
    (t := t) (fun n k ↦ (sq.inl_desc _ _ _).symm) i⟩

end PushoutNerve

end TauCeti
