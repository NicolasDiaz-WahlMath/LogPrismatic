/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Sites.CechNerve

/-!
# Exact Čech complexes and limits

Let `F` be the limit of functors `Fₙ` such that the maps `F ⟶ Fₙ` are surjective. If the augmented Čech complexes of all `Fₙ` are exact, then that of
`F` is exact. This is the argument of `proofs.md`, 10.4 (b).

## Main results

* `exists_eq_of_filtration`: exactness for a map of filtered groups, if it holds up to every step of the filtration.
* `PushoutNerve.IsResolution.of_limit`: the limit of exact Čech complexes.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

/-- Let `P ⟶ L ⟶ M` be a complex of filtered groups, where `L` is complete and `M` is separated. If the sequence is exact at `L` up to every step
of the filtrations, and `z` is in the image of `L` up to every step, then `z` is in the image. -/
theorem exists_eq_of_filtration {P L M : Type*} [AddCommGroup P] [AddCommGroup L] [AddCommGroup M] {c : P →+ L} {a : L →+ M}
    (hac : ∀ v, a (c v) = 0) {U : ℕ → AddSubgroup L} {V : ℕ → AddSubgroup M} (hV : ∀ n, V (n + 1) ≤ V n)
    (ha : ∀ n x, x ∈ U n → a x ∈ V n) (hL : ∀ x : ℕ → L, (∀ n, x (n + 1) - x n ∈ U n) → ∃ y, ∀ n, y - x n ∈ U n)
    (hM : ∀ m : M, (∀ n, m ∈ V n) → m = 0) (h1 : ∀ n x, a x ∈ V n → ∃ v, x - c v ∈ U n) {z : M} (h2 : ∀ n, ∃ w, z - a w ∈ V n) :
    ∃ w, a w = z := by
  have step (n : ℕ) (w : {w // z - a w ∈ V n}) : ∃ w' : {w // z - a w ∈ V (n + 1)}, w'.1 - w.1 ∈ U n := by
    obtain ⟨w', hw'⟩ := h2 (n + 1)
    obtain ⟨v, hv⟩ := h1 n (w.1 - w') (by
      have := sub_mem (hV n hw') w.2
      rwa [sub_sub_sub_cancel_left, ← map_sub] at this)
    refine ⟨⟨w' + c v, by rwa [map_add, hac, add_zero]⟩, ?_⟩
    have := neg_mem hv
    rwa [show w' + c v - w.1 = -(w.1 - w' - c v) by abel]
  choose g hg using step
  let x (n : ℕ) : {w // z - a w ∈ V n} := Nat.rec ⟨(h2 0).choose, (h2 0).choose_spec⟩ g n
  obtain ⟨y, hy⟩ := hL (fun n ↦ (x n).1) fun n ↦ hg n (x n)
  refine ⟨y, (sub_eq_zero.mp (hM _ fun n ↦ ?_)).symm⟩
  have := sub_mem (x n).2 (ha n _ (hy n))
  rwa [map_sub, sub_sub, add_sub_cancel] at this

universe t v w

variable {𝒟 : Type w} [Category.{v} 𝒟] {X Y : 𝒟} {f : X ⟶ Y}

/-- **Exact Čech complexes and limits.** The functor `F` is the limit of the functors `G n`, with surjective maps. -/
theorem PushoutNerve.IsResolution.of_limit {T : PushoutNerve f} {F : 𝒟 ⥤ AddCommGrpCat.{t}} {G : ℕ → 𝒟 ⥤ AddCommGrpCat.{t}}
    (φ : ∀ n, F ⟶ G n) (hφ : ∀ n Z, Function.Surjective ((φ n).app Z)) (hφ' : ∀ n Z x, (φ (n + 1)).app Z x = 0 → (φ n).app Z x = 0)
    (sep : ∀ Z (x : F.obj Z), (∀ n, (φ n).app Z x = 0) → x = 0)
    (compl : ∀ Z (x : ℕ → F.obj Z), (∀ n, (φ n).app Z (x (n + 1)) = (φ n).app Z (x n)) → ∃ y, ∀ n, (φ n).app Z y = (φ n).app Z (x n))
    (h : ∀ n, T.IsResolution (G n)) : T.IsResolution F := by
  let U (n : ℕ) (Z : 𝒟) : AddSubgroup (F.obj Z) := ((φ n).app Z).hom.ker
  have hU (n : ℕ) {Z : 𝒟} (x : F.obj Z) : x ∈ U n Z ↔ (φ n).app Z x = 0 := Iff.rfl
  have hc (Z : 𝒟) (x : ℕ → F.obj Z) (hx : ∀ n, x (n + 1) - x n ∈ U n Z) : ∃ y, ∀ n, y - x n ∈ U n Z := by
    obtain ⟨y, hy⟩ := compl Z x fun n ↦ sub_eq_zero.mp ((map_sub _ _ _).symm.trans (hx n))
    exact ⟨y, fun n ↦ (map_sub _ _ _).trans (sub_eq_zero.mpr (hy n))⟩
  have nat (n : ℕ) {Z Z' : 𝒟} (a : Z ⟶ Z') (x : F.obj Z) : (φ n).app Z' (F.map a x) = (G n).map a ((φ n).app Z x) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, (φ n).naturality]
  have hd (n : ℕ) {m : ℕ} (x : F.obj (T.obj m)) : (φ n).app _ (CechNerve.d T F m x) = CechNerve.d T (G n) m ((φ n).app _ x) :=
    (CechNerve.d_naturality T (φ n) x).symm
  -- exactness up to the steps of the filtration
  have e0 (n : ℕ) (x : F.obj X) (hx : F.map (T.base 0) x ∈ U n _) : x ∈ U n _ := (h n).injective _ ((nat n _ _).symm.trans hx)
  have e1 (n : ℕ) (x : F.obj (T.obj 0)) (hx : CechNerve.d T F 0 x ∈ U n _) : ∃ y, x - F.map (T.base 0) y ∈ U n _ := by
    obtain ⟨y, hy⟩ := (h n).exact_zero _ ((hd n x).symm.trans hx)
    obtain ⟨y, rfl⟩ := hφ n _ y
    exact ⟨y, by rw [hU, map_sub, nat, hy, sub_self]⟩
  have e2 (n m : ℕ) (x : F.obj (T.obj (m + 1))) (hx : CechNerve.d T F (m + 1) x ∈ U n _) : ∃ y, x - CechNerve.d T F m y ∈ U n _ := by
    obtain ⟨y, hy⟩ := (h n).exact_succ m _ ((hd n x).symm.trans hx)
    obtain ⟨y, rfl⟩ := hφ n _ y
    exact ⟨y, by rw [hU, map_sub, hd, hy, sub_self]⟩
  have hd' (n m : ℕ) (x : F.obj (T.obj m)) (hx : x ∈ U n _) : CechNerve.d T F m x ∈ U n _ := by
    rw [hU] at hx ⊢
    rw [hd, hx, map_zero]
  refine ⟨fun x hx ↦ sep _ x fun n ↦ e0 n x (by rw [hx]; exact zero_mem _), fun z hz ↦ ?_, fun m z hz ↦ ?_⟩
  · exact exists_eq_of_filtration (P := F.obj X) (c := 0) (U := fun n ↦ U n _) (V := fun n ↦ U n _) (a := (F.map (T.base 0)).hom) (fun _ ↦ map_zero _) (fun n x hx ↦ hφ' n _ x hx)
      (fun n x hx ↦ by rw [hU] at hx ⊢; exact (nat n _ _).trans ((congrArg _ hx).trans (map_zero _))) (hc X) (sep _)
      (fun n x hx ↦ ⟨0, by rw [map_zero, sub_zero]; exact e0 n x hx⟩) fun n ↦ e1 n z (by rw [hz]; exact zero_mem _)
  · cases m with
    | zero =>
      exact exists_eq_of_filtration (U := fun n ↦ U n _) (V := fun n ↦ U n _) (c := (F.map (T.base 0)).hom) (T.d_base F) (fun n x hx ↦ hφ' n _ x hx)
        (fun n ↦ hd' n 0) (hc _) (sep _) (fun n x ↦ e1 n x) fun n ↦ e2 n 0 z (by rw [hz]; exact zero_mem _)
    | succ m =>
      exact exists_eq_of_filtration (U := fun n ↦ U n _) (V := fun n ↦ U n _) (CechNerve.d_d T F) (fun n x hx ↦ hφ' n _ x hx)
        (fun n ↦ hd' n (m + 1)) (hc _) (sep _) (fun n x ↦ e2 n m x) fun n ↦ e2 n (m + 1) z (by rw [hz]; exact zero_mem _)

end TauCeti
