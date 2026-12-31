/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import TauCeti.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.Flat.AdicComplete
import TauCeti.RingTheory.Flat.Extensions

/-!
# The kernel of a surjection onto an adically flat module

Let `K` be a finitely generated ideal of `A` and `π : F → M` a surjection of `K`-adically complete modules. If `M / K ^ n M`
is flat over `A / K ^ n` for every `n`, then the kernel of `π` is again complete, it has the `K`-adic topology of `F`, and if
`F / K ^ n F` is flat as well, so is the reduction of the kernel. This is used in step 3 of the proof of `proofs.md`, 5.1.

## Main results

* `TauCeti.ker_inf_pow_smul_top_le`: `ker π ∩ K ^ n F ⊆ K ^ n (ker π)`.
* `TauCeti.isAdicComplete_ker`: the kernel is complete.
* `TauCeti.flat_quotient_ker`: its reductions are flat.

## Tau Ceti

Roadmap DerivedModuleAlgebra, §1.11, which plans the general theorem. When it is available, this file is no longer needed.
-/

public section

universe u v w

open Module

namespace TauCeti

variable {A : Type u} [CommRing A] {F : Type v} [AddCommGroup F] [Module A F] {M : Type w} [AddCommGroup M] [Module A M]
  {π : F →ₗ[A] M}

private theorem exists_eq_sum_smul {J : Ideal A} {x : F} (hx : x ∈ J • (⊤ : Submodule A F)) :
    ∃ (ι : Type v) (_ : Fintype ι) (f : ι → A) (y : ι → F), (∀ i, f i ∈ J) ∧ x = ∑ i, f i • y i := by
  have h : x ∈ J • Submodule.span A (Set.range (id : F → F)) := by simpa using hx
  obtain ⟨a, ha, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).mp h
  exact ⟨a.support, inferInstance, fun i ↦ a i, fun i ↦ i, fun i ↦ ha i, (Finset.sum_coe_sort a.support _).symm⟩

private theorem exists_eq_sum_smul_of_fin {r : ℕ} (g : Fin r → A) {N : Submodule A F} {x : F}
    (hx : x ∈ Submodule.span A (Set.range g) • N) : ∃ y : Fin r → F, (∀ i, y i ∈ N) ∧ x = ∑ i, g i • y i := by
  induction hx using Submodule.smul_induction_on' with
  | smul a ha n hn =>
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp ha
    exact ⟨fun i ↦ c i • n, fun i ↦ N.smul_mem _ hn, by simp [Finset.sum_smul, smul_smul, mul_comm]⟩
  | add x _ x' _ hx hx' =>
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hx'
    exact ⟨y + y', fun i ↦ N.add_mem (hy i) (hy' i), by simp [Finset.sum_add_distrib, smul_add]⟩

/-- If `M / J' M` is flat over `A / J'`, then `ker π ∩ J F` lies in `J (ker π) + J' F`. -/
theorem ker_inf_smul_top_le_sup (hπ : Function.Surjective π) (J J' : Ideal A)
    [Flat (A ⧸ J') (M ⧸ J' • (⊤ : Submodule A M))] :
    LinearMap.ker π ⊓ J • ⊤ ≤ J • LinearMap.ker π ⊔ J' • ⊤ := by
  rintro x ⟨hx, hxJ⟩
  obtain ⟨ι, _, f, y, hf, rfl⟩ := exists_eq_sum_smul hxJ
  obtain ⟨k, a, Y, h1, h2⟩ := Flat.exists_sub_sum_smul_mem_of_sum_smul_mem (J := J') (κ := Unit) (fun _ ↦ f)
    (fun i ↦ π (y i)) fun _ ↦ by
      have h : ∑ i, f i • π (y i) = 0 := by simpa using LinearMap.mem_ker.mp hx
      rw [h]
      exact zero_mem _
  choose z hz using fun t ↦ hπ (Y t)
  have h3 (i : ι) : ∃ w ∈ J' • (⊤ : Submodule A F), π w = π (y i - ∑ t, a i t • z t) := by
    have h : π (y i - ∑ t, a i t • z t) ∈ (J' • (⊤ : Submodule A F)).map π := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hπ]
      simpa [hz] using h1 i
    exact h
  choose w hw hw' using h3
  have h4 : ∑ i, f i • y i =
      ∑ i, f i • (y i - ∑ t, a i t • z t - w i) + (∑ i, f i • w i + ∑ t, (∑ i, f i * a i t) • z t) := by
    have h5 : ∑ t, (∑ i, f i * a i t) • z t = ∑ i, f i • ∑ t, a i t • z t := by
      simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    rw [h5]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [h4]
  refine Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hf i) ?_)
    (add_mem (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hw i))
      (Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem_smul (h2 () t) trivial))
  rw [LinearMap.mem_ker, map_sub, hw', sub_self]

section Complete

variable {K : Ideal A} (hK : K.FG) (hπ : Function.Surjective π)
  [∀ n, Flat (A ⧸ K ^ n) (M ⧸ K ^ n • (⊤ : Submodule A M))]

omit [∀ n, Flat (A ⧸ K ^ n) (M ⧸ K ^ n • (⊤ : Submodule A M))] in
/-- The limit of a sequence in the kernel of `π` lies in the kernel. -/
private theorem mem_ker_of_forall [IsHausdorff K M] {f : ℕ → F} (hf : ∀ n, f n ∈ LinearMap.ker π) {L : F}
    (hL : ∀ n, f n - L ∈ K ^ n • (⊤ : Submodule A F)) : L ∈ LinearMap.ker π := by
  refine IsHausdorff.haus' (I := K) _ fun n ↦ SModEq.zero.mpr ?_
  have h := Submodule.smul_top_le_comap_smul_top _ π (hL n)
  rw [Submodule.mem_comap, map_sub, LinearMap.mem_ker.mp (hf n), zero_sub, neg_mem_iff] at h
  exact h

include hK hπ

/-- **The kernel of a surjection onto an adically flat module has the induced topology.** -/
theorem ker_inf_pow_smul_top_le [IsAdicComplete K F] [IsHausdorff K M] (n : ℕ) :
    LinearMap.ker π ⊓ K ^ n • ⊤ ≤ K ^ n • LinearMap.ker π := by
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (hK.pow (n := n))
  -- One step: split off an element of `K ^ (n + i) (ker π)`.
  have hstep (i : ℕ) (x : F) (hx : x ∈ LinearMap.ker π ⊓ K ^ (n + i) • ⊤) : ∃ y : Fin r → F,
      (∀ s, y s ∈ K ^ i • LinearMap.ker π) ∧ x - ∑ s, g s • y s ∈ LinearMap.ker π ⊓ K ^ (n + (i + 1)) • ⊤ := by
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (ker_inf_smul_top_le_sup hπ _ (K ^ (n + (i + 1))) hx)
    have hu' := hu
    rw [pow_add, ← smul_eq_mul, Submodule.smul_assoc, ← hg] at hu'
    obtain ⟨y, hy, rfl⟩ := exists_eq_sum_smul_of_fin g hu'
    refine ⟨y, hy, ?_⟩
    rw [add_sub_cancel_left]
    exact ⟨by simpa using sub_mem hx.1 (Submodule.smul_le_right hu), hw⟩
  intro x hx
  choose! y hy hxy using hstep
  let R : ℕ → F := fun i ↦ Nat.rec x (fun i x ↦ x - ∑ s, g s • y i x s) i
  have hR (i : ℕ) : R i ∈ LinearMap.ker π ⊓ K ^ (n + i) • ⊤ := by
    induction i with
    | zero => exact hx
    | succ i ih => exact hxy i _ ih
  let S (s : Fin r) (k : ℕ) : F := ∑ i ∈ Finset.range k, y i (R i) s
  have hS (s : Fin r) (k : ℕ) : S s k ∈ LinearMap.ker π :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_le_right (hy i _ (hR i) s)
  have hRS (k : ℕ) : x = R k + ∑ s, g s • S s k := by
    induction k with
    | zero => simp [R, S]
    | succ k ih =>
      have h1 : R (k + 1) = R k - ∑ s, g s • y k (R k) s := rfl
      have h2 (s : Fin r) : S s (k + 1) = S s k + y k (R k) s := Finset.sum_range_succ _ _
      simp_rw [h1, h2, smul_add, Finset.sum_add_distrib]
      rw [ih]
      abel_nf
  have hlim (s : Fin r) := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem (I := K) (u := S s) fun k ↦ by
    rw [show S s (k + 1) - S s k = y k (R k) s from by simp [S, Finset.sum_range_succ]]
    exact Submodule.smul_mono le_rfl le_top (hy k _ (hR k) s)
  choose L hL using hlim
  have hx' : x = ∑ s, g s • L s := by
    rw [← sub_eq_zero]
    refine IsHausdorff.haus' (I := K) _ fun k ↦ SModEq.zero.mpr ?_
    have h : x - ∑ s, g s • L s = R k + ∑ s, g s • (S s k - L s) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      rw [← add_sub_assoc, ← hRS]
    rw [h]
    exact add_mem (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_left k n)) (hR k).2)
      (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (hL s k))
  rw [hx']
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem_smul (hg ▸ Submodule.subset_span (Set.mem_range_self s))
    (mem_ker_of_forall (hS s) (hL s))

theorem mem_pow_smul_top_ker_iff [IsAdicComplete K F] [IsHausdorff K M] {n : ℕ} {x : LinearMap.ker π} :
    x ∈ K ^ n • (⊤ : Submodule A (LinearMap.ker π)) ↔ (x : F) ∈ K ^ n • (⊤ : Submodule A F) := by
  refine ⟨fun h ↦ Submodule.smul_top_le_comap_smul_top _ (LinearMap.ker π).subtype h, fun h ↦ ?_⟩
  have h1 := ker_inf_pow_smul_top_le hK hπ n ⟨x.2, h⟩
  have h2 : (x : F) ∈ (K ^ n • (⊤ : Submodule A (LinearMap.ker π))).map (LinearMap.ker π).subtype := by
    rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
  obtain ⟨x', hx', h⟩ := h2
  rwa [← Subtype.ext h]

/-- **The kernel is complete.** -/
theorem isAdicComplete_ker [IsAdicComplete K F] [IsHausdorff K M] : IsAdicComplete K (LinearMap.ker π) where
  haus' x hx := Subtype.ext <| IsHausdorff.haus' (I := K) _ fun n ↦ SModEq.zero.mpr
    ((mem_pow_smul_top_ker_iff hK hπ).mp (SModEq.zero.mp (hx n)))
  prec' f hf := by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := K) (fun n ↦ (f n : F)) fun {m n} h ↦
      SModEq.sub_mem.mpr ((mem_pow_smul_top_ker_iff hK hπ).mp (SModEq.sub_mem.mp (hf h)))
    refine ⟨⟨L, mem_ker_of_forall (K := K) (fun n ↦ (f n).2) fun n ↦ SModEq.sub_mem.mp (hL n)⟩, fun n ↦
      SModEq.sub_mem.mpr ((mem_pow_smul_top_ker_iff hK hπ).mpr (SModEq.sub_mem.mp (hL n)))⟩

/-- **The reductions of the kernel are flat** if those of `F` are. -/
theorem flat_quotient_ker [IsAdicComplete K F] [IsHausdorff K M] (n : ℕ)
    [Flat (A ⧸ K ^ n) (F ⧸ K ^ n • (⊤ : Submodule A F))] :
    Flat (A ⧸ K ^ n) (LinearMap.ker π ⧸ K ^ n • (⊤ : Submodule A (LinearMap.ker π))) := by
  let i := (K ^ n • (⊤ : Submodule A (LinearMap.ker π))).mapQ (K ^ n • (⊤ : Submodule A F)) (LinearMap.ker π).subtype
    (Submodule.smul_top_le_comap_smul_top _ _)
  let q := (K ^ n • (⊤ : Submodule A F)).mapQ (K ^ n • (⊤ : Submodule A M)) π (Submodule.smul_top_le_comap_smul_top _ _)
  have hsurj : Function.Surjective (algebraMap A (A ⧸ K ^ n)) := Ideal.Quotient.mk_surjective
  have hex : Function.Exact (i.extendScalarsOfSurjective hsurj) (q.extendScalarsOfSurjective hsurj) := by
    intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h1 : π x ∈ (K ^ n • (⊤ : Submodule A F)).map π := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hπ]
        exact (Submodule.Quotient.mk_eq_zero _).mp h
      obtain ⟨y, hy, hyx⟩ := h1
      refine ⟨Submodule.Quotient.mk ⟨x - y, by rw [LinearMap.mem_ker, map_sub, hyx, sub_self]⟩, ?_⟩
      refine (Submodule.Quotient.eq _).mpr ?_
      change x - y - x ∈ _
      rw [sub_sub_cancel_left]
      exact neg_mem hy
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← hy]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      change π y ∈ _
      rw [LinearMap.mem_ker.mp y.2]
      exact zero_mem _
  refine hex.flat_left_of_injective_of_surjective ?_ ?_
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((mem_pow_smul_top_ker_iff hK hπ).mpr ((Submodule.Quotient.mk_eq_zero _).mp hx))
  · intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := hπ x
    exact ⟨Submodule.Quotient.mk y, rfl⟩

end Complete

end TauCeti
