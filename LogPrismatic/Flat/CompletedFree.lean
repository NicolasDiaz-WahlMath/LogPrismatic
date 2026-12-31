/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Flat.TorVanishing
public import Mathlib.RingTheory.AdicCompletion.Functoriality
import TauCeti.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# `Tor` of completed free modules

Let `K = (x) + I` be an ideal of `A`, where `I` is invertible and for every `n` some power of `x` kills the `x`-power torsion
of `A / I ^ n`. Let `A` be `K`-adically complete and let `F̂` be the completion of a free module. If `K` kills `N`, then
`Tor_i(F̂, N) = 0` for `i > 0`. This is step 2 in the proof of `proofs.md`, 5.1.

The completion of the free module on `X` is the module of families `y : X → A` such that for every `n` almost all `y j` lie in
`K ^ n`. It contains the free module `F` of families with finite support, and between the two lies the module `F'` of families
such that for every `n` almost all `y j` lie in `I ^ n`. The criterion of `LogPrismatic.Flat.TorVanishing` applies to `F̂ / F'`,
where multiplication by `x` is bijective, and to `F' / F`, where `I` acts as an invertible ideal should.

## Main definitions

* `TauCeti.nullFamilies L X`: the families `y : X → A` with almost all `y j` in `L n`, for every `n`.

## Main results

* `TauCeti.adicCompletionFinsuppEquiv`: the completion of a free module as a module of families.
* `TauCeti.isZero_Tor_succ_adicCompletion_finsupp`: the vanishing of `Tor`.

## Tau Ceti

Roadmap DerivedModuleAlgebra, §1.11, which plans the general theorem. When it is available, this file is no longer needed.
-/

public section

universe u v

open CategoryTheory Limits

namespace TauCeti

section NullFamilies

variable {A : Type u} [CommRing A]

/-- The families `y : X → A` such that for every `n` all but finitely many `y j` lie in `L n`. -/
@[expose] def nullFamilies (L : ℕ → Ideal A) (X : Type v) : Submodule A (X → A) where
  carrier := {y | ∀ n, {j | y j ∉ L n}.Finite}
  add_mem' {y z} hy hz n := ((hy n).union (hz n)).subset fun j hj ↦ by
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hj ((L n).add_mem (not_not.mp h.1) (not_not.mp h.2))
  zero_mem' n := by simp
  smul_mem' a y hy n := (hy n).subset fun j hj h ↦ hj ((L n).mul_mem_left a h)

variable {L L' : ℕ → Ideal A} {X : Type v}

theorem mem_nullFamilies {y : X → A} : y ∈ nullFamilies L X ↔ ∀ n, {j | y j ∉ L n}.Finite := Iff.rfl

theorem nullFamilies_mono (h : ∀ n, L n ≤ L' n) : nullFamilies L X ≤ nullFamilies L' X :=
  fun _ hy n ↦ (hy n).subset fun _ hj h' ↦ hj (h n h')

theorem mem_nullFamilies_bot {y : X → A} : y ∈ nullFamilies (fun _ ↦ (⊥ : Ideal A)) X ↔ {j | y j ≠ 0}.Finite :=
  ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- A family in `nullFamilies L X` lies in `L (ν j)` at `j`, for a function `ν` that tends to infinity where the family is
not zero. -/
theorem exists_forall_mem_of_mem_nullFamilies (hL : Antitone L) (h0 : L 0 = ⊤) (hinf : ⨅ n, L n = ⊥) {y : X → A}
    (hy : y ∈ nullFamilies L X) : ∃ ν : X → ℕ, (∀ j, y j ∈ L (ν j)) ∧ ∀ n, {j | y j ≠ 0 ∧ ν j < n}.Finite := by
  classical
  have h1 (j : X) (hj : y j ≠ 0) : ∃ n, y j ∉ L (n + 1) := by
    by_contra! h
    refine hj ((Submodule.eq_bot_iff _).mp hinf _ ((Submodule.mem_iInf _).mpr fun n ↦ ?_))
    cases n with
    | zero => rw [h0]; trivial
    | succ n => exact h n
  refine ⟨fun j ↦ if hj : y j ≠ 0 then Nat.find (h1 j hj) else 0, fun j ↦ ?_, fun n ↦ (hy n).subset ?_⟩
  · dsimp only
    split_ifs with hj
    · cases h : Nat.find (h1 j hj) with
      | zero => rw [h0]; trivial
      | succ n => exact not_not.mp (Nat.find_min (h1 j hj) (m := n) (by omega))
    · rw [h0]; trivial
  · rintro j ⟨hj, hn⟩ h
    replace hn : Nat.find (h1 j hj) < n := by simpa only [dite_eq_left hj] using hn
    exact Nat.find_spec (h1 j hj) (hL hn h)

end NullFamilies

section Completion

variable {A : Type u} [CommRing A] (K : Ideal A) (X : Type v)

theorem Finsupp.mem_smul_top_iff {J : Ideal A} {f : X →₀ A} : f ∈ J • (⊤ : Submodule A (X →₀ A)) ↔ ∀ j, f j ∈ J :=
  (Finsupp.basisSingleOne (R := A) (ι := X)).mem_smul_top_iff

variable [IsAdicComplete K A]

/-- The coordinates of an element of the completion of the free module on `X`. -/
private noncomputable def coords : AdicCompletion K (X →₀ A) →ₗ[A] X → A :=
  LinearMap.pi fun j ↦ (AdicCompletion.ofLinearEquiv K A).symm.toLinearMap ∘ₗ
    (AdicCompletion.map K (FunLike.evalLinearMap A (X →₀ A) j)).restrictScalars A

variable {K X}

private theorem coords_sub_mem {z : AdicCompletion K (X →₀ A)} {n : ℕ} {f : X →₀ A}
    (h : z.val n = Submodule.Quotient.mk f) (j : X) : coords K X z j - f j ∈ K ^ n := by
  have h1 : AdicCompletion.of K A (coords K X z j) = AdicCompletion.map K (FunLike.evalLinearMap A (X →₀ A) j) z :=
    (AdicCompletion.ofLinearEquiv K A).apply_symm_apply _
  have h2 := congrArg (fun w ↦ w.val n) h1
  simp only [AdicCompletion.map_val_apply, h] at h2
  have h3 := (Submodule.Quotient.eq _).mp h2
  rwa [smul_eq_mul, Ideal.mul_top] at h3

variable (K X) in
/-- **The completion of a free module** is the module of families `y` such that for every `n` almost all `y j` lie in
`K ^ n`. -/
noncomputable def adicCompletionFinsuppEquiv : AdicCompletion K (X →₀ A) ≃ₗ[A] nullFamilies (fun n ↦ K ^ n) X := by
  refine LinearEquiv.ofBijective ((coords K X).codRestrict _ fun (z : AdicCompletion K (X →₀ A)) n ↦ ?_) ⟨?_, ?_⟩
  · obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (z.val n)
    refine f.support.finite_toSet.subset fun j hj ↦ ?_
    by_contra h
    have h1 := coords_sub_mem hf.symm j
    rw [Finsupp.notMem_support_iff.mp h, sub_zero] at h1
    exact hj h1
  · refine (injective_iff_map_eq_zero _).mpr fun (z : AdicCompletion K (X →₀ A)) hz ↦ ?_
    replace hz : coords K X z = 0 := congrArg Subtype.val hz
    ext n
    obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (z.val n)
    rw [← hf, AdicCompletion.val_zero_apply, Submodule.Quotient.mk_eq_zero, Finsupp.mem_smul_top_iff]
    intro j
    have h1 := coords_sub_mem hf.symm j
    rw [hz, Pi.zero_apply, zero_sub, neg_mem_iff] at h1
    exact h1
  · classical
    rintro ⟨y, hy⟩
    let f (n : ℕ) : X →₀ A := Finsupp.onFinset (hy n).toFinset (fun j ↦ if y j ∈ K ^ n then 0 else y j) fun j hj ↦ by
      rw [Set.Finite.mem_toFinset]
      exact fun h ↦ hj (ite_eq_left h)
    have hf (n : ℕ) (j : X) : y j - f n j ∈ K ^ n := by
      change y j - (if y j ∈ K ^ n then 0 else y j) ∈ _
      split_ifs with h
      · rwa [sub_zero]
      · rw [sub_self]; exact zero_mem _
    let z : AdicCompletion K (X →₀ A) := ⟨fun n ↦ Submodule.Quotient.mk (f n), fun {m n} hmn ↦ by
      refine (Submodule.Quotient.eq _).mpr ((Finsupp.mem_smul_top_iff X).mpr fun j ↦ ?_)
      have h := sub_mem (hf m j) (Ideal.pow_le_pow_right hmn (hf n j))
      rwa [sub_sub_sub_cancel_left] at h⟩
    refine ⟨z, Subtype.ext (funext fun j ↦ ?_)⟩
    change coords K X z j = y j
    rw [IsHausdorff.eq_iff_smodEq (I := K)]
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have h := sub_mem (coords_sub_mem (z := z) (n := n) rfl j) (hf n j)
    rwa [sub_sub_sub_cancel_right] at h

end Completion

section Tor

variable {A : Type u} [CommRing A] {K : Ideal A} {W : Type u} [AddCommGroup W] [Module A W]

/-- If the criterion for the vanishing of `Tor` applies to `H / G`, then the higher `Tor` of `H` vanishes with that of `G`. -/
private theorem isZero_Tor_of_quotient {G H : Submodule A W} (hGH : G ≤ H)
    (h : (1 : Module.End A (H ⧸ G.submoduleOf H)) ∈ K • (⊤ : Submodule A (Module.End A (H ⧸ G.submoduleOf H))))
    {N : ModuleCat.{u} A} (hN : Module.IsTorsionBySet A N K) {n : ℕ}
    (hG : IsZero (((Tor (ModuleCat.{u} A) n).obj (ModuleCat.of A G)).obj N)) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj (ModuleCat.of A H)).obj N) := by
  have hex : Function.Exact (Submodule.inclusion hGH) (G.submoduleOf H).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_inclusion]
    rfl
  exact (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero _ _ hex.linearMap_comp_eq_zero) hex (Submodule.inclusion_injective hGH)
    (Submodule.mkQ_surjective _)).isZero_Tor_X₂ N hG (isZero_Tor_of_one_mem_smul h hN n)

variable (X : Type u) {x : A} {I : Ideal A}

/-- Multiplication by `x` is bijective on `F̂ / F'`. -/
private theorem criterion_left (hc : ∀ n, ∃ c, ∀ m a, x ^ m * a ∈ I ^ n → x ^ c * a ∈ I ^ n)
    (hK : IsHausdorff (Ideal.span {x} ⊔ I) A) :
    let G := nullFamilies (fun n ↦ I ^ n) X
    let H := nullFamilies (fun n ↦ (Ideal.span {x} ⊔ I) ^ n) X
    (1 : Module.End A (H ⧸ G.submoduleOf H)) ∈
      (Ideal.span {x} ⊔ I) • (⊤ : Submodule A (Module.End A (H ⧸ G.submoduleOf H))) := by
  intro G H
  have hpow (n : ℕ) {a : A} (ha : a ∈ (Ideal.span {x} ⊔ I) ^ (n + n)) : ∃ b, ∃ i ∈ I ^ n, a = x ^ n * b + i := by
    obtain ⟨b, hb, i, hi, rfl⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow ha)
    rw [Ideal.span_singleton_pow] at hb
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hb
    exact ⟨s, i, hi, rfl⟩
  refine one_mem_smul_of_bijective (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)) ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero (LinearMap.lsmul A _ x)).mpr fun q ↦ ?_
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    intro h
    have h1 : x • y ∈ G := (Submodule.Quotient.mk_eq_zero (G.submoduleOf H)).mp (((G.submoduleOf H).mkQ.map_smul x _).trans h)
    refine (Submodule.Quotient.mk_eq_zero _).mpr fun n ↦ ?_
    obtain ⟨c, hc⟩ := hc n
    refine ((h1 n).union (hy (max n c + max n c))).subset fun j hj ↦ ?_
    by_contra h2
    rw [Set.mem_union, not_or] at h2
    obtain ⟨b, i, hi, hb⟩ := hpow _ (not_not.mp h2.2)
    have h3 : x * y j ∈ I ^ n := not_not.mp h2.1
    have hi' : i ∈ I ^ n := Ideal.pow_le_pow_right (le_max_left n c) hi
    refine hj ?_
    change y j ∈ I ^ n
    rw [hb] at h3 ⊢
    have h4 : x ^ c * b ∈ I ^ n := by
      refine hc (max n c + 1) b ?_
      have h5 := (I ^ n).sub_mem h3 ((I ^ n).mul_mem_left x hi')
      convert h5 using 1
      ring
    refine (I ^ n).add_mem ?_ hi'
    rw [← Nat.sub_add_cancel (le_max_right n c), pow_add, mul_assoc]
    exact (I ^ n).mul_mem_left _ h4
  · intro q
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨ν, hν, hν'⟩ := exists_forall_mem_of_mem_nullFamilies (L := fun n ↦ (Ideal.span {x} ⊔ I) ^ (n + n)) (y := y)
      (fun m n h ↦ Ideal.pow_le_pow_right (by omega)) (by simp)
      (by
        refine eq_bot_iff.mpr fun a ha ↦ hK.haus' a fun n ↦ ?_
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
        exact Ideal.pow_le_pow_right (Nat.le_add_right n n) ((Submodule.mem_iInf _).mp ha n))
      (fun n ↦ hy (n + n))
    have h1 (j : X) : ∃ a b, y j = x * a + b ∧ (y j = 0 → a = 0 ∧ b = 0) ∧
        a ∈ (Ideal.span {x} ⊔ I) ^ (ν j - 1) ∧ b ∈ I ^ ν j := by
      by_cases hj : y j = 0
      · exact ⟨0, 0, by simp [hj], fun _ ↦ ⟨rfl, rfl⟩, zero_mem _, zero_mem _⟩
      cases h : ν j with
      | zero => exact ⟨0, y j, by simp, fun h ↦ absurd h hj, by simp, by simp⟩
      | succ n =>
        obtain ⟨b, i, hi, hb⟩ := hpow (n + 1) (h ▸ hν j)
        refine ⟨x ^ n * b, i, by rw [hb]; ring, fun h ↦ absurd h hj, ?_, hi⟩
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)) n)
    choose a b hab h0 ha hb using h1
    have haH : a ∈ H := fun n ↦ (hν' (n + 1)).subset fun j hj ↦
      ⟨fun h ↦ hj (by rw [(h0 j h).1]; exact zero_mem _), by
        by_contra! h
        exact hj (Ideal.pow_le_pow_right (by omega) (ha j))⟩
    have hbG : b ∈ G := fun n ↦ (hν' n).subset fun j hj ↦
      ⟨fun h ↦ hj (by rw [(h0 j h).2]; exact zero_mem _), by
        by_contra! h
        exact hj (Ideal.pow_le_pow_right h (hb j))⟩
    refine ⟨Submodule.Quotient.mk ⟨a, haH⟩, ?_⟩
    refine (Submodule.Quotient.eq (G.submoduleOf H)).mpr ?_
    change x • a - y ∈ G
    have h2 : x • a - y = -b := funext fun j ↦ by
      change x * a j - y j = - b j
      rw [hab j]
      ring
    rw [h2]
    exact neg_mem hbG


/-- An invertible ideal contains enough elements: an element killed by it is zero. -/
private theorem eq_zero_of_invertible {A : Type u} [CommRing A] {I : Ideal A} [Module.Invertible A I] {a : A}
    (h : ∀ b ∈ I, b * a = 0) : a = 0 := by
  have h1 (s : TensorProduct A (Module.Dual A I) I) : a * contractLeft A I s = 0 := by
    induction s with
    | tmul φ b =>
      have h2 : a • b = 0 := Subtype.ext ((mul_comm _ _).trans (h b b.2))
      rw [contractLeft_apply, ← smul_eq_mul, ← map_smul, h2, map_zero]
    | add s t hs ht => rw [map_add, mul_add, hs, ht, add_zero]
  obtain ⟨s, hs⟩ := (Module.Invertible.bijective (R := A) (M := I)).2 1
  simpa [hs] using h1 s

/-- The ideal `I` acts on `F' / F` as an invertible ideal should. -/
private theorem criterion_right [Module.Invertible A I] (hI : I.FG) (hinf : ⨅ n, I ^ n = ⊥) :
    let G := nullFamilies (fun _ ↦ (⊥ : Ideal A)) X
    let H := nullFamilies (fun n ↦ I ^ n) X
    (1 : Module.End A (H ⧸ G.submoduleOf H)) ∈ I • (⊤ : Submodule A (Module.End A (H ⧸ G.submoduleOf H))) := by
  intro G H
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hgI (i : Fin r) : g i ∈ I := hg ▸ Submodule.subset_span (Set.mem_range_self i)
  refine one_mem_smul_of_invertible (eq_top_iff.mpr fun q _ ↦ ?_) fun q ↦ ?_
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨ν, hν, hν'⟩ := exists_forall_mem_of_mem_nullFamilies (fun m n h ↦ Ideal.pow_le_pow_right h) (by simp) hinf hy
    have h1 (j : X) : ∃ c : Fin r → A, (ν j ≠ 0 → y j = ∑ i, c i * g i) ∧ (y j = 0 → c = 0) ∧
        ∀ i, c i ∈ I ^ (ν j - 1) := by
      by_cases hj : y j = 0
      · exact ⟨0, by simp [hj], fun _ ↦ rfl, fun _ ↦ zero_mem _⟩
      cases h : ν j with
      | zero => exact ⟨0, by simp, fun h ↦ absurd h hj, fun _ ↦ by simp⟩
      | succ n =>
        have h2 : y j ∈ I ^ n • Submodule.span A (Set.range g) := by
          rw [hg, smul_eq_mul, ← pow_succ, ← h]
          exact hν j
        obtain ⟨c, hc, h3⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).mp h2
        refine ⟨c, fun _ ↦ ?_, fun h ↦ absurd h hj, hc⟩
        rw [← h3, Finsupp.sum_fintype _ _ (by simp)]
        rfl
    choose c hc h0 hcm using h1
    have hcH (i : Fin r) : (fun j ↦ c j i) ∈ H := fun n ↦ (hν' (n + 1)).subset fun j hj ↦
      ⟨fun h ↦ hj (by dsimp only; rw [h0 j h]; exact zero_mem _), by
        by_contra! h
        exact hj (Ideal.pow_le_pow_right (by omega) (hcm j i))⟩
    have h2 : Submodule.mkQ (G.submoduleOf H) ⟨y, hy⟩ =
        ∑ i, g i • Submodule.mkQ (G.submoduleOf H) ⟨fun j ↦ c j i, hcH i⟩ := by
      simp_rw [← map_smul]
      rw [← map_sum]
      refine (Submodule.Quotient.eq (G.submoduleOf H)).mpr ?_
      refine mem_nullFamilies_bot.mpr ((hν' 1).subset fun j hj ↦ ⟨fun h ↦ hj ?_, ?_⟩)
      · simp [h, h0 j h]
      · by_contra! h
        refine hj ?_
        simp [hc j (by omega), mul_comm]
    rw [h2]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hgI i) trivial
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    intro h
    have h1 (i : Fin r) : g i • y ∈ G :=
      (Submodule.Quotient.mk_eq_zero (G.submoduleOf H)).mp (((G.submoduleOf H).mkQ.map_smul (g i) _).trans (h _ (hgI i)))
    refine (Submodule.Quotient.mk_eq_zero _).mpr (mem_nullFamilies_bot.mpr
      ((Set.finite_iUnion fun i ↦ mem_nullFamilies_bot.mp (h1 i)).subset fun j hj ↦ ?_))
    by_contra h2
    simp only [Set.mem_iUnion, not_exists] at h2
    refine hj (eq_zero_of_invertible (I := I) fun b hb ↦ ?_)
    rw [← hg] at hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      exact not_not.mp (h2 i)
    | zero => simp
    | add b b' _ _ hb hb' => rw [add_mul, hb, hb', add_zero]
    | smul a b _ hb => rw [smul_mul_assoc, hb, smul_zero]

/-- **`Tor` of the completion of a free module.** Let `K = (x) + I`, where `I` is invertible and for every `n` some power of
`x` kills the `x`-power torsion of `A / I ^ n`. If `A` is `K`-adically complete and `K` kills `N`, then the higher `Tor` of the
completion of a free module and `N` vanishes. -/
theorem isZero_Tor_succ_adicCompletion_finsupp [Module.Invertible A I] (hI : I.FG)
    (hc : ∀ n, ∃ c, ∀ m a, x ^ m * a ∈ I ^ n → x ^ c * a ∈ I ^ n) [IsAdicComplete (Ideal.span {x} ⊔ I) A]
    {N : ModuleCat.{u} A} (hN : Module.IsTorsionBySet A N (Ideal.span {x} ⊔ I : Ideal A)) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj
      (ModuleCat.of A (AdicCompletion (Ideal.span {x} ⊔ I) (X →₀ A)))).obj N) := by
  have hle : I ≤ Ideal.span {x} ⊔ I := le_sup_right
  have hK : IsHausdorff (Ideal.span {x} ⊔ I) A := inferInstance
  let e : (X →₀ A) ≃ₗ[A] nullFamilies (fun _ ↦ (⊥ : Ideal A)) X :=
    LinearEquiv.ofBijective (Finsupp.lcoeFun.codRestrict _ fun f ↦ mem_nullFamilies_bot.mpr <|
      f.support.finite_toSet.subset fun _ hj ↦ Finsupp.mem_support_iff.mpr hj)
      ⟨fun f g h ↦ DFunLike.coe_injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦
        ⟨Finsupp.ofSupportFinite y (mem_nullFamilies_bot.mp hy), rfl⟩⟩
  have : Module.Flat A (nullFamilies (fun _ ↦ (⊥ : Ideal A)) X) := Module.Flat.of_linearEquiv e.symm
  have h1 := isZero_Tor_of_quotient (nullFamilies_mono (X := X) fun n ↦ bot_le (a := I ^ n))
    (Submodule.smul_mono_left hle (criterion_right X hI (eq_bot_iff.mpr fun a ha ↦ hK.haus' a fun n ↦ by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      exact Ideal.pow_right_mono hle n ((Submodule.mem_iInf _).mp ha n)))) hN
    (ModuleCat.isZero_Tor_succ_of_flat (ModuleCat.of A (nullFamilies (fun _ ↦ (⊥ : Ideal A)) X)) N n)
  have h2 := isZero_Tor_of_quotient (nullFamilies_mono (X := X) fun n ↦ Ideal.pow_right_mono hle n)
    (criterion_left X hc hK) hN h1
  exact h2.of_iso (((Tor (ModuleCat.{u} A) (n + 1)).mapIso
    (adicCompletionFinsuppEquiv (Ideal.span {x} ⊔ I) X).toModuleIso).app N)

end Tor

end TauCeti
