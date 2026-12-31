/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Inverting an ideal

Let `I` be an ideal of a commutative ring `A`. We say that `f : A → L` *inverts `I`* if `L` is the ring of functions on
`Spec A ∖ V(I)` and this is affine: `I L = L`, every element of `L` is mapped to the image of `A` by a power of `I`, and every element
of the kernel is killed by a power of `I`. For `I = (d)` this is the localization `A[1/d]`. If `I` is an invertible module, for example
the ideal of a prism, such a ring `A[1/I]` exists (`proofs.md`, 5.10).

## Main definitions

* `IsAwayIdeal I f`: the map `f : A → L` inverts `I`.
* `AwayIdeal I`: the ring `A[1/I]`, as a subring of the product of the localizations `A[1/a]` for `a ∈ I`.

## Main results

* `IsAwayIdeal.existsUnique_lift`: the universal property.
* `IsAwayIdeal.flat`: `A[1/I]` is flat over `A`.
* `isAwayIdeal_span_singleton`: for `I = (d)` it is the localization.
* `AwayIdeal.isAwayIdeal`: existence for an invertible ideal.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.4. If Tau Ceti defines the localization at an ideal, it should replace `AwayIdeal`; the rest uses
only `IsAwayIdeal`.
-/

@[expose] public section

namespace TauCeti

universe u

variable {A : Type*} [CommRing A] (I : Ideal A)

/-- The map `f : A → L` *inverts the ideal `I`*. -/
structure IsAwayIdeal {L : Type*} [CommRing L] (f : A →+* L) : Prop where
  map_eq_top : I.map f = ⊤
  exists_mul_eq_zero : ∀ a, f a = 0 → ∃ n, ∀ b ∈ I ^ n, b * a = 0
  exists_eq : ∀ x, ∃ n, ∀ b ∈ I ^ n, ∃ a, f a = f b * x

namespace IsAwayIdeal

variable {I} {L : Type*} [CommRing L] {f : A →+* L}

/-- If `I L = L`, then the unit is a combination of elements of `I ^ n`. -/
theorem _root_.TauCeti.exists_sum_eq_one (h : I.map f = ⊤) (n : ℕ) :
    ∃ (k : ℕ) (b : Fin k → A) (t : Fin k → L), (∀ i, b i ∈ I ^ n) ∧ ∑ i, t i * f (b i) = 1 := by
  have h1 : (1 : L) ∈ Submodule.span L (f '' (I ^ n : Ideal A)) := by
    change (1 : L) ∈ (I ^ n).map f
    rw [Ideal.map_pow, h, Ideal.top_pow]
    trivial
  obtain ⟨k, t, g, hg⟩ := (Submodule.mem_span_set' (M := L)).mp h1
  choose b hb hb' using fun i ↦ (g i).2
  exact ⟨k, b, t, hb, by simpa only [hb', smul_eq_mul] using hg⟩

variable (h : IsAwayIdeal I f)
include h

/-- If a power of `I` kills an element of a module over `L`, the element is zero. -/
theorem eq_zero {N : Type*} [AddCommGroup N] [Module L N] {n : ℕ} {x : N} (hx : ∀ b ∈ I ^ n, f b • x = 0) : x = 0 := by
  obtain ⟨k, b, t, hb, h1⟩ := exists_sum_eq_one h.map_eq_top n
  rw [← one_smul L x, ← h1, Finset.sum_smul]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_smul, hx _ (hb i), smul_zero]

/-- **The universal property**: a map `A → T` with `I T = T` extends uniquely to `A[1/I]`. -/
theorem existsUnique_lift {T : Type*} [CommRing T] (g : A →+* T) (hg : I.map g = ⊤) : ∃! k : L →+* T, k.comp f = g := by
  have h0 {a a' : A} (e : f a = f a') : g a = g a' := by
    obtain ⟨n, hn⟩ := h.exists_mul_eq_zero (a - a') (by rw [map_sub, e, sub_self])
    obtain ⟨k, b, t, hb, h1⟩ := exists_sum_eq_one hg n
    rw [← sub_eq_zero, ← map_sub, ← one_mul (g (a - a')), ← h1, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_assoc, ← map_mul, hn _ (hb i), map_zero, mul_zero]
  -- the value at `x` is characterized by `g b * y = g a` if `f b * x = f a`
  have h2 {n : ℕ} {y y' : T} (e : ∀ b ∈ I ^ n, g b * y = g b * y') : y = y' := by
    obtain ⟨k, b, t, hb, h1⟩ := exists_sum_eq_one hg n
    rw [← one_mul y, ← one_mul y', ← h1, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, e _ (hb i), mul_assoc]
  have h3 (x : L) : ∃ y : T, ∀ b a, f a = f b * x → g a = g b * y := by
    obtain ⟨n, hn⟩ := h.exists_eq x
    obtain ⟨k, b, t, hb, h1⟩ := exists_sum_eq_one hg n
    choose c hc using fun i ↦ hn (b i) (hb i)
    refine ⟨∑ i, t i * g (c i), fun b' a ha ↦ ?_⟩
    rw [← one_mul (g a), ← h1, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, ← map_mul, mul_left_comm, ← map_mul]
    refine congrArg _ (h0 ?_)
    rw [map_mul, map_mul, ha, hc]
    ring
  choose k hk using h3
  have hu {x : L} {y : T} (n : ℕ) (e : ∀ b ∈ I ^ n, ∀ a, f a = f b * x → g a = g b * y) : k x = y := by
    obtain ⟨m, hm⟩ := h.exists_eq x
    refine h2 (n := n + m) fun b hb ↦ ?_
    obtain ⟨a, ha⟩ := hm b (Ideal.pow_le_pow_right (Nat.le_add_left _ _) hb)
    rw [← hk x b a ha, e b (Ideal.pow_le_pow_right (Nat.le_add_right _ _) hb) a ha]
  have hkf (a : A) : k (f a) = g a := hu 0 fun b _ a' ha ↦ by rw [← map_mul, h0 (ha.trans (map_mul f b a).symm)]
  refine ⟨⟨⟨⟨k, by rw [← map_one f, hkf, map_one]⟩, fun x y ↦ ?_⟩, by
    change k 0 = 0
    rw [← map_zero f, hkf, map_zero], fun x y ↦ ?_⟩, RingHom.ext hkf, fun k' hk' ↦ RingHom.ext fun x ↦ (hu 0 fun b _ a ha ↦ ?_).symm⟩
  · obtain ⟨n, hn⟩ := h.exists_eq x
    obtain ⟨m, hm⟩ := h.exists_eq y
    -- products of elements of `I ^ n` and `I ^ m` are enough
    change k (x * y) = k x * k y
    refine h2 (n := n) fun b hb ↦ h2 (n := m) fun b' hb' ↦ ?_
    obtain ⟨a, ha⟩ := hn b hb
    obtain ⟨a', ha'⟩ := hm b' hb'
    have h4 := hk (x * y) (b' * b) (a' * a) (by rw [map_mul, map_mul, ha, ha']; ring)
    rw [← mul_assoc, ← map_mul, ← h4, map_mul, hk x b a ha, hk y b' a' ha']
    ring
  · obtain ⟨n, hn⟩ := h.exists_eq x
    obtain ⟨m, hm⟩ := h.exists_eq y
    change k (x + y) = k x + k y
    refine h2 (n := n) fun b hb ↦ h2 (n := m) fun b' hb' ↦ ?_
    obtain ⟨a, ha⟩ := hn b hb
    obtain ⟨a', ha'⟩ := hm b' hb'
    have h4 := hk (x + y) (b' * b) (b' * a + b * a') (by rw [map_add, map_mul, map_mul, map_mul, ha, ha']; ring)
    rw [← mul_assoc, ← map_mul, ← h4, map_add, map_mul, map_mul, hk x b a ha, hk y b' a' ha']
    ring
  · rw [← hk', RingHom.comp_apply, RingHom.comp_apply, ha, map_mul]

/-- `A[1/I]` is flat over `A`. -/
theorem flat : f.Flat := by
  let := f.toAlgebra
  refine Module.Flat.of_forall_isTrivialRelation fun {l} a x hx ↦ ?_
  choose n hn using fun i ↦ h.exists_eq (x i)
  let N := ∑ i, n i
  have hN (i : Fin l) : ∀ b ∈ I ^ N, ∃ c, f c = f b * x i := fun b hb ↦
    hn i b (Ideal.pow_le_pow_right (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hb)
  obtain ⟨k, b, t, hb, h1⟩ := exists_sum_eq_one h.map_eq_top N
  choose c hc using fun i j ↦ hN i (b j) (hb j)
  -- the relations hold in `A` up to a power of `I`
  have h2 (j : Fin k) : f (∑ i, a i * c i j) = 0 := by
    rw [map_sum, ← mul_zero (f (b j)), ← hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hc, Algebra.smul_def, RingHom.algebraMap_toAlgebra]; ring
  choose m hm using fun j ↦ h.exists_mul_eq_zero _ (h2 j)
  obtain ⟨k', b', t', hb', h1'⟩ := exists_sum_eq_one h.map_eq_top (∑ j, m j)
  have h3 (j : Fin k) (j' : Fin k') : b' j' * ∑ i, a i * c i j = 0 :=
    hm j _ (Ideal.pow_le_pow_right (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) (hb' j'))
  let e := (finProdFinEquiv (m := k) (n := k')).symm
  refine ⟨k * k', fun i q ↦ b' (e q).2 * c i (e q).1, fun q ↦ t (e q).1 * t' (e q).2, fun i ↦ ?_, fun q ↦ ?_⟩
  · rw [e.sum_comp fun q ↦ (b' q.2 * c i q.1) • (t q.1 * t' q.2), Fintype.sum_prod_type]
    have h4 : x i = (∑ j, t j * f (b j)) * (∑ j', t' j' * f (b' j')) * x i := by rw [h1, h1', one_mul, one_mul]
    rw [h4, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, hc]
    ring
  · refine Eq.trans ?_ (h3 (e q).1 (e q).2)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- If the powers of `I` kill no element of `A`, then `A → A[1/I]` is injective. -/
theorem injective (hI : ∀ n a, (∀ b ∈ I ^ n, b * a = 0) → a = 0) : Function.Injective f :=
  (injective_iff_map_eq_zero f).mpr fun a ha ↦ by
    obtain ⟨n, hn⟩ := h.exists_mul_eq_zero a ha
    exact hI n a hn

end IsAwayIdeal

/-- For a principal ideal the ring `A[1/I]` is the localization. -/
theorem isAwayIdeal_span_singleton (d : A) {L : Type*} [CommRing L] [Algebra A L] [IsLocalization.Away d L] :
    IsAwayIdeal (Ideal.span {d}) (algebraMap A L) where
  map_eq_top := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact IsLocalization.Away.algebraMap_isUnit d
  exists_mul_eq_zero a ha := by
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers d) L a).mp ha
    refine ⟨n, fun b hb ↦ ?_⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hb
    obtain ⟨c, rfl⟩ := hb
    rw [mul_assoc]
    exact (congrArg (c * ·) hn).trans (mul_zero c)
  exists_eq x := by
    obtain ⟨n, a, hn⟩ := IsLocalization.Away.surj d x
    refine ⟨n, fun b hb ↦ ?_⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hb
    obtain ⟨c, rfl⟩ := hb
    exact ⟨c * a, by rw [map_mul, ← hn, map_mul, map_pow]; ring⟩

/-! ### Existence for invertible ideals -/

/-- The elements of the product of the `A[1/a]` for `a ∈ I` that are mapped to the image of `A` by a power of `I`. -/
def awaySubring : Subring (∀ a : I, Localization.Away (a : A)) where
  carrier := {x | ∃ n, ∀ b ∈ I ^ n, ∃ c : A, algebraMap A _ c = algebraMap A _ b * x}
  mul_mem' {x y} := by
    rintro ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, fun b hb ↦ ?_⟩
    rw [pow_add] at hb
    refine Submodule.mul_induction_on hb (fun b hb b' hb' ↦ ?_) fun b b' ⟨c, hc⟩ ⟨c', hc'⟩ ↦
      ⟨c + c', by rw [map_add, hc, hc', map_add, add_mul]⟩
    obtain ⟨c, hc⟩ := hn b hb
    obtain ⟨c', hc'⟩ := hm b' hb'
    exact ⟨c * c', by rw [map_mul, hc, hc', map_mul]; ring⟩
  one_mem' := ⟨0, fun b _ ↦ ⟨b, (mul_one _).symm⟩⟩
  add_mem' {x y} := by
    rintro ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, fun b hb ↦ ?_⟩
    obtain ⟨c, hc⟩ := hn b (Ideal.pow_le_pow_right (Nat.le_add_right _ _) hb)
    obtain ⟨c', hc'⟩ := hm b (Ideal.pow_le_pow_right (Nat.le_add_left _ _) hb)
    exact ⟨c + c', by rw [map_add, hc, hc', mul_add]⟩
  zero_mem' := ⟨0, fun b _ ↦ ⟨0, by rw [map_zero, mul_zero]⟩⟩
  neg_mem' {x} := by
    rintro ⟨n, hn⟩
    exact ⟨n, fun b hb ↦ by
      obtain ⟨c, hc⟩ := hn b hb
      exact ⟨-c, by rw [map_neg, hc, mul_neg]⟩⟩

/-- **The ring `A[1/I]`** for an invertible ideal `I`. Only `AwayIdeal.isAwayIdeal` should be used, not the construction. -/
abbrev AwayIdeal : Type _ := awaySubring I

namespace AwayIdeal

/-- The map `A → A[1/I]`. -/
def of : A →+* AwayIdeal I :=
  (algebraMap A (∀ a : I, Localization.Away (a : A))).codRestrict _ fun c ↦ ⟨0, fun b _ ↦ ⟨b * c, map_mul _ _ _⟩⟩

variable {I}

noncomputable instance : Algebra A (AwayIdeal I) := (of I).toAlgebra

theorem algebraMap_eq : algebraMap A (AwayIdeal I) = of I := rfl

/-- For an invertible ideal the unit is a combination of values of linear maps `I → A`. -/
theorem exists_dual [Module.Invertible A I] : ∃ (k : ℕ) (b : Fin k → I) (t : Fin k → (I →ₗ[A] A)), ∑ i, t i (b i) = 1 := by
  obtain ⟨s, hs⟩ := (Module.Invertible.bijective (R := A) (M := I)).2 1
  have key (s : TensorProduct A (Module.Dual A I) I) : ∃ (k : ℕ) (b : Fin k → I) (t : Fin k → (I →ₗ[A] A)),
      ∑ i, t i (b i) = contractLeft A I s := by
    induction s with
    | tmul φ b => exact ⟨1, fun _ ↦ b, fun _ ↦ φ, by simp⟩
    | add s s' h h' =>
      obtain ⟨k, b, t, h⟩ := h
      obtain ⟨k', b', t', h'⟩ := h'
      exact ⟨k + k', Fin.append b b', Fin.append t t', by simp [Fin.sum_univ_add, h, h']⟩
  obtain ⟨k, b, t, h⟩ := key s
  exact ⟨k, b, t, h.trans hs⟩

/-- No element of `A` is killed by a power of an invertible ideal. -/
theorem eq_zero_of_mul_eq_zero [Module.Invertible A I] (n : ℕ) (a : A) (ha : ∀ b ∈ I ^ n, b * a = 0) : a = 0 := by
  induction n generalizing a with
  | zero => simpa using ha 1 (by simp)
  | succ n ih =>
    refine ih a fun b hb ↦ ?_
    obtain ⟨k, c, t, h1⟩ := exists_dual (I := I)
    rw [← one_mul (b * a), ← h1, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul]
    have h2 : (b * a) • c i = 0 := Subtype.ext (by
      change b * a * (c i : A) = 0
      rw [mul_right_comm]
      exact ha _ (Ideal.mul_mem_mul hb (c i).2))
    rw [h2, map_zero]

/-- **The ring `A[1/I]` exists** if `I` is invertible. -/
theorem isAwayIdeal [Module.Invertible A I] : IsAwayIdeal I (of I) where
  map_eq_top := by
    obtain ⟨k, b, t, h1⟩ := exists_dual (I := I)
    -- the element `t i / a` of `A[1/a]`
    let x (i : Fin k) (a : I) : Localization.Away (a : A) :=
      IsLocalization.mk' _ (t i a) (⟨a, Submonoid.mem_powers _⟩ : Submonoid.powers (a : A))
    have hx (i : Fin k) (c a : I) : algebraMap A (Localization.Away (a : A)) (t i c) = algebraMap A _ c * x i a := by
      rw [← IsLocalization.mk'_mul_cancel_right (M := Submonoid.powers (a : A)) (S := Localization.Away (a : A)) (t i c)
        ⟨a, Submonoid.mem_powers _⟩, IsLocalization.mul_mk'_eq_mk'_of_mul]
      congr 1
      change t i c * a = c * t i a
      rw [mul_comm, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul]
      exact congrArg _ (Subtype.ext (mul_comm _ _))
    let y (i : Fin k) : AwayIdeal I := ⟨x i, 1, fun c hc ↦ ⟨t i ⟨c, by simpa using hc⟩, funext fun a ↦ hx i ⟨c, _⟩ a⟩⟩
    rw [Ideal.eq_top_iff_one]
    have h2 : ∑ i, y i * of I (b i) = 1 := by
      refine Subtype.ext (funext fun a ↦ ?_)
      have h3 : ∑ i, x i a * algebraMap A (Localization.Away (a : A)) (b i) = 1 := by
        rw [← map_one (algebraMap A _), ← h1, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hx, mul_comm]
      have h4 : (awaySubring I).subtype (∑ i, y i * of I (b i)) a = ∑ i, x i a * algebraMap A (Localization.Away (a : A)) (b i) := by
        rw [map_sum, Finset.sum_apply]
        rfl
      exact h4.trans h3
    rw [← h2]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (b i).2)
  exists_mul_eq_zero a ha := by
    let N : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A A a)
    have h1 : I ≤ N.radical := fun b hb ↦ by
      have h2 : algebraMap A (Localization.Away b) a = 0 := congrFun (congrArg Subtype.val ha) ⟨b, hb⟩
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers b) _ a).mp h2
      exact ⟨n, hn⟩
    exact Ideal.exists_pow_le_of_le_radical_of_fg h1 (Module.Finite.iff_fg.mp inferInstance)
  exists_eq x := by
    obtain ⟨x, n, hn⟩ := x
    exact ⟨n, fun b hb ↦ (hn b hb).imp fun c hc ↦ Subtype.ext hc⟩

end AwayIdeal

end TauCeti
