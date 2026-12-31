/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.Tactic.LinearCombination

/-!
# Ring maps out of a ring with a dense subring

Let `q : E → D` be a ring map and `K` an ideal of `E` such that the image of `E` is dense in `D` for the topology given by the ideals
`K ^ n D`. A ring map from `D` to a complete ring that is continuous is determined by its restriction to `E`, and every continuous map
on `E` extends if `E / K ^ n → D / K ^ n D` is injective for all `n`.

## Main results

* `TauCeti.ringHom_ext_of_dense`: uniqueness of the extension.
* `TauCeti.exists_comp_eq_of_dense`: existence of the extension.
* `TauCeti.IsAdicDense`: the assumption on `q` for both results.
* `TauCeti.IsAdicDense.of_dvd`, `TauCeti.IsAdicDense.of_pair`: criteria with the ideals `(z n)` and `(a ^ n, b ^ n)`.

## Tau Ceti

General algebra, used for the completions of `proofs.md`, 7.3 and 7.8.
-/

public section

namespace TauCeti

variable {D E T : Type*} [CommRing D] [CommRing E] [CommRing T] {K : Ideal E} {K' : Ideal T}

/-- Two ring maps into a separated ring agree if they agree on a dense subring and are continuous there. -/
theorem ringHom_ext_of_dense [IsHausdorff K' T] (q : E →+* D) (hq : ∀ n d, ∃ e, d - q e ∈ (K ^ n).map q) {a b : D →+* T}
    (h : a.comp q = b.comp q) (hK : K.map (a.comp q) ≤ K') : a = b := by
  refine RingHom.ext fun x ↦ ?_
  rw [IsHausdorff.eq_iff_smodEq (I := K')]
  intro n
  obtain ⟨e, he⟩ := hq n x
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have key (c : D →+* T) (hc : c.comp q = a.comp q) : c x - c (q e) ∈ K' ^ n := by
    rw [← map_sub]
    have h1 : ((K ^ n).map q).map c ≤ K' ^ n := by
      rw [Ideal.map_map, hc, Ideal.map_pow]
      exact Ideal.pow_right_mono hK n
    exact h1 (Ideal.mem_map_of_mem c he)
  have h1 := sub_mem (key a rfl) (key b h.symm)
  have h2 : a (q e) = b (q e) := RingHom.congr_fun h e
  rwa [h2, sub_sub_sub_cancel_right] at h1

/-- A continuous ring map into a complete ring extends from a dense subring. -/
theorem exists_comp_eq_of_dense [IsAdicComplete K' T] (q : E →+* D) (hq : ∀ n d, ∃ e, d - q e ∈ (K ^ n).map q)
    (hqK : ∀ n, ((K ^ n).map q).comap q ≤ K ^ n) (a : E →+* T) (ha : K ≤ K'.comap a) : ∃ b : D →+* T, b.comp q = a := by
  have hs (n : ℕ) : Function.Surjective ((Ideal.Quotient.mk ((K ^ n).map q)).comp q) := fun x ↦ by
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨e, he⟩ := hq n d
    exact ⟨e, ((Ideal.Quotient.eq ..).2 he).symm⟩
  have hk (n : ℕ) : RingHom.ker ((Ideal.Quotient.mk ((K ^ n).map q)).comp q) ≤ RingHom.ker ((Ideal.Quotient.mk (K' ^ n)).comp a) := by
    intro x hx
    have h1 : x ∈ K ^ n := hqK n (Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 (RingHom.mem_ker.1 hx)))
    exact Ideal.Quotient.eq_zero_iff_mem.2 (((Ideal.pow_right_mono ha n).trans (Ideal.le_comap_pow a n)) h1)
  let f (n : ℕ) : D →+* T ⧸ K' ^ n := (RingHom.liftOfSurjective _ (hs n) ⟨_, hk n⟩).comp (Ideal.Quotient.mk _)
  have hf (n : ℕ) {d : D} {e : E} (h : d - q e ∈ (K ^ n).map q) : f n d = Ideal.Quotient.mk _ (a e) := by
    have h1 : Ideal.Quotient.mk ((K ^ n).map q) d = (Ideal.Quotient.mk ((K ^ n).map q)).comp q e := (Ideal.Quotient.eq ..).2 h
    change RingHom.liftOfSurjective _ (hs n) ⟨_, hk n⟩ (Ideal.Quotient.mk _ d) = _
    rw [h1, RingHom.liftOfSurjective_comp_apply]
    rfl
  have hc {m n : ℕ} (hle : m ≤ n) : (Ideal.Quotient.factorPow K' hle).comp (f n) = f m := RingHom.ext fun d ↦ by
    obtain ⟨e, he⟩ := hq n d
    rw [RingHom.comp_apply, hf n he, hf m (Ideal.map_mono (Ideal.pow_le_pow_right hle) he)]
    rfl
  refine ⟨IsAdicComplete.liftRingHom K' f hc, RingHom.ext fun x ↦ (IsHausdorff.eq_iff_smodEq (I := K')).2 fun n ↦ ?_⟩
  rw [SModEq.idealQuotientMk, RingHom.comp_apply, smul_eq_mul, Ideal.mul_top, IsAdicComplete.mk_liftRingHom, hf n (e := x) (by simp)]

/-- The map `q : E → D` induces bijections `E / K ^ n → D / K ^ n D` for all `n`. So the image of `E` is dense in `D`, and `E` has the topology
of a subring. -/
structure IsAdicDense (q : E →+* D) (K : Ideal E) : Prop where
  comap_map_le (n : ℕ) : ((K ^ n).map q).comap q ≤ K ^ n
  exists_sub_mem (n : ℕ) (d : D) : ∃ e, d - q e ∈ (K ^ n).map q

/-- If `E / Z → D / Z D` is bijective, so is `E / L → D / L D` for every ideal `L` that contains `Z`. -/
theorem comap_map_le_of_le {q : E →+* D} {Z L : Ideal E} (hZ : Z ≤ L) (h : ∀ d, ∃ e, d - q e ∈ Z.map q) (h' : (Z.map q).comap q ≤ Z) :
    (L.map q).comap q ≤ L := by
  have key (d : D) (hd : d ∈ L.map q) : ∃ e ∈ L, d - q e ∈ Z.map q := by
    refine Submodule.span_induction ?_ ⟨0, zero_mem _, by simp⟩ ?_ ?_ hd
    · rintro _ ⟨e, he, rfl⟩
      exact ⟨e, he, by simp⟩
    · rintro x y - - ⟨a, ha, hxa⟩ ⟨b, hb, hyb⟩
      exact ⟨a + b, add_mem ha hb, by rw [map_add, add_sub_add_comm]; exact add_mem hxa hyb⟩
    · rintro c x - ⟨a, ha, hxa⟩
      obtain ⟨b, hb⟩ := h c
      refine ⟨b * a, L.mul_mem_left b ha, ?_⟩
      have h1 : c • x - q (b * a) = c * (x - q a) + (c - q b) * q a := by rw [smul_eq_mul, map_mul]; ring
      exact h1 ▸ add_mem (Ideal.mul_mem_left _ c hxa) (Ideal.mul_mem_right _ _ hb)
  intro x hx
  obtain ⟨e, he, h1⟩ := key _ hx
  rw [← map_sub] at h1
  simpa using add_mem (hZ (h' h1)) he

/-- It is enough to have the bijections for smaller ideals. -/
theorem IsAdicDense.of_le {q : E →+* D} {K : Ideal E} (Z : ℕ → Ideal E) (hZ : ∀ n, Z n ≤ K ^ n) (h : ∀ n d, ∃ e, d - q e ∈ (Z n).map q)
    (h' : ∀ n, ((Z n).map q).comap q ≤ Z n) : IsAdicDense q K where
  comap_map_le n := comap_map_le_of_le (hZ n) (h n) (h' n)
  exists_sub_mem n d := (h n d).imp fun _ h ↦ Ideal.map_mono (hZ n) h

/-- The case of principal ideals. -/
theorem IsAdicDense.of_dvd {q : E →+* D} {K : Ideal E} (z : ℕ → E) (hz : ∀ n, z n ∈ K ^ n) (h : ∀ n d, ∃ e, q (z n) ∣ d - q e)
    (h' : ∀ n e, q (z n) ∣ q e → z n ∣ e) : IsAdicDense q K := by
  refine .of_le (fun n ↦ Ideal.span {z n}) (fun n ↦ (Ideal.span_singleton_le_iff_mem _).2 (hz n)) (fun n d ↦ ?_) fun n e he ↦ ?_
  · simpa [Ideal.map_span, Ideal.mem_span_singleton] using h n d
  · rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at he
    exact Ideal.mem_span_singleton.2 (h' n e he)

/-- The case of the ideals `(a ^ n, b ^ n)`, for elements `a` and `b` such that `q a` is regular and `q b` is regular modulo `q a`. It is
enough to know `E / (a, b ^ n) → D / (a, b ^ n)`. -/
theorem IsAdicDense.of_pair {q : E →+* D} {K : Ideal E} {a b : E} (ha : a ∈ K) (hb : b ∈ K) (hreg : IsSMulRegular D (q a))
    (hreg' : ∀ x y, q b * x = q a * y → q a ∣ x) (h : ∀ n d, ∃ e x y, d - q e = q a ^ n * x + q b ^ n * y)
    (h' : ∀ n e x y, q e = q a * x + q b ^ n * y → ∃ x' y', e = a * x' + b ^ n * y') : IsAdicDense q K := by
  have hpow (n : ℕ) : ∀ x y, q b ^ n * x = q a * y → q a ∣ x := by
    induction n with
    | zero => exact fun x y hxy ↦ ⟨y, by rw [← hxy, pow_zero, one_mul]⟩
    | succ n ih =>
      intro x y hxy
      obtain ⟨z, hz⟩ := hreg' (q b ^ n * x) y (by rw [← hxy, pow_succ']; ring)
      exact ih x z hz
  have key (n m : ℕ) : ∀ e x y, q e = q a ^ m * x + q b ^ n * y → ∃ x' y', e = a ^ m * x' + b ^ n * y' := by
    induction m with
    | zero => exact fun e _ _ _ ↦ ⟨e, 0, by simp⟩
    | succ m ih =>
      intro e x y hxy
      obtain ⟨x₁, y₁, rfl⟩ := h' n e (q a ^ m * x) y (by rw [hxy, pow_succ']; ring)
      rw [map_add, map_mul, map_mul, map_pow] at hxy
      obtain ⟨w, hw⟩ := hpow n (y - q y₁) (q x₁ - q a ^ m * x) (by rw [pow_succ'] at hxy; linear_combination -hxy)
      obtain ⟨x₂, y₂, h2⟩ := ih x₁ x w (hreg (by
        change q a * q x₁ = q a * (q a ^ m * x + q b ^ n * w)
        rw [pow_succ'] at hxy
        linear_combination hxy + q b ^ n * hw))
      exact ⟨x₂, a * y₂ + y₁, by rw [h2]; ring⟩
  have hmap (n : ℕ) : (Ideal.span {a ^ n, b ^ n}).map q = Ideal.span {q a ^ n, q b ^ n} := by
    rw [Ideal.map_span, Set.image_pair, map_pow, map_pow]
  refine .of_le (fun n ↦ Ideal.span {a ^ n, b ^ n}) (fun n ↦ ?_) (fun n d ↦ ?_) fun n e he ↦ ?_
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    exacts [Ideal.pow_mem_pow ha n, Ideal.pow_mem_pow hb n]
  · obtain ⟨e, x, y, hxy⟩ := h n d
    exact ⟨e, by rw [hmap, hxy, Ideal.mem_span_pair]; exact ⟨x, y, by ring⟩⟩
  · rw [Ideal.mem_comap, hmap, Ideal.mem_span_pair] at he
    obtain ⟨x, y, hxy⟩ := he
    obtain ⟨x', y', rfl⟩ := key n n e x y (by rw [← hxy]; ring)
    exact Ideal.mem_span_pair.2 ⟨x', y', by ring⟩

end TauCeti
