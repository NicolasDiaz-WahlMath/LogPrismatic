/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Flat.Dense
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Dense subrings: composition, base change and quotients

Permanence properties of `TauCeti.IsAdicDense`, the condition that a ring map `q : E → D` induces bijections `E / K ^ n → D / K ^ n D`.

## Main results

* `TauCeti.IsAdicDense.comp`: composition.
* `TauCeti.IsAdicDense.includeRight`: base change along any ring map.
* `TauCeti.IsAdicDense.quotientMap`: quotients by an ideal, with a topology that may have another ideal of definition.
* `TauCeti.IsAdicDense.exists_ringEquiv`: two complete rings in which the same ring is dense are isomorphic.
* `TauCeti.isAdicDense_adicCompletion`: a ring is dense in its completion.

## Tau Ceti

General algebra, used for the completions of `proofs.md`, 7.9.
-/

public section

open TensorProduct

namespace TauCeti

namespace IsAdicDense

section Comp

variable {E D F : Type*} [CommRing E] [CommRing D] [CommRing F] {q : E →+* D} {q' : D →+* F} {K : Ideal E}

theorem bijective_quotientMap (h : IsAdicDense q K) (n : ℕ) : Function.Bijective (Ideal.quotientMap ((K ^ n).map q) q Ideal.le_comap_map) := by
  refine ⟨Ideal.quotientMap_injective' (h.comap_map_le n), fun d ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
  obtain ⟨e, he⟩ := h.exists_sub_mem n d
  exact ⟨Ideal.Quotient.mk _ e, (Ideal.Quotient.eq.mpr he).symm⟩

theorem comp (h : IsAdicDense q K) (h' : IsAdicDense q' (K.map q)) : IsAdicDense (q'.comp q) K where
  comap_map_le n := by
    rw [← Ideal.map_map, ← Ideal.comap_comap]
    exact (Ideal.comap_mono (Ideal.map_pow q K n ▸ h'.comap_map_le n)).trans (h.comap_map_le n)
  exists_sub_mem n d := by
    obtain ⟨e, he⟩ := h'.exists_sub_mem n d
    obtain ⟨a, ha⟩ := h.exists_sub_mem n e
    refine ⟨a, ?_⟩
    rw [← Ideal.map_map, ← sub_add_sub_cancel d (q' e), RingHom.comp_apply, ← map_sub]
    exact add_mem (Ideal.map_pow q K n ▸ he) (Ideal.mem_map_of_mem _ ha)

/-- **Quotients of a dense subring.** Let `I` be an ideal of `E`, and let `L` be an ideal of `E / I` such that a power of `K` maps into every power of
`L`. Then `E / I → D / I D` is dense for `L`. -/
theorem quotientMap (h : IsAdicDense q K) {I : Ideal E} {I' : Ideal D} (hI : I.map q = I') {L : Ideal (E ⧸ I)}
    (hL : ∀ n, ∃ m, (K ^ m).map (Ideal.Quotient.mk I) ≤ L ^ n) (hI' : I ≤ I'.comap q) : IsAdicDense (Ideal.quotientMap I' q hI') L := by
  subst hI
  have hq : (Ideal.quotientMap (I.map q) q Ideal.le_comap_map).comp (Ideal.Quotient.mk I) = (Ideal.Quotient.mk (I.map q)).comp q := rfl
  choose m hm using hL
  refine .of_le (fun n ↦ (K ^ m n).map (Ideal.Quotient.mk I)) hm (fun n d ↦ ?_) fun n e he ↦ ?_
  · obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
    obtain ⟨e, he⟩ := h.exists_sub_mem (m n) d
    refine ⟨Ideal.Quotient.mk _ e, ?_⟩
    rw [Ideal.map_map, hq, ← Ideal.map_map]
    exact Ideal.mem_map_of_mem (Ideal.Quotient.mk (I.map q)) he
  · obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e
    rw [Ideal.map_map, hq, ← Ideal.map_map, Ideal.mem_comap] at he
    have h1 : q e ∈ (I ⊔ K ^ m n).map q := by
      rw [Ideal.map_sup]
      have h2 : q e ∈ (((K ^ m n).map q).map (Ideal.Quotient.mk (I.map q))).comap (Ideal.Quotient.mk (I.map q)) := he
      rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm] at h2
    have h3 := comap_map_le_of_le (le_sup_right : K ^ m n ≤ I ⊔ K ^ m n) (h.exists_sub_mem _) (h.comap_map_le _) h1
    have h4 := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) h3
    rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq] at h4

/-- **Uniqueness of the completion.** -/
theorem exists_ringEquiv {q₁ : E →+* D} {q₂ : E →+* F} (h₁ : IsAdicDense q₁ K) (h₂ : IsAdicDense q₂ K) [IsAdicComplete (K.map q₁) D]
    [IsAdicComplete (K.map q₂) F] : ∃ e : D ≃+* F, e.toRingHom.comp q₁ = q₂ := by
  obtain ⟨a, ha⟩ := exists_comp_eq_of_dense q₁ h₁.exists_sub_mem h₁.comap_map_le q₂ Ideal.le_comap_map
  obtain ⟨b, hb⟩ := exists_comp_eq_of_dense q₂ h₂.exists_sub_mem h₂.comap_map_le q₁ Ideal.le_comap_map
  have h3 : b.comp a = RingHom.id D := by
    have h : (b.comp a).comp q₁ = q₁ := by rw [RingHom.comp_assoc, ha, hb]
    exact ringHom_ext_of_dense (K' := K.map q₁) q₁ h₁.exists_sub_mem h (congrArg K.map h).le
  have h4 : a.comp b = RingHom.id F := by
    have h : (a.comp b).comp q₂ = q₂ := by rw [RingHom.comp_assoc, hb, ha]
    exact ringHom_ext_of_dense (K' := K.map q₂) q₂ h₂.exists_sub_mem h (congrArg K.map h).le
  exact ⟨RingEquiv.ofRingHom a b h4 h3, ha⟩

end Comp

section BaseChange

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] {K : Ideal R}

/-- **Base change.** If `R → A` is dense for `K`, then `B → A ⊗ B` is dense for `K B`. -/
theorem includeRight (h : IsAdicDense (algebraMap R A) K) :
    IsAdicDense (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom (K.map (algebraMap R B)) := by
  let i : B →+* A ⊗[R] B := (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom
  let j : A →+* A ⊗[R] B := Algebra.TensorProduct.includeLeftRingHom
  have hij : i.comp (algebraMap R B) = j.comp (algebraMap R A) := RingHom.ext fun r ↦ by
    exact ((Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).commutes r).trans
      ((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B).commutes r).symm
  have hK (n : ℕ) : ((K.map (algebraMap R B)) ^ n).map i = ((K ^ n).map (algebraMap R A)).map j := by
    rw [← Ideal.map_pow, Ideal.map_map, hij, Ideal.map_map]
  constructor
  · intro n b hb
    let e := RingEquiv.ofBijective _ (h.bijective_quotientMap n)
    let π : R ⧸ K ^ n →+* B ⧸ (K.map (algebraMap R B)) ^ n := Ideal.quotientMap _ (algebraMap R B) (Ideal.map_le_iff_le_comap.mp (Ideal.map_pow _ K n).le)
    let φ : A →+* B ⧸ (K.map (algebraMap R B)) ^ n := (π.comp e.symm.toRingHom).comp (Ideal.Quotient.mk _)
    have hφ (r : R) : φ (algebraMap R A r) = Ideal.Quotient.mk _ (algebraMap R B r) :=
      congrArg π (e.symm_apply_apply (Ideal.Quotient.mk (K ^ n) r))
    let φ' : A →ₐ[R] B ⧸ (K.map (algebraMap R B)) ^ n := { φ with commutes' := hφ }
    let ψ : A ⊗[R] B →ₐ[R] B ⧸ (K.map (algebraMap R B)) ^ n := Algebra.TensorProduct.productMap φ' (Ideal.Quotient.mkₐ R _)
    have h1 : ((K.map (algebraMap R B)) ^ n).map i ≤ RingHom.ker ψ.toRingHom := by
      rw [hK, Ideal.map_map, Ideal.map_le_iff_le_comap]
      intro r hr
      change ψ (algebraMap R A r ⊗ₜ 1) = 0
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
      refine (hφ r).trans (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hr
    have h2 : ψ ((1 : A) ⊗ₜ[R] b) = 0 := h1 hb
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.mp h2
  · intro n d
    rw [hK]
    induction d using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨r, hr⟩ := h.exists_sub_mem n a
      refine ⟨r • b, ?_⟩
      have h1 : a ⊗ₜ[R] b - (1 : A) ⊗ₜ[R] (r • b) = ((1 : A) ⊗ₜ[R] b) * j (a - algebraMap R A r) := by
        change _ = ((1 : A) ⊗ₜ[R] b) * ((a - algebraMap R A r) ⊗ₜ[R] (1 : B))
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.sub_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      exact h1 ▸ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem j hr)
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, add_sub_add_comm]; exact add_mem ha hb⟩

end BaseChange

end IsAdicDense

/-- A ring is dense in its completion for a finitely generated ideal. -/
theorem isAdicDense_adicCompletion {E : Type*} [CommRing E] {K : Ideal E} (hK : K.FG) : IsAdicDense (algebraMap E (AdicCompletion K E)) K where
  comap_map_le n x hx := by
    have h1 : (K ^ n).map (algebraMap E (AdicCompletion K E)) ≤ RingHom.ker (AdicCompletion.evalₐ K n).toRingHom :=
      Ideal.map_le_iff_le_comap.mpr fun y hy ↦ (AdicCompletion.evalₐ_of K n y).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hy)
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((AdicCompletion.evalₐ_of K n x).symm.trans (h1 hx))
  exists_sub_mem n d := by
    obtain ⟨e, he⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval K E n d)
    refine ⟨e, ?_⟩
    have h1 : d - algebraMap E (AdicCompletion K E) e ∈ K ^ n • (⊤ : Submodule E (AdicCompletion K E)) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval hK, LinearMap.mem_ker, map_sub, sub_eq_zero, ← he]
      rfl
    rwa [Ideal.smul_top_eq_map] at h1

theorem isAdicComplete_map_adicCompletion {E : Type*} [CommRing E] {K : Ideal E} (hK : K.FG) :
    IsAdicComplete (K.map (algebraMap E (AdicCompletion K E))) (AdicCompletion K E) where
  toIsHausdorff := IsHausdorff.map_algebraMap_iff.mpr (AdicCompletion.isAdicComplete hK).toIsHausdorff
  toIsPrecomplete := IsPrecomplete.map_algebraMap_iff.mpr (AdicCompletion.isAdicComplete hK).toIsPrecomplete

end TauCeti
