/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Flat.Family
public import Mathlib.RingTheory.AdicCompletion.Basic
import LogPrismatic.Flat.Cocycle
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Gluing sections of complete rings

Let `A` be a ring that is complete for an ideal `J`, and let `A → B i` be finitely many ring maps such that the rings `B i` are separated for
`J B i`, the maps `A / J ^ n → B i / J ^ n` are flat, and no proper ideal of `A` that contains `J` generates the unit ideal in all `B i`. Then
elements `s i` of `B i` that agree in all `J`-nilpotent rings over `B i` and `B j` come from a unique element of `A`. So the structure sheaf of
the étale site of a complete ring is a sheaf (`proofs.md`, 9.2 (b)).

## Main results

* `existsUnique_glue`: the gluing theorem.

## Tau Ceti

Elementary faithfully flat descent for elements, in the form that is needed for étale sites of complete rings.
-/

public section

universe u

open TensorProduct

namespace TauCeti

/-- An element of `N ⊗ ∏ M j` is determined by its components in the `N ⊗ M j`. -/
theorem lTensor_pi_ext {R ι : Type*} [CommRing R] [Finite ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {N : Type*} [AddCommGroup N] [Module R N] {x y : N ⊗[R] (∀ i, M i)}
    (h : ∀ j, (LinearMap.proj j : (∀ i, M i) →ₗ[R] M j).lTensor N x = (LinearMap.proj j : (∀ i, M i) →ₗ[R] M j).lTensor N y) : x = y := by
  classical
  have := Fintype.ofFinite ι
  refine (TensorProduct.piRight R R N M).injective (funext fun j ↦ ?_)
  have h2 (z : N ⊗[R] (∀ i, M i)) : TensorProduct.piRight R R N M z j = (LinearMap.proj j : (∀ i, M i) →ₗ[R] M j).lTensor N z := by
    induction z using TensorProduct.inductionOn with
    | tmul n m => simp
    | add z z' hz hz' => rw [map_add, map_add, Pi.add_apply, hz, hz']
  rw [h2, h2, h j]

/-- An element of `(∏ M i) ⊗ (∏ M j)` is determined by its components in the `M i ⊗ M j`. -/
theorem tensorProduct_pi_ext {R ι : Type*} [CommRing R] [Finite ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {x y : (∀ i, M i) ⊗[R] (∀ i, M i)}
    (h : ∀ i j, TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) x = TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) y) :
    x = y := by
  refine lTensor_pi_ext fun j ↦ (TensorProduct.comm R _ _).injective (lTensor_pi_ext fun i ↦ (TensorProduct.comm R _ _).injective ?_)
  have h3 (z : (∀ i, M i) ⊗[R] (∀ i, M i)) : TensorProduct.comm R (M j) (M i) ((LinearMap.proj i : (∀ i, M i) →ₗ[R] M i).lTensor (M j)
      (TensorProduct.comm R (∀ i, M i) (M j) ((LinearMap.proj j : (∀ i, M i) →ₗ[R] M j).lTensor (∀ i, M i) z))) =
      TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) z := by
    induction z using TensorProduct.inductionOn with
    | tmul n m => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
  rw [h3, h3, h i j]

/-- Gluing for a finite family of flat algebras that is faithfully flat. -/
theorem existsUnique_glue_of_flat {A : Type u} [CommRing A] {ι : Type} [Finite ι] {B : ι → Type u} [∀ i, CommRing (B i)] (f : ∀ i, A →+* B i)
    (hf : ∀ i, (f i).Flat) (hc : ∀ I : Ideal A, (∀ i, I.map (f i) = ⊤) → I = ⊤) (s : ∀ i, B i)
    (hs : ∀ (i j) {T : Type u} [CommRing T] (a : B i →+* T) (b : B j →+* T), a.comp (f i) = b.comp (f j) → a (s i) = b (s j)) :
    ∃! x, ∀ i, f i x = s i := by
  let (i : ι) : Algebra A (B i) := (f i).toAlgebra
  have : Module.FaithfullyFlat A (∀ i, B i) := faithfullyFlat_pi f hf hc
  have h1 : Algebra.TensorProduct.includeLeftSubRight A (∀ i, B i) s = 0 := by
    have h2 : s ⊗ₜ[A] (1 : ∀ i, B i) = (1 : ∀ i, B i) ⊗ₜ[A] s := tensorProduct_pi_ext fun i j ↦
      hs i j (Algebra.TensorProduct.includeLeftRingHom : B i →+* B i ⊗[A] B j) (Algebra.TensorProduct.includeRight : B j →ₐ[A] B i ⊗[A] B j).toRingHom
        (RingHom.ext fun x ↦ Algebra.TensorProduct.tmul_one_eq_one_tmul (A := B i) (B := B j) x)
    exact sub_eq_zero.mpr h2
  obtain ⟨x, hx⟩ := Amitsur.exists_sub_algebraMap_mem (R := A) (S := ∀ i, B i) ⊥ s (by rw [h1]; exact zero_mem _)
  rw [Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at hx
  refine ⟨x, fun i ↦ (congrFun hx i).symm, fun y hy ↦ ?_⟩
  exact FaithfulSMul.algebraMap_injective A (∀ i, B i) (funext fun i ↦ (hy i).trans (congrFun hx i))

/-- **Gluing sections of complete rings**, see the introduction to this file. -/
theorem existsUnique_glue {A : Type u} [CommRing A] {J : Ideal A} [IsAdicComplete J A] {ι : Type} [Finite ι] {B : ι → Type u}
    [∀ i, CommRing (B i)] {f : ∀ i, A →+* B i} {K : ∀ i, Ideal (B i)} (hK : ∀ i, J.map (f i) = K i) [∀ i, IsHausdorff (K i) (B i)]
    (hf : ∀ i n (h : J ^ n ≤ (K i ^ n).comap (f i)), (Ideal.quotientMap (K i ^ n) (f i) h).Flat)
    (hc : ∀ I : Ideal A, J ≤ I → (∀ i, I.map (f i) = ⊤) → I = ⊤) (s : ∀ i, B i)
    (hs : ∀ (i j) {T : Type u} [CommRing T] (a : B i →+* T) (b : B j →+* T), a.comp (f i) = b.comp (f j) →
      (∃ n, (K i ^ n).map a = ⊥) → a (s i) = b (s j)) : ∃! x, ∀ i, f i x = s i := by
  have hle (i n) : J ^ n ≤ (K i ^ n).comap (f i) := by rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hK]
  have key (n : ℕ) : ∃! x : A ⧸ J ^ n, ∀ i, Ideal.quotientMap (K i ^ n) (f i) (hle i n) x = Ideal.Quotient.mk _ (s i) := by
    refine existsUnique_glue_of_flat (fun i ↦ Ideal.quotientMap (K i ^ n) (f i) (hle i n)) (fun i ↦ hf i n _) (fun I hI ↦ ?_) _
      fun i j T _ a b hab ↦ hs i j (a.comp (Ideal.Quotient.mk _)) (b.comp (Ideal.Quotient.mk _)) ?_ ⟨n, ?_⟩
    · have h1 : I.comap (Ideal.Quotient.mk (J ^ n)) ⊔ J = ⊤ := hc _ le_sup_right fun i ↦ by
        rw [Ideal.map_sup, hK]
        have h2 : ((I.comap (Ideal.Quotient.mk (J ^ n))).map (f i)).map (Ideal.Quotient.mk (K i ^ n)) = ⊤ := by
          rw [Ideal.map_map, ← Ideal.quotientMap_comp_mk (hle i n), ← Ideal.map_map, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective, hI i]
        have h3 := congrArg (Ideal.comap (Ideal.Quotient.mk (K i ^ n))) h2
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, Ideal.comap_top, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h3
        obtain rfl | hn := eq_or_ne n 0
        · have h4 : (⊤ : Ideal A) ≤ I.comap (Ideal.Quotient.mk (J ^ 0)) := fun x _ ↦ by
            change Ideal.Quotient.mk (J ^ 0) x ∈ I
            rw [show Ideal.Quotient.mk (J ^ 0) x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (by simp)]
            exact I.zero_mem
          rw [top_le_iff.mp h4, Ideal.map_top, top_sup_eq]
        · exact top_le_iff.mp (h3.ge.trans (sup_le_sup_left (Ideal.pow_le_self hn) _))
      have h2 : I.comap (Ideal.Quotient.mk (J ^ n)) ⊔ J ^ n = ⊤ := Ideal.sup_pow_eq_top h1
      have h3 : J ^ n ≤ I.comap (Ideal.Quotient.mk (J ^ n)) := fun x hx ↦ by
        change Ideal.Quotient.mk (J ^ n) x ∈ I
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact I.zero_mem
      rw [sup_eq_left.mpr h3] at h2
      rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective I, h2, Ideal.map_top]
    · rw [RingHom.comp_assoc, RingHom.comp_assoc, ← Ideal.quotientMap_comp_mk (hle i n), ← Ideal.quotientMap_comp_mk (hle j n),
        ← RingHom.comp_assoc, ← RingHom.comp_assoc, hab]
    · rw [← Ideal.map_map, Ideal.map_quotient_self, Ideal.map_bot]
  choose x hx hu using key
  choose y hy using fun n ↦ Ideal.Quotient.mk_surjective (x n)
  have h1 {m n : ℕ} (h : m ≤ n) : Ideal.Quotient.mk (J ^ m) (y n) = x m := hu m _ fun i ↦ by
    have h2 := hx n i
    rw [← hy n, Ideal.quotientMap_mk, Ideal.Quotient.eq] at h2
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    exact Ideal.pow_le_pow_right h h2
  obtain ⟨z, hz⟩ := IsPrecomplete.prec' (I := J) (M := A) y fun {m n} h ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact Ideal.Quotient.eq.mp ((h1 le_rfl).trans (h1 h).symm)
  have hz' (n : ℕ) : Ideal.Quotient.mk (J ^ n) z = x n := by
    have h2 := (hz n).symm
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h2
    exact (Ideal.Quotient.eq.mpr h2).trans (hy n)
  refine ⟨z, fun i ↦ sub_eq_zero.mp (IsHausdorff.haus (I := K i) inferInstance _ fun n ↦ ?_), fun w hw ↦
    sub_eq_zero.mp (IsHausdorff.haus (I := J) inferInstance _ fun n ↦ ?_)⟩
  · rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, ← hx n i, ← hz' n]
    rfl
  · rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, hz' n]
    exact hu n _ fun i ↦ by rw [Ideal.quotientMap_mk, hw]

end TauCeti
