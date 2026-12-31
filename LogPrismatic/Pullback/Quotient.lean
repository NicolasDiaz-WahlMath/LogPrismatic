/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Pullback.BaseChange
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Base change along a surjection, and Mathlib's base change

## Main results

* `isBaseChangeMap_iff_of_surjective`: for a surjection `f : A → B` with kernel `I`, a semilinear map `M → N` is a base change map if
  and only if it is surjective with kernel `I M`.
* `isBaseChangeMap_iff_isBaseChange`: if `f` is the structure map of an algebra, the notion agrees with Mathlib's `IsBaseChange`.

## Tau Ceti

General commutative algebra. It would replace nothing in Tau Ceti and belongs to `Pullback/BaseChange.lean`.
-/

public section

open TensorProduct

namespace TauCeti

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The kernel of `m ↦ 1 ⊗ m` for a surjection of rings. -/
theorem Pullback.mk_eq_zero_iff {f : A →+* B} (hf : Function.Surjective f) {M : Type*} [AddCommGroup M] [Module A M] {m : M} :
    Pullback.mk f M m = 0 ↔ m ∈ RingHom.ker f • (⊤ : Submodule A M) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let e : (A ⧸ RingHom.ker f) ≃ₗ[A] Along f :=
      { RingHom.quotientKerEquivOfSurjective hf with
        map_smul' := fun a x ↦ by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
          exact map_mul f a x }
    have h1 : e (Ideal.Quotient.mk _ 1) = (1 : Along f) := map_one f
    have h2 : e.toLinearMap.rTensor M (Ideal.Quotient.mk _ 1 ⊗ₜ m) = 0 := by
      rw [LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, h1]
      exact h
    have h3 := (LinearEquiv.rTensor M e).injective (h2.trans (LinearEquiv.map_zero _).symm)
    have h4 := congrArg (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f)) h3
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul, _root_.map_zero] at h4
    exact (Submodule.Quotient.mk_eq_zero _).mp h4
  · refine Submodule.smul_induction_on (p := fun m ↦ Pullback.mk f M m = 0) h (fun r hr m _ ↦ ?_) fun x y hx hy ↦ ?_
    · rw [Pullback.mk_smul, (RingHom.mem_ker).mp hr, zero_smul]
    · rw [_root_.map_add, hx, hy, add_zero]

/-- **Base change along a surjection.** -/
theorem isBaseChangeMap_iff_of_surjective {f : A →+* B} (hf : Function.Surjective f) {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] {l : M →ₛₗ[f] N} :
    IsBaseChangeMap f l ↔ Function.Surjective l ∧ ∀ m, l m = 0 → m ∈ RingHom.ker f • (⊤ : Submodule A M) := by
  refine ⟨fun h ↦ ⟨fun y ↦ ?_, fun m hm ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := h.2 y
    obtain ⟨m, rfl⟩ := Pullback.mk_surjective hf x
    exact ⟨m, (Pullback.lift_mk l m).symm⟩
  · exact (Pullback.mk_eq_zero_iff hf).mp (h.1 (by rw [Pullback.lift_mk, hm, map_zero]))
  · obtain ⟨m, rfl⟩ := Pullback.mk_surjective hf x
    exact (Pullback.mk_eq_zero_iff hf).mpr (h2 m (by rwa [Pullback.lift_mk] at hx))
  · obtain ⟨m, rfl⟩ := h1 y
    exact ⟨Pullback.mk f M m, Pullback.lift_mk l m⟩

/-- A linear map from `M` to a module over an `A`-algebra `B`, as a semilinear map along `A → B`. -/
@[expose] def semilinearOfAlgebra [Algebra A B] {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module B N] [IsScalarTower A B N] (l : M →ₗ[A] N) : M →ₛₗ[algebraMap A B] N where
  toFun := l
  map_add' := l.map_add
  map_smul' a m := by rw [l.map_smul, algebraMap_smul]

/-- **Comparison with Mathlib.** For an algebra `B` over `A` the base change maps are those of Mathlib's `IsBaseChange`. -/
theorem isBaseChangeMap_iff_isBaseChange [Algebra A B] {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] (l : M →ₗ[A] N) :
    IsBaseChangeMap (algebraMap A B) (semilinearOfAlgebra (B := B) l) ↔ IsBaseChange B l := by
  let : Module A (Pullback (algebraMap A B) M) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B (Pullback (algebraMap A B) M) := .of_algebraMap_smul fun _ _ ↦ rfl
  let j : M →ₗ[A] Pullback (algebraMap A B) M :=
    { toFun := Pullback.mk _ M, map_add' := map_add _, map_smul' := fun a m ↦ Pullback.mk_smul _ a m }
  -- the pullback is a base change in the sense of Mathlib
  have hj : IsBaseChange B j := by
    let k := Pullback.lift (semilinearOfAlgebra (B := B) (TensorProduct.mk A B M 1))
    let k' := (TensorProduct.isBaseChange A M B).lift j
    have hk : k ∘ₗ k' = LinearMap.id := (TensorProduct.isBaseChange A M B).algHom_ext _ _ fun m ↦
      (congrArg k ((TensorProduct.isBaseChange A M B).lift_eq j m)).trans (Pullback.lift_mk _ m)
    have hk' : k' ∘ₗ k = LinearMap.id := Pullback.hom_ext fun m ↦
      (congrArg k' (Pullback.lift_mk _ m)).trans ((TensorProduct.isBaseChange A M B).lift_eq j m)
    exact .of_equiv (LinearEquiv.ofLinearMap k' k hk' hk) fun m ↦ (TensorProduct.isBaseChange A M B).lift_eq j m
  have h1 : (Pullback.lift (semilinearOfAlgebra (B := B) l)).restrictScalars A ∘ₗ j = l :=
    LinearMap.ext fun m ↦ Pullback.lift_mk _ m
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact .of_equiv ((hj.equiv).trans (LinearEquiv.ofBijective _ h)) fun m ↦ by
      rw [LinearEquiv.trans_apply, hj.equiv_tmul, one_smul]
      exact Pullback.lift_mk _ m
  · have h2 : Pullback.lift (semilinearOfAlgebra (B := B) l) = (hj.equiv.symm.trans h.equiv).toLinearMap :=
      hj.algHom_ext _ _ fun m ↦ (Pullback.lift_mk _ m).trans (by simp; rfl)
    rw [IsBaseChangeMap, h2]
    exact (hj.equiv.symm.trans h.equiv).bijective

end TauCeti
