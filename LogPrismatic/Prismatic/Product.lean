/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Bounded
public import TauCeti.RingTheory.DeltaRing.Pi
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Finite products of prisms

The product of finitely many prisms `(A i, I i)` is the prism `(∏ A i, ∏ I i)`. It is bounded if all factors are, and it is the
product in the category of prisms. For the empty family this is the zero ring, which is the final object. This is `proofs.md`, 5.4.

## Main definitions

* `TauCeti.Prism.pi`: the product.
* `TauCeti.Prism.piEval`, `TauCeti.Prism.piLift`: the projections, and the map into the product given by its components.

## Main results

* `TauCeti.invertible_pi`: a finite product of invertible ideals is invertible.
* `TauCeti.Prism.IsBounded.pi`.

## Tau Ceti

Roadmap PrismaticCohomology, §1.1. `invertible_pi` is a general statement on invertible modules, suitable for Mathlib.
-/

public section

universe u

open scoped TensorProduct

namespace TauCeti

section Invertible

variable {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] {I : ∀ i, Ideal (A i)}

/-- The inclusion of a factor. -/
private def piSingle [DecidableEq ι] (i : ι) : I i →+ Ideal.pi I where
  toFun y := ⟨Pi.single i y.1, Ideal.single_mem_pi y.2⟩
  map_zero' := Subtype.ext (Pi.single_zero i)
  map_add' y z := Subtype.ext (Pi.single_add i y.1 z.1)

/-- The projection to a factor. -/
private def piProj (i : ι) : Ideal.pi I →+ I i where
  toFun x := ⟨x.1 i, x.2 i⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem piSingle_smul [DecidableEq ι] (i : ι) (a : ∀ i, A i) (y : I i) :
    piSingle i (a i • y) = a • piSingle i y := by
  refine Subtype.ext (funext fun j ↦ ?_)
  change Pi.single i (a i * y.1) j = a j * Pi.single i y.1 j
  obtain rfl | hj := eq_or_ne j i
  · simp
  · simp [hj]

private theorem piSingle_piProj [DecidableEq ι] (i : ι) (x : Ideal.pi I) :
    piSingle i (piProj i x) = (Pi.single i 1 : ∀ i, A i) • x := by
  refine Subtype.ext (funext fun j ↦ ?_)
  change Pi.single i (x.1 i) j = (Pi.single i 1 : ∀ i, A i) j * x.1 j
  obtain rfl | hj := eq_or_ne j i
  · simp
  · simp [hj]

/-- The component of a linear form. -/
private def dualProj [DecidableEq ι] (i : ι) : Module.Dual (∀ i, A i) (Ideal.pi I) →+ Module.Dual (A i) (I i) where
  toFun f :=
    { toFun := fun y ↦ f (piSingle i y) i
      map_add' := fun y z ↦ by rw [map_add, map_add, Pi.add_apply]
      map_smul' := fun a y ↦ by
        have h := piSingle_smul i (Pi.single i a : ∀ i, A i) y
        rw [Pi.single_eq_same] at h
        rw [h, map_smul, Pi.smul_apply', Pi.single_eq_same, RingHom.id_apply] }
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The linear form with one component. -/
private def dualSingle [DecidableEq ι] (i : ι) : Module.Dual (A i) (I i) →+ Module.Dual (∀ i, A i) (Ideal.pi I) where
  toFun g :=
    { toFun := fun x ↦ Pi.single i (g (piProj i x))
      map_add' := fun x y ↦ by rw [map_add, map_add, Pi.single_add]
      map_smul' := fun a x ↦ by
        have h : piProj i (a • x) = a i • piProj i x := rfl
        rw [h, map_smul, RingHom.id_apply]
        refine funext fun j ↦ ?_
        change Pi.single i (a i * g (piProj i x)) j = a j * Pi.single i (g (piProj i x)) j
        obtain rfl | hj := eq_or_ne j i
        · simp
        · simp [hj] }
  map_zero' := LinearMap.ext fun _ ↦ Pi.single_zero i
  map_add' _ _ := LinearMap.ext fun _ ↦ Pi.single_add i _ _

/-- The component of a tensor. -/
private def tensorProj [DecidableEq ι] (i : ι) :
    Module.Dual (∀ i, A i) (Ideal.pi I) ⊗[∀ i, A i] Ideal.pi I →+ Module.Dual (A i) (I i) ⊗[A i] I i :=
  TensorProduct.liftAddHom
    { toFun := fun f ↦ (TensorProduct.mk (A i) _ _ (dualProj i f)).toAddMonoidHom.comp (piProj i)
      map_zero' := by ext; simp
      map_add' := fun f g ↦ by ext; simp }
    fun a f x ↦ by
      have h1 : dualProj i (a • f) = a i • dualProj i f := rfl
      have h2 : piProj i (a • x) = a i • piProj i x := rfl
      change dualProj i (a • f) ⊗ₜ piProj i x = dualProj i f ⊗ₜ piProj i (a • x)
      rw [h1, h2, TensorProduct.smul_tmul]

/-- The tensor with one component. -/
private def tensorSingle [DecidableEq ι] (i : ι) :
    Module.Dual (A i) (I i) ⊗[A i] I i →+ Module.Dual (∀ i, A i) (Ideal.pi I) ⊗[∀ i, A i] Ideal.pi I :=
  TensorProduct.liftAddHom
    { toFun := fun g ↦ (TensorProduct.mk (∀ i, A i) _ _ (dualSingle i g)).toAddMonoidHom.comp (piSingle i)
      map_zero' := by ext; simp
      map_add' := fun f g ↦ by ext; simp }
    fun a g y ↦ by
      have h := piSingle_smul i (Pi.single i a : ∀ i, A i) y
      rw [Pi.single_eq_same] at h
      have h1 : dualSingle i (a • g) = (Pi.single i a : ∀ i, A i) • dualSingle i g := LinearMap.ext fun x ↦
        Pi.single_mul i a (g (piProj i x))
      change dualSingle i (a • g) ⊗ₜ piSingle i y = dualSingle i g ⊗ₜ piSingle i (a • y)
      rw [h, h1, TensorProduct.smul_tmul]

private theorem tensorSingle_tensorProj [DecidableEq ι] (i : ι)
    (t : Module.Dual (∀ i, A i) (Ideal.pi I) ⊗[∀ i, A i] Ideal.pi I) :
    tensorSingle i (tensorProj i t) = (Pi.single i 1 : ∀ i, A i) • t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | tmul f x =>
    change dualSingle i (dualProj i f) ⊗ₜ piSingle i (piProj i x) = _
    have h : dualSingle i (dualProj i f) = (Pi.single i 1 : ∀ i, A i) • f := LinearMap.ext fun z ↦ by
      change Pi.single i (f (piSingle i (piProj i z)) i) = (Pi.single i 1 : ∀ i, A i) • f z
      rw [piSingle_piProj, map_smul]
      refine funext fun j ↦ ?_
      obtain rfl | hj := eq_or_ne j i
      · simp
      · simp [hj]
    have h1 : (Pi.single i 1 * Pi.single i 1 : ∀ i, A i) = Pi.single i 1 := by rw [← Pi.single_mul, mul_one]
    rw [h, piSingle_piProj, ← TensorProduct.smul_tmul, smul_smul, h1, TensorProduct.smul_tmul']

private theorem contractLeft_tensorProj [DecidableEq ι] (i : ι)
    (t : Module.Dual (∀ i, A i) (Ideal.pi I) ⊗[∀ i, A i] Ideal.pi I) :
    contractLeft (A i) (I i) (tensorProj i t) = contractLeft (∀ i, A i) (Ideal.pi I) t i := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Pi.add_apply]
  | tmul f x =>
    change f (piSingle i (piProj i x)) i = f x i
    rw [piSingle_piProj, map_smul]
    simp

private theorem contractLeft_tensorSingle [DecidableEq ι] (i : ι) (t : Module.Dual (A i) (I i) ⊗[A i] I i) :
    contractLeft (∀ i, A i) (Ideal.pi I) (tensorSingle i t) = Pi.single i (contractLeft (A i) (I i) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Pi.single_add]
  | tmul g y =>
    change Pi.single i (g (piProj i (piSingle i y))) = Pi.single i (g y)
    congr 2
    exact Subtype.ext (Pi.single_eq_same i y.1)

/-- **A finite product of invertible ideals is invertible.** -/
theorem invertible_pi [Finite ι] (h : ∀ i, Module.Invertible (A i) (I i)) : Module.Invertible (∀ i, A i) (Ideal.pi I) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨(injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_, fun a ↦ ?_⟩
  · have h1 (i : ι) : (Pi.single i 1 : ∀ i, A i) • t = 0 := by
      rw [← tensorSingle_tensorProj, (h i).bijective.1 ((contractLeft_tensorProj i t).trans
        ((congrFun ht i).trans (map_zero _).symm)), map_zero]
    rw [← one_smul (∀ i, A i) t, ← Finset.univ_sum_single (1 : ∀ i, A i), Finset.sum_smul]
    exact Finset.sum_eq_zero fun i _ ↦ h1 i
  · choose t ht using fun i ↦ (h i).bijective.2 (a i)
    refine ⟨∑ i, tensorSingle i (t i), ?_⟩
    rw [map_sum]
    simp only [contractLeft_tensorSingle, ht, Finset.univ_sum_single]

end Invertible

namespace Prism

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, DeltaRing p (A i)]

section

variable [Finite ι] (P : ∀ i, Prism p (A i))

omit [Finite ι] in
theorem map_eval_pi (I : ∀ i, Ideal (A i)) (i : ι) : (Ideal.pi I).map (Pi.evalRingHom A i) = I i := by
  classical
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ hx i) fun y hy ↦ ?_
  have h := Ideal.mem_map_of_mem (Pi.evalRingHom A i) (Ideal.single_mem_pi (I := I) hy)
  rwa [Pi.evalRingHom_apply, Pi.single_eq_same] at h

/-- **The product of finitely many prisms.** -/
@[expose] noncomputable def pi : Prism p (∀ i, A i) where
  ideal := Ideal.pi fun i ↦ (P i).ideal
  invertible := invertible_pi fun i ↦ (P i).invertible
  isDerivedComplete := by
    let (i : ι) : Algebra (∀ i, A i) (A i) := (Pi.evalRingHom A i).toAlgebra
    have h (i : ι) : IsDerivedComplete (Ideal.span {(p : ∀ i, A i)} ⊔ Ideal.pi fun i ↦ (P i).ideal) (A i) := by
      refine (isDerivedComplete_map_iff (S := A i)).mp ?_
      have h1 : (Ideal.span {(p : ∀ i, A i)} ⊔ Ideal.pi fun i ↦ (P i).ideal).map (algebraMap (∀ i, A i) (A i)) =
          Ideal.span {(p : A i)} ⊔ (P i).ideal := by
        rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
        exact congrArg _ (map_eval_pi _ i)
      rw [h1]
      exact (P i).isDerivedComplete
    exact (IsDerivedComplete.pi h).of_linearEquiv
      { toFun := id, invFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  natCast_mem_sup := by
    classical
    have := Fintype.ofFinite ι
    have h (i : ι) : ∃ x ∈ (P i).ideal, ∃ y ∈ (P i).ideal.map (frobenius p (A i)), x + y = p :=
      Submodule.mem_sup.mp (P i).natCast_mem_sup
    choose x hx y hy hxy using h
    refine Submodule.mem_sup.mpr ⟨x, hx, y, ?_, funext hxy⟩
    rw [← Finset.univ_sum_single y]
    refine sum_mem fun i _ ↦ ?_
    have h1 : ∀ y ∈ (P i).ideal.map (frobenius p (A i)),
        Pi.single i y ∈ (Ideal.pi fun i ↦ (P i).ideal).map (frobenius p (∀ i, A i)) := fun y hy ↦ by
      refine Submodule.span_induction (fun y hy ↦ ?_) ?_ (fun y z _ _ hy hz ↦ ?_) (fun a y _ hy ↦ ?_) hy
      · obtain ⟨a, ha, rfl⟩ := hy
        have h2 : (Pi.single i (frobenius p (A i) a) : ∀ i, A i) =
            Pi.single i 1 * frobenius p (∀ i, A i) (Pi.single i a) := funext fun j ↦ by
          rw [Pi.mul_apply, pi_frobenius_apply]
          obtain rfl | hj := eq_or_ne j i
          · simp
          · simp [hj]
        rw [h2]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.single_mem_pi ha))
      · rw [Pi.single_zero]; exact zero_mem _
      · rw [Pi.single_add]; exact add_mem hy hz
      · rw [smul_eq_mul, Pi.single_mul]; exact Ideal.mul_mem_left _ _ hy
    exact h1 _ (hy i)

theorem ideal_pi : (pi P).ideal = Ideal.pi fun i ↦ (P i).ideal := (rfl)

theorem mem_ideal_pi {x : ∀ i, A i} : x ∈ (pi P).ideal ↔ ∀ i, x i ∈ (P i).ideal := Iff.rfl

/-- The projections of a product of prisms. -/
@[expose] noncomputable def piEval (i : ι) : Hom (pi P) (P i) where
  toRingHom := Pi.evalRingHom A i
  isDeltaMap := isDeltaMap_evalRingHom i
  map_ideal_le := by exact (map_eval_pi _ i).le

@[simp]
theorem piEval_toRingHom (i : ι) : (piEval P i).toRingHom = Pi.evalRingHom A i := (rfl)

variable {P}

/-- The map into a product of prisms with given components. -/
@[expose] noncomputable def piLift {C : Type*} [CommRing C] [DeltaRing p C] {R : Prism p C} (f : ∀ i, Hom R (P i)) : Hom R (pi P) where
  toRingHom := RingHom.pi fun i ↦ (f i).toRingHom
  isDeltaMap := IsDeltaMap.pi fun i ↦ (f i).isDeltaMap
  map_ideal_le := Ideal.map_le_iff_le_comap.mpr fun _ hx i ↦ (f i).map_mem hx

@[simp]
theorem piLift_toRingHom {C : Type*} [CommRing C] [DeltaRing p C] {R : Prism p C} (f : ∀ i, Hom R (P i)) :
    (piLift f).toRingHom = RingHom.pi fun i ↦ (f i).toRingHom := (rfl)

/-- **A finite product of bounded prisms is bounded.** -/
theorem IsBounded.pi (h : ∀ i, (P i).IsBounded) : (pi P).IsBounded := by
  have := Fintype.ofFinite ι
  choose c hc using fun i ↦ (P i).isBounded_iff_exists_forall_pow_mul_mem.mp (h i)
  refine (isBounded_iff_exists_forall_pow_mul_mem _).mpr ⟨Finset.univ.sup c, fun m x hx i ↦ ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := c) (Finset.mem_univ i))
  have h1 : ((p : ∀ i, A i) ^ Finset.univ.sup c * x) i = (p : A i) ^ k * ((p : A i) ^ c i * x i) := by
    rw [Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, hk, pow_add]; ring
  rw [h1]
  exact Ideal.mul_mem_left _ _ (hc i m _ (hx i))

/-- A map into a product is flat if and only if its components are. -/
theorem Hom.isFlat_piLift_iff {ι : Type} [Finite ι] {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, DeltaRing p (A i)]
    {P : ∀ i, Prism p (A i)} {C : Type u} [CommRing C] [DeltaRing p C] {R : Prism p C} (hR : R.IsBounded)
    (hP : ∀ i, (P i).IsBounded) (f : ∀ i, Hom R (P i)) : (piLift f).IsFlat ↔ ∀ i, (f i).IsFlat := by
  rw [isFlat_iff_isAdicallyFlat _ hR (.pi hP)]
  refine Iff.trans ?_ (forall_congr' fun i ↦ (isFlat_iff_isAdicallyFlat _ hR (hP i)).symm)
  let (i : ι) : Module C (A i) := Module.compHom _ (f i).toRingHom
  exact isAdicallyFlat_pi_iff (K := R.adicIdeal) (M := A)

/-- An ideal generates the unit ideal of a product if and only if it does so in all factors. -/
theorem Hom.map_piLift_eq_top_iff {C : Type*} [CommRing C] [DeltaRing p C] {R : Prism p C} (f : ∀ i, Hom R (P i))
    (J : Ideal C) : J.map (piLift f).toRingHom = ⊤ ↔ ∀ i, J.map (f i).toRingHom = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (Ideal.map (Pi.evalRingHom A i)) h
    rwa [Ideal.map_map, Ideal.map_top] at h1
  · rw [Ideal.eq_top_iff_one, ← Finset.univ_sum_single (1 : ∀ i, A i)]
    refine sum_mem fun i _ ↦ ?_
    have h1 : ∀ y ∈ J.map (f i).toRingHom, Pi.single i y ∈ J.map (piLift f).toRingHom := fun y hy ↦ by
      refine Submodule.span_induction (fun y hy ↦ ?_) ?_ (fun y z _ _ hy hz ↦ ?_) (fun a y _ hy ↦ ?_) hy
      · obtain ⟨a, ha, rfl⟩ := hy
        have h2 : (Pi.single i ((f i).toRingHom a) : ∀ i, A i) = Pi.single i 1 * (piLift f).toRingHom a := funext fun j ↦ by
          rw [Pi.mul_apply, piLift_toRingHom, RingHom.pi_apply]
          obtain rfl | hj := eq_or_ne j i
          · simp
          · simp [hj]
        rw [h2]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ha)
      · rw [Pi.single_zero]; exact zero_mem _
      · rw [Pi.single_add]; exact add_mem hy hz
      · rw [smul_eq_mul, Pi.single_mul]; exact Ideal.mul_mem_left _ _ hy
    exact h1 _ (by rw [h i]; trivial)

end

end Prism

end TauCeti
