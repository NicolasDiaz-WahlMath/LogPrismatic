/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Pullback.Quotient

/-!
# Modules over finite products of rings

Let `b i : B → B' i` be finitely many ring maps that identify `B` with the product of the `B' i`. Then a module over `B` is the same as a family
of modules over the `B' i` (`proofs.md`, 11.7).

## Main definitions

* `PiAlong b N`: the product of modules `N i` over `B' i`, as a module over `B`.

## Main results

* `IsBaseChangeMap.bijective_pi`: a module is the product of its base changes to the factors.
* `isBaseChangeMap_of_bijective_pi`: the base change of a product to a factor is the factor.
* `IsBaseChangeMap.of_pi`: base change maps can be checked on the factors.
* `finite_projective_of_pi`: finite projective modules can be checked on the factors.

Suitable for Mathlib.
-/

@[expose] public section

namespace TauCeti

variable {ι : Type*} {B : Type*} {B' : ι → Type*} [CommRing B] [∀ i, CommRing (B' i)] {b : ∀ i, B →+* B' i}

/-- The idempotents of a product decomposition. -/
theorem exists_idempotents [Fintype ι] [DecidableEq ι] (hb : Function.Bijective fun (x : B) i ↦ b i x) :
    ∃ e : ι → B, ∑ i, e i = 1 ∧ (∀ i, b i (e i) = 1) ∧ ∀ i j, i ≠ j → b i (e j) = 0 := by
  choose e he using fun j ↦ hb.2 (Pi.single j 1)
  have h1 (i j : ι) : b i (e j) = (Pi.single j 1 : ∀ i, B' i) i := congrFun (he j) i
  refine ⟨e, hb.1 (funext fun i ↦ ?_), fun i ↦ by rw [h1, Pi.single_eq_same], fun i j hij ↦ by rw [h1, Pi.single_eq_of_ne hij]⟩
  change b i (∑ j, e j) = b i 1
  rw [map_sum, map_one, Finset.sum_eq_single i (fun j _ hj ↦ by rw [h1, Pi.single_eq_of_ne hj.symm]) fun h ↦ (h (Finset.mem_univ i)).elim,
    h1, Pi.single_eq_same]

theorem surjective_of_bijective_pi (hb : Function.Bijective fun (x : B) i ↦ b i x) (i : ι) : Function.Surjective (b i) := fun y ↦ by
  classical
  obtain ⟨x, hx⟩ := hb.2 (Pi.single i y)
  exact ⟨x, (congrFun hx i).trans (Pi.single_eq_same i y)⟩

variable [Finite ι] {Q : Type*} [AddCommGroup Q] [Module B Q] {Q' : ι → Type*} [∀ i, AddCommGroup (Q' i)] [∀ i, Module (B' i) (Q' i)]
  {l : ∀ i, Q →ₛₗ[b i] Q' i}

/-- **A module over a finite product of rings is the product of its base changes to the factors.** -/
theorem IsBaseChangeMap.bijective_pi (hb : Function.Bijective fun (x : B) i ↦ b i x) (hl : ∀ i, IsBaseChangeMap (b i) (l i)) :
    Function.Bijective fun (x : Q) i ↦ l i x := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨e, h1, h2, h3⟩ := exists_idempotents hb
  have H (i : ι) := (isBaseChangeMap_iff_of_surjective (surjective_of_bijective_pi hb i)).mp (hl i)
  constructor
  · intro x y hxy
    rw [← sub_eq_zero, ← one_smul B (x - y), ← h1, Finset.sum_smul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h4 : x - y ∈ RingHom.ker (b i) • (⊤ : Submodule B Q) := (H i).2 _ (by rw [map_sub, sub_eq_zero]; exact congrFun hxy i)
    refine Submodule.smul_induction_on h4 (fun r hr m _ ↦ ?_) fun x y hx hy ↦ by rw [smul_add, hx, hy, add_zero]
    have h5 : e i * r = 0 := hb.1 (funext fun j ↦ by
      change b j (e i * r) = b j 0
      rw [map_mul, map_zero]
      obtain rfl | hij := eq_or_ne j i
      · rw [RingHom.mem_ker.mp hr, mul_zero]
      · rw [h3 j i hij, zero_mul])
    rw [← mul_smul, h5, zero_smul]
  · intro y
    choose x hx using fun i ↦ (H i).1 (y i)
    refine ⟨∑ i, e i • x i, funext fun i ↦ ?_⟩
    change l i _ = y i
    rw [map_sum, Finset.sum_eq_single i (fun j _ hj ↦ by rw [map_smulₛₗ, h3 i j hj.symm, zero_smul]) fun h ↦ (h (Finset.mem_univ i)).elim,
      map_smulₛₗ, h2, one_smul, hx]

/-- **The base change of a product to a factor is the factor.** -/
theorem isBaseChangeMap_of_bijective_pi (hb : Function.Bijective fun (x : B) i ↦ b i x) (hl : Function.Bijective fun (x : Q) i ↦ l i x) (i : ι) :
    IsBaseChangeMap (b i) (l i) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨e, -, h2, h3⟩ := exists_idempotents hb
  refine (isBaseChangeMap_iff_of_surjective (surjective_of_bijective_pi hb i)).mpr ⟨fun y ↦ ?_, fun m hm ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hl.2 (Pi.single i y)
    exact ⟨x, (congrFun hx i).trans (Pi.single_eq_same i y)⟩
  · have h4 : m = (1 - e i) • m := hl.1 (funext fun j ↦ by
      change l j m = l j _
      rw [map_smulₛₗ, map_sub, map_one]
      obtain rfl | hij := eq_or_ne j i
      · rw [h2, sub_self, zero_smul, hm]
      · rw [h3 j i hij, sub_zero, one_smul])
    rw [h4]
    exact Submodule.smul_mem_smul (by rw [RingHom.mem_ker, map_sub, map_one, h2, sub_self]) Submodule.mem_top

/-- **Base change maps can be checked on the factors** of a finite product of rings. -/
theorem IsBaseChangeMap.of_pi (hb : Function.Bijective fun (x : B) i ↦ b i x) (hl : ∀ i, IsBaseChangeMap (b i) (l i)) {A M : Type*}
    [CommRing A] [AddCommGroup M] [Module A M] {f : A →+* B} {c : ∀ i, A →+* B' i} (hc : ∀ i, (b i).comp f = c i) {m : M →ₛₗ[f] Q}
    {n : ∀ i, M →ₛₗ[c i] Q' i} (hn : ∀ i, IsBaseChangeMap (c i) (n i)) (h : ∀ i x, n i x = l i (m x)) : IsBaseChangeMap f m := by
  let n' (i : ι) : Pullback f M →ₛₗ[b i] Q' i := (l i).comp (Pullback.lift m)
  have h1 (i : ι) : IsBaseChangeMap (b i) (n' i) :=
    (isBaseChangeMap_mk.trans_iff (hc i) fun x ↦ (h i x).trans (congrArg (l i) (Pullback.lift_mk m x).symm)).mp (hn i)
  exact (Function.Bijective.of_comp_iff' (IsBaseChangeMap.bijective_pi hb hl) _).mp (IsBaseChangeMap.bijective_pi hb h1)

/-- **Finite projective modules can be checked on the factors** of a finite product of rings. -/
theorem finite_projective_of_pi (hb : Function.Bijective fun (x : B) i ↦ b i x) (hl : ∀ i, IsBaseChangeMap (b i) (l i))
    [∀ i, Module.Finite (B' i) (Q' i)] [∀ i, Module.Projective (B' i) (Q' i)] : Module.Finite B Q ∧ Module.Projective B Q := by
  classical
  let (i : ι) : Algebra B (B' i) := (b i).toAlgebra
  let (i : ι) : Module B (Q' i) := Module.compHom (Q' i) (b i)
  have (i : ι) : IsScalarTower B (B' i) (Q' i) := ⟨fun x y z ↦ mul_smul (b i x) y z⟩
  have hp (i : ι) : Module.Projective B (B' i) := by
    let e : B ≃ₗ[B] ∀ i, B' i := .ofBijective (LinearMap.pi fun i ↦ Algebra.linearMap B (B' i)) hb
    have : Module.Projective B (∀ i, B' i) := .of_equiv e
    exact .of_split (LinearMap.single B B' i) (LinearMap.proj i) (LinearMap.ext fun x ↦ Pi.single_eq_same i x)
  have hf (i : ι) : Module.Finite B (B' i) := .of_surjective (Algebra.linearMap B (B' i)) (surjective_of_bijective_pi hb i)
  have hp' (i : ι) : Module.Projective B (Q' i) := .trans B (B' i) (Q' i)
  have hf' (i : ι) : Module.Finite B (Q' i) := .trans (B' i) (Q' i)
  let e : Q ≃ₗ[B] ∀ i, Q' i := .ofBijective (LinearMap.pi fun i ↦ { toFun := l i, map_add' := map_add _, map_smul' := fun x y ↦ map_smulₛₗ (l i) x y })
    (IsBaseChangeMap.bijective_pi hb hl)
  exact ⟨.equiv e.symm, .of_equiv e.symm⟩

/-! ### Products -/

/-- The product of modules `N i` over `B' i`, as a module over `B`. -/
@[nolint unusedArguments]
def PiAlong (_b : ∀ i, B →+* B' i) (N : ι → Type*) : Type _ := ∀ i, N i

namespace PiAlong

variable (b) (N : ι → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module (B' i) (N i)]

instance : AddCommGroup (PiAlong b N) := inferInstanceAs (AddCommGroup (∀ i, N i))

instance : Module B (PiAlong b N) :=
  letI (i : ι) : Module B (N i) := Module.compHom (N i) (b i)
  inferInstanceAs (Module B (∀ i, N i))

/-- The projections. -/
def proj (i : ι) : PiAlong b N →ₛₗ[b i] N i where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Finite ι] in
theorem bijective_proj : Function.Bijective fun (x : PiAlong b N) i ↦ proj b N i x := Function.bijective_id

end PiAlong

end TauCeti
