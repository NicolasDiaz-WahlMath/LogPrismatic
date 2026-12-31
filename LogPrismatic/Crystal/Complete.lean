/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.BaseChange
public import LogPrismatic.Pullback.Quotient
public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.Algebra.Category.ModuleCat.Tower.Projective
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Finite projective modules over a complete ring and their reductions

Let `A` be a ring that is complete for an ideal `I`. A finite projective module `P` over `A` is the limit of the `P / I ^ n P`, and every
compatible system of finite projective modules over the `A / I ^ n` is the system of reductions of such a `P` (`proofs.md`, 5.8). The
system is a crystal on `ℕᵒᵖ` over the functor `n ↦ A / I ^ n`.

## Main definitions

* `AdicQuotients I B`: the functor `B` on `ℕᵒᵖ` is `n ↦ A / I ^ n`.
* `AdicQuotients.Reductions`: the system `G` consists of the reductions of `P`.

## Main results

* `AdicQuotients.Reductions.existsUnique`: a complete module is the limit of its reductions.
* `AdicQuotients.exists_reductions`: a system of finite projective modules comes from a finite projective module.

## Tau Ceti

The existence of `P` is deduced from Tau Ceti's `ModuleTower.IsAdicSystem.projective_lim` ([Stacks, Tag 0D4B]).
-/

public section

open CategoryTheory Opposite

namespace TauCeti

universe u

variable {A : Type u} [CommRing A]

/-- The functor `B` on `ℕᵒᵖ` is the functor `n ↦ A / I ^ n`. -/
structure AdicQuotients (I : Ideal A) (B : ℕᵒᵖ ⥤ CommRingCat.{u}) where
  /-- The quotient maps. -/
  q : ∀ n, A →+* B.obj n
  comp : ∀ {n m} (e : n ⟶ m), (B.map e).hom.comp (q n) = q m
  surjective : ∀ n, Function.Surjective (q n)
  ker : ∀ n, RingHom.ker (q n) = I ^ n.unop

namespace AdicQuotients

variable {I : Ideal A} {B : ℕᵒᵖ ⥤ CommRingCat.{u}} (Q : AdicQuotients I B) (G : OModule B)

/-- The module `G n` over `A / I ^ n` is the reduction of `P` for every `n`. -/
structure Reductions (P : Type u) [AddCommGroup P] [Module A P] where
  /-- The quotient maps. -/
  ρ : ∀ n, P →ₛₗ[Q.q n] G.obj n
  map_ρ : ∀ {n m} (e : n ⟶ m) (x : P), G.map e (ρ n x) = ρ m x
  isBaseChangeMap : ∀ n, IsBaseChangeMap (Q.q n) (ρ n)

variable {Q G}

/-- **A complete module is the limit of its reductions.** -/
theorem Reductions.existsUnique {P : Type u} [AddCommGroup P] [Module A P] [IsAdicComplete I P] (R : Q.Reductions G P)
    (y : ∀ n, G.obj n) (hy : ∀ {n m} (e : n ⟶ m), G.map e (y n) = y m) : ∃! x, ∀ n, R.ρ n x = y n := by
  have h1 (n : ℕ) := (isBaseChangeMap_iff_of_surjective (Q.surjective (op n))).mp (R.isBaseChangeMap (op n))
  choose f hf using fun n ↦ (h1 n).1 (y (op n))
  have h2 {n : ℕ} {x x' : P} (h : R.ρ (op n) x = R.ρ (op n) x') : x ≡ x' [SMOD (I ^ n • ⊤ : Submodule A P)] := by
    refine SModEq.sub_mem.mpr ?_
    have := (h1 n).2 (x - x') (by rw [map_sub, h, sub_self])
    rwa [Q.ker] at this
  have h3 {n : ℕ} {x x' : P} (h : x ≡ x' [SMOD (I ^ n • ⊤ : Submodule A P)]) : R.ρ (op n) x = R.ρ (op n) x' := by
    have h4 := SModEq.sub_mem.mp h
    have h5 : R.ρ (op n) (x - x') = 0 := by
      refine Submodule.smul_induction_on (p := fun m ↦ R.ρ (op n) m = 0) h4 (fun r hr m _ ↦ ?_) fun x y hx hy ↦ ?_
      · rw [map_smulₛₗ, (RingHom.mem_ker (f := Q.q (op n))).mp ((Q.ker (op n)).ge hr), zero_smul]
      · rw [map_add, hx, hy, add_zero]
    rwa [map_sub, sub_eq_zero] at h5
  obtain ⟨x, hx⟩ := IsPrecomplete.prec (I := I) (M := P) inferInstance (f := f) fun {m n} hmn ↦ h2 (by
    rw [hf, ← R.map_ρ (homOfLE hmn).op, hf, hy])
  refine ⟨x, fun ⟨n⟩ ↦ (h3 (hx n)).symm.trans (hf n), fun x' hx' ↦ ?_⟩
  refine sub_eq_zero.mp (IsHausdorff.haus (I := I) (M := P) inferInstance _ fun n ↦ ?_)
  exact SModEq.sub_mem.mpr (by
    rw [sub_zero]
    exact SModEq.sub_mem.mp (h2 ((hx' (op n)).trans ((hf n).symm.trans (h3 (hx n))))))

/-- An element of a complete module is determined by its reductions. -/
theorem Reductions.ext {P : Type u} [AddCommGroup P] [Module A P] [IsAdicComplete I P] (R : Q.Reductions G P) {x x' : P}
    (h : ∀ n, R.ρ n x = R.ρ n x') : x = x' :=
  (R.existsUnique (fun n ↦ R.ρ n x') fun e ↦ R.map_ρ e x').unique h fun _ ↦ rfl

variable (Q G)

/-- The system `G`, shifted by one, as a tower of modules over `A`. -/
private noncomputable def tower : ModuleTower.{u} A where
  obj n := ModuleCat.of A (Restrict (Q.q (op (n.unop + 1))) (G.obj (op (n.unop + 1))))
  map {n m} e := ModuleCat.ofHom
    { toFun := fun x ↦ G.map (homOfLE (Nat.succ_le_succ (leOfHom e.unop))).op x
      map_add' := fun x y ↦ map_add (G.map _) x y
      map_smul' := fun a x ↦ by
        refine (map_smulₛₗ (G.map (homOfLE (Nat.succ_le_succ (leOfHom e.unop))).op) (Q.q _ a) x).trans ?_
        exact congrArg (· • _) (RingHom.congr_fun (Q.comp _) a) }
  map_id n := ModuleCat.hom_ext (LinearMap.ext fun x ↦ G.map_id _ x)
  map_comp e e' := ModuleCat.hom_ext (LinearMap.ext fun x ↦ G.map_comp (homOfLE (Nat.succ_le_succ (leOfHom e.unop))).op
    (homOfLE (Nat.succ_le_succ (leOfHom e'.unop))).op x)

variable {G}

/-- **Lifting of finite projective modules** (`proofs.md`, 5.8). -/
theorem exists_reductions [IsAdicComplete I A] (hG : G.IsVectorBundle) : ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P)
    (_ : Q.Reductions G P), Module.Finite A P ∧ Module.Projective A P := by
  let F := Q.tower G
  have h1 (n : ℕ) (x : G.obj (op (n + 1 + 1))) : F.transition n x = G.map (homOfLE (Nat.le_succ (n + 1))).op x := by
    rw [ModuleTower.transition_def]; rfl
  have h2 (n : ℕ) := (isBaseChangeMap_iff_of_surjective (f := (B.map (homOfLE (Nat.le_succ (n + 1))).op).hom) (fun b ↦ by
    obtain ⟨a, rfl⟩ := Q.surjective _ b
    exact ⟨Q.q _ a, RingHom.congr_fun (Q.comp _) a⟩)).mp (hG.isCrystal (homOfLE (Nat.le_succ (n + 1))).op)
  have hF : F.IsAdicSystem I := by
    refine ⟨fun n y ↦ ?_, fun n ↦ le_antisymm (fun x hx ↦ ?_) (Submodule.smul_le.mpr fun a ha x _ ↦ ?_)⟩
    · obtain ⟨x, hx⟩ := (h2 n).1 y
      exact ⟨x, (h1 n x).trans hx⟩
    · have h3 := (h2 n).2 x ((h1 n x).symm.trans hx)
      let T : Submodule A (F.obj (op (n + 1))) := I ^ (n + 1) • ⊤
      change x ∈ T
      refine Submodule.smul_induction_on (M := G.obj (op (n + 1 + 1))) (p := fun x ↦ @Membership.mem (F.obj (op (n + 1))) _ _ T x) h3 (fun b hb m _ ↦ ?_) fun x y hx hy ↦ T.add_mem hx hy
      obtain ⟨a, rfl⟩ := Q.surjective _ b
      refine Submodule.smul_mem_smul (M := F.obj (op (n + 1))) (r := a) (n := m) ?_ trivial
      rw [← Q.ker (op (n + 1)), RingHom.mem_ker, ← Q.comp (homOfLE (Nat.le_succ (n + 1))).op]
      exact hb
    · refine (h1 n _).trans ?_
      refine (map_smulₛₗ (G.map (homOfLE (Nat.le_succ (n + 1))).op) (Q.q _ a) x).trans ?_
      have h3 : (B.map (homOfLE (Nat.le_succ (n + 1))).op).hom (Q.q _ a) = 0 :=
        (RingHom.congr_fun (Q.comp _) a).trans ((RingHom.mem_ker (f := Q.q (op (n + 1)))).mp ((Q.ker (op (n + 1))).ge ha))
      rw [h3, zero_smul]
      rfl
  have h4 : Module.Finite A (F.obj (op 0)) := by
    have h5 := hG.finite (op 1)
    obtain ⟨s, hs⟩ := h5.fg_top
    refine ⟨s, ?_⟩
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : (x : G.obj (op 1)) ∈ Submodule.span (B.obj (op 1)) (s : Set (G.obj (op 1))) := hs ▸ trivial
    let T : Submodule A (F.obj (op 0)) := Submodule.span A (s : Set (G.obj (op 1)))
    change x ∈ T
    refine Submodule.span_induction (M := G.obj (op 1)) (p := fun x _ ↦ @Membership.mem (F.obj (op 0)) _ _ T x) (fun x hx ↦ Submodule.subset_span hx) T.zero_mem
      (fun x y _ _ hx hy ↦ T.add_mem hx hy) (fun b x _ hx ↦ ?_) hx
    obtain ⟨a, rfl⟩ := Q.surjective _ b
    exact T.smul_mem a hx
  have h5 := hF.finite_lim
  have h6 := hF.projective_lim fun n ↦ by
    have := hG.projective (op (n + 1))
    let σ : B.obj (op (n + 1)) ≃+* A ⧸ I ^ (n + 1) :=
      ((Ideal.quotEquivOfEq (Q.ker (op (n + 1))).symm).trans (RingHom.quotientKerEquivOfSurjective (Q.surjective _))).symm
    have hσ (a : A) : σ (Q.q _ a) = Ideal.Quotient.mk _ a := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    let := RingHomInvPair.of_ringEquiv σ
    let := RingHomInvPair.symm (σ : B.obj (op (n + 1)) →+* A ⧸ I ^ (n + 1)) (σ.symm : A ⧸ I ^ (n + 1) →+* B.obj (op (n + 1)))
    exact Module.Projective.of_equiv (σ := (σ : B.obj (op (n + 1)) →+* A ⧸ I ^ (n + 1))) (σ' := (σ.symm : A ⧸ I ^ (n + 1) →+* B.obj (op (n + 1))))
      (M := G.obj (op (n + 1))) (N := hF.levelModule n)
      { toFun := fun x ↦ x
        invFun := fun x ↦ x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun b x ↦ by
          obtain ⟨a, rfl⟩ := Q.surjective _ b
          change _ = σ (Q.q _ a) • _
          rw [hσ]
          rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let r (n : ℕ) : F.lim →ₛₗ[Q.q (op (n + 1))] G.obj (op (n + 1)) :=
    { toFun := fun x ↦ F.limπ n x
      map_add' := fun x y ↦ map_add (F.limπ n) x y
      map_smul' := fun a x ↦ (F.limπ n).map_smul a x }
  have : IsAdicComplete I F.lim := .of_finite_projective I F.lim
  have hr (n : ℕ) : IsBaseChangeMap (Q.q (op (n + 1))) (r n) := (isBaseChangeMap_iff_of_surjective (Q.surjective _)).mpr
    ⟨F.limπ_surjective hF.transition_surjective n, fun x hx ↦ by
      rw [Q.ker]
      exact (hF.ker_limπ n).le (LinearMap.mem_ker.mpr hx)⟩
  have hr' {m n : ℕ} (h : m ≤ n) (x : F.lim) : G.map (homOfLE (Nat.succ_le_succ h)).op (r n x) = r m x := by
    have h7 := LinearMap.congr_fun (F.transitionOfLE_comp_limπ h) x
    rw [ModuleTower.transitionOfLE_def] at h7
    exact h7
  let ρ (n : ℕᵒᵖ) : F.lim →ₛₗ[Q.q n] G.obj n :=
    { toFun := fun x ↦ G.map (homOfLE (Nat.le_succ n.unop)).op (r n.unop x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun a x ↦ by
        rw [map_smulₛₗ, map_smulₛₗ, ← RingHom.comp_apply, Q.comp] }
  refine ⟨F.lim, inferInstance, inferInstance, ⟨ρ, fun {n m} e x ↦ ?_, fun n ↦ ?_⟩, h5, h6⟩
  · change G.map e (G.map _ _) = G.map _ _
    rw [← hr' (leOfHom e.unop), ← G.map_comp, ← G.map_comp]
    exact congrArg (fun k ↦ G.map k (r n.unop x)) (Subsingleton.elim _ _)
  · exact ((hr n.unop).trans_iff (Q.comp _) (l' := G.map (homOfLE (Nat.le_succ n.unop)).op) fun _ ↦ rfl).mpr (hG.isCrystal _)

end AdicQuotients

end TauCeti
