/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module.Basic
public import TauCeti.RingTheory.Flat.CompletelyFlat.Torsion
public import TauCeti.RingTheory.Prismatic.Bounded
public import TauCeti.RingTheory.Prismatic.Flat.Basic
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import TauCeti.Algebra.Homology.BalancedTor.Commutative
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Completely flat algebras over a bounded prism have no `I`-torsion

Let `(A, I)` be a bounded prism and `B` a `δ`-ring over `A` that is derived `(p, I)`-complete and `(p, I)`-completely flat.
Then `B` has no `I`-torsion, so that `(B, I B)` is a prism (Bhatt and Scholze, *Prisms and prismatic cohomology*, Lemma 3.7
(3)). This is `proofs.md`, 2.5 (a). Log structures do not occur.

The proof uses `Tor` only through the injectivity of two maps. Let `x = p`, let `x ^ c` kill the `x`-power torsion of `A / I`,
and `J = {a | x ^ c * a ∈ I}`. The kernel of `J ⊗ B → B` is divisible by `x`, because `J + x A → A` stays injective after `⊗ B`.
Hence so is the kernel of `I ⊗ B → B`, because `I → J` stays injective. A homomorphism from a module divisible by `x` to `B` is
zero, since `B` is derived `x`-complete.

## Main results

* `TauCeti.eq_zero_of_isCompletelyFlatModule`: the statement for modules over any ring.
* `TauCeti.Prism.IsBounded.eq_zero_of_isCompletelyFlatModule`: the statement for prisms.
* `TauCeti.Prism.flatBaseChange`: the prism `(B, I B)`.

## Tau Ceti

Used in the roadmap PrismaticCohomologyPartIV, §8.8. The hypothesis `ht` of `TauCeti.Prism.baseChange` is what is proved here.
-/

public section

universe u

open CategoryTheory TauCeti.DerivedDeRham

open scoped TensorProduct Pointwise

namespace TauCeti

section Module

variable {A : Type u} [CommRing A]

/-- An injective map whose cokernel is killed by a power of `K` stays injective after the tensor product with a
`K`-completely flat module. -/
theorem rTensor_injective_of_isCompletelyFlatModule {K : Ideal A} {M : Type u} [AddCommGroup M] [Module A M]
    (hM : IsCompletelyFlatModule A K (ModuleCat.of A M)) {X Y : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y]
    [Module A Y] {f : X →ₗ[A] Y} (hf : Function.Injective f) (n : ℕ)
    (h : ∀ r ∈ K ^ n, ∀ y, r • y ∈ LinearMap.range f) : Function.Injective (f.rTensor M) := by
  have hS : (ModuleCat.shortComplexOfCompEqZero f (LinearMap.range f).mkQ
      (LinearMap.range_le_ker_iff.mp (Submodule.ker_mkQ _).ge)).ShortExact :=
    ModuleCat.shortComplex_shortExact _ (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)) hf (Submodule.mkQ_surjective _)
  refine hS.rTensor_injective_of_isZero_Tor_one (ModuleCat.of A M) ?_
  refine Limits.IsZero.of_iso (hM.isZero_Tor_of_primaryComponent_eq_top (N := ModuleCat.of A (Y ⧸ LinearMap.range f)) ?_
    one_pos) (((torSwapIso A 1).app _).app _)
  refine K.primaryComponent_eq_top_of_le_annihilator (n := n) fun r hr ↦ Module.mem_annihilator.mpr fun y ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (h r hr y)

variable (I : Ideal A) (x : A) (M : Type u) [AddCommGroup M] [Module A M]

/-- The kernel of `I ⊗ M → M`. -/
private noncomputable def tensorKer : Submodule A (I ⊗[A] M) := LinearMap.ker (I.subtype.rTensor M)

variable {I x M}

/-- If `J` contains every `a` with `x * a ∈ J`, then the kernel of `J ⊗ M → M` is divisible by `x`. -/
private theorem tensorKer_le_smul {J : Ideal A} (hJ : ∀ a, x * a ∈ J → a ∈ J)
    (hinj : Function.Injective ((J ⊔ Ideal.span {x}).subtype.rTensor M)) {y : J ⊗[A] M} (hy : y ∈ tensorKer J M) :
    ∃ z ∈ tensorKer J M, y = x • z := by
  -- The exact sequence `0 → J → J × A → J + x A → 0` with `a ↦ (-x a, a)`.
  let κ : J →ₗ[A] J × A := (-x • LinearMap.id).prod J.subtype
  let σ : J × A →ₗ[A] ↥(J ⊔ Ideal.span {x}) :=
    (Submodule.inclusion le_sup_left).coprod
      (LinearMap.toSpanSingleton A _ ⟨x, Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)⟩)
  have hσ (q : J × A) : (σ q : A) = q.1 + q.2 * x := rfl
  have hσs : Function.Surjective σ := fun ⟨b, hb⟩ ↦ by
    obtain ⟨j, hj, k, hk, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hk
    exact ⟨(⟨j, hj⟩, a), Subtype.ext (hσ _)⟩
  have hex : Function.Exact κ σ := fun ⟨j, a⟩ ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h1 : (j : A) + a * x = 0 := (hσ (j, a)).symm.trans (congrArg Subtype.val h)
      have h2 : x * a = -(j : A) := by linear_combination h1
      refine ⟨⟨a, hJ a (h2 ▸ J.neg_mem j.2)⟩, Prod.ext (Subtype.ext ?_) rfl⟩
      change -x * a = j
      linear_combination -h2
    · rintro ⟨b, hb⟩
      refine Subtype.ext ((hσ _).trans ?_)
      rw [← hb]
      change -x * (b : A) + b * x = 0
      ring
  have h1 : σ.rTensor M ((LinearMap.inl A J A).rTensor M y) = 0 := by
    refine hinj ?_
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]
    have h2 : ((J ⊔ Ideal.span {x}).subtype ∘ₗ σ) ∘ₗ LinearMap.inl A J A = J.subtype :=
      LinearMap.ext fun j ↦ (hσ _).trans (by simp)
    rw [h2]
    exact hy
  obtain ⟨z, hz⟩ := (rTensor_exact M hex hσs _).mp h1
  refine ⟨-z, ?_, ?_⟩
  · have h2 := congrArg ((LinearMap.snd A J A).rTensor M) hz
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp,
      LinearMap.snd_comp_prod, LinearMap.snd_comp_inl, LinearMap.rTensor_zero, LinearMap.zero_apply] at h2
    exact (tensorKer J M).neg_mem h2
  · have h2 := congrArg ((LinearMap.fst A J A).rTensor M) hz
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp,
      LinearMap.fst_comp_prod, LinearMap.fst_comp_inl, LinearMap.rTensor_id, LinearMap.rTensor_smul, LinearMap.rTensor_id] at h2
    simpa using h2.symm

/-- **A derived `x`-complete and `(x, I)`-completely flat module has no `I`-torsion**, if `I` is invertible and the
`x`-power torsion of `A / I` is killed by a power of `x`. -/
theorem eq_zero_of_isCompletelyFlatModule [Module.Invertible A I] {c : ℕ} (hc : ∀ m a, x ^ m * a ∈ I → x ^ c * a ∈ I)
    (hM : IsDerivedComplete (Ideal.span {x}) M)
    (hflat : IsCompletelyFlatModule A (Ideal.span {x} ⊔ I) (ModuleCat.of A M)) {m : M} (hm : ∀ a ∈ I, a • m = 0) :
    m = 0 := by
  let J : Ideal A := Submodule.comap (LinearMap.mulLeft A (x ^ c)) I
  have hJ {a : A} : a ∈ J ↔ x ^ c * a ∈ I := Iff.rfl
  have hIJ : I ≤ J := fun a ha ↦ I.mul_mem_left _ ha
  have hpow {n : ℕ} {r : A} (hr : r ∈ (Ideal.span {x} ⊔ I) ^ (n + 1)) : ∃ s, ∃ i ∈ I, r = x ^ n * s + i := by
    obtain ⟨b, hb, i, hi, rfl⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow hr)
    rw [Ideal.span_singleton_pow] at hb
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hb
    exact ⟨s, i, by simpa using hi, rfl⟩
  -- `I → J` and `J + x A → A` stay injective after `⊗ M`.
  have hinj1 : Function.Injective ((Submodule.inclusion hIJ).rTensor M) := by
    refine rTensor_injective_of_isCompletelyFlatModule hflat (Submodule.inclusion_injective hIJ) (c + 1) fun r hr y ↦ ?_
    obtain ⟨s, i, hi, rfl⟩ := hpow hr
    refine ⟨⟨(x ^ c * s + i) * y, ?_⟩, rfl⟩
    have h := I.add_mem (I.mul_mem_left s (hJ.mp y.2)) (I.mul_mem_right (y : A) hi)
    convert h using 1
    ring
  have hinj2 : Function.Injective ((J ⊔ Ideal.span {x}).subtype.rTensor M) := by
    refine rTensor_injective_of_isCompletelyFlatModule hflat (Submodule.subtype_injective _) 1 fun r hr y ↦ ?_
    rw [Submodule.range_subtype]
    refine Ideal.mul_mem_right _ _ ?_
    rw [pow_one] at hr
    exact sup_le le_sup_right (hIJ.trans le_sup_left) hr
  have hdiv (n : ℕ) {y : J ⊗[A] M} (hy : y ∈ tensorKer J M) : ∃ z ∈ tensorKer J M, y = x ^ n • z := by
    induction n with
    | zero => exact ⟨y, hy, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz, rfl⟩ := ih
      obtain ⟨w, hw, rfl⟩ := tensorKer_le_smul (fun a ha ↦ hJ.mpr (hc (c + 1) a (by
        rw [pow_succ, mul_assoc]
        exact hJ.mp ha))) hinj2 hz
      exact ⟨w, hw, by rw [smul_smul, pow_succ]⟩
  -- The kernel of `I ⊗ M → M` is divisible by `x`.
  have hT : tensorKer I M ≤ x • tensorKer I M := fun t ht ↦ by
    let π : J →ₗ[A] I := (x ^ c • J.subtype).codRestrict I fun a ↦ hJ.mp a.2
    have h1 : I.subtype ∘ₗ π = x ^ c • J.subtype := rfl
    have h2 : Submodule.inclusion hIJ ∘ₗ π = x ^ c • LinearMap.id := rfl
    have h3 : J.subtype ∘ₗ Submodule.inclusion hIJ = I.subtype := rfl
    obtain ⟨z, hz, htz⟩ := hdiv (c + 1) (y := (Submodule.inclusion hIJ).rTensor M t) (by
      rw [tensorKer, LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h3]
      exact ht)
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨π.rTensor M z, ?_, hinj1 ?_⟩
    · rw [tensorKer, LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h1, LinearMap.rTensor_smul,
        LinearMap.smul_apply, LinearMap.mem_ker.mp hz, smul_zero]
    · rw [htz, map_smul, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h2, LinearMap.rTensor_smul,
        LinearMap.rTensor_id, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, pow_succ']
  -- So `φ ⊗ M` vanishes on it for every `φ : I → A`.
  have hφ (φ : Module.Dual A I) (a : I) : φ a • m = 0 := by
    have h := hM.apply_eq_zero_of_le_pointwise_smul (Ideal.mem_span_singleton_self x)
      ((TensorProduct.lid A M).toLinearMap ∘ₗ φ.rTensor M) hT (x := a ⊗ₜ m) (by
        rw [tensorKer, LinearMap.mem_ker, LinearMap.rTensor_tmul]
        refine (TensorProduct.lid A M).injective ?_
        simpa using hm a a.2)
    simpa using h
  have h1 (s : Module.Dual A I ⊗[A] I) : contractLeft A I s • m = 0 := by
    induction s with
    | tmul φ a => simpa using hφ φ a
    | add s t hs ht => rw [map_add, add_smul, hs, ht, add_zero]
  obtain ⟨s, hs⟩ := (Module.Invertible.bijective (R := A) (M := I)).2 1
  simpa [hs] using h1 s

end Module

namespace Prism

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B] [Algebra A B]
  {P : Prism p A}

omit [DeltaRing p B] in
/-- **A completely flat algebra over a bounded prism has no `I`-torsion** (Bhatt and Scholze, Lemma 3.7 (3)). -/
theorem IsBounded.eq_zero_of_isCompletelyFlatModule (hP : P.IsBounded)
    (hB : IsDerivedComplete (Ideal.span {(p : B)} ⊔ P.ideal.map (algebraMap A B)) B)
    (hflat : IsCompletelyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) (ModuleCat.of A B)) (b : B)
    (hb : ∀ a ∈ P.ideal, algebraMap A B a * b = 0) : b = 0 := by
  obtain ⟨c, hc⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.mp hP
  refine TauCeti.eq_zero_of_isCompletelyFlatModule hc ((isDerivedComplete_map_iff (S := B)).mp (hB.of_le ?_)) hflat fun a ha ↦ ?_
  · rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact le_sup_left
  · rw [Algebra.smul_def, hb a ha]

/-- **The prism `(B, I B)`** for a completely flat `δ`-algebra `B` over a bounded prism `(A, I)`. -/
def flatBaseChange (hP : P.IsBounded) (hf : DeltaRing.IsDeltaMap p (algebraMap A B))
    (hB : IsDerivedComplete (Ideal.span {(p : B)} ⊔ P.ideal.map (algebraMap A B)) B)
    (hflat : IsCompletelyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) (ModuleCat.of A B)) : Prism p B :=
  P.baseChange hf hB (hP.eq_zero_of_isCompletelyFlatModule hB hflat)

theorem flatBaseChange_eq (hP : P.IsBounded) (hf : DeltaRing.IsDeltaMap p (algebraMap A B))
    (hB : IsDerivedComplete (Ideal.span {(p : B)} ⊔ P.ideal.map (algebraMap A B)) B)
    (hflat : IsCompletelyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) (ModuleCat.of A B)) :
    P.flatBaseChange hP hf hB hflat = P.baseChange hf hB (hP.eq_zero_of_isCompletelyFlatModule hB hflat) := (rfl)

@[simp]
theorem ideal_flatBaseChange (hP : P.IsBounded) (hf : DeltaRing.IsDeltaMap p (algebraMap A B))
    (hB : IsDerivedComplete (Ideal.span {(p : B)} ⊔ P.ideal.map (algebraMap A B)) B)
    (hflat : IsCompletelyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) (ModuleCat.of A B)) :
    (P.flatBaseChange hP hf hB hflat).ideal = P.ideal.map (algebraMap A B) := P.baseChange_ideal ..

end Prism

end TauCeti
