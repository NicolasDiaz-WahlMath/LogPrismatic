/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Flat.CompletedFree
public import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.RingTheory.Flat.CompletelyFlat.Torsion
public import TauCeti.RingTheory.Prismatic.Bounded
public import TauCeti.RingTheory.Prismatic.Flat.Basic
import LogPrismatic.Flat.Kernel
import TauCeti.Algebra.Homology.BalancedTor.Commutative
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.RingTheory.AdicCompletion.Orthonormalizable
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal

/-!
# Complete flatness is flatness modulo all powers

Let `K` be an ideal of `A`. A module `M` is *adically flat* if `M / K ^ n M` is flat over `A / K ^ n` for every `n`. A
completely flat module is adically flat. The converse holds for a complete module if `K` is finitely generated and the higher
`Tor` of completed free modules with `A / K` vanishes. This is the case for `K = (p) + I` if `(A, I)` is a bounded prism. This
is `proofs.md`, 5.1.

## Main definitions

* `TauCeti.IsAdicallyFlat K M`, `TauCeti.IsAdicallyFaithfullyFlat K M`.

## Main results

* `TauCeti.DerivedDeRham.IsCompletelyFlatModule.isAdicallyFlat`: completely flat modules are adically flat.
* `TauCeti.IsAdicallyFlat.isCompletelyFlatModule`: the converse, under the condition on `Tor`.
* `TauCeti.Prism.IsBounded.isCompletelyFlatModule_iff`, `TauCeti.Prism.IsBounded.isCompletelyFaithfullyFlatModule_iff`: the
  equivalence for complete modules over a bounded prism.
* `TauCeti.isAdicallyFaithfullyFlat_iff`: for faithfulness it is enough to look at `n = 1`.

## Tau Ceti

The converse is planned in the roadmap DerivedModuleAlgebra, §1.11, for weakly proregular ideals (Yekutieli, *Flatness and
completion revisited*, Theorem 5.9). Once it is there, it replaces the files `TorVanishing`, `CompletedFree` and `Kernel` of
this folder. Everything else uses only the results listed above.
-/

public section

universe u v

open CategoryTheory Limits Module TauCeti.DerivedDeRham

open scoped TensorProduct

namespace TauCeti

section Defs

variable {A : Type u} [CommRing A] (K : Ideal A) (M : Type v) [AddCommGroup M] [Module A M]

/-- A module is **adically flat** if its reductions modulo all powers of `K` are flat. -/
@[expose] def IsAdicallyFlat : Prop := ∀ n, Flat (A ⧸ K ^ n) ((A ⧸ K ^ n) ⊗[A] M)

/-- A module is **adically faithfully flat** if its reductions modulo all powers of `K` are faithfully flat. -/
@[expose] def IsAdicallyFaithfullyFlat : Prop := ∀ n, FaithfullyFlat (A ⧸ K ^ n) ((A ⧸ K ^ n) ⊗[A] M)

variable {K M}

theorem IsAdicallyFaithfullyFlat.isAdicallyFlat (h : IsAdicallyFaithfullyFlat K M) : IsAdicallyFlat K M :=
  fun n ↦ (h n).toFlat

theorem isAdicallyFlat_iff_quotient :
    IsAdicallyFlat K M ↔ ∀ n, Flat (A ⧸ K ^ n) (M ⧸ K ^ n • (⊤ : Submodule A M)) :=
  forall_congr' fun n ↦ Flat.equiv_iff
    ((TensorProduct.quotTensorEquivQuotSMul M (K ^ n)).extendScalarsOfSurjective Ideal.Quotient.mk_surjective)

private theorem flat_of_pow_one (h : Flat (A ⧸ K ^ 1) ((A ⧸ K ^ 1) ⊗[A] M)) : Flat (A ⧸ K) ((A ⧸ K) ⊗[A] M) := by
  have h1 : ∀ L, L = K → Flat (A ⧸ L) ((A ⧸ L) ⊗[A] M) → Flat (A ⧸ K) ((A ⧸ K) ⊗[A] M) := by rintro _ rfl h; exact h
  exact h1 _ (pow_one K) h

/-- Faithful flatness of a reduction in terms of the module itself. -/
theorem faithfullyFlat_quotient_tensorProduct_iff (L : Ideal A) :
    FaithfullyFlat (A ⧸ L) ((A ⧸ L) ⊗[A] M) ↔ Flat (A ⧸ L) ((A ⧸ L) ⊗[A] M) ∧
      ∀ J : Ideal A, L ≤ J → J • (⊤ : Submodule A M) = ⊤ → J = ⊤ := by
  let e : ((A ⧸ L) ⊗[A] M) ≃ₗ[A ⧸ L] M ⧸ L • (⊤ : Submodule A M) :=
    (TensorProduct.quotTensorEquivQuotSMul M L).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have h1 : FaithfullyFlat (A ⧸ L) ((A ⧸ L) ⊗[A] M) ↔ FaithfullyFlat (A ⧸ L) (M ⧸ L • (⊤ : Submodule A M)) :=
    ⟨fun _ ↦ .of_linearEquiv _ _ e.symm, fun _ ↦ .of_linearEquiv _ _ e⟩
  rw [h1, FaithfullyFlat.iff_flat_and_ideal_smul_eq_top, Flat.equiv_iff e]
  refine and_congr_right fun _ ↦ ?_
  have h2 (J : Ideal (A ⧸ L)) : J • (⊤ : Submodule (A ⧸ L) (M ⧸ L • (⊤ : Submodule A M))) = ⊤ ↔
      J.comap (Ideal.Quotient.mk L) • (⊤ : Submodule A M) = ⊤ := by
    have h3 : (J • (⊤ : Submodule (A ⧸ L) (M ⧸ L • (⊤ : Submodule A M)))).restrictScalars A =
        (J.comap (Ideal.Quotient.mk L) • (⊤ : Submodule A M)).map (L • (⊤ : Submodule A M)).mkQ := by
      refine le_antisymm (fun x hx ↦ ?_) (Submodule.map_le_iff_le_comap.mpr (Submodule.smul_le.mpr fun a ha m _ ↦ ?_))
      · rw [Submodule.restrictScalars_mem] at hx
        induction hx using Submodule.smul_induction_on' with
        | smul a ha m _ =>
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
          exact ⟨a • m, Submodule.smul_mem_smul ha trivial, rfl⟩
        | add x _ y _ hx hy => exact add_mem hx hy
      · exact Submodule.smul_mem_smul (r := Ideal.Quotient.mk L a) (n := Submodule.Quotient.mk m) ha trivial
    have h4 : L • (⊤ : Submodule A M) ≤ J.comap (Ideal.Quotient.mk L) • (⊤ : Submodule A M) :=
      Submodule.smul_mono_left fun a ha ↦ by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
        exact zero_mem _
    rw [← Submodule.restrictScalars_eq_top_iff A, h3, Submodule.map_mkQ_eq_top, sup_eq_right.mpr h4]
  constructor
  · intro h J hJ hJM
    have h3 : (J.map (Ideal.Quotient.mk L)).comap (Ideal.Quotient.mk L) = J := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
        sup_eq_left.mpr hJ]
    have h4 := h _ ((h2 _).mpr (h3.symm ▸ hJM))
    exact h3.symm.trans ((congrArg _ h4).trans Ideal.comap_top)
  · intro h J hJ
    have h3 := h _ (fun a ha ↦ by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact zero_mem _) ((h2 J).mp hJ)
    exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective (h3.trans (Ideal.comap_top).symm)

/-- For faithfulness it is enough to look at the reduction modulo `K`. -/
theorem isAdicallyFaithfullyFlat_iff :
    IsAdicallyFaithfullyFlat K M ↔ IsAdicallyFlat K M ∧ FaithfullyFlat (A ⧸ K) ((A ⧸ K) ⊗[A] M) := by
  simp only [IsAdicallyFaithfullyFlat, IsAdicallyFlat, faithfullyFlat_quotient_tensorProduct_iff]
  constructor
  · intro h
    have h1 := fun J ↦ (h 1).2 J
    simp only [pow_one] at h1
    exact ⟨fun n ↦ (h n).1, flat_of_pow_one (h 1).1, h1⟩
  · rintro ⟨h, -, h1⟩ n
    refine ⟨h n, fun J hJ hJM ↦ ?_⟩
    have h2 := h1 (J ⊔ K) le_sup_right (eq_top_iff.mpr (hJM.ge.trans (Submodule.smul_mono_left le_sup_left)))
    have h3 : J ⊔ K ^ n = ⊤ := Ideal.sup_pow_eq_top h2
    rwa [sup_eq_left.mpr hJ] at h3

end Defs

section Tor

variable {A : Type u} [CommRing A] {K : Ideal A} {M : Type u} [AddCommGroup M] [Module A M]

/-- Faithful flatness is flatness together with a condition on the ideals that contain `K`. -/
theorem isAdicallyFaithfullyFlat_iff_forall_ideal : IsAdicallyFaithfullyFlat K M ↔ IsAdicallyFlat K M ∧
    ∀ J : Ideal A, K ≤ J → J • (⊤ : Submodule A M) = ⊤ → J = ⊤ := by
  rw [isAdicallyFaithfullyFlat_iff, faithfullyFlat_quotient_tensorProduct_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, flat_of_pow_one (h.1 1), h.2⟩⟩

theorem IsAdicallyFlat.of_linearEquiv {N : Type*} [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (h : IsAdicallyFlat K M) :
    IsAdicallyFlat K N := fun n ↦
  have := h n
  Flat.of_linearEquiv (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (A ⧸ K ^ n) (A ⧸ K ^ n)) e.symm)

/-- A finite product is adically flat if and only if all factors are. -/
theorem isAdicallyFlat_pi_iff {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] :
    IsAdicallyFlat K (∀ i, M i) ↔ ∀ i, IsAdicallyFlat K (M i) := by
  classical
  have := Fintype.ofFinite ι
  refine Iff.trans ?_ forall_comm
  exact forall_congr' fun n ↦ (Flat.equiv_iff (TensorProduct.piRight A (A ⧸ K ^ n) (A ⧸ K ^ n) M)).trans
    ((Flat.equiv_iff (DirectSum.linearEquivFunOnFintype _ _ _)).symm.trans Flat.directSum_iff)

/-- **A completely flat module is adically flat** (Stacks, Tag 051C). -/
theorem _root_.TauCeti.DerivedDeRham.IsCompletelyFlatModule.isAdicallyFlat
    (h : IsCompletelyFlatModule A K (ModuleCat.of A M)) : IsAdicallyFlat K M := fun n ↦ by
  refine ModuleCat.flat_baseChange_of_forall_isZero_Tor_one (ModuleCat.of A M) fun J ↦ ?_
  refine IsZero.of_iso (h.isZero_Tor_of_primaryComponent_eq_top (N := ModuleCat.of A ((A ⧸ K ^ n) ⧸ J)) ?_ one_pos)
    (((torSwapIso A 1).app _).app _)
  refine K.primaryComponent_eq_top_of_le_annihilator (n := n) fun r hr ↦ Module.mem_annihilator.mpr fun y ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hr,
    zero_mul, Submodule.Quotient.mk_zero]

/-- `Tor₁` of `M = F / ker π` vanishes with that of `F` if `ker π` has the induced topology. -/
private theorem isZero_Tor_one_of_ker {F : Type u} [AddCommGroup F] [Module A F] {π : F →ₗ[A] M}
    (hS : (ModuleCat.shortComplexOfCompEqZero (LinearMap.ker π).subtype π (LinearMap.comp_ker_subtype π)).ShortExact)
    (h : LinearMap.ker π ⊓ K • ⊤ ≤ K • LinearMap.ker π)
    (hF : IsZero (((Tor (ModuleCat.{u} A) 1).obj (ModuleCat.of A F)).obj (ModuleCat.of A (A ⧸ K)))) :
    IsZero (((Tor (ModuleCat.{u} A) 1).obj (ModuleCat.of A M)).obj (ModuleCat.of A (A ⧸ K))) := by
  refine hS.isZero_Tor_one_X₃ _ hF ((injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_)
  obtain ⟨m, rfl⟩ : ∃ m : LinearMap.ker π, t = m ⊗ₜ Ideal.Quotient.mk K 1 := by
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (TensorProduct.tensorQuotEquivQuotSMul (LinearMap.ker π) K t)
    refine ⟨m, (TensorProduct.tensorQuotEquivQuotSMul (LinearMap.ker π) K).injective ?_⟩
    rw [← hm, TensorProduct.tensorQuotEquivQuotSMul_tmul_mk, one_smul]
  have h1 : (m : F) ⊗ₜ[A] Ideal.Quotient.mk K 1 = 0 := ht
  have h2 := congrArg (TensorProduct.tensorQuotEquivQuotSMul F K) h1
  rw [TensorProduct.tensorQuotEquivQuotSMul_tmul_mk, one_smul, map_zero, Submodule.Quotient.mk_eq_zero] at h2
  have h3 : (m : F) ∈ (K • (⊤ : Submodule A (LinearMap.ker π))).map (LinearMap.ker π).subtype := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    exact h ⟨m.2, h2⟩
  obtain ⟨m', hm', h⟩ := h3
  obtain rfl := Subtype.ext h
  refine (TensorProduct.tensorQuotEquivQuotSMul (LinearMap.ker π) K).injective ?_
  rw [TensorProduct.tensorQuotEquivQuotSMul_tmul_mk, one_smul, map_zero, Submodule.Quotient.mk_eq_zero]
  exact hm'

/-- A complete module is a quotient of the completion of a free module. -/
private theorem exists_presentation (hK : K.FG) (M : Type u) [AddCommGroup M] [Module A M] [IsAdicComplete K M] :
    ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module A F) (π : F →ₗ[A] M), Function.Surjective π ∧ IsAdicComplete K F ∧
      (∀ n, Flat (A ⧸ K ^ n) (F ⧸ K ^ n • (⊤ : Submodule A F))) ∧
      ∀ (N : ModuleCat.{u} A) (n : ℕ),
        IsZero (((Tor (ModuleCat.{u} A) n).obj (ModuleCat.of A (AdicCompletion K (M →₀ A)))).obj N) →
          IsZero (((Tor (ModuleCat.{u} A) n).obj (ModuleCat.of A F)).obj N) := by
  have h : IsOrthonormalizable K (AdicCompletion K (M →₀ A)) := .adicCompletion hK
  refine ⟨AdicCompletion K (M →₀ A), inferInstance, inferInstance, (AdicCompletion.ofLinearEquiv K M).symm.toLinearMap ∘ₗ
    (AdicCompletion.map K (Finsupp.linearCombination A id)).restrictScalars A, ?_, inferInstance, fun n ↦ inferInstance,
    fun _ _ h ↦ h⟩
  exact (AdicCompletion.ofLinearEquiv K M).symm.surjective.comp
    (AdicCompletion.map_surjective K (Finsupp.linearCombination_id_surjective A M))

/-- **An adically flat complete module is completely flat**, if the higher `Tor` of completed free modules vanishes. -/
theorem IsAdicallyFlat.isCompletelyFlatModule (hK : K.FG)
    (hfree : ∀ (X : Type u) (n : ℕ), IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj
      (ModuleCat.of A (AdicCompletion K (X →₀ A)))).obj (ModuleCat.of A (A ⧸ K))))
    [IsAdicComplete K M] (h : IsAdicallyFlat K M) : IsCompletelyFlatModule A K (ModuleCat.of A M) := by
  refine isCompletelyFlatModule_iff.mpr ⟨fun n hn ↦ ?_, flat_of_pow_one (h 1)⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add]
  clear hn
  have key : ∀ (M : Type u) [AddCommGroup M] [Module A M], IsAdicComplete K M → IsAdicallyFlat K M →
      IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (ModuleCat.of A M)).obj (ModuleCat.of A (A ⧸ K))) := by
    clear h
    intro M _ _
    induction n generalizing M with
    | zero =>
      intro hM h
      obtain ⟨F, _, _, π, hπ, hF, hFf, hT⟩ := exists_presentation hK M
      have := isAdicallyFlat_iff_quotient.mp h
      refine isZero_Tor_one_of_ker (ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_ker_map π)
        (Submodule.subtype_injective _) hπ) ?_ (hT _ _ (hfree M 0))
      simpa using ker_inf_pow_smul_top_le hK hπ 1
    | succ n ih =>
      intro hM h
      obtain ⟨F, _, _, π, hπ, hF, hFf, hT⟩ := exists_presentation hK M
      have := isAdicallyFlat_iff_quotient.mp h
      exact (ModuleCat.shortComplex_shortExact
        (ModuleCat.shortComplexOfCompEqZero (LinearMap.ker π).subtype π (LinearMap.comp_ker_subtype π))
        (LinearMap.exact_subtype_ker_map π) (Submodule.subtype_injective _) hπ).isZero_Tor_succ_X₃ _
          (hT _ _ (hfree M (n + 1)))
          (ih _ (isAdicComplete_ker hK hπ) (isAdicallyFlat_iff_quotient.mpr fun m ↦ flat_quotient_ker hK hπ m))
  exact key M ‹_› h

/-- **The converse under the hypotheses of a bounded prism**: `K = (x) + I` with `I` invertible, and for every `n` a power of
`x` kills the `x`-power torsion of `A / I ^ n`. -/
theorem IsAdicallyFlat.isCompletelyFlatModule_of_invertible {x : A} {I : Ideal A} [Module.Invertible A I] (hI : I.FG)
    (hc : ∀ n, ∃ c, ∀ m a, x ^ m * a ∈ I ^ n → x ^ c * a ∈ I ^ n) [IsAdicComplete (Ideal.span {x} ⊔ I) A]
    [IsAdicComplete (Ideal.span {x} ⊔ I) M] (h : IsAdicallyFlat (Ideal.span {x} ⊔ I) M) :
    IsCompletelyFlatModule A (Ideal.span {x} ⊔ I) (ModuleCat.of A M) :=
  h.isCompletelyFlatModule ((Submodule.fg_span_singleton x).sup hI) fun X n ↦
    isZero_Tor_succ_adicCompletion_finsupp X hI hc (Module.isTorsionBySet_quotient_iff _ _ |>.mpr fun _ _ hs ↦ Ideal.mul_mem_right _ _ hs) n

end Tor

namespace Prism.IsBounded

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A] {P : Prism p A} {M : Type u} [AddCommGroup M]
  [Module A M]

/-- **Complete flatness over a bounded prism** is flatness modulo all powers of `(p) + I`, for complete modules. -/
theorem isCompletelyFlatModule_iff (hP : P.IsBounded) (hM : IsAdicComplete (Ideal.span {(p : A)} ⊔ P.ideal) M) :
    IsCompletelyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) (ModuleCat.of A M) ↔
      IsAdicallyFlat (Ideal.span {(p : A)} ⊔ P.ideal) M := by
  refine ⟨fun h ↦ h.isAdicallyFlat, fun h ↦ ?_⟩
  have := hP.isAdicComplete
  obtain ⟨c, hc⟩ := hP.exists_forall_pow_mul_mem_pow
  exact h.isCompletelyFlatModule_of_invertible P.fg_ideal fun n ↦ ⟨c * n, hc n⟩

/-- **Complete faithful flatness over a bounded prism** is faithful flatness modulo all powers of `(p) + I`, for complete
modules. -/
theorem isCompletelyFaithfullyFlatModule_iff (hP : P.IsBounded)
    (hM : IsAdicComplete (Ideal.span {(p : A)} ⊔ P.ideal) M) :
    IsCompletelyFaithfullyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) (ModuleCat.of A M) ↔
      IsAdicallyFaithfullyFlat (Ideal.span {(p : A)} ⊔ P.ideal) M := by
  rw [isAdicallyFaithfullyFlat_iff, ← hP.isCompletelyFlatModule_iff hM]
  exact DerivedDeRham.isCompletelyFaithfullyFlatModule_iff

end Prism.IsBounded

end TauCeti
