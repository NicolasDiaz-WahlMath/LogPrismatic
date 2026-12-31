/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.RingTheory.Flat.ResidueBasis

/-!
# Triangular systems of polynomials

Let `f s` be polynomials over `R` in the variables `X s`, for `s` in a well-ordered set `σ`, with `f s = w s * X s ^ q + g s`, where
`w s` is a unit and `g s` only involves the variables `X t` with `t < s`. Then the products of a monomial in the `f s` and a monomial
with exponents `< q` are a basis of `R[X]`. So `R[X] / (f s)` is free over `R`, on the monomials with exponents `< q`.

The same holds if the condition on the `f s` is satisfied modulo a nilpotent ideal of `R`. This is the computation in `proofs.md`, 7.3.

## Main definitions

* `TauCeti.IsTriangular q f`: the condition on `f`.
* `TauCeti.IsTriangular.basisFun q f e`: the product of the `f s ^ (e s / q)` and the monomial with exponents `e s % q`.

## Main results

* `TauCeti.IsTriangular.bijective`, `TauCeti.IsTriangular.bijective_of_isNilpotent`: these products are a basis of `R[X]`.
* `TauCeti.exists_basis_quotient_span`: the basis of `R[X] / (f s)`.

## Tau Ceti

Used for the flatness of prismatic envelopes (roadmap PerfectoidSpaces, §P4.15.2). It does not mention prisms.
-/

@[expose] public section

open MvPolynomial

namespace TauCeti

variable {R σ : Type*} [CommRing R]

section Order

variable [LinearOrder σ] [WellFoundedLT σ]

variable (σ) in
/-- The monomial order in which variables with a larger index are larger. -/
noncomputable def topOrder : MonomialOrder σ := MonomialOrder.lex (σ := σᵒᵈ)

theorem topOrder_lt_iff {c d : σ →₀ ℕ} :
    (topOrder σ).toSyn c < (topOrder σ).toSyn d ↔ ∃ n, (∀ i, n < i → c i = d i) ∧ c n < d n := by
  exact MonomialOrder.lex_lt_iff (σ := σᵒᵈ)

/-- `f s = w s * X s ^ q + g s`, where `w s` is a unit and `g s` involves only the `X t` with `t < s`. -/
structure IsTriangular (q : ℕ) (f : σ → MvPolynomial σ R) : Prop where
  exists_eq : ∀ s, ∃ w : Rˣ, f s - C (w : R) * X s ^ q ∈ supported R {t | t < s}

end Order

theorem lt_of_mem_supported [LinearOrder σ] [WellFoundedLT σ] {q : ℕ} {n : σ} (hq : q ≠ 0) {g : MvPolynomial σ R}
    (hg : g ∈ supported R {i | i < n}) :
    (topOrder σ).toSyn ((topOrder σ).degree g) < (topOrder σ).toSyn (Finsupp.single n q) := by
  by_cases h0 : g = 0
  · subst h0
    rw [MonomialOrder.degree_zero, topOrder_lt_iff]
    exact ⟨n, fun i hi ↦ by simp [Finsupp.single_eq_of_ne' hi.ne], by simp; omega⟩
  · have h1 : ∀ i, n ≤ i → (topOrder σ).degree g i = 0 := fun i hi ↦ by
      by_contra h
      have h2 : i ∈ g.vars := (mem_vars_iff_mem_support i).mpr
        ⟨_, (topOrder σ).degree_mem_support h0, Finsupp.mem_support_iff.mpr h⟩
      exact absurd (mem_supported.mp hg h2) (by simpa using hi)
    rw [topOrder_lt_iff]
    exact ⟨n, fun i hi ↦ by rw [h1 i hi.le, Finsupp.single_eq_of_ne' hi.ne], by
      rw [h1 n le_rfl]; simp; omega⟩

/-- A family of polynomials with one of each degree, with unit leading coefficients, is a basis. -/
theorem bijective_linearCombination_of_degree (m : MonomialOrder σ)
    {b : (σ →₀ ℕ) → MvPolynomial σ R} (hb : ∀ e, m.degree (b e) = e)
    (hu : ∀ e, IsUnit (m.leadingCoeff (b e))) :
    Function.Bijective (Finsupp.linearCombination R b) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    by_contra h0
    obtain ⟨e, he, hmax⟩ := x.support.exists_max_image (fun e ↦ m.toSyn e)
      (Finsupp.support_nonempty_iff.mpr h0)
    have h1 : (Finsupp.linearCombination R b x).coeff e = x e * m.leadingCoeff (b e) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, coeff_sum, Finset.sum_eq_single e]
      · rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, MonomialOrder.leadingCoeff, hb]
      · intro d hd hde
        rw [AddMonoidAlgebra.coeff_smul, smul_apply]
        refine (congrArg _ (m.coeff_eq_zero_of_lt ?_)).trans (smul_zero _)
        rw [hb]
        exact lt_of_le_of_ne (hmax d hd) fun h ↦ hde (m.toSyn.injective h)
      · exact fun h ↦ absurd he h
    rw [hx, AddMonoidAlgebra.coeff_zero, zero_apply] at h1
    exact Finsupp.mem_support_iff.mp he ((hu e).mul_left_eq_zero.mp h1.symm)
  · rw [← LinearMap.range_eq_top, eq_top_iff]
    have key : ∀ s : m.syn, ∀ g : MvPolynomial σ R, m.toSyn (m.degree g) = s →
        g ∈ LinearMap.range (Finsupp.linearCombination R b) := fun s ↦ by
      induction s using WellFoundedLT.induction with
      | ind s ih =>
        intro g hg
        obtain ⟨v, hv⟩ := hu (m.degree g)
        let c : R := m.leadingCoeff g * ↑v⁻¹
        have h1 : c • b (m.degree g) ∈ LinearMap.range (Finsupp.linearCombination R b) :=
          ⟨Finsupp.single (m.degree g) c, by simp⟩
        rw [← sub_add_cancel g (c • b (m.degree g))]
        refine add_mem ?_ h1
        set g' := g - c • b (m.degree g) with hg'
        have h2 : g'.coeff (m.degree g) = 0 := by
          have h3 : (b (m.degree g)).coeff (m.degree g) = v := by
            rw [hv, MonomialOrder.leadingCoeff, hb]
          rw [hg', AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul, sub_apply,
            smul_apply, h3, smul_eq_mul, mul_assoc,
            Units.inv_mul, mul_one]
          exact sub_self _
        by_cases h0 : g' = 0
        · rw [h0]
          exact zero_mem _
        · refine ih _ (lt_of_le_of_ne ?_ fun h ↦ ?_) _ rfl
          · rw [← hg]
            refine m.degree_sub_le.trans (sup_le le_rfl ((m.degree_smul_le).trans ?_))
            rw [hb]
          · rw [← hg] at h
            rw [← m.toSyn.injective h] at h2
            exact h0 (m.coeff_degree_eq_zero_iff.mp h2)
    exact fun g _ ↦ key _ g rfl

/-- `p` has degree `d`, and its leading coefficient is a unit. -/
def HasUnitLead (m : MonomialOrder σ) (d : σ →₀ ℕ) (p : MvPolynomial σ R) : Prop :=
  m.degree p = d ∧ IsUnit (m.leadingCoeff p)

namespace HasUnitLead

variable {m : MonomialOrder σ} {d d' : σ →₀ ℕ} {p p' : MvPolynomial σ R}

theorem mul [Nontrivial R] (h : HasUnitLead m d p) (h' : HasUnitLead m d' p') :
    HasUnitLead m (d + d') (p * p') := by
  have h0 : p' ≠ 0 := fun h ↦ by
    have := h'.2
    rw [h, m.leadingCoeff_zero] at this
    exact not_isUnit_zero this
  exact ⟨by rw [m.degree_mul_of_isRegular_left h.2.isRegular h0, h.1, h'.1], by
    rw [m.leadingCoeff_mul_of_isRegular_left h.2.isRegular]; exact h.2.mul h'.2⟩

theorem monomial [Nontrivial R] (d : σ →₀ ℕ) {c : R} (hc : IsUnit c) :
    HasUnitLead m d (MvPolynomial.monomial d c) := by
  classical
  exact ⟨by rw [m.degree_monomial, ite_eq_right hc.ne_zero], by rwa [m.leadingCoeff_monomial]⟩

theorem one [Nontrivial R] : HasUnitLead m 0 (1 : MvPolynomial σ R) := monomial 0 isUnit_one

theorem pow [Nontrivial R] (h : HasUnitLead m d p) (n : ℕ) : HasUnitLead m (n • d) (p ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul h

theorem prod [Nontrivial R] {ι : Type*} (s : Finset ι) {d : ι → σ →₀ ℕ} {p : ι → MvPolynomial σ R}
    (h : ∀ i ∈ s, HasUnitLead m (d i) (p i)) : HasUnitLead m (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj ↦ h j (by simp [hj]))

end HasUnitLead

namespace IsTriangular

variable {q : ℕ} {f : σ → MvPolynomial σ R}

/-- The product of the `f i ^ (e i / q)` and the monomial with exponents `e i % q`. -/
noncomputable def basisFun (q : ℕ) (f : σ → MvPolynomial σ R) (e : σ →₀ ℕ) : MvPolynomial σ R :=
  (∏ i ∈ e.support, f i ^ (e i / q)) * monomial (e.mapRange (· % q) (Nat.zero_mod q)) 1

theorem basisFun_of_lt {e : σ →₀ ℕ} (he : ∀ i, e i < q) : basisFun q f e = monomial e 1 := by
  have h1 : e.mapRange (· % q) (Nat.zero_mod q) = e := Finsupp.ext fun i ↦ by
    simpa using Nat.mod_eq_of_lt (he i)
  rw [basisFun, h1, Finset.prod_eq_one fun i _ ↦ by rw [Nat.div_eq_of_lt (he i), pow_zero], one_mul]

theorem basisFun_eq_of_subset {e : σ →₀ ℕ} {s : Finset σ} (hs : e.support ⊆ s) :
    basisFun q f e =
      (∏ i ∈ s, f i ^ (e i / q)) * monomial (e.mapRange (· % q) (Nat.zero_mod q)) 1 := by
  rw [basisFun]
  congr 1
  exact Finset.prod_subset hs fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, Nat.zero_div, pow_zero]

theorem mul_basisFun (hq : q ≠ 0) (n : σ) (e : σ →₀ ℕ) :
    f n * basisFun q f e = basisFun q f (Finsupp.single n q + e) := by
  classical
  have hs : e.support ⊆ insert n e.support := Finset.subset_insert _ _
  have hs' : (Finsupp.single n q + e).support ⊆ insert n e.support := fun i hi ↦ by
    by_contra h
    simp only [Finset.mem_insert, not_or, Finsupp.notMem_support_iff] at h
    refine Finsupp.mem_support_iff.mp hi ?_
    rw [add_apply, Finsupp.single_eq_of_ne h.1, h.2, add_zero]
  have h1 : (Finsupp.single n q + e).mapRange (· % q) (Nat.zero_mod q) =
      e.mapRange (· % q) (Nat.zero_mod q) := Finsupp.ext fun i ↦ by
    by_cases h : i = n
    · subst h; simp
    · simp [Finsupp.single_eq_of_ne h]
  rw [basisFun_eq_of_subset hs, basisFun_eq_of_subset hs', h1, ← mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_insert_self n _),
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self n _), ← mul_assoc]
  congr 1
  · rw [add_apply, Finsupp.single_eq_same, Nat.add_div_left _ (Nat.pos_of_ne_zero hq),
      pow_succ']
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi), zero_add]

variable [LinearOrder σ] [WellFoundedLT σ] (H : IsTriangular q f) (hq : q ≠ 0)
include H hq

theorem hasUnitLead [Nontrivial R] (n : σ) : HasUnitLead (topOrder σ) (Finsupp.single n q) (f n) := by
  obtain ⟨w, hw⟩ := H.exists_eq n
  have h1 : C (w : R) * X n ^ q = monomial (Finsupp.single n q) (w : R) := by
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
  have h2 : HasUnitLead (topOrder σ) (Finsupp.single n q) (monomial (Finsupp.single n q) (w : R)) :=
    .monomial _ w.isUnit
  have h3 := lt_of_mem_supported hq hw
  rw [← sub_add_cancel (f n) (C (w : R) * X n ^ q), add_comm]
  rw [h1] at h3 ⊢
  replace h3 := h3.trans_eq (congrArg _ h2.1.symm)
  exact ⟨by rw [(topOrder σ).degree_add_of_lt h3, h2.1], by
    rw [(topOrder σ).leadingCoeff_add_of_lt h3]; exact h2.2⟩

theorem hasUnitLead_basisFun [Nontrivial R] (e : σ →₀ ℕ) :
    HasUnitLead (topOrder σ) e (basisFun q f e) := by
  have h1 := (HasUnitLead.prod e.support fun i _ ↦ (H.hasUnitLead hq i).pow (e i / q)).mul
    (.monomial (e.mapRange (· % q) (Nat.zero_mod q)) (isUnit_one (M := R)))
  refine ⟨h1.1.trans ?_, h1.2⟩
  refine Finsupp.ext fun i ↦ ?_
  rw [add_apply, sum_apply, Finsupp.mapRange_apply]
  by_cases hi : i ∈ e.support
  · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne' hj])
      (fun h ↦ absurd hi h)]
    simpa using Nat.div_add_mod' (e i) q
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [Finsupp.single_eq_of_ne' this]]
    simp [Finsupp.notMem_support_iff.mp hi]

/-- The polynomials `basisFun q f e` are a basis over `R`. -/
theorem bijective : Function.Bijective (Finsupp.linearCombination R (basisFun q f)) := by
  nontriviality R
  exact bijective_linearCombination_of_degree (topOrder σ) (fun e ↦ (H.hasUnitLead_basisFun hq e).1)
    fun e ↦ (H.hasUnitLead_basisFun hq e).2

omit [LinearOrder σ] [WellFoundedLT σ] H hq in
theorem map_basisFun {R' : Type*} [CommRing R'] (φ : R →+* R') (e : σ →₀ ℕ) :
    map φ (basisFun q f e) = basisFun q (fun s ↦ map φ (f s)) e := by
  simp [basisFun, map_prod, map_monomial]

omit H in
/-- The polynomials `basisFun q f e` are a basis over `R` if the `f s` are triangular modulo a nilpotent ideal. -/
theorem bijective_of_isNilpotent {K : Ideal R} (hK : IsNilpotent K)
    (H : IsTriangular q fun s ↦ map (Ideal.Quotient.mk K) (f s)) :
    Function.Bijective (Finsupp.linearCombination R (basisFun q f)) := by
  classical
  set π := Ideal.Quotient.mk K
  have hmap (x : (σ →₀ ℕ) →₀ R) : map π (Finsupp.linearCombination R (basisFun q f) x) =
      Finsupp.linearCombination (R ⧸ K) (basisFun q fun s ↦ map π (f s)) (x.mapRange π (map_zero π)) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.mapRange_add (map_add π), map_add]
    | single e a =>
      rw [Finsupp.mapRange_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_eq_C_mul, map_mul,
        map_C, map_basisFun, smul_eq_C_mul]
  have hmem (g : MvPolynomial σ R) : g ∈ K • (⊤ : Submodule R (MvPolynomial σ R)) ↔ map π g = 0 := by
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, ← RingHom.mem_ker, ker_map, Ideal.mk_ker]
    rfl
  have hB := H.bijective hq
  have hK' : IsLeftTNilpotent (K.map (algebraMap R R) : Set R) := by
    rw [Algebra.algebraMap_self, Ideal.map_id]
    exact .of_isNilpotent hK
  have hK'' : K ≤ K.map (algebraMap R R) := by rw [Algebra.algebraMap_self, Ideal.map_id]
  have hspan : Submodule.span R (Set.range (basisFun q f)) ⊔ K • ⊤ = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    obtain ⟨x, hx⟩ := hB.2 (map π g)
    obtain ⟨y, rfl⟩ := Finsupp.mapRange_surjective π (map_zero π) Ideal.Quotient.mk_surjective x
    rw [← hmap] at hx
    rw [← sub_add_cancel g (Finsupp.linearCombination R (basisFun q f) y), add_comm]
    refine Submodule.add_mem_sup ?_ ((hmem _).mpr (by rw [map_sub, hx, sub_self]))
    rw [← Finsupp.range_linearCombination]
    exact LinearMap.mem_range_self _ y
  refine ⟨Module.Flat.linearIndependent_of_isLeftTNilpotent hK' hK'' hspan fun c hc e ↦ ?_, ?_⟩
  · rw [hmem, hmap] at hc
    have h := DFunLike.congr_fun (hB.1 (hc.trans (map_zero _).symm)) e
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  · rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact (hK'.mono hK'').isSuperfluous_smul_top.eq_top_of_sup_eq_top (by rwa [sup_comm] at hspan)

end IsTriangular

open IsTriangular in
/-- Membership in the ideal generated by the `f s`, in terms of the basis. -/
theorem linearCombination_mem_span_iff {q : ℕ} (hq : q ≠ 0) {f : σ → MvPolynomial σ R}
    (H : Function.Bijective (Finsupp.linearCombination R (basisFun q f))) (x : (σ →₀ ℕ) →₀ R) :
    Finsupp.linearCombination R (basisFun q f) x ∈ Ideal.span (Set.range f) ↔ ∀ e : σ →₀ ℕ, (∀ i, e i < q) → x e = 0 := by
  classical
  set L := Finsupp.linearCombination R (basisFun q f) with hL
  have hshift : ∀ n x, f n * L x = L (x.mapDomain (Finsupp.single n q + ·)) := fun n x ↦ by
    rw [hL, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun e _ ↦ ?_
    rw [mul_smul_comm, mul_basisFun hq]
    rfl
  constructor
  · intro hv
    have h2 : ∃ y, L y = L x ∧ ∀ e : σ →₀ ℕ, (∀ i, e i < q) → y e = 0 := by
      generalize L x = v at hv
      induction hv using Submodule.closure_induction with
      | zero => exact ⟨0, by simp, by simp⟩
      | add _ _ _ _ h h' =>
        obtain ⟨y, hy', hy⟩ := h
        obtain ⟨z, hz', hz⟩ := h'
        exact ⟨y + z, by rw [map_add, hy', hz'], fun e he ↦ by rw [add_apply, hy e he, hz e he, add_zero]⟩
      | smul_mem p _ h =>
        obtain ⟨n, rfl⟩ := h
        obtain ⟨y, rfl⟩ := H.2 p
        refine ⟨y.mapDomain (Finsupp.single n q + ·), ?_, fun e he ↦ ?_⟩
        · rw [← hshift, smul_eq_mul, mul_comm]
        · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
          rintro ⟨d, rfl⟩
          have := he n
          simp at this
    obtain ⟨y, hy, hy'⟩ := h2
    rwa [H.1 hy] at hy'
  · intro hx
    rw [hL, Finsupp.linearCombination_apply]
    refine Ideal.sum_mem _ fun e _ ↦ ?_
    change x e • basisFun q f e ∈ _
    by_cases he : ∀ i, e i < q
    · rw [hx e he, zero_smul]
      exact zero_mem _
    · push Not at he
      obtain ⟨n, hqn⟩ := he
      have h1 : Finsupp.single n q + (e - Finsupp.single n q) = e :=
        add_tsub_cancel_of_le (by simpa using hqn)
      have h2 : basisFun q f e = f n * basisFun q f (e - Finsupp.single n q) := by
        rw [mul_basisFun hq, h1]
      rw [h2, ← mul_smul_comm]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨n, rfl⟩)

open IsTriangular in
/-- **`R[X] / (f s)` is free over `R`** on the monomials with exponents `< q`. -/
theorem exists_basis_quotient_span {q : ℕ} (hq : q ≠ 0) {f : σ → MvPolynomial σ R}
    (H : Function.Bijective (Finsupp.linearCombination R (basisFun q f))) :
    ∃ b : Module.Basis {e : σ →₀ ℕ // ∀ i, e i < q} R (MvPolynomial σ R ⧸ Ideal.span (Set.range f)),
      ∀ e, b e = Ideal.Quotient.mk _ (monomial e.1 1) := by
  classical
  let φ : {e : σ →₀ ℕ // ∀ i, e i < q} ↪ (σ →₀ ℕ) := Function.Embedding.subtype _
  let v (e : {e : σ →₀ ℕ // ∀ i, e i < q}) : MvPolynomial σ R ⧸ Ideal.span (Set.range f) := Ideal.Quotient.mk _ (monomial e.1 1)
  have h0 (x : {e : σ →₀ ℕ // ∀ i, e i < q} →₀ R) : Finsupp.linearCombination R v x =
      Ideal.Quotient.mk _ (Finsupp.linearCombination R (basisFun q f) (x.embDomain φ)) := by
    rw [Finsupp.linearCombination_embDomain]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | single e a =>
      rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
      change _ = Ideal.Quotient.mkₐ R _ (a • basisFun q f e.1)
      rw [map_smul, basisFun_of_lt e.2]
      rfl
  have h : Function.Bijective (Finsupp.linearCombination R v) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
    · rw [h0, Ideal.Quotient.eq_zero_iff_mem, linearCombination_mem_span_iff hq H] at hx
      refine Finsupp.ext fun e ↦ ?_
      have := hx (φ e) e.2
      rwa [Finsupp.embDomain_apply_self] at this
    · obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x, rfl⟩ := H.2 g
      refine ⟨x.comapDomain φ φ.injective.injOn, ?_⟩
      rw [h0, Ideal.Quotient.eq, ← map_sub, linearCombination_mem_span_iff hq H]
      intro e he
      have h2 : e = φ ⟨e, he⟩ := rfl
      rw [sub_apply]
      nth_rewrite 1 [h2]
      rw [Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply, ← h2, sub_self]
  refine ⟨.ofRepr (LinearEquiv.ofBijective _ h).symm, fun e ↦ ?_⟩
  change Finsupp.linearCombination R v (Finsupp.single e 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- An algebra that is the quotient of `R[X]` by the relations `f s` is free over `R` on the monomials with exponents `< q`. -/
theorem exists_basis_of_ker_eq {q : ℕ} (hq : q ≠ 0) {f : σ → MvPolynomial σ R}
    (H : Function.Bijective (Finsupp.linearCombination R (IsTriangular.basisFun q f))) {T : Type*} [CommRing T] [Algebra R T]
    (g : MvPolynomial σ R →ₐ[R] T) (hg : Function.Surjective g) (hk : RingHom.ker g.toRingHom = Ideal.span (Set.range f)) :
    ∃ b : Module.Basis {e : σ →₀ ℕ // ∀ i, e i < q} R T, ∀ e, b e = g (monomial e.1 1) := by
  obtain ⟨b, hb⟩ := exists_basis_quotient_span hq H
  let l : (MvPolynomial σ R ⧸ Ideal.span (Set.range f)) ≃ₐ[R] T :=
    (Ideal.quotientEquivAlgOfEq R hk.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hg)
  refine ⟨b.map l.toLinearEquiv, fun e ↦ ?_⟩
  rw [Module.Basis.map_apply, hb]
  rfl

end TauCeti
