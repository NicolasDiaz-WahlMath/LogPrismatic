/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.StandardFrame
public import TauCeti.RingTheory.Prismatic.BreuilKisin.Prism
public import TauCeti.RingTheory.Prismatic.QDeRham
public import TauCeti.RingTheory.Prismatic.Crystalline
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.Polynomial.Eisenstein.LocalRing
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.Polynomial.QInteger

/-!
# Framed prisms: the Breuil–Kisin prism, the `q`-de Rham prism and the point

These are the first examples of `proofs.md`, 7.9. Each prism `(A, I)` is considered over `R = A / I`.

## Main results

* `TauCeti.Prism.isFramed_breuilKisin_log`: `(W(k)⟦u⟧, (E))` with the chart `ℕ → W(k)⟦u⟧ / E`, `1 ↦ u`.
* `TauCeti.Prism.isFramed_breuilKisin`: `(W(k)⟦u⟧, (E))` without log structure.
* `TauCeti.Prism.isFramed_qDeRham`: the `q`-de Rham prism, with the chart `ℤ → ℤ_p⟦q - 1⟧`, `1 ↦ q`.
* `TauCeti.Prism.isFramed_wittVector`: the point `(W(k), (p))`.

## Tau Ceti

BreuilKisinModules, Layer 4, and [PrismaticCohomologyPartI], §1.2.
-/

@[expose] public section

universe u

open CategoryTheory
open scoped PowerSeries

namespace TauCeti.Prism

variable {p : ℕ} [Fact p.Prime]

/-! ### Polynomials in power series -/

section PowerSeries

variable {W : Type*} [CommRing W]

theorem _root_.TauCeti.exists_X_pow_dvd_sub (n : ℕ) (f : W⟦X⟧) : ∃ g : Polynomial W, (PowerSeries.X : W⟦X⟧) ^ n ∣ f - g :=
  ⟨PowerSeries.trunc n f, PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ by simp [PowerSeries.coeff_trunc, hm]⟩

theorem _root_.TauCeti.X_pow_dvd_of_coe {n : ℕ} {f : Polynomial W} (h : (PowerSeries.X : W⟦X⟧) ^ n ∣ f) : Polynomial.X ^ n ∣ f :=
  Polynomial.X_pow_dvd_iff.2 fun m hm ↦ by simpa using PowerSeries.X_pow_dvd_iff.1 h m hm

omit [Fact p.Prime] in
/-- If `f` has a unit as leading coefficient and all other coefficients are divisible by `p`, then `X ^ deg f` is in `(p, f)`. -/
theorem _root_.TauCeti.polynomial_X_pow_natDegree_mem {f : Polynomial W} (hf : f.IsWeaklyEisensteinAt (Ideal.span {(p : W)}))
    (hu : IsUnit f.leadingCoeff) :
    (Polynomial.X : Polynomial W) ^ f.natDegree ∈ Ideal.span {(p : Polynomial W)} ⊔ Ideal.span {f} := by
  have h1 : (p : Polynomial W) ∣ f - Polynomial.C f.leadingCoeff * Polynomial.X ^ f.natDegree := by
    rw [← map_natCast (Polynomial.C (R := W)), Polynomial.C_dvd_iff_dvd_coeff]
    intro n
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h
    · subst h; simp
    · rcases lt_or_gt_of_ne h with h | h
      · simpa using Ideal.mem_span_singleton.1 (hf.mem h)
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt h]
  refine (Ideal.unit_mul_mem_iff_mem _ (hu.map (Polynomial.C (R := W)))).1 ?_
  have h2 := sub_mem (Ideal.mem_sup_right (S := Ideal.span {(p : Polynomial W)}) (Ideal.mem_span_singleton_self f))
    (Ideal.mem_sup_left (T := Ideal.span {f}) (Ideal.mem_span_singleton.2 h1))
  rwa [sub_sub_cancel] at h2

omit [Fact p.Prime] in
/-- The same statement for power series. -/
theorem _root_.TauCeti.X_pow_natDegree_mem {f : Polynomial W} (hf : f.IsWeaklyEisensteinAt (Ideal.span {(p : W)}))
    (hu : IsUnit f.leadingCoeff) :
    (PowerSeries.X : W⟦X⟧) ^ f.natDegree ∈ Ideal.span {(p : W⟦X⟧)} ⊔ Ideal.span {(f : W⟦X⟧)} := by
  simpa [Ideal.map_sup, Ideal.map_span] using Ideal.mem_map_of_mem Polynomial.coeToPowerSeries.ringHom (polynomial_X_pow_natDegree_mem hf hu)

variable (W) in
/-- The inclusion of the polynomials in one variable into the power series. -/
noncomputable def _root_.TauCeti.polynomialToPowerSeries : MvPolynomial PUnit.{u + 1} W →+* W⟦X⟧ :=
  Polynomial.coeToPowerSeries.ringHom.comp (MvPolynomial.uniqueAlgEquiv W PUnit).toRingEquiv.toRingHom

theorem _root_.TauCeti.polynomialToPowerSeries_apply (f : MvPolynomial PUnit.{u + 1} W) :
    polynomialToPowerSeries W f = (MvPolynomial.uniqueAlgEquiv W PUnit f : Polynomial W) := rfl

theorem _root_.TauCeti.polynomialToPowerSeries_X (j : PUnit) : polynomialToPowerSeries W (.X j) = PowerSeries.X := by
  simp [polynomialToPowerSeries_apply]

theorem _root_.TauCeti.exists_polynomialToPowerSeries_dvd (n : ℕ) (f : W⟦X⟧) :
    ∃ g, polynomialToPowerSeries W (.X .unit ^ n) ∣ f - polynomialToPowerSeries W g := by
  obtain ⟨g, hg⟩ := exists_X_pow_dvd_sub n f
  refine ⟨(MvPolynomial.uniqueAlgEquiv W PUnit).symm g, ?_⟩
  rwa [map_pow, polynomialToPowerSeries_X, polynomialToPowerSeries_apply, AlgEquiv.apply_symm_apply]

theorem _root_.TauCeti.X_pow_dvd_of_polynomialToPowerSeries (n : ℕ) (f : MvPolynomial PUnit.{u + 1} W)
    (h : polynomialToPowerSeries W (.X .unit ^ n) ∣ polynomialToPowerSeries W f) : .X .unit ^ n ∣ f := by
  rw [map_pow, polynomialToPowerSeries_X, polynomialToPowerSeries_apply] at h
  have h1 := map_dvd (MvPolynomial.uniqueAlgEquiv W PUnit.{u + 1}).symm (X_pow_dvd_of_coe h)
  have h2 : (MvPolynomial.uniqueAlgEquiv W PUnit.{u + 1}).symm Polynomial.X = .X .unit := by
    rw [AlgEquiv.symm_apply_eq]
    simp
  rwa [map_pow, h2, AlgEquiv.symm_apply_apply] at h1

end PowerSeries

section BreuilKisin

variable {k : Type u} [Field k] [CharP k p] [PerfectRing k p] {E : Polynomial (WittVector p k)}
  (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree)

/-- The topology on the polynomials that gives the Breuil–Kisin prism. -/
private theorem map_le_adicIdeal :
    (Ideal.span {(p : MvPolynomial PUnit.{u + 1} (WittVector p k)), .X .unit ^ E.natDegree}).map (polynomialToPowerSeries (WittVector p k)) ≤
      (breuilKisin hE hE₀).adicIdeal := by
  have hE' : E.IsEisensteinAt (IsLocalRing.maximalIdeal (WittVector p k)) :=
    (WittVector.irreducible p (k := k)).maximalIdeal_eq ▸ hE
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, rfl | rfl, rfl⟩
  · rw [map_natCast]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · rw [map_pow, polynomialToPowerSeries_X, adicIdeal, breuilKisin_ideal]
    exact X_pow_natDegree_mem hE.isWeaklyEisensteinAt hE'.isUnit_leadingCoeff

/-- **The Breuil–Kisin prism is framed for the chart `1 ↦ u`** (`proofs.md`, 7.9, item 1). -/
theorem isFramed_breuilKisin_log :
    ChartedLogPrism.IsFramed ((breuilKisin hE hE₀).framing (isBounded_breuilKisin hE hE₀)
      (coordChart (fun _ : PUnit.{u + 1} ↦ (PowerSeries.X : (WittVector p k)⟦X⟧)))
      (delta_coordChart fun _ ↦ delta_X_powerSeries_wittVector) (N' := PEmpty.{u + 1}) (fun j ↦ j.elim) fun j ↦ j.elim) := by
  refine isFramed_framing_coord (k := k) (E := MvPolynomial PUnit.{u + 1} (WittVector p k)) (breuilKisin hE hE₀) (isBounded_breuilKisin hE hE₀)
    (isOrientable_breuilKisin hE hE₀) _ _ (polynomialToPowerSeries (WittVector p k)) (fun j ↦ ?_) _ (map_le_adicIdeal hE hE₀)
    (.of_dvd (fun n ↦ .X .unit ^ (E.natDegree * n)) (fun n ↦ ?_) (fun n ↦ ?_) fun n ↦ ?_)
  · simp [polynomialToPowerSeries_X]
  · rw [pow_mul]
    exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n
  · exact exists_polynomialToPowerSeries_dvd (E.natDegree * n)
  · exact X_pow_dvd_of_polynomialToPowerSeries (E.natDegree * n)

/-- **The Breuil–Kisin prism is framed without log structure**, for the coordinate `u` (`proofs.md`, 7.9, item 1). -/
theorem isFramed_breuilKisin :
    ChartedLogPrism.IsFramed ((breuilKisin hE hE₀).framing (isBounded_breuilKisin hE hE₀) (1 : PUnit.{u + 1} →* _)
      (fun _ ↦ DeltaRing.delta_one) (fun _ : PUnit.{u + 1} ↦ PowerSeries.X) fun _ ↦ delta_X_powerSeries_wittVector) := by
  refine isFramed_framing_trivial (k := k) (E := MvPolynomial PUnit.{u + 1} (WittVector p k)) (breuilKisin hE hE₀) (isBounded_breuilKisin hE hE₀)
    (isOrientable_breuilKisin hE hE₀) _ _ (polynomialToPowerSeries (WittVector p k)) (fun j ↦ ?_) _ (map_le_adicIdeal hE hE₀)
    (.of_dvd (fun n ↦ .X .unit ^ (E.natDegree * n)) (fun n ↦ ?_) (fun n ↦ ?_) fun n ↦ ?_)
  · simp [polynomialToPowerSeries_X]
  · rw [pow_mul]
    exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n
  · exact exists_polynomialToPowerSeries_dvd (E.natDegree * n)
  · exact X_pow_dvd_of_polynomialToPowerSeries (E.natDegree * n)

end BreuilKisin

/-! ### The point -/

section Point

variable {k : Type u} [CommRing k] [CharP k p] [PerfectRing k p]

/-- **The point `(W(k), (p))` is framed** for the trivial chart and without coordinates (`proofs.md`, 7.9, item 4). So it is an initial
object. -/
theorem isFramed_wittVector :
    ChartedLogPrism.IsFramed ((wittVector (p := p) (k := k)).framing isBounded_wittVector (1 : PUnit.{u + 1} →* _)
      (fun _ ↦ DeltaRing.delta_one) (N' := PEmpty.{u + 1}) (fun j ↦ j.elim) fun j ↦ j.elim) := by
  refine isFramed_framing_trivial (k := k) (E := MvPolynomial PEmpty.{u + 1} (WittVector p k)) wittVector isBounded_wittVector
    isCrystalline_wittVector.isOrientable _ _ (MvPolynomial.isEmptyRingEquiv _ _).toRingHom (fun j ↦ j.elim) (Ideal.span {0}) ?_
    (.of_dvd (fun _ ↦ 0) (fun n ↦ ?_) (fun n d ↦ ?_) fun n e h ↦ ?_)
  · simp
  · exact zero_mem _
  · exact ⟨(MvPolynomial.isEmptyRingEquiv _ _).symm d, by simp⟩
  · refine zero_dvd_iff.2 ((MvPolynomial.isEmptyRingEquiv _ _).injective ?_)
    rw [map_zero]
    exact zero_dvd_iff.1 (map_zero (MvPolynomial.isEmptyRingEquiv (WittVector p k) PEmpty.{u + 1}).toRingHom ▸ h)

end Point

/-! ### The `q`-de Rham prism -/

section QDeRham

open LaurentPolynomial

attribute [local instance] DeltaRing.qDeRham

variable (p) in
/-- The unit `q = 1 + X` of the ring `ℤ_p⟦q - 1⟧`. -/
noncomputable def unitQ : ℤ_[p]⟦X⟧ˣ :=
  (show IsUnit (1 + PowerSeries.X : ℤ_[p]⟦X⟧) from PowerSeries.isUnit_iff_constantCoeff.2 (by simp)).unit

theorem coe_unitQ : (unitQ p : ℤ_[p]⟦X⟧) = 1 + PowerSeries.X := rfl

variable (p) in
/-- The chart `ℤ → ℤ_p⟦q - 1⟧` with `1 ↦ q`. -/
noncomputable def chartQ : Multiplicative ℤ →* ℤ_[p]⟦X⟧ := (Units.coeHom _).comp (zpowersHom _ (unitQ p))

theorem delta_chartQ (n : Multiplicative ℤ) : DeltaRing.delta p (chartQ p n) = 0 := by
  let K : Subgroup ℤ_[p]⟦X⟧ˣ :=
    { carrier := {a | DeltaRing.delta p (a : ℤ_[p]⟦X⟧) = 0}
      one_mem' := DeltaRing.delta_one
      mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) ↦ by simp [DeltaRing.delta_mul, ha, hb]
      inv_mem' := fun {a} (ha : _ = _) ↦ by
        have h := DeltaRing.delta_mul (p := p) (a : ℤ_[p]⟦X⟧) (a⁻¹ : ℤ_[p]⟦X⟧ˣ)
        rw [Units.mul_inv, DeltaRing.delta_one, ha, mul_zero, add_zero, mul_zero, zero_mul, add_zero] at h
        exact (Units.mul_right_eq_zero (a ^ p)).1 (by simpa using h.symm) }
  exact K.zpow_mem (x := unitQ p) DeltaRing.delta_one_add_X_qDeRham n.toAdd

variable (p) in
/-- The map `W(𝔽_p)[T, T⁻¹] → ℤ_p⟦q - 1⟧` with `T ↦ q`. -/
noncomputable def laurentToPowerSeries : (WittVector p (ZMod p))[T;T⁻¹] →+* ℤ_[p]⟦X⟧ :=
  LaurentPolynomial.eval₂ (PowerSeries.C.comp (WittVector.equiv p).toRingHom) (unitQ p)

theorem laurentToPowerSeries_toLaurent (f : Polynomial (WittVector p (ZMod p))) :
    laurentToPowerSeries p (Polynomial.toLaurent f) =
      (((f.map (WittVector.equiv p).toRingHom).comp (1 + Polynomial.X) : Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) := by
  have h : (laurentToPowerSeries p).comp Polynomial.toLaurent = Polynomial.coeToPowerSeries.ringHom.comp
      ((Polynomial.compRingHom (1 + Polynomial.X)).comp (Polynomial.mapRingHom (WittVector.equiv p).toRingHom)) := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp [laurentToPowerSeries]
    · simp [laurentToPowerSeries, coe_unitQ]
  exact RingHom.congr_fun h f

theorem laurentToPowerSeries_T_sub_one : laurentToPowerSeries p (T 1 - 1) = PowerSeries.X := by
  have h := laurentToPowerSeries_toLaurent (p := p) (Polynomial.X - 1)
  simpa using h

theorem exists_laurentToPowerSeries_dvd (n : ℕ) (f : ℤ_[p]⟦X⟧) :
    ∃ g, laurentToPowerSeries p ((T 1 - 1) ^ n) ∣ f - laurentToPowerSeries p g := by
  obtain ⟨g, hg⟩ := exists_X_pow_dvd_sub n f
  refine ⟨Polynomial.toLaurent ((g.comp (Polynomial.X - 1)).map (WittVector.equiv p).symm.toRingHom), ?_⟩
  rw [map_pow, laurentToPowerSeries_T_sub_one, laurentToPowerSeries_toLaurent, Polynomial.map_map]
  simpa [Polynomial.comp_assoc] using hg

theorem dvd_of_laurentToPowerSeries (n : ℕ) (f : (WittVector p (ZMod p))[T;T⁻¹])
    (h : laurentToPowerSeries p ((T 1 - 1) ^ n) ∣ laurentToPowerSeries p f) : (T 1 - 1) ^ n ∣ f := by
  obtain ⟨N, g, hg⟩ := f.exists_T_pow
  have h1 : (PowerSeries.X : ℤ_[p]⟦X⟧) ^ n ∣ laurentToPowerSeries p (Polynomial.toLaurent g) := by
    rw [map_pow, laurentToPowerSeries_T_sub_one] at h
    rw [hg, map_mul]
    exact h.mul_right _
  rw [laurentToPowerSeries_toLaurent] at h1
  have h2 := map_dvd ((Polynomial.mapRingHom (WittVector.equiv p).symm.toRingHom).comp (Polynomial.compRingHom (Polynomial.X - 1)))
    (X_pow_dvd_of_coe h1)
  have h3 : (Polynomial.X - 1) ^ n ∣ g := by
    simpa [Polynomial.comp_assoc, Polynomial.map_map] using h2
  have h4 := map_dvd Polynomial.toLaurent h3
  rw [hg, map_pow, map_sub, Polynomial.toLaurent_X, map_one] at h4
  exact (isUnit_T N).dvd_mul_right.1 h4

variable (p) in
/-- The Laurent polynomials as an algebra over the monoid algebra of `ℤ`. -/
noncomputable def laurentEquiv :
    MvPolynomial PEmpty.{1} (MonoidAlgebra (WittVector p (ZMod p)) (Multiplicative ℤ)) ≃+* (WittVector p (ZMod p))[T;T⁻¹] :=
  (MvPolynomial.isEmptyRingEquiv _ _).trans (AddMonoidAlgebra.toMultiplicative _ _).symm

/-- **The `q`-de Rham prism is framed for the chart `ℤ → ℤ_p⟦q - 1⟧ / [p]_q`, `1 ↦ q`** (`proofs.md`, 7.9, item 3). -/
theorem isFramed_qDeRham :
    ChartedLogPrism.IsFramed ((qDeRham p).framing isBounded_qDeRham (chartQ p) delta_chartQ (N' := PEmpty.{1}) (fun j ↦ j.elim)
      fun j ↦ j.elim) := by
  algebraize [(laurentEquiv p).toRingHom]
  have := formallyEtale_of_ringEquiv (E := (WittVector p (ZMod p))[T;T⁻¹]) (laurentEquiv p) fun _ ↦ rfl
  have hq := isDistinguishedAt_qInteger_one_add_X p (R := ℤ_[p]) (Ideal.mem_span_singleton_self _)
  let d := (QCrys.qInteger (1 + Polynomial.X) p : Polynomial ℤ_[p]).natDegree
  refine isFramed_framing (k := ZMod p) (E := (WittVector p (ZMod p))[T;T⁻¹]) (qDeRham p) isBounded_qDeRham (chartQ p) delta_chartQ _ _
    (Orientation.qDeRham p).isOrientable (laurentToPowerSeries p) (fun q ↦ ?_) (fun j ↦ j.elim)
    (Ideal.span {(p : (WittVector p (ZMod p))[T;T⁻¹]), (T 1 - 1) ^ d}) ?_ (.of_dvd (fun n ↦ (T 1 - 1) ^ (d * n)) (fun n ↦ ?_)
    (fun n ↦ ?_) fun n ↦ ?_)
  · change laurentToPowerSeries p (laurentEquiv p (.C (.of _ _ q))) = _
    have h : laurentEquiv p (.C (.of _ _ q)) = T q.toAdd := by
      rw [laurentEquiv, RingEquiv.trans_apply, MvPolynomial.isEmptyRingEquiv, RingEquiv.symm_apply_eq]
      rw [T, AddMonoidAlgebra.toMultiplicative_single]
      simp
    rw [h]
    simp [laurentToPowerSeries, chartQ]
  · rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, rfl | rfl, rfl⟩
    · rw [map_natCast]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    · rw [map_pow, laurentToPowerSeries_T_sub_one, adicIdeal, qDeRham_ideal]
      have h := X_pow_natDegree_mem hq.toIsWeaklyEisensteinAt (hq.monic.leadingCoeff ▸ isUnit_one)
      simpa using h
  · rw [pow_mul]
    exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n
  · exact exists_laurentToPowerSeries_dvd (d * n)
  · exact dvd_of_laurentToPowerSeries (d * n)

end QDeRham

end TauCeti.Prism
