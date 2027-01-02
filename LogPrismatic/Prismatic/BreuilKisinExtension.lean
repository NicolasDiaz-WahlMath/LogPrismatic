/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.DeltaRing.MvPolynomial
public import LogPrismatic.Flat.Dense
public import LogPrismatic.Prismatic.Log.BreuilKisinFrame
import LogPrismatic.Flat.DensePermanence
import LogPrismatic.Prismatic.Bounded
import LogPrismatic.Prismatic.CompletedAlgebra
import TauCeti.RingTheory.DeltaRing.TensorProduct
import TauCeti.RingTheory.Polynomial.Eisenstein.LocalRing
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Extensions of the Breuil–Kisin prism

Let `Λ` be a `δ`-ring over `W(k)` and `u ∈ Λ` an element with `δ u = 0` such that `Λ` is flat over `W(k)[u]`. We construct the prism that is the
completion of `(Λ, E(u))`. It is flat over the Breuil–Kisin prism `(W(k)⟦u⟧, (E))`.

## Main results

* `TauCeti.Prism.isAdicDense_polynomialToPowerSeries`: `W(k)[u]` is dense in `W(k)⟦u⟧` for the topology of the Breuil–Kisin prism.
* `TauCeti.Prism.exists_breuilKisin_extension`: the prism, and that `Λ` is dense in it.

## Tau Ceti

BreuilKisinModules, Layer 4.
-/

@[expose] public section

universe u

open CategoryTheory TensorProduct
open scoped PowerSeries

namespace TauCeti.Prism

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p] {E : Polynomial (WittVector p k)}
  (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree)

/-- The polynomial ring over `W(k)` as a `δ`-ring, with `δ = 0` on the variables. -/
noncomputable instance _root_.TauCeti.instDeltaRingMvPolynomialWittVector {J : Type*} : DeltaRing p (MvPolynomial J (WittVector p k)) :=
  DeltaRing.mvPolynomial p _ J WittVector.isRegular_natCast

section

variable {W : Type*} [CommRing W]

variable (p) in
/-- The ideal `(p, E(u))` of an algebra with an element `u`. -/
noncomputable def eisensteinIdeal (E : Polynomial W) {Λ : Type*} [CommRing Λ] [Algebra W Λ] (u : Λ) : Ideal Λ :=
  Ideal.span {(p : Λ), Polynomial.aeval u E}

omit [Fact p.Prime] in
theorem map_eisensteinIdeal (E : Polynomial W) {Λ Λ' : Type*} [CommRing Λ] [Algebra W Λ] [CommRing Λ'] (f : Λ →+* Λ') (u : Λ) :
    (eisensteinIdeal p E u).map f = Ideal.span {(p : Λ')} ⊔ Ideal.span {f (Polynomial.aeval u E)} := by
  rw [eisensteinIdeal, Ideal.map_span, Set.image_pair, map_natCast, Ideal.span_insert]

theorem _root_.TauCeti.polynomialToPowerSeries_aeval (f : Polynomial W) :
    polynomialToPowerSeries W (Polynomial.aeval (MvPolynomial.X PUnit.unit.{u + 1}) f) = (f : W⟦X⟧) := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.uniqueAlgEquiv W PUnit.{u + 1}).toAlgHom (MvPolynomial.X PUnit.unit) f
  rw [polynomialToPowerSeries_apply]
  refine congrArg _ (h.symm.trans ?_)
  simp

omit [Fact p.Prime] in
/-- The polynomials are dense in the power series for the topology given by `p` and an Eisenstein polynomial. -/
theorem isAdicDense_polynomialToPowerSeries {E : Polynomial W} (hE : E.IsWeaklyEisensteinAt (Ideal.span {(p : W)}))
    (hE' : IsUnit E.leadingCoeff) : IsAdicDense (polynomialToPowerSeries W) (eisensteinIdeal p E (MvPolynomial.X PUnit.unit.{u + 1})) := by
  let x : MvPolynomial PUnit.{u + 1} W := .X .unit
  have h : x ^ E.natDegree ∈ eisensteinIdeal p E x := by
    have h1 := Ideal.mem_map_of_mem (Polynomial.aeval x).toRingHom (polynomial_X_pow_natDegree_mem hE hE')
    have h2 : (Ideal.span {(p : Polynomial W)} ⊔ Ideal.span {E}).map (Polynomial.aeval x).toRingHom = eisensteinIdeal p E x := by
      rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, map_natCast, eisensteinIdeal, Ideal.span_insert]
      rfl
    rw [h2] at h1
    simpa using h1
  refine .of_dvd (fun n ↦ x ^ (E.natDegree * n)) (fun n ↦ ?_) (fun n ↦ exists_polynomialToPowerSeries_dvd _) fun n ↦
    X_pow_dvd_of_polynomialToPowerSeries _
  rw [pow_mul]
  exact Ideal.pow_mem_pow h n

end

theorem isDeltaMap_polynomialToPowerSeries : DeltaRing.IsDeltaMap p (polynomialToPowerSeries.{u} (WittVector p k)) := by
  refine DeltaRing.isDeltaMap_mvPolynomial WittVector.isRegular_natCast (PowerSeries.isRegular_natCast_iff.mpr WittVector.isRegular_natCast) ?_
    fun j ↦ ?_
  · convert DeltaRing.isDeltaMap_C_powerSeries (p := p) (A := WittVector p k) WittVector.isRegular_natCast
    exact RingHom.ext fun a ↦ by simp [polynomialToPowerSeries_apply]
  · rw [polynomialToPowerSeries_X, delta_X_powerSeries_wittVector]

/-- **The prism of a `δ`-ring that is flat over `W(k)[u]`.** -/
theorem exists_breuilKisin_extension {Λ : Type u} [CommRing Λ] [Algebra (WittVector p k) Λ] [DeltaRing p Λ]
    (hW : DeltaRing.IsDeltaMap p (algebraMap (WittVector p k) Λ)) (hΛ : IsRegular (p : Λ)) (u : Λ) (hu : DeltaRing.delta p u = 0)
    (hflat : (MvPolynomial.aeval fun _ ↦ u : MvPolynomial PUnit.{u + 1} (WittVector p k) →ₐ[WittVector p k] Λ).toRingHom.Flat) :
    ∃ (D : Type u) (_ : CommRing D) (_ : DeltaRing p D) (S : Prism p D) (_ : S.IsBounded) (i : Hom (breuilKisin hE hE₀) S) (q : Λ →+* D),
      i.IsFlat ∧ DeltaRing.IsDeltaMap p q ∧ q.comp (algebraMap _ Λ) = i.toRingHom.comp PowerSeries.C ∧ q u = i.toRingHom PowerSeries.X ∧
        S.ideal = Ideal.span {q (Polynomial.aeval u E)} ∧ IsAdicDense q (eisensteinIdeal p E u) := by
  have hE' : E.IsEisensteinAt (IsLocalRing.maximalIdeal (WittVector p k)) :=
    (WittVector.irreducible p (k := k)).maximalIdeal_eq ▸ hE
  let Λ₀ := MvPolynomial PUnit.{u + 1} (WittVector p k)
  let A := (WittVector p k)⟦X⟧
  let j : Λ₀ →ₐ[WittVector p k] Λ := MvPolynomial.aeval fun _ ↦ u
  let _ : Algebra Λ₀ Λ := j.toRingHom.toAlgebra
  let _ : Algebra Λ₀ A := (polynomialToPowerSeries (WittVector p k)).toAlgebra
  have : Module.Flat Λ₀ Λ := hflat
  have hj : DeltaRing.IsDeltaMap p (algebraMap Λ₀ Λ) := by
    refine DeltaRing.isDeltaMap_mvPolynomial WittVector.isRegular_natCast hΛ ?_ fun i ↦ ?_
    · convert hW
      exact RingHom.ext fun a ↦ j.commutes a
    · exact (congrArg _ (MvPolynomial.aeval_X _ i)).trans hu
  have hA : DeltaRing.IsDeltaMap p (algebraMap Λ₀ A) := isDeltaMap_polynomialToPowerSeries
  let Λ' := A ⊗[Λ₀] Λ
  let _ : DeltaRing p Λ' := DeltaRing.tensorProduct p hA hj
  let r : Λ →+* Λ' := (Algebra.TensorProduct.includeRight : Λ →ₐ[Λ₀] Λ').toRingHom
  have hr : r.comp (algebraMap Λ₀ Λ) = (algebraMap A Λ').comp (algebraMap Λ₀ A) := RingHom.ext fun x ↦
    ((Algebra.TensorProduct.includeRight : Λ →ₐ[Λ₀] Λ').commutes x).trans ((Algebra.TensorProduct.includeLeft : A →ₐ[Λ₀] Λ').commutes x).symm
  obtain ⟨D, _, _, S, hS, i, q, hi, hq, hqi, hqn, -⟩ := exists_completion (E := Λ') (isBounded_breuilKisin hE hE₀)
    (DeltaRing.isDeltaMap_includeLeft_tensorProduct hA hj) fun n ↦ (flat_quotientMap_iff rfl _).mpr inferInstance
  have h0 : (q.comp r).comp (algebraMap Λ₀ Λ) = i.toRingHom.comp (polynomialToPowerSeries (WittVector p k)) := by
    rw [RingHom.comp_assoc, hr, ← RingHom.comp_assoc, hqi]
    rfl
  have h1 : (q.comp r).comp (algebraMap _ Λ) = i.toRingHom.comp PowerSeries.C := by
    refine RingHom.ext fun a ↦ ?_
    have h := RingHom.congr_fun h0 (.C a)
    have h' : polynomialToPowerSeries (WittVector p k) (.C a) = PowerSeries.C a := by simp [polynomialToPowerSeries_apply]
    exact (congrArg (q.comp r) (j.commutes a).symm).trans (h.trans (congrArg i.toRingHom h'))
  have h2 : q.comp r u = i.toRingHom PowerSeries.X := by
    have h := RingHom.congr_fun h0 (.X .unit)
    exact (congrArg (q.comp r) (MvPolynomial.aeval_X _ _).symm).trans (h.trans (congrArg i.toRingHom (polynomialToPowerSeries_X _)))
  have h3 : q.comp r (Polynomial.aeval u E) = i.toRingHom (E : A) := by
    have h := RingHom.congr_fun h0 (Polynomial.aeval (.X .unit) E)
    have h' : j (Polynomial.aeval (.X .unit) E) = Polynomial.aeval u E := by
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    exact (congrArg (q.comp r) h'.symm).trans (h.trans (congrArg i.toRingHom (polynomialToPowerSeries_aeval E)))
  have h4 : S.ideal = Ideal.span {q.comp r (Polynomial.aeval u E)} := by
    rw [h3, ← i.map_ideal_eq, breuilKisin_ideal, Ideal.map_span, Set.image_singleton]
  refine ⟨D, _, _, S, hS, i, q.comp r, hi, hq.comp (DeltaRing.isDeltaMap_includeRight_tensorProduct hA hj), h1, h2, h4, ?_⟩
  have h5 : (eisensteinIdeal p E (.X .unit : Λ₀)).map (algebraMap Λ₀ A) = (breuilKisin hE hE₀).adicIdeal := by
    rw [map_eisensteinIdeal, adicIdeal, breuilKisin_ideal]
    exact congrArg (fun x ↦ Ideal.span {(p : A)} ⊔ Ideal.span {x}) (polynomialToPowerSeries_aeval E)
  have h6 : (eisensteinIdeal p E (.X .unit : Λ₀)).map (algebraMap Λ₀ Λ) = eisensteinIdeal p E u := by
    rw [map_eisensteinIdeal, eisensteinIdeal, Ideal.span_insert]
    refine congrArg (fun x ↦ Ideal.span {(p : Λ)} ⊔ Ideal.span {x}) ?_
    exact (Polynomial.aeval_algHom_apply j _ E).symm.trans (congrArg (Polynomial.aeval · E) (MvPolynomial.aeval_X _ _))
  have h7 := IsAdicDense.includeRight (B := Λ) (A := A) (isAdicDense_polynomialToPowerSeries.{u} hE.isWeaklyEisensteinAt hE'.isUnit_leadingCoeff)
  rw [h6] at h7
  refine h7.comp ?_
  have h8 : (eisensteinIdeal p E u).map r = (breuilKisin hE hE₀).adicIdeal.map (algebraMap A Λ') := by
    rw [← h6, Ideal.map_map, hr, ← Ideal.map_map, h5]
  have h9 : S.adicIdeal = (breuilKisin hE hE₀).adicIdeal.map i.toRingHom := i.map_adicIdeal.symm
  have h10 (n : ℕ) : (((eisensteinIdeal p E u).map r) ^ n).map q = S.adicIdeal ^ n := by
    rw [h8, ← Ideal.map_pow, Ideal.map_map, hqi, Ideal.map_pow, h9]
  refine ⟨fun n ↦ ?_, fun n d ↦ ?_⟩
  · rw [h10, (hqn n).1, h8, Ideal.map_pow]
  · rw [h10]
    exact (hqn n).2 d

end TauCeti.Prism
