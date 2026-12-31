/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.BreuilKisinFrame
public import LogPrismatic.Prismatic.Log.InitialFrame
public import LogPrismatic.Prismatic.Log.SelfCoproduct
public import LogPrismatic.Prismatic.OverFp
public import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Tests for framed log prisms

These are the tests of `proofs.md`, 7.11, and the log point (7.9, item 5). Each of them would fail if a definition had a condition too
much or too little.
-/

@[expose] public section

universe u

open CategoryTheory
open scoped PowerSeries

namespace TauCeti

open ChartedLogPrism

variable {p : ℕ} [Fact p.Prime]

/-! ### Bases and the group `(A, ∗)` -/

/-- A group with torsion has no basis: `ℤ / 2` has no nonzero homomorphism to `ℤ`, and it has one to `ℤ / 2`. -/
example {N : Type*} : IsEmpty (GroupBasis (Multiplicative (ZMod 2)) N) := by
  refine ⟨fun b ↦ ?_⟩
  have h1 (f : Multiplicative (ZMod 2) →* Multiplicative ℤ) : f = 1 := by
    refine MonoidHom.ext fun x ↦ Multiplicative.toAdd.injective ?_
    have h2 : f x * f x = 1 := by rw [← map_mul]; exact (congrArg f (by revert x; decide)).trans (map_one f)
    have h3 := congrArg Multiplicative.toAdd h2
    rw [toAdd_mul, toAdd_one] at h3
    change (f x).toAdd = 0
    omega
  have hN : IsEmpty N := ⟨fun j ↦ by
    obtain ⟨f, hf⟩ := b.exists_hom (G := Multiplicative ℤ) fun _ ↦ .ofAdd 1
    have h2 := hf j
    rw [h1 f, b.value_one] at h2
    exact absurd (congrArg Multiplicative.toAdd h2) (by simp)⟩
  have h2 : MonoidHom.id (Multiplicative (ZMod 2)) = 1 := b.hom_ext fun j ↦ (hN.false j).elim
  exact absurd (DFunLike.congr_fun h2 (.ofAdd 1)) (by decide)

/-- `c ↦ 1 + p c` is a homomorphism from `(A, ∗)` to the units: the group is the one of the `δ_log`, not the additive group of `A`. -/
example {A : Type*} [CommRing A] (hp : (p : A) ∈ Ring.jacobson A) (x y : StarGroup A hp) :
    1 + p * (x * y).val = (1 + p * x.val) * (1 + p * y.val) := by
  rw [StarGroup.val_mul]; ring

/-! ### 1. The two maps to the self-coproduct are different -/

/-- If `P` is not trivial and the ring is not zero, there are two maps from a framed log prism to some object, so the two maps to the
self-coproduct are different. -/
example {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] [IsCancelMul P] {θ : P →* R} {N N' : Type u} (b : GroupBasis P N) (j : N)
    {x : N' → R} {S : ChartedLogPrism p θ} {σ : Framing x S} (hS : IsFramed σ) [Nontrivial S.base.ring] :
    ∃ (C : ChartedLogPrism p θ) (f g : S ⟶ C), f ≠ g := by
  obtain ⟨C, f, g, v, -, U, hv, -⟩ := hS.exists_coproduct_of_framing b hS.isOrientable σ
  refine ⟨C, f, g, ?_⟩
  rintro rfl
  have h1 : v = 1 := (existsUnique_twist (σ.map f).proj_sec (σ.map f).proj_sec).unique hv.symm (MonoidHom.ext fun q ↦ by simp [twist_apply])
  refine U.ne hS.isOrientable (.inl j) ?_
  rw [h1]
  simp only [framingFamily, framingBase, Sum.elim_inl, GroupBasis.value_one, map_one, OneMemClass.coe_one, Units.val_one]
  rfl

/-! ### 2. Prisms that are not transversal -/

/-- The point `(W(k), (p))` is not transversal, and it is framed by `Prism.isFramed_wittVector`. -/
example {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] [Nontrivial k] : ¬(Prism.wittVector (p := p) (k := k)).IsTransversal := by
  intro h
  rw [Prism.isTransversal_iff] at h
  have h1 : (p : WittVector p k ⧸ (Prism.wittVector (p := p) (k := k)).ideal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Prism.wittVector_ideal]
    exact Ideal.mem_span_singleton_self _
  rw [h1] at h
  have h2 : (1 : WittVector p k ⧸ (Prism.wittVector (p := p) (k := k)).ideal) = 0 := h (by simp)
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Prism.wittVector_ideal, ← WittVector.ker_constantCoeff,
    RingHom.mem_ker, map_one] at h2
  exact one_ne_zero h2

/-- The point is an initial object. -/
example {k : Type u} [CommRing k] [CharP k p] [PerfectRing k p] (Y : ChartedLogPrism p (R := .of (WittVector p k ⧸ Prism.wittVector.ideal))
    ((Ideal.Quotient.mk (Prism.wittVector (p := p) (k := k)).ideal : WittVector p k →* _).comp (1 : PUnit.{u + 1} →* _))) :
    Nonempty (Unique (Prism.wittVector.logPrism Prism.isBounded_wittVector (1 : PUnit.{u + 1} →* WittVector p k)
      (fun _ ↦ DeltaRing.delta_one) ⟶ Y)) := by
  let e := Equiv.ofBijective _ ((Prism.isFramed_wittVector (p := p) (k := k)).bijective Y)
  have h1 (τ τ' : Framing (fun j : PEmpty.{u + 1} ↦ Ideal.Quotient.mk Prism.wittVector.ideal (j.elim : WittVector p k)) Y) : τ = τ' :=
    Framing.ext (MonoidHom.ext fun q ↦ (map_one τ.sec).trans (map_one τ'.sec).symm) (funext fun j ↦ j.elim)
  let τ : Framing (fun j : PEmpty.{u + 1} ↦ Ideal.Quotient.mk Prism.wittVector.ideal (j.elim : WittVector p k)) Y :=
    ⟨1, fun j ↦ j.elim, fun _ ↦ map_one Y.proj, fun _ ↦ Y.deltaLogStructure.deltaLog_one, fun j ↦ j.elim, fun j ↦ j.elim⟩
  exact ⟨⟨⟨e.symm τ⟩, fun f ↦ e.injective (h1 _ _)⟩⟩

/-! ### 4. An object without a framing -/

section NoFraming

attribute [local instance] DeltaRing.qDeRham

variable (p) in
/-- The crystalline prism of the ring `ℤ_p⟦X⟧` with `φ(1 + X) = (1 + X) ^ p`. -/
noncomputable def crystallineQ : Prism p ℤ_[p]⟦X⟧ :=
  Prism.crystalline (PowerSeries.isRegular_natCast_iff.mpr PadicInt.isRegular_natCast_p) (by
    simpa using isDerivedComplete_powerSeries (p : ℤ_[p]) (f := (p : ℤ_[p]⟦X⟧)) (by simp))

theorem isBounded_crystallineQ : (crystallineQ p).IsBounded := Prism.isBounded_crystalline _ _

/-- No lift `t` of `X` along `ℤ_p⟦X⟧ → 𝔽_p⟦X⟧` satisfies `φ(t) = t ^ p`: the coefficients of `X` in both sides are different modulo
`p ^ 2`. -/
theorem delta_ne_zero_of_mk_eq {t : ℤ_[p]⟦X⟧} (ht : t - PowerSeries.X ∈ Ideal.span {(p : ℤ_[p]⟦X⟧)}) : DeltaRing.delta p t ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.1 ht
  obtain rfl : t = PowerSeries.X + (p : ℤ_[p]⟦X⟧) * g := by linear_combination hg
  have key (x : ℤ_[p]⟦X⟧) : (p : ℤ_[p]⟦X⟧) * DeltaRing.delta p x = cyclotomicFrobenius p (AlgHom.id ℤ_[p] ℤ_[p]) x - x ^ p := by
    rw [← DeltaRing.frobenius_qDeRham, DeltaRing.frobenius_apply]; ring
  have h1 := key (PowerSeries.X + (p : ℤ_[p]⟦X⟧) * g)
  have h2 := key g
  rw [h, mul_zero, map_add, cyclotomicFrobenius_X, map_mul, map_natCast] at h1
  have h3 := congrArg (PowerSeries.coeff 1) (show (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ p =
      1 + (PowerSeries.X + (p : ℤ_[p]⟦X⟧) * g) ^ p - (p : ℤ_[p]⟦X⟧) * (g ^ p + (p : ℤ_[p]⟦X⟧) * DeltaRing.delta p g) by
    linear_combination -h1 + (p : ℤ_[p]⟦X⟧) * h2)
  have h4 (f : ℤ_[p]⟦X⟧) : PowerSeries.coeff 1 ((p : ℤ_[p]⟦X⟧) * f) = p * PowerSeries.coeff 1 f := by
    rw [← map_natCast (PowerSeries.C (R := ℤ_[p])), PowerSeries.coeff_C_mul]
  have hp := (Fact.out : p.Prime)
  obtain ⟨m, hm⟩ : ∃ m, p - 1 = m + 1 := ⟨p - 2, by have := hp.two_le; omega⟩
  simp only [map_add, map_sub, h4, PowerSeries.coeff_one_pow, PowerSeries.coeff_one_X, PowerSeries.coeff_one, map_one, map_mul, map_natCast,
    PowerSeries.constantCoeff_X, hm] at h3
  rw [ite_eq_right one_ne_zero, zero_add, zero_add, zero_add, add_zero, one_pow, mul_pow, pow_succ (p : ℤ_[p])] at h3
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine PadicInt.prime_p.not_isUnit (isUnit_of_dvd_one (Dvd.intro
    ((1 + (p : ℤ_[p]) * PowerSeries.coeff 1 g) * (p : ℤ_[p]) ^ m * PowerSeries.constantCoeff g ^ (m + 1) -
    PowerSeries.coeff 1 g * PowerSeries.constantCoeff g ^ (m + 1) - PowerSeries.coeff 1 (DeltaRing.delta p g)) ?_))
  refine mul_left_cancel₀ hp0 ?_
  linear_combination -h3

/-- **Not every object has a framing**, so the covers in 7.6 (b) are needed: the element `X` of `𝔽_p⟦X⟧` has no lift with `δ = 0`. -/
example : IsEmpty (Framing (p := p) (fun _ : PUnit.{1} ↦ Ideal.Quotient.mk (crystallineQ p).ideal PowerSeries.X)
    ((crystallineQ p).logPrism isBounded_crystallineQ (1 : PUnit.{1} →* _) fun _ ↦ DeltaRing.delta_one)) :=
  ⟨fun σ ↦ by
    let t : ℤ_[p]⟦X⟧ := σ.coord PUnit.unit
    have h : t - PowerSeries.X ∈ (crystallineQ p).ideal := (Ideal.Quotient.eq ..).1 (σ.mk_coord PUnit.unit)
    rw [crystallineQ, Prism.crystalline_ideal] at h
    exact delta_ne_zero_of_mk_eq h (σ.delta_coord PUnit.unit)⟩

end NoFraming

/-! ### 5. The log point, and coordinates without log structure -/

/-- **The log point** (`proofs.md`, 7.9, item 5): over `𝔽_p` with the chart `ℕ → 𝔽_p`, `1 ↦ 0`, there is a framed log prism, and the
image of `1 ∈ ℕ` in its ring is not `0`. -/
theorem exists_isFramed_logPoint : ∃ (X : ChartedLogPrism p (R := .of (ZMod p)) (coordChart (fun _ : PUnit.{1} ↦ (0 : ZMod p))))
    (σ : Framing (fun j : PEmpty.{1} ↦ j.elim) X), IsFramed σ ∧ X.str (σ.sec (coord ⟨⟩)) ≠ 0 := by
  obtain ⟨X, σ, f, h, U⟩ := exists_isFramed_of_isInitial (p := p) PrismsOver.isInitialPadicInt Prism.isCrystalline_padicInt.isOrientable
    (fun _ : PUnit.{1} ↦ (0 : ZMod p)) (fun j : PEmpty.{1} ↦ j.elim) 0 (by rintro (_ | ⟨⟨⟩⟩); exact (map_zero _).trans (map_zero _).symm)
  refine ⟨X, σ, h, fun h0 ↦ ?_⟩
  have : Nontrivial (PrismsOver.padicInt (p := p)).right.obj := inferInstanceAs (Nontrivial ℤ_[p])
  exact U.ne Prism.isCrystalline_padicInt.isOrientable (.inl ⟨⟩) (h0.trans (map_zero _).symm)

/-- **With and without log structure**: over `𝔽_p`, with the coordinate `0` and without log structure, there is an object with two lifts
`t` and `0` of the coordinate that have `δ = 0`, and `t` is not a multiple of `0`. -/
example : ∃ (X : ChartedLogPrism p (R := .of (ZMod p)) (coordChart (fun j : PEmpty.{1} ↦ (j.elim : ZMod p))))
    (σ τ : Framing (fun _ : PUnit.{1} ↦ (0 : ZMod p)) X), ∀ v, σ.coord ⟨⟩ ≠ v * τ.coord ⟨⟩ := by
  obtain ⟨X, σ, f, -, U⟩ := exists_isFramed_of_isInitial (p := p) PrismsOver.isInitialPadicInt Prism.isCrystalline_padicInt.isOrientable
    (fun j : PEmpty.{1} ↦ (j.elim : ZMod p)) (fun _ : PUnit.{1} ↦ (0 : ZMod p)) 0
    (by rintro (⟨⟨⟩⟩ | _); exact (map_zero _).trans (map_zero _).symm)
  refine ⟨X, σ, { σ with
    coord := 0
    mk_coord := fun _ ↦ (map_zero _).trans (map_zero _).symm
    delta_coord := fun _ ↦ DeltaRing.delta_zero }, fun v h0 ↦ ?_⟩
  have : Nontrivial (PrismsOver.padicInt (p := p)).right.obj := inferInstanceAs (Nontrivial ℤ_[p])
  exact U.ne Prism.isCrystalline_padicInt.isOrientable (.inr ⟨⟩) (h0.trans ((mul_zero v).trans (map_zero _).symm))

/-- With log structure, the images of two sections always differ by units. -/
example {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R} {N' : Type*} {x : N' → R} {X : ChartedLogPrism p θ}
    (σ τ : Framing x X) (q : P) : ∃ v : X.base.ringˣ, X.str (σ.sec q) = v * X.str (τ.sec q) := by
  obtain ⟨v, hv, -⟩ := existsUnique_twist τ.proj_sec σ.proj_sec
  refine ⟨v q, ?_⟩
  rw [← hv, twist_apply, map_mul, X.isLiftChart.apply_unitHom]

end TauCeti
