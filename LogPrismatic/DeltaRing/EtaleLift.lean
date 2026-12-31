/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import TauCeti.RingTheory.DeltaRing.WittSection
public import TauCeti.RingTheory.WittVector.AdicLift
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Lifting maps out of étale algebras over `W(k)[P][X_j]`

Let `k` be a perfect ring of characteristic `p` and `Λ = W(k)[P][X_j]` the polynomial ring over a monoid algebra of the Witt vectors. A
ring map from an étale `Λ`-algebra to a complete ring is determined by its reduction, by the images of `P` and by the images of the
`X_j`, and these can be prescribed. This is the part of `proofs.md`, 7.8, that mentions no prisms.

## Main results

* `TauCeti.EtaleLift.hom_ext`: uniqueness of the lift.
* `TauCeti.EtaleLift.exists_lift`: existence of the lift.
* `TauCeti.EtaleLift.map_delta`: a ring map of `δ`-rings commutes with `δ` on the image of an étale `Λ`-algebra, if `δ` vanishes on
  the images of `P` and the `X_j`.

## Tau Ceti

[PrismaticCohomologyPartI], §1.1. The proofs use `WittVector.adicLift` of Tau Ceti for the Witt vectors.
-/

@[expose] public section

open TauCeti.DeltaRing

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {T : Type*} [CommRing T]

/-- For an ideal `J` that contains `p`, the powers of the ideal of all `(a, b)` with `a ∈ J` in the Witt vectors of length two. -/
theorem comap_constantCoeff_pow_succ_le {J : Ideal T} (hp : (p : T) ∈ J) (n : ℕ) :
    (J.comap (constantCoeff (p := p) (n := 2))) ^ (n + 1) ≤ RingHom.ker (map (p := p) 2 (Ideal.Quotient.mk (J ^ n))) := by
  have hp1 := (Fact.out : p.Prime).one_lt
  have key (n : ℕ) (x : TruncatedWittVector p 2 T) : x ∈ RingHom.ker (map (p := p) 2 (Ideal.Quotient.mk (J ^ n))) ↔
      x.coeff 0 ∈ J ^ n ∧ x.coeff 1 ∈ J ^ n := by
    rw [RingHom.mem_ker]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
    · simpa [Ideal.Quotient.eq_zero_iff_mem] using congrArg (fun y ↦ TruncatedWittVector.coeff 0 y) h
    · simpa [Ideal.Quotient.eq_zero_iff_mem] using congrArg (fun y ↦ TruncatedWittVector.coeff 1 y) h
    · ext i
      fin_cases i <;> simpa [Ideal.Quotient.eq_zero_iff_mem]
  induction n with
  | zero => intro x _; exact (key 0 x).2 (by simp)
  | succ n ih =>
    rw [pow_succ', Ideal.mul_le]
    intro x hx y hy
    have hx0 : x.coeff 0 ∈ J := by simpa [constantCoeff_apply] using hx
    have hy' : y.coeff 0 ∈ J ^ (n + 1) := by
      have h1 : (J.comap (constantCoeff (p := p) (n := 2))) ^ (n + 1) ≤ (J ^ (n + 1)).comap (constantCoeff (p := p) (n := 2)) :=
        Ideal.le_comap_pow _ _
      simpa [constantCoeff_apply] using h1 hy
    have hy1 := ((key n y).1 (ih hy)).2
    rw [key]
    refine ⟨?_, ?_⟩
    · simpa using Ideal.mul_mem_left _ (x.coeff 0) hy'
    · rw [mul_coeff_one]
      refine add_mem (add_mem ?_ ?_) ?_
      · rw [pow_succ']
        exact Ideal.mul_mem_mul (Ideal.pow_mem_of_mem _ hx0 _ (by omega)) hy1
      · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hy' _ (by omega))
      · rw [mul_assoc, mul_left_comm, pow_succ']
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hp hy1)

end TruncatedWittVector

namespace TauCeti.EtaleLift

open Ideal MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] {P : Type*} [CommMonoid P] {N : Type*}
  {E : Type*} [CommRing E] [Algebra (MvPolynomial N (MonoidAlgebra (WittVector p k) P)) E]

local notation "Λ" => MvPolynomial N (MonoidAlgebra (WittVector p k) P)

variable (p k N E) in
/-- The image of an element of the monoid `P`. -/
noncomputable def monomial : P →* E :=
  (algebraMap Λ E : Λ →* E).comp ((C : _ →+* Λ) |>.toMonoidHom.comp (MonoidAlgebra.of (WittVector p k) P))

variable (p k P E) in
/-- The image of the variable `X j`. -/
noncomputable def var (j : N) : E := algebraMap Λ E (X j)

variable {T : Type*} [CommRing T]

/-- Uniqueness of lifts (`proofs.md`, 7.8, fact (L)). -/
theorem hom_ext [Algebra.FormallyUnramified Λ E] {K : Ideal T} [IsHausdorff K T] (hp : (p : T) ∈ K) {f g : E →+* T}
    (h : ∀ x, Ideal.Quotient.mk K (f x) = Ideal.Quotient.mk K (g x))
    (hP : ∀ q : P, f (monomial p k N E q) = g (monomial p k N E q)) (hX : ∀ j : N, f (var p k P E j) = g (var p k P E j)) : f = g := by
  have hΛ : f.comp (algebraMap Λ E) = g.comp (algebraMap Λ E) := by
    refine MvPolynomial.ringHom_ext' (MonoidAlgebra.ringHom_ext' ?_ (MonoidHom.ext hP)) hX
    exact WittVector.eq_of_mk_comp_eq hp (RingHom.ext fun x ↦ h _)
  algebraize [f.comp (algebraMap Λ E)]
  let f' : E →ₐ[Λ] T := { f with commutes' := fun _ ↦ rfl }
  let g' : E →ₐ[Λ] T := { g with commutes' := fun x ↦ (RingHom.congr_fun hΛ x).symm }
  have h1 : f' = g' := Algebra.FormallyUnramified.ext_of_iInf (I := K) (by
    refine eq_bot_iff.2 fun x hx ↦ IsHausdorff.haus ‹_› x fun n ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact Ideal.mem_iInf.1 hx n) h
  exact RingHom.ext fun x ↦ DFunLike.congr_fun h1 x

/-- Existence of lifts (`proofs.md`, 7.8, fact (L)). -/
theorem exists_lift [Algebra.FormallySmooth Λ E] {K : Ideal T} [IsAdicComplete K T] (hp : (p : T) ∈ K) (g₀ : E →+* T ⧸ K)
    (s : P →* T) (hs : ∀ q, Ideal.Quotient.mk K (s q) = g₀ (monomial p k N E q))
    (t : N → T) (ht : ∀ j, Ideal.Quotient.mk K (t j) = g₀ (var p k P E j)) :
    ∃ g : E →+* T, (∀ x, Ideal.Quotient.mk K (g x) = g₀ x) ∧ (∀ q, g (monomial p k N E q) = s q) ∧
      ∀ j : N, g (var p k P E j) = t j := by
  let w : WittVector p k →+* T ⧸ K := g₀.comp ((algebraMap Λ E).comp (C.comp MonoidAlgebra.singleOneRingHom))
  have hw : ∀ a ∈ Ideal.span {(p : WittVector p k)}, w a = 0 := fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_natCast, ← map_natCast (Ideal.Quotient.mk K) p, Ideal.Quotient.eq_zero_iff_mem.2 hp, mul_zero]
  let φ : k →+* T ⧸ K := (Ideal.Quotient.lift _ w hw).comp
      (WittVector.quotientPEquiv (p := p) (k := k)).symm.toRingHom
  have hφ (x : WittVector p k) : Ideal.Quotient.mk K (WittVector.adicLift K φ x) = w x := by
    rw [WittVector.mk_adicLift]
    have h1 : (WittVector.quotientPEquiv (p := p) (k := k)).symm (x.coeff 0) = Ideal.Quotient.mk _ x :=
      (RingEquiv.symm_apply_eq _).2 (WittVector.quotientPEquiv_mk x).symm
    change Ideal.Quotient.lift _ w hw ((WittVector.quotientPEquiv (p := p) (k := k)).symm (x.coeff 0)) = _
    rw [h1, Ideal.Quotient.lift_mk]
  let l : Λ →+* T := MvPolynomial.eval₂Hom (MonoidAlgebra.liftNCRingHom (WittVector.adicLift K φ) s fun _ _ ↦ .all _ _) t
  have hlP (q : P) : l (C (MonoidAlgebra.of _ P q)) = s q := by simp [l]
  have hlX (j : N) : l (X j) = t j := by simp [l]
  have hl : (Ideal.Quotient.mk K).comp l = g₀.comp (algebraMap Λ E) := by
    refine MvPolynomial.ringHom_ext' (MonoidAlgebra.ringHom_ext' (RingHom.ext fun x ↦ ?_) (MonoidHom.ext fun q ↦ ?_)) fun j ↦ ?_
    · refine Eq.trans ?_ (hφ x)
      simp [l]
    · exact (congrArg _ (hlP q)).trans (hs q)
    · exact (congrArg _ (hlX j)).trans (ht j)
  algebraize [l]
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := K)
    ({ g₀ with commutes' := fun x ↦ (RingHom.congr_fun hl x).symm } : E →ₐ[Λ] T ⧸ K)
  exact ⟨g, fun x ↦ DFunLike.congr_fun hg x, fun q ↦ (g.commutes _).trans (hlP q), fun j ↦ (g.commutes _).trans (hlX j)⟩

/-- A ring map of `δ`-rings `g : A → T` commutes with `δ` on the image of `E`, if `δ` vanishes on the images of `P` and of the
variables in `A` and in `T`. -/
theorem map_delta [Algebra.FormallyUnramified Λ E] {A : Type*} [CommRing A] [DeltaRing p A] [DeltaRing p T] {K : Ideal T}
    [IsHausdorff K T] (hp : (p : T) ∈ K) (l : E →+* A) (g : A →+* T)
    (hP : ∀ q : P, delta p (l (monomial p k N E q)) = 0) (hX : ∀ j : N, delta p (l (var p k P E j)) = 0)
    (hP' : ∀ q : P, delta p (g (l (monomial p k N E q))) = 0) (hX' : ∀ j : N, delta p (g (l (var p k P E j))) = 0) (x : E) :
    g (delta p (l x)) = delta p (g (l x)) := by
  have hK : (p : TruncatedWittVector p 2 T) ∈ K.comap (TruncatedWittVector.constantCoeff (p := p) (n := 2)) := by
    simpa using hp
  have : IsHausdorff (K.comap (TruncatedWittVector.constantCoeff (p := p) (n := 2))) (TruncatedWittVector p 2 T) := by
    refine ⟨fun x hx ↦ ?_⟩
    have h1 (n : ℕ) (i : Fin 2) : x.coeff i ∈ K ^ n := by
      have h2 := hx (n + 1)
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at h2
      have h3 := congrArg (TruncatedWittVector.coeff i) (TruncatedWittVector.comap_constantCoeff_pow_succ_le hp n h2)
      simpa [Ideal.Quotient.eq_zero_iff_mem] using h3
    ext i
    refine (IsHausdorff.haus ‹IsHausdorff K T› _ fun n ↦ ?_).trans (TruncatedWittVector.coeff_zero ..).symm
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact h1 n i
  have h := hom_ext (k := k) (P := P) (N := N) hK (f := ((TruncatedWittVector.map 2 g).comp (wittSection p A)).comp l)
    (g := ((wittSection p T).comp g).comp l) (fun x ↦ (Ideal.Quotient.eq ..).2 (by
      rw [Ideal.mem_comap, map_sub]
      simp [TruncatedWittVector.constantCoeff_apply])) (fun q ↦ ?_) fun j ↦ ?_
  · simpa using congrArg (TruncatedWittVector.coeff 1) (RingHom.congr_fun h x)
  · ext i
    fin_cases i <;> simp [hP, hP']
  · ext i
    fin_cases i <;> simp [hX, hX']

end TauCeti.EtaleLift
