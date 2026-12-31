/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.EtaleFrame
public import LogPrismatic.Prismatic.Log.Split
import Mathlib.RingTheory.Etale.Basic

/-!
# Prisms with a framing over their own quotient

Let `(A, I)` be a bounded prism and `R = A / I`. A homomorphism `P → A` and elements `t j` of `A`, all with `δ = 0`, give a log prism over
the chart `P → R` with the ring `A`, and a framing of it for the images of the `t j`. By `proofs.md`, 7.8, it is universal if `A` is a
completion of an étale algebra over `W(k)[P][X_j]`. This file gives the two cases that are used for coordinates `X_j`: all of them in the
log structure, or none.

## Main definitions

* `TauCeti.Prism.logPrism`: the log prism on `(A, I)` given by `P → A`.
* `TauCeti.Prism.framing`: its framing.
* `TauCeti.CoordLogPrism.framing`: the framing of a log prism given by coordinates `t j` with `δ_log = 0`.

## Main results

* `TauCeti.Prism.isFramed_framing`: the criterion of `isFramed_of_etale` for this framing.
* `TauCeti.ChartedLogPrism.isFramed_of_etale_coord`, `TauCeti.Prism.isFramed_framing_coord`: `P = ℕ ^ J`, and no other coordinates.
* `TauCeti.Prism.isFramed_framing_trivial`: `P = 1`, and coordinates `X j` for `j ∈ J`.

## Tau Ceti

BreuilKisinModules, Layer 4, for the Breuil–Kisin log prism.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti.Prism

open EtaleLift

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A] (Q : Prism p A) (hQ : Q.IsBounded)
  {P : Type u} [CommMonoid P] (α : P →* A) (hα : ∀ q, DeltaRing.delta p (α q) = 0) {N' : Type*} (t : N' → A)
  (ht : ∀ j, DeltaRing.delta p (t j) = 0)

omit [Fact p.Prime] in
/-- If `δ` vanishes on the `t j`, it vanishes on all products of them. -/
theorem _root_.TauCeti.delta_coordChart {J : Type*} {t : J → A} (ht : ∀ j, DeltaRing.delta p (t j) = 0) (q : Multiplicative (J →₀ ℕ)) :
    DeltaRing.delta p (coordChart t q) = 0 := by
  let K : Submonoid A :=
    { carrier := {a | DeltaRing.delta p a = 0}
      one_mem' := DeltaRing.delta_one
      mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) ↦ by simp [DeltaRing.delta_mul, ha, hb] }
  have h : coordChart t = K.subtype.comp (coordChart fun j ↦ (⟨t j, ht j⟩ : K)) := coordChart_hom_ext fun j ↦ by simp
  rw [h]
  exact (coordChart (fun j ↦ (⟨t j, ht j⟩ : K)) q).2

/-- The log prism on `(A, I)` over the chart `P → A / I`, for a homomorphism `P → A` with `δ = 0` on its image. -/
noncomputable def logPrism :
    ChartedLogPrism p (R := .of (A ⧸ Q.ideal)) ((Ideal.Quotient.mk Q.ideal : A →* A ⧸ Q.ideal).comp α) :=
  .split (PrismsOver.mk (R := .of (A ⧸ Q.ideal)) Q hQ (RingHom.id _)) α (fun _ ↦ rfl) (.ofDeltaEqZero hα)

/-- The framing of `logPrism` given by the elements of `P` and by the elements `t j` of `A` with `δ (t j) = 0`. -/
noncomputable def framing : ChartedLogPrism.Framing (fun j ↦ Ideal.Quotient.mk Q.ideal (t j)) (Q.logPrism hQ α hα) where
  sec := .inl _ _
  coord := t
  proj_sec _ := rfl
  deltaLog_sec q := (DeltaLogStructure.deltaLog_coprodUnits_inl (.ofDeltaEqZero hα) _ q).trans (DeltaLogStructure.deltaLog_ofDeltaEqZero hα q)
  mk_coord _ := rfl
  delta_coord := ht

theorem str_framing (q : P) : (Q.logPrism hQ α hα).str ((Q.framing hQ α hα t ht).sec q) = α q := by
  change α q * ((1 : Aˣ) : A) = α q
  rw [Units.val_one, mul_one]

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] {E : Type*} [CommRing E]

section

variable [Algebra (MvPolynomial N' (MonoidAlgebra (WittVector p k) P)) E]

/-- The criterion of `proofs.md`, 7.8, for the framing on `(A, I)`. -/
theorem isFramed_framing [Algebra.FormallyEtale (MvPolynomial N' (MonoidAlgebra (WittVector p k) P)) E] (hI : Q.IsOrientable)
    (l : E →+* A) (hP : ∀ q : P, l (monomial p k N' E q) = α q) (hN : ∀ j : N', l (var p k P E j) = t j)
    (𝔞 : Ideal E) (h𝔞 : 𝔞.map l ≤ Q.adicIdeal) (hd : IsAdicDense l 𝔞) : ChartedLogPrism.IsFramed (Q.framing hQ α hα t ht) :=
  ChartedLogPrism.isFramed_of_etale (k := k) _ hI Function.bijective_id l
    (fun q ↦ (hP q).trans (Q.str_framing hQ α hα t ht q).symm) hN 𝔞 h𝔞 hd

end

/-- An étale algebra stays étale if the base is replaced by an isomorphic ring. -/
theorem _root_.TauCeti.formallyEtale_of_ringEquiv {Λ Λ₀ : Type*} [CommRing Λ] [CommRing Λ₀] [Algebra Λ₀ E] [Algebra.FormallyEtale Λ₀ E]
    [Algebra Λ E] (e : Λ ≃+* Λ₀) (h : ∀ x, algebraMap Λ E x = algebraMap Λ₀ E (e x)) : Algebra.FormallyEtale Λ E := by
  algebraize [e.toRingHom]
  have : IsScalarTower Λ Λ₀ E := .of_algebraMap_eq h
  have : Algebra.FormallyEtale Λ Λ₀ := .of_equiv (AlgEquiv.ofCommutes e fun _ ↦ rfl)
  exact .comp Λ Λ₀ E

variable {J : Type u} [Algebra (MvPolynomial J (WittVector p k)) E] [Algebra.FormallyEtale (MvPolynomial J (WittVector p k)) E]

variable (p k J) in
/-- The polynomial ring over `W(k)` as the monoid algebra of `ℕ ^ J`. -/
noncomputable def coordEquiv :
    MvPolynomial PEmpty.{u + 1} (MonoidAlgebra (WittVector p k) (Multiplicative (J →₀ ℕ))) ≃+* MvPolynomial J (WittVector p k) :=
  (MvPolynomial.isEmptyRingEquiv _ _).trans (AddMonoidAlgebra.toMultiplicative _ _).symm

variable (p k J) in
/-- The polynomial ring over the monoid algebra of the trivial monoid. -/
noncomputable def trivialEquiv :
    MvPolynomial J (MonoidAlgebra (WittVector p k) PUnit.{u + 1}) ≃+* MvPolynomial J (WittVector p k) :=
  MvPolynomial.mapEquiv J (MonoidAlgebra.uniqueRingEquiv PUnit)

omit [CharP k p] [PerfectRing k p] in
theorem coordEquiv_C_of (j : J) : coordEquiv p k J (.C (.of _ _ (coord j))) = .X j := by
  rw [coord_eq, coordEquiv, RingEquiv.trans_apply, MvPolynomial.isEmptyRingEquiv, RingEquiv.symm_apply_eq]
  simp [MvPolynomial.X, MvPolynomial.monomial]

/-- The criterion of `proofs.md`, 7.8, for coordinates with log structure. The ring `E` is étale over `W(k)[X_j : j ∈ J]`. -/
theorem _root_.TauCeti.ChartedLogPrism.isFramed_of_etale_coord {R : CommRingCat.{u}} {θ : Multiplicative (J →₀ ℕ) →* R} {N' : Type*} [IsEmpty N']
    {x : N' → R} {X : ChartedLogPrism p θ} (σ : ChartedLogPrism.Framing x X) (hX : X.IsOrientable) (hR : Function.Bijective X.base.structureMap)
    (l : E →+* X.base.ring) (hl : ∀ j, l (algebraMap (MvPolynomial J (WittVector p k)) E (.X j)) = X.str (σ.sec (coord j)))
    (𝔞 : Ideal E) (h𝔞 : 𝔞.map l ≤ X.base.right.prism.adicIdeal) (hd : IsAdicDense l 𝔞) : ChartedLogPrism.IsFramed σ := by
  let e : MvPolynomial N' (MonoidAlgebra (WittVector p k) (Multiplicative (J →₀ ℕ))) ≃+* MvPolynomial J (WittVector p k) :=
    (MvPolynomial.isEmptyRingEquiv _ _).trans ((MvPolynomial.isEmptyRingEquiv _ PEmpty.{u + 1}).symm.trans (coordEquiv p k J))
  have he (j : J) : e (.C (.of _ _ (coord j))) = .X j := by
    rw [← coordEquiv_C_of (p := p) (k := k)]
    simp [e]
  algebraize [(algebraMap (MvPolynomial J (WittVector p k)) E).comp e.toRingHom]
  have := formallyEtale_of_ringEquiv (E := E) e fun _ ↦ rfl
  refine ChartedLogPrism.isFramed_of_etale (k := k) σ hX hR l (fun q ↦ ?_) isEmptyElim 𝔞 h𝔞 hd
  refine DFunLike.congr_fun (f := (l : E →* X.base.ring).comp (monomial p k N' E)) (g := X.str.comp σ.sec) (coordChart_hom_ext fun j ↦ ?_) q
  refine Eq.trans ?_ (hl j)
  exact congrArg (fun y ↦ l (algebraMap (MvPolynomial J (WittVector p k)) E y)) (he j)

/-- The criterion of `proofs.md`, 7.8, for coordinates with log structure and the framing on `(A, I)`. -/
theorem isFramed_framing_coord (hI : Q.IsOrientable) (α : Multiplicative (J →₀ ℕ) →* A) (hα : ∀ q, DeltaRing.delta p (α q) = 0)
    (l : E →+* A) (hl : ∀ j, l (algebraMap (MvPolynomial J (WittVector p k)) E (.X j)) = α (coord j))
    (𝔞 : Ideal E) (h𝔞 : 𝔞.map l ≤ Q.adicIdeal) (hd : IsAdicDense l 𝔞) :
    ChartedLogPrism.IsFramed (Q.framing hQ α hα (N' := PEmpty.{u + 1}) (fun j ↦ j.elim) fun j ↦ j.elim) :=
  ChartedLogPrism.isFramed_of_etale_coord (k := k) _ hI Function.bijective_id l
    (fun j ↦ (hl j).trans (Q.str_framing hQ α hα _ _ _).symm) 𝔞 h𝔞 hd

/-- The criterion of `proofs.md`, 7.8, for coordinates without log structure. The ring `E` is étale over `W(k)[X_j : j ∈ J]`. -/
theorem isFramed_framing_trivial (hI : Q.IsOrientable) (t : J → A) (ht : ∀ j, DeltaRing.delta p (t j) = 0)
    (l : E →+* A) (hl : ∀ j, l (algebraMap (MvPolynomial J (WittVector p k)) E (.X j)) = t j)
    (𝔞 : Ideal E) (h𝔞 : 𝔞.map l ≤ Q.adicIdeal) (hd : IsAdicDense l 𝔞) :
    ChartedLogPrism.IsFramed (Q.framing hQ (1 : PUnit.{u + 1} →* A) (fun _ ↦ DeltaRing.delta_one) t ht) := by
  algebraize [(algebraMap (MvPolynomial J (WittVector p k)) E).comp (trivialEquiv p k J).toRingHom]
  have := formallyEtale_of_ringEquiv (E := E) (trivialEquiv p k J) fun _ ↦ rfl
  refine Q.isFramed_framing hQ _ _ t ht (k := k) hI l (fun q ↦ ?_) (fun j ↦ ?_) 𝔞 h𝔞 hd
  · change l (algebraMap (MvPolynomial J (WittVector p k)) E (trivialEquiv p k J (.C (.of _ _ q)))) = _
    simp [trivialEquiv]
  · refine Eq.trans ?_ (hl j)
    change l (algebraMap (MvPolynomial J (WittVector p k)) E (trivialEquiv p k J (.X j))) = _
    simp [trivialEquiv]

end TauCeti.Prism

/-! ### Log prisms given by coordinates -/

namespace TauCeti.CoordLogPrism

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {J : Type u} {x : J → R} (X : CoordLogPrism p x)

theorem snd_pair_eq_zero (h : ∀ j, X.d j = 0) (q : Multiplicative (J →₀ ℕ)) : (X.pair q).snd = 0 := by
  let K : Submonoid (LogPair p X.base.ring) :=
    { carrier := {a | a.snd = 0}
      one_mem' := rfl
      mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) ↦ by simp [ha, hb] }
  have h1 : X.pair = K.subtype.comp (coordChart fun j ↦ (⟨⟨X.t j, X.d j, X.pow_mul_d j⟩, h j⟩ : K)) := coordChart_hom_ext fun j ↦ by simp
  rw [h1]
  exact (coordChart (fun j ↦ (⟨⟨X.t j, X.d j, X.pow_mul_d j⟩, h j⟩ : K)) q).2

/-- The framing given by the lifts `t j`, if all `d j` are `0`. All coordinates are in the log structure. -/
noncomputable def framing (h : ∀ j, X.d j = 0) {N' : Type*} [IsEmpty N'] {y : N' → R} : ChartedLogPrism.Framing y X.toCharted where
  sec := .inl _ _
  coord := isEmptyElim
  proj_sec _ := rfl
  deltaLog_sec q := (DeltaLogStructure.deltaLog_coprodUnits_inl _ _ q).trans (X.snd_pair_eq_zero h q)
  mk_coord := isEmptyElim
  delta_coord := isEmptyElim

theorem str_framing (h : ∀ j, X.d j = 0) {N' : Type*} [IsEmpty N'] {y : N' → R} (j : J) :
    X.toCharted.str ((X.framing h (y := y)).sec (coord j)) = X.t j := by
  change (X.pair (coord j)).fst * ((1 : X.base.ringˣ) : X.base.ring) = _
  rw [Units.val_one, mul_one, pair_coord]

end TauCeti.CoordLogPrism
