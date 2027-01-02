/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.EtaleFraming
public import LogPrismatic.Prismatic.Log.StandardFrame
import LogPrismatic.Prismatic.Etale.QuotientRing

/-!
# Framed charts

Let `R` be a `p`-complete ring and `x j` elements of `R` for `j ∈ J`. They are a **framed chart** if there is a prism `(A, I)` with `A / I ≅ R` and
lifts `t j ∈ A` of the `x j` with `δ (t j) = 0`, such that `(A, I)` is a framed object in two ways: for the log structure given by
`ℕ ^ J → R`, `e j ↦ x j`, and for the trivial log structure with the coordinates `x j`.

## Main definitions

* `TauCeti.IsFramedChart`.

## Main results

* `TauCeti.IsFramedChart.of_isEtale`: the images in an étale algebra are a framed chart.
* `TauCeti.Prism.isFramedChart`: the criterion of `proofs.md`, 7.8.

## Tau Ceti

BreuilKisinModules, Layer 4.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

namespace ChartedLogPrism

/-- The framed objects that occur in a framed chart depend only on the lifts. -/
theorem isFramed_ofLiftFraming_congr {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ θ' : P →* R} {S : PrismsOver p R} {α α' : P →* S.ring}
    {N' : Type*} {x x' : N' → R} {t t' : N' → S.ring} {hα : ∀ q, Ideal.Quotient.mk S.ideal (α q) = S.structureMap (θ q)}
    {hδ : ∀ q, DeltaRing.delta p (α q) = 0} {ht : ∀ j, Ideal.Quotient.mk S.ideal (t j) = S.structureMap (x j)}
    {ht' : ∀ j, DeltaRing.delta p (t j) = 0} (h : IsFramed (ofLiftFraming S α hα hδ t ht ht')) (h₁ : θ = θ') (h₂ : α = α') (h₃ : x = x')
    (h₄ : t = t') (hα') (hδ') (ht₁) (ht₂) : IsFramed (ofLiftFraming (θ := θ') (x := x') S α' hα' hδ' t' ht₁ ht₂) := by
  subst h₁ h₂ h₃ h₄
  exact h

end ChartedLogPrism

open ChartedLogPrism

section

variable {R : CommRingCat.{u}} {J : Type u}

theorem PrismsOver.mk_coordChart {S : PrismsOver p R} {x : J → R} {t : J → S.ring} (ht : ∀ j, Ideal.Quotient.mk S.ideal (t j) = S.structureMap (x j))
    (q : Multiplicative (J →₀ ℕ)) : Ideal.Quotient.mk S.ideal (coordChart t q) = S.structureMap (coordChart x q) := by
  refine DFunLike.congr_fun (f := (Ideal.Quotient.mk S.ideal : S.ring →* _).comp (coordChart t)) (g := (S.structureMap : R →* S.ring ⧸ S.ideal).comp (coordChart x))
    (coordChart_hom_ext fun j ↦ ?_) q
  simpa using ht j

/-- The log prism for `ℕ ^ J` given by lifts `t j` with `δ (t j) = 0`, with its framing. -/
noncomputable abbrev coordLiftFraming (S : PrismsOver p R) {x : J → R} {t : J → S.ring}
    (ht : ∀ j, Ideal.Quotient.mk S.ideal (t j) = S.structureMap (x j)) (hδ : ∀ j, DeltaRing.delta p (t j) = 0) :
    Framing (N' := PEmpty.{u + 1}) (fun j ↦ j.elim)
      (ofLift S (coordChart t) (PrismsOver.mk_coordChart ht) (delta_coordChart hδ)) :=
  ofLiftFraming S _ _ _ (fun j ↦ j.elim) (fun j ↦ j.elim) fun j ↦ j.elim

/-- The prism without log structure, with the framing given by lifts `t j` with `δ (t j) = 0`. -/
noncomputable abbrev trivialLiftFraming (S : PrismsOver p R) {x : J → R} {t : J → S.ring}
    (ht : ∀ j, Ideal.Quotient.mk S.ideal (t j) = S.structureMap (x j)) (hδ : ∀ j, DeltaRing.delta p (t j) = 0) :
    Framing x (ofLift (θ := (1 : PUnit.{u + 1} →* R)) S 1 (fun _ ↦ ((map_one _).trans (map_one _).symm)) fun _ ↦ DeltaRing.delta_one) :=
  ofLiftFraming S _ _ _ t ht hδ

variable (p) in
/-- **Framed charts** (`proofs.md`, 7.9). -/
def IsFramedChart (x : J → R) : Prop :=
  ∃ (S : PrismsOver p R) (t : J → S.ring) (ht : ∀ j, Ideal.Quotient.mk S.ideal (t j) = S.structureMap (x j))
    (hδ : ∀ j, DeltaRing.delta p (t j) = 0), Function.Bijective S.structureMap ∧ IsFramed (coordLiftFraming S ht hδ) ∧
      IsFramed (trivialLiftFraming S ht hδ)

end

/-! ### Étale algebras -/

section Etale

open SpfCat (ofRing ofPrism)

open PrismsOver (spfMap)

variable {R R' : CompleteRing.{u} p} {J : Type u}

/-- **Étale algebras over framed charts are framed charts.** -/
theorem IsFramedChart.of_isEtale {x : J → R.ring} (hx : IsFramedChart p x) {f : R ⟶ R'} (hf : CompleteRing.isEtale p f) :
    IsFramedChart p fun j ↦ ((CompleteRing.toRing p).map f).hom (x j) := by
  obtain ⟨T, t, ht, hδ, hb, h₁, h₂⟩ := hx
  obtain ⟨S, a, -, ha, sq⟩ := PrismsOver.exists_etaleExtension hf T
  have hT : IsIso ((SpfCat.completeRing p).map (spfMap T)) := CompleteRing.isIso_of_bijective _ hb
  have hS := SpfCat.isIso_of_isPushout hf sq hT
  have h₃ := mk_extensionCoord (trivialLiftFraming T ht hδ) a
  have h₄ := delta_extensionCoord (trivialLiftFraming T ht hδ) a
  refine ⟨S, fun j ↦ PrismsOver.extensionHom a (t j), h₃, h₄, ?_, ?_, ?_⟩
  · exact @CompleteRing.bijective_of_isIso _ _ _ _ hS
  · refine isFramed_ofLiftFraming_congr (h₁.isFramed_extension ha) (coordChart_hom_ext fun j ↦ ?_) (coordChart_hom_ext fun j ↦ ?_)
      (funext fun j ↦ j.elim) (funext fun j ↦ j.elim) _ _ _ _
    · refine Eq.trans ?_ (coordChart_coord (fun j ↦ ((CompleteRing.toRing p).map f).hom (x j)) j).symm
      exact congrArg ((CompleteRing.toRing p).map f).hom (coordChart_coord x j)
    · rw [coordChart_coord]
      exact congrArg (PrismsOver.extensionHom a) ((str_ofLiftFraming T _ _ _ _ _ (coord j)).trans (coordChart_coord t j))
  · refine isFramed_ofLiftFraming_congr (h₂.isFramed_extension ha) (MonoidHom.ext fun q ↦ map_one _) (MonoidHom.ext fun q ↦ ?_) rfl rfl _ _ _ _
    exact (congrArg (PrismsOver.extensionHom a) (str_ofLiftFraming T _ _ _ _ _ q)).trans (map_one _)

end Etale

/-! ### The criterion -/

section Criterion

variable {A : Type u} [CommRing A] [DeltaRing p A] (Q : Prism p A) (hQ : Q.IsBounded) {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  {E : Type*} [CommRing E] {J : Type u} [Algebra (MvPolynomial J (WittVector p k)) E] [Algebra.FormallyEtale (MvPolynomial J (WittVector p k)) E]

include hQ in
/-- **The criterion for framed charts** (`proofs.md`, 7.8): a bounded prism `(A, I)` with elements `t j` such that `δ (t j) = 0` gives a framed
chart of `A / I` if a ring that is étale over `W(k)[T_j : j ∈ J]` is dense in `A`. -/
theorem Prism.isFramedChart (hI : Q.IsOrientable) (t : J → A) (ht : ∀ j, DeltaRing.delta p (t j) = 0)
    (l : E →+* A) (hl : ∀ j, l (algebraMap (MvPolynomial J (WittVector p k)) E (.X j)) = t j)
    (𝔞 : Ideal E) (h𝔞 : 𝔞.map l ≤ Q.adicIdeal) (hd : IsAdicDense l 𝔞) :
    IsFramedChart p (R := .of (A ⧸ Q.ideal)) fun j ↦ Ideal.Quotient.mk Q.ideal (t j) := by
  let S : PrismsOver p (.of (A ⧸ Q.ideal)) := PrismsOver.mk Q hQ (RingHom.id _)
  refine ⟨S, t, fun _ ↦ rfl, ht, Function.bijective_id, ?_, ?_⟩
  · refine isFramed_of_etale_coord (k := k) _ hI Function.bijective_id l (fun j ↦ ?_) 𝔞 h𝔞 hd
    exact (hl j).trans ((str_ofLiftFraming S _ _ _ _ _ (coord j)).trans (coordChart_coord t j)).symm
  · exact Q.isFramed_framing_trivial hQ (k := k) hI t ht l hl 𝔞 h𝔞 hd

end Criterion

end TauCeti
