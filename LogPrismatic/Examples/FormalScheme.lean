/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.LogFamily
public import LogPrismatic.Prismatic.Log.FormalScheme
public import LogPrismatic.Prismatic.Log.FunctorCech
public import LogPrismatic.Prismatic.Log.FunctorTrivial
public import LogPrismatic.Examples.Monodromy
import LogPrismatic.Examples.Site
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Etale.Field

/-!
# Tests for the log site over a functor and over a formal scheme

These are tests 3 and 4 of `proofs.md`, 11.16, and small tests for the definitions of `proofs.md`, 11.1 to 11.10.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure FormalFunctor

open SpfCat (structureRing ofPrism ofRing completeRing)

attribute [local instance] CompleteRing.topology

variable {p : ℕ} [Fact p.Prime]

/-! ### The affine case -/

section Affine

variable {R : CompleteRing.{u} p}

/-- **Test 4 of `proofs.md`, 11.16**: every log structure on `Spf R` comes from a log structure on the functor of points of the formal scheme
`Spf R`. So the log prisms over the formal scheme are those over the ring. -/
example (L : PrelogStructure (structureRing p) (SpfCat.ring R)) :
    ∃ 𝓛 : LogFamily (structureRing p) (R.spf.points p).onSpf,
      (∃ h : HomOver (𝟙 (SpfCat.ring R)) L.monoid (𝓛.log (LogPrismOverFunctor.spfPoint (𝟙 R.spf))).monoid, IsInverseImage h) ∧
        (LogPrismOverFunctor.ofPoint 𝓛 (T := R) (𝟙 R.spf)).IsEquivalence :=
  let ⟨𝓛, h⟩ := LogPrismOverFunctor.exists_isInverseImage_of_bijective (X := R.spf.points p) (T := R) (x := 𝟙 R.spf)
    (fun T ↦ FormalScheme.bijective_ofPoint_spf R T) L
  ⟨𝓛, h, LogPrismOverFunctor.isEquivalence_ofPoint_spf 𝓛⟩

/-- An étale covering of `R` gives Čech objects over `Spf R` from Čech objects over its members. This is `proofs.md`, 9.11, as a case of 11.9. -/
example {ι : Type} [Finite ι] {S : ι → CompleteRing.{u} p} {f : ∀ i, R ⟶ S i} (hf : CompleteRing.IsEtaleCovering f)
    {𝓛 : LogFamily (structureRing p) (spf R).onSpf} {C : ∀ i, LogPrismOver (𝓛.log (LogPrismOverFunctor.spfPoint (X := spf R) (f i)))}
    (hC : ∀ i, IsCechObject (LogPrismOver.toPrism _) (C i)) : ∃ P : LogPrismOverFunctor 𝓛, IsCechObject (LogPrismOverFunctor.toPrism 𝓛) P :=
  let ⟨P, _, _, h⟩ := LogPrismOverFunctor.exists_isCechObject hf.isAffineEtaleCover hC
  ⟨P, h⟩

/-- For the trivial log structure on a formal scheme, log prisms are prisms `(A, I)` with a map `Spf (A / I) → X`. -/
example (X : FormalScheme.{u}) : (LogPrismOverFunctor.toPoints (LogFamily.unit (structureRing p) (X.points p).onSpf)).IsEquivalence :=
  LogPrismOverFunctor.isEquivalence_toPoints (fun _ ↦ LogFamily.isTrivial_unit _)

end Affine

/-! ### The empty formal scheme -/

/-- **Test 4 of `proofs.md`, 11.16**: all objects over the empty formal scheme have the zero ring. -/
example {X : FormalScheme.{u}} (hX : IsEmpty X) {𝓛 : LogFamily (structureRing p) (X.points p).onSpf} (Z : LogPrismOverFunctor 𝓛) :
    Subsingleton Z.base.obj.obj := by
  by_contra h
  have h1 : Nontrivial (Z.base.obj.obj ⧸ Z.base.obj.prism.ideal) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun h1 ↦ h (subsingleton_of_adicIdeal_eq_top (top_le_iff.mp (h1.ge.trans ?_)))
    exact le_sup_right
  let T : CompleteRing.{u} p := (completeRing p).obj ((ofPrism p).obj Z.base.obj)
  have h2 : Nontrivial T.ring := h1
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T.ring
  let t : T.spf ⟶ X := Z.base.val
  let q : T.spf := FormalScheme.Spf.pointOfIsMaximal m
  exact hX.false (t.hom.base q)

/-! ### Additive functors -/

/-- The constant functor with two points is not additive: an additive functor has one point with values in the zero ring. So the condition
`IsAdditive` cannot be left out where finite products of log prisms are used. -/
example : ¬ IsAdditive (show FormalFunctor.{u} p from (Functor.const _).obj (ULift.{u} Bool)) := fun h ↦ by
  have h1 := (h.bijective (ι := Empty) (T := .of PUnit.{u + 1}) (S := Empty.elim) (fun i ↦ i.elim)
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨PUnit.unit, funext fun i ↦ i.elim⟩⟩).1
  have h2 := h1 (a₁ := ULift.up true) (a₂ := ULift.up false) (funext fun i ↦ i.elim)
  exact Bool.false_ne_true (congrArg ULift.down h2).symm

/-! ### Étale covers that are not open covers -/

section Frobenius

/-- **Test 3 of `proofs.md`, 11.16**: there is an étale covering `𝔽_p ⟶ S` such that the map `Spf S → Spf 𝔽_p` is étale locally surjective, but the
point `𝟙` of `Spf 𝔽_p` with values in `𝔽_p` does not lift. So in the definition of `IsEtaleLocallySurjective` the covering of `T` cannot be left out,
and it cannot be replaced by open covers of `Spf T`, because `Spf 𝔽_p` is a point. -/
example : ∃ (S : CompleteRing.{0} p) (f : CompleteRing.of (ZMod p) ⟶ S),
    IsEtaleLocallySurjective (X := spf (.of (ZMod p))) (fun _ : Unit ↦ ofPoint (X := spf (.of (ZMod p))) f) ∧ IsEmpty (S ⟶ CompleteRing.of (ZMod p)) := by
  let k := ZMod p ⧸ Ideal.span {(p : ZMod p)}
  let K := GaloisField p 2
  have hp : Ideal.span {(p : ZMod p)} = ⊥ := by rw [CharP.cast_eq_zero, Ideal.span_singleton_eq_bot.mpr rfl]
  let e₀ : k ≃+* ZMod p := (Ideal.quotEquivOfEq hp).trans (RingEquiv.quotientBot _)
  let a : k →+* K := (algebraMap (ZMod p) K).comp e₀
  have ha : a.Etale := by
    refine RingHom.Etale.stableUnderComposition _ _ (.of_bijective e₀.bijective) ?_
    refine RingHom.etale_algebraMap.mpr ?_
    have := Algebra.FormallyEtale.of_isSeparable (ZMod p) K
    have := Algebra.FinitePresentation.of_finiteType.mp (inferInstance : Algebra.FiniteType (ZMod p) K)
    exact { }
  algebraize [a]
  obtain ⟨S, f, hf, e, -⟩ := CompleteRing.exists_isEtale (CompleteRing.of (p := p) (ZMod p)) K
  have hk : IsField k := e₀.toMulEquiv.isField (Field.toIsField _)
  have hc : CompleteRing.IsEtaleCovering fun _ : Unit ↦ f := by
    refine ⟨fun _ ↦ hf, fun J hJ ↦ ?_⟩
    obtain h | h := @Ideal.eq_bot_or_top k hk.toField.toDivisionRing.toDivisionSemiring J
    · have h1 : Ideal.map ((CompleteRing.reductionRing p).map f).hom J = ⊥ := (congrArg (Ideal.map _) h).trans Ideal.map_bot
      have : Nontrivial ((CompleteRing.reductionRing p).obj S) := e.toEquiv.nontrivial
      exact (bot_ne_top (h1.symm.trans (hJ ()))).elim
    · exact h
  refine ⟨S, f, hc.isAffineEtaleCover.isEtaleLocallySurjective, ⟨fun g ↦ ?_⟩⟩
  -- a map `S ⟶ 𝔽_p` would embed the field with `p ^ 2` elements into that with `p` elements
  let g' : S.ring ⧸ Ideal.span {(p : S.ring)} →+* ZMod p := Ideal.Quotient.lift _ (CompleteRing.ringHom g) fun x hx ↦ by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast]
    exact (congrArg (· * _) (CharP.cast_eq_zero (ZMod p) p)).trans (zero_mul _)
  have h1 : Function.Injective (g'.comp (e.symm : K →+* _)) := RingHom.injective _
  have h2 := Nat.card_le_card_of_injective _ h1
  rw [GaloisField.card p 2 two_ne_zero, Nat.card_zmod] at h2
  exact absurd h2 (not_le.mpr (by nlinarith [(Fact.out : p.Prime).one_lt]))

end Frobenius

end TauCeti
