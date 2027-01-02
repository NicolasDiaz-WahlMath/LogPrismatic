/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.FormalScheme.AffineEtaleCover
public import LogPrismatic.Prismatic.Log.FormalSchemeStrictSite
public import LogPrismatic.Prismatic.Log.FramedChartCrystal

/-!
# Semistable formal schemes

Let `X` be a `p`-adic formal scheme and `M` a log structure on its étale site. We call `(X, M)` semistable for an Eisenstein polynomial `E` if there are
étale maps `Spf R k → X` that cover `X` such that `M` has a semistable chart on every `Spf R k`. So `X` is étale locally étale over
`Spf 𝒪⟨T_j : j ∈ J⟩ / (∏ T_j - π)`, with the log structure given by the `T_j`.

Suppose that `X` is quasi-compact and that its special fibre has affine diagonal. Then finitely many of the `Spf R k` cover `X`, and there are prisms
`(A i, I i)` with `A i / I i ≅ R i` such that F-crystals on the strict site of `(X, M)` are finite projective modules over the `A i` with Frobenius and a
descent datum (`proofs.md`, 11.15).

## Main definitions

* `TauCeti.FormalScheme.IsSemistable`.

## Main results

* `TauCeti.FormalScheme.fCrystalStrictSiteEquivalence`: F-crystals on the strict site as descent data for a Čech object.
* `TauCeti.FormalScheme.exists_isCechObject_of_hasFramedChart`: the Čech object for framed charts on an étale cover.
* `TauCeti.FormalScheme.IsSemistable.exists_fCrystal_strictSite_equivalence`: both together for semistable formal schemes.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
-/

@[expose] public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.EtalePoints LogPrismOverSite SpfCat

variable {p : ℕ} [Fact p.Prime]

attribute [local instance] CompleteRing.topology

namespace FormalScheme

variable {X : FormalScheme.{u}} [IsPAdic p X]

/-- **Semistable formal schemes** with their log structure (`proofs.md`, 11.15). -/
def IsSemistable {k : Type u} [Field k] (E : Polynomial (WittVector p k)) (M : EtaleLog p X) : Prop :=
  ∀ x : X, ∃ (R : CompleteRing.{u} p) (v : R.spf ⟶ X) (hv : IsEtalePoint p X v), x ∈ Set.range v.hom.base ∧
    HasSemistableChart E (M.atPoint (etaleObj v hv))

/-! ### F-crystals on the strict site as descent data -/

section Equivalence

variable {M : EtaleLog p X} {κ : Type*} {R : κ → CompleteRing.{u} p} {v : ∀ k, (R k).spf ⟶ X} (hv : ∀ k, IsEtalePoint p X (v k))
  (hc : ∀ x : X, ∃ k, x ∈ Set.range (v k).hom.base) (h : ∀ k, (M.atPoint (etaleObj (v k) (hv k))).HasChartIn fun P _ ↦ IsFsMonoid P)
  (N : M.InverseImages) {Q : LogPrismOverFunctor N.family} (hQ : IsCechObject (LogPrismOverFunctor.toPrism N.family) Q)

include hv hc h in
/-- **F-crystals on the strict site are descent data for a Čech object** of the category of log prisms over `(X, M)`. -/
noncomputable def fCrystalStrictSiteEquivalence : PrismaticFCrystal ((strictSite M).ι ⋙ toPrism M) ≌
    hQ.selfCoproducts.FCrystalDatum (Functor.whiskerLeft (isUnder Q).ι (Functor.whiskerLeft (LogPrismOverFunctor.toPrism N.family) (frobenius p)))
      (Functor.whiskerLeft (isUnder Q).ι (Functor.whiskerLeft (LogPrismOverFunctor.toPrism N.family) (toAwayRing p))) :=
  have := isEquivalence_restrict_fCrystal_strictSite hv hc h
  have := isEquivalence_ofFamily N
  (FCrystal.restrict (φ := Functor.whiskerLeft (toPrism M) (frobenius p)) (α := Functor.whiskerLeft (toPrism M) (toAwayRing p))
    (strictSite M).ι).asEquivalence.symm.trans
      ((FCrystal.restrict (φ := Functor.whiskerLeft (toPrism M) (frobenius p)) (α := Functor.whiskerLeft (toPrism M) (toAwayRing p))
        (ofFamily N)).asEquivalence.trans (hQ.fCrystalEquivalence LogPrismOverFunctor.exists_isCover_isOrientable))

end Equivalence

/-! ### Framed charts -/

variable [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from (specialFibre p X)))] {M : EtaleLog p X}

/-- **The Čech object of a formal scheme with framed charts** (`proofs.md`, 11.15). Let `Spf R k → X` be étale maps that cover `X` such that `M` has a
framed chart on every `Spf R k`. Finitely many of them cover `X`, and there are log prisms `(A i, I i)` over them with `A i / I i ≅ R i` whose product
is a Čech object. -/
theorem exists_isCechObject_of_hasFramedChart {κ : Type*} {R : κ → CompleteRing.{u} p} {v : ∀ k, (R k).spf ⟶ X} (hv : ∀ k, IsEtalePoint p X (v k))
    (hc : ∀ x : X, ∃ k, x ∈ Set.range (v k).hom.base) (h : ∀ k, HasFramedChart (M.atPoint (etaleObj (v k) (hv k)))) (N : M.InverseImages) :
    ∃ (ι : Type) (_ : Finite ι) (e : ι → κ) (_ : FormalFunctor.IsAffineEtaleCover (X := X.points p) fun i ↦ v (e i))
      (S : ∀ i, LogPrismOver (N.family.log (LogPrismOverFunctor.spfPoint (X := X.points p) (v (e i)))))
      (Q : LogPrismOverFunctor N.family) (π : ∀ i, Q ⟶ LogPrismOverFunctor.ofPointObj (S i)),
      (∀ i, Function.Bijective (S i).base.structureMap) ∧ Nonempty (IsLimit (Fan.mk Q π)) ∧
        IsCechObject (LogPrismOverFunctor.toPrism N.family) Q := by
  obtain ⟨ι, hι, e, he⟩ := exists_isAffineEtaleCover p hv hc
  have h1 (i : ι) : HasFramedChart (N.family.log (LogPrismOverFunctor.spfPoint (X := X.points p) (v (e i)))) :=
    (h (e i)).of_isInverseImage (f := 𝟙 _) (CompleteRing.isEtale_of_isIso _)
      ((N.isInverseImageAt _).restrict (z := etaleObj (v (e i)) (hv (e i))) (a := 𝟙 _) ((X.points p).onSpf.map_id_apply _ _))
  exact ⟨ι, hι, e, he, LogPrismOverFunctor.exists_isCechObject_of_hasFramedChart he h1⟩

/-- **F-crystals on the strict site of a semistable formal scheme** (`proofs.md`, 11.15). There are an étale cover of `X` by finitely many `Spf (R i)` and
log prisms `(A i, I i)` over them with `A i / I i ≅ R i`, such that F-crystals on the strict site are descent data for the product of the
`(A i, I i)`. -/
theorem IsSemistable.exists_fCrystal_strictSite_equivalence {k : Type u} [Field k] [CharP k p] [PerfectRing k p] {E : Polynomial (WittVector p k)}
    (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree) (h : IsSemistable E M) (N : M.InverseImages) :
    ∃ (ι : Type) (_ : Finite ι) (R : ι → CompleteRing.{u} p) (v : ∀ i, (R i).spf ⟶ X)
      (_ : FormalFunctor.IsAffineEtaleCover (X := X.points p) v)
      (S : ∀ i, LogPrismOver (N.family.log (LogPrismOverFunctor.spfPoint (X := X.points p) (v i))))
      (Q : LogPrismOverFunctor N.family) (π : ∀ i, Q ⟶ LogPrismOverFunctor.ofPointObj (S i))
      (hQ : IsCechObject (LogPrismOverFunctor.toPrism N.family) Q),
      (∀ i, Function.Bijective (S i).base.structureMap) ∧ Nonempty (IsLimit (Fan.mk Q π)) ∧
        Nonempty (PrismaticFCrystal ((strictSite M).ι ⋙ toPrism M) ≌ hQ.selfCoproducts.FCrystalDatum
          (Functor.whiskerLeft (isUnder Q).ι (Functor.whiskerLeft (LogPrismOverFunctor.toPrism N.family) (frobenius p)))
          (Functor.whiskerLeft (isUnder Q).ι (Functor.whiskerLeft (LogPrismOverFunctor.toPrism N.family) (toAwayRing p)))) := by
  choose R v hv hx h using h
  have hc (x : X) : ∃ k, x ∈ Set.range (v k).hom.base := ⟨x, hx x⟩
  have h1 (x : X) := (h x).hasFramedChart hE hE₀
  obtain ⟨ι, hι, e, he, S, Q, π, hS, hπ, hQ⟩ := exists_isCechObject_of_hasFramedChart hv hc h1 N
  exact ⟨ι, hι, _, _, he, S, Q, π, hQ, hS, hπ, ⟨fCrystalStrictSiteEquivalence hv hc (fun x ↦ (h1 x).hasChartIn) N hQ⟩⟩

end FormalScheme

end TauCeti
