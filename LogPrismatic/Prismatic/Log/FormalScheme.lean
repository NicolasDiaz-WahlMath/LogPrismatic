/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.FormalScheme.Points
public import LogPrismatic.Prismatic.Log.FunctorDescent

/-!
# Crystals on a formal scheme, from an open cover

Let `X` be a formal scheme of Tau Ceti with a log structure `𝓛`, that is, a log structure on its functor of points. A log prism over `(X, 𝓛)` is a log
prism `(A, I)` with a map `Spf (A / I) → X` and a strict homomorphism from `𝓛`. Let `(U i)` be an open cover of `X`, finite or not. Then a crystal on
the category of log prisms over `(X, 𝓛)` is a family of crystals on the log prisms over the `U i`, with isomorphisms on the log prisms over the
`U i ∩ U j` that satisfy the cocycle condition on the log prisms over the `U i ∩ U j ∩ U k` (`proofs.md`, 11.10 (c)). The intersections need not be
affine.

## Main definitions

* `FormalScheme.openCover p U`: the maps of functors given by the open subsets `U i`.

## Main results

* `LogPrismOverFunctor.isEquivalence_ofPoint_spf`: for `X = Spf R` the log prisms over `(X, 𝓛)` are those over the ring `R`.
* `LogPrismOverFunctor.isEquivalence_crystalToDatum_openCover`, and the same for vector bundles and F-crystals: crystals are descent data. By
  `LogPrismOverFunctor.isEquivalence_crystal_toFamily` the crystal in a descent datum is a family of crystals on the log prisms over the `U i`.
* `LogPrismOverFunctor.bijective_restrict_inf`, `LogPrismOverFunctor.bijective_restrict_inf₃`: homomorphisms on the pairs and on the triples are
  families of homomorphisms on the log prisms over the `U i ∩ U j` and the `U i ∩ U j ∩ U k`.

If the `U i` are disjoint, then crystals are families of crystals, by `FormalScheme.isDisjointUnion_of_disjoint` and
`LogPrismOverFunctor.isEquivalence_crystal_of_isDisjointUnion`.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20. The file uses the formal schemes of Tau Ceti.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace TauCeti

open BoundedPrismCat EtaleGeometry FormalFunctor

open SpfCat (structureRing)

variable {p : ℕ} {X : FormalScheme.{u}}

namespace FormalScheme

variable (p) in
/-- The maps of functors of points given by a family of open subsets. -/
noncomputable abbrev openCover {κ : Type u} (U : κ → Opens X) (i : κ) : (X.restrict (U i)).points p ⟶ X.points p := pointsMap p (X.ofRestrict (U i))

end FormalScheme

variable [Fact p.Prime]

namespace LogPrismOverFunctor

/-- **The affine case**: log prisms over the formal scheme `Spf R` are log prisms over the ring `R` (`proofs.md`, 11.3 and 11.10). -/
theorem isEquivalence_ofPoint_spf {R : CompleteRing.{u} p} (𝓛 : LogFamily (structureRing p) (R.spf.points p).onSpf) :
    (ofPoint 𝓛 (T := R) (𝟙 R.spf)).IsEquivalence := isEquivalence_ofPoint_of_bijective 𝓛 (FormalScheme.bijective_ofPoint_spf R)

variable (𝓛 : LogFamily (structureRing p) (X.points p).onSpf) {κ : Type u} (U : κ → Opens X)

section Descent

variable (hU : ⨆ i, U i = ⊤)
include hU

/-- **Descent of crystals of modules along open covers** (`proofs.md`, 11.10 (c)), for modules over the rings `A / ((p) + I) ^ n`. -/
theorem isEquivalence_crystalToDatum_openCover (n : ℕ) :
    (Fiber.crystalToDatum (familyLifts 𝓛 (FormalScheme.openCover p U)) (𝒪 := ((adicIdeal p).restrict (toPrism 𝓛)).level n)).IsEquivalence :=
  isEquivalence_crystalToDatum 𝓛 (FormalScheme.isEtaleLocallySurjective_of_iSup_eq_top U hU) n

/-- **Descent of vector bundles along open covers** (`proofs.md`, 11.10 (c)). -/
theorem isEquivalence_vectorBundleToDatum_openCover :
    (Fiber.vectorBundleToDatum (familyLifts 𝓛 (FormalScheme.openCover p U)) (𝒪 := toPrism 𝓛 ⋙ ring p)).IsEquivalence :=
  isEquivalence_vectorBundleToDatum 𝓛 (FormalScheme.isEtaleLocallySurjective_of_iSup_eq_top U hU)

/-- **Descent of F-crystals along open covers** (`proofs.md`, 11.10 (c)). -/
theorem isEquivalence_fCrystalToDatum_openCover :
    (Fiber.fCrystalToDatum (familyLifts 𝓛 (FormalScheme.openCover p U)) (Functor.whiskerLeft (toPrism 𝓛) (frobenius p))
      (Functor.whiskerLeft (toPrism 𝓛) (toAwayRing p))).IsEquivalence :=
  isEquivalence_fCrystalToDatum 𝓛 (FormalScheme.isEtaleLocallySurjective_of_iSup_eq_top U hU)

end Descent

variable {𝒪 : LogPrismOverFunctor 𝓛 ⥤ CommRingCat.{u}}

/-- **The homomorphisms in a descent datum** are families of homomorphisms on the log prisms over the `U i ∩ U j` (`proofs.md`, 11.10 (c)). -/
theorem bijective_restrict_inf (N M : OModule (Functor.Elements.π (Fiber.pairs (familyLifts 𝓛 (FormalScheme.openCover p U))) ⋙ 𝒪)) :
    Function.Bijective fun (f : N ⟶ M) (z : κ × κ) ↦
      (OModule.restrict (𝒪 := Functor.Elements.π (Fiber.pairs (familyLifts 𝓛 (FormalScheme.openCover p U))) ⋙ 𝒪)
        (toModel 𝓛 (fun z : κ × κ ↦ fiberMap (FormalScheme.openCover p U) z.1 z.2) (fun z ↦ FormalScheme.pointsInf p (U z.1) (U z.2))
          (pairMap 𝓛 (FormalScheme.openCover p U)) z)).map f :=
  bijective_restrict_toFamilyPairsModel 𝓛 (FormalScheme.openCover p U) (fun z ↦ FormalScheme.bijective_pointsInf (U z.1) (U z.2)) N M

/-- **The cocycle condition in a descent datum** can be checked on the log prisms over the `U i ∩ U j ∩ U k` (`proofs.md`, 11.10 (c)). -/
theorem bijective_restrict_inf₃ (N M : OModule (Functor.Elements.π (Fiber.triples (familyLifts 𝓛 (FormalScheme.openCover p U))) ⋙ 𝒪)) :
    Function.Bijective fun (f : N ⟶ M) (z : κ × κ × κ) ↦
      (OModule.restrict (𝒪 := Functor.Elements.π (Fiber.triples (familyLifts 𝓛 (FormalScheme.openCover p U))) ⋙ 𝒪)
        (toModel 𝓛 (fun z : κ × κ × κ ↦ fiberMap₃ (FormalScheme.openCover p U) z.1 z.2.1 z.2.2)
          (fun z ↦ FormalScheme.pointsInf₃ p (U z.1) (U z.2.1) (U z.2.2)) (tripleMap 𝓛 (FormalScheme.openCover p U)) z)).map f :=
  bijective_restrict_toFamilyTriplesModel 𝓛 (FormalScheme.openCover p U) (fun z ↦ FormalScheme.bijective_pointsInf₃ (U z.1) (U z.2.1) (U z.2.2)) N M

end LogPrismOverFunctor

end TauCeti
