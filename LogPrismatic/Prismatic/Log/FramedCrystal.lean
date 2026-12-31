/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.SelfCoproduct
public import LogPrismatic.Prismatic.PrismaticCrystal
import LogPrismatic.Prismatic.Orientable

/-!
# Crystals on the log prismatic site over a chart as descent data

Let `S` be a framed log prism over a chart `P → R`, where `P` is integral with a free group completion. Then crystals on the category of
all log prisms over the chart are the same as modules over the ring of `S` with a descent datum over its self-coproducts. This is
`proofs.md`, 7.7. For `P = 1` it is the statement for prisms without log structure.

## Main definitions

* `TauCeti.ChartedLogPrism.IsFramed.crystalEquivalence`: crystals of modules over the rings `A / ((p) + I) ^ n`.
* `TauCeti.ChartedLogPrism.IsFramed.vectorBundleEquivalence`: prismatic crystals in vector bundles.
* `TauCeti.ChartedLogPrism.IsFramed.fCrystalEquivalence`: prismatic F-crystals.

## Main results

* `TauCeti.ChartedLogPrism.isEquivalence_restrict_isOrientable`, and the same for vector bundles and F-crystals: crystals on the full
  subcategory of the log prisms with a principal ideal are the same as crystals on the whole category.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §§7.2, 7.5.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti.ChartedLogPrism

open BoundedPrismCat

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R}

namespace IsFramed

variable [IsCancelMul P] {N N' : Type u} (b : GroupBasis P N) {x : N' → R} {S : ChartedLogPrism p θ} {σ : Framing x S} (hS : IsFramed σ)

/-- **Crystals of modules** over `(A, I, M) ↦ A / ((p) + I) ^ n` are modules with descent datum (`proofs.md`, 7.7(a)). -/
noncomputable def crystalEquivalence (n : ℕ) : Crystal (((adicIdeal p).restrict (toPrism p θ)).level n) ≌
    DescentContext.Datum ((hS.selfCoproducts b).ring ((isUnder S).ι ⋙ ((adicIdeal p).restrict (toPrism p θ)).level n)).context :=
  (hS.isCechObject b).crystalEquivalence exists_isCover_isOrientable n

/-- **Prismatic crystals in vector bundles** are finite projective modules with descent datum (`proofs.md`, 7.7(b)). -/
noncomputable def vectorBundleEquivalence : PrismaticVectorBundle (toPrism p θ) ≌
    ((hS.selfCoproducts b).ring ((isUnder S).ι ⋙ toPrism p θ ⋙ ring p)).VectorBundleDatum :=
  (hS.isCechObject b).vectorBundleEquivalence exists_isCover_isOrientable

/-- **Prismatic F-crystals** are finite projective modules with descent datum and Frobenius (`proofs.md`, 7.7(c)). -/
noncomputable def fCrystalEquivalence : PrismaticFCrystal (toPrism p θ) ≌
    (hS.selfCoproducts b).FCrystalDatum (Functor.whiskerLeft (isUnder S).ι (Functor.whiskerLeft (toPrism p θ) (frobenius p)))
      (Functor.whiskerLeft (isUnder S).ι (Functor.whiskerLeft (toPrism p θ) (toAwayRing p))) :=
  (hS.isCechObject b).fCrystalEquivalence exists_isCover_isOrientable

end IsFramed

/-! ### Log prisms with a principal ideal -/

variable (p θ) in
/-- The log prisms over the chart whose ideal is principal. -/
def isOrientable : ObjectProperty (ChartedLogPrism p θ) := fun X ↦ X.IsOrientable

theorem isOrientable.of_hom {X Y : ChartedLogPrism p θ} (f : X ⟶ Y) (h : isOrientable p θ X) : isOrientable p θ Y :=
  isOrientable_of_hom ((toPrism p θ).map f) h

/-- Crystals of modules on the log prisms with a principal ideal (`proofs.md`, 7.7(d)). -/
theorem isEquivalence_restrict_isOrientable (n : ℕ) :
    (Crystal.restrict (𝒪 := ((adicIdeal p).restrict (toPrism p θ)).level n) (isOrientable p θ).ι).IsEquivalence :=
  Crystal.isEquivalence_restrict (P := isOrientable p θ) ((isAdicCoverClass_prismCover (toPrism p θ)).level n) (fun f h ↦ h.of_hom f)
    exists_isCover_isOrientable

/-- Prismatic crystals in vector bundles on the log prisms with a principal ideal (`proofs.md`, 7.7(d)). -/
theorem isEquivalence_restrict_vectorBundle_isOrientable :
    (VectorBundle.restrict (𝒪 := toPrism p θ ⋙ ring p) (isOrientable p θ).ι).IsEquivalence :=
  VectorBundle.isEquivalence_restrict (P := isOrientable p θ) (fun f h ↦ h.of_hom f) exists_isCover_isOrientable
    (isAdicCoverClass_prismCover (toPrism p θ))

/-- Prismatic F-crystals on the log prisms with a principal ideal (`proofs.md`, 7.7(d)). -/
theorem isEquivalence_restrict_fCrystal_isOrientable :
    (FCrystal.restrict (φ := Functor.whiskerLeft (toPrism p θ) (frobenius p)) (α := Functor.whiskerLeft (toPrism p θ) (toAwayRing p))
      (isOrientable p θ).ι).IsEquivalence :=
  FCrystal.isEquivalence_restrict (P := isOrientable p θ) (isAdicCoverClass_prismCover (toPrism p θ)) (fun f h ↦ h.of_hom f)
    exists_isCover_isOrientable (isAway_whiskerLeft (toPrism p θ)) fun X ↦ toAwayRing_injective p ((toPrism p θ).obj X)

end TauCeti.ChartedLogPrism
