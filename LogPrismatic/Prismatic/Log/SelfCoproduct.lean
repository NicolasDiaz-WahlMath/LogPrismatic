/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.FramedCover
public import LogPrismatic.Prismatic.CechObject

/-!
# Self-coproducts of a framed log prism

A framed log prism `S` has self-coproducts `S ^ (n)` of `n + 1` copies, and all maps `S → S ^ (n)` are covers. This is `proofs.md`,
7.6 (d) and (e). The coproduct of `n + 2` copies is the universal cover with a framing of the coproduct of `n + 1` copies, so its prism
is obtained by adjoining units and lifts of the coordinates as in 7.1.

## Main definitions

* `TauCeti.ChartedLogPrism.IsFramed.selfCoproducts`: the coproducts of two and three copies, in the form used for descent data.

## Main results

* `TauCeti.ChartedLogPrism.IsFramed.isCechObject`: framed log prisms are Čech objects.
* `TauCeti.ChartedLogPrism.IsFramed.exists_selfCoproduct`: the coproduct of `n + 1` copies.

## Tau Ceti

Roadmap PrismaticCohomologyPartIV, §§8.9 to 8.20.
-/

@[expose] public section

universe u v w

open CategoryTheory

namespace TauCeti

namespace ChartedLogPrism.IsFramed

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] [IsCancelMul P] {θ : P →* R} {N N' : Type u}
  (b : GroupBasis P N) {x : N' → R} {S : ChartedLogPrism p θ} {σ : Framing x S} (hS : IsFramed σ)
include b hS

/-- **Framed log prisms are Čech objects** (`proofs.md`, 7.6(c)). -/
theorem isCechObject : IsCechObject (toPrism p θ) S := ⟨hS.isOrientable, hS.exists_coproduct b⟩

/-- **The self-coproducts of a framed log prism** (`proofs.md`, 7.6(d), (e)): the coproduct of `n + 1` copies exists, and the maps to it
are covers. -/
theorem exists_selfCoproduct (n : ℕ) : ∃ (C : ChartedLogPrism p θ) (q : Fin (n + 1) → (S ⟶ C)),
    (∀ i, prismCover (toPrism p θ) (q i)) ∧ ∀ (Z : ChartedLogPrism p θ) (k : Fin (n + 1) → (S ⟶ Z)), ∃! l : C ⟶ Z, ∀ i, q i ≫ l = k i :=
  (hS.isCechObject b).exists_selfCoproduct n

/-- The coproducts of two and of three copies of a framed log prism, in the form used for descent data. -/
noncomputable def selfCoproducts : SelfCoproducts (isUnder.self S) := (hS.isCechObject b).selfCoproducts

end ChartedLogPrism.IsFramed

end TauCeti
