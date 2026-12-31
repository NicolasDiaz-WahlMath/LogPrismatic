/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.StandardFrame
public import LogPrismatic.Prismatic.Adjoin.Basic
import LogPrismatic.Prismatic.Orientable

/-!
# Framed log prisms over a ring with an initial prism

Let the prisms over `R` have an initial object `(A, I)` with `I` principal, for example `R = k` perfect of characteristic `p` and
`(W(k), (p))`. Let `y j` and `x j` be elements of `R`. Adjoining to `A` lifts `t j` of all of them with `δ (t j) = 0`, as in `proofs.md`,
7.1, gives a framed log prism over the chart `ℕ ^ J → R`, `e j ↦ y j`, for the coordinates `x j`. For one element `y = 0` of a perfect
field this is the log point (`proofs.md`, 7.9, item 5).

## Main results

* `TauCeti.ChartedLogPrism.exists_isFramed_of_isInitial`: the statement.

## Tau Ceti

There is no exact counterpart on the roadmaps. The nearest item is PrismaticCohomologyPartIV, §8.9.
-/

public section

universe u

open CategoryTheory

namespace TauCeti.ChartedLogPrism

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {J N' : Type u}

/-- **A framed log prism over an initial object** (`proofs.md`, 7.9, item 5): adjoin lifts of the elements `y j` of the chart and of the
coordinates `x j` with `δ = 0` to an initial object `S₀` of the prisms over `R`. -/
theorem exists_isFramed_of_isInitial {S₀ : PrismsOver p R} (h₀ : Limits.IsInitial S₀) (hS₀ : S₀.right.prism.IsOrientable) (y : J → R)
    (x : N' → R) (a : J ⊕ N' → S₀.ring) (ha : ∀ j, Ideal.Quotient.mk S₀.ideal (a j) = S₀.structureMap (Sum.elim y x j)) :
    ∃ (X : ChartedLogPrism p (coordChart y : _ →* R)) (σ : Framing x X) (f : S₀ ⟶ X.base), IsFramed σ ∧
      BoundedPrismCat.IsUniversalSolution a 0 f.right (Sum.elim (fun j ↦ X.str (σ.sec (coord j))) σ.coord) := by
  obtain ⟨d⟩ := hS₀.nonempty_orientation
  obtain ⟨Y, f, t, -, U, -, -, -⟩ := BoundedPrismCat.exists_isUniversalSolution d a 0
  let S : PrismsOver p R := StructuredArrow.mk (S₀.hom ≫ (BoundedPrismCat.quotientRing p).map f)
  let f' : S₀ ⟶ S := StructuredArrow.homMk f rfl
  have ht (j) : DeltaRing.delta p (t j) = 0 := (U.delta_eq j).trans (by simp)
  have hmk {Z : PrismsOver p R} (g : S₀ ⟶ Z) (j) : Ideal.Quotient.mk Z.ideal (PrismsOver.ringHom g (a j)) = Z.structureMap (Sum.elim y x j) := by
    rw [← PrismsOver.quotientMap_structureMap g, ← ha, Ideal.quotientMap_mk]
  have hS (j) : Ideal.Quotient.mk S.ideal (t j) = S.structureMap (Sum.elim y x j) := ((Ideal.Quotient.eq ..).2 (U.sub_mem j)).trans (hmk f' j)
  let X : ChartedLogPrism p (coordChart y : _ →* R) := .split S (coordChart fun j ↦ t (.inl j))
    (fun q ↦ DFunLike.congr_fun (f := (Ideal.Quotient.mk S.ideal : S.ring →* _).comp (coordChart fun j ↦ t (.inl j)))
      (g := S.chart (coordChart y)) (coordChart_hom_ext fun j ↦ by simpa using hS (.inl j)) q)
    (.ofDeltaEqZero (delta_coordChart fun j ↦ ht (.inl j)))
  let σ : Framing x X :=
    { sec := .inl _ _
      coord := fun j ↦ t (.inr j)
      proj_sec := fun _ ↦ rfl
      deltaLog_sec := fun q ↦ (DeltaLogStructure.deltaLog_coprodUnits_inl _ _ q).trans (DeltaLogStructure.deltaLog_ofDeltaEqZero _ q)
      mk_coord := fun j ↦ hS (.inr j)
      delta_coord := fun j ↦ ht (.inr j) }
  have hσ (j) : X.str (σ.sec (coord j)) = t (.inl j) := by
    refine (mul_one (M := S.ring) (coordChart (fun j ↦ t (.inl j)) (coord j))).trans ?_
    rw [coordChart_coord]
  have hσt : Sum.elim (fun j ↦ X.str (σ.sec (coord j))) σ.coord = t := by
    ext (j | j)
    exacts [hσ j, rfl]
  refine ⟨X, σ, f', (isFramed_iff σ).2 ⟨BoundedPrismCat.isOrientable_of_hom f hS₀, fun Z τ ↦ ?_⟩, hσt ▸ U⟩
  let s : J ⊕ N' → Z.base.ring := Sum.elim (fun j ↦ Z.str (τ.sec (coord j))) τ.coord
  let g₀ := h₀.to Z.base
  have hs : BoundedPrismCat.IsSolution a 0 g₀.right s := by
    refine ⟨fun j ↦ (Ideal.Quotient.eq ..).1 ((?_ : _ = _).trans (hmk g₀ j).symm), fun j ↦ ?_⟩
    · obtain j | j := j
      · exact (τ.mk_str (coord j)).trans (congrArg Z.base.structureMap (coordChart_coord y j))
      · exact τ.mk_coord j
    · refine Eq.trans ?_ (Polynomial.eval₂_zero _ _).symm
      obtain j | j := j
      exacts [τ.delta_str (coord j), τ.delta_coord j]
  obtain ⟨k, ⟨hk, hk'⟩, hk''⟩ := U.existsUnique Z.base.right g₀.right s hs
  have hk₀ : S.hom ≫ (BoundedPrismCat.quotientRing p).map k = Z.base.hom := by
    refine Eq.trans ?_ (StructuredArrow.w g₀)
    rw [← hk, Functor.map_comp, ← Category.assoc]
    rfl
  obtain ⟨k₀, rfl⟩ : ∃ k₀ : S ⟶ Z.base, k₀.right = k := ⟨StructuredArrow.homMk k hk₀, rfl⟩
  refine ⟨k₀, ⟨fun q ↦ ?_, fun j ↦ hk' (.inr j)⟩, fun g hg ↦ ?_⟩
  · refine DFunLike.congr_fun (f := ((PrismsOver.ringHom k₀ : S.ring →* Z.base.ring).comp X.str).comp σ.sec) (g := Z.str.comp τ.sec)
      (coordChart_hom_ext fun j ↦ ?_) q
    exact (congrArg _ (hσ j)).trans (hk' (.inl j))
  · refine StructuredArrow.ext _ _ (hk'' _ ⟨congrArg CommaMorphism.right (h₀.hom_ext (f' ≫ g) g₀), ?_⟩)
    rintro (j | j)
    · exact (congrArg _ (hσ j).symm).trans (hg.1 (coord j))
    · exact hg.2 j

end TauCeti.ChartedLogPrism
