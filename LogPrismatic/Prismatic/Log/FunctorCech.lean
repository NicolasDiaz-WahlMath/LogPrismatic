/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Etale.CechObjectProduct
public import LogPrismatic.Prismatic.Etale.CoverOver
public import LogPrismatic.Prismatic.Log.FunctorSite
public import LogPrismatic.Prismatic.Log.LogPrismSite
import LogPrismatic.Prismatic.Log.FunctorDescent
import LogPrismatic.Prismatic.Orientable

/-!
# Čech objects for an affine étale cover

Let `v i : Spf (R i) → X` be an affine étale cover of an additive functor `X`, and let `𝓛` be a log structure on `X`. If `S i` is a Čech object of
the category of log prisms over `Spf (R i)` with the log structure `𝓛 (v i)`, then the product of the `S i` is a Čech object of the category of log
prisms over `(X, 𝓛)`. So crystals over `(X, 𝓛)` are descent data over the rings of the `S i` (`proofs.md`, 11.9).

## Main results

* `LogPrismOverFunctor.exists_isUniversalLift`: the étale base changes of a log prism to the `Spf (R i)`.
* `LogPrismOverFunctor.isCechObject_of_isLimit`, `LogPrismOverFunctor.exists_isCechObject`.
* `LogPrismOverFunctor.exists_isCover_isOrientable`: every log prism has a cover with a principal ideal, as needed to apply
  `IsCechObject.crystalEquivalence`, `IsCechObject.vectorBundleEquivalence` and `IsCechObject.fCrystalEquivalence`.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry FormalFunctor

open SpfCat (structureRing ofPrism ofRing completeRing)

variable {p : ℕ} [Fact p.Prime] {X : FormalFunctor.{u} p} {ι : Type} [Finite ι] {R : ι → CompleteRing.{u} p} {v : ∀ i, X.obj (R i)}

/-- **Base change of a prism over `X` to an affine étale cover**, with its universal property. -/
theorem FormalFunctor.IsAffineEtaleCover.exists_baseChange (hv : IsAffineEtaleCover v) {A : BoundedPrismCat.{u} p} (t : X.onPrism.obj A) :
    ∃ (C : ι → BoundedPrismCat.{u} p) (c : ∀ i, A ⟶ C i), isCover p (BoundedPrismCat.lift c) ∧
      ∀ i, ∃ r : R i ⟶ (completeRing p).obj ((ofPrism p).obj (C i)), X.map r (v i) = X.onPrism.map (c i) t ∧
        ∀ (W : BoundedPrismCat.{u} p) (s : R i ⟶ (completeRing p).obj ((ofPrism p).obj W)) (k : A ⟶ W), X.onPrism.map k t = X.map s (v i) →
          ∃! l : C i ⟶ W, c i ≫ l = k ∧ r ≫ (completeRing p).map ((ofPrism p).map l) = s := by
  let T : CompleteRing.{u} p := (completeRing p).obj ((ofPrism p).obj A)
  let ρ : SpfCat.ring T ⟶ (ofPrism p).obj A := SpfCat.homMk (𝟙 _)
  obtain ⟨T', f, r, hf, h, H⟩ := hv T t
  obtain ⟨C, c, q, -, hc, sq⟩ := BoundedPrismCat.exists_isPushout_over ρ hf
  -- the maps `T' i ⟶ C i / I`
  let q' (i : ι) : T' i ⟶ (completeRing p).obj ((ofPrism p).obj (C i)) := (completeRing p).map (q i)
  have hq (i : ι) : f i ≫ q' i = (completeRing p).map ((ofPrism p).map (c i)) :=
    (congrArg (completeRing p).map (sq i).w).trans (((completeRing p).map_comp ρ _).trans (Category.id_comp (obj := CompleteRing.{u} p) _))
  refine ⟨C, c, hc, fun i ↦ ⟨r i ≫ q' i, ?_, fun W s k hk ↦ ?_⟩⟩
  · rw [X.map_comp_apply, ← h, ← X.map_comp_apply, hq]
    rfl
  · obtain ⟨m, ⟨hm, hm'⟩, hm''⟩ := H i _ ((completeRing p).map ((ofPrism p).map k)) s hk
    let m' : SpfCat.ring (T' i) ⟶ (ofPrism p).obj W := SpfCat.homMk m
    have w : (ofRing p).map (f i) ≫ m' = ρ ≫ (ofPrism p).map k := hm.trans (Category.id_comp (obj := CompleteRing.{u} p) _).symm
    let l : C i ⟶ W := (sq i).desc m' ((ofPrism p).map k) w
    have h1 : c i ≫ l = k := (sq i).inr_desc m' ((ofPrism p).map k) w
    have h2 : q' i ≫ (completeRing p).map ((ofPrism p).map l) = m := (sq i).inl_desc m' ((ofPrism p).map k) w
    refine ⟨l, ⟨h1, by rw [Category.assoc, h2, hm']⟩, fun l' ⟨h3, h4⟩ ↦ ?_⟩
    have h5 : q' i ≫ (completeRing p).map ((ofPrism p).map l') = m := by
      refine hm'' _ ⟨?_, by rw [← Category.assoc, h4]⟩
      rw [← Category.assoc, hq, ← h3, Functor.map_comp, Functor.map_comp]
    exact (sq i).hom_ext (k := (ofPrism p).map l') (l := (ofPrism p).map l) (h5.trans h2.symm) (h3.trans h1.symm)

namespace LogPrismOverFunctor

variable {𝓛 : LogFamily (structureRing p) X.onSpf}

/-- **The étale base changes of a log prism to the `Spf (R i)`** (`proofs.md`, 11.9, step 1). They cover it, and they are universal among the maps to
log prisms over `Spf (R i)`. -/
theorem exists_isUniversalLift (hv : IsAffineEtaleCover v) (Y : LogPrismOverFunctor 𝓛) :
    ∃ (Y' : ∀ i, (pointLifts 𝓛 (v i)).Elements) (a : ∀ i, Y ⟶ (Y' i).obj), isCover p (BoundedPrismCat.lift fun i ↦ (toPrism 𝓛).map (a i)) ∧
      ∀ i, IsUniversalLift (pointLifts 𝓛 (v i)) (a i) (Y' i).val := by
  obtain ⟨C, c, hc, H⟩ := hv.exists_baseChange Y.base.val
  obtain ⟨Y', a, ha, H⟩ := Y.exists_baseChange_family (S := fun i ↦ X.onPrism.elementsMk (C i) (X.onPrism.map (c i) Y.base.val)) (fun i ↦ ⟨c i, rfl⟩)
    (fun S g ↦ isCover p (BoundedPrismCat.lift fun i ↦ (g i).hom) ∧
      ∀ i, ∃ r : R i ⟶ (completeRing p).obj ((ofPrism p).obj (S i).obj), X.map r (v i) = (S i).val ∧
        ∀ (W : BoundedPrismCat.{u} p) (s : R i ⟶ (completeRing p).obj ((ofPrism p).obj W)) (k : Y.base.obj ⟶ W),
          X.onPrism.map k Y.base.val = X.map s (v i) →
            ∃! l : (S i).obj ⟶ W, (g i).hom ≫ l = k ∧ r ≫ (completeRing p).map ((ofPrism p).map l) = s) ⟨hc, H⟩
  choose r hr H using H
  refine ⟨fun i ↦ (pointLifts 𝓛 (v i)).elementsMk (Y' i) ⟨r i, hr i⟩, a, ha, fun i Z z k ↦ ?_⟩
  obtain ⟨s, hs⟩ := z
  obtain ⟨l, ⟨h1, h2⟩, h3⟩ := H i Z.base.obj s (Hom.base k).hom ((Hom.base k).map_val.trans hs.symm)
  have hl : X.onPrism.map l (Y' i).base.val = Z.base.val := by
    rw [← hr i, ← hs, ← h2]
    exact (X.map_comp_apply _ _ _).symm
  obtain ⟨m, ⟨hm, hm'⟩, hm''⟩ := existsUnique_desc (a i) k ⟨l, hl⟩ (Functor.Elements.hom_ext h1)
  refine ⟨m, ⟨hm', Subtype.ext ?_⟩, fun m' ⟨h4, h5⟩ ↦ hm'' m' ⟨Functor.Elements.hom_ext (h3 _ ⟨?_, congrArg Subtype.val h5⟩), h4⟩⟩
  · have h6 : (Hom.base m).hom = l := congrArg Functor.Elements.Hom.hom hm
    exact (congrArg (fun k : (Y' i).base.obj ⟶ Z.base.obj ↦ r i ≫ (completeRing p).map ((ofPrism p).map k)) h6).trans h2
  · exact congrArg (fun k ↦ (Hom.base k).hom) h4

/-- Every log prism has a cover with a principal ideal. -/
theorem exists_isCover_isOrientable (Y : LogPrismOverFunctor 𝓛) :
    ∃ (C : LogPrismOverFunctor 𝓛) (g : Y ⟶ C), prismCover (toPrism 𝓛) g ∧ ((toPrism 𝓛).obj C).prism.IsOrientable := by
  obtain ⟨A, g, hg, hA⟩ := BoundedPrismCat.exists_isCover_isOrientable Y.base.obj
  exact Y.exists_baseChange_of (S := X.onPrism.elementsMk A (X.onPrism.map g Y.base.val)) ⟨g, rfl⟩
    (fun S g ↦ isCover p g.hom ∧ S.obj.prism.IsOrientable) ⟨hg, hA⟩

variable [X.IsAdditive] (hv : IsAffineEtaleCover v) {S : ∀ i, LogPrismOver (𝓛.log (spfPoint (v i)))} (hS : ∀ i, IsCechObject (LogPrismOver.toPrism _) (S i))
include hv hS

/-- **Čech objects on the pieces of an affine étale cover** give a Čech object, their product (`proofs.md`, 11.9 (a)). -/
theorem isCechObject_of_isLimit {P : LogPrismOverFunctor 𝓛} {π : ∀ i, P ⟶ ofPointObj (S i)} (hP : IsLimit (Fan.mk P π)) :
    IsCechObject (toPrism 𝓛) P :=
  .of_pieces (F := fun i ↦ pointLifts 𝓛 (v i)) (S := fun i ↦ (pointToElements 𝓛 (v i)).obj (S i)) (exists_isUniversalLift hv)
    (fun i ↦ .obj_of_isEquivalence (U := Functor.Elements.π (pointLifts 𝓛 (v i)) ⋙ toPrism 𝓛) (pointToElements 𝓛 (v i)) (hS i)) hP

/-- The Čech object of 11.9, together with the projections to the given objects. -/
theorem exists_isCechObject : ∃ (P : LogPrismOverFunctor 𝓛) (π : ∀ i, P ⟶ ofPointObj (S i)), Nonempty (IsLimit (Fan.mk P π)) ∧
    IsCechObject (toPrism 𝓛) P :=
  ⟨∏ᶜ fun i ↦ ofPointObj (S i), Pi.π _, ⟨productIsProduct _⟩, isCechObject_of_isLimit hv hS (productIsProduct _)⟩

end LogPrismOverFunctor

end TauCeti
