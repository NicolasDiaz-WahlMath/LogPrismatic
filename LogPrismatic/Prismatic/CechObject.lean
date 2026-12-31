/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Comparison
public import LogPrismatic.Prismatic.PrismaticCrystal
import LogPrismatic.Prismatic.Orientable

/-!
# Objects that compute crystals

Let `U : 𝒞 ⥤ BoundedPrismCat p` be a functor, for example from log prisms to prisms. We call an object `S` a *Čech object* if its ideal is
principal, and if for every object `Y` with a principal ideal the coproduct of `Y` and `S` exists and is a cover of `Y`. Then the coproducts of
`n + 1` copies of `S` exist, the maps from `S` to them are covers, every object has a cover that receives a map from `S`, and crystals on `𝒞` are
the same as modules over the ring of `S` with a descent datum.

Framed log prisms are Čech objects (`proofs.md`, 7.6), and so are finite products of Čech objects on the pieces of an étale cover (`proofs.md`,
9.11).

## Main definitions

* `TauCeti.IsCechObject U S`.
* `TauCeti.IsCechObject.selfCoproducts`: the coproducts of two and three copies.
* `TauCeti.IsCechObject.crystalEquivalence`, `TauCeti.IsCechObject.vectorBundleEquivalence`, `TauCeti.IsCechObject.fCrystalEquivalence`.

## Main results

* `TauCeti.IsCechObject.exists_selfCoproduct`: the coproduct of `n + 1` copies, and the maps to it are covers.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §§7.2, 7.5.
-/

@[expose] public section

universe u v w

open CategoryTheory

namespace TauCeti

/-- The self-coproducts of `S` from a coproduct `S₁` of `S` with itself and a coproduct of `S₁` with `S`. -/
theorem SelfCoproducts.nonempty_of_coproducts {𝒟 : Type w} [Category.{v} 𝒟] {S S₁ S₂ : 𝒟} {i i' : S ⟶ S₁} {j : S₁ ⟶ S₂} {j' : S ⟶ S₂}
    (h₁ : ∀ (Z : 𝒟) (k k' : S ⟶ Z), ∃! l : S₁ ⟶ Z, i ≫ l = k ∧ i' ≫ l = k')
    (h₂ : ∀ (Z : 𝒟) (k : S₁ ⟶ Z) (k' : S ⟶ Z), ∃! l : S₂ ⟶ Z, j ≫ l = k ∧ j' ≫ l = k') :
    ∃ T : SelfCoproducts (isUnder.self S), T.S₁.obj = S₁ ∧ T.S₂.obj = S₂ :=
  let ⟨T, _, hT⟩ := SelfCoproducts.exists_isPreservedBy (𝟭 𝒟) h₁ h₂
  ⟨T, hT⟩

open BoundedPrismCat

variable {p : ℕ} [Fact p.Prime] {𝒞 : Type w} [Category.{v} 𝒞]

/-- **Čech objects**: the ideal of `S` is principal, and coproducts with `S` exist and are covers, for objects with a principal ideal. -/
structure IsCechObject (U : 𝒞 ⥤ BoundedPrismCat.{u} p) (S : 𝒞) : Prop where
  isOrientable : (U.obj S).prism.IsOrientable
  exists_coproduct (Y : 𝒞) (hY : (U.obj Y).prism.IsOrientable) : ∃ (C : 𝒞) (f : Y ⟶ C) (g : S ⟶ C), prismCover U f ∧
    ∀ (Z : 𝒞) (k : Y ⟶ Z) (k' : S ⟶ Z), ∃! l : C ⟶ Z, f ≫ l = k ∧ g ≫ l = k'

namespace IsCechObject

variable {U : 𝒞 ⥤ BoundedPrismCat.{u} p} {S : 𝒞} (hS : IsCechObject U S)
include hS

/-- Čech objects are kept by equivalences. -/
theorem of_isEquivalence {𝒟 : Type*} [Category* 𝒟] (E : 𝒟 ⥤ 𝒞) [E.IsEquivalence] {S' : 𝒟} (e : E.obj S' ≅ S) : IsCechObject (E ⋙ U) S' where
  isOrientable := isOrientable_of_hom (U.map e.inv) hS.isOrientable
  exists_coproduct Y hY := by
    obtain ⟨C, f, g, hf, H⟩ := hS.exists_coproduct (E.obj Y) hY
    let c := E.objObjPreimageIso C
    obtain ⟨f', hf'⟩ := E.map_surjective (f ≫ c.inv)
    obtain ⟨g', hg'⟩ := E.map_surjective (e.hom ≫ g ≫ c.inv)
    refine ⟨E.objPreimage C, f', g', ?_, fun Z k k' ↦ ?_⟩
    · change isCover p (U.map (E.map f'))
      rw [hf']
      exact (prismCover U).comp_mem _ _ hf (isCover_of_isIso (U.map c.inv))
    · obtain ⟨l, ⟨h1, h2⟩, h3⟩ := H (E.obj Z) (E.map k) (e.inv ≫ E.map k')
      obtain ⟨l', hl'⟩ := E.map_surjective (c.hom ≫ l)
      refine ⟨l', ⟨E.map_injective ?_, E.map_injective ?_⟩, fun m ⟨h4, h5⟩ ↦ E.map_injective ?_⟩
      · rw [E.map_comp, hf', hl', Category.assoc, c.inv_hom_id_assoc, h1]
      · rw [E.map_comp, hg', hl', Category.assoc, Category.assoc, c.inv_hom_id_assoc, h2, e.hom_inv_id_assoc]
      · rw [hl', ← h3 (c.inv ≫ E.map m) ⟨?_, ?_⟩, c.hom_inv_id_assoc]
        · rw [← Category.assoc, ← hf', ← E.map_comp, h4]
        · rw [← cancel_epi e.hom, e.hom_inv_id_assoc, ← h5, E.map_comp, hg', Category.assoc, Category.assoc]

/-- **The self-coproducts of a Čech object**: the coproduct of `n + 1` copies exists, and the maps to it are covers. -/
theorem exists_selfCoproduct (n : ℕ) : ∃ (C : 𝒞) (q : Fin (n + 1) → (S ⟶ C)),
    (∀ i, prismCover U (q i)) ∧ ∀ (Z : 𝒞) (k : Fin (n + 1) → (S ⟶ Z)), ∃! l : C ⟶ Z, ∀ i, q i ≫ l = k i := by
  -- it is enough to have a cover for the index `0`, by symmetry
  suffices h : ∃ (C : 𝒞) (q : Fin (n + 1) → (S ⟶ C)), prismCover U (q 0) ∧
      ∀ (Z : 𝒞) (k : Fin (n + 1) → (S ⟶ Z)), ∃! l : C ⟶ Z, ∀ i, q i ≫ l = k i by
    obtain ⟨C, q, h0, H⟩ := h
    refine ⟨C, q, fun i ↦ ?_, H⟩
    obtain ⟨e, he, -⟩ := H C fun j ↦ q (Equiv.swap 0 i j)
    have he2 : e ≫ e = 𝟙 C := (H C q).unique (fun j ↦ by rw [← Category.assoc, he, he, Equiv.swap_apply_self])
      fun j ↦ Category.comp_id _
    have : IsIso e := ⟨e, he2, he2⟩
    have h1 := he 0
    rw [Equiv.swap_apply_left] at h1
    rw [← h1]
    exact (prismCover U).comp_mem _ _ h0 (BoundedPrismCat.isCover_of_isIso (U.map e))
  induction n with
  | zero =>
    refine ⟨S, fun _ ↦ 𝟙 S, (prismCover U).id_mem S, fun Z k ↦ ⟨k 0, fun i ↦ ?_, fun l hl ↦ ?_⟩⟩
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact Category.id_comp _
    · rw [← hl 0, Category.id_comp]
  | succ n ih =>
    obtain ⟨C, q, h0, H⟩ := ih
    obtain ⟨C', f, g, hf, H'⟩ := hS.exists_coproduct C (isOrientable_of_hom (U.map (q 0)) hS.isOrientable)
    refine ⟨C', Fin.snoc (fun i ↦ q i ≫ f) g, ?_, fun Z k ↦ ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      exact (prismCover U).comp_mem _ _ h0 hf
    · obtain ⟨m, hm, hmu⟩ := H Z fun i ↦ k i.castSucc
      obtain ⟨l, ⟨hl, hl'⟩, hlu⟩ := H' Z m (k (.last _))
      refine ⟨l, fun i ↦ ?_, fun l' h ↦ hlu l' ⟨hmu _ fun i ↦ ?_, ?_⟩⟩
      · induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last, hl']
        | cast i => rw [Fin.snoc_castSucc, Category.assoc, hl, hm]
      · have := h i.castSucc
        rwa [Fin.snoc_castSucc, Category.assoc] at this
      · have := h (.last _)
        rwa [Fin.snoc_last] at this

theorem nonempty_selfCoproducts : Nonempty (SelfCoproducts (isUnder.self S)) := by
  obtain ⟨S₁, i, i', -, H₁⟩ := hS.exists_coproduct S hS.isOrientable
  obtain ⟨S₂, j, j', -, H₂⟩ := hS.exists_coproduct S₁ (isOrientable_of_hom (U.map i) hS.isOrientable)
  exact ⟨(SelfCoproducts.nonempty_of_coproducts H₁ H₂).choose⟩

/-- The coproducts of two and of three copies of a Čech object, in the form used for descent data. -/
noncomputable def selfCoproducts : SelfCoproducts (isUnder.self S) := hS.nonempty_selfCoproducts.some

variable (hU : ∀ Y : 𝒞, ∃ (C : 𝒞) (f : Y ⟶ C), prismCover U f ∧ (U.obj C).prism.IsOrientable)
include hU

/-- Every object has a cover that receives a map from a given Čech object, if every object has a cover with a principal ideal. -/
theorem exists_isCover_hom (Y : 𝒞) : ∃ (C : 𝒞) (f : Y ⟶ C), prismCover U f ∧ isUnder S C := by
  obtain ⟨Y', f, hf, hY'⟩ := hU Y
  obtain ⟨C, f', g, hf', -⟩ := hS.exists_coproduct Y' hY'
  exact ⟨C, f ≫ f', (prismCover U).comp_mem _ _ hf hf', ⟨g⟩⟩

variable [HasFlatPushouts U]

/-- **Crystals of modules** over the rings `A / ((p) + I) ^ n` are modules with descent datum. -/
noncomputable def crystalEquivalence (n : ℕ) : Crystal (((adicIdeal p).restrict U).level n) ≌
    DescentContext.Datum (hS.selfCoproducts.ring ((isUnder S).ι ⋙ ((adicIdeal p).restrict U).level n)).context :=
  Crystal.equivalenceDescentDatum hS.selfCoproducts (hS.exists_isCover_hom hU) ((isAdicCoverClass_prismCover U).level n)

/-- **Crystals in vector bundles** are finite projective modules with descent datum. -/
noncomputable def vectorBundleEquivalence : PrismaticVectorBundle U ≌ (hS.selfCoproducts.ring ((isUnder S).ι ⋙ U ⋙ ring p)).VectorBundleDatum :=
  PrismaticVectorBundle.cech hS.selfCoproducts (hS.exists_isCover_hom hU)

/-- **F-crystals** are finite projective modules with descent datum and Frobenius. -/
noncomputable def fCrystalEquivalence : PrismaticFCrystal U ≌
    hS.selfCoproducts.FCrystalDatum (Functor.whiskerLeft (isUnder S).ι (Functor.whiskerLeft U (frobenius p)))
      (Functor.whiskerLeft (isUnder S).ι (Functor.whiskerLeft U (toAwayRing p))) :=
  PrismaticFCrystal.cech hS.selfCoproducts (hS.exists_isCover_hom hU)

end IsCechObject

end TauCeti
