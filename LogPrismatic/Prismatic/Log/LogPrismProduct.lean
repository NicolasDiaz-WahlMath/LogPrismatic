/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.LogPrismSite
public import LogPrismatic.Prismatic.Etale.Product

/-!
# Decompositions of log prisms

A map from a finite product `∏ Y i` of log prisms to a log prism `Z` decomposes `Z` into a product `∏ Z i`, with maps `Y i ⟶ Z i`: the idempotents
of the product decompose the ring of `Z`. So coproducts with finite products can be computed factor by factor (`proofs.md`, 9.11 (b), step
"Products").

## Main results

* `TauCeti.LogPrismOver.isDisjointCover_iff`: a family of maps `Z ⟶ Y i` presents `Z` as a product if and only if it is a disjoint cover.
* `TauCeti.LogPrismOver.exists_decomposition`.
* `TauCeti.LogPrismOver.existsUnique_of_isLimit`: if `D i` is the coproduct of `Y` and `S i`, then `∏ D i` is the coproduct of `Y` and `∏ S i`.
* `TauCeti.LogPrismOver.existsUnique_of_isLimit_prod`: if `E i j` is the coproduct of `X i` and `Y j`, then `∏ E i j` is the coproduct of `∏ X i`
  and `∏ Y j`.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure EtaleGeometry.HomOver

open SpfCat (structureRing ofPrism ofRing)

variable {p : ℕ} [Fact p.Prime] {R : CompleteRing.{u} p}

namespace LogPrismOver

variable {𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)} {ι : Type} [Finite ι]

/-- A map to a finite product is a cover if the maps to the factors are the members of a covering family. -/
theorem prismCover_of_isLimit {X P : LogPrismOver 𝓛} {Y : ι → LogPrismOver 𝓛} {π : ∀ i, P ⟶ Y i} (h : IsLimit (Fan.mk P π))
    {f : ∀ i, X ⟶ Y i} (hf : isCover p (BoundedPrismCat.lift fun i ↦ (toPrism 𝓛).map (f i))) {l : X ⟶ P} (hl : ∀ i, l ≫ π i = f i) :
    prismCover (toPrism 𝓛) l := by
  have h1 := isLimitFanMkObjOfIsLimit (toPrism 𝓛) _ _ h
  let e : (toPrism 𝓛).obj P ≅ BoundedPrismCat.pi fun i ↦ (toPrism 𝓛).obj (Y i) := h1.conePointUniqueUpToIso (isLimitPi fun i ↦ (toPrism 𝓛).obj (Y i))
  have he (i : ι) : e.hom ≫ proj _ i = (toPrism 𝓛).map (π i) := h1.conePointUniqueUpToIso_hom_comp (isLimitPi _) ⟨i⟩
  have h2 : (toPrism 𝓛).map l ≫ e.hom = BoundedPrismCat.lift fun i ↦ (toPrism 𝓛).map (f i) := (isLimitPi _).hom_ext fun ⟨i⟩ ↦
    (Category.assoc _ _ _).trans ((congrArg _ (he i)).trans (((toPrism 𝓛).map_comp _ _).symm.trans
      ((congrArg _ (hl i)).trans (lift_proj _ (fun i ↦ (toPrism 𝓛).map (f i)) i).symm)))
  have h3 : (toPrism 𝓛).map l = BoundedPrismCat.lift (fun i ↦ (toPrism 𝓛).map (f i)) ≫ e.inv := by
    rw [← h2, Category.assoc, e.hom_inv_id, Category.comp_id]
  change isCover p ((toPrism 𝓛).map l)
  rw [h3]
  exact (isCover p).comp_mem _ _ hf (isCover_of_isIso _)

/-- **Finite products of log prisms are the disjoint covers.** -/
theorem isDisjointCover_iff {P : LogPrismOver 𝓛} {Y : ι → LogPrismOver 𝓛} {π : ∀ i, P ⟶ Y i} :
    IsDisjointCover (fun i ↦ (toPrism 𝓛).map (π i)) ↔ Nonempty (IsLimit (Fan.mk P π)) := by
  refine ⟨fun h ↦ ?_, fun ⟨h⟩ ↦ ?_⟩
  · obtain ⟨Q, ρ, ⟨hQ⟩, -⟩ := exists_isLimit_pi Y
    let l : P ⟶ Q := Fan.IsLimit.lift hQ π
    have hl (i : ι) : l ≫ ρ i = π i := Fan.IsLimit.fac hQ π i
    have h1 := isLimitFanMkObjOfIsLimit (toPrism 𝓛) _ _ hQ
    let e : (toPrism 𝓛).obj Q ≅ BoundedPrismCat.pi fun i ↦ (toPrism 𝓛).obj (Y i) :=
      h1.conePointUniqueUpToIso (isLimitPi fun i ↦ (toPrism 𝓛).obj (Y i))
    have he (i : ι) : e.hom ≫ proj _ i = (toPrism 𝓛).map (ρ i) := h1.conePointUniqueUpToIso_hom_comp (isLimitPi _) ⟨i⟩
    have h2 : (toPrism 𝓛).map l ≫ e.hom = BoundedPrismCat.lift fun i ↦ (toPrism 𝓛).map (π i) := (isLimitPi _).hom_ext fun ⟨i⟩ ↦
      (Category.assoc _ _ _).trans ((congrArg _ (he i)).trans (((toPrism 𝓛).map_comp _ _).symm.trans
        ((congrArg _ (hl i)).trans (BoundedPrismCat.lift_proj _ (fun i ↦ (toPrism 𝓛).map (π i)) i).symm)))
    have h3 : IsIso (BoundedPrismCat.lift fun i ↦ (toPrism 𝓛).map (π i)) := isIso_lift h
    have h4 : IsIso ((toPrism 𝓛).map l) := by
      rw [show (toPrism 𝓛).map l = BoundedPrismCat.lift (fun i ↦ (toPrism 𝓛).map (π i)) ≫ e.inv by
        rw [← h2, Category.assoc, e.hom_inv_id, Category.comp_id]]
      infer_instance
    have h5 : IsIso l := (isIso_iff l).mpr (by
      have : IsIso ((StructuredArrow.proj _ _).map (Hom.base l)) := h4
      exact isIso_of_reflects_iso _ (StructuredArrow.proj _ _))
    exact ⟨IsLimit.ofIsoLimit hQ (Fan.ext (asIso l).symm fun i ↦ (IsIso.eq_inv_comp l).mpr (hl i))⟩
  · have h1 := isLimitFanMkObjOfIsLimit (toPrism 𝓛) _ _ h
    let e : (toPrism 𝓛).obj P ≅ BoundedPrismCat.pi fun i ↦ (toPrism 𝓛).obj (Y i) :=
      h1.conePointUniqueUpToIso (isLimitPi fun i ↦ (toPrism 𝓛).obj (Y i))
    have he (i : ι) : e.hom ≫ proj _ i = (toPrism 𝓛).map (π i) := h1.conePointUniqueUpToIso_hom_comp (isLimitPi _) ⟨i⟩
    have h2 := (isDisjointCover_proj fun i ↦ (toPrism 𝓛).obj (Y i)).iso_comp e
    rwa [funext he] at h2

/-- **A map from a finite product decomposes its target.** -/
theorem exists_decomposition {P Z : LogPrismOver 𝓛} {Y : ι → LogPrismOver 𝓛} {π : ∀ i, P ⟶ Y i} (hP : IsLimit (Fan.mk P π)) (h : P ⟶ Z) :
    ∃ (W : ι → LogPrismOver 𝓛) (z : ∀ i, Z ⟶ W i) (b : ∀ i, Y i ⟶ W i), (∀ i, π i ≫ b i = h ≫ z i) ∧ Nonempty (IsLimit (Fan.mk Z z)) := by
  have h1 := isDisjointCover_iff.mpr ⟨hP⟩
  choose W b z sq sq' using fun i ↦ HasFlatPushouts.exists_isPushout (U := toPrism 𝓛) (π i) h (isEtale_le_isFlat _ (h1.isEt i))
  exact ⟨W, z, b, fun i ↦ (sq i).w, isDisjointCover_iff.mp (h1.of_isPushout sq')⟩

/-- Maps to a log prism with the zero ring are equal. -/
theorem hom_eq_of_subsingleton {X Z : LogPrismOver 𝓛} (h : Subsingleton (red.obj ((toPrism 𝓛).obj Z))) (a b : X ⟶ Z) : a = b := by
  let W : Empty → LogPrismOver 𝓛 := Empty.elim
  let f (i : Empty) : Z ⟶ W i := i.elim
  have h1 : IsDisjointCover fun i ↦ (toPrism 𝓛).map (f i) := {
    isEt := fun i ↦ i.elim
    isCovering := fun J _ ↦ by
      rw [Ideal.eq_top_iff_one, Subsingleton.elim (1 : red.obj ((toPrism 𝓛).obj Z)) 0]
      exact zero_mem J
    epi := fun i ↦ i.elim
    disjoint := fun {i} ↦ i.elim }
  exact Fan.IsLimit.hom_ext (isDisjointCover_iff.mp h1).some _ _ fun i ↦ i.elim

/-- **Coproducts with a finite product** are computed factor by factor. -/
theorem existsUnique_of_isLimit {Y S D : LogPrismOver 𝓛} {S' D' : ι → LogPrismOver 𝓛} {σ : ∀ i, S ⟶ S' i} (hS : IsLimit (Fan.mk S σ))
    {δ : ∀ i, D ⟶ D' i} (hD : IsLimit (Fan.mk D δ)) {f' : ∀ i, Y ⟶ D' i} {g' : ∀ i, S' i ⟶ D' i}
    (H : ∀ (i : ι) (Z : LogPrismOver 𝓛) (k : Y ⟶ Z) (k' : S' i ⟶ Z), ∃! l : D' i ⟶ Z, f' i ≫ l = k ∧ g' i ≫ l = k')
    {f : Y ⟶ D} (hf : ∀ i, f ≫ δ i = f' i) {g : S ⟶ D} (hg : ∀ i, g ≫ δ i = σ i ≫ g' i)
    (Z : LogPrismOver 𝓛) (k : Y ⟶ Z) (k' : S ⟶ Z) : ∃! l : D ⟶ Z, f ≫ l = k ∧ g ≫ l = k' := by
  obtain ⟨W, z, b, hb, ⟨hW⟩⟩ := exists_decomposition hS k'
  choose l hl using fun i ↦ (H i (W i) (k ≫ z i) (b i)).exists
  refine ⟨Fan.IsLimit.lift hW fun i ↦ δ i ≫ l i, ⟨?_, ?_⟩, ?_⟩
  · refine Fan.IsLimit.hom_ext hW _ _ fun i ↦ ?_
    change (f ≫ _) ≫ z i = k ≫ z i
    rw [Category.assoc, show Fan.IsLimit.lift hW (fun i ↦ δ i ≫ l i) ≫ z i = _ from Fan.IsLimit.fac hW _ i, ← Category.assoc, hf, (hl i).1]
  · refine Fan.IsLimit.hom_ext hW _ _ fun i ↦ ?_
    change (g ≫ _) ≫ z i = k' ≫ z i
    rw [Category.assoc, show Fan.IsLimit.lift hW (fun i ↦ δ i ≫ l i) ≫ z i = _ from Fan.IsLimit.fac hW _ i, ← Category.assoc, hg,
      Category.assoc, (hl i).2, hb]
  · suffices huniq : ∀ {a b : D ⟶ Z}, f ≫ a = f ≫ b → g ≫ a = g ≫ b → a = b from fun m ⟨h1, h2⟩ ↦ by
      refine huniq (h1.trans ?_) (h2.trans ?_)
      · refine Fan.IsLimit.hom_ext hW _ _ fun i ↦ ?_
        change k ≫ z i = (f ≫ _) ≫ z i
        rw [Category.assoc, show Fan.IsLimit.lift hW (fun i ↦ δ i ≫ l i) ≫ z i = _ from Fan.IsLimit.fac hW _ i, ← Category.assoc, hf, (hl i).1]
      · refine Fan.IsLimit.hom_ext hW _ _ fun i ↦ ?_
        change k' ≫ z i = (g ≫ _) ≫ z i
        rw [Category.assoc, show Fan.IsLimit.lift hW (fun i ↦ δ i ≫ l i) ≫ z i = _ from Fan.IsLimit.fac hW _ i, ← Category.assoc, hg,
          Category.assoc, (hl i).2, hb]
    intro a b h1 h2
    -- decompose the target twice, by the images of the factors under both maps
    obtain ⟨V, v, a', ha', ⟨hV⟩⟩ := exists_decomposition hD a
    refine Fan.IsLimit.hom_ext hV _ _ fun i ↦ ?_
    change a ≫ v i = b ≫ v i
    obtain ⟨V', v', b', hb', ⟨hV'⟩⟩ := exists_decomposition hD (b ≫ v i)
    refine Fan.IsLimit.hom_ext hV' _ _ fun j ↦ ?_
    change (a ≫ v i) ≫ v' j = (b ≫ v i) ≫ v' j
    rw [← ha', ← hb', Category.assoc]
    have h3 : σ i ≫ g' i ≫ a' i ≫ v' j = σ j ≫ g' j ≫ b' j := by
      rw [← Category.assoc, ← hg, ← Category.assoc (σ j), ← hg, Category.assoc, Category.assoc, hb', reassoc_of% ha', reassoc_of% h2, Category.assoc]
    obtain rfl | hij := eq_or_ne i j
    · have h4 : g' i ≫ a' i ≫ v' i = g' i ≫ b' i := HasEpiProjections.eq_of_comp_eq (U := toPrism 𝓛) hS h3
      have h5 : f' i ≫ a' i ≫ v' i = f' i ≫ b' i := by
        rw [← hf, Category.assoc, Category.assoc, hb', reassoc_of% ha', reassoc_of% h1, Category.assoc]
      rw [(H i _ _ _).unique ⟨h5, h4⟩ ⟨rfl, rfl⟩]
    · refine hom_eq_of_subsingleton ((isDisjointCover_iff.mpr ⟨hS⟩).disjoint hij ((toPrism 𝓛).map (g' i ≫ a' i ≫ v' j))
        ((toPrism 𝓛).map (g' j ≫ b' j)) ?_) _ _
      rw [← Functor.map_comp, ← Functor.map_comp, h3]

/-- **Coproducts of finite products** are the products of the coproducts of the factors. -/
theorem existsUnique_of_isLimit_prod {κ : Type} [Finite κ] {P Q D : LogPrismOver 𝓛} {X : ι → LogPrismOver 𝓛} {Y : κ → LogPrismOver 𝓛}
    {E : ι → κ → LogPrismOver 𝓛} {π : ∀ i, P ⟶ X i} (hP : IsLimit (Fan.mk P π)) {ρ : ∀ j, Q ⟶ Y j} (hQ : IsLimit (Fan.mk Q ρ))
    {δ : ∀ z : ι × κ, D ⟶ E z.1 z.2} (hD : IsLimit (Fan.mk D δ)) {a : ∀ i j, X i ⟶ E i j} {b : ∀ i j, Y j ⟶ E i j}
    (H : ∀ (i : ι) (j : κ) (Z : LogPrismOver 𝓛) (k : X i ⟶ Z) (k' : Y j ⟶ Z), ∃! l : E i j ⟶ Z, a i j ≫ l = k ∧ b i j ≫ l = k')
    {f : P ⟶ D} (hf : ∀ i j, f ≫ δ (i, j) = π i ≫ a i j) {g : Q ⟶ D} (hg : ∀ i j, g ≫ δ (i, j) = ρ j ≫ b i j)
    (Z : LogPrismOver 𝓛) (k : P ⟶ Z) (k' : Q ⟶ Z) : ∃! l : D ⟶ Z, f ≫ l = k ∧ g ≫ l = k' := by
  choose F ε hF using fun i ↦ exists_isLimit_pi (E i)
  let hF' (i : ι) := (hF i).1.some
  let u (i : ι) : X i ⟶ F i := Fan.IsLimit.lift (hF' i) (a i)
  have hu (i : ι) (j : κ) : u i ≫ ε i j = a i j := Fan.IsLimit.fac (hF' i) (a i) j
  let v (i : ι) : Q ⟶ F i := Fan.IsLimit.lift (hF' i) fun j ↦ ρ j ≫ b i j
  have hv (i : ι) (j : κ) : v i ≫ ε i j = ρ j ≫ b i j := Fan.IsLimit.fac (hF' i) (fun j ↦ ρ j ≫ b i j) j
  have h1 (i : ι) := existsUnique_of_isLimit hQ (hF' i) (H i) (hu i) (hv i)
  let d (i : ι) : D ⟶ F i := Fan.IsLimit.lift (hF' i) fun j ↦ δ (i, j)
  have hd (i : ι) (j : κ) : d i ≫ ε i j = δ (i, j) := Fan.IsLimit.fac (hF' i) (fun j ↦ δ (i, j)) j
  have h2 : IsLimit (Fan.mk D d) := Fan.IsLimit.mk _ (fun s ↦ Fan.IsLimit.lift hD fun z ↦ s.proj z.1 ≫ ε z.1 z.2)
    (fun s i ↦ Fan.IsLimit.hom_ext (hF' i) _ _ fun j ↦ by
      change (_ ≫ d i) ≫ ε i j = s.proj i ≫ ε i j
      rw [Category.assoc, hd]
      exact Fan.IsLimit.fac hD (fun z ↦ s.proj z.1 ≫ ε z.1 z.2) (i, j))
    fun s m hm ↦ Fan.IsLimit.hom_ext hD _ _ fun z ↦ by
      refine .trans ?_ (Fan.IsLimit.fac hD (fun z ↦ s.proj z.1 ≫ ε z.1 z.2) z).symm
      exact (congrArg (m ≫ ·) (hd z.1 z.2).symm).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ε z.1 z.2) (hm z.1)))
  have h3 := existsUnique_of_isLimit (Y := Q) hP h2 (f' := v) (g' := u) (fun i Z k k' ↦ (existsUnique_congr fun _ ↦ and_comm).mp (h1 i Z k' k))
    (f := g) (fun i ↦ Fan.IsLimit.hom_ext (hF' i) _ _ fun j ↦ by
      change (g ≫ d i) ≫ ε i j = v i ≫ ε i j
      rw [Category.assoc, hd, hg, hv])
    (g := f) (fun i ↦ Fan.IsLimit.hom_ext (hF' i) _ _ fun j ↦ by
      change (f ≫ d i) ≫ ε i j = (π i ≫ u i) ≫ ε i j
      rw [Category.assoc, hd, hf, Category.assoc, hu])
  exact (existsUnique_congr fun _ ↦ and_comm).mp (h3 Z k' k)

end LogPrismOver

end TauCeti
