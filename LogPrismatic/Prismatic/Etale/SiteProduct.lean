/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Product
public import LogPrismatic.Prismatic.Etale.Product
public import LogPrismatic.Prismatic.Site

/-!
# Decompositions of the objects of a prismatic site

Let `U` be a functor from a category `𝒞` to bounded prisms, with pushouts along flat maps and with finite products. The examples are the categories
of log prisms. A map from a finite product `∏ Y i` to an object `Z` decomposes `Z` into a product `∏ Z i`, with maps `Y i ⟶ Z i`: the idempotents of
the product decompose the ring of `Z`. So coproducts with finite products can be computed factor by factor (`proofs.md`, 9.11 (b), step "Products").

## Main results

* `TauCeti.isProductFamily_of_isDisjointCover U`: disjoint covers present the rings as products.
* `TauCeti.isDisjointCover_iff U`: a family of maps `Z ⟶ Y i` presents `Z` as a product if and only if it is a disjoint cover.
* `TauCeti.exists_decomposition U`.
* `TauCeti.existsUnique_of_isLimit U`: if `D i` is the coproduct of `Y` and `S i`, then `∏ D i` is the coproduct of `Y` and `∏ S i`.
* `TauCeti.existsUnique_of_isLimit_prod U`: if `E i j` is the coproduct of `X i` and `Y j`, then `∏ E i j` is the coproduct of `∏ X i` and `∏ Y j`.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
-/

public section

universe u v w

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry

variable {p : ℕ} [Fact p.Prime] {𝒞 : Type w} [Category.{v} 𝒞] (U : 𝒞 ⥤ BoundedPrismCat.{u} p) {ι : Type} [Finite ι]

/-- A map to a finite product is a cover if the maps to the factors are the members of a covering family. -/
theorem prismCover_of_isLimit [PreservesFiniteProducts U] {X P : 𝒞} {Y : ι → 𝒞} {π : ∀ i, P ⟶ Y i} (h : IsLimit (Fan.mk P π))
    {f : ∀ i, X ⟶ Y i} (hf : isCover p (BoundedPrismCat.lift fun i ↦ U.map (f i))) {l : X ⟶ P} (hl : ∀ i, l ≫ π i = f i) :
    prismCover U l := by
  have h1 := isLimitFanMkObjOfIsLimit U _ _ h
  let e : U.obj P ≅ BoundedPrismCat.pi fun i ↦ U.obj (Y i) := h1.conePointUniqueUpToIso (isLimitPi fun i ↦ U.obj (Y i))
  have he (i : ι) : e.hom ≫ proj _ i = U.map (π i) := h1.conePointUniqueUpToIso_hom_comp (isLimitPi _) ⟨i⟩
  have h2 : U.map l ≫ e.hom = BoundedPrismCat.lift fun i ↦ U.map (f i) := (isLimitPi _).hom_ext fun ⟨i⟩ ↦
    (Category.assoc _ _ _).trans ((congrArg _ (he i)).trans ((U.map_comp _ _).symm.trans
      ((congrArg _ (hl i)).trans (lift_proj _ (fun i ↦ U.map (f i)) i).symm)))
  have h3 : U.map l = BoundedPrismCat.lift (fun i ↦ U.map (f i)) ≫ e.inv := by
    rw [← h2, Category.assoc, e.hom_inv_id, Category.comp_id]
  change isCover p (U.map l)
  rw [h3]
  exact (isCover p).comp_mem _ _ hf (isCover_of_isIso _)

/-- **Disjoint covers present the rings as products**, also after base change. -/
theorem isProductFamily_of_isDisjointCover [HasFlatPushouts U] {P : 𝒞} {Y : ι → 𝒞} {π : ∀ i, P ⟶ Y i} (h : IsDisjointCover fun i ↦ U.map (π i)) :
    IsProductFamily (U ⋙ ring p) π := fun {Z} g ↦ by
  choose D b z sq sq' using fun i ↦ HasFlatPushouts.exists_isPushout (U := U) (π i) g (isEtale_le_isFlat _ (h.isEt i))
  exact ⟨D, b, z, sq, (h.of_isPushout sq').bijective_ring (𝒪 := ring p)⟩

variable [HasFiniteProducts 𝒞] [PreservesFiniteProducts U] [U.ReflectsIsomorphisms]

/-- **Finite products are the disjoint covers.** -/
theorem isDisjointCover_iff {P : 𝒞} {Y : ι → 𝒞} {π : ∀ i, P ⟶ Y i} :
    IsDisjointCover (fun i ↦ U.map (π i)) ↔ Nonempty (IsLimit (Fan.mk P π)) := by
  refine ⟨fun h ↦ ?_, fun ⟨h⟩ ↦ ?_⟩
  · let Q : 𝒞 := ∏ᶜ Y
    let ρ (i : ι) : Q ⟶ Y i := Pi.π Y i
    let hQ : IsLimit (Fan.mk Q ρ) := productIsProduct Y
    let l : P ⟶ Q := Fan.IsLimit.lift hQ π
    have hl (i : ι) : l ≫ ρ i = π i := Fan.IsLimit.fac hQ π i
    have h1 := isLimitFanMkObjOfIsLimit U _ _ hQ
    let e : U.obj Q ≅ BoundedPrismCat.pi fun i ↦ U.obj (Y i) :=
      h1.conePointUniqueUpToIso (isLimitPi fun i ↦ U.obj (Y i))
    have he (i : ι) : e.hom ≫ proj _ i = U.map (ρ i) := h1.conePointUniqueUpToIso_hom_comp (isLimitPi _) ⟨i⟩
    have h2 : U.map l ≫ e.hom = BoundedPrismCat.lift fun i ↦ U.map (π i) := (isLimitPi _).hom_ext fun ⟨i⟩ ↦
      (Category.assoc _ _ _).trans ((congrArg _ (he i)).trans ((U.map_comp _ _).symm.trans
        ((congrArg _ (hl i)).trans (BoundedPrismCat.lift_proj _ (fun i ↦ U.map (π i)) i).symm)))
    have h3 : IsIso (BoundedPrismCat.lift fun i ↦ U.map (π i)) := isIso_lift h
    have h4 : IsIso (U.map l) := by
      rw [show U.map l = BoundedPrismCat.lift (fun i ↦ U.map (π i)) ≫ e.inv by
        rw [← h2, Category.assoc, e.hom_inv_id, Category.comp_id]]
      infer_instance
    have h5 : IsIso l := isIso_of_reflects_iso l U
    exact ⟨IsLimit.ofIsoLimit hQ (Fan.ext (asIso l).symm fun i ↦ (IsIso.eq_inv_comp l).mpr (hl i))⟩
  · have h1 := isLimitFanMkObjOfIsLimit U _ _ h
    let e : U.obj P ≅ BoundedPrismCat.pi fun i ↦ U.obj (Y i) :=
      h1.conePointUniqueUpToIso (isLimitPi fun i ↦ U.obj (Y i))
    have he (i : ι) : e.hom ≫ proj _ i = U.map (π i) := h1.conePointUniqueUpToIso_hom_comp (isLimitPi _) ⟨i⟩
    have h2 := (isDisjointCover_proj fun i ↦ U.obj (Y i)).iso_comp e
    rwa [funext he] at h2

variable [HasFlatPushouts U]
include U

/-- **A map from a finite product decomposes its target.** -/
theorem exists_decomposition {P Z : 𝒞} {Y : ι → 𝒞} {π : ∀ i, P ⟶ Y i} (hP : IsLimit (Fan.mk P π)) (h : P ⟶ Z) :
    ∃ (W : ι → 𝒞) (z : ∀ i, Z ⟶ W i) (b : ∀ i, Y i ⟶ W i), (∀ i, π i ≫ b i = h ≫ z i) ∧ Nonempty (IsLimit (Fan.mk Z z)) := by
  have h1 := (isDisjointCover_iff U).mpr ⟨hP⟩
  choose W b z sq sq' using fun i ↦ HasFlatPushouts.exists_isPushout (U := U) (π i) h (isEtale_le_isFlat _ (h1.isEt i))
  exact ⟨W, z, b, fun i ↦ (sq i).w, (isDisjointCover_iff U).mp (h1.of_isPushout sq')⟩

omit [HasFlatPushouts U] in
/-- Maps to a object with the zero ring are equal. -/
theorem hom_eq_of_subsingleton {X Z : 𝒞} (h : Subsingleton (red.obj (U.obj Z))) (a b : X ⟶ Z) : a = b := by
  let W : Empty → 𝒞 := Empty.elim
  let f (i : Empty) : Z ⟶ W i := i.elim
  have h1 : IsDisjointCover fun i ↦ U.map (f i) := {
    isEt := fun i ↦ i.elim
    isCovering := fun J _ ↦ by
      rw [Ideal.eq_top_iff_one, Subsingleton.elim (1 : red.obj (U.obj Z)) 0]
      exact zero_mem J
    epi := fun i ↦ i.elim
    disjoint := fun {i} ↦ i.elim }
  exact Fan.IsLimit.hom_ext ((isDisjointCover_iff U).mp h1).some _ _ fun i ↦ i.elim

variable [HasEpiProjections U]

/-- **Coproducts with a finite product** are computed factor by factor. -/
theorem existsUnique_of_isLimit {Y S D : 𝒞} {S' D' : ι → 𝒞} {σ : ∀ i, S ⟶ S' i} (hS : IsLimit (Fan.mk S σ))
    {δ : ∀ i, D ⟶ D' i} (hD : IsLimit (Fan.mk D δ)) {f' : ∀ i, Y ⟶ D' i} {g' : ∀ i, S' i ⟶ D' i}
    (H : ∀ (i : ι) (Z : 𝒞) (k : Y ⟶ Z) (k' : S' i ⟶ Z), ∃! l : D' i ⟶ Z, f' i ≫ l = k ∧ g' i ≫ l = k')
    {f : Y ⟶ D} (hf : ∀ i, f ≫ δ i = f' i) {g : S ⟶ D} (hg : ∀ i, g ≫ δ i = σ i ≫ g' i)
    (Z : 𝒞) (k : Y ⟶ Z) (k' : S ⟶ Z) : ∃! l : D ⟶ Z, f ≫ l = k ∧ g ≫ l = k' := by
  obtain ⟨W, z, b, hb, ⟨hW⟩⟩ := exists_decomposition U hS k'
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
    obtain ⟨V, v, a', ha', ⟨hV⟩⟩ := exists_decomposition U hD a
    refine Fan.IsLimit.hom_ext hV _ _ fun i ↦ ?_
    change a ≫ v i = b ≫ v i
    obtain ⟨V', v', b', hb', ⟨hV'⟩⟩ := exists_decomposition U hD (b ≫ v i)
    refine Fan.IsLimit.hom_ext hV' _ _ fun j ↦ ?_
    change (a ≫ v i) ≫ v' j = (b ≫ v i) ≫ v' j
    rw [← ha', ← hb', Category.assoc]
    have h3 : σ i ≫ g' i ≫ a' i ≫ v' j = σ j ≫ g' j ≫ b' j := by
      rw [← Category.assoc, ← hg, ← Category.assoc (σ j), ← hg, Category.assoc, Category.assoc, hb', reassoc_of% ha', reassoc_of% h2, Category.assoc]
    obtain rfl | hij := eq_or_ne i j
    · have h4 : g' i ≫ a' i ≫ v' i = g' i ≫ b' i := HasEpiProjections.eq_of_comp_eq (U := U) hS h3
      have h5 : f' i ≫ a' i ≫ v' i = f' i ≫ b' i := by
        rw [← hf, Category.assoc, Category.assoc, hb', reassoc_of% ha', reassoc_of% h1, Category.assoc]
      rw [(H i _ _ _).unique ⟨h5, h4⟩ ⟨rfl, rfl⟩]
    · refine hom_eq_of_subsingleton U (((isDisjointCover_iff U).mpr ⟨hS⟩).disjoint hij (U.map (g' i ≫ a' i ≫ v' j))
        (U.map (g' j ≫ b' j)) ?_) _ _
      rw [← Functor.map_comp, ← Functor.map_comp, h3]

/-- **Coproducts of finite products** are the products of the coproducts of the factors. -/
theorem existsUnique_of_isLimit_prod {κ : Type} [Finite κ] {P Q D : 𝒞} {X : ι → 𝒞} {Y : κ → 𝒞}
    {E : ι → κ → 𝒞} {π : ∀ i, P ⟶ X i} (hP : IsLimit (Fan.mk P π)) {ρ : ∀ j, Q ⟶ Y j} (hQ : IsLimit (Fan.mk Q ρ))
    {δ : ∀ z : ι × κ, D ⟶ E z.1 z.2} (hD : IsLimit (Fan.mk D δ)) {a : ∀ i j, X i ⟶ E i j} {b : ∀ i j, Y j ⟶ E i j}
    (H : ∀ (i : ι) (j : κ) (Z : 𝒞) (k : X i ⟶ Z) (k' : Y j ⟶ Z), ∃! l : E i j ⟶ Z, a i j ≫ l = k ∧ b i j ≫ l = k')
    {f : P ⟶ D} (hf : ∀ i j, f ≫ δ (i, j) = π i ≫ a i j) {g : Q ⟶ D} (hg : ∀ i j, g ≫ δ (i, j) = ρ j ≫ b i j)
    (Z : 𝒞) (k : P ⟶ Z) (k' : Q ⟶ Z) : ∃! l : D ⟶ Z, f ≫ l = k ∧ g ≫ l = k' := by
  let F (i : ι) : 𝒞 := ∏ᶜ E i
  let ε (i : ι) (j : κ) : F i ⟶ E i j := Pi.π (E i) j
  let hF' (i : ι) : IsLimit (Fan.mk (F i) (ε i)) := productIsProduct (E i)
  let u (i : ι) : X i ⟶ F i := Fan.IsLimit.lift (hF' i) (a i)
  have hu (i : ι) (j : κ) : u i ≫ ε i j = a i j := Fan.IsLimit.fac (hF' i) (a i) j
  let v (i : ι) : Q ⟶ F i := Fan.IsLimit.lift (hF' i) fun j ↦ ρ j ≫ b i j
  have hv (i : ι) (j : κ) : v i ≫ ε i j = ρ j ≫ b i j := Fan.IsLimit.fac (hF' i) (fun j ↦ ρ j ≫ b i j) j
  have h1 (i : ι) := existsUnique_of_isLimit U hQ (hF' i) (H i) (hu i) (hv i)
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
  have h3 := existsUnique_of_isLimit U (Y := Q) hP h2 (f' := v) (g' := u) (fun i Z k k' ↦ (existsUnique_congr fun _ ↦ and_comm).mp (h1 i Z k' k))
    (f := g) (fun i ↦ Fan.IsLimit.hom_ext (hF' i) _ _ fun j ↦ by
      change (g ≫ d i) ≫ ε i j = v i ≫ ε i j
      rw [Category.assoc, hd, hg, hv])
    (g := f) (fun i ↦ Fan.IsLimit.hom_ext (hF' i) _ _ fun j ↦ by
      change (f ≫ d i) ≫ ε i j = (π i ≫ u i) ≫ ε i j
      rw [Category.assoc, hd, hf, Category.assoc, hu])
  exact (existsUnique_congr fun _ ↦ and_comm).mp (h3 Z k' k)

end TauCeti
