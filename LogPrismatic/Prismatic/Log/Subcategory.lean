/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.FramedCrystal
public import LogPrismatic.Crystal.Comparison
import LogPrismatic.Prismatic.Orientable
import TauCeti.RingTheory.Prismatic.Transversal.Flat

/-!
# Crystals on a full subcategory of the log prisms over a chart

Let `G : 𝒟 ⥤ 𝒞` be a fully faithful functor to the category `𝒞` of log prisms over a chart. Assume that the image is closed under flat maps, that
it contains a framed log prism `S`, and that the ideals of its objects are principal. Then the self-coproducts of `S` lie in the image, and
restriction along `G` is an equivalence for crystals of modules, for crystals in vector bundles and for F-crystals. This is `proofs.md`, 7.10.

The main example is the category of the transversal log prisms with a principal ideal, for a framed log prism `S` that is transversal.
The objects of this category do not cover all log prisms over the chart, so descent alone does not give the result.

## Main results

* `TauCeti.ChartedLogPrism.IsFramed.isEquivalence_restrict_of_isClosedUnderFlat`, and the same for vector bundles and F-crystals.
* `TauCeti.ChartedLogPrism.IsFramed.existsUnique_of_selfCoproduct`: self-coproducts of `S` in the subcategory have the universal property
  for all log prisms over the chart.
* `TauCeti.ChartedLogPrism.isClosedUnderFlat_isTransversalOrientable`: the main example.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.5.
-/

@[expose] public section

universe u v w

open CategoryTheory

namespace TauCeti

open BoundedPrismCat

variable {p : ℕ} [Fact p.Prime]

/-- The image of the functor `G` is closed under maps that are flat on prisms. -/
def IsClosedUnderFlat {𝒞 : Type*} [Category* 𝒞] {𝒟 : Type*} [Category* 𝒟] (U : 𝒞 ⥤ BoundedPrismCat.{u} p) (G : 𝒟 ⥤ 𝒞) : Prop :=
  ∀ ⦃X : 𝒟⦄ ⦃Y : 𝒞⦄ (f : G.obj X ⟶ Y), isFlat p (U.map f) → G.essImage Y

theorem IsClosedUnderFlat.of_essSurj {𝒞 : Type*} [Category* 𝒞] {𝒟 : Type*} [Category* 𝒟] (U : 𝒞 ⥤ BoundedPrismCat.{u} p) (G : 𝒟 ⥤ 𝒞)
    [G.EssSurj] : IsClosedUnderFlat U G :=
  fun _ Y _ _ ↦ Functor.EssSurj.mem_essImage (F := G) Y

/-- Pushouts of flat maps in a full subcategory that is closed under flat maps. -/
theorem IsClosedUnderFlat.hasFlatPushouts {𝒞 : Type*} [Category* 𝒞] {𝒟 : Type*} [Category* 𝒟] {U : 𝒞 ⥤ BoundedPrismCat.{u} p}
    [HasFlatPushouts U] {G : 𝒟 ⥤ 𝒞} [G.Full] [G.Faithful] (hG : IsClosedUnderFlat U G) : HasFlatPushouts (G ⋙ U) where
  exists_isPushout {X Y X'} f g hf := by
    obtain ⟨B, h, i, sq, sq'⟩ := HasFlatPushouts.exists_isPushout (U := U) (G.map f) (G.map g) hf
    obtain ⟨B', ⟨e⟩⟩ := hG i (of_isPushout sq' hf).1
    obtain ⟨h', hh⟩ := G.map_surjective (h ≫ e.inv)
    obtain ⟨i', hi⟩ := G.map_surjective (i ≫ e.inv)
    have sq₁ : IsPushout (G.map f) (G.map g) (G.map h') (G.map i') := by
      rw [hh, hi]
      exact sq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp) (by simp) (by simp)
    refine ⟨B', h', i', .of_map G (G.map_injective (by simpa using sq₁.w)) sq₁, ?_⟩
    change IsPushout (U.map (G.map f)) (U.map (G.map g)) (U.map (G.map h')) (U.map (G.map i'))
    rw [hh, hi, U.map_comp, U.map_comp]
    exact sq'.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (U.mapIso e.symm) (by simp) (by simp) (by simp) (by simp)

namespace ChartedLogPrism

namespace IsFramed

variable {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] [IsCancelMul P] {θ : P →* R} {N N' : Type u} (b : GroupBasis P N) {x : N' → R}
  {𝒟 : Type w} [Category.{v} 𝒟] {G : 𝒟 ⥤ ChartedLogPrism p θ} [G.Full] [G.Faithful] (hG : IsClosedUnderFlat (toPrism p θ) G)
  (hO : ∀ X, (G.obj X).IsOrientable) {S : 𝒟} {σ : Framing x (G.obj S)} (hS : IsFramed σ)
include b hG hS

omit [G.Faithful] in
/-- The coproduct with `S` lies in the subcategory. -/
theorem exists_coproduct_obj (Y : 𝒟) (hY : (G.obj Y).IsOrientable) :
    ∃ (C : 𝒟) (f : Y ⟶ C) (g : S ⟶ C), prismCover (G ⋙ toPrism p θ) f ∧
      ∀ (Z : ChartedLogPrism p θ) (k : G.obj Y ⟶ Z) (k' : G.obj S ⟶ Z), ∃! l : G.obj C ⟶ Z, G.map f ≫ l = k ∧ G.map g ≫ l = k' := by
  obtain ⟨C, f, g, hf, H⟩ := hS.exists_coproduct b (G.obj Y) hY
  obtain ⟨C', ⟨e⟩⟩ := hG f (isCover_le_isFlat _ hf)
  obtain ⟨f', hf'⟩ := G.map_surjective (f ≫ e.inv)
  obtain ⟨g', hg'⟩ := G.map_surjective (g ≫ e.inv)
  refine ⟨C', f', g', ?_, fun Z k k' ↦ ?_⟩
  · change isCover p ((toPrism p θ).map (G.map f'))
    rw [hf']
    exact (prismCover (toPrism p θ)).comp_mem _ _ hf (isCover_of_isIso ((toPrism p θ).map e.inv))
  · obtain ⟨l, ⟨h, h'⟩, hl⟩ := H Z k k'
    rw [hf', hg']
    refine ⟨e.hom ≫ l, ⟨by simpa using h, by simpa using h'⟩, fun m ⟨n, n'⟩ ↦ ?_⟩
    rw [← hl (e.inv ≫ m) ⟨by simpa using n, by simpa using n'⟩, e.hom_inv_id_assoc]

omit [G.Faithful] in
theorem exists_isCover_hom_obj (Y : 𝒟) (hY : (G.obj Y).IsOrientable) : ∃ (C : 𝒟) (f : Y ⟶ C), prismCover (G ⋙ toPrism p θ) f ∧ isUnder S C :=
  let ⟨C, f, g, hf, _⟩ := hS.exists_coproduct_obj b hG Y hY
  ⟨C, f, hf, ⟨g⟩⟩

/-- The self-coproducts of `S` in the subcategory are kept by `G`. -/
theorem exists_isPreservedBy : ∃ T : SelfCoproducts (isUnder.self S), T.IsPreservedBy (isUnder.map G S) := by
  obtain ⟨S₁, i, i', -, H₁⟩ := hS.exists_coproduct_obj b hG S hS.isOrientable
  obtain ⟨S₂, j, j', -, H₂⟩ := hS.exists_coproduct_obj b hG S₁ (BoundedPrismCat.isOrientable_of_hom ((toPrism p θ).map (G.map i)) hS.isOrientable)
  obtain ⟨T, hT, -⟩ := SelfCoproducts.exists_isPreservedBy G H₁ H₂
  exact ⟨T, hT⟩

omit hG in
/-- **Self-coproducts of `S` in the subcategory** have the universal property for all log prisms over the chart, and the maps from `S` are
covers. -/
theorem existsUnique_of_selfCoproduct (hG : IsClosedUnderFlat (toPrism p θ) G) {n : ℕ} {C : 𝒟} {q : Fin (n + 1) → (S ⟶ C)}
    (hC : ∀ (Z : 𝒟) (k : Fin (n + 1) → (S ⟶ Z)), ∃! l : C ⟶ Z, ∀ i, q i ≫ l = k i) :
    (∀ i, prismCover (G ⋙ toPrism p θ) (q i)) ∧
      ∀ (Z : ChartedLogPrism p θ) (k : Fin (n + 1) → (G.obj S ⟶ Z)), ∃! l : G.obj C ⟶ Z, ∀ i, G.map (q i) ≫ l = k i := by
  obtain ⟨C', q', hq', H⟩ := hS.exists_selfCoproduct b n
  obtain ⟨C'', ⟨e⟩⟩ := hG (q' 0) (isCover_le_isFlat _ (hq' 0))
  choose q'' hq'' using fun i ↦ G.map_surjective (q' i ≫ e.inv)
  -- the two self-coproducts are isomorphic
  obtain ⟨m, hm, -⟩ := H (G.obj C) fun i ↦ G.map (q i)
  obtain ⟨l, hl, -⟩ := hC C'' q''
  have h1 : m ≫ G.map l ≫ e.hom = 𝟙 C' := (H C' q').unique (fun i ↦ by
    rw [reassoc_of% hm i, ← G.map_comp_assoc, hl, hq'', Category.assoc, e.inv_hom_id, Category.comp_id]) fun i ↦ Category.comp_id _
  have h2 : G.map l ≫ e.hom ≫ m = 𝟙 (G.obj C) := by
    obtain ⟨m', hm'⟩ := G.map_surjective (e.hom ≫ m)
    have : l ≫ m' = 𝟙 C := (hC C q).unique (fun i ↦ G.map_injective (by
      rw [reassoc_of% hl i, G.map_comp, hq'', hm', Category.assoc, e.inv_hom_id_assoc, hm])) fun i ↦ Category.comp_id _
    rw [← hm', ← G.map_comp, this, G.map_id]
  refine ⟨fun i ↦ ?_, fun Z k ↦ ?_⟩
  · have : IsIso m := ⟨G.map l ≫ e.hom, h1, (Category.assoc _ _ _).trans h2⟩
    change isCover p ((toPrism p θ).map (G.map (q i)))
    rw [← hm i]
    exact (prismCover (toPrism p θ)).comp_mem _ _ (hq' i) (isCover_of_isIso ((toPrism p θ).map m))
  · obtain ⟨g, hg, hu⟩ := H Z k
    refine ⟨G.map l ≫ e.hom ≫ g, fun i ↦ ?_, fun g' hg' ↦ ?_⟩
    · rw [← hm i, Category.assoc, reassoc_of% h1, hg]
    · rw [← hu (m ≫ g') fun i ↦ by rw [reassoc_of% hm i, hg'], reassoc_of% h2]

include hO

/-- **Restriction of crystals of modules** over `(A, I, M) ↦ A / ((p) + I) ^ n` to the subcategory is an equivalence (`proofs.md`, 7.10(b)). -/
theorem isEquivalence_restrict_of_isClosedUnderFlat (n : ℕ) :
    (Crystal.restrict (𝒪 := ((adicIdeal p).restrict (toPrism p θ)).level n) G).IsEquivalence := by
  have := hG.hasFlatPushouts
  obtain ⟨T, hT⟩ := hS.exists_isPreservedBy b hG
  exact Crystal.isEquivalence_restrict_of_isPreservedBy hT (hS.exists_isCover_hom b) (fun X ↦ hS.exists_isCover_hom_obj b hG X (hO X))
    ((isAdicCoverClass_prismCover (toPrism p θ)).level n) ((isAdicCoverClass_prismCover (G ⋙ toPrism p θ)).level n)

/-- **Restriction of prismatic crystals in vector bundles** to the subcategory is an equivalence (`proofs.md`, 7.10(b)). -/
theorem isEquivalence_restrict_vectorBundle_of_isClosedUnderFlat :
    (VectorBundle.restrict (𝒪 := toPrism p θ ⋙ ring p) G).IsEquivalence := by
  have := hG.hasFlatPushouts
  obtain ⟨T, hT⟩ := hS.exists_isPreservedBy b hG
  exact VectorBundle.isEquivalence_restrict_of_isPreservedBy hT (hS.exists_isCover_hom b)
    (fun X ↦ hS.exists_isCover_hom_obj b hG X (hO X)) (isAdicCoverClass_prismCover (toPrism p θ))
    (isAdicCoverClass_prismCover (G ⋙ toPrism p θ))

/-- **Restriction of prismatic F-crystals** to the subcategory is an equivalence (`proofs.md`, 7.10(b)). -/
theorem isEquivalence_restrict_fCrystal_of_isClosedUnderFlat :
    (FCrystal.restrict (φ := Functor.whiskerLeft (toPrism p θ) (frobenius p)) (α := Functor.whiskerLeft (toPrism p θ) (toAwayRing p))
      G).IsEquivalence := by
  have := hG.hasFlatPushouts
  obtain ⟨T, hT⟩ := hS.exists_isPreservedBy b hG
  exact FCrystal.isEquivalence_restrict_of_isPreservedBy hT (hS.exists_isCover_hom b)
    (fun X ↦ hS.exists_isCover_hom_obj b hG X (hO X)) (isAdicCoverClass_prismCover (toPrism p θ))
    (isAdicCoverClass_prismCover (G ⋙ toPrism p θ)) (isAway_whiskerLeft (toPrism p θ)) (isAway_whiskerLeft (G ⋙ toPrism p θ))
    fun X ↦ toAwayRing_injective p ((toPrism p θ).obj X)

end IsFramed

/-! ### Transversal log prisms -/

variable {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R}

variable (p θ) in
/-- The log prisms over the chart that are transversal and have a principal ideal. -/
def isTransversalOrientable : ObjectProperty (ChartedLogPrism p θ) := fun X ↦ X.base.right.prism.IsTransversal ∧ X.IsOrientable

/-- The transversal log prisms with a principal ideal are closed under flat maps. If they contain a framed log prism, the theorems above
apply to them. -/
theorem isClosedUnderFlat_isTransversalOrientable : IsClosedUnderFlat (toPrism p θ) (isTransversalOrientable p θ).ι := fun X Y f hf ↦
  ⟨⟨Y, Prism.Hom.IsFlat.isTransversal hf X.property.1, BoundedPrismCat.isOrientable_of_hom ((toPrism p θ).map f) X.property.2⟩, ⟨Iso.refl _⟩⟩

end ChartedLogPrism

end TauCeti
