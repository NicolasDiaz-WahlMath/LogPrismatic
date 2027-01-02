/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Category.OpfiberedInGroupoids
public import LogPrismatic.Prismatic.Cohomology.Cech

/-!
# Sites of objects with a map from a fixed object

Let `U : 𝒞 ⥤ BoundedPrismCat p`, and let `G : 𝒞 ⥤ 𝒟` be a functor and `B` an object of `𝒟`. The objects of `𝒞` with a map `B ⟶ G X` form the
category `StructuredArrow B G`. We show that it has the properties that are needed for its flat topology if `𝒞` has them and `G` preserves
finite products. This is used for relative sites, see `proofs.md`, 10.8.

## Main results

* Instances of `HasFlatPushouts` and `HasEpiProjections` for `StructuredArrow.proj B G ⋙ U`.
* `isEquivalence_proj_of_isInitial`: if `B` is initial, this is the category `𝒞`.
* `nonempty_isInitial_structuredArrow`: if `G` is an equivalence, there is an initial object.

## Tau Ceti

Roadmap PrismaticCohomology, §1.1. The statement on categories can be replaced by one of Mathlib.
-/

@[expose] public section

universe u v v' w w'

open CategoryTheory Limits

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {𝒞 : Type w} [Category.{v} 𝒞] {𝒟 : Type w'} [Category.{v'} 𝒟] (G : 𝒞 ⥤ 𝒟) (B : 𝒟)

/-- Maps from `B` can be composed with all maps of `𝒞`, in a unique way. -/
instance IsOpfiberedInGroupoids.structuredArrow_proj : IsOpfiberedInGroupoids (StructuredArrow.proj B G) where
  exists_lift {X S} g := ⟨StructuredArrow.mk (X.hom ≫ G.map g), StructuredArrow.homMk g rfl, Iso.refl _, Category.comp_id g⟩
  existsUnique_desc {X Y Z} f g k hk := by
    refine ⟨StructuredArrow.homMk k ?_, ⟨rfl, StructuredArrow.ext _ _ hk⟩, fun h ⟨h1, _⟩ ↦ StructuredArrow.ext _ _ h1⟩
    rw [← StructuredArrow.w f, Category.assoc, ← G.map_comp]
    exact (congrArg (X.hom ≫ G.map ·) hk).trans (StructuredArrow.w g)

/-- Pushouts along flat maps lift along functors that are opfibered in groupoids. -/
theorem HasFlatPushouts.comp_of_isOpfiberedInGroupoids {ℰ : Type*} [Category* ℰ] (V : ℰ ⥤ 𝒞) [IsOpfiberedInGroupoids V]
    (U : 𝒞 ⥤ BoundedPrismCat.{u} p) [HasFlatPushouts U] : HasFlatPushouts (V ⋙ U) where
  exists_isPushout f g hf := by
    obtain ⟨D, h, i, sq, -⟩ := HasFlatPushouts.exists_isPushout (U := U) (V.map f) (V.map g) hf
    obtain ⟨W, h', i', sq', sq''⟩ := IsOpfiberedInGroupoids.exists_isPushout V f g sq
    exact ⟨W, h', i', sq', isPushout_map (U := U) sq'' hf⟩

variable (U : 𝒞 ⥤ BoundedPrismCat.{u} p)

instance [HasFlatPushouts U] : HasFlatPushouts (StructuredArrow.proj B G ⋙ U) := .comp_of_isOpfiberedInGroupoids _ _

section Product

variable [HasFiniteProducts 𝒞] [PreservesFiniteProducts G]

instance hasFiniteProducts_structuredArrow : HasFiniteProducts (StructuredArrow B G) := ⟨fun _ ↦ inferInstance⟩

instance preservesFiniteProducts_proj : PreservesFiniteProducts (StructuredArrow.proj B G) := ⟨fun _ ↦ inferInstance⟩

instance [HasEpiProjections U] : HasEpiProjections (StructuredArrow.proj B G ⋙ U) where
  eq_of_comp_eq {ι _ P Y π} hπ {i Z a b} h := by
    have : PreservesLimitsOfShape (Discrete ι) (StructuredArrow.proj B G) := preservesLimitsOfShape_of_equiv
      (Discrete.equivalence (Finite.equivFin ι).symm) _
    exact StructuredArrow.ext _ _ (HasEpiProjections.eq_of_comp_eq (U := U)
      (isLimitMapConeFanMkEquiv (StructuredArrow.proj B G) _ _ (isLimitOfPreserves (StructuredArrow.proj B G) hπ))
      (congrArg CommaMorphism.right h))

end Product

/-- If every object of `𝒞` has a cover with a principal ideal, then so has every object with a map from `B`. -/
theorem exists_isCover_isOrientable_structuredArrow
    (hU : ∀ Y : 𝒞, ∃ (C : 𝒞) (f : Y ⟶ C), prismCover U f ∧ (U.obj C).prism.IsOrientable) (Y : StructuredArrow B G) :
    ∃ (C : StructuredArrow B G) (f : Y ⟶ C), prismCover (StructuredArrow.proj B G ⋙ U) f ∧
      ((StructuredArrow.proj B G ⋙ U).obj C).prism.IsOrientable :=
  let ⟨_, f, hf, hC⟩ := hU Y.right
  ⟨StructuredArrow.mk (Y.hom ≫ G.map f), StructuredArrow.homMk f rfl, hf, hC⟩

variable {B}

/-- **If `B` is initial**, the objects with a map from `B` are all objects. -/
theorem isEquivalence_proj_of_isInitial (hB : IsInitial B) : (StructuredArrow.proj B G).IsEquivalence where
  faithful := ⟨fun h ↦ StructuredArrow.ext _ _ h⟩
  full := ⟨fun f ↦ ⟨StructuredArrow.homMk f (hB.hom_ext _ _), rfl⟩⟩
  essSurj := ⟨fun X ↦ ⟨StructuredArrow.mk (hB.to (G.obj X)), ⟨Iso.refl _⟩⟩⟩

/-- If `G` is an equivalence, then the category of the objects `X` with a map `B ⟶ G X` has an initial object. -/
theorem nonempty_isInitial_structuredArrow [G.IsEquivalence] : ∃ X : StructuredArrow B G, Nonempty (IsInitial X) := by
  let e := G.objObjPreimageIso B
  refine ⟨StructuredArrow.mk e.inv, ⟨IsInitial.ofUniqueHom (fun X ↦ StructuredArrow.homMk (G.preimage (e.hom ≫ X.hom)) ?_) fun X f ↦ ?_⟩⟩
  · rw [StructuredArrow.mk_hom_eq_self, G.map_preimage, e.inv_hom_id_assoc]
  · refine StructuredArrow.ext _ _ (G.map_injective ?_)
    refine .trans ?_ (G.map_preimage _).symm
    rw [← StructuredArrow.w f]
    exact (e.hom_inv_id_assoc _).symm

end TauCeti
