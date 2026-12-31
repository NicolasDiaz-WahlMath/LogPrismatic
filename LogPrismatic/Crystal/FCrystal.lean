/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Away
public import LogPrismatic.Crystal.Inserter

/-!
# F-crystals over a functor to rings

Let `𝒪` be a functor from `𝒟` to commutative rings with an endomorphism `φ`, and `α : 𝒪 ⟶ L` a natural map, for example
`𝒪 X → 𝒪 X [1/I X]`. An F-crystal is a vector bundle `F` over `𝒪` with an isomorphism `L ⊗_φ F ≅ L ⊗ F` (`proofs.md`, 5.11). The
definition has the same form as Tau Ceti's F-crystals over a prism, `TauCeti.Prismatic.FCrystal.OverPrism`: they are a full subcategory
of the inserter of the two base change functors.

## Main definitions

* `FCrystal φ α`: the category of F-crystals.
* `FCrystal.restrict`: restriction along a functor.

## Main results

* `FCrystal.isEquivalence_restrict`: F-crystals satisfy descent if `𝒪` is complete for ideals `J X` and `α` inverts ideals `I X`. The proof
  needs descent for morphisms over `L`, but not for modules over `L`.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.5.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w v' w'

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒟' : Type w'} [Category.{v'} 𝒟'] {𝒪 𝒪' L : 𝒟 ⥤ CommRingCat.{u}}

namespace OModule

/-! ### Change of coefficients for composites and restrictions -/

/-- The map `m ↦ 1 ⊗ (1 ⊗ m)`. -/
def toBaseChangeComp (β : 𝒪 ⟶ 𝒪') (α : 𝒪' ⟶ L) (F : OModule 𝒪) (X : 𝒟) :
    F.obj X →ₛₗ[((β ≫ α).app X).hom] ((baseChange α).obj ((baseChange β).obj F)).obj X where
  toFun m := toBaseChange α (F.baseChangeObj β) X (F.toBaseChange β X m)
  map_add' x y := by
    rw [map_add, map_add]
    rfl
  map_smul' a x := by
    rw [map_smulₛₗ, map_smulₛₗ]
    rfl

/-- Change of coefficients in two steps. -/
noncomputable def baseChangeCompIso (β : 𝒪 ⟶ 𝒪') (α : 𝒪' ⟶ L) (F : OModule 𝒪) :
    (baseChange (β ≫ α)).obj F ≅ (baseChange α).obj ((baseChange β).obj F) :=
  isoOfBijective (baseChangeDesc (β ≫ α) (toBaseChangeComp β α F) fun a m ↦
      (congrArg _ (F.toBaseChange_map β a m)).trans (toBaseChange_map α (F.baseChangeObj β) a _))
    fun X ↦ ((F.isBaseChangeMap_toBaseChange β X).trans_iff (g := (α.app X).hom) (k := ((β ≫ α).app X).hom) rfl
      (l' := toBaseChange α (F.baseChangeObj β) X) (l'' := toBaseChangeComp β α F X) fun _ ↦ rfl).mpr
        (isBaseChangeMap_toBaseChange α (F.baseChangeObj β) X)

/-- Change of coefficients commutes with restriction. -/
def restrictBaseChangeIso (G : 𝒟' ⥤ 𝒟) (α : 𝒪 ⟶ 𝒪') :
    baseChange α ⋙ restrict G ≅ restrict G ⋙ baseChange (Functor.whiskerLeft G α) :=
  NatIso.ofComponents fun _ ↦ Iso.refl _

theorem IsSheaf.of_iso {K : MorphismProperty 𝒟} {F G : OModule 𝒪} (e : F ≅ G) (hF : F.IsSheaf K) : G.IsSheaf K := fun {X Y} f hf y hy ↦ by
  have h1 {Z : 𝒟} (z : F.obj Z) : e.inv.app Z (e.hom.app Z z) = z := by rw [← comp_app, e.hom_inv_id, id_app]
  have h2 {Z : 𝒟} (z : G.obj Z) : e.hom.app Z (e.inv.app Z z) = z := by rw [← comp_app, e.inv_hom_id, id_app]
  obtain ⟨x, hx, hu⟩ := hF f hf (e.inv.app Y y) fun a b h ↦ by rw [← e.inv.naturality, ← e.inv.naturality, hy a b h]
  refine ⟨e.hom.app X x, ?_, fun x' h ↦ ?_⟩
  · change G.map f (e.hom.app X x) = y
    rw [← e.hom.naturality, hx, h2]
  · rw [← hu (e.inv.app X x') (by change F.map f (e.inv.app X x') = _; rw [← e.inv.naturality, h]), h2]

variable (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L)

/-- The property of a module `F` over `𝒪` with a map `L ⊗_φ F ⟶ L ⊗ F` of being an F-crystal: `F` is a vector bundle and the map is an
isomorphism. -/
abbrev IsFCrystal : ObjectProperty (Inserter (baseChange (φ ≫ α)) (baseChange α)) := fun F ↦ F.obj.IsVectorBundle ∧ IsIso F.hom

theorem IsFCrystal.restrict (G : 𝒟' ⥤ 𝒟) {F : Inserter (baseChange (φ ≫ α)) (baseChange α)} (hF : IsFCrystal φ α F) :
    IsFCrystal (Functor.whiskerLeft G φ) (Functor.whiskerLeft G α) ((Inserter.mapFunctor (OModule.restrict G) (OModule.restrict G)
      (restrictBaseChangeIso G (φ ≫ α)) (restrictBaseChangeIso G α)).obj F) := by
  have h : IsIso F.hom := hF.2
  refine ⟨hF.1.restrict G, ?_⟩
  change IsIso ((restrictBaseChangeIso G (φ ≫ α)).inv.app F.obj ≫ (OModule.restrict G).map F.hom ≫
    (restrictBaseChangeIso G α).hom.app F.obj)
  infer_instance

end OModule

variable (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L)

/-- **The category of F-crystals.** -/
abbrev FCrystal := (OModule.IsFCrystal φ α).FullSubcategory

namespace FCrystal

variable {φ α}

/-- The underlying vector bundle. -/
abbrev toVectorBundle : FCrystal φ α ⥤ VectorBundle 𝒪 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Inserter.proj _ _) fun F ↦ F.property.1

/-- The Frobenius `L ⊗_φ F ≅ L ⊗ F`. -/
noncomputable def Φ (F : FCrystal φ α) : (OModule.baseChange (φ ≫ α)).obj F.obj.obj ≅ (OModule.baseChange α).obj F.obj.obj :=
  have := F.property.2
  asIso F.obj.hom

/-- Restriction of F-crystals along a functor. -/
def restrict (G : 𝒟' ⥤ 𝒟) : FCrystal φ α ⥤ FCrystal (Functor.whiskerLeft G φ) (Functor.whiskerLeft G α) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Inserter.mapFunctor (OModule.restrict G) (OModule.restrict G)
    (OModule.restrictBaseChangeIso G (φ ≫ α)) (OModule.restrictBaseChangeIso G α)) fun F ↦
      OModule.IsFCrystal.restrict φ α G F.property

variable {K : MorphismProperty 𝒟} {P : ObjectProperty 𝒟} {J I : IdealOn 𝒪}

/-- **Descent for F-crystals** (`proofs.md`, 5.11): F-crystals on `𝒟` are the same as F-crystals on the objects with property `P`, if every
object has a cover with this property. -/
theorem isEquivalence_restrict [J.IsComplete] (HK : IsAdicCoverClass J K) (hP : ∀ {X Y : 𝒟}, (X ⟶ Y) → P X → P Y)
    (hK : ∀ X : 𝒟, ∃ (C : 𝒟) (f : X ⟶ C), K f ∧ P C) (hα : I.IsAway α) (hI : ∀ X, Function.Injective (α.app X).hom) :
    (restrict (φ := φ) (α := α) P.ι).IsEquivalence := by
  have h0 := VectorBundle.isEquivalence_restrict hP hK HK
  have hs {F : OModule 𝒪} (hF : F.IsVectorBundle) : ((OModule.baseChange α).obj F).IsSheaf K :=
    have (X : 𝒟) := hF.projective X
    OModule.IsSheaf.baseChange_away hα hI (hF.isSheaf HK)
  have hs' {F : OModule 𝒪} (hF : F.IsVectorBundle) : ((OModule.baseChange (φ ≫ α)).obj F).IsSheaf K :=
    OModule.IsSheaf.of_iso (OModule.baseChangeCompIso φ α F).symm (hs (hF.baseChange φ))
  have hext {N M : OModule L} (hM : M.IsSheaf K) := OModule.existsUnique_extend (N := N) hM (fun f g hf ↦ by
    obtain ⟨B, h, i, sq, hi, -⟩ := HK.exists_isPushout f g hf
    exact ⟨B, h, i, sq.w, hi⟩) hP hK
  have hbij {N M : OModule L} (hM : M.IsSheaf K) :
      Function.Bijective ((OModule.restrict P.ι).map : (N ⟶ M) → _) := by
    refine ⟨fun f g h ↦ (hext hM ((OModule.restrict P.ι).map g)).unique (fun X hX x ↦ congrArg (fun k ↦ OModule.Hom.app k ⟨X, hX⟩ x) h)
      fun _ _ _ ↦ rfl, fun g ↦ ?_⟩
    obtain ⟨f, hf, -⟩ := hext hM g
    exact ⟨f, OModule.hom_ext fun X x ↦ hf X.obj X.property x⟩
  refine Inserter.isEquivalence_lift _ _ _ _ (P := OModule.IsVectorBundle) (P' := OModule.IsVectorBundle) (fun _ ↦ Iff.rfl)
    (fun _ ↦ Iff.rfl) (fun _ h ↦ OModule.IsFCrystal.restrict φ α P.ι h) (fun F G hF hG ↦ ?_) (fun F G _ hG ↦ hbij (hs hG)) (fun F hF h hh ↦ ?_) fun F hF ↦ ?_
  · let F' : VectorBundle 𝒪 := ⟨F, hF⟩
    let G' : VectorBundle 𝒪 := ⟨G, hG⟩
    refine ⟨fun f g h ↦ ?_, fun f ↦ ?_⟩
    · have h' : (VectorBundle.restrict (𝒪 := 𝒪) P.ι).map (ObjectProperty.homMk f : F' ⟶ G') =
        (VectorBundle.restrict (𝒪 := 𝒪) P.ι).map (ObjectProperty.homMk g : F' ⟶ G') := ObjectProperty.hom_ext _ h
      exact congrArg (fun k ↦ k.hom) ((VectorBundle.restrict (𝒪 := 𝒪) P.ι).map_injective h')
    · let f' : (VectorBundle.restrict (𝒪 := 𝒪) P.ι).obj F' ⟶ (VectorBundle.restrict (𝒪 := 𝒪) P.ι).obj G' := ObjectProperty.homMk f
      obtain ⟨g, hg⟩ := (VectorBundle.restrict (𝒪 := 𝒪) P.ι).map_surjective f'
      exact ⟨g.hom, congrArg (fun k ↦ k.hom) hg⟩
  · obtain ⟨g, hg⟩ := (hbij (hs' hF)).2 (inv ((OModule.restrict P.ι).map h))
    exact ⟨g, (hbij (hs' hF)).1 (by rw [Functor.map_comp, hg, IsIso.hom_inv_id]; rfl),
      (hbij (hs hF)).1 (by rw [Functor.map_comp, hg, IsIso.inv_hom_id]; rfl)⟩
  · let F' := (VectorBundle.restrict (𝒪 := 𝒪) P.ι).objPreimage ⟨F, hF⟩
    exact ⟨F'.obj, F'.property, ⟨(ObjectProperty.ι _).mapIso ((VectorBundle.restrict (𝒪 := 𝒪) P.ι).objObjPreimageIso ⟨F, hF⟩)⟩⟩

end FCrystal

end TauCeti
