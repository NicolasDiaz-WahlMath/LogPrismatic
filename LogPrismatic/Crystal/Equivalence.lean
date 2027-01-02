/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.FCrystal
import LogPrismatic.Crystal.Inserter

/-!
# Restriction of crystals along an equivalence

Let `G : 𝒟' ⥤ 𝒟` be an equivalence of categories and `𝒪` a functor from `𝒟` to rings. Then restriction along `G` is an equivalence from
modules over `𝒪` to modules over `G ⋙ 𝒪`, and the same holds for crystals, for crystals in vector bundles and for F-crystals. No covers are
needed.

## Main results

* `OModule.bijective_restrict`, `OModule.exists_restrict_iso`: the statement for modules.
* `Crystal.isEquivalence_restrict_of_isEquivalence`, and the same for `VectorBundle` and `FCrystal`.
* `Crystal.isEquivalence_restrict_of_property`, and the same for `VectorBundle` and `FCrystal`: restriction to a full subcategory can be studied on an
  equivalent category.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.5.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v v' w w'

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒟' : Type w'} [Category.{v'} 𝒟'] {𝒪 : 𝒟 ⥤ CommRingCat.{u}} (G : 𝒟' ⥤ 𝒟) [G.IsEquivalence]

namespace OModule

theorem map_map_eq_self (M : OModule 𝒪) {X Y : 𝒟} (a : X ⟶ Y) (b : Y ⟶ X) (h : a ≫ b = 𝟙 X) (x : M.obj X) : M.map b (M.map a x) = x := by
  rw [← M.map_comp, h, M.map_id]

/-- Homomorphisms of modules can be restricted along an equivalence. -/
theorem bijective_restrict (M N : OModule 𝒪) : Function.Bijective ((OModule.restrict G).map : (M ⟶ N) → _) := by
  have h1 (X : 𝒟) : (G.objObjPreimageIso X).inv ≫ (G.objObjPreimageIso X).hom = 𝟙 X := Iso.inv_hom_id _
  refine ⟨fun f f' h ↦ hom_ext fun X x ↦ ?_, fun f ↦ ?_⟩
  · have h2 (y : M.obj (G.obj (G.objPreimage X))) : f.app _ y = f'.app _ y :=
      LinearMap.congr_fun (congrFun (congrArg Hom.app h) (G.objPreimage X)) y
    rw [← M.map_map_eq_self _ _ (h1 X) x, f.naturality, f'.naturality, h2]
  · let c (X : 𝒟) := G.objObjPreimageIso X
    let v (X : 𝒟) (x : M.obj X) : N.obj X := N.map (c X).hom (f.app (G.objPreimage X) (M.map (c X).inv x))
    have hf {X' Y' : 𝒟'} (a : G.obj X' ⟶ G.obj Y') (x : M.obj (G.obj X')) : f.app Y' (M.map a x) = N.map a (f.app X' x) := by
      obtain ⟨a, rfl⟩ := G.map_surjective a
      exact f.naturality a x
    refine ⟨⟨fun X ↦ { toFun := v X, map_add' := fun x y ↦ ?_, map_smul' := fun a x ↦ ?_ }, fun {X Y} a x ↦ ?_⟩, hom_ext fun X' x ↦ ?_⟩
    · refine (congrArg _ ((congrArg _ (map_add (M.map (c X).inv) x y)).trans (map_add (f.app _) _ _))).trans ?_
      exact map_add (N.map (c X).hom) _ _
    · refine (congrArg _ ((congrArg _ (map_smulₛₗ (M.map (c X).inv) a x)).trans ((f.app (G.objPreimage X)).map_smul _ _))).trans ?_
      refine (map_smulₛₗ (N.map (c X).hom) _ _).trans (congrArg (· • v X x) ?_)
      exact (RingHom.congr_fun ((hom_comp _ _).trans (congrArg (fun k ↦ (𝒪.map k).hom) (h1 X))) a).trans (hom_id X a)
    · have h2 : M.map (c Y).inv (M.map a x) = M.map ((c X).hom ≫ a ≫ (c Y).inv) (M.map (c X).inv x) := by
        rw [← M.map_comp, ← M.map_comp, (c X).inv_hom_id_assoc]
      refine (congrArg (fun z ↦ N.map (c Y).hom (f.app _ z)) h2).trans ((congrArg _ (hf _ _)).trans ?_)
      refine (N.map_comp _ _ _).symm.trans (Eq.trans (congrArg (fun k ↦ N.map k _) ?_) (N.map_comp _ _ _))
      rw [Category.assoc, Category.assoc, (c Y).inv_hom_id, Category.comp_id]
    · exact (congrArg _ (hf _ x)).trans (N.map_map_eq_self _ _ (h1 _) _)

/-- Crystals can be extended along an equivalence. -/
theorem exists_restrict_iso {F : OModule (G ⋙ 𝒪)} (hF : F.IsCrystal (G ⋙ 𝒪)) : ∃ F' : OModule 𝒪, F'.IsCrystal 𝒪 ∧
    (F.IsVectorBundle → F'.IsVectorBundle) ∧ Nonempty ((OModule.restrict G).obj F' ≅ F) := by
  let e := G.asEquivalence
  let α : (G.inv ⋙ G) ⋙ 𝒪 ⟶ 𝒪 := Functor.whiskerRight e.counit 𝒪
  let N : OModule ((G.inv ⋙ G) ⋙ 𝒪) := (OModule.restrict G.inv).obj F
  have key {X Y : 𝒟'} (u : X ⟶ Y) (ρ : (G ⋙ 𝒪).obj X →+* (G ⋙ 𝒪).obj Y) (hρ : ((G ⋙ 𝒪).map u).hom = ρ) :
      ∃ l : F.obj X →ₛₗ[ρ] F.obj Y, (∀ m, l m = F.map u m) ∧ IsBaseChangeMap ρ l := by
    subst hρ
    exact ⟨F.map u, fun _ ↦ rfl, hF u⟩
  choose l hl hl' using fun X' : 𝒟' ↦ key (e.unitInv.app X') (α.app (G.obj X')).hom
    (congrArg (fun k ↦ (𝒪.map k).hom) (e.counit_app_functor X').symm)
  let N' : OModule (G ⋙ 𝒪) := (OModule.restrict G).obj ((OModule.baseChange α).obj N)
  let t (X' : 𝒟') : N'.obj X' →ₗ[(G ⋙ 𝒪).obj X'] F.obj X' := Pullback.lift (l X')
  have ht (X' : 𝒟') (m : N.obj (G.obj X')) : t X' (N.toBaseChange α _ m) = F.map (e.unitInv.app X') m := (Pullback.lift_mk (l X') m).trans (hl _ m)
  let f : N' ⟶ F := {
    app := t
    naturality {X' Y'} a := by
      let u : N'.obj X' →ₛₗ[((G ⋙ 𝒪).map a).hom] F.obj Y' := (t Y').comp (N'.map a)
      let u' : N'.obj X' →ₛₗ[((G ⋙ 𝒪).map a).hom] F.obj Y' := (F.map a).comp (t X')
      refine DFunLike.congr_fun (Pullback.semilinear_ext (f := (α.app (G.obj X')).hom) (M := N.obj (G.obj X')) (l := u) (l' := u') fun m ↦ ?_)
      change t Y' ((N.baseChangeObj α).map (G.map a) (N.toBaseChange α _ m)) = F.map a (t X' (N.toBaseChange α _ m))
      rw [← toBaseChange_map, ht, ht]
      refine (F.map_comp _ _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _ _))
      exact congrArg (fun k ↦ F.map k m) (e.unitInv.naturality a) }
  exact ⟨(OModule.baseChange α).obj N, (hF.restrict G.inv).baseChange α, fun h ↦ (h.restrict G.inv).baseChange α,
    ⟨isoOfBijective f hl'⟩⟩

end OModule

/-- Restriction of crystals along an equivalence is an equivalence. -/
instance Crystal.isEquivalence_restrict_of_isEquivalence : (Crystal.restrict (𝒪 := 𝒪) G).IsEquivalence where
  faithful := ⟨fun {F F'} _ _ hf ↦ ObjectProperty.hom_ext _ ((OModule.bijective_restrict G F.obj F'.obj).1 (congrArg (fun k ↦ k.hom) hf))⟩
  full := ⟨fun {F F'} f ↦ by
    obtain ⟨g, hg⟩ := (OModule.bijective_restrict G F.obj F'.obj).2 f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
  essSurj := ⟨fun F ↦ by
    obtain ⟨F', hF', -, ⟨e⟩⟩ := OModule.exists_restrict_iso G F.property
    exact ⟨⟨F', hF'⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

/-- Restriction of vector bundles along an equivalence is an equivalence. -/
instance VectorBundle.isEquivalence_restrict_of_isEquivalence : (VectorBundle.restrict (𝒪 := 𝒪) G).IsEquivalence where
  faithful := ⟨fun {F F'} _ _ hf ↦ ObjectProperty.hom_ext _ ((OModule.bijective_restrict G F.obj F'.obj).1 (congrArg (fun k ↦ k.hom) hf))⟩
  full := ⟨fun {F F'} f ↦ by
    obtain ⟨g, hg⟩ := (OModule.bijective_restrict G F.obj F'.obj).2 f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
  essSurj := ⟨fun F ↦ by
    obtain ⟨F', -, hF', ⟨e⟩⟩ := OModule.exists_restrict_iso G F.property.isCrystal
    exact ⟨⟨F', hF' F.property⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

/-- Restriction of F-crystals along an equivalence is an equivalence. -/
instance FCrystal.isEquivalence_restrict_of_isEquivalence {L : 𝒟 ⥤ CommRingCat.{u}} (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L) :
    (FCrystal.restrict (φ := φ) (α := α) G).IsEquivalence := by
  have hb {F F' : OModule L} := OModule.bijective_restrict G F F'
  refine Inserter.isEquivalence_lift _ _ _ _ (P := OModule.IsVectorBundle) (P' := OModule.IsVectorBundle) (fun _ ↦ Iff.rfl)
    (fun _ ↦ Iff.rfl) (fun _ hF ↦ OModule.IsFCrystal.restrict φ α G hF) (fun F F' _ _ ↦ OModule.bijective_restrict G F F')
    (fun F F' _ _ ↦ hb) (fun F _ k hk ↦ ?_) fun F hF ↦ ?_
  · obtain ⟨g, hg⟩ := hb.2 (inv ((OModule.restrict G).map k))
    exact ⟨g, hb.1 (by rw [Functor.map_comp, hg, IsIso.hom_inv_id]; rfl), hb.1 (by rw [Functor.map_comp, hg, IsIso.inv_hom_id]; rfl)⟩
  · obtain ⟨F', -, hF', e⟩ := OModule.exists_restrict_iso G hF.isCrystal
    exact ⟨F', hF' hF, e⟩

/-! ### Full subcategories that correspond under an equivalence -/

section Property

variable {P : ObjectProperty 𝒟} {P' : ObjectProperty 𝒟'} (hP : ∀ X, P' X ↔ P (G.obj X))

/-- The functor between full subcategories that correspond to each other. -/
def liftProperty : P'.FullSubcategory ⥤ P.FullSubcategory := P.lift (P'.ι ⋙ G) fun X ↦ (hP X.obj).mp X.property

theorem isEquivalence_liftProperty [P.IsClosedUnderIsomorphisms] : (liftProperty G hP).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h ↦ ObjectProperty.hom_ext _ (G.map_injective (congrArg (fun k ↦ k.hom) h))⟩
  full := ⟨fun {_ _} f ↦ by
    obtain ⟨g, hg⟩ := G.map_surjective f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
  essSurj := ⟨fun X ↦ ⟨⟨G.objPreimage X.obj, (hP _).mpr (P.prop_of_iso (G.objObjPreimageIso X.obj).symm X.property)⟩,
    ⟨ObjectProperty.isoMk _ (G.objObjPreimageIso X.obj)⟩⟩⟩

variable [P.IsClosedUnderIsomorphisms]
include hP

/-- If crystals are determined by their restriction to a full subcategory, the same holds for the corresponding full subcategory of an equivalent
category. -/
theorem Crystal.isEquivalence_restrict_of_property (h : (Crystal.restrict (𝒪 := G ⋙ 𝒪) P'.ι).IsEquivalence) :
    (Crystal.restrict (𝒪 := 𝒪) P.ι).IsEquivalence := by
  have := isEquivalence_liftProperty G hP
  have h2 : (Crystal.restrict (𝒪 := 𝒪) P.ι ⋙ Crystal.restrict (𝒪 := P.ι ⋙ 𝒪) (liftProperty G hP)).IsEquivalence :=
    Functor.isEquivalence_trans (Crystal.restrict (𝒪 := 𝒪) G) (Crystal.restrict (𝒪 := G ⋙ 𝒪) P'.ι)
  exact Functor.isEquivalence_of_comp_right _ (Crystal.restrict (𝒪 := P.ι ⋙ 𝒪) (liftProperty G hP))

/-- The same for vector bundles. -/
theorem VectorBundle.isEquivalence_restrict_of_property (h : (VectorBundle.restrict (𝒪 := G ⋙ 𝒪) P'.ι).IsEquivalence) :
    (VectorBundle.restrict (𝒪 := 𝒪) P.ι).IsEquivalence := by
  have := isEquivalence_liftProperty G hP
  have h2 : (VectorBundle.restrict (𝒪 := 𝒪) P.ι ⋙ VectorBundle.restrict (𝒪 := P.ι ⋙ 𝒪) (liftProperty G hP)).IsEquivalence :=
    Functor.isEquivalence_trans (VectorBundle.restrict (𝒪 := 𝒪) G) (VectorBundle.restrict (𝒪 := G ⋙ 𝒪) P'.ι)
  exact Functor.isEquivalence_of_comp_right _ (VectorBundle.restrict (𝒪 := P.ι ⋙ 𝒪) (liftProperty G hP))

/-- The same for F-crystals. -/
theorem FCrystal.isEquivalence_restrict_of_property {L : 𝒟 ⥤ CommRingCat.{u}} {φ : 𝒪 ⟶ 𝒪} {α : 𝒪 ⟶ L}
    (h : (FCrystal.restrict (φ := Functor.whiskerLeft G φ) (α := Functor.whiskerLeft G α) P'.ι).IsEquivalence) :
    (FCrystal.restrict (φ := φ) (α := α) P.ι).IsEquivalence := by
  have := isEquivalence_liftProperty G hP
  have h2 : (FCrystal.restrict (φ := φ) (α := α) P.ι ⋙ FCrystal.restrict (φ := Functor.whiskerLeft P.ι φ) (α := Functor.whiskerLeft P.ι α)
      (liftProperty G hP)).IsEquivalence :=
    Functor.isEquivalence_trans (FCrystal.restrict (φ := φ) (α := α) G) (FCrystal.restrict (φ := Functor.whiskerLeft G φ) (α := Functor.whiskerLeft G α) P'.ι)
  exact Functor.isEquivalence_of_comp_right _ (FCrystal.restrict (φ := Functor.whiskerLeft P.ι φ) (α := Functor.whiskerLeft P.ι α) (liftProperty G hP))

end Property

end TauCeti
