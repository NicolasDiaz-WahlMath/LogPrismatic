/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.DescentData
public import LogPrismatic.Crystal.FCrystal
public import TauCeti.RingTheory.Prismatic.FCrystal.OverPrism

/-!
# Crystals on a category with an initial object

If `X₀` is an initial object of `𝒟`, then a crystal over `𝒪` is determined by its value at `X₀`, and every module over `𝒪 X₀` occurs
(`proofs.md`, 5.6). For F-crystals the value at `X₀` is an F-crystal in the sense of Tau Ceti. In particular, on a category with one object and one
morphism our F-crystals are those of Tau Ceti (`proofs.md`, 5.11).

## Main definitions

* `OModule.eval X`: the value at `X`.
* `FCrystal.eval X`: the value of an F-crystal at `X`, an object of Tau Ceti's `Prismatic.FCrystal.OverPrism`.

## Main results

* `Crystal.isEquivalence_eval`, `VectorBundle.isEquivalence_eval`, `FCrystal.isEquivalence_eval`: the value at an initial object is an
  equivalence of categories.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §§7.1, 7.5.
-/

@[expose] public section

open CategoryTheory Limits

namespace TauCeti

universe u v w

/-- Our base change of modules is Mathlib's extension of scalars. -/
noncomputable def pullbackFunctorIso {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    CosimplicialRing.pullbackFunctor f ≅ ModuleCat.extendScalars.{u} f :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {M N} l ↦ ModuleCat.hom_ext (Pullback.hom_ext fun m ↦ by
    change (CosimplicialRing.pullbackFunctor f).map l (Pullback.mk f M m) = (ModuleCat.extendScalars.{u} f).map l (Pullback.mk f M m)
    exact Pullback.map_mk _ _ _)

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 𝒪' L : 𝒟 ⥤ CommRingCat.{u}}

namespace OModule

/-- The value of a module over `𝒪` at `X`. -/
def eval (X : 𝒟) : OModule 𝒪 ⥤ ModuleCat.{u} (𝒪.obj X) where
  obj F := .of _ (F.obj X)
  map f := ModuleCat.ofHom (f.app X)

/-- The value commutes with change of coefficients. -/
noncomputable def evalBaseChangeIso (α : 𝒪 ⟶ 𝒪') (X : 𝒟) :
    baseChange α ⋙ eval X ≅ eval X ⋙ ModuleCat.extendScalars.{u} (α.app X).hom :=
  (NatIso.ofComponents fun _ ↦ Iso.refl _ : baseChange α ⋙ eval X ≅ eval X ⋙ CosimplicialRing.pullbackFunctor (α.app X).hom) ≪≫
    Functor.isoWhiskerLeft (eval X) (pullbackFunctorIso (α.app X).hom)

variable {X₀ : 𝒟} (h₀ : IsInitial X₀)

include h₀ in
/-- A morphism out of a crystal is determined by its value at an initial object, and every linear map occurs. -/
theorem IsCrystal.bijective_eval {F : OModule 𝒪} (hF : IsCrystal 𝒪 F) (G : OModule 𝒪) :
    Function.Bijective ((eval X₀).map : (F ⟶ G) → _) := by
  refine ⟨fun f g h ↦ hom_ext fun X ↦ DFunLike.congr_fun ((hF (h₀.to X)).hom_ext (u := f.app X) (u' := g.app X) fun m ↦ ?_), fun l ↦ ?_⟩
  · have h1 : f.app X₀ m = g.app X₀ m := congrArg (fun k ↦ k.hom m) h
    rw [f.naturality, g.naturality, h1]
  · let l : F.obj X₀ →ₗ[𝒪.obj X₀] G.obj X₀ := l.hom
    have h1 (X : 𝒟) := (hF (h₀.to X)).exists_lift (g := RingHom.id _) (k := (𝒪.map (h₀.to X)).hom) (RingHom.id_comp _)
      ((G.map (h₀.to X)).comp l)
    choose f hf using h1
    have hf' (X : 𝒟) (m : F.obj X₀) : f X (F.map (h₀.to X) m) = G.map (h₀.to X) (l m) := hf X m
    refine ⟨⟨f, fun {X Y} a ↦ DFunLike.congr_fun ((hF (h₀.to X)).hom_ext (u := (f Y).comp (F.map a)) (u' := (G.map a).comp (f X)) fun m ↦ ?_)⟩,
      ModuleCat.hom_ext (LinearMap.ext fun (m : F.obj X₀) ↦ ?_)⟩
    · change f Y (F.map a (F.map _ m)) = G.map a (f X (F.map _ m))
      rw [← F.map_comp, h₀.hom_ext (h₀.to X ≫ a) (h₀.to Y), hf', hf', ← G.map_comp, h₀.hom_ext (h₀.to X ≫ a) (h₀.to Y)]
    · have h2 := hf' X₀ m
      rw [h₀.hom_ext (h₀.to X₀) (𝟙 _), F.map_id, G.map_id] at h2
      exact h2

include h₀ in
/-- The crystal of a module over the ring of an initial object. -/
theorem exists_isCrystal (M : ModuleCat.{u} (𝒪.obj X₀)) : ∃ F : OModule 𝒪, IsCrystal 𝒪 F ∧ Nonempty ((eval X₀).obj F ≅ M) := by
  let C : 𝒟 ⥤ CommRingCat.{u} := (Functor.const 𝒟).obj (𝒪.obj X₀)
  let α : C ⟶ 𝒪 := ⟨fun X ↦ 𝒪.map (h₀.to X), fun {X Y} a ↦ by
    rw [← 𝒪.map_comp, h₀.hom_ext (h₀.to X ≫ a) (h₀.to Y)]
    exact Category.id_comp _⟩
  let M' : OModule C :=
    { obj := fun _ ↦ M
      map := fun _ ↦ LinearMap.id
      map_id := fun _ _ ↦ rfl
      map_comp := fun _ _ _ ↦ rfl }
  have hid : (α.app X₀).hom = RingHom.id _ := by
    change (𝒪.map (h₀.to X₀)).hom = _
    rw [h₀.hom_ext (h₀.to X₀) (𝟙 _), 𝒪.map_id]; rfl
  refine ⟨(baseChange α).obj M', IsCrystal.baseChange α fun X Y a ↦ (IsBaseChangeMap.iff_bijective Function.bijective_id).mpr
    Function.bijective_id, ⟨LinearEquiv.toModuleIso ((Pullback.congrHom M hid).trans (Pullback.idEquiv M))⟩⟩

end OModule

variable {X₀ : 𝒟} (h₀ : IsInitial X₀)

include h₀ in
/-- **Crystals on a category with an initial object** are modules over the ring of this object. -/
theorem Crystal.isEquivalence_eval : (ObjectProperty.ι _ ⋙ OModule.eval X₀ : Crystal 𝒪 ⥤ _).IsEquivalence where
  faithful := ⟨fun {F G _ _} h ↦ ObjectProperty.hom_ext _ ((F.property.bijective_eval h₀ G.obj).1 h)⟩
  full := ⟨fun {F G} l ↦ by
    obtain ⟨f, hf⟩ := (F.property.bijective_eval h₀ G.obj).2 l
    exact ⟨ObjectProperty.homMk f, hf⟩⟩
  essSurj := ⟨fun M ↦ by
    obtain ⟨F, hF, h⟩ := OModule.exists_isCrystal h₀ M
    exact ⟨⟨F, hF⟩, h⟩⟩

namespace VectorBundle

/-- The value of a vector bundle at `X`, a finite projective module. -/
def eval (X : 𝒟) : VectorBundle 𝒪 ⥤
    ObjectProperty.FullSubcategory fun M : ModuleCat.{u} (𝒪.obj X) ↦ Module.Finite (𝒪.obj X) M ∧ Module.Projective (𝒪.obj X) M :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ OModule.eval X) fun F ↦ ⟨F.property.finite X, F.property.projective X⟩

include h₀ in
theorem exists_eval_iso (M : ModuleCat.{u} (𝒪.obj X₀)) (h : Module.Finite (𝒪.obj X₀) M ∧ Module.Projective (𝒪.obj X₀) M) :
    ∃ F : OModule 𝒪, F.IsVectorBundle ∧ Nonempty ((OModule.eval X₀).obj F ≅ M) := by
  obtain ⟨F, hF, ⟨e⟩⟩ := OModule.exists_isCrystal h₀ M
  obtain ⟨_, _⟩ := h
  have h1 : Module.Finite (𝒪.obj X₀) (F.obj X₀) := .equiv e.toLinearEquiv.symm
  have h2 : Module.Projective (𝒪.obj X₀) (F.obj X₀) := .of_equiv e.toLinearEquiv.symm
  exact ⟨F, ⟨hF, fun X ↦ (hF.finite_projective (h₀.to X)).1, fun X ↦ (hF.finite_projective (h₀.to X)).2⟩, ⟨e⟩⟩

include h₀ in
/-- **Vector bundles on a category with an initial object** are finite projective modules over the ring of this object. -/
theorem isEquivalence_eval : (eval (𝒪 := 𝒪) X₀).IsEquivalence where
  faithful := ⟨fun {F G _ _} h ↦ ObjectProperty.hom_ext _ ((F.property.isCrystal.bijective_eval h₀ G.obj).1
    (congrArg (fun k ↦ k.hom) h))⟩
  full := ⟨fun {F G} l ↦ by
    obtain ⟨f, hf⟩ := (F.property.isCrystal.bijective_eval h₀ G.obj).2 l.hom
    exact ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf⟩⟩
  essSurj := ⟨fun M ↦ by
    obtain ⟨F, hF, ⟨e⟩⟩ := exists_eval_iso h₀ M.obj M.property
    exact ⟨⟨F, hF⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

end VectorBundle

namespace FCrystal

variable (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L)

/-- Tau Ceti's F-crystals over the ring `𝒪 X` with its endomorphism `φ` and the coefficients `L X`. -/
abbrev Value (X : 𝒟) := letI := (α.app X).hom.toAlgebra; Prismatic.FCrystal.OverPrism (φ.app X).hom (L.obj X)

variable {φ α}

/-- The value of an F-crystal at `X`. -/
noncomputable def eval (X : 𝒟) : FCrystal φ α ⥤ Value φ α X :=
  letI := (α.app X).hom.toAlgebra
  ObjectProperty.lift (Prismatic.FCrystal.IsOverPrism (φ.app X).hom (L.obj X))
    (ObjectProperty.ι _ ⋙ Inserter.mapFunctor (OModule.eval X) (OModule.eval X)
      (OModule.evalBaseChangeIso (φ ≫ α) X) (OModule.evalBaseChangeIso α X)) fun F ↦ by
        have h : IsIso F.obj.hom := F.property.2
        refine ⟨F.property.1.finite X, F.property.1.projective X, ?_⟩
        change IsIso ((OModule.evalBaseChangeIso (φ ≫ α) X).inv.app F.obj.obj ≫ (OModule.eval X).map F.obj.hom ≫
          (OModule.evalBaseChangeIso α X).hom.app F.obj.obj)
        infer_instance

/-- An F-crystal is *effective* if `Φ` maps the image of `φ^* F` into `F`. -/
def IsEffective (F : FCrystal φ α) : Prop :=
  ∀ X m, ∃ m', F.obj.hom.app X (F.obj.obj.toBaseChange (φ ≫ α) X m) = F.obj.obj.toBaseChange α X m'

theorem isEffective_iff_app (F : FCrystal φ α) (X : 𝒟) :
    (∀ m, ∃ m', F.obj.hom.app X (F.obj.obj.toBaseChange (φ ≫ α) X m) = F.obj.obj.toBaseChange α X m') ↔
      letI := (α.app X).hom.toAlgebra; Prismatic.FCrystal.OverPrism.IsEffective ((eval X).obj F) := by
  let := (α.app X).hom.toAlgebra
  have h (m m' : F.obj.obj.obj X) : F.obj.hom.app X (F.obj.obj.toBaseChange (φ ≫ α) X m) = F.obj.obj.toBaseChange α X m' ↔
      F.obj.obj.toBaseChange α X m' = Prismatic.FCrystal.OverPrism.frobenius ((eval X).obj F) m :=
    have e : Prismatic.FCrystal.OverPrism.frobenius ((eval X).obj F) m = F.obj.hom.app X (F.obj.obj.toBaseChange (φ ≫ α) X m) :=
      (Prismatic.FCrystal.OverPrism.frobenius_apply ((eval X).obj F) m).trans
        (congrArg (fun k ↦ k.hom (F.obj.obj.toBaseChange (φ ≫ α) X m)) (Prismatic.FCrystal.OverPrism.linearization_hom ((eval X).obj F)))
    ⟨fun h ↦ h.symm.trans e.symm, fun h ↦ (h.trans e).symm⟩
  rw [Prismatic.FCrystal.OverPrism.isEffective_iff]
  exact forall_congr' fun m ↦ exists_congr fun m' ↦ h m m'

/-- An F-crystal is effective if and only if its values are effective in the sense of Tau Ceti. -/
theorem isEffective_iff (F : FCrystal φ α) : F.IsEffective ↔
    ∀ X, letI := (α.app X).hom.toAlgebra; Prismatic.FCrystal.OverPrism.IsEffective ((eval X).obj F) :=
  forall_congr' fun X ↦ isEffective_iff_app F X

include h₀ in
/-- On a category with an initial object an F-crystal is effective if its value at this object is. -/
theorem isEffective_iff_eval (F : FCrystal φ α) : F.IsEffective ↔
    letI := (α.app X₀).hom.toAlgebra; Prismatic.FCrystal.OverPrism.IsEffective ((eval X₀).obj F) := by
  refine (isEffective_iff F).trans ⟨fun h ↦ h X₀, fun h X ↦ ?_⟩
  have h1 : ∀ m, ∃ m', F.obj.hom.app X₀ (F.obj.obj.toBaseChange (φ ≫ α) X₀ m) = F.obj.obj.toBaseChange α X₀ m' :=
    (isEffective_iff_app F X₀).mpr h
  refine (isEffective_iff_app F X).mp fun m ↦ ?_
  induction m using (F.property.1.isCrystal (h₀.to X)).induction with
  | smul b m =>
    obtain ⟨m', hm'⟩ := h1 m
    refine ⟨(φ.app X).hom b • F.obj.obj.map (h₀.to X) m', ?_⟩
    rw [map_smulₛₗ, map_smulₛₗ, OModule.toBaseChange_map, OModule.toBaseChange_map, ← hm']
    refine (map_smul (F.obj.hom.app X) _ _).trans ?_
    exact congrArg (_ • ·) (F.obj.hom.naturality (h₀.to X) _)
  | add x y hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    refine ⟨x' + y', ?_⟩
    rw [map_add, map_add, ← hx, ← hy]
    exact map_add (F.obj.hom.app X) _ _

include h₀ in
/-- **F-crystals on a category with an initial object** are Tau Ceti's F-crystals for this object. -/
theorem isEquivalence_eval : (eval (φ := φ) (α := α) X₀).IsEquivalence := by
  let := (α.app X₀).hom.toAlgebra
  refine Inserter.isEquivalence_lift (OModule.eval X₀) (OModule.eval X₀) (OModule.evalBaseChangeIso (φ ≫ α) X₀)
    (OModule.evalBaseChangeIso α X₀) (P := OModule.IsVectorBundle)
    (P' := fun M : ModuleCat.{u} (𝒪.obj X₀) ↦ Module.Finite (𝒪.obj X₀) M ∧ Module.Projective (𝒪.obj X₀) M) (fun _ ↦ Iff.rfl)
    (fun _ ↦ and_assoc.symm) (fun F hF ↦ ((eval X₀).obj ⟨F, hF⟩).property) (fun F G hF _ ↦ hF.isCrystal.bijective_eval h₀ G)
    (fun F G hF _ ↦ (hF.baseChange (φ ≫ α)).isCrystal.bijective_eval h₀ _) (fun F hF h hh ↦ ?_)
    (VectorBundle.exists_eval_iso h₀)
  have h1 := (hF.baseChange (φ ≫ α)).isCrystal.bijective_eval h₀
  have h2 := (hF.baseChange α).isCrystal.bijective_eval h₀
  obtain ⟨g, hg⟩ := (h2 _).2 (inv ((OModule.eval X₀).map h))
  exact ⟨g, (h1 _).1 (by rw [Functor.map_comp, hg, IsIso.hom_inv_id]; rfl), (h2 _).1 (by rw [Functor.map_comp, hg, IsIso.inv_hom_id]; rfl)⟩

end FCrystal

end TauCeti
