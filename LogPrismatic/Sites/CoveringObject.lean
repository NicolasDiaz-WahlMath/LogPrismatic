/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Sites.NerveCohomology
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# The Čech complex of a covering object

Let `S` be an object of a site such that every object has a cover that receives a map from `S`, and such that the coproducts `S ^ (n)` of `n + 1`
copies of `S` exist. If an abelian sheaf has no higher cohomology on the `S ^ (n)`, then its cohomology is that of the complex of its sections on
the `S ^ (n)`. This is `proofs.md`, 10.5.

## Main definitions

* `IsCoveringObject J S`: the condition on `S`.
* `CoproductNerve.augmentation`: the resolution of the constant sheaf `ℤ`.
* `SectionsIso.cohomologyEquiv`: **the cohomology is that of the Čech complex**.

## Main results

* `SectionsIso.cohomologyEquiv_naturality`: the isomorphism is natural in the sheaf.

## Tau Ceti

Roadmap PrismaticCohomology, §1.8.
-/

@[expose] public section

open CategoryTheory Limits Opposite Abelian

namespace TauCeti

universe t v w

variable {𝒟 : Type w} [Category.{v} 𝒟] {J : GrothendieckTopology 𝒟ᵒᵖ}

variable (J) in
/-- Every object has a covering by objects that receive a map from `S`. -/
def IsCoveringObject (S : 𝒟) : Prop := ∀ X : 𝒟, ∃ R ∈ J (op X), ∀ ⦃Y : 𝒟⦄ (f : X ⟶ Y), R f.op → Nonempty (S ⟶ Y)

theorem IsCoveringObject.of_exists {S : 𝒟}
    (h : ∀ X : 𝒟, ∃ (Y : 𝒟) (f : X ⟶ Y), Sieve.generate (Presieve.singleton f.op) ∈ J (op X) ∧ Nonempty (S ⟶ Y)) : IsCoveringObject J S := fun X ↦ by
  obtain ⟨Y, f, hf, ⟨s⟩⟩ := h X
  refine ⟨_, hf, ?_⟩
  rintro Z _ ⟨W, g, _, ⟨⟩, _⟩
  exact ⟨s ≫ g.unop⟩

/-- **The Čech nerve of a covering object** resolves the constant sheaf. -/
noncomputable def CoproductNerve.augmentation {S : 𝒟} (T : CoproductNerve S) (hS : IsCoveringObject J S) : CechNerve.Augmentation J T where
  V := (Functor.const _).obj PUnit
  q := { app _ := ↾fun _ ↦ PUnit.unit }
  rel_iff _ _ _ := ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
  isLocallySurjective := ⟨fun {U} s ↦ by
    obtain ⟨R, hR, h⟩ := hS U.unop
    refine J.superset_covering (fun V g hg ↦ ?_) hR
    obtain ⟨a⟩ := h g.unop hg
    exact ⟨⟨a.op⟩, rfl⟩⟩

/-- The free sheaf on the constant presheaf with one element is the constant sheaf `ℤ`. -/
noncomputable def CoproductNerve.freeSheafIso {S : 𝒟} (T : CoproductNerve S) (hS : IsCoveringObject J S) :
    (T.augmentation hS).freeSheaf ≅ (constantSheaf J AddCommGrpCat.{max w v}).obj (AddCommGrpCat.of (ULift ℤ)) :=
  (presheafToSheaf J AddCommGrpCat.{max w v}).mapIso (NatIso.ofComponents
    (fun _ ↦ ((FreeAddCommGroup.uniqueEquiv PUnit).trans AddEquiv.ulift.symm).toAddCommGrpIso) fun _ ↦
      (congrArg (· ≫ _) (AddCommGrpCat.free.map_id PUnit)).trans ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- Two surjections with the same kernel have isomorphic targets. -/
noncomputable def equivOfSurjective {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : A →+ C)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : ∀ a, f a = 0 ↔ g a = 0) : B ≃+ C :=
  (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans ((QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.ext h)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective g hg))

theorem equivOfSurjective_apply {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {f : A →+ B} {g : A →+ C}
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : ∀ a, f a = 0 ↔ g a = 0) (a : A) : equivOfSurjective f g hf hg h (f a) = g a := by
  have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm (f a) = QuotientAddGroup.mk a := (AddEquiv.symm_apply_eq _).mpr rfl
  rw [equivOfSurjective, AddEquiv.trans_apply, h1]
  rfl

namespace SectionsIso

variable {F : 𝒟 ⥤ AddCommGrpCat.{t}} {G : Sheaf J AddCommGrpCat.{max w v}} (M : SectionsIso F G) {S : 𝒟} (T : CoproductNerve S)
  (hS : IsCoveringObject J S)

/-- The class of a cocycle in the cohomology of the site. -/
noncomputable def cohomologyClass (n : ℕ) : (T.d F n).ker →+ Sheaf.H.{max w v} G n where
  toFun x := (Ext.mk₀ (T.freeSheafIso hS).inv).comp (M.cechClass (T.augmentation hS) n x) (zero_add n)
  map_zero' := by rw [map_zero, Ext.comp_zero]
  map_add' x y := by rw [map_add, Ext.comp_add]

variable (hG : ∀ a b, Subsingleton (Ext.{max w v} ((CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).obj (op (T.obj a))) G (b + 1)))

theorem freeSheafIso_inv_comp_eq_zero_iff {n : ℕ} {y : Ext.{max w v} (T.augmentation hS).freeSheaf G n} :
    (Ext.mk₀ (T.freeSheafIso hS).inv).comp y (zero_add n) = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Ext.comp_zero]⟩
  have h2 := congrArg (fun z ↦ (Ext.mk₀ (T.freeSheafIso hS).hom).comp z (zero_add n)) h
  simpa only [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp, Ext.comp_zero] using h2

include hG in
/-- **Every cohomology class is the class of a cocycle.** -/
theorem cohomologyClass_surjective (n : ℕ) : Function.Surjective (M.cohomologyClass T hS n) := fun x ↦ by
  have h : ∃ f, M.cechClass (T.augmentation hS) n f = (Ext.mk₀ (T.freeSheafIso hS).hom).comp x (zero_add n) := by
    cases n with
    | zero => exact (M.cechClass_zero_bijective _).2 _
    | succ n =>
      refine (M.exists_cechClass_eq_iff _ fun a b _ ↦ hG a b).mpr ?_
      have := hG 0 n
      exact Subsingleton.elim (α := Ext.{max w v} ((CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).obj (op (T.obj 0))) G (n + 1)) _ _
  obtain ⟨f, hf⟩ := h
  refine ⟨f, (congrArg (fun z ↦ (Ext.mk₀ (T.freeSheafIso hS).inv).comp z (zero_add n)) hf).trans ?_⟩
  rw [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]

include hG in
/-- The class of a cocycle is zero if and only if its class in the cohomology of the complex is. -/
theorem cohomologyClass_eq_zero_iff (n : ℕ) (x : (T.d F n).ker) : T.homologyMk F n x = 0 ↔ M.cohomologyClass T hS n x = 0 := by
  refine Iff.trans ?_ (freeSheafIso_inv_comp_eq_zero_iff T hS).symm
  cases n with
  | zero => exact (T.homologyMk_zero_eq_zero_iff F x).trans ((map_eq_zero_iff _ (M.cechClass_zero_bijective _).1).symm)
  | succ n => exact (T.homologyMk_eq_zero_iff F x).trans (M.cechClass_eq_zero_iff _ fun a b _ ↦ hG a b).symm

/-- **The cohomology of the site is that of the Čech complex** of a covering object (`proofs.md`, 10.5). -/
noncomputable def cohomologyEquiv (n : ℕ) : (T.complex F).homology n ≃+ Sheaf.H.{max w v} G n :=
  equivOfSurjective _ _ (T.homologyMk_surjective F n) (M.cohomologyClass_surjective T hS hG n) (M.cohomologyClass_eq_zero_iff T hS hG n)

theorem cohomologyEquiv_homologyMk {n : ℕ} (x : (T.d F n).ker) :
    M.cohomologyEquiv T hS hG n (T.homologyMk F n x) = M.cohomologyClass T hS n x := equivOfSurjective_apply _ _ _ _

/-- The class is natural in the sheaf. -/
theorem cohomologyClass_naturality {F' : 𝒟 ⥤ AddCommGrpCat.{t}} {G' : Sheaf J AddCommGrpCat.{max w v}} (M' : SectionsIso F' G') (φ : F ⟶ F')
    (ψ : G ⟶ G') (h : ∀ X x, ψ.hom.app (op (op X)) (M.equiv X x) = M'.equiv X (φ.app X x)) {n : ℕ} (x : (T.d F n).ker) :
    Sheaf.H.map ψ n (M.cohomologyClass T hS n x) =
      M'.cohomologyClass T hS n ⟨φ.app _ x.1, by rw [AddMonoidHom.mem_ker, CechNerve.d_naturality, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩ :=
  (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add n)).trans
    (congrArg (fun z ↦ (Ext.mk₀ (T.freeSheafIso hS).inv).comp z (zero_add n)) (M.cechClass_naturality _ M' φ ψ h x))

end SectionsIso

end TauCeti
