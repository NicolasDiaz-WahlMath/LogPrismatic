/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Sites.NerveResolution

/-!
# Cohomology classes of Čech cocycles

Let `S ^ (n)` be the objects of a Čech nerve that resolves the free abelian sheaf `ℤ[V]`, and let `G` be an abelian sheaf. An element of
`G (S ^ (n))` with differential zero has a class in `Extⁿ(ℤ[V], G)`. If the objects `S ^ (a)` have no cohomology in the degrees between `0` and
`n`, the classes are the elements that vanish on `S ^ (0)`, and the class is zero if and only if the element is a differential. This is
`proofs.md`, 10.2, for the resolutions of 10.3 and 10.5.

A sheaf for which cohomology is defined has values in a universe that contains the objects of the site. The sections are given by a functor `F`
with values in a smaller universe, so that the complexes stay there.

## Main definitions

* `SectionsIso F G`: the sheaf `G` has the sections `F`, up to the universe.
* `SectionsIso.cechClass`: the class of a cocycle.

## Main results

* `SectionsIso.exists_cechClass_eq_iff`, `SectionsIso.cechClass_eq_zero_iff`: which elements are classes, and which classes are zero.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicTopology Abelian
open scoped Simplicial

namespace TauCeti

universe t v w

variable {𝒟 : Type w} [Category.{v} 𝒟] {J : GrothendieckTopology 𝒟ᵒᵖ}

/-- The sheaf `G` has the sections `F`, up to the universe. -/
structure SectionsIso (F : 𝒟 ⥤ AddCommGrpCat.{t}) (G : Sheaf J AddCommGrpCat.{max w v}) where
  /-- The isomorphism on sections. -/
  equiv (X : 𝒟) : F.obj X ≃+ G.obj.obj (op (op X))
  map_equiv {X Y : 𝒟} (f : X ⟶ Y) (x : F.obj X) : G.obj.map f.op.op (equiv X x) = equiv Y (F.map f x)

namespace SectionsIso

variable {F : 𝒟 ⥤ AddCommGrpCat.{t}} {G : Sheaf J AddCommGrpCat.{max w v}} (M : SectionsIso F G)
  {S : 𝒟} {r : ∀ ⦃Z : 𝒟⦄, (S ⟶ Z) → (S ⟶ Z) → Prop} {T : CechNerve S r}

/-- The maps from the free sheaf on `X` are the sections over `X`. -/
noncomputable def homEquiv (X : 𝒟) : ((CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).obj (op X) ⟶ G) ≃+ F.obj X :=
  (CategoryTheory.uliftFreeYonedaSheafSectionsEquiv J (op X) G).trans (M.equiv X).symm

theorem homEquiv_map_comp {X Y : 𝒟} (f : X ⟶ Y) (g : (CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).obj (op X) ⟶ G) :
    M.homEquiv Y ((CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).map f.op ≫ g) = F.map f (M.homEquiv X g) := by
  rw [homEquiv, AddEquiv.trans_apply, CategoryTheory.uliftFreeYonedaSheafSectionsEquiv_naturality_left, AddEquiv.symm_apply_eq, ← M.map_equiv,
    homEquiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

/-- The maps from the terms of the free complex are the terms of the Čech complex. -/
noncomputable def nerveEquiv (T : CechNerve S r) (n : ℕ) : ((T.freeComplex J).X n ⟶ G) ≃+ F.obj (T.obj n) := M.homEquiv (T.obj n)

/-- The differential of the free complex gives that of the Čech complex. -/
theorem nerveEquiv_d_comp {n : ℕ} (g : (T.freeComplex J).X n ⟶ G) :
    M.nerveEquiv T (n + 1) ((T.freeComplex J).d (n + 1) n ≫ g) = T.d F n (M.nerveEquiv T n g) := by
  have h : (T.freeComplex J).d (n + 1) n ≫ g =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ((CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).map (T.δ i).op ≫ g :) := by
    rw [show (T.freeComplex J).d (n + 1) n = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).map (T.δ i).op from AlternatingFaceMapComplex.obj_d_eq _ _]
    refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ Preadditive.zsmul_comp _ _ _)
  rw [h, CechNerve.d_apply]
  refine (map_sum (M.homEquiv (T.obj (n + 1))) _ _).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (map_zsmul _ _ _).trans (congrArg _ (M.homEquiv_map_comp (T.δ i) g))

/-- The cocycles of the free complex are those of the Čech complex. -/
noncomputable def cocyclesEquiv (n : ℕ) : ChainComplex.cocycles (T.freeComplex J) G n ≃+ (T.d F n).ker where
  toFun f := ⟨M.nerveEquiv T n f.1, by
    rw [AddMonoidHom.mem_ker, ← nerveEquiv_d_comp, ChainComplex.mem_cocycles.mp f.2, map_zero]⟩
  invFun x := ⟨(M.nerveEquiv T n).symm x.1, by
    refine ChainComplex.mem_cocycles.mpr ((M.nerveEquiv T (n + 1)).injective ?_)
    rw [nerveEquiv_d_comp, AddEquiv.apply_symm_apply, map_zero]
    exact x.2⟩
  left_inv f := Subtype.ext ((M.nerveEquiv T n).symm_apply_apply f.1)
  right_inv x := Subtype.ext ((M.nerveEquiv T _).apply_symm_apply x.1)
  map_add' f g := Subtype.ext ((M.nerveEquiv T _).map_add f.1 g.1)

variable (E : CechNerve.Augmentation J T)

/-- **The class of a cocycle** in `Extⁿ(ℤ[V], G)`. -/
noncomputable def cechClass (n : ℕ) : (T.d F n).ker →+ Ext.{max w v} E.freeSheaf G n where
  toFun x := (Ext.mk₀ E.opcyclesIso.inv).comp (ChainComplex.cocycleClass E.exactAt_freeComplex n ((M.cocyclesEquiv n).symm x)) (zero_add n)
  map_zero' := by rw [map_zero, map_zero, Ext.comp_zero]
  map_add' x y := by rw [map_add, map_add, Ext.comp_add]

/-- **The elements that vanish on `S ^ (0)` are the classes.** -/
theorem exists_cechClass_eq_iff {n : ℕ} (hG : ∀ a b, b < n →
      Subsingleton (Ext.{max w v} ((CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).obj (op (T.obj a))) G (b + 1)))
    {x : Ext.{max w v} E.freeSheaf G (n + 1)} :
    (∃ f, M.cechClass E (n + 1) f = x) ↔ (Ext.mk₀ E.ε).comp x (zero_add _) = 0 := by
  have h1 (y : Ext.{max w v} ((T.freeComplex J).opcycles 0) G (n + 1)) :
      (Ext.mk₀ E.opcyclesIso.inv).comp y (zero_add _) = x ↔ y = (Ext.mk₀ E.opcyclesIso.hom).comp x (zero_add _) := by
    constructor
    · rintro rfl
      rw [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]
    · rintro rfl
      rw [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]
  rw [← ChainComplex.p_opcyclesIso_hom E.exact_ε, ← Ext.mk₀_comp_mk₀_assoc]
  refine Iff.trans ?_ (ChainComplex.exists_cocycleClass_eq_iff E.exactAt_freeComplex hG)
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, (h1 _).mp hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨M.cocyclesEquiv _ f, (h1 _).mpr (by rw [AddEquiv.symm_apply_apply]; exact hf)⟩

theorem opcyclesIso_inv_comp_eq_zero_iff {n : ℕ} {y : Ext.{max w v} ((T.freeComplex J).opcycles 0) G n} :
    (Ext.mk₀ E.opcyclesIso.inv).comp y (zero_add n) = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Ext.comp_zero]⟩
  have h2 := congrArg (fun z ↦ (Ext.mk₀ E.opcyclesIso.hom).comp z (zero_add n)) h
  simpa only [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp, Ext.comp_zero] using h2

/-- **The class is zero if and only if the cocycle is a differential.** -/
theorem cechClass_eq_zero_iff {n : ℕ} (hG : ∀ a b, b < n →
      Subsingleton (Ext.{max w v} ((CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).obj (op (T.obj a))) G (b + 1)))
    {x : (T.d F (n + 1)).ker} : M.cechClass E (n + 1) x = 0 ↔ ∃ y, T.d F n y = x.1 := by
  refine (opcyclesIso_inv_comp_eq_zero_iff E).trans ((ChainComplex.cocycleClass_eq_zero_iff E.exactAt_freeComplex hG).trans ?_)
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨M.nerveEquiv T n g, ?_⟩
    rw [← nerveEquiv_d_comp, hg]
    exact (M.nerveEquiv T _).apply_symm_apply x.1
  · rintro ⟨y, hy⟩
    refine ⟨(M.nerveEquiv T n).symm y, (M.nerveEquiv T (n + 1)).injective ?_⟩
    rw [nerveEquiv_d_comp, AddEquiv.apply_symm_apply, hy]
    exact ((M.nerveEquiv T _).apply_symm_apply x.1).symm

/-- In degree `0` the class is an isomorphism. -/
theorem cechClass_zero_bijective : Function.Bijective (M.cechClass E 0) := by
  have h := (ChainComplex.cocycleClass_zero_bijective (F := G) E.exactAt_freeComplex).comp (M.cocyclesEquiv 0).symm.bijective
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun x ↦ ?_⟩
  · exact h.1 (((opcyclesIso_inv_comp_eq_zero_iff E).mp hx).trans (by rw [Function.comp_apply, map_zero, map_zero]))
  · obtain ⟨y, hy⟩ := h.2 ((Ext.mk₀ E.opcyclesIso.hom).comp x (zero_add _))
    refine ⟨y, (congrArg (fun z ↦ (Ext.mk₀ E.opcyclesIso.inv).comp z (zero_add _)) hy).trans ?_⟩
    rw [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]

/-- The class is natural in the sheaf. -/
theorem cechClass_naturality {F' : 𝒟 ⥤ AddCommGrpCat.{t}} {G' : Sheaf J AddCommGrpCat.{max w v}} (M' : SectionsIso F' G') (φ : F ⟶ F')
    (ψ : G ⟶ G') (h : ∀ X x, ψ.hom.app (op (op X)) (M.equiv X x) = M'.equiv X (φ.app X x)) {n : ℕ} (x : (T.d F n).ker) :
    (M.cechClass E n x).comp (Ext.mk₀ ψ) (add_zero n) =
      M'.cechClass E n ⟨φ.app _ x.1, by rw [AddMonoidHom.mem_ker, CechNerve.d_naturality, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩ := by
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add n)).trans ?_
  rw [← ChainComplex.cocycleClass_map]
  refine congrArg (fun z ↦ (Ext.mk₀ E.opcyclesIso.inv).comp (ChainComplex.cocycleClass E.exactAt_freeComplex n z) (zero_add n)) ?_
  refine (AddEquiv.eq_symm_apply _).mpr (Subtype.ext ?_)
  change M'.nerveEquiv T n ((M.nerveEquiv T n).symm x.1 ≫ ψ) = φ.app _ x.1
  change (M'.equiv _).symm (CategoryTheory.uliftFreeYonedaSheafSectionsEquiv J _ _ ((CategoryTheory.uliftFreeYonedaSheafSectionsEquiv J _ _).symm
    (M.equiv _ x.1) ≫ ψ)) = _
  rw [CategoryTheory.uliftFreeYonedaSheafSectionsEquiv_naturality_right, AddEquiv.symm_apply_eq, ← h,
    AddEquiv.apply_symm_apply]

end SectionsIso

end TauCeti
