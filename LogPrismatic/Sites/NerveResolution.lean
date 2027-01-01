/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Sites.CechNerve
public import LogPrismatic.Sites.LeftResolution
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.Detection
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Resolutions by the free sheaves on a Čech nerve

Let `S ^ (n)` be the coproducts of `n + 1` copies of an object `S`, or the pushouts of `n + 1` copies of `Y` over `X`, and let `ℤ[T]` be the free
abelian sheaf on the object `T`. We show that `… ⟶ ℤ[S ^ (1)] ⟶ ℤ[S ^ (0)]` is exact in positive degrees, and that it resolves the free abelian
sheaf on a presheaf of sets `V`, if `S ⟶ V` is locally surjective and two maps from `S` have the same image in `V` if and only if they are
related. This is step 1 of `proofs.md`, 10.3, and the first step of 10.5.

The topology lives on the opposite of the category `𝒟` in which the arrows go in the direction of the rings.

## Main definitions

* `CechNerve.freeComplex`: the chain complex of the free abelian sheaves.
* `CechNerve.Augmentation`: a presheaf of sets `V` as above.

## Main results

* `CechNerve.Augmentation.exactAt_freeComplex`, `CechNerve.Augmentation.exact_ε`, `CechNerve.Augmentation.epi_ε`: exactness.

## Tau Ceti

The presheaves are those of `CategoryTheory.Witnessed` in Tau Ceti, which proves the exactness before sheafification.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial

namespace TauCeti

universe v w

variable {𝒟 : Type w} [Category.{v} 𝒟] (J : GrothendieckTopology 𝒟ᵒᵖ)

namespace CechNerve

variable {S : 𝒟} {r : ∀ ⦃Z : 𝒟⦄, (S ⟶ Z) → (S ⟶ Z) → Prop} (T : CechNerve S r)

/-- The chain complex `… ⟶ ℤ[S ^ (1)] ⟶ ℤ[S ^ (0)]` of abelian sheaves. -/
noncomputable def freeComplex : ChainComplex (Sheaf J AddCommGrpCat.{max w v}) ℕ :=
  (alternatingFaceMapComplex _).obj (Functor.op T.cosimplicial ⋙ CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J)

theorem freeComplex_X (n : ℕ) : (T.freeComplex J).X n = (CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).obj (op (T.obj n)) := rfl

/-- A presheaf of sets `V` with a locally surjective map from the presheaf of `S`, for which two maps from `S` have the same image if and only if
they are related by `r`. -/
structure Augmentation (_T : CechNerve S r) where
  /-- The presheaf. -/
  V : 𝒟ᵒᵖᵒᵖ ⥤ Type (max w v)
  /-- The map from the presheaf of `S`. -/
  q : uliftYoneda.{w}.obj (op S) ⟶ V
  rel_iff : ∀ ⦃Z : 𝒟⦄ (a b : S ⟶ Z), r a b ↔ q.app (op (op Z)) ⟨a.op⟩ = q.app (op (op Z)) ⟨b.op⟩
  isLocallySurjective : Presheaf.IsLocallySurjective J q

namespace Augmentation

variable {J T} (E : Augmentation J T)

private theorem q_comp {Z Z' : 𝒟} (a : S ⟶ Z) (c : Z ⟶ Z') :
    E.q.app (op (op Z')) ⟨(a ≫ c).op⟩ = E.V.map c.op.op (E.q.app (op (op Z)) ⟨a.op⟩) :=
  NatTrans.naturality_apply E.q c.op.op (⟨a.op⟩ : (uliftYoneda.{w}.obj (op S)).obj (op (op Z)))

private theorem q_ι_comp {n : ℕ} {Z : 𝒟} (b : T.obj n ⟶ Z) (i j : Fin (n + 1)) :
    E.q.app (op (op Z)) ⟨(T.ι n i ≫ b).op⟩ = E.q.app (op (op Z)) ⟨(T.ι n j ≫ b).op⟩ := by
  rw [q_comp, q_comp, (E.rel_iff _ _).mp (T.rel n i j)]

/-- The maps from `S ^ (n)` are the families of `n + 1` maps from `S` with the same image in `V`. -/
private noncomputable def equiv (n : ℕ) (A : 𝒟ᵒᵖᵒᵖ) :
    (uliftYoneda.{w}.obj (op (T.obj n))).obj A ≃ (Witnessed.functor (Subfunctor.graph E.q) (n + 1)).obj A where
  toFun b := ⟨(E.q.app A ⟨(T.ι n 0 ≫ b.down.unop).op⟩, fun i ↦ ⟨(T.ι n i ≫ b.down.unop).op⟩), fun i ↦
    (Subfunctor.mem_graph_obj _ _).mpr (E.q_ι_comp _ _ _)⟩
  invFun t := ⟨(T.desc (fun i ↦ (t.1.2 i).down.unop) fun i j ↦ (E.rel_iff _ _).mpr
    (((Subfunctor.mem_graph_obj _ _).mp (t.2 i)).trans ((Subfunctor.mem_graph_obj _ _).mp (t.2 j)).symm)).op⟩
  left_inv b := congrArg (fun c ↦ ULift.up (Quiver.Hom.op c)) (T.hom_ext (fun i j ↦ by
    rw [ι_desc, ι_desc]; exact (E.rel_iff _ _).mpr (E.q_ι_comp _ _ _)) fun i ↦ T.ι_desc _ _ i)
  right_inv t := by
    have h (i : Fin (n + 1)) : (⟨(T.ι n i ≫ T.desc (fun i ↦ (t.1.2 i).down.unop) fun i j ↦ (E.rel_iff _ _).mpr
        (((Subfunctor.mem_graph_obj _ _).mp (t.2 i)).trans ((Subfunctor.mem_graph_obj _ _).mp (t.2 j)).symm)).op⟩ :
          (uliftYoneda.{w}.obj (op S)).obj A) = t.1.2 i := congrArg (fun c ↦ ULift.up (Quiver.Hom.op c)) (T.ι_desc _ _ i)
    exact Subtype.ext (Prod.ext ((congrArg (E.q.app A) (h 0)).trans ((Subfunctor.mem_graph_obj _ _).mp (t.2 0))) (funext h))

/-- The simplicial presheaf of the `S ^ (n)`. -/
private noncomputable def simplicialIso :
    Functor.op T.cosimplicial ⋙ uliftYoneda.{w} ≅ (Witnessed.augmented (Subfunctor.graph E.q)).left :=
  NatIso.ofComponents (fun k ↦ NatIso.ofComponents (fun A ↦ (E.equiv k.unop.len A).toIso) fun {A B} c ↦ by
      ext b
      have h (i : Fin (k.unop.len + 1)) : (T.ι _ i ≫ b.down.unop ≫ c.unop.unop).op = ((T.ι _ i ≫ b.down.unop) ≫ c.unop.unop).op :=
        congrArg Quiver.Hom.op (Category.assoc _ _ _).symm
      exact Subtype.ext (Prod.ext ((congrArg (fun a ↦ E.q.app B ⟨a⟩) (h 0)).trans (E.q_comp _ c.unop.unop)) (funext fun i ↦ congrArg ULift.up (h i))))
    fun {k l} θ ↦ by
      ext A b
      have h (i : Fin (l.unop.len + 1)) : (T.ι _ i ≫ T.map θ.unop.toOrderHom ≫ b.down.unop).op = (T.ι _ (θ.unop.toOrderHom i) ≫ b.down.unop).op :=
        congrArg Quiver.Hom.op (T.ι_map_assoc _ _ _)
      exact Subtype.ext (Prod.ext ((congrArg (fun a ↦ E.q.app A ⟨a⟩) (h 0)).trans 
        ((E.q_ι_comp b.down.unop _ 0).trans (Witnessed.reindex_app_fst _ θ.unop.toOrderHom A (E.equiv _ A b)).symm))
        (funext fun i ↦ (congrArg ULift.up (h i)).trans (Witnessed.reindex_app_snd _ θ.unop.toOrderHom A (E.equiv _ A b) i).symm))

/-- The functor from presheaves of sets to abelian sheaves. -/
private noncomputable abbrev free (J : GrothendieckTopology 𝒟ᵒᵖ) : (𝒟ᵒᵖᵒᵖ ⥤ Type (max w v)) ⥤ Sheaf J AddCommGrpCat.{max w v} :=
  (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf J AddCommGrpCat.{max w v}

/-- The complex before sheafification, as in Tau Ceti. -/
private noncomputable abbrev presheafComplex : ChainComplex (𝒟ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{max w v}) ℕ :=
  AlternatingFaceMapComplex.obj (Witnessed.augmentedFree (Subfunctor.graph E.q)).left

private noncomputable def complexIso :
    ((presheafToSheaf J AddCommGrpCat.{max w v}).mapHomologicalComplex _).obj E.presheafComplex ≅ T.freeComplex J :=
  (alternatingFaceMapComplexCompMapHomologicalComplexIso (presheafToSheaf J AddCommGrpCat.{max w v})).app _ ≪≫
    (alternatingFaceMapComplex _).mapIso (Functor.isoWhiskerRight E.simplicialIso.symm (free J))

private theorem exact_boundary (m : ℕ) : (ShortComplex.mk _ _ (Witnessed.boundary_comp_boundary (Subfunctor.graph E.q) m)).Exact := by
  rw [ShortComplex.exact_iff_mono_cokernel_desc]
  have h : cokernel.desc _ _ (Witnessed.boundary_comp_boundary (Subfunctor.graph E.q) m) = Witnessed.boundaryFromCoker _ m :=
    coequalizer.hom_ext ((cokernel.π_desc _ _ _).trans (Witnessed.cokernel_π_boundaryFromCoker _ m).symm)
  exact h ▸ Witnessed.mono_boundaryFromCoker m

include E in
/-- **The complex is exact in positive degrees.** -/
theorem exactAt_freeComplex (n : ℕ) : (T.freeComplex J).ExactAt (n + 1) := by
  refine HomologicalComplex.ExactAt.of_iso ?_ E.complexIso
  have h := (E.exact_boundary (n + 1)).map (presheafToSheaf J AddCommGrpCat.{max w v})
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  refine (ShortComplex.exact_iff_of_iso ?_).mp h
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (Category.id_comp _).trans ((congrArg (presheafToSheaf J AddCommGrpCat.{max w v}).map
      (Witnessed.boundary_succ_eq_alternatingFaceMapComplex_d _ _)).symm.trans (Category.comp_id _).symm)
  · exact (Category.id_comp _).trans ((congrArg (presheafToSheaf J AddCommGrpCat.{max w v}).map
      (Witnessed.boundary_succ_eq_alternatingFaceMapComplex_d _ _)).symm.trans (Category.comp_id _).symm)

/-- The free abelian sheaf on `V`. -/
noncomputable def freeSheaf : Sheaf J AddCommGrpCat.{max w v} := (presheafToSheaf J AddCommGrpCat.{max w v}).obj (E.V ⋙ AddCommGrpCat.free)

/-- The augmentation `ℤ[S ^ (0)] ⟶ ℤ[V]`. -/
noncomputable def ε : (T.freeComplex J).X 0 ⟶ E.freeSheaf :=
  (CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).map (T.ι 0 0).op ≫
    (presheafToSheaf J AddCommGrpCat.{max w v}).map (Functor.whiskerRight E.q AddCommGrpCat.free)

private theorem simplicialIso_hom_zero : E.simplicialIso.hom.app (op ⦋0⦌) ≫ Witnessed.reindex _ Fin.elim0 ≫ (Witnessed.functorZeroIso _).hom =
    uliftYoneda.{w}.map (T.ι 0 0).op ≫ E.q := by
  ext A b
  exact (Witnessed.functorZeroIso_hom_app _ A _).trans (Witnessed.reindex_app_fst _ _ A _)

private theorem complexIso_hom_ε : (E.complexIso.hom.f 0 ≫ E.ε : _ ⟶ E.freeSheaf) =
    (presheafToSheaf J AddCommGrpCat.{max w v}).map (Witnessed.boundary (Subfunctor.graph E.q) 0) ≫
      (free J).map (Witnessed.functorZeroIso _).hom := by
  have h1 : E.ε = (free J).map (uliftYoneda.{w}.map (T.ι 0 0).op ≫ E.q) := ((free J).map_comp _ _).symm
  have h2 : E.complexIso.hom.f 0 = (free J).map (E.simplicialIso.inv.app (op ⦋0⦌)) := Category.id_comp _
  rw [h1, ← simplicialIso_hom_zero, h2, Witnessed.boundary_zero]
  refine ((free J).map_comp _ _).symm.trans ?_
  rw [← Category.assoc, ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app, Category.id_comp]
  exact (free J).map_comp _ _

theorem d_ε : (T.freeComplex J).d 1 0 ≫ E.ε = 0 := by
  rw [← cancel_epi (E.complexIso.hom.f 1), E.complexIso.hom.comm_assoc, complexIso_hom_ε, comp_zero]
  have h : (((presheafToSheaf J AddCommGrpCat.{max w v}).mapHomologicalComplex _).obj E.presheafComplex).d 1 0 =
    (presheafToSheaf J AddCommGrpCat.{max w v}).map (Witnessed.boundary (Subfunctor.graph E.q) 1) := by
      rw [Witnessed.boundary_succ_eq_alternatingFaceMapComplex_d]; rfl
  rw [h]
  have h2 := congrArg (presheafToSheaf J AddCommGrpCat.{max w v}).map (Witnessed.boundary_comp_boundary (Subfunctor.graph E.q) 0)
  rw [Functor.map_comp, Functor.map_zero] at h2
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans zero_comp)

/-- **The sequence `ℤ[S ^ (1)] ⟶ ℤ[S ^ (0)] ⟶ ℤ[V]` is exact.** -/
theorem exact_ε : (ShortComplex.mk _ _ E.d_ε).Exact := by
  have h := (E.exact_boundary 0).map (presheafToSheaf J AddCommGrpCat.{max w v})
  refine (ShortComplex.exact_iff_of_iso ?_).mp h
  refine ShortComplex.isoMk ((HomologicalComplex.Hom.isoApp E.complexIso 1)) ((HomologicalComplex.Hom.isoApp E.complexIso 0))
    ((free J).mapIso (Witnessed.functorZeroIso _)) ?_ ?_
  · refine (E.complexIso.hom.comm 1 0).trans (congrArg (· ≫ E.complexIso.hom.f 0) ?_)
    change _ = (presheafToSheaf J AddCommGrpCat.{max w v}).map (Witnessed.boundary (Subfunctor.graph E.q) 1)
    rw [Witnessed.boundary_succ_eq_alternatingFaceMapComplex_d]
    rfl
  · exact E.complexIso_hom_ε

/-- The augmentation is an epimorphism. -/
instance epi_ε : Epi E.ε := by
  have h1 : Presheaf.IsLocallySurjective J (Functor.whiskerRight E.q AddCommGrpCat.free) := ⟨fun {U} x ↦ by
    induction x using FreeAddCommGroup.induction_on with
    | zero => exact J.superset_covering (fun V f _ ↦ ⟨0, by rw [map_zero]; exact (map_zero _).symm⟩) (J.top_mem _)
    | of x =>
      refine J.superset_covering (fun V f hf ↦ ?_) (E.isLocallySurjective.imageSieve_mem x)
      obtain ⟨t, ht⟩ := hf
      exact ⟨FreeAddCommGroup.of t, (FreeAddCommGroup.map_of_apply t).trans
        ((congrArg FreeAddCommGroup.of ht).trans (FreeAddCommGroup.map_of_apply x).symm)⟩
    | neg x h =>
      refine J.superset_covering (fun V f hf ↦ ?_) h
      obtain ⟨t, ht⟩ := hf
      exact ⟨-t, by rw [map_neg, ht]; exact (map_neg _ _).symm⟩
    | add x y hx hy =>
      refine J.superset_covering (fun V f hf ↦ ?_) (J.intersection_covering hx hy)
      obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := hf
      exact ⟨t + t', by rw [map_add, ht, ht']; exact (map_add _ _ _).symm⟩⟩
  have h2 : Epi ((presheafToSheaf J AddCommGrpCat.{max w v}).map (Functor.whiskerRight E.q AddCommGrpCat.free)) := by
    rw [← Sheaf.isLocallySurjective_iff_epi', Presheaf.isLocallySurjective_presheafToSheaf_map_iff]
    exact h1
  have h0 (i : Fin (0 + 1)) : i = 0 := Fin.fin_one_eq_zero i
  have h3 : IsIso (T.ι 0 0) := ⟨T.desc (fun _ ↦ 𝟙 S) (fun _ _ ↦ (E.rel_iff _ _).mpr rfl), T.ι_desc _ _ _, T.hom_ext
    (fun i j ↦ by rw [h0 i, h0 j]; exact (E.rel_iff _ _).mpr rfl) fun i ↦ by
      rw [h0 i, T.ι_desc_assoc, Category.id_comp, Category.comp_id]⟩
  have h4 {X Y : 𝒟ᵒᵖ} (g : X ⟶ Y) (hg : IsIso g) : Epi ((CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).map g) := by
    have := Functor.map_isIso (CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J) g
    exact IsIso.epi_of_iso _
  have h5 := h4 (T.ι 0 0).op (isIso_op _)
  exact epi_comp' h5 h2

/-- The cokernel of `ℤ[S ^ (1)] ⟶ ℤ[S ^ (0)]` is `ℤ[V]`. -/
noncomputable def opcyclesIso : (T.freeComplex J).opcycles 0 ≅ E.freeSheaf := ChainComplex.opcyclesIso E.exact_ε

end Augmentation

end CechNerve

end TauCeti
