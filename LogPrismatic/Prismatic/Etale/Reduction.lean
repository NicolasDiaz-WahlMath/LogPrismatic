/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.CompleteRing
public import LogPrismatic.Prismatic.Etale.Basic
public import LogPrismatic.Etale.Geometry
public import LogPrismatic.Log.Reduction
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# Étale prisms and étale algebras

Let `X = (A, I)` be a bounded prism and `K = (p) + I`. The functor `B ↦ B / K B` is an equivalence from the category `E(X)` of étale
prisms over `X` to the category of étale `A / K`-algebras (`proofs.md`, 8.1 (c)). So bounded prisms form a category with étale sites
in the sense of `LogPrismatic.Etale.Geometry`.

## Main definitions

* `EtalePrism.reduction X`: the functor to étale `A / K`-algebras.

## Main results

* `EtalePrism.isEquivalence_reduction`: it is an equivalence.
* The instance `EtaleGeometry (BoundedPrismCat p)`.

## Tau Ceti

[PrismaticCohomologyPartI], §0.28. Tau Ceti has complete lifts of étale algebras (`EtaleDeformation.completion`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat

variable {p : ℕ} [Fact p.Prime]

namespace BoundedPrismCat

variable (p) in
/-- The functor `(A, I) ↦ A / K`, where `K = (p) + I`. -/
def reductionRing : BoundedPrismCat.{u} p ⥤ CommRingCat.{u} where
  obj X := .of (X.obj ⧸ X.prism.adicIdeal)
  map {_ Y} f := CommRingCat.ofHom (Ideal.quotientMap Y.prism.adicIdeal (toHom f).toRingHom
    (Ideal.map_le_iff_le_comap.mp (toHom f).map_adicIdeal.le))
  map_id X := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦
    congrArg (Ideal.Quotient.mk _) (hom_id (𝒪 := ring p) X a)))
  map_comp f g := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦
    congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun (hom_comp (𝒪 := ring p) f g) a).symm))

variable {X Y : BoundedPrismCat.{u} p}

/-- The quotient map. -/
def mkReduction (X : BoundedPrismCat.{u} p) : X.obj →+* (reductionRing p).obj X := Ideal.Quotient.mk X.prism.adicIdeal

theorem mkReduction_surjective (X : BoundedPrismCat.{u} p) : Function.Surjective (mkReduction X) := Ideal.Quotient.mk_surjective

@[simp]
theorem reductionRing_map_mk (f : X ⟶ Y) (x : X.obj) :
    ((reductionRing p).map f).hom (mkReduction X x) = mkReduction Y ((toHom f).toRingHom x) := rfl

theorem etale_reductionRing_map {f : X ⟶ Y} (hf : isEtale p f) : ((reductionRing p).map f).hom.Etale :=
  RingHom.Etale.quotientMap_of_eq (pow_one X.prism.adicIdeal) (pow_one Y.prism.adicIdeal)
    (Ideal.map_le_iff_le_comap.mp (toHom f).map_adicIdeal.le) (((isEtale_iff f).mp hf).2 1
    ((adicIdeal p).pow_le_comap f le_rfl))

/-- The map `A / I → A / K`, where `K = (p) + I`. -/
def quotientToReduction (X : BoundedPrismCat.{u} p) : (quotientRing p).obj X →+* (reductionRing p).obj X :=
  Ideal.Quotient.factor (le_sup_right : X.prism.ideal ≤ X.prism.adicIdeal)

theorem quotientToReduction_surjective (X : BoundedPrismCat.{u} p) : Function.Surjective (quotientToReduction X) :=
  Ideal.Quotient.factor_surjective le_sup_right

theorem ker_quotientToReduction (X : BoundedPrismCat.{u} p) :
    RingHom.ker (quotientToReduction X) = Ideal.span {(p : (quotientRing p).obj X)} := by
  refine (Ideal.Quotient.factor_ker _).trans ?_
  rw [Prism.adicIdeal, Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq]
  exact CompleteRing.map_span_natCast _ p

theorem quotientToReduction_map {X Y : BoundedPrismCat.{u} p} (f : X ⟶ Y) (x : (quotientRing p).obj X) :
    quotientToReduction Y (((quotientRing p).map f).hom x) = ((reductionRing p).map f).hom (quotientToReduction X x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem isUnit_of_isUnit_quotientToReduction {X : BoundedPrismCat.{u} p} {x : (quotientRing p).obj X}
    (h : IsUnit (quotientToReduction X x)) : IsUnit x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hK : X.prism.adicIdeal ≤ Ring.jacobson X.obj :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr X.prism.natCast_mem_jacobson) X.prism.ideal_le_jacobson
  exact (isUnit_of_isUnit_mk hK h).map (Ideal.Quotient.mk X.prism.ideal)

/-- A family of flat maps is covering if and only if no proper ideal of the reduction generates the unit ideal in all members. -/
theorem isCover_lift_iff_reductionRing {ι : Type} [Finite ι] {B : BoundedPrismCat.{u} p} {C : ι → BoundedPrismCat.{u} p} (f : ∀ i, B ⟶ C i)
    (hf : ∀ i, isFlat p (f i)) :
    isCover p (lift fun i ↦ f i) ↔ ∀ J : Ideal ((reductionRing p).obj B),
      (∀ i, J.map ((reductionRing p).map (f i)).hom = ⊤) → J = ⊤ := by
  have key (i : ι) (J : Ideal B.obj) : (J.map (mkReduction _)).map ((reductionRing p).map (f i)).hom =
      (J.map (toHom (f i)).toRingHom).map (mkReduction _) :=
    (Ideal.map_map (mkReduction _) _).trans (Ideal.map_map (I := J) (toHom (f i)).toRingHom (mkReduction _)).symm
  have key' (Y : BoundedPrismCat.{u} p) {J : Ideal Y.obj} (hJ : Y.prism.adicIdeal ≤ J) (h : J.map (mkReduction Y) = ⊤) : J = ⊤ :=
    (Ideal.comap_map_mk hJ).symm.trans ((congrArg (Ideal.comap (mkReduction Y)) h).trans Ideal.comap_top)
  rw [isCover_lift_iff]
  refine ⟨fun h J hJ ↦ ?_, fun h ↦ ⟨fun i ↦ hf i, fun J hJ hJ' ↦ key' _ hJ (h _ fun i ↦ ?_)⟩⟩
  · have h1 : (J.comap (mkReduction _)).map (mkReduction B) = J := Ideal.map_comap_of_surjective _ (mkReduction_surjective _) J
    have h2 : B.prism.adicIdeal ≤ J.comap (mkReduction _) := fun x hx ↦ by
      change mkReduction _ x ∈ J
      rw [show mkReduction _ x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact J.zero_mem
    rw [← h1, h.2 _ h2 fun i ↦ key' _ ((toHom (f i)).map_adicIdeal.ge.trans (Ideal.map_mono h2))
      ((key i _).symm.trans ((congrArg _ h1).trans (hJ i))), Ideal.map_top]
  · rw [key, hJ', Ideal.map_top]

end BoundedPrismCat

namespace EtalePrism

variable (X : BoundedPrismCat.{u} p)

/-- **Reduction modulo `K`**: the functor `B ↦ B / K B` from `E(A, I)` to étale `A / K`-algebras. -/
def reduction : EtalePrism X ⥤ ObjectProperty.FullSubcategory (C := Under ((reductionRing p).obj X)) fun E ↦ E.hom.hom.Etale :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Under.post (X := X) (reductionRing p)) fun B ↦ etale_reductionRing_map B.property

variable {X}

/-- Maps of étale prisms are determined by their reductions, which can be prescribed (`proofs.md`, 8.1 (b)). -/
theorem existsUnique_map_eq {B C : EtalePrism X} (g₀ : (reductionRing p).obj ((toPrism X).obj B) ⟶ (reductionRing p).obj ((toPrism X).obj C))
    (h : (reductionRing p).map B.str ≫ g₀ = (reductionRing p).map C.str) :
    ∃! g : B ⟶ C, (reductionRing p).map ((toPrism X).map g) = g₀ := by
  obtain ⟨g, ⟨hg, hg'⟩, hu⟩ := existsUnique_hom_of_isEtale B.isEtale_str C.str g₀.hom fun x ↦
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) (mkReduction X x)
  refine ⟨homMk g hg, CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext hg')), fun k hk ↦ hom_ext ?_⟩
  exact hu _ ⟨str_map k, fun y ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom hk) (mkReduction _ y)⟩

instance : (reduction X).Faithful := ⟨fun {B C f g} h ↦ by
  have h1 : (reductionRing p).map ((toPrism X).map f) = (reductionRing p).map ((toPrism X).map g) :=
    congrArg (fun k : (reduction X).obj B ⟶ (reduction X).obj C ↦ k.hom.right) h
  exact (existsUnique_map_eq ((reductionRing p).map ((toPrism X).map g))
    (by rw [← Functor.map_comp, str_map])).unique h1 rfl⟩

instance : (reduction X).Full := ⟨fun {B C} k ↦ by
  obtain ⟨g, hg, -⟩ := existsUnique_map_eq (B := B) (C := C) k.hom.right (Under.w k.hom)
  exact ⟨g, ObjectProperty.hom_ext _ (Under.UnderMorphism.ext hg)⟩⟩

instance : (reduction X).EssSurj := ⟨fun E ↦ by
  let : Algebra (X.obj ⧸ X.prism.adicIdeal) E.obj.right :=
    RingHom.toAlgebra (show (X.obj ⧸ X.prism.adicIdeal) →+* E.obj.right from E.obj.hom.hom)
  have : Algebra.Etale (X.obj ⧸ X.prism.adicIdeal) E.obj.right := E.property
  obtain ⟨Y, f, hf, e, he⟩ := exists_isEtale X E.obj.right
  refine ⟨mk f hf, ⟨ObjectProperty.isoMk _ (Under.isoMk e.toCommRingCatIso ?_)⟩⟩
  exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext he))⟩

variable (X) in
/-- **The category `E(A, I)` is equivalent to the category of étale `A / K`-algebras** (`proofs.md`, 8.1 (c)). -/
instance isEquivalence_reduction : (reduction X).IsEquivalence where

/-- Étale prisms with isomorphic reductions are isomorphic. -/
theorem nonempty_iso {B C : EtalePrism X} (e : (reductionRing p).obj ((toPrism X).obj B) ≃+*
    (reductionRing p).obj ((toPrism X).obj C))
    (h : ∀ x, e (((reductionRing p).map B.str).hom x) = ((reductionRing p).map C.str).hom x) : Nonempty (B ≅ C) :=
  ⟨(reduction X).preimageIso (ObjectProperty.isoMk _ (Under.isoMk e.toCommRingCatIso (CommRingCat.hom_ext (RingHom.ext h))))⟩

/-- A family of maps of étale prisms is covering if and only if no proper ideal of the reduction generates the unit ideal in all members. -/
theorem isCover_lift_iff_reductionRing {ι : Type} [Finite ι] {B : EtalePrism X} {C : ι → EtalePrism X} (f : ∀ i, B ⟶ C i) :
    isCover p (lift fun i ↦ (toPrism X).map (f i)) ↔ ∀ J : Ideal ((reductionRing p).obj ((toPrism X).obj B)),
      (∀ i, J.map ((reductionRing p).map ((toPrism X).map (f i))).hom = ⊤) → J = ⊤ :=
  BoundedPrismCat.isCover_lift_iff_reductionRing _ fun i ↦ isFlat_map (f i)

end EtalePrism

/-- **The étale sites of bounded prisms** (`proofs.md`, 8.1 and 8.2). -/
instance : EtaleGeometry (BoundedPrismCat.{u} p) where
  red := reductionRing p
  isEt := isEtale p
  Et := EtalePrism
  incl := EtalePrism.toPrism
  ofBase B := B.str
  ofBase_map := EtalePrism.str_map
  homMk := EtalePrism.homMk
  map_homMk _ _ := rfl
  hom_ext := EtalePrism.hom_ext
  self := EtalePrism.self
  retr X := 𝟙 X
  ofBase_retr X := Category.comp_id (𝟙 X)
  retr_ofBase X := Category.comp_id (𝟙 X)
  isEt_ofBase := EtalePrism.isEtale_str
  exists_over f hf := ⟨.mk f hf, Iso.refl _, Category.comp_id f⟩
  isEt_of_isIso f _ := isEtale_of_isIso f
  isEt_comp hf hg := (isEtale p).comp_mem _ _ hf hg
  isEt_of_postcomp := isEtale_of_postcomp
  isEt_red := etale_reductionRing_map
  existsUnique_lift hf t g₀ h := by
    obtain ⟨g, ⟨hg, hg'⟩, hu⟩ := existsUnique_hom_of_isEtale hf t g₀.hom fun x ↦
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) (mkReduction _ x)
    exact ⟨g, ⟨hg, CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext hg'))⟩, fun k ⟨hk, hk'⟩ ↦
      hu _ ⟨hk, fun y ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom hk') (mkReduction _ y)⟩⟩
  exists_isEt X E a ha := by
    let : Algebra (X.obj ⧸ X.prism.adicIdeal) E := RingHom.toAlgebra (show (X.obj ⧸ X.prism.adicIdeal) →+* E from a.hom)
    have : Algebra.Etale (X.obj ⧸ X.prism.adicIdeal) E := ha
    obtain ⟨Y, f, hf, e, he⟩ := exists_isEtale X E
    exact ⟨Y, f, hf, e.toCommRingCatIso, CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext he))⟩
  IsCovering f := isCover p (lift fun i ↦ (EtalePrism.toPrism _).map (f i))
  isCovering_iff := EtalePrism.isCover_lift_iff_reductionRing

end TauCeti
