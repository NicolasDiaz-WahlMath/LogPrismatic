/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Cohomology.Cech

/-!
# The cohomology of a crystal as a limit, and the Frobenius

Let `E` be a crystal in vector bundles. The values of `E` are the limits of those of `E / J ^ m` with `J = (p) + I`. So the cohomology of `E` is
given by that of the `E / J ^ m`, up to `lim¹` (`proofs.md`, 10.7 (b)). The Frobenius of the rings `A` acts on the cohomology of the structure
sheaf, and the Frobenius of an F-crystal gives a map from the cohomology of `E` to that of `E[1/I]`, or to that of `E` if the F-crystal is
effective (`proofs.md`, 10.7 (c)). On Čech complexes these maps are given term by term, see `IsCechObject.cohomologyEquiv_naturality`.

## Main definitions

* `OModule.sequentialLimit`: a module with complete values is the limit of its quotients.
* `OModule.frobeniusAb φ`: the map `φ : 𝒪 ⟶ 𝒪`, as a map of functors to abelian groups.
* `FCrystal.frobeniusAb F`: the map `x ↦ Φ (1 ⊗ x)` from `F` to `F[1/I]`.
* `FCrystal.IsEffective.frobeniusAb`: the map `F ⟶ F` of an effective F-crystal.

## Main results

* `PrismaticVectorBundle.exists_map_eq`, `PrismaticVectorBundle.exists_connecting`: **the cohomology of `E` and of the `E / J ^ m`**.

## Tau Ceti

Roadmap PrismaticCohomology, §1.8 and Part III, §7.4.
-/

@[expose] public section

open CategoryTheory Limits Opposite Abelian

namespace TauCeti

universe u v w

section General

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 : 𝒟 ⥤ CommRingCat.{u}}

namespace OModule

variable (F : OModule 𝒪) (J : IdealOn 𝒪)

/-- The map from `F` to the quotient. -/
def toQuotientBy : F.toAb ⟶ (F.quotientBy J).toAb where
  app X := AddCommGrpCat.ofHom (Submodule.mkQ (J.ideal X • ⊤ : Submodule (𝒪.obj X) (F.obj X))).toAddMonoidHom

theorem toQuotientBy_apply {X : 𝒟} (x : F.obj X) : (F.toQuotientBy J).app X x = Submodule.Quotient.mk x := rfl

theorem toQuotientBy_eq_iff {X : 𝒟} (x y : F.obj X) :
    (F.toQuotientBy J).app X x = (F.toQuotientBy J).app X y ↔ x ≡ y [SMOD (J.ideal X • ⊤ : Submodule (𝒪.obj X) (F.obj X))] := .rfl

theorem pow_succ_smul_le (m : ℕ) (X : 𝒟) : ((J.pow (m + 1)).ideal X • ⊤ : Submodule (𝒪.obj X) (F.obj X)) ≤ (J.pow m).ideal X • ⊤ :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right m.le_succ)

/-- The transition maps `F / J ^ (m + 1) ⟶ F / J ^ m`. -/
def transition (m : ℕ) : (F.quotientBy (J.pow (m + 1))).toAb ⟶ (F.quotientBy (J.pow m)).toAb where
  app X := AddCommGrpCat.ofHom (Submodule.factor (F.pow_succ_smul_le J m X)).toAddMonoidHom
  naturality X Y a := by
    ext x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

/-- **A module with complete values is the limit of its quotients** `F / J ^ m`. -/
def sequentialLimit (hF : ∀ X, IsAdicComplete (J.ideal X) (F.obj X)) : SequentialLimit F.toAb fun m ↦ (F.quotientBy (J.pow m)).toAb where
  t := F.transition J
  φ m := F.toQuotientBy (J.pow m)
  w _ := rfl
  surjective m X y := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  existsUnique X y hy := by
    have := hF X
    choose x hx using fun m ↦ Submodule.Quotient.mk_surjective ((J.pow m).ideal X • ⊤ : Submodule (𝒪.obj X) (F.obj X)) (y m)
    have h1 (m : ℕ) : x (m + 1) ≡ x m [SMOD (J.ideal X ^ m • ⊤ : Submodule (𝒪.obj X) (F.obj X))] := by
      refine Eq.trans ?_ ((hy m).trans (hx m).symm)
      exact congrArg ((F.transition J m).app X) (hx (m + 1))
    have h2 {m n : ℕ} (h : m ≤ n) : x m ≡ x n [SMOD (J.ideal X ^ m • ⊤ : Submodule (𝒪.obj X) (F.obj X))] := by
      induction n, h using Nat.le_induction with
      | base => rfl
      | succ n hmn ih => exact ih.trans ((h1 n).mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn))).symm
    obtain ⟨z, hz⟩ := IsPrecomplete.prec' (I := J.ideal X) x h2
    have h3 (m : ℕ) : (F.toQuotientBy (J.pow m)).app X z = y m := Eq.trans (hz m).symm (hx m)
    refine ⟨z, h3, fun (z' : F.obj X) hz' ↦ ?_⟩
    refine (sub_eq_zero (a := z')).mp (IsHausdorff.haus' (I := J.ideal X) (z' - z) fun m ↦ SModEq.zero.mpr (SModEq.sub_mem.mp ?_))
    exact Eq.trans (hz' m) (h3 m).symm

/-- The map `φ : 𝒪 ⟶ 𝒪`, as a map of functors to abelian groups. -/
def frobeniusAb (φ : 𝒪 ⟶ 𝒪) : (unit 𝒪).toAb ⟶ (unit 𝒪).toAb where
  app X := AddCommGrpCat.ofHom (φ.app X).hom.toAddMonoidHom
  naturality X Y a := by
    ext x
    exact ConcreteCategory.congr_hom (φ.naturality a) x

theorem frobeniusAb_apply (φ : 𝒪 ⟶ 𝒪) {X : 𝒟} (x : 𝒪.obj X) : (frobeniusAb φ).app X x = φ.app X x := rfl

end OModule

namespace FCrystal

variable {L : 𝒟 ⥤ CommRingCat.{u}} {φ : 𝒪 ⟶ 𝒪} {α : 𝒪 ⟶ L}

/-- **The Frobenius of an F-crystal**, as the map `x ↦ Φ (1 ⊗ x)` from `F` to `L ⊗ F`. -/
def frobeniusAb (F : FCrystal φ α) : F.obj.obj.toAb ⟶ ((OModule.baseChange α).obj F.obj.obj).toAb where
  app X := AddCommGrpCat.ofHom ((F.obj.hom.app X).toAddMonoidHom.comp (F.obj.obj.toBaseChange (φ ≫ α) X).toAddMonoidHom)
  naturality X Y a := by
    ext x
    exact (congrArg (F.obj.hom.app Y) (F.obj.obj.toBaseChange_map (φ ≫ α) a x)).trans (F.obj.hom.naturality a _)

theorem frobeniusAb_apply (F : FCrystal φ α) {X : 𝒟} (x : F.obj.obj.obj X) :
    F.frobeniusAb.app X x = F.obj.hom.app X (F.obj.obj.toBaseChange (φ ≫ α) X x) := rfl

/-- The Frobenius is semilinear. -/
theorem frobeniusAb_smul (F : FCrystal φ α) {X : 𝒟} (a : 𝒪.obj X) (x : F.obj.obj.obj X) :
    F.obj.hom.app X (F.obj.obj.toBaseChange (φ ≫ α) X (a • x)) =
      (φ ≫ α).app X a • F.obj.hom.app X (F.obj.obj.toBaseChange (φ ≫ α) X x) :=
  (congrArg (F.obj.hom.app X) (map_smulₛₗ (F.obj.obj.toBaseChange (φ ≫ α) X) a x)).trans (map_smul (F.obj.hom.app X) _ _)

variable {F : FCrystal φ α} (hF : F.IsEffective) (hα : ∀ X, Function.Injective (α.app X).hom)

include hα in
theorem toBaseChange_injective (F : FCrystal φ α) (X : 𝒟) : Function.Injective (F.obj.obj.toBaseChange α X) :=
  have := F.property.1.projective X
  Pullback.mk_injective_of_flat (hα X) _

/-- **The Frobenius `F ⟶ F` of an effective F-crystal.** -/
noncomputable def IsEffective.frobeniusAb : F.obj.obj.toAb ⟶ F.obj.obj.toAb where
  app X := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x ↦ (hF X x).choose) fun x y ↦ F.toBaseChange_injective hα X
    ((hF X (x + y)).choose_spec.symm.trans ((map_add (F.frobeniusAb.app X).hom x y).trans
      ((congrArg₂ (· + ·) (hF X x).choose_spec (hF X y).choose_spec).trans (map_add (F.obj.obj.toBaseChange α X) _ _).symm))))
  naturality X Y a := by
    ext x
    refine F.toBaseChange_injective hα Y ((hF Y (F.obj.obj.map a x)).choose_spec.symm.trans ?_)
    refine (ConcreteCategory.congr_hom (F.frobeniusAb.naturality a) x).trans ?_
    exact (congrArg (((OModule.baseChange α).obj F.obj.obj).map a) (hF X x).choose_spec).trans (F.obj.obj.toBaseChange_map α a _).symm

/-- The Frobenius of an effective F-crystal gives `x ↦ Φ (1 ⊗ x)`. -/
theorem IsEffective.toBaseChange_frobeniusAb {X : 𝒟} (x : F.obj.obj.obj X) :
    F.obj.obj.toBaseChange α X ((hF.frobeniusAb hα).app X x) = F.frobeniusAb.app X x := (hF X x).choose_spec.symm

end FCrystal

end General

open BoundedPrismCat OModule

variable {p : ℕ} [Fact p.Prime] {𝒞 : Type (u + 1)} [Category.{v} 𝒞] {U : 𝒞 ⥤ BoundedPrismCat.{u} p} [HasFlatPushouts U] [HasFiniteProducts 𝒞]
  [PreservesFiniteProducts U] [HasEpiProjections U] {S : 𝒞} (hS : IsCechObject U S)
  (hU : ∀ Y : 𝒞, ∃ (C : 𝒞) (f : Y ⟶ C), prismCover U f ∧ (U.obj C).prism.IsOrientable)

namespace PrismaticVectorBundle

variable (E : PrismaticVectorBundle U)

/-- The crystal `E` as the limit of the `E / J ^ m` with `J = (p) + I`. -/
def sequentialLimit : SequentialLimit E.obj.toAb fun m ↦ (E.obj.quotientBy (((adicIdeal p).restrict U).pow m)).toAb :=
  E.obj.sequentialLimit _ fun X ↦ VectorBundle.isAdicComplete_obj _ E X

include hS hU

/-- **Compatible classes in the `Hⁿ(E / J ^ m)` come from `Hⁿ(E)`** (`proofs.md`, 10.7 (b)). -/
theorem exists_map_eq {n : ℕ} (y : ∀ m, Sheaf.H.{max (u + 1) v} (E.isCoverAcyclic_quotient_adicIdeal m).toSheaf n)
    (hy : ∀ m, Sheaf.H.map ((E.isCoverAcyclic_quotient_adicIdeal (m + 1)).toSheafMap (E.isCoverAcyclic_quotient_adicIdeal m)
      (E.obj.transition _ m)) n (y (m + 1)) = y m) :
    ∃ x : Sheaf.H.{max (u + 1) v} E.isCoverAcyclic.toSheaf n,
      ∀ m, Sheaf.H.map (E.isCoverAcyclic.toSheafMap (E.isCoverAcyclic_quotient_adicIdeal m) (E.obj.toQuotientBy _)) n x = y m :=
  hS.exists_map_eq hU E.isCoverAcyclic E.isCoverAcyclic_quotient_adicIdeal E.sequentialLimit y hy

/-- **The kernel of `Hⁿ⁺¹(E) → lim Hⁿ⁺¹(E / J ^ m)`** is the cokernel of `1 - t` on `∏ Hⁿ(E / J ^ m)`, that is, `lim¹ Hⁿ(E / J ^ m)`
(`proofs.md`, 10.7 (b)). -/
theorem exists_connecting (n : ℕ) : ∃ δ : (∀ m, Sheaf.H.{max (u + 1) v} (E.isCoverAcyclic_quotient_adicIdeal m).toSheaf n) →+
      Sheaf.H.{max (u + 1) v} E.isCoverAcyclic.toSheaf (n + 1),
    (∀ y, δ y = 0 ↔ ∃ z : ∀ m, Sheaf.H.{max (u + 1) v} (E.isCoverAcyclic_quotient_adicIdeal m).toSheaf n,
      ∀ m, z m - Sheaf.H.map ((E.isCoverAcyclic_quotient_adicIdeal (m + 1)).toSheafMap (E.isCoverAcyclic_quotient_adicIdeal m)
        (E.obj.transition _ m)) n (z (m + 1)) = y m) ∧
      ∀ x, (∃ y, δ y = x) ↔
        ∀ m, Sheaf.H.map (E.isCoverAcyclic.toSheafMap (E.isCoverAcyclic_quotient_adicIdeal m) (E.obj.toQuotientBy _)) (n + 1) x = 0 :=
  hS.exists_connecting hU E.isCoverAcyclic E.isCoverAcyclic_quotient_adicIdeal E.sequentialLimit n

end PrismaticVectorBundle

end TauCeti
