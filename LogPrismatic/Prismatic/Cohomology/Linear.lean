/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Cohomology.Cech
public import LogPrismatic.Sites.LinearCech

/-!
# Prismatic cohomology as a module

If a ring `A` acts on a functor `F` that is acyclic for covers, then it acts on the cohomology of the sheaf given by `F`, and the Čech theorem
gives an isomorphism of modules over `A`. This is used for sites over a base prism `(A, I)` in `proofs.md`, 10.10.

## Main definitions

* `TauCeti.ScalarAction.ofOModule`: the action on a module over a functor to `A`-algebras.
* `TauCeti.ScalarAction.Cohomology`: the cohomology, as a module over `A`.
* `TauCeti.IsCechObject.cohomologyLinearEquiv`: the Čech theorem for modules.

## Tau Ceti

Roadmap PrismaticCohomology, §1.8. Sheaf cohomology with values in modules should replace `ScalarAction.Cohomology`.
-/

@[expose] public section

open CategoryTheory Limits

namespace TauCeti

universe u v w w'

/-- A module over `𝒪` is a module over every ring that maps to the rings `𝒪 X` in a compatible way. -/
def ScalarAction.ofOModule {𝒟 : Type w} [Category.{v} 𝒟] {A : Type w'} [CommRing A] {𝒪 : 𝒟 ⥤ CommRingCat.{u}} (M : OModule 𝒪)
    (c : ∀ X, A →+* 𝒪.obj X) (hc : ∀ {X Y : 𝒟} (f : X ⟶ Y) a, 𝒪.map f (c X a) = c Y a) : ScalarAction A M.toAb where
  hom a :=
    { app := fun X ↦ AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom (M.obj X) (c X a))
      naturality := fun X Y f ↦ by
        ext x
        exact ((map_smulₛₗ (M.map f) (c X a) x).trans (congrArg (· • M.map f x) (hc f a))).symm }
  hom_one := NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x : M.obj X ↦
    (congrArg (· • x) (map_one (c X))).trans (one_smul _ _)))
  hom_mul a b := NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x : M.obj X ↦
    (congrArg (· • x) (map_mul (c X) a b)).trans (mul_smul _ _ _)))
  hom_add a b := NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x : M.obj X ↦
    (congrArg (· • x) (map_add (c X) a b)).trans (add_smul _ _ _)))

variable {p : ℕ} [Fact p.Prime] {𝒞 : Type (u + 1)} [Category.{v} 𝒞] {U : 𝒞 ⥤ BoundedPrismCat.{u} p} [HasFlatPushouts U] [HasFiniteProducts 𝒞]
  [PreservesFiniteProducts U] [HasEpiProjections U] {A : Type w'} [CommRing A] {F : 𝒞 ⥤ AddCommGrpCat.{u}} (ρ : ScalarAction A F)
  (hF : IsCoverAcyclic U F)

/-- The cohomology of the sheaf given by `F`, as a module over `A`. -/
@[nolint unusedArguments]
def ScalarAction.Cohomology (_ρ : ScalarAction A F) (hF : IsCoverAcyclic U F) (n : ℕ) : Type (max (u + 1) v) :=
  Sheaf.H.{max (u + 1) v} hF.toSheaf n

noncomputable instance (n : ℕ) : AddCommGroup (ρ.Cohomology hF n) := inferInstanceAs (AddCommGroup (Sheaf.H.{max (u + 1) v} hF.toSheaf n))

theorem IsCoverAcyclic.map_toSheafMap_id {n : ℕ} (x : Sheaf.H.{max (u + 1) v} hF.toSheaf n) : Sheaf.H.map (hF.toSheafMap hF (𝟙 F)) n x = x := by
  have h : hF.toSheafMap hF (𝟙 F) = 𝟙 _ := by ext; rfl
  rw [h, Sheaf.H.map_id_apply]

theorem IsCoverAcyclic.map_toSheafMap_comp (φ ψ : F ⟶ F) {n : ℕ} (x : Sheaf.H.{max (u + 1) v} hF.toSheaf n) :
    Sheaf.H.map (hF.toSheafMap hF (φ ≫ ψ)) n x = Sheaf.H.map (hF.toSheafMap hF ψ) n (Sheaf.H.map (hF.toSheafMap hF φ) n x) := by
  have h : hF.toSheafMap hF (φ ≫ ψ) = hF.toSheafMap hF φ ≫ hF.toSheafMap hF ψ := by ext; rfl
  rw [h, Sheaf.H.map_comp_apply]

theorem IsCoverAcyclic.map_toSheafMap_add (φ ψ : F ⟶ F) {n : ℕ} (x : Sheaf.H.{max (u + 1) v} hF.toSheaf n) :
    Sheaf.H.map (hF.toSheafMap hF (φ + ψ)) n x = Sheaf.H.map (hF.toSheafMap hF φ) n x + Sheaf.H.map (hF.toSheafMap hF ψ) n x := by
  have h : hF.toSheafMap hF (φ + ψ) = hF.toSheafMap hF φ + hF.toSheafMap hF ψ := by ext; rfl
  rw [h, Sheaf.H.map_add_apply]

noncomputable instance (n : ℕ) : Module A (ρ.Cohomology hF n) where
  smul a := Sheaf.H.map (hF.toSheafMap hF (ρ.hom a)) n
  one_smul x := (congrArg (fun φ ↦ Sheaf.H.map (hF.toSheafMap hF φ) n x) ρ.hom_one).trans (hF.map_toSheafMap_id x)
  mul_smul a b x := (congrArg (fun φ ↦ Sheaf.H.map (hF.toSheafMap hF φ) n x) (ρ.hom_mul a b)).trans (hF.map_toSheafMap_comp _ _ x)
  smul_zero a := map_zero (Sheaf.H.map (hF.toSheafMap hF (ρ.hom a)) n)
  smul_add a := map_add (Sheaf.H.map (hF.toSheafMap hF (ρ.hom a)) n)
  add_smul a b x := (congrArg (fun φ ↦ Sheaf.H.map (hF.toSheafMap hF φ) n x) (ρ.hom_add a b)).trans (hF.map_toSheafMap_add _ _ x)
  zero_smul x := by
    refine (congrArg (fun φ ↦ Sheaf.H.map (hF.toSheafMap hF φ) n x) ρ.hom_zero).trans ?_
    have h := hF.map_toSheafMap_add 0 0 x
    rw [add_zero] at h
    exact left_eq_add.mp h

variable {S : 𝒞} (hS : IsCechObject U S) (hU : ∀ Y : 𝒞, ∃ (C : 𝒞) (f : Y ⟶ C), prismCover U f ∧ (U.obj C).prism.IsOrientable)

/-- **The Čech theorem for modules** (`proofs.md`, 10.6 and 10.10). -/
noncomputable def IsCechObject.cohomologyLinearEquiv (T : CoproductNerve S) (n : ℕ) : ρ.Homology T n ≃ₗ[A] ρ.Cohomology hF n where
  __ := hS.cohomologyEquiv hU T hF n
  map_smul' a x := (hS.cohomologyEquiv_naturality hU T hF hF (ρ.hom a) x).symm

end TauCeti
