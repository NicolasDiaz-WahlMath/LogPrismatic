/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Reduction

/-!
# The crystal `X ↦ 𝒪 X / I X`

For compatible ideals `I X` of the rings `𝒪 X`, the modules `𝒪 X / I X` form a crystal over `𝒪`. For prisms this is the functor
`(A, I) ↦ A / I` (`proofs.md`, 5.5 (c)).

## Main definitions

* `IdealOn.quotient`: the crystal.

## Main results

* `IdealOn.isCrystal_quotient`.

## Tau Ceti

Roadmap PrismaticCohomology, §1.2 (the structure sheaves) and Part III, §7.1.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 : 𝒟 ⥤ CommRingCat.{u}} (I : IdealOn 𝒪)

namespace IdealOn

/-- The module `X ↦ 𝒪 X / I X` over `𝒪`. -/
def quotient : OModule 𝒪 where
  obj X := 𝒪.obj X ⧸ I.ideal X
  map {X Y} a :=
    { Ideal.quotientMap (I.ideal Y) (𝒪.map a).hom (Ideal.map_le_iff_le_comap.mp (I.map_ideal a).le) with
      map_smul' := fun b x ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact congrArg (Ideal.Quotient.mk _) (map_mul (𝒪.map a).hom b x) }
  map_id X x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (hom_id X x)
  map_comp a b x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun (hom_comp a b) x).symm

/-- The projection `𝒪 X → 𝒪 X / I X`. -/
def toQuotient (X : 𝒟) : 𝒪.obj X →ₗ[𝒪.obj X] I.quotient.obj X := (I.ideal X).mkQ

theorem toQuotient_surjective (X : 𝒟) : Function.Surjective (I.toQuotient X) := (I.ideal X).mkQ_surjective

theorem toQuotient_eq_zero_iff {X : 𝒟} {x : 𝒪.obj X} : I.toQuotient X x = 0 ↔ x ∈ I.ideal X := Submodule.Quotient.mk_eq_zero _

theorem quotient_map_toQuotient {X Y : 𝒟} (a : X ⟶ Y) (x : 𝒪.obj X) :
    I.quotient.map a (I.toQuotient X x) = I.toQuotient Y ((𝒪.map a).hom x) := rfl

theorem isCrystal_quotient : OModule.IsCrystal 𝒪 I.quotient := fun X Y a ↦ by
  let e := Pullback.mk (𝒪.map a).hom (I.quotient.obj X) (I.toQuotient X 1)
  have h1 (x : 𝒪.obj X) : I.toQuotient X x = x • I.toQuotient X 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have h2 (z : Pullback (𝒪.map a).hom (I.quotient.obj X)) : ∃ b : 𝒪.obj Y, z = b • e := by
    induction z using Pullback.induction with
    | smul_mk b x =>
      obtain ⟨x, rfl⟩ := I.toQuotient_surjective X x
      exact ⟨b * (𝒪.map a).hom x, by rw [h1, Pullback.mk_smul, mul_smul]⟩
    | add x y hx hy =>
      obtain ⟨b, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hy
      exact ⟨b + c, (add_smul _ _ _).symm⟩
  have h3 (b : 𝒪.obj Y) : Pullback.lift (I.quotient.map a) (b • e) = I.toQuotient Y b := by
    rw [map_smul, Pullback.lift_mk, quotient_map_toQuotient, map_one, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := h2 z
    have h4 : b ∈ I.ideal Y := I.toQuotient_eq_zero_iff.mp ((h3 b).symm.trans hz)
    have h5 : (I.ideal X).map (𝒪.map a).hom ≤ LinearMap.ker (LinearMap.toSpanSingleton (𝒪.obj Y) _ e) := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
      change (𝒪.map a).hom x • e = 0
      rw [← Pullback.mk_smul, ← h1, I.toQuotient_eq_zero_iff.mpr hx, map_zero]
    exact h5 ((I.map_ideal a).ge h4)
  · obtain ⟨b, rfl⟩ := I.toQuotient_surjective Y y
    exact ⟨_, h3 b⟩

end IdealOn

end TauCeti
