/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Basic

/-!
# Modules that are determined by some of their values

Let `𝒪` be a functor from `𝒟` to commutative rings and `P` a property of objects of `𝒟`. A module `M` over `𝒪` is *determined* by its values
on the objects with property `P` if for every `X` the elements of `M X` are the compatible families of elements of `M Z`, over all maps
`X ⟶ Z` with `P Z`. Maps into such a module extend uniquely from the objects with property `P`.

## Main definitions

* `OModule.IsDetermined P M`.

## Main results

* `OModule.IsDetermined.bijective_restrict`: morphisms extend.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2. No prisms occur.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 : 𝒟 ⥤ CommRingCat.{u}} {P : ObjectProperty 𝒟}

namespace OModule

variable (P) in
/-- The elements of `M X` are the compatible families of elements of `M Z`, over all maps `X ⟶ Z` with `P Z`. -/
def IsDetermined (M : OModule 𝒪) : Prop := ∀ (X : 𝒟) (y : ∀ {Z : 𝒟}, P Z → (X ⟶ Z) → M.obj Z),
  (∀ {Z Z' : 𝒟} (hZ : P Z) (hZ' : P Z') (g : X ⟶ Z) (a : Z ⟶ Z'), y hZ' (g ≫ a) = M.map a (y hZ g)) →
    ∃! x, ∀ {Z : 𝒟} (hZ : P Z) (g : X ⟶ Z), M.map g x = y hZ g

theorem IsDetermined.ext {M : OModule 𝒪} (hM : M.IsDetermined P) {X : 𝒟} {x y : M.obj X}
    (h : ∀ {Z : 𝒟} (_ : P Z) (g : X ⟶ Z), M.map g x = M.map g y) : x = y :=
  (hM X (fun _ g ↦ M.map g y) fun _ _ g a ↦ M.map_comp g a y).unique h fun _ _ ↦ rfl

/-- **Maps into a module that is determined by its values on the objects with property `P` extend uniquely** from these objects. -/
theorem IsDetermined.bijective_restrict {N M : OModule 𝒪} (hM : M.IsDetermined P) :
    Function.Bijective ((restrict P.ι).map : (N ⟶ M) → _) := by
  refine ⟨fun f g h ↦ hom_ext fun X x ↦ hM.ext fun {Z} hZ a ↦ ?_, fun φ ↦ ?_⟩
  · rw [← f.naturality, ← g.naturality]
    exact congrArg (fun k ↦ Hom.app k ⟨Z, hZ⟩ (N.map a x)) h
  let φ' {X : 𝒟} (hX : P X) : N.obj X →ₗ[𝒪.obj X] M.obj X := φ.app ⟨X, hX⟩
  have nat {X Y : 𝒟} (hX : P X) (hY : P Y) (a : X ⟶ Y) (x : N.obj X) : φ' hY (N.map a x) = M.map a (φ' hX x) :=
    φ.naturality (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (ObjectProperty.homMk a) x
  choose m hm using fun (X : 𝒟) (x : N.obj X) ↦ (hM X (fun hZ g ↦ φ' hZ (N.map g x)) fun hZ hZ' g a ↦ by
    rw [← nat hZ hZ', N.map_comp]).exists
  refine ⟨⟨fun X ↦ { toFun := m X, map_add' := fun x y ↦ hM.ext fun hZ g ↦ ?_, map_smul' := fun a x ↦ hM.ext fun hZ g ↦ ?_ },
    fun {X Y} a x ↦ hM.ext fun hZ g ↦ ?_⟩, hom_ext fun X x ↦ hM.ext fun hZ g ↦ ?_⟩
  · rw [map_add, hm X _ hZ, hm X _ hZ, hm X _ hZ, map_add, map_add]
  · rw [RingHom.id_apply, map_smulₛₗ, hm X _ hZ, hm X _ hZ, map_smulₛₗ, map_smul]
  · change M.map g (m Y (N.map a x)) = M.map g (M.map a (m X x))
    rw [hm Y _ hZ, ← M.map_comp, hm X _ hZ, N.map_comp]
  · change M.map g (m X.obj x) = M.map g (φ' X.property x)
    exact (hm X.obj x hZ g).trans (nat X.property hZ g x)

end OModule

end TauCeti
