/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.VectorBundle
public import LogPrismatic.Flat.AwayIdeal

/-!
# Inverting an ideal in a vector bundle

Let `𝒪` be a functor from `𝒟` to commutative rings with ideals `I X` that are compatible with the maps. The rings `𝒪 X [1/I X]` form a
functor `L`. If `F` is a sheaf of flat modules, for example a vector bundle over complete rings, then `F[1/I] = L ⊗ F` satisfies the sheaf
condition as well (`proofs.md`, 5.10).

## Main definitions

* `IdealOn.IsAway I α`: the map `α : 𝒪 ⟶ L` inverts the ideals `I X`.
* `IdealOn.away`, `IdealOn.toAway`: the functor `X ↦ 𝒪 X [1/I X]`, for invertible ideals.

## Main results

* `OModule.IsSheaf.baseChange_away`: `F[1/I]` satisfies the sheaf condition.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.4.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 L : 𝒟 ⥤ CommRingCat.{u}}

/-! ### One module -/

section Module

variable {A B : Type*} [CommRing A] [CommRing B] {I : Ideal A} {f : A →+* B}

/-- A flat module embeds into its base change along an injective ring map. -/
theorem Pullback.mk_injective_of_flat (hf : Function.Injective f) (M : Type*) [AddCommGroup M] [Module A M] [Module.Flat A M] :
    Function.Injective (Pullback.mk f M) := by
  have h1 : Function.Injective ((Algebra.linearMap A (Along f)).rTensor M) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hf
  intro x y h
  refine (TensorProduct.lid A M).symm.injective (h1 ?_)
  have h2 : Algebra.linearMap A (Along f) 1 = 1 := map_one f
  rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, h2]
  exact h

/-- Every element of `M[1/I]` is mapped to the image of `M` by a power of `I`. -/
theorem IsAwayIdeal.exists_eq_mk (h : IsAwayIdeal I f) {M : Type*} [AddCommGroup M] [Module A M] (y : Pullback f M) :
    ∃ n, ∀ b ∈ I ^ n, ∃ m, Pullback.mk f M m = f b • y := by
  induction y using Pullback.induction with
  | smul_mk x m =>
    obtain ⟨n, hn⟩ := h.exists_eq x
    refine ⟨n, fun b hb ↦ ?_⟩
    obtain ⟨a, ha⟩ := hn b hb
    exact ⟨a • m, by rw [Pullback.mk_smul, ha, mul_smul]⟩
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, fun b hb ↦ ?_⟩
    obtain ⟨c, hc⟩ := hn b (Ideal.pow_le_pow_right (Nat.le_add_right _ _) hb)
    obtain ⟨c', hc'⟩ := hm b (Ideal.pow_le_pow_right (Nat.le_add_left _ _) hb)
    exact ⟨c + c', by rw [map_add, hc, hc', smul_add]⟩

end Module

/-! ### The functor -/

namespace IdealOn

/-- The map `α : 𝒪 ⟶ L` inverts the ideals `I X`. -/
def IsAway (I : IdealOn 𝒪) (α : 𝒪 ⟶ L) : Prop := ∀ X, IsAwayIdeal (I.ideal X) (α.app X).hom

variable (I : IdealOn 𝒪) [∀ X, Module.Invertible (𝒪.obj X) (I.ideal X)]

theorem existsUnique_awayMap {X Y : 𝒟} (a : X ⟶ Y) : ∃! k : AwayIdeal (I.ideal X) →+* AwayIdeal (I.ideal Y),
    k.comp (AwayIdeal.of _) = (AwayIdeal.of _).comp (𝒪.map a).hom :=
  (AwayIdeal.isAwayIdeal (I := I.ideal X)).existsUnique_lift _ (by
    rw [← Ideal.map_map, I.map_ideal]
    exact AwayIdeal.isAwayIdeal.map_eq_top)

/-- The functor `X ↦ 𝒪 X [1/I X]`. -/
noncomputable def away : 𝒟 ⥤ CommRingCat.{u} where
  obj X := .of (AwayIdeal (I.ideal X))
  map a := CommRingCat.ofHom (I.existsUnique_awayMap a).choose
  map_id X := CommRingCat.hom_ext ((I.existsUnique_awayMap (𝟙 X)).unique (I.existsUnique_awayMap (𝟙 X)).choose_spec.1 (by
    rw [𝒪.map_id]; rfl))
  map_comp a b := CommRingCat.hom_ext ((I.existsUnique_awayMap (a ≫ b)).unique (I.existsUnique_awayMap (a ≫ b)).choose_spec.1 (by
    have h1 := (I.existsUnique_awayMap a).choose_spec.1
    have h2 := (I.existsUnique_awayMap b).choose_spec.1
    change ((I.existsUnique_awayMap b).choose.comp (I.existsUnique_awayMap a).choose).comp _ = _
    rw [RingHom.comp_assoc, h1, ← RingHom.comp_assoc, h2, RingHom.comp_assoc, hom_comp]))

/-- The map `𝒪 X → 𝒪 X [1/I X]`. -/
noncomputable def toAway : 𝒪 ⟶ I.away where
  app X := CommRingCat.ofHom (AwayIdeal.of (I.ideal X))
  naturality _ _ a := CommRingCat.hom_ext (I.existsUnique_awayMap a).choose_spec.1.symm

theorem isAway_toAway : I.IsAway I.toAway := fun _ ↦ AwayIdeal.isAwayIdeal

end IdealOn

/-! ### Sheaves -/

namespace OModule

variable {K : MorphismProperty 𝒟} {I : IdealOn 𝒪} {α : 𝒪 ⟶ L}

/-- **`F[1/I]` satisfies the sheaf condition** if `F` does and has flat values (`proofs.md`, 5.10 (b)). -/
theorem IsSheaf.baseChange_away (hα : I.IsAway α) (hI : ∀ X, Function.Injective (α.app X).hom) {F : OModule 𝒪} (hF : F.IsSheaf K)
    [∀ X, Module.Flat (𝒪.obj X) (F.obj X)] : ((baseChange α).obj F).IsSheaf K := fun {X Y} f hf y hy ↦ by
  have inj (Z : 𝒟) : Function.Injective (F.toBaseChange α Z) := Pullback.mk_injective_of_flat (hI Z) _
  have nat {Z Z' : 𝒟} (a : Z ⟶ Z') (m : F.obj Z) := F.toBaseChange_map α a m
  have smul {Z Z' : 𝒟} (a : Z ⟶ Z') (b : 𝒪.obj Z) (z : (F.baseChangeObj α).obj Z) :
      (F.baseChangeObj α).map a ((α.app Z).hom b • z) = (α.app Z').hom ((𝒪.map a).hom b) • (F.baseChangeObj α).map a z := by
    rw [map_smulₛₗ]
    exact congrArg (· • _) (RingHom.congr_fun (naturality_hom α a) b)
  have mem {n : ℕ} {b : 𝒪.obj X} (hb : b ∈ I.ideal X ^ n) : (𝒪.map f).hom b ∈ I.ideal Y ^ n := by
    rw [← I.map_pow f]
    exact Ideal.mem_map_of_mem _ hb
  have ex {Z : 𝒟} (z : (F.baseChangeObj α).obj Z) :
      ∃ n, ∀ b ∈ I.ideal Z ^ n, ∃ m, F.toBaseChange α Z m = (α.app Z).hom b • z := (hα Z).exists_eq_mk z
  -- the map to `Y` is injective
  have inj' {x x' : (F.baseChangeObj α).obj X} (h : (F.baseChangeObj α).map f x = (F.baseChangeObj α).map f x') : x = x' := by
    rw [← sub_eq_zero]
    obtain ⟨n, hn⟩ := ex (x - x')
    refine (hα X).eq_zero (n := n) fun b hb ↦ ?_
    obtain ⟨m, hm⟩ := hn b hb
    have h1 : F.map f m = 0 := inj Y (by
      refine (nat f m).trans ((congrArg _ hm).trans ?_)
      rw [smul, map_sub, h, sub_self, smul_zero, map_zero])
    have h2 : m = 0 := (hF f hf 0 fun a b _ ↦ by rw [map_zero, map_zero]).unique h1 (map_zero _)
    rw [← hm, h2, map_zero]
  obtain ⟨n, hn⟩ := ex (Z := Y) y
  -- the elements `b y` for `b ∈ I X ^ n` come from `X`
  have key (b : 𝒪.obj X) (hb : b ∈ I.ideal X ^ n) :
      ∃ x : F.obj X, (F.baseChangeObj α).map f (F.toBaseChange α X x) = (α.app Y).hom ((𝒪.map f).hom b) • y := by
    obtain ⟨m, hm⟩ := hn _ (mem hb)
    obtain ⟨x, hx, -⟩ := hF f hf m fun {Z} a a' e ↦ inj Z (by
      refine (nat a m).trans (Eq.trans ?_ (nat a' m).symm)
      rw [hm]
      refine (smul a _ y).trans (Eq.trans ?_ (smul a' _ y).symm)
      rw [← RingHom.comp_apply (𝒪.map a).hom, ← RingHom.comp_apply (𝒪.map a').hom, hom_comp, hom_comp, e]
      exact congrArg _ (hy a a' e))
    exact ⟨x, (nat f x).symm.trans ((congrArg _ hx).trans hm)⟩
  choose x hx using key
  obtain ⟨k, b, t, hb, h1⟩ := exists_sum_eq_one (hα X).map_eq_top n
  refine ⟨∑ i, t i • F.toBaseChange α X (x (b i) (hb i)), ?_, fun x' h ↦ inj' (h.trans ?_)⟩
  all_goals
    have h3 : (F.baseChangeObj α).map f (∑ i, t i • F.toBaseChange α X (x (b i) (hb i))) = y := by
      rw [map_sum]
      conv_rhs => rw [← one_smul (L.obj Y) y, ← map_one (L.map f).hom, ← h1, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smulₛₗ, hx, map_mul, mul_smul]
      exact congrArg (_ • · • y) (RingHom.congr_fun (naturality_hom α f) (b i)).symm
  · exact h3
  · exact h3.symm

end OModule

end TauCeti
