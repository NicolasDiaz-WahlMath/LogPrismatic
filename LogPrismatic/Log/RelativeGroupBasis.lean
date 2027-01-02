/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.GroupBasis

/-!
# Homomorphisms of monoids with a free cokernel

Let `f : P₀ → P` be a homomorphism of commutative monoids such that `P₀^gp → P^gp` is injective and `P^gp / P₀^gp` is a free abelian group.
Then `P^gp` is the direct sum of `P₀^gp` and a free group, so that a homomorphism from `P` to a group is given by its restriction to `P₀`
and by its values at the basis. This is condition (P2) of `proofs.md`, 10.9.

## Main definitions

* `TauCeti.RelativeGroupBasis f N`: elements `num j / den j` of `P^gp` that form a basis of `P^gp / P₀^gp`, where `P₀^gp → P^gp` is injective.
* `TauCeti.RelativeGroupBasis.proj`: the homomorphism from `P` to the free group.
* `TauCeti.RelativeGroupBasis.ofBasis`, `id`, `ofSubsingleton`: the basis for a basis of `P^gp / P₀^gp`, for `P₀ = P`, and for `P₀ = 1`.

## Main results

* `TauCeti.IsLiftChart.exists_section_extending`: a monoid of lifts has a section that extends a given one on `P₀`.

## Tau Ceti

This file is about monoids only. Roadmap CrystallineCohomology, CR.5:log-algebra.1.
-/

@[expose] public section

universe u v

namespace TauCeti

open Algebra (GrothendieckGroup)

variable {P₀ P : Type u} [CommMonoid P₀] [CommMonoid P]

/-- **A basis of `P^gp` relative to `P₀`**: elements `num j / den j` such that a homomorphism from `P` to a group is the same as a homomorphism
on `P₀` and a family of elements of the group. -/
structure RelativeGroupBasis (f : P₀ →* P) (N : Type v) where
  /-- The numerators. -/
  num : N → P
  /-- The denominators. -/
  den : N → P
  existsUnique {G : Type u} [CommGroup G] (v₀ : P₀ →* G) (x : N → G) : ∃! v : P →* G, v.comp f = v₀ ∧ ∀ j, v (num j) / v (den j) = x j

namespace RelativeGroupBasis

section Proj

variable {f : P₀ →* P} {N : Type u} (b : RelativeGroupBasis f N)

/-- The homomorphism from `P` to the free group that is `1` on `P₀`. -/
noncomputable def proj : P →* Multiplicative (N →₀ ℤ) := (b.existsUnique 1 fun j ↦ .ofAdd (.single j 1)).choose

theorem proj_comp : b.proj.comp f = 1 := (b.existsUnique 1 _).choose_spec.1.1

theorem proj_div (j : N) : b.proj (b.num j) / b.proj (b.den j) = .ofAdd (.single j 1) := (b.existsUnique 1 _).choose_spec.1.2 j

variable {G : Type u} [CommGroup G]

theorem value_free (w : Multiplicative (N →₀ ℤ) →* G) (j : N) :
    (GroupBasis.free N).value w j = (w.comp b.proj) (b.num j) / (w.comp b.proj) (b.den j) := by
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_div, b.proj_div, GroupBasis.value]
  exact (congrArg (_ / ·) (map_one w)).trans (div_one _)

theorem hom_ext {w w' : Multiplicative (N →₀ ℤ) →* G} (h : w.comp b.proj = w'.comp b.proj) : w = w' :=
  (GroupBasis.free N).hom_ext fun j ↦ by rw [b.value_free, b.value_free, h]

/-- **A homomorphism that is `1` on `P₀` factors through the free group.** -/
theorem exists_comp_proj {v : P →* G} (hv : v.comp f = 1) : ∃ w : Multiplicative (N →₀ ℤ) →* G, w.comp b.proj = v := by
  obtain ⟨w, hw⟩ := (GroupBasis.free N).exists_hom fun j ↦ v (b.num j) / v (b.den j)
  refine ⟨w, (b.existsUnique 1 fun j ↦ v (b.num j) / v (b.den j)).unique ⟨?_, fun j ↦ ?_⟩ ⟨hv, fun _ ↦ rfl⟩⟩
  · rw [MonoidHom.comp_assoc, b.proj_comp, MonoidHom.comp_one]
  · rw [← hw, b.value_free]

end Proj

/-- The empty basis for the identity. -/
def id (P : Type u) [CommMonoid P] : RelativeGroupBasis (.id P) PEmpty.{v + 1} where
  num := PEmpty.elim
  den := PEmpty.elim
  existsUnique v₀ _ := ⟨v₀, ⟨rfl, fun j ↦ j.elim⟩, fun _ h ↦ h.1⟩

/-- A basis of the group completion of `P`, if `P₀` is trivial. -/
def ofSubsingleton [Subsingleton P₀] {N : Type v} (b : GroupBasis P N) (f : P₀ →* P) : RelativeGroupBasis f N where
  num := b.num
  den := b.den
  existsUnique {G} _ v₀ x := by
    obtain ⟨v, hv⟩ := (b.bijective G).2 x
    refine ⟨v, ⟨MonoidHom.ext fun q ↦ ?_, congrFun hv⟩, fun v' h ↦ (b.bijective G).1 ((funext h.2).trans hv.symm)⟩
    rw [Subsingleton.elim q 1, map_one, map_one]

/-- **The basis for a basis of `P^gp / P₀^gp`**, if `P₀^gp → P^gp` is injective (`proofs.md`, 10.9, (P2)). -/
noncomputable def ofBasis {N : Type v} {f : P₀ →* P} {g : GrothendieckGroup P₀ →* GrothendieckGroup P}
    (hg : ∀ q, g (GrothendieckGroup.of q) = GrothendieckGroup.of (f q)) (hg' : Function.Injective g)
    (b : Module.Basis N ℤ (Additive (GrothendieckGroup P) ⧸ g.toAdditive.toIntLinearMap.range)) : RelativeGroupBasis f N where
  num j := (GrothendieckGroup.exists_eq_div (Submodule.mkQ_surjective _ (b j)).choose.toMul).choose
  den j := (GrothendieckGroup.exists_eq_div (Submodule.mkQ_surjective _ (b j)).choose.toMul).choose_spec.choose
  existsUnique {G} _ v₀ x := by
    let L := g.toAdditive.toIntLinearMap
    let e (j : N) : Additive (GrothendieckGroup P) := (Submodule.mkQ_surjective L.range (b j)).choose
    have he (j : N) : L.range.mkQ (e j) = b j := (Submodule.mkQ_surjective L.range (b j)).choose_spec
    have hval (v : P →* G) (j : N) : v (GrothendieckGroup.exists_eq_div (e j).toMul).choose /
        v (GrothendieckGroup.exists_eq_div (e j).toMul).choose_spec.choose = GrothendieckGroup.lift v (e j).toMul := by
      have h1 := (GrothendieckGroup.exists_eq_div (e j).toMul).choose_spec.choose_spec
      conv_rhs => rw [h1]
      rw [map_div, GrothendieckGroup.lift_of, GrothendieckGroup.lift_of]
    have hL : Function.Injective L := hg'
    -- the decomposition of an element of the group completion
    let σ := b.constr ℤ e
    have hσ (y) : L.range.mkQ (σ y) = y := LinearMap.congr_fun (b.ext (f₁ := L.range.mkQ ∘ₗ σ) (f₂ := .id) fun j ↦ by
      rw [LinearMap.comp_apply, b.constr_basis, he]; rfl) y
    have hd (y) : ∃ z, L z = y - σ (L.range.mkQ y) := by
      have h : L.range.mkQ (y - σ (L.range.mkQ y)) = 0 := by rw [map_sub, hσ, sub_self]
      exact (Submodule.Quotient.mk_eq_zero _).mp h
    let V₀ := (GrothendieckGroup.lift v₀).toAdditive.toIntLinearMap
    let V₁ := b.constr ℤ fun j ↦ Additive.ofMul (x j)
    choose z hz using hd
    have hz' (y y') : z (y + y') = z y + z y' := hL (by rw [map_add, hz, hz, hz, map_add, map_add]; abel)
    let V : Additive (GrothendieckGroup P) →+ Additive G :=
      AddMonoidHom.mk' (fun y ↦ V₀ (z y) + V₁ (L.range.mkQ y)) fun y y' ↦ by rw [hz', map_add, map_add, map_add]; abel
    let v := GrothendieckGroup.lift.symm (MonoidHom.toAdditive.symm V)
    have hv (y) : GrothendieckGroup.lift v y = (V (.ofMul y)).toMul :=
      DFunLike.congr_fun (GrothendieckGroup.lift.apply_symm_apply (MonoidHom.toAdditive.symm V)) y
    have hVL (y) : V (L y) = V₀ y := by
      have h1 : L.range.mkQ (L y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩
      have h2 : z (L y) = y := hL (by rw [hz, h1, map_zero, sub_zero])
      change V₀ (z (L y)) + V₁ (L.range.mkQ (L y)) = _
      rw [h1, h2, map_zero, add_zero]
    have hVe (j) : V (e j) = .ofMul (x j) := by
      have h2 : z (e j) = 0 := hL (by rw [hz, he, b.constr_basis, sub_self, map_zero])
      change V₀ (z (e j)) + V₁ (L.range.mkQ (e j)) = _
      rw [h2, he, map_zero, zero_add, b.constr_basis]
    refine ⟨v, ⟨MonoidHom.ext fun q ↦ ?_, fun j ↦ (hval v j).trans ?_⟩, fun v' ⟨h1, h2⟩ ↦ GrothendieckGroup.lift.injective ?_⟩
    · rw [MonoidHom.comp_apply, ← GrothendieckGroup.lift_of v, hv, ← hg]
      refine (congrArg Additive.toMul (hVL (.ofMul (.of q)))).trans ?_
      exact GrothendieckGroup.lift_of v₀ q
    · rw [hv]
      exact congrArg Additive.toMul (hVe j)
    · refine MonoidHom.ext fun y ↦ ?_
      have h3 (y₀) : GrothendieckGroup.lift v' (g y₀) = GrothendieckGroup.lift v₀ y₀ := by
        refine DFunLike.congr_fun (f := (GrothendieckGroup.lift v').comp g) (GrothendieckGroup.lift.symm.injective (MonoidHom.ext fun q ↦ ?_)) y₀
        change GrothendieckGroup.lift v' (g (.of q)) = GrothendieckGroup.lift v₀ (.of q)
        rw [hg, GrothendieckGroup.lift_of, GrothendieckGroup.lift_of, ← h1]
        rfl
      let V' := (GrothendieckGroup.lift v').toAdditive.toIntLinearMap
      have h4 : V' ∘ₗ σ = V₁ := b.ext fun j ↦ by
        rw [LinearMap.comp_apply, b.constr_basis, b.constr_basis]
        exact congrArg Additive.ofMul ((hval v' j).symm.trans (h2 j))
      have h5 : V' (.ofMul y) = V (.ofMul y) := by
        have h6 : Additive.ofMul y = L (z (.ofMul y)) + σ (L.range.mkQ (.ofMul y)) := by rw [hz, sub_add_cancel]
        conv_lhs => rw [h6, map_add]
        exact congrArg₂ (· + ·) (congrArg Additive.ofMul (h3 (z (.ofMul y)).toMul)) (LinearMap.congr_fun h4 _)
      rw [hv]
      exact congrArg Additive.toMul h5

end RelativeGroupBasis

/-- **Sections of monoids of lifts that extend a given section on `P₀`** (`proofs.md`, 10.9). -/
theorem IsLiftChart.exists_section_extending {A : Type*} {M : Type u} [CommRing A] [CommMonoid M] [IsCancelMul P] {I : Ideal A}
    {α : M →* A} {θ : P →* A ⧸ I} {π : M →* P} (h : IsLiftChart I α θ π) (hI : I ≤ Ring.jacobson A) {f : P₀ →* P} {N : Type*}
    (b : RelativeGroupBasis f N) {s₀ : P₀ →* M} (hs₀ : ∀ q, π (s₀ q) = f q) : ∃ s : P →* M, (∀ q, π (s q) = q) ∧ s.comp f = s₀ := by
  have hM : IsCancelMul M := h.isCancelMul hI
  choose σ hσ using h.surjective
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := b.existsUnique (GrothendieckGroup.of.comp s₀)
    fun j ↦ GrothendieckGroup.of (σ (b.num j)) / GrothendieckGroup.of (σ (b.den j))
  obtain ⟨s, hs, hs'⟩ := h.exists_section_of_hom hI g ((b.existsUnique (GrothendieckGroup.of.comp f)
      fun j ↦ GrothendieckGroup.of (b.num j) / GrothendieckGroup.of (b.den j)).unique
    ⟨by
      rw [MonoidHom.comp_assoc, hg]
      exact MonoidHom.ext fun q ↦ (GrothendieckGroup.lift_of _ _).trans (congrArg GrothendieckGroup.of (hs₀ q)), fun j ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_div, hg', map_div, GrothendieckGroup.lift_of, GrothendieckGroup.lift_of,
        MonoidHom.comp_apply, MonoidHom.comp_apply, hσ, hσ]⟩ ⟨rfl, fun _ ↦ rfl⟩)
  exact ⟨s, hs, MonoidHom.ext fun q ↦ GrothendieckGroup.of_injective ((hs' _).trans (DFunLike.congr_fun hg q))⟩

end TauCeti
