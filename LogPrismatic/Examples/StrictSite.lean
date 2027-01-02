/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.FormalSchemeStrictSite
public import LogPrismatic.Examples.Monodromy
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Tests for the étale site of a formal scheme and the strict site

These are test 2 of `proofs.md`, 11.16, and small tests for the definitions of `proofs.md`, 11.11 to 11.14.
-/

@[expose] public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure FormalFunctor SpfCat FormalScheme

attribute [local instance] CompleteRing.topology

/-! ### Saturated monoids -/

/-- The monoid `ℕ` is fine and saturated. -/
example : IsFsMonoid (Multiplicative ℕ) where
  fg := inferInstance
  isSaturatedMonoid := ⟨inferInstance, fun {n} hn {x y} ⟨z, hz⟩ ↦
    ⟨.ofAdd (x.toAdd - y.toAdd), Multiplicative.toAdd.injective (by
      have h : n * x.toAdd = n * y.toAdd + z.toAdd := by simpa using congrArg Multiplicative.toAdd hz
      have h1 : y.toAdd ≤ x.toAdd := Nat.le_of_mul_le_mul_left (h ▸ Nat.le_add_right _ _) (Nat.pos_of_ne_zero hn)
      exact (Nat.add_sub_cancel' h1).symm)⟩⟩

/-- The monoid of the natural numbers other than `1` is integral, but not saturated: `3 - 2` is not in it, and `2 * (3 - 2)` is. -/
example : ¬ IsSaturatedMonoid (Multiplicative (AddSubmonoid.closure {2, 3} : AddSubmonoid ℕ)) := fun h ↦ by
  let a : (AddSubmonoid.closure {2, 3} : AddSubmonoid ℕ) := ⟨2, AddSubmonoid.subset_closure (by simp)⟩
  let b : (AddSubmonoid.closure {2, 3} : AddSubmonoid ℕ) := ⟨3, AddSubmonoid.subset_closure (by simp)⟩
  have h1 (x : ℕ) (hx : x ∈ AddSubmonoid.closure ({2, 3} : Set ℕ)) : x ≠ 1 := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> norm_num
    | zero => norm_num
    | add x y _ _ hx hy => omega
  obtain ⟨z, hz⟩ := h.dvd_of_pow_dvd_pow two_ne_zero (x := .ofAdd b) (y := .ofAdd a) ⟨.ofAdd a, Multiplicative.toAdd.injective (Subtype.ext rfl)⟩
  have h2 : 3 = 2 + z.toAdd.1 := congrArg (fun t ↦ (Multiplicative.toAdd t).1) hz
  exact h1 _ z.toAdd.2 (by omega)

variable {p : ℕ} [Fact p.Prime]

/-! ### `p`-adic formal schemes -/

/-- The scheme `Spec ℚ` is not a `p`-adic formal scheme: its special fibre would be empty. -/
example : ¬ IsPAdic p (ofScheme.obj (Spec (.of ℚ))) := fun _ ↦ by
  let F := specialFibre p (ofScheme.obj (Spec (.of ℚ)))
  let ι : ofScheme.obj F ⟶ ofScheme.obj (Spec (.of ℚ)) := specialFibreι p _
  let g : ℚ →+* F.presheaf.obj (.op ⊤) := ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (ofScheme.preimage ι).appTop).hom
  have h1 : (p : F.presheaf.obj (.op ⊤)) = 0 := natCastEqZero_specialFibre (p := p) (X := ofScheme.obj (Spec (.of ℚ))) (.op ⊤)
  have h2 : (1 : F.presheaf.obj (.op ⊤)) = 0 := by
    rw [← map_one g, ← mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℚ) ≠ 0), map_mul, map_natCast, h1, zero_mul]
  obtain ⟨x, -⟩ := (isHomeomorph_specialFibreι (p := p) (X := ofScheme.obj (Spec (.of ℚ)))).surjective (Nonempty.some (α := Spec (.of ℚ)) inferInstance)
  have h3 : Nontrivial (F.presheaf.obj (.op ⊤)) := (F.presheaf.germ ⊤ (show F from x) trivial).hom.domain_nontrivial
  exact one_ne_zero h2

/-! ### Étale points -/

/-- **The étale points of `Spf R`** are the étale maps `R ⟶ S` of complete rings, which means that `R / p ^ n ⟶ S / p ^ n` is étale for all `n`. So the
étale site of `Spf R` is the site `E(R)` of `proofs.md`, 9.2. -/
theorem isEtalePoint_spfMap_iff {R S : CompleteRing.{u} p} (f : R ⟶ S) : IsEtalePoint p R.spf (CompleteRing.spfMap f) ↔ CompleteRing.isEtale p f := by
  have h0 : (specialFibreOnSpf p R.spf).IsEtalePoint (S := ring R) (𝟙 R.spf) :=
    @isEtalePoint_of_isOpenImmersion _ _ _ _ R (𝟙 R.spf) (by rw [CategoryTheory.Functor.map_id]; infer_instance)
  have h1 : (R.spf.points p).onSpf.map (show ring R ⟶ ring S from f) (𝟙 R.spf) = CompleteRing.spfMap f := Category.comp_id (CompleteRing.spfMap f)
  exact ⟨fun h ↦ h0.isEt (f := show ring R ⟶ ring S from f) (h1.symm ▸ h), fun h ↦ h1 ▸ h0.map (f := show ring R ⟶ ring S from f) h⟩

omit [Fact p.Prime] in
/-- An étale map of complete rings that is an isomorphism modulo `p` is injective. -/
theorem injective_of_isEtale {R S : CompleteRing.{u} p} {f : R ⟶ S} (hf : CompleteRing.isEtale p f)
    (h : Function.Bijective ((CompleteRing.reductionRing p).map f).hom) : Function.Injective (CompleteRing.ringHom f) := by
  let e := RingEquiv.ofBijective ((CompleteRing.reductionRing p).map f).hom h
  obtain ⟨g, ⟨hg, -⟩, -⟩ := CompleteRing.existsUnique_lift hf (T := R.ring) Ideal.Quotient.mk_surjective Ideal.mk_ker (.id _) e.symm.toRingHom
    fun x ↦ e.symm_apply_apply (Ideal.Quotient.mk _ x)
  exact Function.LeftInverse.injective (g := g) fun x ↦ RingHom.congr_fun hg x

/-- If `R ⟶ S` is the quotient map modulo `p` and `p ≠ 0` in `R`, then `Spf S → Spf R` is an isomorphism on the special fibres, but not an étale point. -/
theorem bijective_and_not_isEtalePoint {R S : CompleteRing.{u} p} (f : R ⟶ S) (hf : Function.Surjective (CompleteRing.ringHom f))
    (hker : RingHom.ker (CompleteRing.ringHom f) = Ideal.span {(p : R.ring)}) (hp : (p : R.ring) ≠ 0) :
    Function.Bijective ((CompleteRing.reductionRing p).map f).hom ∧ ¬ IsEtalePoint p R.spf (CompleteRing.spfMap f) := by
  have h0 : CompleteRing.ringHom f (p : R.ring) = 0 := RingHom.mem_ker.mp (hker ▸ Ideal.mem_span_singleton_self _)
  have h1 : (Ideal.span {(p : S.ring)} : Ideal S.ring) = ⊥ := by rw [Ideal.span_singleton_eq_bot, ← map_natCast (CompleteRing.ringHom f), h0]
  have h2 : Function.Bijective ((CompleteRing.reductionRing p).map f).hom := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      have h3 : CompleteRing.ringHom f x ∈ (Ideal.span {(p : S.ring)} : Ideal S.ring) := Ideal.Quotient.eq_zero_iff_mem.mp hx
      rw [h1, Ideal.mem_bot] at h3
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker ▸ h3)
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  exact ⟨h2, fun h ↦ hp (injective_of_isEtale ((isEtalePoint_spfMap_iff f).mp h) h2 (h0.trans (map_zero _).symm))⟩

/-- **Test 2 of `proofs.md`, 11.16**: the closed immersion `Spf 𝔽_p → Spf ℤ_p` is an isomorphism on the special fibres, but it is not étale. So étale maps of
formal schemes cannot be defined by the special fibre alone. -/
example : ∃ (R S : CompleteRing.{0} p) (f : R ⟶ S), R.ring = .of ℤ_[p] ∧ S.ring = .of (ZMod p) ∧
    Function.Bijective ((CompleteRing.reductionRing p).map f).hom ∧ ¬ IsEtalePoint p R.spf (CompleteRing.spfMap f) := by
  have h1 : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := PadicInt.maximalIdeal_eq_span_p (p := p) ▸ inferInstance
  have h2 : IsAdicComplete (Ideal.span {(p : ZMod p)}) (ZMod p) := by
    rw [CharP.cast_eq_zero, Ideal.span_singleton_zero]
    infer_instance
  refine ⟨⟨.of ℤ_[p], h1⟩, ⟨.of (ZMod p), h2⟩, CommRingCat.ofHom PadicInt.toZMod, rfl, rfl, bijective_and_not_isEtalePoint _ ?_ ?_ ?_⟩
  · exact ZMod.ringHom_surjective PadicInt.toZMod
  · exact PadicInt.ker_toZMod.trans PadicInt.maximalIdeal_eq_span_p
  · exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

/-! ### The strict site -/

/-- **The case without log structures**: if `M` consists of units, the strict site of `(X, M)` has the F-crystals of the category of all log prisms over
`(X, M)`, for every `p`-adic formal scheme `X`. All conditions on charts hold, with the trivial monoid. -/
example {X : FormalScheme.{u}} [IsPAdic p X] {M : EtaleLog p X} (hM : ∀ z, (M.atPoint z).IsTrivial) :
    (FCrystal.restrict (φ := Functor.whiskerLeft (LogPrismOverSite.toPrism M) (frobenius p))
      (α := Functor.whiskerLeft (LogPrismOverSite.toPrism M) (toAwayRing p)) (LogPrismOverSite.strictSite M).ι).IsEquivalence := by
  choose R v hv hx using IsPAdic.exists_spf (p := p) (X := X)
  have h (x : X) : IsEtalePoint p X (v x) := @isEtalePoint_of_isOpenImmersion _ _ _ _ (R x) (v x) (hv x)
  refine isEquivalence_restrict_fCrystal_strictSite h (fun x ↦ ⟨x, hx x⟩) fun x ↦ ⟨PUnit, inferInstance, ⟨inferInstance, ⟨inferInstance, ?_⟩⟩, 1,
    M.isLogStructure _, 1, fun _ ↦ ?_, (M.isLogStructure _).isChart_one (hM _)⟩
  · exact fun {_} _ {_ _} _ ↦ ⟨1, rfl⟩
  · simp

end TauCeti
