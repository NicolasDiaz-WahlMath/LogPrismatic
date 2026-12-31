/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.OverFp
public import LogPrismatic.Prismatic.Sheaves
public import TauCeti.RingTheory.DeltaRing.PowerSeries
public import TauCeti.RingTheory.PowerSeries.Dvd
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Tests for the prismatic site and its crystals

These are the tests of `proofs.md`, 5.13. Each of them would fail if a definition had a condition too much or too little.
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat

variable {p : ℕ} [Fact p.Prime]

/-! ### Flat maps -/

section Flat

open PowerSeries

/-- The `δ`-structure on `ℤ_p⟦x⟧` with `φ x = x ^ p`. -/
@[expose, instance_reducible] noncomputable def deltaPowerSeries : DeltaRing p ℤ_[p]⟦X⟧ := .powerSeries p ℤ_[p] PadicInt.isRegular_natCast_p

attribute [local instance] deltaPowerSeries

/-- The prism `(ℤ_p⟦x⟧, (p))`. -/
noncomputable def powerSeriesPrism : Prism p ℤ_[p]⟦X⟧ :=
  .crystalline (PowerSeries.isRegular_natCast_iff.mpr PadicInt.isRegular_natCast_p) (by
    have h1 : IsDerivedComplete (Ideal.span {(p : ℤ_[p])}) (ℕ → ℤ_[p]) := .pi fun _ ↦ .of_isAdicComplete
    let e : (ℕ → ℤ_[p]) ≃ₗ[ℤ_[p]] ℤ_[p]⟦X⟧ :=
      { toFun := PowerSeries.mk
        invFun := fun f n ↦ PowerSeries.coeff n f
        map_add' := fun f g ↦ by ext n; simp
        map_smul' := fun a f ↦ by ext n; simp
        left_inv := fun f ↦ by ext n; simp
        right_inv := fun f ↦ by ext n; simp }
    have h2 := isDerivedComplete_span_singleton_iff.mp (h1.of_linearEquiv e)
    refine isDerivedComplete_span_singleton_iff.mpr ?_
    convert h2 using 1
    funext x n
    simp [telescope_apply, Algebra.smul_def])

/-- The map `x ↦ 0` to `(ℤ_p, (p))`. -/
noncomputable def powerSeriesHom : Prism.Hom (powerSeriesPrism (p := p)) .padicInt where
  toRingHom := PowerSeries.constantCoeff
  isDeltaMap := (DeltaRing.isDeltaMap_iff_comp_frobenius PadicInt.isRegular_natCast_p _).mpr (RingHom.ext fun f ↦ by
    rw [frobenius_padicInt]
    change PowerSeries.constantCoeff (DeltaRing.frobenius p ℤ_[p]⟦X⟧ f) = PowerSeries.constantCoeff f
    rw [DeltaRing.frobenius_powerSeries, frobenius_padicInt]
    change PowerSeries.constantCoeff (PowerSeries.map (RingHom.id ℤ_[p]) (PowerSeries.expand p (Fact.out : p.Prime).ne_zero f)) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, RingHom.id_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.constantCoeff_expand _ _ _)
  map_ideal_le := by
    rw [powerSeriesPrism, Prism.crystalline_ideal, Prism.padicInt_ideal, Ideal.map_span, Set.image_singleton, map_natCast]

/-- The map `ℤ_p⟦x⟧ → ℤ_p`, `x ↦ 0`, is a map of prisms that is not flat, because `𝔽_p` is not flat over `𝔽_p⟦x⟧`. -/
example : ¬(powerSeriesHom (p := p)).IsFlat := fun h ↦ by
  have hb : (powerSeriesPrism (p := p)).IsBounded := Prism.isBounded_crystalline _ _
  have h1 := ((powerSeriesHom (p := p)).isFlat_iff_forall_reduction hb Prism.isBounded_padicInt).mp h 1
  have hI : (powerSeriesPrism (p := p)).adicIdeal ^ 1 = Ideal.span {(p : ℤ_[p]⟦X⟧)} := by
    rw [pow_one, Prism.adicIdeal, powerSeriesPrism, Prism.crystalline_ideal, sup_idem]
  have hJ : (Prism.padicInt (p := p)).adicIdeal ^ 1 = Ideal.span {(p : ℤ_[p])} := by
    rw [pow_one, Prism.adicIdeal, Prism.padicInt_ideal, sup_idem]
  have hC : (p : ℤ_[p]⟦X⟧) = PowerSeries.C (p : ℤ_[p]) := (map_natCast _ _).symm
  have hx : IsRegular (Ideal.Quotient.mk ((powerSeriesPrism (p := p)).adicIdeal ^ 1) PowerSeries.X) := by
    rw [← isLeftRegular_iff_isRegular, isLeftRegular_iff_right_eq_zero_of_mul]
    intro y hy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton, hC, C_dvd_iff_dvd_coeff] at hy
    rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton, hC, C_dvd_iff_dvd_coeff]
    intro n
    have h3 := hy (n + 1)
    rwa [PowerSeries.coeff_succ_X_mul] at h3
  let := ((powerSeriesHom (p := p)).reduction 1).toAlgebra
  have : Module.Flat (ℤ_[p]⟦X⟧ ⧸ (powerSeriesPrism (p := p)).adicIdeal ^ 1) (ℤ_[p] ⧸ (Prism.padicInt (p := p)).adicIdeal ^ 1) := h1
  have h2 : (1 : ℤ_[p] ⧸ (Prism.padicInt (p := p)).adicIdeal ^ 1) = 0 := Module.Flat.isSMulRegular_of_isRegular hx (by
    change (powerSeriesHom (p := p)).reduction 1 _ * _ = _ * _
    rw [mul_zero, mul_one, Prism.Hom.reduction_mk]
    exact (congrArg _ PowerSeries.constantCoeff_X).trans (map_zero _))
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton] at h2
  exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_one h2)

end Flat

/-! ### Covers -/

/-- A bounded prism with `(p) + I = A` is zero. -/
theorem subsingleton_of_adicIdeal_eq_top {X : BoundedPrismCat.{u} p} (h : X.prism.adicIdeal = ⊤) : Subsingleton X.obj :=
  (h ▸ X.isBounded_prism.isAdicComplete : IsAdicComplete (⊤ : Ideal X.obj) X.obj).subsingleton

/-- A projection `A × B → A` is flat, but not a cover if `B ≠ 0`. -/
example (X : Bool → BoundedPrismCat.{u} p) [Nontrivial (X false).obj] : isFlat p (proj X true) ∧ ¬isCover p (proj X true) := by
  refine ⟨isFlat_proj X true, fun h ↦ ?_⟩
  let J : Ideal (∀ i, (X i).obj) := (Ideal.span {Pi.single true 1}) ⊔ (pi X).prism.adicIdeal
  have h1 : J = ⊤ := ((isCover_iff _).mp h).2 J le_sup_right (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))) (by rw [proj_apply]; simp))
  have h2 : J.map (toHom (proj X false)).toRingHom = ⊤ := by rw [h1]; exact Ideal.map_top _
  have h3 : J.map (toHom (proj X false)).toRingHom = (X false).prism.adicIdeal := by
    have h5 : (toHom (proj X false)).toRingHom (Pi.single true 1) = 0 :=
      (proj_apply X false _).trans (Pi.single_eq_of_ne (by decide) _)
    have h4 : (Ideal.span {(Pi.single true 1 : ∀ i, (X i).obj)}).map (toHom (proj X false)).toRingHom ≤ (X false).prism.adicIdeal :=
      Ideal.map_le_iff_le_comap.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
        (h5.symm ▸ zero_mem _ : (toHom (proj X false)).toRingHom (Pi.single true 1) ∈ (X false).prism.adicIdeal))
    refine (Ideal.map_sup _ _ _).trans ?_
    rw [(toHom (proj X false)).map_adicIdeal]
    exact sup_eq_right.mpr h4
  exact not_subsingleton _ (subsingleton_of_adicIdeal_eq_top (h3.symm.trans h2))

/-- The two projections form a covering family. -/
example (X : Bool → BoundedPrismCat.{u} p) : isCover p (lift (proj X)) :=
  isCover_lift_proj (U := 𝟭 _) (isLimitPi X)

/-- The empty family covers the zero prism and nothing else. -/
example (X : BoundedPrismCat.{u} p) (Y : Empty → BoundedPrismCat.{u} p) (f : ∀ i, X ⟶ Y i) : isCover p (lift f) ↔ Subsingleton X.obj :=
  ⟨fun h ↦ subsingleton_of_adicIdeal_eq_top (((isCover_lift_iff _).mp h).2 _ le_rfl fun i ↦ i.elim),
    fun _ ↦ (isCover_lift_iff _).mpr ⟨fun i ↦ i.elim, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩

/-! ### Prisms over the zero ring -/

/-- The category `𝒫(0)` contains only the zero prism. -/
theorem PrismsOver.subsingleton_right {R : CommRingCat.{u}} [Subsingleton R] (X : PrismsOver p R) : Subsingleton X.right.obj := by
  have h1 : (1 : X.right.obj ⧸ X.right.prism.ideal) = 0 :=
    (map_one X.hom.hom).symm.trans ((congrArg X.hom.hom (Subsingleton.elim 1 0)).trans (map_zero X.hom.hom))
  have h2 : X.right.prism.ideal = ⊤ := (Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  exact subsingleton_of_adicIdeal_eq_top (eq_top_iff.mpr (h2.ge.trans le_sup_right))

/-! ### Crystals -/

/-- On `𝒫(𝔽_p)` the crystal `X ↦ A_X / I_X` is not a vector bundle, since `𝔽_p` is not projective over `ℤ_p`. -/
example : OModule.IsCrystal _ ((prismIdeal p).restrict (PrismsOver.toPrism p (.of (ZMod p)))).quotient ∧
    ¬((prismIdeal p).restrict (PrismsOver.toPrism p (.of (ZMod p)))).quotient.IsVectorBundle := by
  refine ⟨IdealOn.isCrystal_quotient _, fun h ↦ ?_⟩
  let I := (prismIdeal p).restrict (PrismsOver.toPrism p (.of (ZMod p)))
  have h1 := h.projective PrismsOver.padicInt
  have hp : IsRegular (p : ((PrismsOver.toPrism p (.of (ZMod p))) ⋙ ring p).obj PrismsOver.padicInt) := PadicInt.isRegular_natCast_p
  have h2 : I.toQuotient PrismsOver.padicInt 1 = 0 := Module.Flat.isSMulRegular_of_isRegular hp (by
    change _ • _ = _ • _
    rw [smul_zero, ← map_smul, smul_eq_mul, mul_one]
    exact I.toQuotient_eq_zero_iff.mpr PrismsOver.padicInt.natCast_mem_ideal)
  have h3 : (1 : ℤ_[p]) ∈ (Prism.padicInt (p := p)).ideal := I.toQuotient_eq_zero_iff.mp h2
  rw [Prism.padicInt_ideal, Ideal.mem_span_singleton] at h3
  exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_one h3)

/-- The module `A` on the category `0 → 1`, where the arrow acts as multiplication by `t`. -/
@[expose] def mulModule {A : Type} [CommRing A] (t : A) : OModule ((Functor.const (Fin 2)).obj (CommRingCat.of A)) where
  obj _ := A
  addCommGroup _ := inferInstanceAs (AddCommGroup A)
  module _ := inferInstanceAs (Module A A)
  map {i j} _ := (t ^ (j.val - i.val) • LinearMap.id : A →ₗ[A] A)
  map_id i x := by
    change t ^ (i.val - i.val) * x = x
    rw [Nat.sub_self, pow_zero, one_mul]
  map_comp {i j k} a b x := by
    have h1 : i.val ≤ j.val := leOfHom a
    have h2 : j.val ≤ k.val := leOfHom b
    change t ^ (k.val - i.val) * x = t ^ (k.val - j.val) * (t ^ (j.val - i.val) * x)
    rw [← mul_assoc, ← pow_add, tsub_add_tsub_cancel h2 h1]

/-- It is a crystal if and only if `t` is a unit. For example it is not a crystal for `A = ℤ_p` and `t = p`. -/
example {A : Type} [CommRing A] (t : A) : OModule.IsCrystal _ (mulModule t) ↔ IsUnit t := by
  have h1 {i j : Fin 2} (a : i ⟶ j) : IsBaseChangeMap (RingHom.id A) (t ^ (j.val - i.val) • LinearMap.id : A →ₗ[A] A) ↔
      IsUnit (t ^ (j.val - i.val)) :=
    (IsBaseChangeMap.iff_bijective Function.bijective_id).trans IsUnit.isUnit_iff_mulLeft_bijective.symm
  refine ⟨fun h ↦ ?_, fun h i j a ↦ (h1 a).mpr (h.pow _)⟩
  let a : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  simpa using (h1 a).mp (h a)

/-! ### F-crystals -/

section FCrystal

open Prismatic.FCrystal

/-- An isomorphism between the F-crystals of rank one for `u` and `v` is a unit `a` with `v φ(a) = a u`. -/
theorem exists_of_iso_rankOne {A L : Type u} [CommRing A] [CommRing L] [Algebra A L] {φ : A →+* A} {u v : Lˣ}
    (e : OverPrism.rankOne φ L u ≅ OverPrism.rankOne φ L v) : ∃ a : Aˣ, (v : L) * algebraMap A L (φ a) = algebraMap A L a * u := by
  let b := ModuleCat.ExtendScalars.basis (algebraMap A L) (M := ModuleCat.of A A) (Module.Basis.singleton Unit A)
  have hb (a : A) : ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) a = algebraMap A L a • b () := by
    rw [ModuleCat.ExtendScalars.basis_apply, Module.Basis.singleton_apply, ← map_smulₛₗ, smul_eq_mul, mul_one]
  let f : A →ₗ[A] A := e.hom.hom.hom.hom
  let g : A →ₗ[A] A := e.inv.hom.hom.hom
  have h1 : g (f 1) = 1 := congrArg (fun k : OverPrism.rankOne φ L u ⟶ OverPrism.rankOne φ L u ↦ (k.hom.hom.hom : A →ₗ[A] A) (1 : A)) e.hom_inv_id
  have h2 : f 1 * g 1 = 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, h1]
  refine ⟨.mkOfMulEqOne _ _ h2, ?_⟩
  let k : ModuleCat.of A A ⟶ ModuleCat.of A A := e.hom.hom.hom
  have h3 : (ModuleCat.extendScalars (algebraMap A L)).map k ((u : L) • ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) (φ 1)) =
      (OverPrism.rankOne φ L v).frobenius (f 1) :=
    (congrArg _ (OverPrism.rankOne_frobenius_apply φ L u 1)).symm.trans (OverPrism.map_frobenius e.hom (1 : A))
  rw [map_smul, map_one, ModuleCat.ExtendScalars.map_oneTmul] at h3
  have h4 : (u : L) • algebraMap A L (f 1) • b () = (v : L) • algebraMap A L (φ (f 1)) • b () :=
    (congrArg _ (hb _)).symm.trans (h3.trans ((OverPrism.rankOne_frobenius_apply φ L v (f 1)).trans (congrArg _ (hb _))))
  have h5 := (congrArg (fun x ↦ b.repr x ()) h4).symm
  simp only [map_smul, Module.Basis.repr_self, smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h5
  exact h5.trans (mul_comm _ _)

/-- Effectivity is invariant under isomorphisms. -/
theorem isEffective_of_iso {A L : Type u} [CommRing A] [CommRing L] [Algebra A L] {φ : A →+* A} {M N : OverPrism φ L} (e : M ≅ N)
    (h : M.IsEffective) : N.IsEffective := by
  rw [OverPrism.isEffective_iff] at h ⊢
  intro n
  obtain ⟨m, hm⟩ := h (e.inv.hom.hom n)
  have h1 : e.hom.hom.hom (e.inv.hom.hom n) = n := congrArg (fun k : N ⟶ N ↦ k.hom.hom n) e.inv_hom_id
  have h2 := (OverPrism.map_frobenius e.hom (e.inv.hom.hom n)).symm
  rw [h1, ← hm, ← ModuleCat.ExtendScalars.oneTmul_apply, ModuleCat.ExtendScalars.map_oneTmul, ModuleCat.ExtendScalars.oneTmul_apply] at h2
  exact ⟨_, h2.symm⟩

/-- The ideal `(p)` becomes the unit ideal in `ℤ_p[1/p]`, and `ℤ_p` is a subring. -/
theorem isUnit_algebraMap_padicInt : IsUnit (algebraMap ℤ_[p] (AwayIdeal (Prism.padicInt (p := p)).ideal) p) := by
  have h := (congrArg (Ideal.map _) Prism.padicInt_ideal).symm.trans (AwayIdeal.isAwayIdeal (I := (Prism.padicInt (p := p)).ideal)).map_eq_top
  rwa [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at h

/-- On `𝒫(𝔽_p)` there are F-crystals with `Φ = 1`, `p` and `p⁻¹` on `ℤ_p`. The first two are effective and not isomorphic, the third is not
effective. -/
example : ∃ F₀ F₁ F₂ : PrismaticFCrystal (PrismsOver.toPrism p (.of (ZMod p))),
    F₀.IsEffective ∧ F₁.IsEffective ∧ ¬F₂.IsEffective ∧ IsEmpty (F₀ ≅ F₁) := by
  let L := AwayIdeal (Prism.padicInt (p := p)).ideal
  let E : PrismaticFCrystal (PrismsOver.toPrism p (.of (ZMod p))) ⥤ OverPrism (DeltaRing.frobenius p ℤ_[p]) L :=
    PrismaticFCrystal.eval (PrismsOver.toPrism p (.of (ZMod p))) PrismsOver.padicInt
  have : E.IsEquivalence := isEquivalence_eval_padicInt
  let v : Lˣ := isUnit_algebraMap_padicInt.unit
  let R (u : Lˣ) := OverPrism.rankOne (DeltaRing.frobenius p ℤ_[p]) L u
  have hinj : Function.Injective (algebraMap ℤ_[p] L) := AwayIdeal.isAwayIdeal.injective fun n a ↦ AwayIdeal.eq_zero_of_mul_eq_zero n a
  have h0 (F : PrismaticFCrystal (PrismsOver.toPrism p (.of (ZMod p)))) : F.IsEffective ↔ (E.obj F).IsEffective :=
    FCrystal.isEffective_iff_eval PrismsOver.isInitialPadicInt F
  have hE (u : Lˣ) : (E.objPreimage (R u)).IsEffective ↔ (u : L) ∈ Set.range (algebraMap ℤ_[p] L) := by
    rw [h0, ← OverPrism.isEffective_rankOne_iff (DeltaRing.frobenius p ℤ_[p])]
    exact ⟨isEffective_of_iso (E.objObjPreimageIso (R u)), isEffective_of_iso (E.objObjPreimageIso (R u)).symm⟩
  refine ⟨E.objPreimage (R 1), E.objPreimage (R v), E.objPreimage (R v⁻¹), (hE _).mpr ⟨1, map_one _⟩, (hE _).mpr ⟨p, rfl⟩, fun h ↦ ?_,
    ⟨fun e ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := (hE _).mp h
    refine PadicInt.prime_p.not_isUnit (.of_mul_eq_one a (hinj ?_))
    rw [map_mul, ha, map_one]
    exact v.mul_inv
  · obtain ⟨a, ha⟩ := exists_of_iso_rankOne ((E.objObjPreimageIso (R 1)).symm ≪≫ E.mapIso e ≪≫ E.objObjPreimageIso (R v))
    rw [frobenius_padicInt, RingHom.id_apply, Units.val_one, mul_one] at ha
    have h1 : (p : ℤ_[p]) * a = 1 * a := hinj (by rw [map_mul, one_mul]; exact ha)
    exact PadicInt.prime_p.ne_one (a.isUnit.mul_right_cancel h1)

end FCrystal

end TauCeti
