/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.CechExact
public import LogPrismatic.Crystal.Away
public import LogPrismatic.Crystal.Quotient
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# The quotients `F / I ^ k` and the localization `F[1/I]` of a crystal

Let `F` be a crystal and `I X` compatible ideals of the rings `𝒪 X`. We define the crystal `X ↦ F X / I X ^ k F X` and show that the Čech complexes
of `F / I ^ k` and `F[1/I]` are exact if those of `F` are and the values are complete (`proofs.md`, 10.4 (c) and (d)).

## Main definitions

* `IdealOn.pow`: the ideals `I X ^ k`.
* `OModule.quotientBy`: the module `X ↦ F X / I X F X` over `𝒪`.

## Main results

* `OModule.IsCrystal.quotientBy`: the quotient of a crystal is a crystal.
* `isAdicComplete_quotient_of_finite_projective`: completeness of `M / I M`.
* `OModule.IsVectorBundle.isResolution_quotientBy`, `PushoutNerve.IsResolution.baseChange_away`: exactness.

## Tau Ceti

Roadmap PrismaticCohomology, §1.2 and Part III, §§7.1, 7.4.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

/-! ### One module -/

section Module

variable {A : Type*} [CommRing A] {I J : Ideal A}

private theorem smodEq_map {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (s : M →ₗ[A] N) {n : ℕ} {x y : M}
    (hx : x ≡ y [SMOD (J ^ n • ⊤ : Submodule A M)]) : s x ≡ s y [SMOD (J ^ n • ⊤ : Submodule A N)] := by
  refine (hx.map s).mono ?_
  rw [Submodule.map_smul'']
  exact smul_mono_right _ le_top

/-- A direct summand of a complete module is complete. -/
theorem isAdicComplete_of_retract {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [h : IsAdicComplete J N]
    (s : M →ₗ[A] N) (r : N →ₗ[A] M) (hrs : ∀ m, r (s m) = m) : IsAdicComplete J M := by
  refine { haus' := fun x hx ↦ ?_, prec' := fun f hf ↦ ?_ }
  · rw [← hrs x, h.haus' (s x) fun n ↦ ?_, map_zero]
    have := smodEq_map s (hx n)
    rwa [map_zero] at this
  · obtain ⟨L, hL⟩ := h.prec' (fun n ↦ s (f n)) fun hmn ↦ smodEq_map s (hf hmn)
    refine ⟨r L, fun n ↦ ?_⟩
    have := smodEq_map r (hL n)
    rwa [hrs] at this

/-- **Completeness of `M / I M`** for a finite projective module `M`, if `A / I` is complete. -/
theorem isAdicComplete_quotient_of_finite_projective [IsAdicComplete J (A ⧸ I)] (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Projective A M] : IsAdicComplete J (M ⧸ (I • ⊤ : Submodule A M)) := by
  obtain ⟨n, r, hr⟩ := Module.Finite.exists_fin' A M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property r LinearMap.id hr
  have hs (m : M) : r (s m) = m := LinearMap.congr_fun hs m
  let s' : (M ⧸ (I • ⊤ : Submodule A M)) →ₗ[A] (Fin n → A ⧸ I) := Submodule.liftQ _
    (LinearMap.pi fun i ↦ I.mkQ ∘ₗ LinearMap.proj i ∘ₗ s) (Submodule.smul_le.mpr fun a ha m _ ↦ by
      rw [LinearMap.mem_ker]
      funext i
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      change s (a • m) i ∈ I
      rw [map_smul]
      exact I.mul_mem_right _ ha)
  let r' : (Fin n → A ⧸ I) →ₗ[A] (M ⧸ (I • ⊤ : Submodule A M)) := ∑ i, (Submodule.liftQ I (LinearMap.toSpanSingleton A _
    (Submodule.Quotient.mk (r (Pi.single i 1)))) fun a ha ↦ by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul ha trivial) ∘ₗ LinearMap.proj i
  refine isAdicComplete_of_retract s' r' fun m ↦ ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have h1 : r' (s' (Submodule.Quotient.mk m)) = ∑ i, s m i • Submodule.Quotient.mk (r (Pi.single i 1)) := LinearMap.sum_apply _ _ _
  have h2 : r (s m) = ∑ i, s m i • r (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single (s m), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h1]
  refine (map_sum (Submodule.mkQ (I • ⊤ : Submodule A M)) (fun i ↦ s m i • r (Pi.single i 1)) Finset.univ).symm.trans ?_
  rw [← h2, hs]
  rfl

/-- The quotients `M / I M` and base change. -/
theorem IsBaseChangeMap.quotient {B : Type*} [CommRing B] {φ : A →+* B} {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    {l : M →ₛₗ[φ] N} (hl : IsBaseChangeMap φ l) {J : Ideal B} (hJ : I.map φ = J)
    {l' : (M ⧸ (I • ⊤ : Submodule A M)) →ₛₗ[φ] (N ⧸ (J • ⊤ : Submodule B N))}
    (h : ∀ m, l' (Submodule.Quotient.mk m) = Submodule.Quotient.mk (l m)) : IsBaseChangeMap φ l' := by
  let q := Pullback.map φ (Submodule.mkQ (I • ⊤ : Submodule A M))
  have hq : Function.Surjective q := Pullback.map_surjective φ (Submodule.mkQ_surjective _)
  have h1 (z : Pullback φ M) : Pullback.lift l' (q z) = Submodule.Quotient.mk (hl.equiv z) := by
    refine LinearMap.congr_fun (f := Pullback.lift l' ∘ₗ q) (g := Submodule.mkQ _ ∘ₗ hl.equiv.toLinearMap) (Pullback.hom_ext fun m ↦ ?_) z
    change Pullback.lift l' (q (Pullback.mk φ M m)) = Submodule.Quotient.mk (hl.equiv (Pullback.mk φ M m))
    rw [Pullback.map_mk, Pullback.lift_mk, hl.equiv_mk]
    exact h m
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hq z
    rw [h1, Submodule.Quotient.mk_eq_zero] at hz
    have h2 : z ∈ (J • ⊤ : Submodule B (Pullback φ M)) := by
      have h3 := Submodule.mem_map_of_mem (f := hl.equiv.symm.toLinearMap) hz
      rw [Submodule.map_smul''] at h3
      have h4 := smul_mono_right J (le_top (a := (⊤ : Submodule B N).map hl.equiv.symm.toLinearMap)) h3
      rwa [LinearEquiv.coe_toLinearMap, hl.equiv.symm_apply_apply] at h4
    have h5 : I.map φ ≤ (⊤ : Submodule B (Pullback φ (M ⧸ (I • ⊤ : Submodule A M)))).annihilator := Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
      refine Submodule.mem_annihilator.mpr fun x _ ↦ ?_
      induction x using Pullback.induction with
      | smul_mk b m =>
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        rw [smul_comm, ← Pullback.mk_smul, ← Submodule.Quotient.mk_smul,
          (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha trivial), map_zero, smul_zero]
      | add x y hx hy => rw [smul_add, hx trivial, hy trivial, add_zero]
    have h6 : (J • ⊤ : Submodule B (Pullback φ M)) ≤ q.ker := Submodule.smul_le.mpr fun b hb x _ ↦ by
      rw [LinearMap.mem_ker, map_smul]
      exact Submodule.mem_annihilator.mp (h5 (hJ ▸ hb)) _ trivial
    exact h6 h2
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨q (hl.equiv.symm y), by rw [h1, LinearEquiv.apply_symm_apply]⟩

end Module

universe u v w

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 : 𝒟 ⥤ CommRingCat.{u}}

/-- The powers of compatible ideals. -/
def IdealOn.pow (I : IdealOn 𝒪) (k : ℕ) : IdealOn 𝒪 where
  ideal X := I.ideal X ^ k
  map_ideal f := I.map_pow f k

namespace OModule

/-- The module `X ↦ F X / I X F X`. -/
def quotientBy (F : OModule 𝒪) (I : IdealOn 𝒪) : OModule 𝒪 where
  obj X := F.obj X ⧸ (I.ideal X • ⊤ : Submodule (𝒪.obj X) (F.obj X))
  map {X Y} a := Submodule.mapQ _ _ (F.map a) (Submodule.smul_le.mpr fun b hb x _ ↦ by
    rw [Submodule.mem_comap, map_smulₛₗ]
    exact Submodule.smul_mem_smul ((I.map_ideal a).le (Ideal.mem_map_of_mem _ hb)) trivial)
  map_id X x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (F.map_id X x)
  map_comp a b x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (F.map_comp a b x)

variable {F : OModule 𝒪}

/-- The quotient of a crystal is a crystal. -/
theorem IsCrystal.quotientBy (hF : IsCrystal 𝒪 F) (I : IdealOn 𝒪) : IsCrystal 𝒪 (F.quotientBy I) := fun _ _ a ↦
  (hF a).quotient (I.map_ideal a) fun _ ↦ rfl

variable {J : IdealOn 𝒪} {K : MorphismProperty 𝒟} (HK : IsAdicCoverClass J K)

include HK in
/-- **The Čech complex of a crystal with complete values is exact.** -/
theorem IsCrystal.isResolution_of_isAdicComplete (hF : IsCrystal 𝒪 F) [∀ X, IsAdicComplete (J.ideal X) (F.obj X)] {X Y : 𝒟} {f : X ⟶ Y}
    (hf : K f) (T : PushoutNerve f) (hT : ∀ n, K (T.base n)) : T.IsResolution F.toAb :=
  (reductions J F).isResolution HK ((hF.restrict _).baseChange J.toTruncate) hf T hT

/-- The quotients `F / I` of a vector bundle are complete if the rings `𝒪 X / I X` are. -/
theorem IsVectorBundle.isAdicComplete_quotientBy (hF : F.IsVectorBundle) (I : IdealOn 𝒪) {X : 𝒟} [IsAdicComplete (J.ideal X) (𝒪.obj X ⧸ I.ideal X)] :
    IsAdicComplete (J.ideal X) ((F.quotientBy I).obj X) :=
  have := hF.finite X
  have := hF.projective X
  isAdicComplete_quotient_of_finite_projective (F.obj X)

include HK in
/-- **The Čech complex of `F / I` is exact** for a vector bundle `F`, if the rings `𝒪 X / I X` are complete (`proofs.md`, 10.4 (c)). -/
theorem IsVectorBundle.isResolution_quotientBy (hF : F.IsVectorBundle) (I : IdealOn 𝒪) [∀ X, IsAdicComplete (J.ideal X) (𝒪.obj X ⧸ I.ideal X)]
    {X Y : 𝒟} {f : X ⟶ Y} (hf : K f) (T : PushoutNerve f) (hT : ∀ n, K (T.base n)) : T.IsResolution (F.quotientBy I).toAb :=
  have (X : 𝒟) : IsAdicComplete (J.ideal X) ((F.quotientBy I).obj X) := hF.isAdicComplete_quotientBy I
  (hF.isCrystal.quotientBy I).isResolution_of_isAdicComplete HK hf T hT

end OModule

/-! ### The localization -/

section Away

variable {L : 𝒟 ⥤ CommRingCat.{u}} {α : 𝒪 ⟶ L} {I : IdealOn 𝒪}

/-- The ring `𝒪 Y [1/I]` is the tensor product of `𝒪 X [1/I]` and `𝒪 Y`. -/
theorem IdealOn.IsAway.isPushout (hα : I.IsAway α) {X Y : 𝒟} (a : X ⟶ Y) : IsPushout (α.app X) (𝒪.map a) (L.map a) (α.app Y) := by
  have top {C : CommRingCat.{u}} (k : 𝒪.obj Y ⟶ C) (l : L.obj X ⟶ C) (h : α.app X ≫ l = 𝒪.map a ≫ k) : (I.ideal Y).map k.hom = ⊤ := by
    have h1 : k.hom.comp (𝒪.map a).hom = l.hom.comp (α.app X).hom := congrArg CommRingCat.Hom.hom h.symm
    rw [← I.map_ideal a, Ideal.map_map, h1, ← Ideal.map_map, (hα X).map_eq_top, Ideal.map_top]
  refine ⟨⟨(α.naturality a).symm⟩, ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s ↦ CommRingCat.ofHom
    ((hα Y).existsUnique_lift s.inr.hom (top s.inr s.inl s.condition)).choose) (fun s ↦ ?_) (fun s ↦ ?_) fun s m h1 h2 ↦ ?_⟩⟩
  · have h3 := ((hα Y).existsUnique_lift s.inr.hom (top s.inr s.inl s.condition)).choose_spec.1
    have h4 : s.inl.hom.comp (α.app X).hom = s.inr.hom.comp (𝒪.map a).hom := congrArg CommRingCat.Hom.hom s.condition
    refine CommRingCat.hom_ext (((hα X).existsUnique_lift (s.inl.hom.comp (α.app X).hom) (by
      rw [← Ideal.map_map, (hα X).map_eq_top, Ideal.map_top])).unique ?_ rfl)
    change (RingHom.comp _ (L.map a).hom).comp _ = _
    rw [RingHom.comp_assoc, naturality_hom, ← RingHom.comp_assoc]
    exact (congrArg (fun k ↦ RingHom.comp k (𝒪.map a).hom) h3).trans h4.symm
  · exact CommRingCat.hom_ext ((hα Y).existsUnique_lift s.inr.hom (top s.inr s.inl s.condition)).choose_spec.1
  · exact CommRingCat.hom_ext (((hα Y).existsUnique_lift s.inr.hom (top s.inr s.inl s.condition)).choose_spec.2 _ (congrArg CommRingCat.Hom.hom h2))

/-- **The Čech complex of `F[1/I]` is exact** if that of `F` is (`proofs.md`, 10.4 (d)). -/
theorem PushoutNerve.IsResolution.baseChange_away (hα : I.IsAway α) {F : OModule 𝒪} {X Y : 𝒟} {f : X ⟶ Y} {T : PushoutNerve f}
    (h : T.IsResolution F.toAb) : T.IsResolution ((OModule.baseChange α).obj F).toAb := by
  have hw (n : ℕ) : (α.app (T.obj n)).hom.comp (𝒪.map (T.base n)).hom = (L.map (T.base n)).hom.comp (α.app X).hom :=
    (naturality_hom α (T.base n)).symm
  refine PushoutNerve.IsResolution.baseChange (T' := T) T F (F.toBaseChange α X) (F.isBaseChangeMap_toBaseChange α X)
    (fun n ↦ Restrict.map (hw n) (F.toBaseChange α (T.obj n)))
    (fun n ↦ IsBaseChangeMap.of_isPushout (hα.isPushout (T.base n)) (hw n) (F.isBaseChangeMap_toBaseChange α _))
    (fun x ↦ F.toBaseChange_map α (T.base 0) x) (fun n x ↦ ?_) (hα X).flat h
  let φ : F.toAb ⟶ ((OModule.baseChange α).obj F).toAb :=
    { app := fun Z ↦ AddCommGrpCat.ofHom (F.toBaseChange α Z).toAddMonoidHom
      naturality := fun Z Z' a ↦ by ext x; exact F.toBaseChange_map α a x }
  exact (congrArg (F.toBaseChange α _) (T.linearD_apply F x)).trans ((CechNerve.d_naturality T φ x).symm.trans (T.linearD_apply _ _).symm)

end Away

end TauCeti
