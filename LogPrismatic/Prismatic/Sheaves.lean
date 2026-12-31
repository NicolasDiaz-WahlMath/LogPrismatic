/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Quotient
public import LogPrismatic.Prismatic.PrismaticCrystal
public import LogPrismatic.Prismatic.PrismsOver

/-!
# Crystals are sheaves for the flat topology

Let `U : 𝒞 ⥤ BoundedPrismCat p` be a functor that has pushouts along flat maps and preserves finite products, for example `𝒞 = 𝒫(R)`. Then
crystals over `X ↦ A_X / K_X ^ n`, where `K_X = (p) + I_X`, and prismatic crystals in vector bundles are sheaves on `𝒞ᵒᵖ` for the flat topology. So
are the functors `X ↦ A_X`, `X ↦ A_X / K_X ^ n` and `X ↦ A_X / I_X` (`proofs.md`, 5.5 (c), 5.7 (c) and 5.9).

## Main definitions

* `OModule.CommutesWithProducts`: the property of a module over `𝒪` of commuting with finite products.

## Main results

* `OModule.IsCrystal.commutesWithProducts`: crystals commute with finite products if `𝒪` does.
* `PrismaticVectorBundle.isSheaf_flatTopology`, `isSheaf_flatTopology_of_isCrystal_level`: crystals are sheaves.
* `isSheaf_ring`, `isSheaf_level`, `isSheaf_quotient`: the structure sheaves.

## Tau Ceti

Roadmap PrismaticCohomology, §1.2, and Part III, §7.2.
-/

public section

universe u v w

open CategoryTheory Limits

namespace TauCeti

variable {𝒞 : Type w} [Category.{v} 𝒞] {𝒪 : 𝒞 ⥤ CommRingCat.{u}}

namespace OModule

/-- The underlying functor to types. -/
@[expose] def toType (M : OModule 𝒪) : 𝒞 ⥤ Type u where
  obj X := M.obj X
  map a := ↾(M.map a)
  map_id X := by ext x; exact M.map_id _ x
  map_comp a b := by ext x; exact M.map_comp _ _ x

/-- The module `M` commutes with finite products. -/
@[expose] def CommutesWithProducts (M : OModule 𝒪) : Prop :=
  ∀ {ι : Type} [Finite ι] {X : ι → 𝒞} {P : 𝒞} (π : ∀ i, P ⟶ X i), Nonempty (IsLimit (Fan.mk P π)) →
    Function.Bijective fun (y : M.obj P) i ↦ M.map (π i) y

section Product

variable {A : Type*} [CommRing A] {ι : Type} [Finite ι] {B : ι → Type*} [∀ i, CommRing (B i)] {f : ∀ i, A →+* B i}

omit [Finite ι] in
theorem exists_idempotents [DecidableEq ι] (h : Function.Bijective fun a i ↦ f i a) : ∃ e : ι → A, ∀ i j, f j (e i) = if i = j then 1 else 0 := by
  choose e he using fun i ↦ h.2 fun j ↦ if i = j then 1 else 0
  exact ⟨e, fun i j ↦ congrFun (he i) j⟩

omit [Finite ι] in
theorem surjective_of_bijective_pi (h : Function.Bijective fun a i ↦ f i a) (i : ι) : Function.Surjective (f i) := fun b ↦ by
  classical
  obtain ⟨a, ha⟩ := h.2 (Pi.single i b)
  exact ⟨a, (congrFun ha i).trans (Pi.single_eq_same i b)⟩

/-- The base changes of a module to the factors of a product of rings. -/
theorem bijective_of_isBaseChangeMap (h : Function.Bijective fun a i ↦ f i a) {M : Type*} [AddCommGroup M] [Module A M] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (B i) (N i)] {l : ∀ i, M →ₛₗ[f i] N i} (hl : ∀ i, IsBaseChangeMap (f i) (l i)) :
    Function.Bijective fun m i ↦ l i m := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := exists_idempotents h
  have h1 : ∑ i, e i = 1 := h.1 (funext fun j ↦ by simp [he])
  refine ⟨fun x y hxy ↦ sub_eq_zero.mp ?_, fun y ↦ ?_⟩
  · rw [← one_smul A (x - y), ← h1, Finset.sum_smul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h2 : Pullback.mk (f i) M (x - y) = 0 := (hl i).1 (by
      rw [Pullback.lift_mk, map_zero, map_sub, sub_eq_zero]
      exact congrFun hxy i)
    refine Submodule.smul_induction_on (p := fun z ↦ e i • z = 0) ((Pullback.mk_eq_zero_iff (surjective_of_bijective_pi h i)).mp h2)
      (fun a ha z _ ↦ ?_) fun z z' hz hz' ↦ by rw [smul_add, hz, hz', add_zero]
    have h3 : e i * a = 0 := h.1 (funext fun j ↦ by
      by_cases hij : i = j
      · subst hij; simp [show f i a = 0 from ha]
      · simp [he, hij])
    rw [← mul_smul, h3, zero_smul]
  · have h2 (i : ι) : ∃ m, l i m = y i := by
      obtain ⟨z, hz⟩ := (hl i).2 (y i)
      obtain ⟨m, rfl⟩ := Pullback.mk_surjective (surjective_of_bijective_pi h i) z
      exact ⟨m, (Pullback.lift_mk _ m).symm.trans hz⟩
    choose m hm using h2
    refine ⟨∑ i, e i • m i, funext fun j ↦ ?_⟩
    simp [he, hm]

/-- An element of a product of rings lies in an ideal if its components lie in the images of the ideal. -/
theorem mem_of_forall_mem_map (h : Function.Bijective fun a i ↦ f i a) (I : Ideal A) {a : A} (ha : ∀ i, f i a ∈ I.map (f i)) : a ∈ I := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := exists_idempotents h
  choose b hb hb' using fun i ↦ (Ideal.mem_map_iff_of_surjective _ (surjective_of_bijective_pi h i)).mp (ha i)
  have h1 : a = ∑ i, e i * b i := h.1 (funext fun j ↦ by simp [he, hb'])
  rw [h1]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (hb i)

end Product

/-- **Crystals commute with finite products** if `𝒪` does. -/
theorem IsCrystal.commutesWithProducts {M : OModule 𝒪} (hM : IsCrystal 𝒪 M) (h𝒪 : (unit 𝒪).CommutesWithProducts) :
    M.CommutesWithProducts := fun {_ _ _ P} π hπ ↦
  have h : Function.Bijective fun (a : 𝒪.obj P) i ↦ (𝒪.map (π i)).hom a := h𝒪 π hπ
  bijective_of_isBaseChangeMap h fun i ↦ hM (π i)

/-- The quotients of `𝒪` by the powers of compatible ideals commute with finite products if `𝒪` does. -/
theorem commutesWithProducts_level (J : IdealOn 𝒪) (n : ℕ) (h𝒪 : (unit 𝒪).CommutesWithProducts) :
    (unit (J.level n)).CommutesWithProducts := fun {ι _ X P} π hπ ↦ by
  have h : Function.Bijective fun (a : 𝒪.obj P) i ↦ (𝒪.map (π i)).hom a := h𝒪 π hπ
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := J.ideal P ^ n) (x : 𝒪.obj P ⧸ J.ideal P ^ n)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := J.ideal P ^ n) (y : 𝒪.obj P ⧸ J.ideal P ^ n)
    refine Ideal.Quotient.eq.mpr (mem_of_forall_mem_map h (J.ideal P ^ n) fun i ↦ ?_)
    rw [J.map_pow, map_sub]
    exact Ideal.Quotient.eq.mp (congrFun hxy i)
  · choose y' hy' using fun i ↦ Ideal.Quotient.mk_surjective (I := J.ideal (X i) ^ n) (y i : 𝒪.obj (X i) ⧸ J.ideal (X i) ^ n)
    obtain ⟨x, hx⟩ := h.2 y'
    exact ⟨Ideal.Quotient.mk _ x, funext fun i ↦ (congrArg (Ideal.Quotient.mk _) (congrFun hx i)).trans (hy' i)⟩

end OModule

/-- An ideal that kills a module does not matter for completeness. -/
theorem isAdicComplete_sup {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {J I : Ideal A} (hI : I • (⊤ : Submodule A M) = ⊥)
    (h : IsAdicComplete J M) : IsAdicComplete (J ⊔ I) M := by
  have h1 (n : ℕ) : (J ⊔ I) ^ n • (⊤ : Submodule A M) = J ^ n • ⊤ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_smul, ih, mul_smul, Submodule.sup_smul,
        eq_bot_iff.mpr ((smul_mono_right I (le_top : J ^ n • (⊤ : Submodule A M) ≤ ⊤)).trans hI.le), sup_bot_eq]
  refine { haus' := fun x hx ↦ h.haus' x fun n ↦ h1 n ▸ hx n, prec' := fun f hf ↦ ?_ }
  obtain ⟨L, hL⟩ := h.prec' f fun {m n} hmn ↦ h1 m ▸ hf hmn
  exact ⟨L, fun n ↦ (h1 n).symm ▸ hL n⟩

theorem IdealOn.isAdicComplete_quotient (I : IdealOn 𝒪) {X : 𝒞} {J : Ideal (𝒪.obj X)} (h : IsAdicComplete J (𝒪.obj X ⧸ I.ideal X)) :
    IsAdicComplete (J ⊔ I.ideal X) (I.quotient.obj X) := by
  refine isAdicComplete_sup (eq_bot_iff.mpr (Submodule.smul_le.mpr fun a ha y _ ↦ ?_)) h
  obtain ⟨y, rfl⟩ := I.toQuotient_surjective X y
  rw [← map_smul]
  exact I.toQuotient_eq_zero_iff.mpr (Ideal.mul_mem_right _ _ ha)

open BoundedPrismCat OModule

variable {p : ℕ} [Fact p.Prime] {U : 𝒞 ⥤ BoundedPrismCat.{u} p}

/-- The functor `X ↦ A_X` commutes with finite products. -/
theorem commutesWithProducts_ring [PreservesFiniteProducts U] : (unit (U ⋙ ring p)).CommutesWithProducts := fun {ι _ X P} π ⟨hπ⟩ ↦ by
  have h1 : IsLimit (Fan.mk (U.obj P) fun i ↦ U.map (π i)) := isLimitFanMkObjOfIsLimit U _ _ hπ
  let e : U.obj P ≅ pi (U.obj ∘ X) := h1.conePointUniqueUpToIso (isLimitPi (U.obj ∘ X))
  have h2 : Function.Bijective ((ring p).map e.hom).hom := ConcreteCategory.bijective_of_isIso ((ring p).map e.hom)
  refine (?_ : (fun y i ↦ (unit (U ⋙ ring p)).map (π i) y) = ((ring p).map e.hom).hom) ▸ h2
  funext y i
  have h3 : e.hom ≫ proj (U.obj ∘ X) i = U.map (π i) := h1.conePointUniqueUpToIso_hom_comp (isLimitPi (U.obj ∘ X)) ⟨i⟩
  exact RingHom.congr_fun ((congrArg (fun k ↦ ((ring p).map k).hom) h3.symm).trans (hom_comp (𝒪 := ring p) _ _).symm) y

/-- A module that satisfies the sheaf condition for covers and commutes with finite products is a sheaf for the flat topology. -/
theorem OModule.isSheaf_flatTopology [HasFlatPushouts U] [HasFiniteProducts 𝒞] [PreservesFiniteProducts U] [HasEpiProjections U] {M : OModule 𝒪}
    (hM : M.IsSheaf (prismCover U)) (hM' : M.CommutesWithProducts) : Presieve.IsSheaf (flatTopology U) M.presheaf :=
  (isSheaf_flatTopology_iff (U := U) (G := M.toType)).mpr ⟨hM', fun f hf ↦ hM f hf⟩

variable (U) [HasFlatPushouts U] [HasFiniteProducts 𝒞] [PreservesFiniteProducts U] [HasEpiProjections U]

/-- **Crystals modulo `K ^ n` are sheaves** for the flat topology (`proofs.md`, 5.7 (c)). -/
theorem isSheaf_flatTopology_of_isCrystal_level (n : ℕ) {M : OModule (((adicIdeal p).restrict U).level n)} (hM : IsCrystal _ M) :
    Presieve.IsSheaf (flatTopology U) M.presheaf :=
  isSheaf_flatTopology (hM.isSheaf ((isAdicCoverClass_prismCover U).level n))
    (hM.commutesWithProducts (commutesWithProducts_level _ n commutesWithProducts_ring))

/-- **Prismatic crystals in vector bundles are sheaves** for the flat topology (`proofs.md`, 5.9). -/
theorem PrismaticVectorBundle.isSheaf_flatTopology (F : PrismaticVectorBundle U) : Presieve.IsSheaf (flatTopology U) F.obj.presheaf :=
  OModule.isSheaf_flatTopology (F.property.isSheaf (isAdicCoverClass_prismCover U))
    (F.property.isCrystal.commutesWithProducts commutesWithProducts_ring)

/-- The functor `X ↦ A_X / K_X ^ n` is a sheaf (`proofs.md`, 5.5 (c)). -/
theorem isSheaf_level (n : ℕ) : Presieve.IsSheaf (flatTopology U) (unit (((adicIdeal p).restrict U).level n)).presheaf :=
  isSheaf_flatTopology_of_isCrystal_level U n isCrystal_unit

/-- **The structure sheaf** `X ↦ A_X` (`proofs.md`, 5.5 (c)). -/
theorem isSheaf_ring : Presieve.IsSheaf (flatTopology U) (unit (U ⋙ ring p)).presheaf :=
  PrismaticVectorBundle.isSheaf_flatTopology U ⟨unit _, isVectorBundle_unit⟩

/-- **The sheaf** `X ↦ A_X / I_X` (`proofs.md`, 5.5 (c)). -/
theorem isSheaf_quotient : Presieve.IsSheaf (flatTopology U) ((prismIdeal p).restrict U).quotient.presheaf := by
  have hF := ((prismIdeal p).restrict U).isCrystal_quotient
  have (X : 𝒞) : IsAdicComplete (((adicIdeal p).restrict U).ideal X) (((prismIdeal p).restrict U).quotient.obj X) := by
    have h := (U.obj X).isBounded_prism.isAdicComplete_quotient_ideal_pow 1
    rw [pow_one] at h
    exact ((prismIdeal p).restrict U).isAdicComplete_quotient h
  exact isSheaf_flatTopology ((reductions _ _).isSheaf (isAdicCoverClass_prismCover U) ((hF.restrict _).baseChange _))
    (hF.commutesWithProducts commutesWithProducts_ring)

end TauCeti
