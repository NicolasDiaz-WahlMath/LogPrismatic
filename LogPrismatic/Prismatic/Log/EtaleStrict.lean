/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.LocalStrict
public import LogPrismatic.Prismatic.Etale.Reduction
public import LogPrismatic.Prismatic.Log.SheafChangeOfChart

/-!
# A criterion for charts that agree étale locally

Let `(R, P) → (R', Q)` be a map of charts and `R' → E i` finitely many étale algebras such that `R' → ∏ E i` is faithfully flat. If
`(R, P) → (E i, Q)` is strict for all `i`, then the map of charts is locally strict in the sense of
`LogPrismatic.Prismatic.Log.SheafChangeOfChart` (`proofs.md`, step 1 of 8.11). So it induces an equivalence of the categories of log prisms.

## Main results

* `BoundedPrismCat.exists_isCover_lift_of_etale`: an étale cover of `R'` gives a cover of every bounded prism over `R'` by étale prisms.
* `isLocallyStrict_of_etale`: the criterion.
* `ChartedLogPrism.isEquivalence_restrict_of_etale`: **étale local independence of the chart**.

## Tau Ceti

There is no exact counterpart on the roadmaps. The nearest item is PrismaticCohomologyPartIV, §8.20.
-/

@[expose] public section

universe u

open CategoryTheory TensorProduct

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure

open EtalePrism (toPrism isFlat_map)

variable {p : ℕ} [Fact p.Prime]

/-- An ideal of `S` is the unit ideal if it is so after a faithfully flat base change that is given by finitely many algebras. -/
theorem _root_.Ideal.eq_top_of_map_tensorProduct {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Finite ι] (E : ι → Type*)
    [∀ i, CommRing (E i)] [∀ i, Algebra R (E i)] [Module.FaithfullyFlat R (∀ i, E i)] {J : Ideal S}
    (h : ∀ i, J.map (algebraMap S (S ⊗[R] E i)) = ⊤) : J = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  have h1 (i : ι) : Subsingleton ((S ⧸ J) ⊗[R] E i) := by
    let ψ : S ⊗[R] E i →ₐ[R] (S ⧸ J) ⊗[R] E i := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R J) (.id R _)
    have h2 : J.map (algebraMap S (S ⊗[R] E i)) ≤ RingHom.ker ψ := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
      change ψ (x ⊗ₜ 1) = 0
      rw [Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_tmul]
    refine subsingleton_of_zero_eq_one ?_
    rw [← map_one ψ]
    exact (RingHom.mem_ker.mp (h2 ((h i).ge trivial))).symm
  have h2 : Subsingleton ((S ⧸ J) ⊗[R] ∀ i, E i) := (TensorProduct.piRight R R (S ⧸ J) E).toEquiv.subsingleton
  have h3 : Subsingleton (S ⧸ J) := Module.FaithfullyFlat.rTensor_reflects_triviality R (∀ i, E i) (S ⧸ J)
  exact Ideal.Quotient.subsingleton_iff.mp h3

/-- **An étale cover of a ring gives a cover of every bounded prism over it** by étale prisms (`proofs.md`, step 1 of 8.11). -/
theorem BoundedPrismCat.exists_isCover_lift_of_etale (X : BoundedPrismCat.{u} p) {R : Type u} [CommRing R] (ρ : R →+* (reductionRing p).obj X)
    {ι : Type} [Finite ι] (E : ι → Type u) [∀ i, CommRing (E i)] [∀ i, Algebra R (E i)] [∀ i, Algebra.Etale R (E i)]
    [Module.FaithfullyFlat R (∀ i, E i)] : ∃ (Y : ι → BoundedPrismCat.{u} p) (f : ∀ i, X ⟶ Y i), isCover p (lift f) ∧ ∀ i, isEtale p (f i) ∧
      ∃ g : E i →+* (reductionRing p).obj (Y i), g.comp (algebraMap R (E i)) = ((reductionRing p).map (f i)).hom.comp ρ := by
  let S : Type u := X.obj ⧸ X.prism.adicIdeal
  let : Algebra R S := ρ.toAlgebra
  choose Y f hf e he using fun i ↦ exists_isEtale X (S ⊗[R] E i)
  refine ⟨Y, f, (isCover_lift_iff f).mpr ⟨fun i ↦ isEtale_le_isFlat _ (hf i), fun J hJ h ↦ ?_⟩, fun i ↦ ⟨hf i, ?_⟩⟩
  · have h1 : J.map (Ideal.Quotient.mk X.prism.adicIdeal) = ⊤ := Ideal.eq_top_of_map_tensorProduct (R := R) E fun i ↦ by
      have h2 : (algebraMap S (S ⊗[R] E i)).comp (Ideal.Quotient.mk X.prism.adicIdeal) =
          ((e i).toRingHom.comp (Ideal.Quotient.mk (Y i).prism.adicIdeal)).comp (toHom (f i)).toRingHom := RingHom.ext fun x ↦ (he i x).symm
      rw [Ideal.map_map, h2, ← Ideal.map_map, h i, Ideal.map_top]
    rw [← Ideal.comap_map_mk hJ, h1, Ideal.comap_top]
  · refine ⟨(e i).symm.toRingHom.comp (Algebra.TensorProduct.includeRight : E i →ₐ[R] S ⊗[R] E i).toRingHom, RingHom.ext fun x ↦ ?_⟩
    refine (e i).symm_apply_eq.mpr ?_
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ρ x)
    refine ((Algebra.TensorProduct.includeRight : E i →ₐ[R] S ⊗[R] E i).commutes x).trans ?_
    refine (IsScalarTower.algebraMap_apply R S (S ⊗[R] E i) x).trans ?_
    refine (congrArg (algebraMap S _) ha.symm).trans ((he i a).symm.trans (congrArg (e i) ?_))
    exact congrArg ((reductionRing p).map (f i)).hom ha

variable {R R' : CommRingCat.{u}} {P Q : Type u} [CommMonoid P] [CommMonoid Q] {θ : P →* R} {θ' : Q →* R'}
  {r : R ⟶ R'} {j : P →* Q} {w : θ'.comp j = (r.hom : R →* R').comp θ}

theorem Logification.bijective_map_congr {A M N : Type*} [CommRing A] [CommMonoid M] [CommMonoid N] {α α' : M →* A} {β β' : N →* A}
    (hα : α = α') (hβ : β = β') {f : M →* N} {w : β.comp f = (MonoidHom.id A).comp α} (H : Function.Bijective (map (.id A) f w))
    (w' : β'.comp f = (MonoidHom.id A).comp α') : Function.Bijective (map (.id A) f w') := by
  subst hα hβ
  exact H

/-- **A map of charts that is strict étale locally on `R'` is locally strict** (`proofs.md`, step 1 of 8.11). -/
theorem isLocallyStrict_of_etale [IsCancelMul Q] {ι : Type} [Finite ι] (E : ι → Type u) [∀ i, CommRing (E i)] [∀ i, Algebra R' (E i)]
    [∀ i, Algebra.Etale R' (E i)] [Module.FaithfullyFlat R' (∀ i, E i)] {w' : ∀ i, ((algebraMap R' (E i) : R' →* E i).comp θ').comp j =
      ((algebraMap R' (E i)).comp r.hom : R →* E i).comp θ}
    (H : ∀ i, IsStrict (α := θ) (β := (algebraMap R' (E i) : R' →* E i).comp θ') ((algebraMap R' (E i)).comp r.hom : R →* E i) j (w' i)) :
    IsLocallyStrict p w := fun S ↦ .of_exists_isCover fun B ↦ by
  let X := S.right
  let ρ : R' →+* (reductionRing p).obj X := (quotientToReduction X).comp S.structureMap
  obtain ⟨Y, f, hf, h1⟩ := exists_isCover_lift_of_etale X ρ E
  choose he g hg using h1
  let Y' (i : ι) : EtalePrism X := EtalePrism.mk (f i) (he i)
  let f' (i : ι) : X ⟶ Y i := (toPrism X).map (fromSelf (X := X) (Y' i))
  have hY : f' = f := funext fun i ↦ map_fromSelf_eq (Y' i)
  have hf' : isCover p (BoundedPrismCat.lift f') := hY ▸ hf
  choose D h k _ sq using fun i ↦ HasFlatPushouts.exists_isPushout (U := EtalePrism.toPrism X) (fromSelf (Y' i)) (fromSelf B)
    (isFlat_map _)
  refine ⟨ι, inferInstance, D, k, isCover_lift_of_isPushout sq hf', fun i ↦ ?_⟩
  let T := (EtalePrism.toPrism X).obj (D i)
  let g' : E i →+* (reductionRing p).obj T := ((reductionRing p).map ((EtalePrism.toPrism X).map (h i))).hom.comp (g i)
  have h2 (x : R') : g' (algebraMap R' (E i) x) = quotientToReduction T (((quotientRing p).map (D i).str).hom (S.structureMap x)) := by
    refine (congrArg ((reductionRing p).map ((EtalePrism.toPrism X).map (h i))).hom (RingHom.congr_fun (hg i) x)).trans ?_
    refine (ring_map_comp (𝒪 := reductionRing p) (f i) _ _).symm.trans (Eq.trans ?_ (quotientToReduction_map (D i).str _).symm)
    exact congrArg (fun a ↦ ((reductionRing p).map a).hom (ρ x)) (EtalePrism.str_map (h i))
  let q : (quotientRing p).obj T →* (reductionRing p).obj T := (quotientToReduction T).toMonoidHom
  have h3 : (q.comp ((const (𝒪 := quotientRing p) (X := X) (S.chart θ')).str (D i))).comp j =
      (MonoidHom.id _).comp (q.comp
        ((const (𝒪 := quotientRing p) (X := X) (((PrismsOver.restrict p r).obj S).chart θ)).str (D i))) :=
    MonoidHom.ext fun x ↦ congrArg (quotientToReduction T) (DFunLike.congr_fun
      (const_str_comp (𝒪 := quotientRing p) (X := X) (PrismsOver.chart_comp w S) (D i)) x)
  refine Logification.bijective_map_of_surjective (N := Q) (quotientToReduction_surjective T) (fun _ ↦ isUnit_of_isUnit_quotientToReduction) _ h3 ?_
  have h4 : (g'.toMonoidHom.comp ((algebraMap R' (E i) : R' →* E i).comp θ')).comp j =
      (MonoidHom.id _).comp (g'.toMonoidHom.comp (((algebraMap R' (E i)).comp r.hom : R →* E i).comp θ)) :=
    MonoidHom.ext fun x ↦ congrArg g' (DFunLike.congr_fun (w' i) x)
  exact Logification.bijective_map_congr (MonoidHom.ext fun x ↦ h2 _) (MonoidHom.ext fun x ↦ h2 _) (IsStrict.map_ring (H i) g'.toMonoidHom h4) h3

/-- **Étale local independence of the chart** (`proofs.md`, 8.11): charts whose associated log rings agree étale locally on `R` give equivalent
categories of log prisms. By `ChartedLogPrism.restrict_comp_toPrismsOver` the equivalence is compatible with the maps to prisms, so that
covers, crystals and F-crystals correspond. -/
theorem ChartedLogPrism.isEquivalence_restrict_of_etale [IsIso r] [IsCancelMul P] [IsCancelMul Q] {ι : Type} [Finite ι] (E : ι → Type u)
    [∀ i, CommRing (E i)] [∀ i, Algebra R' (E i)] [∀ i, Algebra.Etale R' (E i)] [Module.FaithfullyFlat R' (∀ i, E i)]
    {w' : ∀ i, ((algebraMap R' (E i) : R' →* E i).comp θ').comp j = ((algebraMap R' (E i)).comp r.hom : R →* E i).comp θ}
    (H : ∀ i, IsStrict (α := θ) (β := (algebraMap R' (E i) : R' →* E i).comp θ') ((algebraMap R' (E i)).comp r.hom : R →* E i) j (w' i)) :
    (ChartedLogPrism.restrict (p := p) w).IsEquivalence :=
  isEquivalence_restrict_of_isLocallyStrict w (isLocallyStrict_of_etale E H)

end TauCeti
