/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Maps from affine schemes, étale locally

Every map from an affine scheme `Spec A` to a scheme `Q` factors through affine open subschemes of `Q`, after passing to a finite étale cover of `Spec A`
(we can take localizations of `A`). We state this in terms of rings, for the constructions of étale points (`proofs.md`, 11.11 and 11.13).

## Main results

* `Ideal.eq_top_of_localization`: localizations at elements that generate the unit ideal are a cover, in terms of ideals.
* `AlgebraicGeometry.Scheme.exists_etaleCover_factor`: the factorization.

## Tau Ceti

Suitable for Mathlib.
-/

@[expose] public section

universe u

open CategoryTheory

/-- The localizations at elements that generate the unit ideal are a covering, in terms of ideals. -/
theorem Ideal.eq_top_of_localization {A : Type u} [CommRing A] {ι : Type*} {x : ι → A} (hx : Ideal.span (Set.range x) = ⊤) {B : ι → Type u}
    [∀ i, CommRing (B i)] (g : ∀ i, A →+* B i) (e : ∀ i, B i ≃+* Localization.Away (x i)) (he : ∀ i a, e i (g i a) = algebraMap _ _ a) (J : Ideal A)
    (hJ : ∀ i, J.map (g i) = ⊤) : J = ⊤ := by
  by_contra h
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J h
  obtain ⟨i, hi⟩ : ∃ i, x i ∉ m := by
    by_contra! h1
    exact hm.ne_top (top_le_iff.mp (hx ▸ Ideal.span_le.mpr (Set.range_subset_iff.mpr h1)))
  have h2 := (IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (x i)) (Localization.Away (x i)) m hm.isPrime
    ((Ideal.disjoint_powers_iff_notMem _ hm.isPrime.isRadical).mpr hi)).ne_top
  have h3 : (e i : B i →+* _).comp (g i) = algebraMap A (Localization.Away (x i)) := RingHom.ext (he i)
  refine h2 (top_le_iff.mp (.trans ?_ (Ideal.map_mono hJm)))
  rw [← h3, ← Ideal.map_map, hJ i, Ideal.map_top]

namespace AlgebraicGeometry.Scheme

/-- **Maps from affine schemes factor through the members of an open cover, étale locally.** -/
theorem exists_etaleCover_range_subset {A : CommRingCat.{u}} {Q : Scheme.{u}} (q : Spec A ⟶ Q) {κ : Type*} (U : κ → Q.Opens) (hU : ⨆ k, U k = ⊤) :
    ∃ (ι : Type) (_ : Finite ι) (B : ι → CommRingCat.{u}) (b : ∀ i, A ⟶ B i), (∀ i, (b i).hom.Etale) ∧
      (∀ J : Ideal A, (∀ i, J.map (b i).hom = ⊤) → J = ⊤) ∧ ∀ i, ∃ k, Set.range (Spec.map (b i) ≫ q) ⊆ (U k : Set Q) := by
  let s : Set A := {x | ∃ k, ∀ y : Spec A, x ∉ PrimeSpectrum.asIdeal y → q y ∈ U k}
  have hs (y : Spec A) : ∃ x ∈ s, x ∉ PrimeSpectrum.asIdeal y := by
    obtain ⟨k, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp (hU ▸ TopologicalSpace.Opens.mem_top (q y))
    obtain ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, h1, h2⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open (show y ∈ (q ⁻¹ᵁ U k : Set _) from hy) (q ⁻¹ᵁ U k).2
    exact ⟨x, ⟨k, fun z hz ↦ h2 hz⟩, h1⟩
  have hs' : Ideal.span s = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨x, hx, hx'⟩ := hs ⟨m, hm.isPrime⟩
    exact hx' (hsm (Ideal.subset_span hx))
  obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).mp hs'
  let x (j : Fin t.card) : A := (t.equivFin.symm j).1
  have hx (j : Fin t.card) : x j ∈ s := hts (t.equivFin.symm j).2
  let b (i : Fin t.card) : A ⟶ .of (Localization.Away (x i)) := CommRingCat.ofHom (algebraMap _ _)
  refine ⟨Fin t.card, inferInstance, _, b, fun i ↦ ?_, fun J hJ ↦ ?_, fun i ↦ ?_⟩
  · exact RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (x i))
  · refine Ideal.eq_top_of_localization (x := x) ?_ (fun i ↦ (b i).hom) (fun i ↦ .refl _) (fun i a ↦ rfl) J hJ
    rw [show x = Subtype.val ∘ t.equivFin.symm from rfl, t.equivFin.symm.surjective.range_comp, Subtype.range_coe]
    exact ht
  · obtain ⟨k, hk⟩ := hx i
    refine ⟨k, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hk _ fun h ↦ (PrimeSpectrum.isPrime y).ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit (x i)))

/-- **Maps from affine schemes factor through affine open subschemes, étale locally.** -/
theorem exists_etaleCover_factor {A : CommRingCat.{u}} {Q : Scheme.{u}} (q : Spec A ⟶ Q) :
    ∃ (ι : Type) (_ : Finite ι) (B : ι → CommRingCat.{u}) (b : ∀ i, A ⟶ B i) (E : ι → CommRingCat.{u}) (j : ∀ i, Spec (E i) ⟶ Q) (r : ∀ i, E i ⟶ B i),
      (∀ i, (b i).hom.Etale) ∧ (∀ J : Ideal A, (∀ i, J.map (b i).hom = ⊤) → J = ⊤) ∧
        ∀ i, IsOpenImmersion (j i) ∧ Spec.map (b i) ≫ q = Spec.map (r i) ≫ j i := by
  obtain ⟨ι, hι, B, b, hb, hc, H⟩ := exists_etaleCover_range_subset q (fun W : Q.affineOpens ↦ W.1) (iSup_affineOpens_eq_top Q)
  choose W hW using H
  have hj (i : ι) : IsOpenImmersion (W i).2.fromSpec := (W i).2.isOpenImmersion_fromSpec
  have hr (i : ι) : ∃ r : Γ(Q, (W i).1) ⟶ B i, Spec.map (b i) ≫ q = Spec.map r ≫ (W i).2.fromSpec :=
    ⟨Spec.preimage (IsOpenImmersion.lift (W i).2.fromSpec _ ((hW i).trans (W i).2.range_fromSpec.ge)), by
      rw [Spec.map_preimage, IsOpenImmersion.lift_fac]⟩
  choose r hr using hr
  exact ⟨ι, hι, B, b, _, fun i ↦ (W i).2.fromSpec, r, hb, hc, fun i ↦ ⟨hj i, hr i⟩⟩

end AlgebraicGeometry.Scheme
