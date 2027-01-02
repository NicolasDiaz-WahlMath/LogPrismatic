/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.SpecialFibre
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Fibre products of étale points

Let `Y` be a functor with a special fibre. If `s` is an étale point and `t` is any point, and if the fibre product of their reductions is affine, then the
fibre product of `s` and `t` over `Y` exists, and it is étale over `t` (`proofs.md`, 11.12).

## Main results

* `AlgebraicGeometry.Scheme.isAffine_pullback`: fibre products of affine schemes over a scheme with affine diagonal are affine.
* `EtaleGeometry.SpecialFibre.IsEtalePoint.exists_fiberProduct`: the fibre product of an étale point and a point.
* `EtaleGeometry.SpecialFibre.exists_isEtaleCover_fiberProduct`: covers by étale points are affine étale covers.
* `EtaleGeometry.isEtaleCover_iff`: étale covers are the jointly surjective families of étale maps.

## Tau Ceti

Roadmap PrismaticCohomology, §1.0.
-/

@[expose] public section

universe u w

open CategoryTheory Limits AlgebraicGeometry

/-- Fibre products of affine schemes over a scheme with affine diagonal are affine. -/
theorem AlgebraicGeometry.Scheme.isAffine_pullback {Q V W : Scheme.{u}} [IsAffineHom (pullback.diagonal (terminal.from Q))] [IsAffine V] [IsAffine W]
    (f : V ⟶ Q) (g : W ⟶ Q) : IsAffine (pullback f g) := by
  have h := pullback_map_diagonal_isPullback f g (terminal.from Q)
  have h1 := MorphismProperty.of_isPullback (P := @IsAffineHom) h ‹_›
  exact isAffine_of_isAffineHom (pullback.map f g (f ≫ terminal.from Q) (g ≫ terminal.from Q) (𝟙 V) (𝟙 W) (terminal.from Q)
    (Category.id_comp _).symm (Category.id_comp _).symm)

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜]

/-- Étale maps are open. -/
theorem isOpen_range_of_isEt {S T : 𝒜} {f : S ⟶ T} (hf : isEt f) : IsOpen (Set.range (Spec.map (red.map f))) := by
  have : Etale (Spec.map (red.map f)) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (isEt_red hf)
  exact (Scheme.Hom.isOpenMap (Spec.map (red.map f))).isOpen_range

/-- **Étale covers** are the jointly surjective families of étale maps. -/
theorem isEtaleCover_iff {T : 𝒜} {ι : Type} {C : ι → 𝒜} {c : ∀ i, T ⟶ C i} :
    IsEtaleCover c ↔ (∀ i, isEt (c i)) ∧ ∀ y : Spec (red.obj T), ∃ i, y ∈ Set.range (Spec.map (red.map (c i))) := by
  refine ⟨fun h ↦ ⟨h.isEt, fun y ↦ ?_⟩, fun h ↦ ⟨h.1, fun J hJ ↦ ?_⟩⟩
  · by_contra! hy
    let U : Set (PrimeSpectrum (red.obj T)) := ⋃ i, Set.range (Spec.map (red.map (c i)))
    have hU : IsClosed Uᶜ := (isOpen_iUnion fun i ↦ isOpen_range_of_isEt (h.isEt i)).isClosed_compl
    have h1 : PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Uᶜ : Set (red.obj T)) = Uᶜ := by
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hU.closure_eq]
    have h2 : PrimeSpectrum.vanishingIdeal Uᶜ = ⊤ := h.eq_top _ fun i ↦ by
      by_contra h3
      obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal _ h3
      have h4 : Spec.map (red.map (c i)) ⟨m, hm.isPrime⟩ ∈ Uᶜ := h1.le (Ideal.map_le_iff_le_comap.mp hJm)
      exact h4 (Set.mem_iUnion_of_mem i ⟨_, rfl⟩)
    have h3 : y ∈ Uᶜ := fun h4 ↦ by
      obtain ⟨i, h5⟩ := Set.mem_iUnion.mp h4
      exact hy i h5
    have h4 := h1.ge h3
    rw [h2] at h4
    exact (PrimeSpectrum.isPrime y).ne_top (top_le_iff.mp h4)
  · by_contra hJ'
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ'
    obtain ⟨i, z, hz⟩ := h.2 ⟨m, hm.isPrime⟩
    have h1 : m = (PrimeSpectrum.asIdeal z).comap (red.map (c i)).hom := (congrArg PrimeSpectrum.asIdeal hz).symm
    exact (PrimeSpectrum.isPrime z).ne_top (top_le_iff.mp ((hJ i).ge.trans (Ideal.map_le_iff_le_comap.mpr (hJm.trans h1.le))))

/-- A jointly surjective family of étale maps has a finite subfamily that is an étale cover. -/
theorem exists_finite_isEtaleCover {T : 𝒜} {κ : Type*} {C : κ → 𝒜} {c : ∀ k, T ⟶ C k} (hc : ∀ k, isEt (c k))
    (hs : ∀ y : Spec (red.obj T), ∃ k, y ∈ Set.range (Spec.map (red.map (c k)))) :
    ∃ (ι : Type) (_ : Finite ι) (e : ι → κ), IsEtaleCover fun i ↦ c (e i) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun k ↦ Set.range (Spec.map (red.map (c k)))) (fun k ↦ isOpen_range_of_isEt (hc k))
    fun y _ ↦ Set.mem_iUnion.mpr (hs y)
  refine ⟨Fin t.card, inferInstance, fun i ↦ t.equivFin.symm i, isEtaleCover_iff.mpr ⟨fun i ↦ hc _, fun y ↦ ?_⟩⟩
  obtain ⟨k, hk, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  obtain ⟨i, hi⟩ := t.equivFin.symm.surjective ⟨k, hk⟩
  obtain rfl : (t.equivFin.symm i).1 = k := congrArg Subtype.val hi
  exact ⟨i, hy⟩

namespace SpecialFibre

variable {Y : 𝒜 ⥤ Type w} {𝔛 : SpecialFibre Y} {S T : 𝒜} {s : Y.obj S}

/-- **The fibre product** of an étale point `s` and a point `t` exists if the fibre product of the reductions is affine, and it is étale over `t`. -/
theorem IsEtalePoint.exists_fiberProduct (hs : 𝔛.IsEtalePoint s) (t : Y.obj T) [IsAffine (pullback (𝔛.pt t) (𝔛.pt s))] :
    ∃ (T' : 𝒜) (f : T ⟶ T') (r : S ⟶ T'), EtaleGeometry.isEt f ∧ Set.range (Spec.map (red.map f)) = 𝔛.pt t ⁻¹' Set.range (𝔛.pt s) ∧ Y.map f t = Y.map r s ∧
      ∀ (W : 𝒜) (g : T ⟶ W) (s' : S ⟶ W), Y.map g t = Y.map s' s → ∃! l : T' ⟶ W, f ≫ l = g ∧ r ≫ l = s' := by
  have := hs.etale
  let P := pullback (𝔛.pt t) (𝔛.pt s)
  let q : Spec Γ(P, ⊤) ≅ P := P.isoSpec.symm
  let e₁ : red.obj T ⟶ Γ(P, ⊤) := Spec.preimage (q.hom ≫ pullback.fst _ _)
  let e₂ : red.obj S ⟶ Γ(P, ⊤) := Spec.preimage (q.hom ≫ pullback.snd _ _)
  have he₁ : Spec.map e₁ = q.hom ≫ pullback.fst _ _ := Spec.map_preimage _
  have he₂ : Spec.map e₂ = q.hom ≫ pullback.snd _ _ := Spec.map_preimage _
  have h3 : Etale (Spec.map e₁) := by rw [he₁]; infer_instance
  obtain ⟨T', f, hf, e, he⟩ := exists_isEt T e₁ ((HasRingHomProperty.Spec_iff (P := @Etale)).mp h3)
  have h4 : red.map f = e₁ ≫ e.inv := by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  obtain ⟨r, ⟨h5, h6⟩, -⟩ := hs.existsUnique (Y.map f t) (e₂ ≫ e.inv) (by
    rw [𝔛.pt_map, h4, Spec.map_comp, Spec.map_comp, he₁, he₂, Category.assoc, Category.assoc, Category.assoc, Category.assoc, pullback.condition])
  refine ⟨T', f, r, hf, ?_, h6.symm, fun W g s' h ↦ ?_⟩
  · have h7 : Spec.map (red.map f) = (Spec.map e.inv ≫ q.hom) ≫ pullback.fst _ _ := by rw [h4, Spec.map_comp, he₁, Category.assoc]
    rw [h7, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, (Spec.map e.inv ≫ q.hom).surjective.range_eq, Set.image_univ,
      Scheme.Pullback.range_fst]
  · have h0 : Spec.map (red.map g) ≫ 𝔛.pt t = Spec.map (red.map s') ≫ 𝔛.pt s := by rw [← 𝔛.pt_map, ← 𝔛.pt_map, h]
    let k : Γ(P, ⊤) ⟶ red.obj W := Spec.preimage (pullback.lift _ _ h0 ≫ q.inv)
    have hk : Spec.map k = pullback.lift _ _ h0 ≫ q.inv := Spec.map_preimage _
    have h7 : e₁ ≫ k = red.map g := Spec.map_injective (by rw [Spec.map_comp, hk, he₁, Category.assoc, q.inv_hom_id_assoc, pullback.lift_fst])
    have h8 : e₂ ≫ k = red.map s' := Spec.map_injective (by rw [Spec.map_comp, hk, he₂, Category.assoc, q.inv_hom_id_assoc, pullback.lift_snd])
    obtain ⟨l, ⟨h9, h10⟩, h11⟩ := EtaleGeometry.existsUnique_lift hf g (e.hom ≫ k) (by rw [← Category.assoc, he, h7])
    refine ⟨l, ⟨h9, hs.hom_ext ?_ ?_⟩, fun l' ⟨h12, h13⟩ ↦ h11 l' ⟨h12, ?_⟩⟩
    · rw [red.map_comp, h5, h10, Category.assoc, e.inv_hom_id_assoc, h8]
    · rw [Y.map_comp_apply, h6, ← Y.map_comp_apply, h9, h]
    · have h14 : e₂ ≫ e.inv ≫ red.map l' = red.map s' := by rw [← Category.assoc, ← h5, ← red.map_comp, h13]
      have h15 : e₁ ≫ e.inv ≫ red.map l' = red.map g := by rw [← Category.assoc, ← h4, ← red.map_comp, h12]
      have h16 : e.inv ≫ red.map l' = k := Spec.map_injective ((cancel_mono q.hom).mp (by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, ← he₁, ← Spec.map_comp, ← Spec.map_comp, h15, h7]
        · rw [Category.assoc, Category.assoc, ← he₂, ← Spec.map_comp, ← Spec.map_comp, h14, h8]))
      rw [← h16, e.hom_inv_id_assoc]

/-- **Affine étale covers** (`proofs.md`, 11.12 (b)): finite families of étale points that cover the special fibre, if its diagonal is affine. -/
theorem exists_isEtaleCover_fiberProduct [IsAffineHom (pullback.diagonal (terminal.from 𝔛.scheme))] {ι : Type} {R : ι → 𝒜} {v : ∀ i, Y.obj (R i)}
    (hv : ∀ i, 𝔛.IsEtalePoint (v i)) (hc : ∀ x : 𝔛.scheme, ∃ i, x ∈ Set.range (𝔛.pt (v i))) (t : Y.obj T) :
    ∃ (T' : ι → 𝒜) (f : ∀ i, T ⟶ T' i) (r : ∀ i, R i ⟶ T' i), IsEtaleCover f ∧ (∀ i, Y.map (f i) t = Y.map (r i) (v i)) ∧
      ∀ (i : ι) (W : 𝒜) (g : T ⟶ W) (s : R i ⟶ W), Y.map g t = Y.map s (v i) → ∃! l : T' i ⟶ W, f i ≫ l = g ∧ r i ≫ l = s := by
  have h (i : ι) : IsAffine (pullback (𝔛.pt t) (𝔛.pt (v i))) := Scheme.isAffine_pullback _ _
  choose T' f r h1 h2 h3 h4 using fun i ↦ (hv i).exists_fiberProduct t
  refine ⟨T', f, r, isEtaleCover_iff.mpr ⟨h1, fun y ↦ ?_⟩, h3, h4⟩
  obtain ⟨i, hi⟩ := hc (𝔛.pt t y)
  exact ⟨i, (h2 i).ge hi⟩

end SpecialFibre

end EtaleGeometry

end TauCeti
