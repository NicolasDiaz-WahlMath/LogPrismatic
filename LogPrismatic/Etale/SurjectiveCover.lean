/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.AffineCover
public import LogPrismatic.Etale.PointCover

/-!
# Jointly surjective families of étale points

Let `Y` be a functor with a special fibre. A family of étale points whose reductions cover the special fibre is a cover of `Y`: every point of `Y` factors
through a member of the family, étale locally on its source (`proofs.md`, 11.11 (d)). The family may be infinite, and the diagonal of the special fibre is
arbitrary.

## Main results

* `EtaleGeometry.SpecialFibre.exists_isEtaleCover_of_surjective`: the factorization.
* `EtaleGeometry.SpecialFibre.isPointCover_of_surjective`: the same in terms of `IsPointCover`.

## Tau Ceti

Roadmap PrismaticCohomology, §1.0.
-/

@[expose] public section

universe u w

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜]

namespace SpecialFibre

variable {Y : 𝒜 ⥤ Type w} {𝔛 : SpecialFibre Y} {T : 𝒜} {κ : Type*} {S : κ → 𝒜} {v : ∀ k, Y.obj (S k)}

/-- **Jointly surjective families of étale points are étale locally surjective** (`proofs.md`, 11.11 (d)). -/
theorem exists_isEtaleCover_of_surjective (hv : ∀ k, 𝔛.IsEtalePoint (v k)) (hc : ∀ x : 𝔛.scheme, ∃ k, x ∈ Set.range (𝔛.pt (v k))) (t : Y.obj T) :
    ∃ (ι : Type) (_ : Finite ι) (C : ι → 𝒜) (c : ∀ i, T ⟶ C i), IsEtaleCover c ∧
      ∀ i, ∃ (k : κ) (a : S k ⟶ C i), Y.map a (v k) = Y.map (c i) t := by
  have h (y : Spec (red.obj T)) : ∃ (k : κ) (E : CommRingCat.{u}) (e : red.obj T ⟶ E) (e' : red.obj (S k) ⟶ E), Etale (Spec.map e) ∧
      y ∈ Set.range (Spec.map e) ∧ Spec.map e ≫ 𝔛.pt t = Spec.map e' ≫ 𝔛.pt (v k) := by
    obtain ⟨k, hk⟩ := hc (𝔛.pt t y)
    have := (hv k).etale
    obtain ⟨z, hz⟩ : y ∈ Set.range (pullback.fst (𝔛.pt t) (𝔛.pt (v k))) := (Scheme.Pullback.range_fst _ _).ge hk
    obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
    have := hW.isOpenImmersion_fromSpec
    refine ⟨k, _, Spec.preimage (hW.fromSpec ≫ pullback.fst _ _), Spec.preimage (hW.fromSpec ≫ pullback.snd _ _), ?_, ?_, ?_⟩
    · rw [Spec.map_preimage]
      infer_instance
    · rw [Spec.map_preimage]
      obtain ⟨w, rfl⟩ := hW.range_fromSpec.ge hzW
      exact ⟨w, hz⟩
    · rw [Spec.map_preimage, Spec.map_preimage, Category.assoc, Category.assoc, pullback.condition]
  choose k E e e' he hy h using h
  choose C c hc' f hf using fun y ↦ exists_isEt T (e y) ((HasRingHomProperty.Spec_iff (P := @Etale)).mp (he y))
  have hc₁ (y : Spec (red.obj T)) : red.map (c y) = e y ≫ (f y).inv := by rw [← hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨ι, hι, y, hy'⟩ := exists_finite_isEtaleCover hc' fun y ↦ ⟨y, by
    obtain ⟨w, hw⟩ := hy y
    refine ⟨Spec.map (f y).hom w, ?_⟩
    rwa [← Scheme.Hom.comp_apply, ← Spec.map_comp, hf]⟩
  refine ⟨ι, hι, _, _, hy', fun i ↦ ?_⟩
  obtain ⟨a, ⟨-, ha⟩, -⟩ := (hv (k (y i))).existsUnique (Y.map (c (y i)) t) (e' (y i) ≫ (f (y i)).inv) (by
    rw [𝔛.pt_map, hc₁, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, h])
  exact ⟨_, a, ha⟩

/-- **Families of étale points that cover the special fibre** are covers of `Y`. -/
theorem isPointCover_of_surjective (h : 𝔛.IsLocallyEtale) {z : κ → (etalePoints h).Site}
    (hc : ∀ x : 𝔛.scheme, ∃ k, x ∈ Set.range (𝔛.pt (z k).pt)) : EtalePoints.IsPointCover z :=
  fun t ↦ exists_isEtaleCover_of_surjective (fun k ↦ (z k).property) hc t

variable (𝔛) in
/-- **The special fibre is covered** by the reductions of étale points. -/
def IsCovered : Prop := ∀ x : 𝔛.scheme, ∃ (S : 𝒜) (s : Y.obj S), 𝔛.IsEtalePoint s ∧ x ∈ Set.range (𝔛.pt s)

/-- If the special fibre is covered by étale points, then `Y` is étale locally given by étale points. -/
theorem IsCovered.isLocallyEtale (h : 𝔛.IsCovered) : 𝔛.IsLocallyEtale := fun {T} t ↦ by
  choose S s hs hx using h
  obtain ⟨ι, hι, C, c, hc, H⟩ := exists_isEtaleCover_of_surjective hs (fun x ↦ ⟨x, hx x⟩) t
  refine ⟨ι, hι, C, c, hc, fun i ↦ ?_⟩
  obtain ⟨x, a, ha⟩ := H i
  exact ⟨S x, s x, a, hs x, ha⟩

end SpecialFibre

end EtaleGeometry

end TauCeti
