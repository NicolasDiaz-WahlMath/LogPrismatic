/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.AffineFactorization
public import LogPrismatic.Etale.EtalePoints

/-!
# Étale points of a functor with a special fibre

A `p`-adic formal scheme `X` has a special fibre `X₁`, and every point `Spf T → X` has a reduction `Spec (T / p) → X₁`. We work with functors `Y` that
have such reductions. A point `s ∈ Y S` is *étale* if its reduction is an étale map of schemes, and if it lifts maps uniquely from the special fibre: for
every point `t ∈ Y T` the maps `S ⟶ T` that send `s` to `t` are the maps of the reductions over `X₁` (`proofs.md`, 11.11 (a)). The second condition cannot
be omitted. For formal schemes this agrees with the definition by the reductions modulo the powers of `p`, see `LogPrismatic.FormalScheme.Etale`.

We show that étale points defined in this way have the properties that are needed in `LogPrismatic.Etale.EtalePoints`, if `Y` is locally étale: every
point factors through an étale point, étale locally on its source. The proof constructs the necessary objects over the special fibre and lifts them.

## Main definitions

* `EtaleGeometry.SpecialFibre Y`: a scheme with reductions of the points of `Y`.
* `EtaleGeometry.SpecialFibre.IsEtalePoint`: étale points.
* `EtaleGeometry.SpecialFibre.IsLocallyEtale`: every point factors through an étale point, étale locally.
* `EtaleGeometry.SpecialFibre.etalePoints`: the class of étale points.

## Tau Ceti

Roadmap PrismaticCohomology, §1.0. Together with `LogPrismatic.Etale.Geometry`.
-/

@[expose] public section

universe u w

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜]

/-- Maps from the spectrum of `red T` factor through affine open subschemes, after passing to an étale cover of `T`. -/
theorem exists_isEtaleCover_factor {T : 𝒜} {Q : Scheme.{u}} (q : Spec (red.obj T) ⟶ Q) : ∃ (ι : Type) (_ : Finite ι) (C : ι → 𝒜) (c : ∀ i, T ⟶ C i),
    IsEtaleCover c ∧ ∀ i, ∃ (E : CommRingCat.{u}) (j : Spec E ⟶ Q) (r : E ⟶ red.obj (C i)), IsOpenImmersion j ∧
      Spec.map (red.map (c i)) ≫ q = Spec.map r ≫ j := by
  obtain ⟨ι, h, B, b, E, j, r, hb, hc, H⟩ := Scheme.exists_etaleCover_factor q
  choose C c hc' e he using fun i ↦ exists_isEt T (b i) (hb i)
  refine ⟨ι, h, C, c, ⟨hc', fun J hJ ↦ hc J fun i ↦ ?_⟩, fun i ↦ ⟨E i, j i, r i ≫ (e i).inv, (H i).1, ?_⟩⟩
  · rw [← he i, CommRingCat.hom_comp, ← Ideal.map_map, hJ i, Ideal.map_top]
  · have h1 : red.map (c i) = b i ≫ (e i).inv := by rw [← he i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h1, Spec.map_comp, Category.assoc, (H i).2, Spec.map_comp, Category.assoc]

/-- **A special fibre** of a functor `Y`: a scheme `X₁` with maps `Spec (red T) ⟶ X₁` for all points `t ∈ Y T`, compatible with the maps of `𝒜`. -/
structure SpecialFibre (Y : 𝒜 ⥤ Type w) where
  /-- The scheme. -/
  scheme : Scheme.{u}
  /-- The reduction of a point. -/
  pt {T : 𝒜} (t : Y.obj T) : Spec (red.obj T) ⟶ scheme
  pt_map {T T' : 𝒜} (f : T ⟶ T') (t : Y.obj T) : pt (Y.map f t) = Spec.map (red.map f) ≫ pt t

namespace SpecialFibre

variable {Y : 𝒜 ⥤ Type w} (𝔛 : SpecialFibre Y)

/-- **Étale points** (`proofs.md`, 11.11): the reduction is étale, and maps out of the point are determined by their reductions, which can be arbitrary maps
over the special fibre. -/
structure IsEtalePoint {S : 𝒜} (s : Y.obj S) : Prop where
  etale : Etale (𝔛.pt s)
  existsUnique {T : 𝒜} (t : Y.obj T) (g₀ : red.obj S ⟶ red.obj T) (h : Spec.map g₀ ≫ 𝔛.pt s = 𝔛.pt t) : ∃! g : S ⟶ T, red.map g = g₀ ∧ Y.map g s = t

variable {𝔛} {S S' T : 𝒜} {s : Y.obj S}

theorem IsEtalePoint.hom_ext (hs : 𝔛.IsEtalePoint s) {f g : S ⟶ T} (h : red.map f = red.map g) (h' : Y.map f s = Y.map g s) : f = g :=
  (hs.existsUnique (Y.map g s) (red.map g) (𝔛.pt_map g s).symm).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

/-- Étale maps send étale points to étale points. -/
theorem IsEtalePoint.map (hs : 𝔛.IsEtalePoint s) {f : S ⟶ S'} (hf : isEt f) : 𝔛.IsEtalePoint (Y.map f s) where
  etale := by
    have h1 : Etale (Spec.map (red.map f)) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (isEt_red hf)
    have := hs.etale
    rw [𝔛.pt_map]
    infer_instance
  existsUnique {T} t g₀ h := by
    obtain ⟨g, ⟨h1, h2⟩, -⟩ := hs.existsUnique t (red.map f ≫ g₀) (by rw [Spec.map_comp, Category.assoc, ← 𝔛.pt_map, h])
    obtain ⟨g', ⟨h3, h4⟩, h5⟩ := EtaleGeometry.existsUnique_lift hf g g₀ h1.symm
    refine ⟨g', ⟨h4, by rw [← Y.map_comp_apply, h3, h2]⟩, fun k ⟨h6, h7⟩ ↦ h5 k ⟨hs.hom_ext ?_ ?_, h6⟩⟩
    · rw [red.map_comp, h6, h1]
    · rw [Y.map_comp_apply, h7, h2]

/-- Maps between étale points are étale. -/
theorem IsEtalePoint.isEt (hs : 𝔛.IsEtalePoint s) {f : S ⟶ S'} (hs' : 𝔛.IsEtalePoint (Y.map f s)) : isEt f := by
  have h1 : Etale (Spec.map (red.map f)) := by
    have := hs.etale
    have := hs'.etale
    rw [𝔛.pt_map] at this
    exact Etale.of_comp _ (𝔛.pt s)
  obtain ⟨S₀, f₀, hf₀, e, he⟩ := exists_isEt S (red.map f) ((HasRingHomProperty.Spec_iff (P := @Etale)).mp h1)
  obtain ⟨h, ⟨h2, h3⟩, -⟩ := EtaleGeometry.existsUnique_lift hf₀ f e.hom he
  obtain ⟨k, ⟨h4, h5⟩, -⟩ := hs'.existsUnique (Y.map f₀ s) e.inv (by
    rw [𝔛.pt_map, 𝔛.pt_map, ← Category.assoc, ← Spec.map_comp, ← he, Category.assoc, e.hom_inv_id, Category.comp_id])
  have h6 : k ≫ h = 𝟙 S' := hs'.hom_ext (by rw [red.map_comp, h3, h4, e.inv_hom_id, red.map_id]) (by
    rw [Y.map_comp_apply, h5, ← Y.map_comp_apply, h2, Y.map_id_apply])
  have h7 : f₀ ≫ h ≫ k = f₀ := hs.hom_ext (by rw [red.map_comp, red.map_comp, h3, h4, e.hom_inv_id, Category.comp_id]) (by
    rw [Y.map_comp_apply, Y.map_comp_apply, ← Y.map_comp_apply f₀, h2, h5])
  have h8 : h ≫ k = 𝟙 S₀ := (EtaleGeometry.existsUnique_lift hf₀ f₀ (𝟙 _) (Category.comp_id _)).unique
    ⟨h7, by rw [red.map_comp, h3, h4, e.hom_inv_id]⟩ ⟨Category.comp_id _, red.map_id _⟩
  have : IsIso h := ⟨k, h8, h6⟩
  rw [← h2]
  exact isEt_comp hf₀ (isEt_of_isIso h)

/-- Two factorizations of a point through étale points factor through a third one, étale locally. -/
theorem IsEtalePoint.exists_common {S₁ S₂ : 𝒜} {s₁ : Y.obj S₁} {s₂ : Y.obj S₂} (h₁ : 𝔛.IsEtalePoint s₁) (h₂ : 𝔛.IsEtalePoint s₂) (a₁ : S₁ ⟶ T)
    (a₂ : S₂ ⟶ T) (h : Y.map a₁ s₁ = Y.map a₂ s₂) : ∃ (ι : Type) (_ : Finite ι) (C : ι → 𝒜) (c : ∀ i, T ⟶ C i), IsEtaleCover c ∧
      ∀ i, ∃ (S : 𝒜) (b₁ : S₁ ⟶ S) (b₂ : S₂ ⟶ S) (a : S ⟶ C i), 𝔛.IsEtalePoint (Y.map b₁ s₁) ∧ Y.map b₁ s₁ = Y.map b₂ s₂ ∧ b₁ ≫ a = a₁ ≫ c i ∧
        b₂ ≫ a = a₂ ≫ c i := by
  have := h₁.etale
  have := h₂.etale
  have h0 : Spec.map (red.map a₁) ≫ 𝔛.pt s₁ = Spec.map (red.map a₂) ≫ 𝔛.pt s₂ := by rw [← 𝔛.pt_map, ← 𝔛.pt_map, h]
  obtain ⟨ι, hι, C, c, hc, H⟩ := exists_isEtaleCover_factor (pullback.lift _ _ h0)
  refine ⟨ι, hι, C, c, hc, fun i ↦ ?_⟩
  obtain ⟨E, j, r, hj, hr⟩ := H i
  let e₁ : red.obj S₁ ⟶ E := Spec.preimage (j ≫ pullback.fst _ _)
  let e₂ : red.obj S₂ ⟶ E := Spec.preimage (j ≫ pullback.snd _ _)
  have he₁ : Spec.map e₁ = j ≫ pullback.fst _ _ := Spec.map_preimage _
  have he₂ : Spec.map e₂ = j ≫ pullback.snd _ _ := Spec.map_preimage _
  have h3 : Etale (Spec.map e₁) := by rw [he₁]; infer_instance
  obtain ⟨S, b₁, hb₁, e, he⟩ := exists_isEt S₁ e₁ ((HasRingHomProperty.Spec_iff (P := @Etale)).mp h3)
  have h4 : red.map b₁ = e₁ ≫ e.inv := by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  have h5 : e₁ ≫ r = red.map (a₁ ≫ c i) := Spec.map_injective (by
    rw [Spec.map_comp, he₁, ← Category.assoc, ← hr, Category.assoc, pullback.lift_fst, red.map_comp, Spec.map_comp])
  have h6 : e₂ ≫ r = red.map (a₂ ≫ c i) := Spec.map_injective (by
    rw [Spec.map_comp, he₂, ← Category.assoc, ← hr, Category.assoc, pullback.lift_snd, red.map_comp, Spec.map_comp])
  obtain ⟨a, ⟨h7, h8⟩, -⟩ := EtaleGeometry.existsUnique_lift hb₁ (a₁ ≫ c i) (e.hom ≫ r) (by rw [← Category.assoc, he, h5])
  obtain ⟨b₂, ⟨h9, h10⟩, -⟩ := h₂.existsUnique (Y.map b₁ s₁) (e₂ ≫ e.inv) (by
    rw [𝔛.pt_map, h4, Spec.map_comp, Spec.map_comp, he₁, he₂, Category.assoc, Category.assoc, Category.assoc, Category.assoc, pullback.condition])
  refine ⟨S, b₁, b₂, a, h₁.map hb₁, h10.symm, h7, h₂.hom_ext ?_ ?_⟩
  · rw [red.map_comp, h9, h8, Category.assoc, e.inv_hom_id_assoc, h6]
  · rw [Y.map_comp_apply, h10, ← Y.map_comp_apply, h7, Y.map_comp_apply, Y.map_comp_apply, h]

/-- Two maps between étale points are equalized, étale locally, over every point where they agree. -/
theorem IsEtalePoint.exists_equalizer {S₁ S₂ : 𝒜} {s₁ : Y.obj S₁} {f g : S₁ ⟶ S₂} (h₁ : 𝔛.IsEtalePoint s₁) (hfg : Y.map f s₁ = Y.map g s₁) (a : S₂ ⟶ T)
    (h : f ≫ a = g ≫ a) : ∃ (ι : Type) (_ : Finite ι) (C : ι → 𝒜) (c : ∀ i, T ⟶ C i), IsEtaleCover c ∧
      ∀ i, ∃ (S : 𝒜) (b : S₂ ⟶ S) (a' : S ⟶ C i), EtaleGeometry.isEt b ∧ f ≫ b = g ≫ b ∧ b ≫ a' = a ≫ c i := by
  have := h₁.etale
  let d : Spec (red.obj S₂) ⟶ pullback (𝔛.pt s₁) (𝔛.pt s₁) := pullback.lift (Spec.map (red.map f)) (Spec.map (red.map g)) (by
    rw [← 𝔛.pt_map, ← 𝔛.pt_map, hfg])
  have h0 : Spec.map (red.map a) ≫ d = Spec.map (red.map (f ≫ a)) ≫ pullback.diagonal (𝔛.pt s₁) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id, red.map_comp, Spec.map_comp]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id, h, red.map_comp, Spec.map_comp]
  obtain ⟨ι, hι, C, c, hc, H⟩ := exists_isEtaleCover_factor (pullback.lift _ _ h0)
  refine ⟨ι, hι, C, c, hc, fun i ↦ ?_⟩
  obtain ⟨E, j, r, hj, hr⟩ := H i
  let e₁ : red.obj S₂ ⟶ E := Spec.preimage (j ≫ pullback.fst _ _)
  have he₁ : Spec.map e₁ = j ≫ pullback.fst _ _ := Spec.map_preimage _
  have h3 : Etale (Spec.map e₁) := by rw [he₁]; infer_instance
  obtain ⟨S, b, hb, e, he⟩ := exists_isEt S₂ e₁ ((HasRingHomProperty.Spec_iff (P := @Etale)).mp h3)
  have h4 : red.map b = e₁ ≫ e.inv := by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  have h5 : e₁ ≫ r = red.map (a ≫ c i) := Spec.map_injective (by
    rw [Spec.map_comp, he₁, ← Category.assoc, ← hr, Category.assoc, pullback.lift_fst, red.map_comp, Spec.map_comp])
  have h6 : red.map f ≫ e₁ = red.map g ≫ e₁ := Spec.map_injective (by
    have h7 : Spec.map e₁ ≫ d = (j ≫ pullback.snd _ _) ≫ pullback.diagonal (𝔛.pt s₁) := by
      rw [he₁, Category.assoc, pullback.condition, Category.assoc]
    have h8 := congrArg (· ≫ pullback.fst _ _) h7
    have h9 := congrArg (· ≫ pullback.snd _ _) h7
    simp only [Category.assoc, d, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at h8 h9
    rw [Spec.map_comp, Spec.map_comp, h8, h9])
  obtain ⟨a', ⟨h7, -⟩, -⟩ := EtaleGeometry.existsUnique_lift hb (a ≫ c i) (e.hom ≫ r) (by rw [← Category.assoc, he, h5])
  refine ⟨S, b, a', hb, h₁.hom_ext ?_ ?_, h7⟩
  · rw [red.map_comp, red.map_comp, h4, ← Category.assoc, h6, Category.assoc]
  · rw [Y.map_comp_apply, hfg, Y.map_comp_apply]

variable (𝔛) in
/-- **Functors that are étale locally given by étale points**: every point factors through an étale point, étale locally on its source. -/
def IsLocallyEtale : Prop := ∀ {T : 𝒜} (t : Y.obj T), ∃ (ι : Type) (_ : Finite ι) (C : ι → 𝒜) (c : ∀ i, T ⟶ C i), IsEtaleCover c ∧
  ∀ i, ∃ (S : 𝒜) (s : Y.obj S) (a : S ⟶ C i), 𝔛.IsEtalePoint s ∧ Y.map a s = Y.map (c i) t

/-- **The class of étale points** of a functor with a special fibre (`proofs.md`, 11.11 and 11.13). -/
@[reducible] def etalePoints (h : 𝔛.IsLocallyEtale) : EtalePoints Y where
  mem s := 𝔛.IsEtalePoint s
  mem_map hf _ hs := IsEtalePoint.map hs hf
  isEt hs hs' := IsEtalePoint.isEt hs hs'
  exists_point t := h t
  exists_common h₁ h₂ a₁ a₂ h := IsEtalePoint.exists_common h₁ h₂ a₁ a₂ h
  exists_equalizer h₁ _ hfg a h := IsEtalePoint.exists_equalizer h₁ hfg a h

end SpecialFibre

end EtaleGeometry

end TauCeti
