/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.PointCover
public import LogPrismatic.Log.Saturated

/-!
# Saturated log structures

A log structure is saturated if all its values are saturated monoids. This holds if it has charts by saturated monoids étale locally (`proofs.md`,
11.14).

## Main definitions

* `EtaleGeometry.PrelogStructure.IsSaturated`.
* `EtaleGeometry.PrelogStructure.HasChartIn C L`: the log structure `L` has a chart by a monoid with the property `C`.

## Main results

* `EtaleGeometry.PrelogStructure.HasChartIn.isSaturated`: log structures with a chart by a saturated monoid are saturated.
* `EtaleGeometry.PrelogStructure.isSaturated_of_cover`: saturation can be tested on an étale cover.

## Tau Ceti

Roadmap CrystallineCohomology, CR.5:log-algebra.1, together with `LogPrismatic.Etale.LogStructure`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

/-- The sheaf associated with a presheaf of saturated monoids consists of saturated monoids. -/
theorem IsLocallyBijective.isSaturatedMonoid {𝒞 : Type*} [Category.{u} 𝒞] {T : CoveringFamilies 𝒞} {F G : 𝒞 ⥤ CommMonCat.{u}} {η : F ⟶ G}
    (h : IsLocallyBijective T η) (hG : IsMonoidSheaf T G) (hF : ∀ X, IsSaturatedMonoid (F.obj X)) (X : 𝒞) : IsSaturatedMonoid (G.obj X) := by
  have hc := h.isCancelMul hG fun X ↦ (hF X).isCancelMul
  refine ⟨hc X, fun {n} hn {a b} ⟨c, e⟩ ↦ ?_⟩
  have key {X : 𝒞} {a b : G.obj X} (s : G.obj X) (H : ∀ {Y} (f : X ⟶ Y) (t : F.obj Y), (η.app Y).hom t = (G.map f).hom s → (G.map f).hom b ∣ (G.map f).hom a) :
      b ∣ a := by
    obtain ⟨ι, _, Y, f, hf, H'⟩ := h.exists_app_eq s
    exact IsMonoidSheaf.dvd hG hc hf fun i ↦ by obtain ⟨t, ht⟩ := H' i; exact H (f i) t ht
  refine key a fun {Y₁} f₁ a₁ ha ↦ key ((G.map f₁).hom b) fun {Y₂} f₂ b₁ hb ↦ key ((G.map f₂).hom ((G.map f₁).hom c)) fun {Y₃} f₃ c₁ hc₁ ↦ ?_
  have h2 : (η.app Y₃).hom ((F.map (f₂ ≫ f₃)).hom a₁ ^ n) = (η.app Y₃).hom ((F.map f₃).hom b₁ ^ n * c₁) := by
    rw [map_mul, map_pow, map_pow, app_map_apply, app_map_apply, ha, hb, hc₁]
    simp only [← map_comp_apply, Category.assoc, ← map_mul, ← map_pow, e]
  rw [← hb, ← ha, ← app_map_apply, ← app_map_apply, ← app_map_apply]
  obtain ⟨ι, _, Z, f, hf, H⟩ := h.exists_map_eq h2
  refine IsMonoidSheaf.dvd hG hc hf fun i ↦ ?_
  rw [← app_map_apply, ← app_map_apply]
  refine map_dvd _ ((hF _).dvd_of_pow_dvd_pow hn ⟨(F.map (f i)).hom c₁, ?_⟩)
  simpa only [map_comp_apply, map_mul, map_pow] using H i

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {𝒪 : 𝒜 ⥤ CommRingCat.{u}}

namespace PrelogStructure

variable {X X' : 𝒜} {L : PrelogStructure 𝒪 X} {L' : PrelogStructure 𝒪 X'}

/-- **Saturated log structures** (`proofs.md`, 11.14): all values are saturated monoids. In particular they are integral. -/
def IsSaturated (L : PrelogStructure 𝒪 X) : Prop := ∀ B, IsSaturatedMonoid (L.monoid.obj B)

/-- The log structure `L` has a chart by a monoid with the property `C`. -/
def HasChartIn (C : ∀ (P : Type u) [CommMonoid P], Prop) (L : PrelogStructure 𝒪 X) : Prop := ∃ (P : Type u) (_ : CommMonoid P) (_ : C P)
  (φ : P →* 𝒪.obj X) (hL : L.IsLogStructure) (ψ : P →* L.monoid.obj (self X)) (h : ∀ x, L.str (self X) (ψ x) = toSelf X (φ x)), IsChart hL ψ h

theorem HasChartIn.mono {C C' : ∀ (P : Type u) [CommMonoid P], Prop} (h : ∀ (P : Type u) [CommMonoid P], C P → C' P) (H : L.HasChartIn C) :
    L.HasChartIn C' := by
  obtain ⟨P, _, hP, H⟩ := H
  exact ⟨P, _, h P hP, H⟩

theorem hasChartIn_isCancelMul_iff : L.HasChartIn (fun P _ ↦ IsCancelMul P) ↔ L.HasIntegralChart := Iff.rfl

/-- A log structure with a chart by an integral monoid is locally charted. -/
theorem HasIntegralChart.isLocallyCharted [IsEtaleSheaf 𝒪] (H : L.HasIntegralChart) : L.IsLocallyCharted := by
  refine ⟨Unit, inferInstance, fun _ ↦ self X, ?_, fun _ ↦ H.of_isInverseImage (isInverseImage_restrictHom _ H.isLogStructure)⟩
  rw [show (fun _ : Unit ↦ fromSelf (self X)) = fun _ ↦ 𝟙 _ from funext fun _ ↦ self_hom_ext _ _]
  exact (covers X).isCovering_id _

theorem HasChartIn.of_isInverseImage [IsEtaleSheaf 𝒪] {C : ∀ (P : Type u) [CommMonoid P], Prop} {g : X ⟶ X'} {h : HomOver g L.monoid L'.monoid}
    (H : L.HasChartIn C) (hh : IsInverseImage h) : L'.HasChartIn C := by
  obtain ⟨P, _, hP, φ, hL, ψ, hψ, hc⟩ := H
  exact ⟨P, _, hP, _, hh.isLogStructure, _, _, (hc.isInverseImage_iff hh.isLogStructure hh.isOver (str_sections_comp hψ hh.isOver)).mp hh⟩

/-- **Log structures with a chart by a saturated monoid are saturated.** -/
theorem HasChartIn.isSaturated (H : L.HasChartIn fun P _ ↦ IsSaturatedMonoid P) : L.IsSaturated := by
  obtain ⟨P, _, hP, φ, hL, ψ, hψ, hc⟩ := H
  exact IsLocallyBijective.isSaturatedMonoid hc hL.isMonoidSheaf fun B ↦ Logification.isSaturatedMonoid (α := (const φ).str B) hP

/-- Saturation is invariant under isomorphisms. -/
theorem IsSaturated.of_isInverseImage_id {L₁ : PrelogStructure 𝒪 X} {h : HomOver (𝟙 X) L.monoid L₁.monoid} (H : L₁.IsSaturated) (hh : IsInverseImage h)
    (hL : L.IsLogStructure) : L.IsSaturated := fun B ↦ (H B).of_bijective (hh.bijective_of_id hL B)

/-- **Saturated log structures can be recognized on an étale cover.** -/
theorem isSaturated_of_cover {ι : Type} [Finite ι] {C : ι → 𝒜} {c : ∀ i, X ⟶ C i} {N : ∀ i, PrelogStructure 𝒪 (C i)}
    {h : ∀ i, HomOver (c i) L.monoid (N i).monoid} (hL : L.IsLogStructure) (hc : IsEtaleCover c) (hh : ∀ i, IsInverseImage (h i))
    (hN : ∀ i, (N i).IsSaturated) : L.IsSaturated := fun B ↦ by
  have h1 := isCancelMul_of_cover hL hc hh fun i B ↦ (hN i B).isCancelMul
  obtain ⟨D, v, hv, H⟩ := exists_isCovering_bijective hL hc hh B
  refine ⟨h1 B, fun {n} hn {x y} hxy ↦ IsMonoidSheaf.dvd hL.isMonoidSheaf h1 hv fun i ↦ ?_⟩
  obtain ⟨E, f, hf⟩ := H i
  exact ((hN i E).of_bijective hf).dvd_of_pow_dvd_pow hn (by simpa only [map_pow] using map_dvd (L.monoid.map (v i)).hom hxy)

end PrelogStructure

end EtaleGeometry

end TauCeti
