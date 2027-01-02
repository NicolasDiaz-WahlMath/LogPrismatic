/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.LocallyCharted
public import LogPrismatic.Etale.PointEquivalence

/-!
# Integral and locally charted log structures on étale points

Let `𝓛` be a log structure on a functor `Y` with a class of étale points. If the log structures at the members of a cover of `Y` by étale points are
integral, or have charts by integral monoids étale locally, then the same holds for all log structures of the family `𝓛` (`proofs.md`, 11.13).

## Main definitions

* `EtaleGeometry.EtalePoints.IsPointCover z`: every point of `Y` factors through a member of the family `z` of étale points, étale locally.

## Main results

* `EtaleGeometry.PrelogStructure.isCancelMul_of_cover`, `EtaleGeometry.PrelogStructure.isLocallyCharted_of_cover`: descent along étale covers.
* `EtaleGeometry.EtalePoints.IsPointCover.isIntegral`, `EtaleGeometry.EtalePoints.IsPointCover.isLocallyCharted`: the statements above.

## Tau Ceti

Together with `LogPrismatic.Etale.Geometry`.
-/

@[expose] public section

universe u w

open CategoryTheory Limits

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {𝒪 : 𝒜 ⥤ CommRingCat.{u}}

theorem IsEtaleCover.trans {T : 𝒜} {ι : Type} {C : ι → 𝒜} {c : ∀ i, T ⟶ C i} (hc : IsEtaleCover c) {κ : ι → Type} {D : ∀ i, κ i → 𝒜}
    {d : ∀ i j, C i ⟶ D i j} (hd : ∀ i, IsEtaleCover (d i)) : IsEtaleCover fun k : Σ i, κ i ↦ c k.1 ≫ d k.1 k.2 where
  isEt k := isEt_comp (hc.isEt _) ((hd _).isEt _)
  eq_top J hJ := hc.eq_top J fun i ↦ (hd i).eq_top _ fun j ↦ by
    rw [Ideal.map_map, ← CommRingCat.hom_comp, ← red.map_comp]
    exact hJ ⟨i, j⟩

/-- The structure maps of the members of a covering family of `self X` are an étale cover. -/
theorem isEtaleCover_ofBase {X : 𝒜} {ι : Type} [Finite ι] {D : ι → Et X} (hD : (covers X).IsCovering fun i ↦ fromSelf (D i)) :
    IsEtaleCover fun i ↦ ofBase (D i) where
  isEt i := isEt_ofBase (D i)
  eq_top J hJ := by
    have h1 : J.map (red.map (ofBase (self X))).hom = ⊤ := (isEtaleCover_of_isCovering hD).eq_top _ fun i ↦ by
      rw [Ideal.map_map, ← CommRingCat.hom_comp, ← red.map_comp, ofBase_map]
      exact hJ i
    have h2 := congrArg (Ideal.map (red.map (retr X)).hom) h1
    rwa [Ideal.map_map, ← CommRingCat.hom_comp, ← red.map_comp, ofBase_retr, red.map_id, Ideal.map_top, CommRingCat.hom_id, Ideal.map_id] at h2

namespace PrelogStructure

variable {X : 𝒜} {L : PrelogStructure 𝒪 X} {ι : Type} [Finite ι] {C : ι → 𝒜} {c : ∀ i, X ⟶ C i} {N : ∀ i, PrelogStructure 𝒪 (C i)}
  {h : ∀ i, HomOver (c i) L.monoid (N i).monoid}

/-- On an étale cover the values of a log structure are values of its inverse images. -/
theorem exists_isCovering_bijective (hL : L.IsLogStructure) (hc : IsEtaleCover c) (hh : ∀ i, IsInverseImage (h i)) (B : Et X) :
    ∃ (D : ι → Et X) (v : ∀ i, B ⟶ D i), (covers X).IsCovering v ∧
      ∀ i, ∃ (E : Et (C i)) (f : L.monoid.obj (D i) →* (N i).monoid.obj E), Function.Bijective f := by
  choose G e he using fun i ↦ exists_over (c i) (hc.isEt i)
  obtain ⟨D, u, v, w, hv⟩ := (covers X).exists_baseChange (isCovering_fromSelf hc.eq_top e he) (fromSelf B)
  refine ⟨D, v, hv, fun i ↦ ?_⟩
  obtain ⟨E, e', he'⟩ := exists_over ((e i).inv ≫ (incl X).map (u i)) (isEt_comp (isEt_of_isIso _) (isEt_map (u i)))
  have w' : ofBase (D i) ≫ e'.inv = c i ≫ ofBase E := by
    rw [Iso.comp_inv_eq, Category.assoc, he', ← he i, Category.assoc, Iso.hom_inv_id_assoc, ofBase_map]
  exact ⟨E, _, (isInverseImage_iff_bijective (hc.isEt i) hL (hh i).isLogStructure (hh i).isOver).mp (hh i) e'.inv w' inferInstance⟩

/-- **Integral log structures can be recognized on an étale cover.** -/
theorem isCancelMul_of_cover (hL : L.IsLogStructure) (hc : IsEtaleCover c) (hh : ∀ i, IsInverseImage (h i))
    (hN : ∀ i B, IsCancelMul ((N i).monoid.obj B)) (B : Et X) : IsCancelMul (L.monoid.obj B) := by
  obtain ⟨D, v, hv, H⟩ := exists_isCovering_bijective hL hc hh B
  have key (i : ι) : IsCancelMul (L.monoid.obj (D i)) := by
    obtain ⟨E, f, hf⟩ := H i
    have := hN i E
    exact hf.1.isCancelMul f (map_mul f)
  have h2 : IsLeftCancelMul (L.monoid.obj B) := ⟨fun x y z e ↦ IsMonoidSheaf.ext hL.isMonoidSheaf hv fun i ↦ by
    have := key i
    have h3 := congrArg (L.monoid.map (v i)).hom e
    exact mul_left_cancel (a := (L.monoid.map (v i)).hom x) ((map_mul _ _ _).symm.trans (h3.trans (map_mul _ _ _)))⟩
  exact CommMagma.IsLeftCancelMul.toIsCancelMul _

/-- **Locally charted log structures can be recognized on an étale cover.** -/
theorem isLocallyCharted_of_cover [IsEtaleSheaf 𝒪] (hL : L.IsLogStructure) (hc : IsEtaleCover c) (hh : ∀ i, IsInverseImage (h i))
    (hN : ∀ i, (N i).IsLocallyCharted) : L.IsLocallyCharted := by
  choose κ hκ D hD H using hN
  have h1 (i : ι) : IsEtaleCover fun j ↦ ofBase (D i j) := isEtaleCover_ofBase (hD i)
  have h3 := hc.trans h1
  choose G e he using fun k ↦ exists_over _ (h3.isEt k)
  refine ⟨Σ i, κ i, inferInstance, G, isCovering_fromSelf h3.eq_top e he, fun k ↦ ?_⟩
  obtain ⟨t, ht, -⟩ := (hh k.1).exists_comp rfl (isInverseImage_restrictHom (isEt_ofBase (D k.1 k.2)) (hh k.1).isLogStructure)
  obtain ⟨t', ht', -⟩ := ht.exists_comp (by rw [← he k, Category.assoc, Iso.hom_inv_id, Category.comp_id] : _ ≫ (e k).inv = ofBase (G k))
    (isInverseImage_restrictHom (isEt_of_isIso _) ht.isLogStructure)
  obtain ⟨e₁, he₁, -⟩ := ht'.exists_iso (isInverseImage_restrictHom (isEt_ofBase (G k)) hL)
  have h4 := ((H k.1 k.2).of_isInverseImage (isInverseImage_restrictHom (isEt_of_isIso (e k).inv) ht.isLogStructure))
  exact h4.of_isInverseImage ((isInverseImage_id ht'.isLogStructure).postcomp_iso (hL.restrict _) e₁ he₁)

end PrelogStructure

namespace EtalePoints

open PrelogStructure

variable {Y : 𝒜 ⥤ Type w} {𝔼 : EtalePoints Y} {J : Type*} {z : J → 𝔼.Site}

/-- **A cover by étale points**: every point of `Y` factors through a member of the family, étale locally on its source. -/
def IsPointCover (z : J → 𝔼.Site) : Prop := ∀ {T : 𝒜} (t : Y.obj T), ∃ (ι : Type) (_ : Finite ι) (C : ι → 𝒜) (c : ∀ i, T ⟶ C i), IsEtaleCover c ∧
  ∀ i, ∃ (j : J) (a : (z j).src ⟶ C i), Y.map a (z j).pt = Y.map (c i) t

variable (𝔼) in
/-- All étale points form a cover. -/
theorem isPointCover_id : IsPointCover (fun z : 𝔼.Site ↦ z) := fun t ↦ by
  obtain ⟨ι, h, C, c, hc, H⟩ := 𝔼.exists_point t
  exact ⟨ι, h, C, c, hc, fun i ↦ by obtain ⟨S, s, a, hs, ha⟩ := H i; exact ⟨.mk s hs, a, ha⟩⟩

variable [IsEtaleSheaf 𝒪] {𝓛 : LogFamily 𝒪 Y}

/-- **Integrality can be tested on a cover by étale points** (`proofs.md`, 11.13). -/
theorem IsPointCover.isIntegral (hz : IsPointCover z) (h : ∀ j B, IsCancelMul ((𝓛.log (z j).pt).monoid.obj B)) : 𝓛.IsIntegral := fun t ↦ by
  obtain ⟨ι, _, C, c, hc, H⟩ := hz t
  refine isCancelMul_of_cover (𝓛.isLogStructure t) hc (fun i ↦ 𝓛.isInverseImage (c i) rfl) fun i ↦ ?_
  obtain ⟨j, a, ha⟩ := H i
  exact (𝓛.isInverseImage a ha).isCancelMul (h j)

/-- **Local charts can be tested on a cover by étale points** (`proofs.md`, 11.13). -/
theorem IsPointCover.isLocallyCharted (hz : IsPointCover z) (h : ∀ j, (𝓛.log (z j).pt).IsLocallyCharted) : 𝓛.IsLocallyCharted := fun t ↦ by
  obtain ⟨ι, _, C, c, hc, H⟩ := hz t
  refine isLocallyCharted_of_cover (𝓛.isLogStructure t) hc (fun i ↦ 𝓛.isInverseImage (c i) rfl) fun i ↦ ?_
  obtain ⟨j, a, ha⟩ := H i
  exact (h j).of_isInverseImage (𝓛.isLogStructure _) (𝓛.isInverseImage a ha)

end EtalePoints

end EtaleGeometry

end TauCeti
