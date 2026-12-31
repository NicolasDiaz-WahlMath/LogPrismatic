/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Category.OpfiberedInGroupoids
public import LogPrismatic.Prismatic.Etale.DeltaLogInverseImage
public import LogPrismatic.Prismatic.Log.LogPrismOver

/-!
# Strictness and base change of log prisms over a log structure

All maps in the category `𝒞(R, 𝓛)` of log prisms are strict, and log prisms can be pulled back along all maps of prisms over `R`
(`proofs.md`, 9.8 (a) and (b)).

## Main results

* `TauCeti.LogPrismOver.isInverseImage_log`: all maps are strict.
* The instance of `TauCeti.IsOpfiberedInGroupoids` for `TauCeti.LogPrismOver.toPrismsOver`.
* `TauCeti.LogPrismOver.isIso_iff`: a map is an isomorphism if and only if the map of prisms is one.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.0a and §8.20.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure SpfCat EtaleGeometry.HomOver PrismsOver

variable {p : ℕ} [Fact p.Prime] {R : CompleteRing.{u} p}

namespace LogPrismOver

variable {𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)} {X Y Z : LogPrismOver 𝓛}

/-- **All maps of log prisms are strict** (`proofs.md`, 9.8 (a)). -/
theorem isInverseImage_log (f : X ⟶ Y) : IsInverseImage (Hom.log f) := by
  have h1 : IsInverseImage (L := X.log.reduction.toSpf) (L' := Y.log.reduction.toSpf)
      (reductionHomOver (Hom.log f) (Hom.isOver f)).toSpf :=
    (X.isInverseImage.comp_iff (spfMap_comp (Hom.base f)) (isOver_toSpf_iff.mpr (isOver_reductionHomOver _ (Hom.isOver f))) (Hom.isComp f)).mpr
      Y.isInverseImage
  exact (isInverseImage_reductionHomOver_iff Y.isLogStructure X.isCancelMul Y.isCancelMul (Hom.isOver f)).mp (isInverseImage_toSpf_iff.mp h1)

/-- **Base change** (`proofs.md`, 9.8 (b)). -/
theorem exists_baseChange (X : LogPrismOver 𝓛) {S : PrismsOver p R.ring} (g : X.base ⟶ S) :
    ∃ (Y : LogPrismOver 𝓛) (f : X ⟶ Y) (e : Y.base = S), Hom.base f ≫ eqToHom e = g := by
  obtain ⟨L, h, H⟩ := exists_isInverseImage X.log g.right
  obtain ⟨D, hD⟩ := H.exists_deltaLog X.deltaLog
  have hc := H.isCancelMul X.isCancelMul
  have H' : IsInverseImage (L := X.log.reduction.toSpf) (L' := L.reduction.toSpf) (reductionHomOver h H.isOver).toSpf := isInverseImage_toSpf_iff.mpr (H.reduction hc)
  obtain ⟨σ, hσ⟩ := exists_isComp X.strMap (reductionHomOver h H.isOver).toSpf (spfMap_comp g)
  let Y : LogPrismOver 𝓛 := ⟨S, L, H.isLogStructure, hc, D, σ, (X.isInverseImage.comp_iff (spfMap_comp g) H'.isOver hσ).mp H'⟩
  let f : Hom X Y := ⟨g, h, H.isOver, hD, hσ⟩
  exact ⟨Y, f, rfl, Category.comp_id g⟩

theorem existsUnique_desc (f : X ⟶ Y) (g : X ⟶ Z) (k : Y.base ⟶ Z.base) (hk : Hom.base f ≫ k = Hom.base g) :
    ∃! h : Y ⟶ Z, Hom.base h = k ∧ f ≫ h = g := by
  have H := isInverseImage_log f
  have hk' : (Hom.base f).right ≫ k.right = (Hom.base g).right := congrArg CommaMorphism.right hk
  obtain ⟨l, ⟨h1, h2⟩, -⟩ := H.existsUnique_factor_over hk' Z.isLogStructure (Hom.log g) (Hom.isOver g)
  have h3 : IsComp Y.strMap (reductionHomOver l h1).toSpf Z.strMap := by
    have h4 : IsComp (reductionHomOver (Hom.log f) (Hom.isOver f)).toSpf (reductionHomOver l h1).toSpf (reductionHomOver (Hom.log g) (Hom.isOver g)).toSpf :=
      isComp_toSpf_iff.mpr (isComp_reductionHomOver h2 _ _ _)
    have h5 : IsComp Y.strMap (reductionHomOver l h1).toSpf Z.strMap := IsComp.assoc' (spfMap_comp (Hom.base f))
      (((ofPrism p).map_comp _ _).symm.trans (congrArg (ofPrism p).map hk')) (Hom.isComp f) h4 (Hom.isComp g)
    exact @h5
  let h : Hom Y Z := ⟨k, l, h1, H.isCompatible hk' h1 h2 (Hom.isCompatible f) (Hom.isCompatible g), h3⟩
  have h6 : f ≫ h = g := comp_eq_of_isComp (g := h) hk h2
  exact ⟨h, ⟨rfl, h6⟩, fun h' ⟨h7, h8⟩ ↦ hom_ext_of_isComp (e := f) h7 H (h8.trans h6.symm)⟩

noncomputable instance : IsOpfiberedInGroupoids (toPrismsOver 𝓛) where
  exists_lift {X S} g := by
    obtain ⟨Y, f, e, h⟩ := X.exists_baseChange g
    exact ⟨Y, f, eqToIso e, h⟩
  existsUnique_desc f g k hk := existsUnique_desc f g k hk

/-- **A map of log prisms is an isomorphism if and only if the map of prisms is one** (`proofs.md`, 9.8 (a)). -/
theorem isIso_iff (f : X ⟶ Y) : IsIso f ↔ IsIso (Hom.base f) := IsOpfiberedInGroupoids.isIso_iff (toPrismsOver 𝓛) f

end LogPrismOver

end TauCeti
