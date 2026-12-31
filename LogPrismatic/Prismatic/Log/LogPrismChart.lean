/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.Trivial
public import LogPrismatic.Prismatic.Log.LogPrismSite
public import LogPrismatic.Prismatic.Log.SheafSite

/-!
# Log prisms over a log structure with a chart

Let `P → 𝓛(R)` be a chart of the log structure `𝓛` on `Spf R`. We show that the category `𝒞(R, 𝓛)` of log prisms over `𝓛` is equivalent to
the categories of log prisms over the chart `(R, P)`, with sheaves and without. If `𝓛` is trivial, it is equivalent to the category of
prisms over `R` (`proofs.md`, 9.7 (a) and (b)).

## Main definitions

* `TauCeti.LogPrismOver.toSheafLogPrism hψ`: the functor from `𝒞(R, 𝓛)` to log prisms over a chart.

## Main results

* `TauCeti.LogPrismOver.isEquivalence_toSheafLogPrism`: it is an equivalence.
* `TauCeti.LogPrismOver.isEquivalence_toPrismsOver`: trivial log structures give the theory without log structures.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.0a and §8.20.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure EtaleGeometry.HomOver PrismsOver

open SpfCat (structureRing ofPrism)

variable {p : ℕ} [Fact p.Prime] {R : CompleteRing.{u} p}

namespace LogPrismOver

variable {𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)} {P : Type u} [CommMonoid P] {θ : P →* R.ring} {h𝓛 : 𝓛.IsLogStructure}
  {ψ : P →* 𝓛.monoid.obj (self (SpfCat.ring R))}
  {hψ : ∀ x, 𝓛.str (self (SpfCat.ring R)) (ψ x) = toSelf (𝒪 := structureRing p) (SpfCat.ring R) (θ x)}

/-- The map `P → 𝓛(R) → (M / (1 + I))(A)`. -/
noncomputable def chart (ψ : P →* 𝓛.monoid.obj (self (SpfCat.ring R))) (X : LogPrismOver 𝓛) :
    P →* X.log.reduction.monoid.obj (EtaleGeometry.self X.base.right) := X.strMap.sections.comp ψ

include hψ in
theorem str_chart (X : LogPrismOver 𝓛) (q : P) : X.log.reduction.str (EtaleGeometry.self X.base.right) (chart ψ X q) =
    toSelf (𝒪 := quotientRing p) X.base.right (X.base.chart θ q) :=
  (IsOver.str_sections X.isInverseImage.isOver (ψ q)).trans ((congrArg _ (hψ q)).trans (map_selfMap_toSelf (g := spfMap X.base) (𝒪 := structureRing p) (θ q)))

/-- A log prism over a log structure with a chart, as a log prism over the chart. -/
noncomputable def toSheafLogPrismObj (H : IsChart h𝓛 ψ hψ) (X : LogPrismOver 𝓛) : SheafLogPrism p θ where
  base := X.base
  log := X.log
  isLogStructure := X.isLogStructure
  isCancelMul := X.isCancelMul
  deltaLog := X.deltaLog
  chart := chart ψ X
  str_chart := str_chart (hψ := hψ) X
  isChart := (isChart_toSpf_iff _ _ _).mp
    ((H.isInverseImage_iff X.isInverseImage.isLogStructure X.isInverseImage.isOver (str_chart (hψ := hψ) X)).mp X.isInverseImage)

variable (H : IsChart h𝓛 ψ hψ)

/-- **The functor to log prisms over a chart** (`proofs.md`, 9.7 (a)). -/
noncomputable def toSheafLogPrism : LogPrismOver 𝓛 ⥤ SheafLogPrism p θ where
  obj := toSheafLogPrismObj H
  map f := ⟨Hom.base f, Hom.log f, Hom.isOver f, Hom.isCompatible f, fun q ↦
    (IsComp.sections (spfMap_comp (Hom.base f)) (Hom.isComp f) (ψ q)).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem toSheafLogPrism_comp : toSheafLogPrism H ⋙ SheafLogPrism.toPrismsOver p θ = toPrismsOver 𝓛 := rfl

include H in
/-- Homomorphisms from `𝓛` are determined by their values on the chart. -/
theorem homOver_ext {S : PrismsOver p R.ring} {N : PrelogStructure (structureRing p) (SpfCat.quot S.right)} (hN : N.IsLogStructure)
    {s t : HomOver (spfMap S) 𝓛.monoid N.monoid} (hs : IsOver (spfMap S) s) (ht : IsOver (spfMap S) t)
    (h : ∀ q, s.sections (ψ q) = t.sections (ψ q)) : s = t :=
  (H.isAssociated.existsUnique_of_const hN (t.sections.comp ψ) fun q ↦
    (IsOver.str_sections ht (ψ q)).trans ((congrArg _ (hψ q)).trans (map_selfMap_toSelf (𝒪 := structureRing p) (g := spfMap S) (θ q)))).unique
      ⟨hs, fun q ↦ (congrArg _ (constSections_constHom ..)).trans (h q)⟩ ⟨ht, fun _ ↦ congrArg _ (constSections_constHom ..)⟩

instance : (toSheafLogPrism (p := p) H).Faithful where
  map_injective {X Y f g} h := by
    have h1 : Hom.base f = Hom.base g := congrArg SheafLogPrism.Hom.base h
    refine hom_ext h1 fun k w w' x ↦ ?_
    have key {f' g' : SheafLogPrism.Hom (toSheafLogPrismObj H X) (toSheafLogPrismObj H Y)} (e : f' = g')
        (w : _ = f'.base.right ≫ _) (w' : _ = g'.base.right ≫ _) : f'.log.app k w x = g'.log.app k w' x := by subst e; rfl
    exact key h w w'

instance : (toSheafLogPrism (p := p) H).Full where
  map_surjective {X Y} f := by
    obtain ⟨a, l, h1, h2, h3⟩ := f
    have h4 : IsComp X.strMap (reductionHomOver l h1).toSpf Y.strMap := by
      obtain ⟨σ, hσ⟩ := exists_isComp X.strMap (reductionHomOver l h1).toSpf (spfMap_comp a)
      have h5 : IsOver (M' := X.log.reduction.toSpf) _ X.strMap := X.isInverseImage.isOver
      have h6 : IsOver (M := X.log.reduction.toSpf) (M' := Y.log.reduction.toSpf) _ (reductionHomOver l h1).toSpf :=
        isOver_toSpf_iff.mpr (isOver_reductionHomOver l h1)
      obtain rfl : σ = Y.strMap := homOver_ext H Y.isInverseImage.isLogStructure (IsOver.of_isComp (spfMap_comp a) h5 h6 hσ)
        Y.isInverseImage.isOver fun q ↦ (IsComp.sections (spfMap_comp a) hσ (ψ q)).trans (h3 q)
      exact @hσ
    exact ⟨⟨a, l, h1, h2, h4⟩, rfl⟩

instance : (toSheafLogPrism (p := p) H).EssSurj where
  mem_essImage Z := by
    obtain ⟨S, M, hM, hc, D, c, hc', hchart⟩ := Z
    have hN : M.reduction.toSpf.IsLogStructure := isLogStructure_toSpf_iff.mpr (hM.reduction hc)
    obtain ⟨σ, ⟨h1, h2⟩, -⟩ := H.isAssociated.existsUnique_of_const (g := spfMap S) hN c hc'
    have h3 : σ.sections.comp ψ = c := MonoidHom.ext fun q ↦ (congrArg _ (constSections_constHom ..).symm).trans (h2 q)
    subst h3
    have h4 : IsInverseImage (L' := M.reduction.toSpf) σ := (H.isInverseImage_iff hN h1 hc').mpr ((isChart_toSpf_iff (hM.reduction hc) _ hc').mpr hchart)
    exact ⟨⟨S, M, hM, hc, D, σ, h4⟩, ⟨Iso.refl _⟩⟩

/-- **Log prisms over a log structure with a chart are the log prisms over the chart** (`proofs.md`, 9.7 (a)). -/
instance isEquivalence_toSheafLogPrism : (toSheafLogPrism (p := p) H).IsEquivalence where

/-- **Trivial log structures give the theory without log structures** (`proofs.md`, 9.7 (b)). -/
theorem isEquivalence_toPrismsOver (h𝓛 : 𝓛.IsLogStructure) (h : 𝓛.IsTrivial) : (toPrismsOver 𝓛).IsEquivalence := by
  let θ : PUnit.{u + 1} →* R.ring := 1
  have h0 (x : PUnit.{u + 1}) : 𝓛.str (self (SpfCat.ring R)) ((1 : PUnit.{u + 1} →* 𝓛.monoid.obj (self (SpfCat.ring R))) x) =
    toSelf (𝒪 := structureRing p) (SpfCat.ring R) (θ x) := (map_one _).trans (map_one _).symm
  have H : IsChart (φ := θ) h𝓛 1 h0 := h𝓛.isChart_one h
  have h1 := SheafLogPrism.isEquivalence_toPrismsOver (p := p) (θ := θ) fun _ ↦ isUnit_one
  have h2 : (toSheafLogPrism (p := p) H).IsEquivalence := isEquivalence_toSheafLogPrism H
  exact Functor.isEquivalence_trans (toSheafLogPrism (p := p) H) (SheafLogPrism.toPrismsOver p θ)

end LogPrismOver

end TauCeti
