/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Etale.Product
public import LogPrismatic.Prismatic.Log.LogPrismBaseChange
public import LogPrismatic.Prismatic.Site

/-!
# The site of log prisms over a log structure

The category `𝒞(R, 𝓛)` of log prisms over a log structure has pushouts along flat maps and finite products, and the functor to bounded prisms
preserves them (`proofs.md`, 9.8 (c)). So the general results on sheaves and crystals apply to `𝒞(R, 𝓛)` with the flat topology.

## Main results

* The instances `HasFlatPushouts`, `HasFiniteProducts`, `PreservesFiniteProducts` and `HasEpiProjections` for `LogPrismOver.toPrism 𝓛`.
* `TauCeti.LogPrismOver.exists_isLimit_pi`: finite products.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.0a and §8.20.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure SpfCat EtaleGeometry.HomOver PrismsOver

variable {p : ℕ} [Fact p.Prime] {R : CompleteRing.{u} p}

namespace LogPrismOver

variable {𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)}

instance : HasFlatPushouts (toPrism 𝓛) where
  exists_isPushout f g hf := by
    obtain ⟨B, h, i, sq, -⟩ := HasFlatPushouts.exists_isPushout (U := PrismsOver.toPrism p R.ring) (Hom.base f) (Hom.base g) hf
    obtain ⟨W, h', i', sq', sq''⟩ := IsOpfiberedInGroupoids.exists_isPushout (toPrismsOver 𝓛) f g sq
    exact ⟨W, h', i', sq', isPushout_map (U := PrismsOver.toPrism p R.ring) sq'' hf⟩

/-- **Finite products of log prisms** (`proofs.md`, 9.8 (c)). -/
theorem exists_isLimit_pi {ι : Type} [Finite ι] (X : ι → LogPrismOver 𝓛) : ∃ (P : LogPrismOver 𝓛) (π : ∀ i, P ⟶ X i),
    Nonempty (IsLimit (Fan.mk P π)) ∧ Nonempty (IsLimit (Fan.mk P.base fun i ↦ Hom.base (π i))) := by
  let S := PrismsOver.pi fun i ↦ (X i).base
  let q (i : ι) : S ⟶ (X i).base := PrismsOver.proj _ i
  let a (i : ι) : S.right ⟶ (X i).base.right := (q i).right
  have ha : IsDisjointCover a := isDisjointCover_proj _
  have ha' : IsDisjointCover fun i ↦ (ofPrism p).map (a i) := isDisjointCover_proj_spf _
  obtain ⟨M, π, hM, hπ, hc⟩ := ha.exists_logStructure (𝒪 := BoundedPrismCat.ring p) (N := fun i ↦ (X i).log) fun i ↦ (X i).isLogStructure
  have hc := hc fun i ↦ (X i).isCancelMul
  obtain ⟨D, hD⟩ := ha.exists_deltaLog (fun i ↦ (X i).deltaLog) fun i ↦ (hπ i).isOver
  let r (i : ι) : HomOver ((ofPrism p).map (a i)) M.reduction.toSpf.monoid (X i).log.reduction.toSpf.monoid :=
    (reductionHomOver (π i) (hπ i).isOver).toSpf
  have hr (i : ι) : IsInverseImage (L := M.reduction.toSpf) (L' := (X i).log.reduction.toSpf) (r i) :=
    isInverseImage_toSpf_iff.mpr ((hπ i).reduction (X i).isCancelMul)
  have hM' : M.reduction.toSpf.IsLogStructure := isLogStructure_toSpf_iff.mpr (hM.reduction hc)
  have hr' (i : ι) : (r i).BijectiveOnIsos := (isInverseImage_iff_bijective (ha'.isEt i) hM' (hr i).isLogStructure (hr i).isOver).mp (hr i)
  have hσ := ha'.existsUnique_lift hM'.isMonoidSheaf hr' (g := spfMap S) (fun i ↦ spfMap_comp (q i)) fun i ↦ (X i).strMap
  obtain ⟨σ, hσ', -⟩ := hσ
  have hσo : IsOver (M' := M.reduction.toSpf) (spfMap S) σ := ha'.isOver_of_isComp (M := M.reduction.toSpf) (N := fun i ↦ (X i).log.reduction.toSpf)
    (fun i ↦ spfMap_comp (q i)) (fun i ↦ (hr i).isOver) (fun i ↦ (X i).isInverseImage.isOver) hσ'
  let P : LogPrismOver 𝓛 := ⟨S, M, hM, hc, D, σ, isInverseImage_of_cover hM' hσo ha'.isEt ha'.isCovering hr (fun i ↦ spfMap_comp (q i)) hσ'
    fun i ↦ (X i).isInverseImage⟩
  let π' (i : ι) : P ⟶ X i := ⟨q i, π i, (hπ i).isOver, hD i, hσ' i⟩
  have huniq {T : LogPrismOver 𝓛} (f : ∀ i, T ⟶ X i) : ∃! l : T ⟶ P, ∀ i, l ≫ π' i = f i := by
    let l₀ : T.base ⟶ S := PrismsOver.lift fun i ↦ Hom.base (f i)
    have hl₀ (i : ι) : l₀ ≫ q i = Hom.base (f i) := PrismsOver.lift_proj _ _ i
    have hl₁ (i : ι) : l₀.right ≫ a i = (Hom.base (f i)).right := congrArg CommaMorphism.right (hl₀ i)
    obtain ⟨l, hl, hl'⟩ := ha.existsUnique_lift hM.isMonoidSheaf (fun i ↦ (isInverseImage_iff_bijective (ha.isEt i) hM (hπ i).isLogStructure
      (hπ i).isOver).mp (hπ i)) hl₁ fun i ↦ Hom.log (f i)
    have hlo : IsOver l₀.right l := ha.isOver_of_isComp hl₁ (fun i ↦ (hπ i).isOver) (fun i ↦ Hom.isOver (f i)) hl
    have hlσ : IsComp T.strMap (reductionHomOver l hlo).toSpf σ := by
      obtain ⟨σ', h1⟩ := exists_isComp T.strMap (reductionHomOver l hlo).toSpf (spfMap_comp l₀)
      have h2 (i : ι) : IsComp σ' (r i) (X i).strMap := by
        have h3 : IsComp (reductionHomOver l hlo).toSpf (r i) (reductionHomOver (Hom.log (f i)) (Hom.isOver (f i))).toSpf :=
          isComp_toSpf_iff.mpr (isComp_reductionHomOver (hl i) _ _ _)
        have h4 : IsComp σ' (r i) (X i).strMap := IsComp.assoc' (spfMap_comp l₀)
          (((ofPrism p).map_comp _ _).symm.trans (congrArg (ofPrism p).map (hl₁ i))) h1 h3 (Hom.isComp (f i))
        exact @h4
      have h5 : σ' = σ := (ha'.existsUnique_lift hM'.isMonoidSheaf hr' (g := spfMap S) (fun i ↦ spfMap_comp (q i)) fun i ↦ (X i).strMap).unique h2 hσ'
      subst h5
      exact @h1
    refine ⟨⟨l₀, l, hlo, ha.isCompatible hD hl₁ (fun i ↦ Hom.isCompatible (f i)) hl, hlσ⟩, fun i ↦ comp_eq_of_isComp (g := π' i) (hl₀ i) (hl i), ?_⟩
    rintro ⟨m₀, m, h1, h2, h3⟩ hm
    obtain rfl : m₀ = l₀ := Fan.IsLimit.hom_ext (PrismsOver.isLimitPi _) _ _ fun i ↦ (congrArg Hom.base (hm i)).trans (hl₀ i).symm
    obtain rfl : m = l := hl' m fun i ↦ by
      rw [← hm i]
      exact isComp_comp m (π i)
    rfl
  refine ⟨P, π', ⟨Fan.IsLimit.mk _ (fun s ↦ (huniq s.proj).choose) (fun s ↦ (huniq s.proj).choose_spec.1) fun s m hm ↦
    (huniq s.proj).choose_spec.2 m hm⟩, ⟨PrismsOver.isLimitPi _⟩⟩

instance : HasFiniteProducts (LogPrismOver 𝓛) := ⟨fun _ ↦ ⟨fun F ↦ by
  obtain ⟨P, π, ⟨h⟩, -⟩ := exists_isLimit_pi (F.obj ∘ Discrete.mk)
  have : HasLimit (Discrete.functor (F.obj ∘ Discrete.mk)) := ⟨⟨_, h⟩⟩
  exact hasLimit_of_iso Discrete.natIsoFunctor.symm⟩⟩

instance : PreservesFiniteProducts (toPrismsOver 𝓛) := ⟨fun n ↦ ⟨fun {K} ↦ by
  obtain ⟨P, π, ⟨h⟩, ⟨h'⟩⟩ := exists_isLimit_pi (K.obj ∘ Discrete.mk)
  have h1 : PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk)) (toPrismsOver 𝓛) :=
    preservesLimit_of_preserves_limit_cone h ((isLimitMapConeFanMkEquiv _ _ _).symm h')
  exact preservesLimit_of_iso_diagram _ (Discrete.natIsoFunctor (F := K)).symm⟩⟩

instance : PreservesFiniteProducts (toPrism 𝓛) := comp_preservesFiniteProducts _ _

/-- The functor to prisms is not faithful, but the projections of finite products are epimorphisms (`proofs.md`, 9.8 (c)). -/
instance : HasEpiProjections (toPrism 𝓛) where
  eq_of_comp_eq {_ _ _ _ π} hπ {i _ _ _} h := by
    have h1 := isLimitFanMkObjOfIsLimit (toPrismsOver 𝓛) _ _ hπ
    exact hom_ext_of_isComp (e := π i) (HasEpiProjections.eq_of_comp_eq (U := PrismsOver.toPrism p R.ring) h1 (congrArg Hom.base h))
      (isInverseImage_log (π i)) h

end LogPrismOver

end TauCeti
