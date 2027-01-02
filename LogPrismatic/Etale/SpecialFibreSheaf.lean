/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.SiteCovers
public import LogPrismatic.Etale.SpecialFibreSite
public import LogPrismatic.Etale.SurjectiveCover

/-!
# Sheaves on the affine étale site are sheaves on the étale site of the special fibre

Let `Y` be a functor with a special fibre `X₁` that is covered by the reductions of étale points. The reduction of étale points is a fully faithful functor to
the small étale site of the scheme `X₁`, it preserves and reflects coverings, and every étale `X₁`-scheme is covered by reductions. So the sheaves on the
affine étale site of `Y` are the sheaves on the small étale site of `X₁` (`proofs.md`, 11.11 (b) and (c)).

## Main definitions

* `EtaleGeometry.SpecialFibre.toEtale h`: the reduction functor to the small étale site of the special fibre.
* `EtaleGeometry.SpecialFibre.sheafEquiv`: the equivalence between the categories of sheaves.

## Main results

* `EtaleGeometry.SpecialFibre.functorPushforward_mem_iff`: coverings are preserved and reflected.
* `EtaleGeometry.SpecialFibre.isDenseSubsite_toEtale`.

## Tau Ceti

Roadmap PrismaticCohomology, §1.0.
-/

@[expose] public section

universe u w

open CategoryTheory Limits AlgebraicGeometry Opposite

theorem AlgebraicGeometry.Scheme.mem_smallEtaleTopology_iff {Q : Scheme.{u}} {U : Q.Etale} {R : Sieve U} :
    R ∈ Q.smallEtaleTopology U ↔ ∀ x : U.left, ∃ (V : Q.Etale) (f : V ⟶ U) (y : V.left), R f ∧ f.left y = x := by
  have hm : MorphismProperty.IsMultiplicative @Etale.{u} := inferInstance
  have := hm.toIsStableUnderComposition
  have h1 : R ∈ Q.smallEtaleTopology U ↔ R ∈ Q.smallEtalePretopology.toGrothendieck U :=
    (congrArg (fun J : GrothendieckTopology Q.Etale ↦ R ∈ J U) 
      (smallGrothendieckTopology_eq_toGrothendieck_smallPretopology (P := @Etale.{u}) (Q := @Etale.{u}) Q le_rfl)).to_iff
  refine h1.trans ((mem_toGrothendieck_smallPretopology (P := @Etale.{u}) (Q := @Etale.{u}) U R).trans ?_)
  refine forall_congr' fun x ↦ exists₃_congr fun V f y ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩
  have : Etale U.hom := U.prop
  have : Etale (f.left ≫ U.hom) := (MorphismProperty.Over.w f).symm ▸ V.prop
  exact Etale.of_comp f.left U.hom

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜]

namespace SpecialFibre

open EtalePoints

variable {Y : 𝒜 ⥤ Type w} {𝔛 : SpecialFibre Y}

variable (h : 𝔛.IsLocallyEtale)

/-- **The reduction functor** to the small étale site of the special fibre. -/
noncomputable def toEtale : (etalePoints h).Siteᵒᵖ ⥤ 𝔛.scheme.Etale := reduction h ⋙ Scheme.AffineEtale.Spec _

instance : (toEtale h).Full := inferInstanceAs (reduction h ⋙ Scheme.AffineEtale.Spec _).Full

instance : (toEtale h).Faithful := inferInstanceAs (reduction h ⋙ Scheme.AffineEtale.Spec _).Faithful

/-- A map to the reduction of an étale point, in terms of schemes. -/
theorem toEtale_map_left {z z' : (etalePoints h).Siteᵒᵖ} (f : z ⟶ z') : ((toEtale h).map f).left = Spec.map (red.map (Site.base f.unop)) := rfl

/-- **Étale schemes over the special fibre are covered by reductions** of étale points. -/
theorem isCoverDense_toEtale (hc : 𝔛.IsCovered) : (toEtale h).IsCoverDense 𝔛.scheme.smallEtaleTopology where
  is_cover U := Scheme.mem_smallEtaleTopology_iff.mpr fun x ↦ by
    obtain ⟨S, s, hs, hx⟩ := hc (U.hom x)
    have := hs.etale
    have : Etale U.hom := U.prop
    obtain ⟨z, hz⟩ : x ∈ Set.range (pullback.fst U.hom (𝔛.pt s)) := (Scheme.Pullback.range_fst _ _).ge hx
    obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
    have := hW.isOpenImmersion_fromSpec
    let e : red.obj S ⟶ Γ(pullback U.hom (𝔛.pt s), W) := Spec.preimage (hW.fromSpec ≫ pullback.snd _ _)
    have he : Spec.map e = hW.fromSpec ≫ pullback.snd _ _ := Spec.map_preimage _
    have he' : Etale (Spec.map e) := by rw [he]; infer_instance
    obtain ⟨S', b, hb, i, hi⟩ := exists_isEt S e ((HasRingHomProperty.Spec_iff (P := @Etale)).mp he')
    let y : (etalePoints h).Site := .mk (Y.map b s) (hs.map hb)
    let l : Spec (red.obj S') ⟶ U.left := Spec.map i.inv ≫ hW.fromSpec ≫ pullback.fst _ _
    have hl : l ≫ U.hom = 𝔛.pt (Y.map b s) := by
      rw [𝔛.pt_map, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc hW.fromSpec, ← he, ← Category.assoc, ← Spec.map_comp, ← hi,
        Category.assoc, i.hom_inv_id, Category.comp_id]
    obtain ⟨w, rfl⟩ := hW.range_fromSpec.ge hzW
    refine ⟨(toEtale h).obj (op y), MorphismProperty.Over.homMk l hl trivial, Spec.map i.hom w, ⟨⟨_, 𝟙 _, _, Category.id_comp _⟩⟩, ?_⟩
    have h1 : Spec.map i.hom ≫ l = hW.fromSpec ≫ pullback.fst _ _ := by
      rw [← Category.assoc, ← Spec.map_comp, i.inv_hom_id, Spec.map_id, Category.id_comp]
    exact (congrArg (fun k : Spec _ ⟶ U.left ↦ k w) h1).trans hz

/-- **Coverings are preserved and reflected** by the reduction. -/
theorem functorPushforward_mem_iff {z : (etalePoints h).Siteᵒᵖ} {R : Sieve z} :
    R.functorPushforward (toEtale h) ∈ 𝔛.scheme.smallEtaleTopology ((toEtale h).obj z) ↔ R ∈ (etalePoints h).covers.topology z := by
  rw [Scheme.mem_smallEtaleTopology_iff]
  refine ⟨fun H ↦ ?_, fun ⟨ι, _, w, f, hf, hc⟩ x ↦ ?_⟩
  · have H' (x : Spec (red.obj z.unop.src)) : ∃ (w : (etalePoints h).Site) (f : z.unop ⟶ w), R f.op ∧ x ∈ Set.range (Spec.map (red.map (Site.base f))) := by
      obtain ⟨V, f, y, ⟨w, g, k, hg, rfl⟩, hy⟩ := H x
      exact ⟨w.unop, g.unop, hg, k.left y, hy⟩
    choose w f hf hx using H'
    obtain ⟨ι, hι, e, he⟩ := exists_finite_isEtaleCover (fun x ↦ Site.isEt_base (f x)) fun x ↦ ⟨x, hx x⟩
    exact ⟨ι, hι, _, _, fun i ↦ hf (e i), he⟩
  · obtain ⟨i, y, hy⟩ := (isEtaleCover_iff.mp hc).2 x
    exact ⟨_, (toEtale h).map (f i).op, y, Sieve.image_mem_functorPushforward _ _ (hf i), hy⟩

theorem isDenseSubsite_toEtale (hc : 𝔛.IsCovered) :
    (toEtale h).IsDenseSubsite (etalePoints h).covers.topology 𝔛.scheme.smallEtaleTopology :=
  have := isCoverDense_toEtale h hc
  { functorPushforward_mem_iff := functorPushforward_mem_iff h }

/-- **Sheaves on the affine étale site of `Y` are the sheaves on the small étale site of its special fibre**. -/
noncomputable def sheafEquiv (hc : 𝔛.IsCovered) [EssentiallySmall.{u} (etalePoints h).Site] (A : Type*) [Category* A] [HasLimitsOfSize.{u, u} A] :
    Sheaf (etalePoints h).covers.topology A ≌ Sheaf 𝔛.scheme.smallEtaleTopology A :=
  have := isDenseSubsite_toEtale h hc
  have (U : 𝔛.scheme.Etaleᵒᵖ) : HasLimitsOfShape (StructuredArrow U (toEtale h).op) A := hasLimitsOfShape_of_essentiallySmall.{u} _ _
  Functor.IsDenseSubsite.sheafEquiv _ _ (toEtale h) A

end SpecialFibre

end EtaleGeometry

end TauCeti
