/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.SpecialFibre
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# The affine étale site and the étale site of the special fibre

Let `Y` be a functor with a special fibre `X₁`. The reduction is a fully faithful functor from the affine étale site of `Y` to the affine étale site of
the scheme `X₁` (`proofs.md`, 11.11 (a)). In particular the affine étale site of `Y` is essentially small.
`LogPrismatic.Etale.SpecialFibreSheaf` compares the coverings and the sheaves.

## Main definitions

* `EtaleGeometry.SpecialFibre.reduction h`: the functor.

## Main results

* `EtaleGeometry.SpecialFibre.reduction` is full and faithful, and the instance `EssentiallySmall (etalePoints h).Site`.

## Tau Ceti

Roadmap PrismaticCohomology, §1.0. Together with `LogPrismatic.Etale.Geometry`.
-/

@[expose] public section

universe u w

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜]

namespace SpecialFibre

variable {Y : 𝒜 ⥤ Type w} {𝔛 : SpecialFibre Y} (h : 𝔛.IsLocallyEtale)

open EtalePoints

/-- The reduction of an étale point, as an object of the affine étale site of the special fibre. -/
noncomputable def reductionObj (z : (etalePoints h).Site) : 𝔛.scheme.AffineEtale :=
  have := z.property.etale
  Scheme.AffineEtale.mk (𝔛.pt z.pt)

/-- The maps between the reductions are the maps of rings that are compatible with the maps to the special fibre. -/
noncomputable def reductionHom {z z' : (etalePoints h).Site} (g : red.obj z'.src ⟶ red.obj z.src) (w : Spec.map g ≫ 𝔛.pt z'.pt = 𝔛.pt z.pt) :
    reductionObj h z ⟶ reductionObj h z' := MorphismProperty.CostructuredArrow.homMk (F := Scheme.Spec) g.op trivial w

theorem reductionObj_hom_ext {z z' : (etalePoints h).Site} {f g : reductionObj h z ⟶ reductionObj h z'} (e : f.left = g.left) : f = g :=
  MorphismProperty.CostructuredArrow.Hom.ext (F := Scheme.Spec) e

theorem exists_reductionHom {z z' : (etalePoints h).Site} (f : reductionObj h z ⟶ reductionObj h z') :
    ∃ (g : red.obj z'.src ⟶ red.obj z.src) (w : Spec.map g ≫ 𝔛.pt z'.pt = 𝔛.pt z.pt), reductionHom h g w = f :=
  ⟨f.left.unop, f.w.trans (Category.comp_id _), reductionObj_hom_ext h rfl⟩

/-- **The reduction functor** from the affine étale site of `Y` to the affine étale site of the special fibre. -/
noncomputable def reduction : (etalePoints h).Siteᵒᵖ ⥤ 𝔛.scheme.AffineEtale where
  obj z := reductionObj h z.unop
  map {z z'} f := reductionHom h (red.map (Site.base f.unop)) (by
    rw [← 𝔛.pt_map (Site.base f.unop) z'.unop.pt, Site.map_pt])
  map_id z := reductionObj_hom_ext h (congrArg Quiver.Hom.op (red.map_id _))
  map_comp f g := reductionObj_hom_ext h (congrArg Quiver.Hom.op (red.map_comp _ _))

instance : (reduction h).Faithful where
  map_injective {z z' f g} e := by
    have h1 : red.map (Site.base f.unop) = red.map (Site.base g.unop) := Quiver.Hom.op_inj (congrArg (fun k ↦ k.left) e)
    refine Quiver.Hom.unop_inj (Site.hom_ext ((z'.unop.property : 𝔛.IsEtalePoint _).hom_ext h1 ?_))
    rw [Site.map_pt, Site.map_pt]

instance : (reduction h).Full where
  map_surjective {z z'} f := by
    obtain ⟨g, w, rfl⟩ := exists_reductionHom h f
    obtain ⟨k, ⟨h1, h2⟩, -⟩ := (z'.unop.property : 𝔛.IsEtalePoint _).existsUnique z.unop.pt g w
    exact ⟨(Site.homMk k h2).op, reductionObj_hom_ext h (congrArg Quiver.Hom.op h1)⟩

/-- **The affine étale site is essentially small.** -/
instance : EssentiallySmall.{u} (etalePoints h).Site := by
  have h1 : EssentiallySmall.{u} (etalePoints h).Siteᵒᵖ := essentiallySmall_of_fully_faithful (reduction h)
  exact (essentiallySmall_congr (opOpEquivalence _)).mp inferInstance

end SpecialFibre

end EtaleGeometry

end TauCeti
