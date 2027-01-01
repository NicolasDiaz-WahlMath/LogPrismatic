/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.FunctorRestrict
public import LogPrismatic.Prismatic.Log.LogPrismChart

/-!
# Trivial log structures on a functor

If `𝓛` is trivial, log prisms over `(X, 𝓛)` are bounded prisms `(A, I)` with an element of `X (A / I)`: the log prismatic site is the prismatic site of
`X` (`proofs.md`, 11.5 (e)).

## Main results

* `LogPrismOverFunctor.isEquivalence_toPoints`.

## Tau Ceti

Roadmap PrismaticCohomology, §6.1.
-/

public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure FormalFunctor PrismsOver

open SpfCat (structureRing ofPrism completeRing)

variable {p : ℕ} [Fact p.Prime] {X : FormalFunctor.{u} p}

namespace LogPrismOverFunctor

variable {𝓛 : LogFamily (structureRing p) X.onSpf} (h𝓛 : 𝓛.IsTrivial)
include h𝓛

private theorem existsUnique_hom_aux {T : CompleteRing.{u} p} {x : X.obj T} {Z Y : LogPrismOverFunctor 𝓛}
    (w : SpfCat.ring T ⟶ (ofPrism p).obj Z.base.obj) (hw : X.onSpf.map w x = Z.base.val) (g : Z.base ⟶ Y.base) : ∃! f : Z ⟶ Y, Hom.base f = g := by
  have hY : X.onSpf.map (w ≫ (ofPrism p).map g.hom) x = Y.base.val :=
    (X.onSpf.map_comp_apply w _ (spfPoint x)).trans ((congrArg _ hw).trans g.map_val)
  obtain ⟨Y', rfl, hY'⟩ := exists_ofPointObj_eq Y _ hY
  obtain ⟨Z', rfl, hZ'⟩ := exists_ofPointObj_eq Z w hw
  have hY' : spfMap Y'.base = w ≫ (ofPrism p).map g.hom := (Category.comp_id _).symm.trans hY'
  have hZ' : spfMap Z'.base = w := (Category.comp_id _).symm.trans hZ'
  have := LogPrismOver.isEquivalence_toPrismsOver (𝓛.isLogStructure (X := SpfCat.ring T) x) (h𝓛 _)
  let g' : Z'.base ⟶ Y'.base := StructuredArrow.homMk g.hom ((congrArg (· ≫ (ofPrism p).map g.hom) hZ').trans hY'.symm)
  obtain ⟨f, hf⟩ := (LogPrismOver.toPrismsOver (𝓛.log (spfPoint x))).map_surjective g'
  refine ⟨(ofPoint 𝓛 x).map f, Functor.Elements.hom_ext (congrArg CommaMorphism.right hf), fun f₁ h₁ ↦ ?_⟩
  have h₁ : Hom.base f₁ = g := h₁
  obtain ⟨f', rfl⟩ := exists_ofPoint_map (Z := Z') (Y := Y') f₁
    ((congrArg₂ (fun a (b : (ofPointObj Z').base ⟶ (ofPointObj Y').base) ↦ a ≫ (ofPrism p).map b.hom) hZ' h₁).trans hY'.symm)
  exact congrArg _ ((LogPrismOver.toPrismsOver (𝓛.log (spfPoint x))).map_injective ((StructuredArrow.hom_ext _ _
    (congrArg Functor.Elements.Hom.hom h₁)).trans hf.symm))

/-- **Trivial log structures give the theory without log structures** (`proofs.md`, 11.5 (e)). -/
theorem isEquivalence_toPoints : (toPoints 𝓛).IsEquivalence := by
  have key {Z Y : LogPrismOverFunctor 𝓛} (g : Z.base ⟶ Y.base) : ∃! f : Z ⟶ Y, Hom.base f = g :=
    existsUnique_hom_aux h𝓛 (T := (completeRing p).obj ((ofPrism p).obj Z.base.obj)) (x := Z.base.val) (SpfCat.homMk (𝟙 _)) (X.map_id_apply _ _) g
  refine { faithful := ⟨fun {Z Y f f'} h ↦ (key (Hom.base f')).unique h rfl⟩, full := ⟨fun g ↦ (key g).exists⟩, essSurj := ⟨fun z ↦ ?_⟩ }
  obtain @⟨A, a⟩ := z
  let T : CompleteRing.{u} p := (completeRing p).obj ((ofPrism p).obj A)
  let x : X.obj T := a
  let S : PrismsOver p T.ring := StructuredArrow.mk (𝟙 _)
  have := LogPrismOver.isEquivalence_toPrismsOver (𝓛.isLogStructure (X := SpfCat.ring T) x) (h𝓛 _)
  let e := (LogPrismOver.toPrismsOver (𝓛.log (spfPoint x))).objObjPreimageIso S
  exact ⟨(ofPoint 𝓛 x).obj ((LogPrismOver.toPrismsOver (𝓛.log (spfPoint x))).objPreimage S), ⟨Functor.Elements.isoMk ((StructuredArrow.proj _ _).mapIso e)
    ((map_point (x := x) e.hom).trans (X.map_id_apply T x))⟩⟩

end LogPrismOverFunctor

end TauCeti
