/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.EtaleDescent

/-!
# Étale base change of log prisms

Let `f : R ⟶ R'` be an étale map of `p`-complete rings, `𝓛` a log structure on `Spf R` and `𝓛'` its restriction to `Spf R'`. The functor from
log prisms over `(R', 𝓛')` to log prisms over `(R, 𝓛)` has a left adjoint, the base change: the maps from the base change of `X` to `Z` are the
maps from `X` to `Z` (`proofs.md`, 9.11, first step of the proof).

## Main results

* `TauCeti.LogPrismOver.exists_etaleBaseChange`: the base change and its universal property.
* `TauCeti.LogPrismOver.isCover_of_etaleBaseChange`: the base changes to the members of a covering family of `Spf R` cover `X`.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure EtaleGeometry.HomOver

open PrismsOver (spfMap spfMap_comp)

open SpfCat (structureRing ofPrism ofRing)

variable {p : ℕ} [Fact p.Prime] {R R' : CompleteRing.{u} p} {f : R ⟶ R'}

namespace LogPrismOver

variable {𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)} {𝓛' : PrelogStructure (structureRing p) (SpfCat.ring R')}
  {h : HomOver ((ofRing p).map f) 𝓛.monoid 𝓛'.monoid} (H : IsInverseImage h)

/-- The base change along a given pushout. -/
private theorem exists_etaleBaseChange_aux (X : LogPrismOver 𝓛) {S : PrismsOver p R.ring} (g : X.base ⟶ S)
    (r : R'.ring ⟶ (quotientRing p).obj S.right)
    (sq : IsPushout ((ofRing p).map f) (spfMap X.base) (SpfCat.homMk r) ((ofPrism p).map g.right)) (hg : isEtale p g.right) :
    ∃ (X' : LogPrismOver 𝓛') (a : X ⟶ restrictObj H X'), isEtale p ((toPrism 𝓛).map a) ∧
      ∀ (Z : LogPrismOver 𝓛') (k : X ⟶ restrictObj H Z), ∃! l : X' ⟶ Z, a ≫ (restrict H).map l = k := by
  obtain ⟨X₁, a, e, he⟩ := X.exists_baseChange g
  subst e
  obtain rfl : Hom.base a = g := (Category.comp_id _).symm.trans he
  obtain ⟨X', hX'⟩ := exists_toElements_obj H X₁ ⟨r, sq.w.trans (spfMap_comp _)⟩
  obtain rfl : restrictObj H X' = X₁ := congrArg Functor.Elements.obj hX'
  have hr : X'.base.hom = r := by
    have h1 := congr_arg_heq (fun z : (lifts f 𝓛).Elements ↦ z.val) hX'
    exact congrArg Lift.hom (eq_of_heq h1)
  refine ⟨X', a, hg, fun Z k ↦ ?_⟩
  -- the map of prisms
  have h1 : (ofRing p).map f ≫ SpfCat.homMk Z.base.hom = spfMap X.base ≫ (ofPrism p).map (Hom.base k).right := (spfMap_comp (Hom.base k)).symm
  let b : X'.base.right ⟶ Z.base.right := sq.desc (SpfCat.homMk Z.base.hom) ((ofPrism p).map (Hom.base k).right) h1
  have hb : (Hom.base a).right ≫ b = (Hom.base k).right := sq.inr_desc _ _ h1
  have hb' : X'.base.hom ≫ (quotientRing p).map b = Z.base.hom := by
    rw [hr]
    exact sq.inl_desc _ _ h1
  let c : (restrictObj H X').base ⟶ (restrictObj H Z).base := StructuredArrow.homMk b
    ((Category.assoc _ _ _).trans (congrArg ((CompleteRing.toRing p).map f ≫ ·) hb'))
  obtain ⟨m, ⟨hm, hm'⟩, huniq⟩ := existsUnique_desc a k c (StructuredArrow.hom_ext _ _ hb)
  have hm₁ : (Hom.base m).right = b := congrArg CommaMorphism.right hm
  obtain ⟨l, hl⟩ := exists_restrict_map H m (by rw [hm₁]; exact hb')
  refine ⟨l, (congrArg (a ≫ ·) hl).trans hm', fun l' hl' ↦ (restrict H).map_injective (.trans ?_ hl.symm)⟩
  refine huniq _ ⟨StructuredArrow.hom_ext _ _ ?_, hl'⟩
  have h2 : X'.base.hom ≫ (quotientRing p).map (Hom.base l').right = Z.base.hom := StructuredArrow.w (Hom.base l')
  have h3 : (Hom.base a).right ≫ (Hom.base l').right = (Hom.base k).right := congrArg (fun k ↦ (Hom.base (𝓛 := 𝓛) k).right) hl'
  rw [hr] at h2
  exact sq.hom_ext (k := (ofPrism p).map (Hom.base l').right) (l := (ofPrism p).map b) (h2.trans (sq.inl_desc _ _ h1).symm) (h3.trans hb.symm)

/-- **Étale base change.** Maps from the base change of `X` to a log prism `Z` over `(R', 𝓛')` are maps from `X` to `Z` over `(R, 𝓛)`. -/
theorem exists_etaleBaseChange (hf : CompleteRing.isEtale p f) (X : LogPrismOver 𝓛) :
    ∃ (X' : LogPrismOver 𝓛') (a : X ⟶ restrictObj H X'), isEtale p ((toPrism 𝓛).map a) ∧
      ∀ (Z : LogPrismOver 𝓛') (k : X ⟶ restrictObj H Z), ∃! l : X' ⟶ Z, a ≫ (restrict H).map l = k := by
  obtain ⟨D, r, i, sq, hi, -⟩ := EtaleGeometry.exists_isPushout (f := (ofRing p).map f) hf (spfMap X.base)
  obtain T | T := D
  · exact i.elim
  · exact exists_etaleBaseChange_aux H X (S := StructuredArrow.mk (X.base.hom ≫ (quotientRing p).map i)) (StructuredArrow.homMk i rfl) r sq hi

/-- **The base changes to the members of a covering family** cover `X`. This holds for every family of maps `X ⟶ Y i` that all étale base changes
to the `B i` factor through. -/
theorem isCover_of_etaleBaseChange (X : LogPrismOver 𝓛) {ι : Type} [Finite ι] {B : ι → EtaleRing R}
    (hB : (covers (SpfCat.ring R)).IsCovering fun i ↦ fromSelf (X := SpfCat.ring R) (B i)) {Y : ι → LogPrismOver 𝓛} {a : ∀ i, X ⟶ Y i}
    (ha : ∀ i, isFlat p ((toPrism 𝓛).map (a i)))
    (H : ∀ (i : ι) (Z : LogPrismOver 𝓛) (k : X ⟶ Z), Lift (B i).obj.hom Z → ∃ l : Y i ⟶ Z, a i ≫ l = k) :
    isCover p (BoundedPrismCat.lift fun i ↦ (toPrism 𝓛).map (a i)) := by
  obtain ⟨Z, k, -, hk, hZ⟩ := X.exists_etaleCover hB
  choose l hl using fun i ↦ H i (Z i) (k i) (hZ i).some
  refine (isCover_lift_iff _).mpr ⟨ha, fun J hJ h ↦ ((isCover_lift_iff _).mp hk).2 J hJ fun i ↦ ?_⟩
  rw [← hl i, Functor.map_comp, toRingHom_comp, ← Ideal.map_map, h i, Ideal.map_top]

end LogPrismOver

end TauCeti
