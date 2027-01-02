/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Etale.SiteProduct
public import LogPrismatic.Prismatic.Log.FunctorRestrict
public import LogPrismatic.Prismatic.Log.LogPrismSite

/-!
# The conditions for descent, over a functor

Let `𝓛` be a log structure on a functor `X`. The category of log prisms over `(X, 𝓛)` has pushouts along flat maps. If `X` is additive, it has finite
products, and their projections are epimorphisms (`proofs.md`, 11.5). So descent, the computation of crystals by a covering object and the comparison
with sheaves hold for it.

The proof for products reduces to `X = Spf T`: a log prism `W` over `(X, 𝓛)` with maps to all `Y i` lies over the ring `T` of its point, and so do the
`Y i`.

## Main results

* The instances `HasFlatPushouts`, `HasFiniteProducts`, `PreservesFiniteProducts` and `HasEpiProjections` for `LogPrismOverFunctor.toPrism 𝓛`.
* `LogPrismOverFunctor.nonempty_isLimit`: disjoint covers are product cones.
* `LogPrismOverFunctor.exists_isLimit_pi`: finite products.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.0a and §8.20.
-/

@[expose] public section

universe u v w

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure EtaleGeometry.HomOver FormalFunctor PrismsOver

open SpfCat (structureRing ofPrism completeRing)

variable {p : ℕ} [Fact p.Prime]

/-- A functor to bounded prisms that is opfibered in groupoids has pushouts along flat maps. -/
theorem HasFlatPushouts.of_isOpfiberedInGroupoids {𝒞 : Type w} [Category.{v} 𝒞] (U : 𝒞 ⥤ BoundedPrismCat.{u} p) [IsOpfiberedInGroupoids U] :
    HasFlatPushouts U where
  exists_isPushout f g hf := by
    obtain ⟨_, _, _, sq, -⟩ := BoundedPrismCat.exists_isPushout (U.map f) (U.map g) hf
    exact IsOpfiberedInGroupoids.exists_isPushout U f g sq

namespace LogPrismOverFunctor

variable {X : FormalFunctor.{u} p} {𝓛 : LogFamily (structureRing p) X.onSpf}

instance : HasFlatPushouts (toPrism 𝓛) := .of_isOpfiberedInGroupoids _

variable {ι : Type} [Finite ι]

/-- The points of an additive functor with values in the product of the `A i / I i`. -/
theorem bijective_onPrism [X.IsAdditive] {A : BoundedPrismCat.{u} p} {B : ι → BoundedPrismCat.{u} p} {a : ∀ i, A ⟶ B i} (ha : IsDisjointCover a) :
    Function.Bijective fun (t : X.onPrism.obj A) i ↦ X.onPrism.map (a i) t :=
  IsAdditive.bijective (X := X) (fun i ↦ (completeRing p).map ((ofPrism p).map (a i))) (ha.ofPrism.bijective_ring (𝒪 := structureRing p))

/-- Auxiliary form of `existsUnique_lift`, where all log prisms lie over a ring `T`. -/
private theorem existsUnique_lift_aux {T : CompleteRing.{u} p} {x : X.obj T} {W P : LogPrismOverFunctor 𝓛} {Y : ι → LogPrismOverFunctor 𝓛}
    {π : ∀ i, P ⟶ Y i} (h : IsDisjointCover fun i ↦ (toPrism 𝓛).map (π i)) (w : SpfCat.ring T ⟶ (ofPrism p).obj W.base.obj)
    (hw : X.onSpf.map w x = W.base.val) (k : ∀ i, W ⟶ Y i) (g : W.base.obj ⟶ P.base.obj) (hg : X.onPrism.map g W.base.val = P.base.val)
    (hgk : ∀ i, g ≫ (toPrism 𝓛).map (π i) = (toPrism 𝓛).map (k i)) :
    ∃! l : W ⟶ P, (toPrism 𝓛).map l = g ∧ ∀ i, l ≫ π i = k i := by
  have key (A : BoundedPrismCat.{u} p) (a : W.base.obj ⟶ A) : X.onSpf.map (w ≫ (ofPrism p).map a) x = X.onPrism.map a W.base.val :=
    (X.onSpf.map_comp_apply w _ (spfPoint x)).trans (congrArg _ hw)
  obtain ⟨P', rfl, hP⟩ := exists_ofPointObj_eq P (w ≫ (ofPrism p).map g) ((key _ g).trans hg)
  choose Y' hY hY' using fun i ↦ exists_ofPointObj_eq (Y i) (w ≫ (ofPrism p).map ((toPrism 𝓛).map (k i)))
    ((key _ _).trans (Hom.base (k i)).map_val)
  obtain rfl : (fun i ↦ ofPointObj (Y' i)) = Y := funext hY
  obtain ⟨W', rfl, hW⟩ := exists_ofPointObj_eq W w hw
  have hP : spfMap P'.base = w ≫ (ofPrism p).map g := (Category.comp_id _).symm.trans hP
  have hW : spfMap W'.base = w := (Category.comp_id _).symm.trans hW
  have hY' (i : ι) : spfMap (Y' i).base = w ≫ (ofPrism p).map ((toPrism 𝓛).map (k i)) := (Category.comp_id _).symm.trans (hY' i)
  choose k' hk' using fun i ↦ exists_ofPoint_map (Z := W') (Y := Y' i) (k i) ((congrArg (· ≫ _) hW).trans (hY' i).symm)
  choose π' hπ' using fun i ↦ exists_ofPoint_map (Z := P') (Y := Y' i) (π i) (by
    refine (congrArg (· ≫ _) hP).trans (((Category.assoc _ _ _).trans (congrArg (w ≫ ·) ?_)).trans (hY' i).symm)
    exact ((ofPrism p).map_comp _ _).symm.trans (congrArg (ofPrism p).map (hgk i)))
  have h1 : IsDisjointCover fun i ↦ (LogPrismOver.toPrism _).map (π' i) := by
    have h2 : (fun i ↦ (toPrism 𝓛).map ((ofPoint 𝓛 x).map (π' i))) = fun i ↦ (toPrism 𝓛).map (π i) := funext fun i ↦ congrArg (toPrism 𝓛).map (hπ' i)
    rw [← h2] at h
    exact h
  obtain ⟨hl⟩ := (isDisjointCover_iff (LogPrismOver.toPrism _)).mp h1
  let l : W' ⟶ P' := Fan.IsLimit.lift hl k'
  have hlk (i : ι) : l ≫ π' i = k' i := Fan.IsLimit.fac hl k' i
  obtain ⟨hp⟩ := nonempty_isLimit_of_isDisjointCover h
  have hk (i : ι) : (ofPoint 𝓛 x).map l ≫ π i = k i := by
    rw [← hπ' i, ← hk' i, ← hlk i]
    exact ((ofPoint 𝓛 x).map_comp l (π' i)).symm
  refine ⟨(ofPoint 𝓛 x).map l, ⟨Fan.IsLimit.hom_ext hp _ _ fun i ↦ ?_, hk⟩, fun m ⟨h3, h4⟩ ↦ ?_⟩
  · exact ((toPrism 𝓛).map_comp _ _).symm.trans ((congrArg (toPrism 𝓛).map (hk i)).trans (hgk i).symm)
  · obtain ⟨m', rfl⟩ := exists_ofPoint_map (Z := W') (Y := P') m ((congrArg₂ (fun a b ↦ a ≫ (ofPrism p).map b) hW h3).trans hP.symm)
    exact congrArg _ (Fan.IsLimit.hom_ext hl _ _ fun i ↦ (ofPoint 𝓛 x).map_injective (by
      exact ((ofPoint 𝓛 x).map_comp m' (π' i)).trans ((congrArg (_ ≫ ·) (hπ' i)).trans ((h4 i).trans
        ((hk' i).symm.trans (congrArg (ofPoint 𝓛 x).map (hlk i).symm))))))

/-- Maps to a log prism that is a disjoint union on the level of prisms. Here the map `g` of prisms is given. -/
theorem existsUnique_lift {W P : LogPrismOverFunctor 𝓛} {Y : ι → LogPrismOverFunctor 𝓛} {π : ∀ i, P ⟶ Y i}
    (h : IsDisjointCover fun i ↦ (toPrism 𝓛).map (π i)) (k : ∀ i, W ⟶ Y i) (g : W.base.obj ⟶ P.base.obj) (hg : X.onPrism.map g W.base.val = P.base.val)
    (hgk : ∀ i, g ≫ (toPrism 𝓛).map (π i) = (toPrism 𝓛).map (k i)) :
    ∃! l : W ⟶ P, (toPrism 𝓛).map l = g ∧ ∀ i, l ≫ π i = k i :=
  existsUnique_lift_aux (T := (completeRing p).obj ((ofPrism p).obj W.base.obj)) (x := W.base.val) h (SpfCat.homMk (𝟙 _)) (X.map_id_apply _ _) k g hg hgk

variable [X.IsAdditive]

/-- **Disjoint covers are product cones** (`proofs.md`, 11.5 (d)). -/
theorem nonempty_isLimit {P : LogPrismOverFunctor 𝓛} {Y : ι → LogPrismOverFunctor 𝓛} {π : ∀ i, P ⟶ Y i}
    (h : IsDisjointCover fun i ↦ (toPrism 𝓛).map (π i)) : Nonempty (IsLimit (Fan.mk P π)) := by
  obtain ⟨hp⟩ := nonempty_isLimit_of_isDisjointCover h
  have key {W : LogPrismOverFunctor 𝓛} (k : ∀ i, W ⟶ Y i) : ∃! l : W ⟶ P, ∀ i, l ≫ π i = k i := by
    let g : W.base.obj ⟶ P.base.obj := Fan.IsLimit.lift hp fun i ↦ (toPrism 𝓛).map (k i)
    have hg (i : ι) : g ≫ (toPrism 𝓛).map (π i) = (toPrism 𝓛).map (k i) := Fan.IsLimit.fac hp _ i
    obtain ⟨l, ⟨h1, h2⟩, h3⟩ := existsUnique_lift h k g ((bijective_onPrism h).1 (funext fun i ↦ by
      refine (X.onPrism.map_comp_apply g ((toPrism 𝓛).map (π i)) W.base.val).symm.trans (.trans ?_ (Hom.base (π i)).map_val.symm)
      exact (congrArg (fun a ↦ X.onPrism.map a W.base.val) (hg i)).trans (Hom.base (k i)).map_val)) hg
    refine ⟨l, h2, fun m hm ↦ h3 m ⟨Fan.IsLimit.hom_ext hp _ _ fun i ↦ ?_, hm⟩⟩
    exact ((toPrism 𝓛).map_comp _ _).symm.trans ((congrArg (toPrism 𝓛).map (hm i)).trans (hg i).symm)
  exact ⟨Fan.IsLimit.mk _ (fun s ↦ (key s.proj).choose) (fun s ↦ (key s.proj).choose_spec.1) fun s m hm ↦ (key s.proj).choose_spec.2 m hm⟩

/-- Auxiliary form of `exists_isLimit_pi`, for log prisms that lie over a ring `T`. -/
private theorem exists_isLimit_pi_aux {T : CompleteRing.{u} p} {x : X.obj T} {Y : ι → LogPrismOverFunctor 𝓛}
    (h : ∀ i, ∃ Y' : LogPrismOver (𝓛.log (spfPoint x)), ofPointObj Y' = Y i) : ∃ (P : LogPrismOverFunctor 𝓛) (π : ∀ i, P ⟶ Y i),
      Nonempty (IsLimit (Fan.mk P π)) ∧ IsDisjointCover fun i ↦ (toPrism 𝓛).map (π i) := by
  choose Y' hY using h
  obtain rfl : (fun i ↦ ofPointObj (Y' i)) = Y := funext hY
  have hl : IsLimit (Fan.mk (∏ᶜ Y') (Pi.π Y')) := productIsProduct Y'
  have h1 := (isDisjointCover_iff (LogPrismOver.toPrism _)).mpr ⟨hl⟩
  exact ⟨(ofPoint 𝓛 x).obj (∏ᶜ Y'), fun i ↦ (ofPoint 𝓛 x).map (Pi.π Y' i), nonempty_isLimit h1, h1⟩

/-- **Finite products of log prisms** (`proofs.md`, 11.5 (d)). -/
theorem exists_isLimit_pi (Y : ι → LogPrismOverFunctor 𝓛) : ∃ (P : LogPrismOverFunctor 𝓛) (π : ∀ i, P ⟶ Y i),
    Nonempty (IsLimit (Fan.mk P π)) ∧ IsDisjointCover fun i ↦ (toPrism 𝓛).map (π i) := by
  let S : BoundedPrismCat.{u} p := BoundedPrismCat.pi fun i ↦ (Y i).base.obj
  let q (i : ι) : S ⟶ (Y i).base.obj := BoundedPrismCat.proj _ i
  obtain ⟨x, hx⟩ := (bijective_onPrism (X := X) (isDisjointCover_proj fun i ↦ (Y i).base.obj)).2 fun i ↦ (Y i).base.val
  let T : CompleteRing.{u} p := (completeRing p).obj ((ofPrism p).obj S)
  let x' : X.obj T := x
  let w : SpfCat.ring T ⟶ (ofPrism p).obj S := SpfCat.homMk (𝟙 _)
  have h (i : ι) : ∃ Y' : LogPrismOver (𝓛.log (spfPoint x')), ofPointObj Y' = Y i := by
    obtain ⟨Y', hY, -⟩ := exists_ofPointObj_eq (x := x') (Y i) (w ≫ (ofPrism p).map (q i))
      ((X.onSpf.map_comp_apply w _ (spfPoint x')).trans ((congrArg _ (X.map_id_apply T x')).trans (congrFun hx i)))
    exact ⟨Y', hY⟩
  exact exists_isLimit_pi_aux h

instance : HasFiniteProducts (LogPrismOverFunctor 𝓛) := ⟨fun _ ↦ ⟨fun F ↦ by
  obtain ⟨P, π, ⟨h⟩, -⟩ := exists_isLimit_pi (F.obj ∘ Discrete.mk)
  have : HasLimit (Discrete.functor (F.obj ∘ Discrete.mk)) := ⟨⟨_, h⟩⟩
  exact hasLimit_of_iso Discrete.natIsoFunctor.symm⟩⟩

instance : PreservesFiniteProducts (toPrism 𝓛) := ⟨fun n ↦ ⟨fun {K} ↦ by
  obtain ⟨P, π, ⟨h⟩, h'⟩ := exists_isLimit_pi (K.obj ∘ Discrete.mk)
  have h1 : PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk)) (toPrism 𝓛) :=
    preservesLimit_of_preserves_limit_cone h ((isLimitMapConeFanMkEquiv _ _ _).symm (nonempty_isLimit_of_isDisjointCover h').some)
  exact preservesLimit_of_iso_diagram _ (Discrete.natIsoFunctor (F := K)).symm⟩⟩

/-- The projections of finite products are epimorphisms (`proofs.md`, 11.5 (d)). -/
instance : HasEpiProjections (toPrism 𝓛) where
  eq_of_comp_eq {_ _ _ _ π} hπ {i _ _ _} h := by
    have h1 := isLimitFanMkObjOfIsLimit (toPrism 𝓛) _ _ hπ
    have h2 := HasEpiProjections.eq_of_comp_eq (U := 𝟭 (BoundedPrismCat.{u} p)) h1
      (((toPrism 𝓛).map_comp _ _).symm.trans ((congrArg (toPrism 𝓛).map h).trans ((toPrism 𝓛).map_comp _ _)))
    exact hom_ext_of_isComp (e := π i) (Functor.Elements.hom_ext h2) (isInverseImage_log (π i)) h

end LogPrismOverFunctor

end TauCeti
