/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.CechObject
public import LogPrismatic.Prismatic.Log.EtaleBaseChange
public import LogPrismatic.Prismatic.Log.LogPrismProduct
public import LogPrismatic.Prismatic.Log.LogPrismChart
public import LogPrismatic.Prismatic.Log.SelfCoproduct
import LogPrismatic.Prismatic.Orientable

/-!
# Čech objects on the pieces of an étale cover

Let `R ⟶ R i` be a covering family of étale maps, `𝓛` a log structure on `Spf R` and `𝓛 i` its restriction to `Spf (R i)`. If `S i` is a Čech
object of `𝒞(R i, 𝓛 i)` for every `i`, then the product of the `S i` is a Čech object of `𝒞(R, 𝓛)`. So crystals on `𝒞(R, 𝓛)` are descent data
over the rings of the `S i` (`proofs.md`, 9.11). The objects `S i` need not be related to each other.

## Main results

* `TauCeti.LogPrismOver.isCechObject_of_isLimit`.
* `TauCeti.LogPrismOver.exists_coproduct_restrict`: the coproduct with one of the `S i`.
* `TauCeti.LogPrismOver.exists_isCechObject_of_isFramed`: the case of framed log prisms over charts of the `𝓛 i`.
* `TauCeti.LogPrismOver.exists_isCover_isOrientable`: every log prism has a cover with a principal ideal, as needed to apply
  `IsCechObject.crystalEquivalence`, `IsCechObject.vectorBundleEquivalence` and `IsCechObject.fCrystalEquivalence`.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure EtaleGeometry.HomOver

open SpfCat (structureRing ofPrism ofRing)

variable {p : ℕ} [Fact p.Prime] {R R' : CompleteRing.{u} p} {f : R ⟶ R'}

namespace LogPrismOver

variable {𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)} {𝓛' : PrelogStructure (structureRing p) (SpfCat.ring R')}
  {h : HomOver ((ofRing p).map f) 𝓛.monoid 𝓛'.monoid} (H : IsInverseImage h)

/-- **Coproducts over `R` with a log prism over `R'`** are coproducts over `R'` with the étale base change. -/
theorem existsUnique_restrict {Y : LogPrismOver 𝓛} {Y' S C : LogPrismOver 𝓛'} {a : Y ⟶ restrictObj H Y'}
    (ha : ∀ (Z : LogPrismOver 𝓛') (k : Y ⟶ restrictObj H Z), ∃! l : Y' ⟶ Z, a ≫ (restrict H).map l = k) {i : Y' ⟶ C} {j : S ⟶ C}
    (hC : ∀ (Z : LogPrismOver 𝓛') (k : Y' ⟶ Z) (k' : S ⟶ Z), ∃! l : C ⟶ Z, i ≫ l = k ∧ j ≫ l = k')
    (Z : LogPrismOver 𝓛) (k : Y ⟶ Z) (k' : restrictObj H S ⟶ Z) :
    ∃! l : restrictObj H C ⟶ Z, (a ≫ (restrict H).map i) ≫ l = k ∧ (restrict H).map j ≫ l = k' := by
  -- the target lies over `R'`
  obtain ⟨Z', hZ'⟩ := exists_toElements_obj H Z ((Lift.mk (f := f) (X := restrictObj H S) S.base.hom rfl).map k')
  obtain rfl : restrictObj H Z' = Z := congrArg Functor.Elements.obj hZ'
  have hr : S.base.hom ≫ (quotientRing p).map (Hom.base k').right = Z'.base.hom := by
    have h1 := congr_arg_heq (fun z : (lifts f 𝓛).Elements ↦ z.val) hZ'
    exact (congrArg Lift.hom (eq_of_heq h1)).symm
  obtain ⟨k₁, hk₁⟩ := exists_restrict_map H k' hr
  obtain ⟨k₂, hk₂, hk₂'⟩ := ha Z' k
  obtain ⟨l, ⟨h1, h2⟩, h3⟩ := hC Z' k₂ k₁
  refine ⟨(restrict H).map l, ⟨?_, ?_⟩, fun m ⟨h4, h5⟩ ↦ ?_⟩
  · refine (Category.assoc _ _ _).trans (.trans ?_ hk₂)
    exact congrArg (a ≫ ·) (((restrict H).map_comp i l).symm.trans (congrArg _ h1))
  · exact ((restrict H).map_comp j l).symm.trans ((congrArg _ h2).trans hk₁)
  · have h6 : C.base.hom ≫ (quotientRing p).map (Hom.base m).right = Z'.base.hom := by
      have h7 : S.base.hom ≫ (quotientRing p).map (Hom.base j).right = C.base.hom := StructuredArrow.w (Hom.base j)
      have h8 : (Hom.base j).right ≫ (Hom.base m).right = (Hom.base k').right := congrArg (fun k ↦ (Hom.base (𝓛 := 𝓛) k).right) h5
      refine (congrArg (· ≫ (quotientRing p).map (Hom.base m).right) h7.symm).trans (.trans ?_ hr)
      refine (Category.assoc _ _ _).trans (congrArg (S.base.hom ≫ ·) ?_)
      exact ((quotientRing p).map_comp _ _).symm.trans (congrArg (quotientRing p).map h8)
    obtain ⟨m', hm'⟩ := exists_restrict_map H m h6
    refine hm'.symm.trans (congrArg _ (h3 m' ⟨hk₂' _ ?_, (restrict H).map_injective ?_⟩))
    · refine .trans ?_ h4
      refine .trans ?_ (Category.assoc _ _ _).symm
      exact congrArg (a ≫ ·) (((restrict H).map_comp i m').trans (congrArg (_ ≫ ·) hm'))
    · exact ((restrict H).map_comp j m').trans ((congrArg (_ ≫ ·) hm').trans (h5.trans hk₁.symm))

/-- The coproduct of a log prism over `R` and a Čech object over an étale `R`-algebra `R'` (`proofs.md`, 9.11 (b)). It lies over `R'`. -/
theorem exists_coproduct_restrict (hf : CompleteRing.isEtale p f) {S : LogPrismOver 𝓛'} (hS : IsCechObject (toPrism 𝓛') S) (Y : LogPrismOver 𝓛)
    (hY : ((toPrism 𝓛).obj Y).prism.IsOrientable) : ∃ (C : LogPrismOver 𝓛') (i : Y ⟶ restrictObj H C) (j : S ⟶ C),
      isFlat p ((toPrism 𝓛).map i) ∧ ∀ (Z : LogPrismOver 𝓛) (k : Y ⟶ Z) (k' : restrictObj H S ⟶ Z),
        ∃! l : restrictObj H C ⟶ Z, i ≫ l = k ∧ (restrict H).map j ≫ l = k' := by
  obtain ⟨Y', a, ha, ha'⟩ := exists_etaleBaseChange H hf Y
  obtain ⟨C, b, c, hb, hC⟩ := hS.exists_coproduct Y' (isOrientable_of_hom ((toPrism 𝓛).map a) hY)
  refine ⟨C, a ≫ (restrict H).map b, c, ?_, existsUnique_restrict H ha' hC⟩
  have hb' : isFlat p ((toPrism 𝓛).map ((restrict H).map b)) := isCover_le_isFlat _ hb
  exact (congrArg (fun k ↦ isFlat p k) ((toPrism 𝓛).map_comp a ((restrict H).map b))).mpr ((isFlat p).comp_mem _ _ (isEtale_le_isFlat _ ha) hb')

/-- Every log prism has a cover with a principal ideal. -/
theorem exists_isCover_isOrientable (Y : LogPrismOver 𝓛) :
    ∃ (C : LogPrismOver 𝓛) (g : Y ⟶ C), prismCover (toPrism 𝓛) g ∧ ((toPrism 𝓛).obj C).prism.IsOrientable := by
  obtain ⟨A, g, hg, hA⟩ := BoundedPrismCat.exists_isCover_isOrientable Y.base.right
  let T : PrismsOver p R.ring := StructuredArrow.mk (Y.base.hom ≫ (quotientRing p).map g)
  obtain ⟨C, a, h⟩ := Y.exists_baseChange_family (ι := Unit) (fun _ ↦ T) (fun _ ↦ StructuredArrow.homMk g rfl)
    (fun S a ↦ ∀ i, isCover p (a i).right ∧ (S i).right.prism.IsOrientable) fun _ ↦ ⟨hg, hA⟩
  exact ⟨C (), a (), h ()⟩

/-- **Framed log prisms are Čech objects**, seen as log prisms over a log structure with a chart. -/
theorem isCechObject_of_isFramed {P : Type u} [CommMonoid P] [IsCancelMul P] {θ : P →* R.ring} {h𝓛 : 𝓛.IsLogStructure}
    {ψ : P →* 𝓛.monoid.obj (self (SpfCat.ring R))}
    {hψ : ∀ x, 𝓛.str (self (SpfCat.ring R)) (ψ x) = toSelf (𝒪 := structureRing p) (SpfCat.ring R) (θ x)} (hc : IsChart h𝓛 ψ hψ) {N N' : Type u}
    (b : GroupBasis P N) {x : N' → R.ring} {S : ChartedLogPrism p θ} {σ : ChartedLogPrism.Framing x S} (hS : ChartedLogPrism.IsFramed σ)
    {X : LogPrismOver 𝓛} (e : (SheafLogPrism.toCharted p θ).obj ((toSheafLogPrism hc).obj X) ≅ S) : IsCechObject (toPrism 𝓛) X :=
  (hS.isCechObject b).of_isEquivalence (toSheafLogPrism hc ⋙ SheafLogPrism.toCharted p θ) e

variable {ι : Type} [Finite ι] {B : ι → EtaleRing R} (hB : (covers (SpfCat.ring R)).IsCovering fun i ↦ fromSelf (X := SpfCat.ring R) (B i))
  {𝓛B : ∀ i, PrelogStructure (structureRing p) (SpfCat.ring (B i).obj.right)}
  {hr : ∀ i, HomOver ((ofRing p).map (B i).obj.hom) 𝓛.monoid (𝓛B i).monoid} (Hr : ∀ i, IsInverseImage (hr i))
  {S : ∀ i, LogPrismOver (𝓛B i)} (hS : ∀ i, IsCechObject (toPrism (𝓛B i)) (S i))
include hB hS

/-- **Čech objects on the pieces of an étale cover** give a Čech object, their product (`proofs.md`, 9.11). -/
theorem isCechObject_of_isLimit {P : LogPrismOver 𝓛} {π : ∀ i, P ⟶ restrictObj (Hr i) (S i)} (hP : IsLimit (Fan.mk P π)) :
    IsCechObject (toPrism 𝓛) P where
  isOrientable := by
    have h1 := isLimitFanMkObjOfIsLimit (toPrism 𝓛) _ _ hP
    exact isOrientable_of_hom (h1.conePointUniqueUpToIso (isLimitPi fun i ↦ (toPrism 𝓛).obj (restrictObj (Hr i) (S i)))).inv
      (isOrientable_pi fun i ↦ (hS i).isOrientable)
  exists_coproduct Y hY := by
    choose Y' a ha ha' using fun i ↦ exists_etaleBaseChange (Hr i) (B i).property Y
    choose C b c hb hC using fun i ↦ (hS i).exists_coproduct (Y' i) (isOrientable_of_hom ((toPrism 𝓛).map (a i)) hY)
    have hb' (i : ι) : isCover p ((toPrism 𝓛).map ((restrict (Hr i)).map (b i))) := hb i
    have key (i : ι) := existsUnique_restrict (Hr i) (ha' i) (hC i)
    have hc : isCover p (BoundedPrismCat.lift fun i ↦ (toPrism 𝓛).map (a i ≫ (restrict (Hr i)).map (b i))) := by
      have h1 := Y.isCover_of_etaleBaseChange hB (fun i ↦ isEtale_le_isFlat _ (ha i)) fun i Z k r ↦ by
        obtain ⟨Z', hZ'⟩ := exists_toElements_obj (Hr i) Z r
        obtain rfl : restrictObj (Hr i) Z' = Z := congrArg Functor.Elements.obj hZ'
        obtain ⟨l, hl, -⟩ := ha' i Z' k
        exact ⟨_, hl⟩
      have h2 := isCover_lift_comp h1 hb'
      exact (congrArg (fun k ↦ isCover p (BoundedPrismCat.lift k)) (funext fun i ↦ (toPrism 𝓛).map_comp (a i) ((restrict (Hr i)).map (b i)))).mpr h2
    obtain ⟨D, δ, ⟨hD⟩, -⟩ := exists_isLimit_pi fun i ↦ restrictObj (Hr i) (C i)
    refine ⟨D, Fan.IsLimit.lift hD fun i ↦ a i ≫ (restrict (Hr i)).map (b i), Fan.IsLimit.lift hD fun i ↦ π i ≫ (restrict (Hr i)).map (c i),
      prismCover_of_isLimit hD hc (Fan.IsLimit.fac hD _), ?_⟩
    exact existsUnique_of_isLimit hP hD key (Fan.IsLimit.fac hD _) (Fan.IsLimit.fac hD _)

/-- The Čech object of 9.11, together with the projections to the given objects. -/
theorem exists_isCechObject : ∃ (P : LogPrismOver 𝓛) (π : ∀ i, P ⟶ restrictObj (Hr i) (S i)), Nonempty (IsLimit (Fan.mk P π)) ∧
    IsCechObject (toPrism 𝓛) P := by
  obtain ⟨P, π, ⟨hP⟩, -⟩ := exists_isLimit_pi fun i ↦ restrictObj (Hr i) (S i)
  exact ⟨P, π, ⟨hP⟩, isCechObject_of_isLimit hB Hr hS hP⟩

omit hS in
/-- **Framed log prisms on the pieces of an étale cover** (`proofs.md`, 9.11). Let `P i ⟶ 𝓛(R i)` be charts on the members of a covering family, with
integral monoids `P i` whose group completions are free, and let `S i` be framed log prisms over the charts. There are log prisms over `(R, 𝓛)` that
correspond to the `S i`, and their product is a Čech object. -/
theorem exists_isCechObject_of_isFramed {P N N' : ι → Type u} [∀ i, CommMonoid (P i)] [∀ i, IsCancelMul (P i)]
    {θ : ∀ i, P i →* (B i).obj.right.ring} {h𝓛 : ∀ i, (𝓛B i).IsLogStructure}
    {ψ : ∀ i, P i →* (𝓛B i).monoid.obj (self (SpfCat.ring (B i).obj.right))}
    {hψ : ∀ i x, (𝓛B i).str (self (SpfCat.ring (B i).obj.right)) (ψ i x) =
      toSelf (𝒪 := structureRing p) (SpfCat.ring (B i).obj.right) (θ i x)} (hc : ∀ i, IsChart (h𝓛 i) (ψ i) (hψ i))
    (b : ∀ i, GroupBasis (P i) (N i)) {x : ∀ i, N' i → (B i).obj.right.ring} {S : ∀ i, ChartedLogPrism p (θ i)}
    {σ : ∀ i, ChartedLogPrism.Framing (x i) (S i)} (hS : ∀ i, ChartedLogPrism.IsFramed (σ i)) :
    ∃ (S' : ∀ i, LogPrismOver (𝓛B i)) (Q : LogPrismOver 𝓛) (π : ∀ i, Q ⟶ restrictObj (Hr i) (S' i)),
      (∀ i, Nonempty ((SheafLogPrism.toCharted p (θ i)).obj ((toSheafLogPrism (hc i)).obj (S' i)) ≅ S i)) ∧ Nonempty (IsLimit (Fan.mk Q π)) ∧
        IsCechObject (toPrism 𝓛) Q := by
  let E (i : ι) : LogPrismOver (𝓛B i) ⥤ ChartedLogPrism p (θ i) := toSheafLogPrism (hc i) ⋙ SheafLogPrism.toCharted p (θ i)
  have (i : ι) : (E i).IsEquivalence := Functor.isEquivalence_trans _ _
  let e (i : ι) : (E i).obj ((E i).objPreimage (S i)) ≅ S i := (E i).objObjPreimageIso (S i)
  obtain ⟨Q, π, h1, h2⟩ := exists_isCechObject hB Hr (S := fun i ↦ (E i).objPreimage (S i)) fun i ↦ isCechObject_of_isFramed (hc i) (b i) (hS i) (e i)
  exact ⟨_, Q, π, fun i ↦ ⟨e i⟩, h1, h2⟩

end LogPrismOver

end TauCeti
