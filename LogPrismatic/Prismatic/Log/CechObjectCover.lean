/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Etale.CechObjectProduct
public import LogPrismatic.Prismatic.Log.EtaleBaseChange
public import LogPrismatic.Prismatic.Log.LogPrismSite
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
* `TauCeti.LogPrismOver.exists_isUniversalLift`: the étale base change in the form needed for `IsCechObject.of_pieces`.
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

/-- **The étale base change is a universal lift**: it is universal among the maps to log prisms over `R` with a map from `R'` (`proofs.md`, 9.11). -/
theorem exists_isUniversalLift (hf : CompleteRing.isEtale p f) (Y : LogPrismOver 𝓛) :
    ∃ (Y' : LogPrismOver 𝓛') (a : Y ⟶ restrictObj H Y'), isEtale p ((toPrism 𝓛).map a) ∧ IsUniversalLift (lifts f 𝓛) a ((toElements H).obj Y').val := by
  obtain ⟨Y', a, ha, h⟩ := exists_etaleBaseChange H hf Y
  refine ⟨Y', a, ha, fun Z z k ↦ ?_⟩
  obtain ⟨Z', hZ'⟩ := exists_toElements_obj H Z z
  obtain rfl : restrictObj H Z' = Z := congrArg Functor.Elements.obj hZ'
  obtain rfl : ((toElements H).obj Z').val = z := eq_of_heq (congr_arg_heq (fun z : (lifts f 𝓛).Elements ↦ z.val) hZ')
  obtain ⟨l, hl, hl'⟩ := h Z' k
  refine ⟨(restrict H).map l, ⟨hl, ((toElements H).map l).map_val⟩, fun m ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨m', hm'⟩ := exists_restrict_map H m (congrArg Lift.hom h2)
  exact hm'.symm.trans (congrArg _ (hl' m' ((congrArg (a ≫ ·) hm').trans h1)))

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
    IsCechObject (toPrism 𝓛) P := by
  have (i : ι) := isEquivalence_toElements (Hr i)
  refine .of_pieces (F := fun i ↦ lifts (B i).obj.hom 𝓛) (S := fun i ↦ (toElements (Hr i)).obj (S i)) (fun Y ↦ ?_)
    (fun i ↦ .obj_of_isEquivalence (U := Functor.Elements.π (lifts (B i).obj.hom 𝓛) ⋙ toPrism 𝓛) (toElements (Hr i)) (hS i)) hP
  choose Y' a ha ha' using fun i ↦ exists_isUniversalLift (Hr i) (B i).property Y
  exact ⟨fun i ↦ (toElements (Hr i)).obj (Y' i), a, Y.isCover_of_etaleBaseChange hB (fun i ↦ isEtale_le_isFlat _ (ha i)) fun i Z k r ↦
    ⟨_, (ha' i Z r k).exists.choose_spec.1⟩, ha'⟩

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
