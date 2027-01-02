/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.Saturated
public import LogPrismatic.Prismatic.Log.CechObjectCover
public import LogPrismatic.Prismatic.Log.FunctorCech
public import LogPrismatic.Prismatic.Log.SemistableChart

/-!
# Log structures with framed charts

A log structure `𝓛` on `Spf R` has a **framed chart** if it has a chart `ℕ ^ J → 𝓛`, `e j ↦ x j`, such that the `x j` are a framed chart of `R`. It
has a **semistable chart** if `R` is étale over the ring of the standard semistable formal scheme and `𝓛` has the chart `e j ↦ T j`.
Semistable charts are framed charts. A framed chart gives a Čech object of the category of log prisms over `(R, 𝓛)`, which is a prism `(A, I)` with
`A / I ≅ R`. Charts of this kind on the members of an étale cover give a Čech object as well, so crystals are descent data over explicit rings.

## Main definitions

* `TauCeti.HasFramedChart`, `TauCeti.HasSemistableChart`.

## Main results

* `TauCeti.HasSemistableChart.hasFramedChart`.
* `TauCeti.HasFramedChart.exists_isCechObject`: the Čech object for a framed chart.
* `TauCeti.LogPrismOver.exists_isCechObject_of_hasFramedChart`: framed charts on an étale cover of `Spf R` (`proofs.md`, 9.12).
* `TauCeti.LogPrismOverFunctor.exists_isCechObject_of_hasFramedChart`: framed charts on an affine étale cover of a functor (`proofs.md`, 11.15).

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure EtaleGeometry.HomOver FormalFunctor

open SpfCat (structureRing ofPrism ofRing)

variable {p : ℕ} [Fact p.Prime] {R R' : CompleteRing.{u} p}

/-- The log structure `𝓛` has the chart `ℕ ^ J → 𝓛` given by elements with the images `x j` in `R`. -/
def HasCoordChart (𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)) {J : Type u} (x : J → R.ring) : Prop :=
  ∃ (h𝓛 : 𝓛.IsLogStructure) (ψ : Multiplicative (J →₀ ℕ) →* 𝓛.monoid.obj (self (SpfCat.ring R)))
    (hψ : ∀ q, 𝓛.str (self (SpfCat.ring R)) (ψ q) = toSelf (𝒪 := structureRing p) (SpfCat.ring R) (coordChart x q)), IsChart h𝓛 ψ hψ

/-- **Framed charts of log structures** (`proofs.md`, 7.9). -/
def HasFramedChart (𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)) : Prop :=
  ∃ (J : Type u) (_ : Finite J) (x : J → R.ring), IsFramedChart p x ∧ HasCoordChart 𝓛 x

/-- **Semistable charts** (`proofs.md`, 9.12): the ring `R` is étale over the ring of the standard semistable formal scheme for the Eisenstein polynomial
`E`, and the log structure has the chart `e j ↦ T j`. -/
def HasSemistableChart {k : Type u} [Field k] (E : Polynomial (WittVector p k)) (𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)) : Prop :=
  ∃ (J : Type u) (_ : Finite J) (s : Finset J) (_ : s.Nonempty) (f : semistableRing E s ⟶ R), CompleteRing.isEtale p f ∧
    HasCoordChart 𝓛 fun j ↦ ((CompleteRing.toRing p).map f).hom (semistableCoord E s j)

/-- **Semistable charts are framed charts.** -/
theorem HasSemistableChart.hasFramedChart {k : Type u} [Field k] [CharP k p] [PerfectRing k p] {E : Polynomial (WittVector p k)}
    (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree) {𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)}
    (h : HasSemistableChart E 𝓛) : HasFramedChart 𝓛 := by
  obtain ⟨J, hJ, s, hs, f, hf, h⟩ := h
  exact ⟨J, hJ, _, isFramedChart_semistable hE hE₀ hs hf, h⟩

section

variable {𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)}

/-- Log structures with a framed chart are fine and saturated. -/
theorem HasFramedChart.hasChartIn (h : HasFramedChart 𝓛) : 𝓛.HasChartIn fun P _ ↦ IsFsMonoid P := by
  obtain ⟨J, _, x, -, h𝓛, ψ, hψ, hc⟩ := h
  exact ⟨_, _, isFsMonoid_coord J, coordChart x, h𝓛, ψ, hψ, hc⟩

/-- Every chart `ℕ ^ J → R` has an associated log structure. -/
theorem exists_hasCoordChart {J : Type u} (x : J → R.ring) : ∃ 𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R), HasCoordChart 𝓛 x := by
  obtain ⟨L, η, h⟩ := exists_isAssociated (const (𝒪 := structureRing p) (X := SpfCat.ring R) (coordChart x))
  exact ⟨L, h.isLogStructure, _, _, h.isChart⟩

/-- The inverse image of a log structure with a chart has the image of the chart. -/
theorem HasCoordChart.of_isInverseImage {J : Type u} {x : J → R.ring} (h : HasCoordChart 𝓛 x) {f : R ⟶ R'}
    {𝓛' : PrelogStructure (structureRing p) (SpfCat.ring R')} {r : HomOver ((ofRing p).map f) 𝓛.monoid 𝓛'.monoid} (hr : IsInverseImage r) :
    HasCoordChart 𝓛' fun j ↦ ((CompleteRing.toRing p).map f).hom (x j) := by
  obtain ⟨h𝓛, ψ, hψ, hc⟩ := h
  have key (φ : Multiplicative (J →₀ ℕ) →* R'.ring) (h : ((structureRing p).map ((ofRing p).map f)).hom.toMonoidHom.comp (coordChart x) = φ) :
      ∃ (h𝓛 : 𝓛'.IsLogStructure) (ψ : Multiplicative (J →₀ ℕ) →* 𝓛'.monoid.obj (self (SpfCat.ring R')))
        (hψ : ∀ q, 𝓛'.str (self (SpfCat.ring R')) (ψ q) = toSelf (𝒪 := structureRing p) (SpfCat.ring R') (φ q)), IsChart h𝓛 ψ hψ := by
    subst h
    exact ⟨hr.isLogStructure, _, _, (hc.isInverseImage_iff hr.isLogStructure hr.isOver (str_sections_comp hψ hr.isOver)).mp hr⟩
  refine key _ (coordChart_hom_ext fun j ↦ ?_)
  refine Eq.trans ?_ (coordChart_coord (fun j ↦ ((CompleteRing.toRing p).map f).hom (x j)) j).symm
  exact congrArg ((CompleteRing.toRing p).map f).hom (coordChart_coord x j)

/-- **Inverse images along étale maps** have framed charts. -/
theorem HasFramedChart.of_isInverseImage (h : HasFramedChart 𝓛) {f : R ⟶ R'} (hf : CompleteRing.isEtale p f)
    {𝓛' : PrelogStructure (structureRing p) (SpfCat.ring R')} {r : HomOver ((ofRing p).map f) 𝓛.monoid 𝓛'.monoid} (hr : IsInverseImage r) :
    HasFramedChart 𝓛' := by
  obtain ⟨J, hJ, x, hx, h⟩ := h
  exact ⟨J, hJ, _, hx.of_isEtale hf, h.of_isInverseImage hr⟩

/-- Inverse images along étale maps have semistable charts. -/
theorem HasSemistableChart.of_isInverseImage {k : Type u} [Field k] {E : Polynomial (WittVector p k)} (h : HasSemistableChart E 𝓛) {f : R ⟶ R'}
    (hf : CompleteRing.isEtale p f) {𝓛' : PrelogStructure (structureRing p) (SpfCat.ring R')}
    {r : HomOver ((ofRing p).map f) 𝓛.monoid 𝓛'.monoid} (hr : IsInverseImage r) : HasSemistableChart E 𝓛' := by
  obtain ⟨J, hJ, s, hs, g, hg, h⟩ := h
  exact ⟨J, hJ, s, hs, g ≫ f, CompleteRing.isEtale_comp hg hf, h.of_isInverseImage hr⟩

/-- **The Čech object of a framed chart** (`proofs.md`, 7.9 and 9.12): a bounded prism `(A, I)` with `A / I ≅ R` and a log structure with `δ_log`, such that
crystals over `(R, 𝓛)` are `A`-modules with a descent datum. -/
theorem HasFramedChart.exists_isCechObject (h : HasFramedChart 𝓛) :
    ∃ S : LogPrismOver 𝓛, Function.Bijective S.base.structureMap ∧ IsCechObject (LogPrismOver.toPrism 𝓛) S := by
  obtain ⟨J, hJ, x, ⟨S, t, ht, hδ, hb, h₁, -⟩, h𝓛, ψ, hψ, hc⟩ := h
  let G : LogPrismOver 𝓛 ⥤ ChartedLogPrism p (coordChart x) := LogPrismOver.toSheafLogPrism hc ⋙ SheafLogPrism.toCharted p (coordChart x)
  have : G.IsEquivalence := Functor.isEquivalence_trans _ _
  let e := G.objObjPreimageIso (ChartedLogPrism.ofLift S (coordChart t) (PrismsOver.mk_coordChart ht) (delta_coordChart hδ))
  refine ⟨_, ?_, LogPrismOver.isCechObject_of_isFramed hc (.coord J) h₁ e⟩
  exact PrismsOver.bijective_structureMap_of_iso ((ChartedLogPrism.toPrismsOver p (coordChart x)).mapIso e) hb

end

/-! ### Covers -/

/-- **Framed charts on an étale cover of `Spf R`** (`proofs.md`, 9.12). Let `R ⟶ R i` be a covering family of étale maps and `𝓛` a log structure on
`Spf R` whose inverse images `𝓛 i` on the `Spf (R i)` have framed charts, for example semistable charts. There are log prisms `(A i, I i)` over the
`(R i, 𝓛 i)` with `A i / I i ≅ R i` whose product is a Čech object. The charts need not be related to each other. -/
theorem LogPrismOver.exists_isCechObject_of_hasFramedChart {𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)} {ι : Type} [Finite ι]
    {B : ι → EtaleRing R} (hB : (covers (SpfCat.ring R)).IsCovering fun i ↦ fromSelf (X := SpfCat.ring R) (B i))
    {𝓛B : ∀ i, PrelogStructure (structureRing p) (SpfCat.ring (B i).obj.right)}
    {hr : ∀ i, HomOver ((ofRing p).map (B i).obj.hom) 𝓛.monoid (𝓛B i).monoid} (Hr : ∀ i, IsInverseImage (hr i))
    (h : ∀ i, HasFramedChart (𝓛B i)) :
    ∃ (S : ∀ i, LogPrismOver (𝓛B i)) (Q : LogPrismOver 𝓛) (π : ∀ i, Q ⟶ LogPrismOver.restrictObj (Hr i) (S i)),
      (∀ i, Function.Bijective (S i).base.structureMap) ∧ Nonempty (IsLimit (Fan.mk Q π)) ∧ IsCechObject (LogPrismOver.toPrism 𝓛) Q := by
  choose S hS hS' using fun i ↦ (h i).exists_isCechObject
  obtain ⟨Q, π, h1, h2⟩ := LogPrismOver.exists_isCechObject hB Hr hS'
  exact ⟨S, Q, π, hS, h1, h2⟩

/-- **Framed charts on an affine étale cover of a functor** (`proofs.md`, 11.15). -/
theorem LogPrismOverFunctor.exists_isCechObject_of_hasFramedChart {X : FormalFunctor.{u} p} [X.IsAdditive] {ι : Type} [Finite ι]
    {R : ι → CompleteRing.{u} p} {v : ∀ i, X.obj (R i)} (hv : IsAffineEtaleCover v) {𝓛 : LogFamily (structureRing p) X.onSpf}
    (h : ∀ i, HasFramedChart (𝓛.log (spfPoint (v i)))) :
    ∃ (S : ∀ i, LogPrismOver (𝓛.log (spfPoint (v i)))) (Q : LogPrismOverFunctor 𝓛) (π : ∀ i, Q ⟶ LogPrismOverFunctor.ofPointObj (S i)),
      (∀ i, Function.Bijective (S i).base.structureMap) ∧ Nonempty (IsLimit (Fan.mk Q π)) ∧ IsCechObject (LogPrismOverFunctor.toPrism 𝓛) Q := by
  choose S hS hS' using fun i ↦ (h i).exists_isCechObject
  obtain ⟨Q, π, h1, h2⟩ := LogPrismOverFunctor.exists_isCechObject hv hS'
  exact ⟨S, Q, π, hS, h1, h2⟩

end TauCeti
