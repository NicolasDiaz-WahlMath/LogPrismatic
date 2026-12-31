/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.ChartedSite

/-!
# Charts by units

If the chart `θ : P → R` takes values in the units of `R`, a log prism over the chart is the same as a prism over `R`. This holds in
particular for the trivial chart `P = 1`. So the theory over a trivial chart is the theory without log structures (`proofs.md`, 6.7).

## Main definitions

* `TauCeti.ChartedLogPrism.ofPrismsOver`: the log prism over a chart by units with a given prism over `R`.
* `TauCeti.ChartedLogPrism.trivialChartEquivalence`: the equivalence for `P = 1`.

## Main results

* `TauCeti.ChartedLogPrism.isEquivalence_toPrismsOver`: the equivalence for charts by units.

## Tau Ceti

There is no exact counterpart on the roadmaps. The nearest item is PrismaticCohomologyPartIV, §8.9.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R}

/-- The lifts of a chart by units: pairs of a unit `u` of `A` and an element `q` of `P` with the same image in `A / I`. -/
def unitLifts {A : Type*} [CommRing A] {I : Ideal A} (θ : P →* A ⧸ I) : Submonoid (Aˣ × P) :=
  ((Ideal.Quotient.mk I : A →* A ⧸ I).comp ((Units.coeHom A).comp (.fst Aˣ P))).eqLocusM (θ.comp (.snd Aˣ P))

theorem isLiftChart_unitLifts {A : Type*} [CommRing A] {I : Ideal A} (hI : I ≤ Ring.jacobson A) {θ : P →* A ⧸ I}
    (hθ : ∀ q, IsUnit (θ q)) :
    IsLiftChart I ((Units.coeHom A).comp ((MonoidHom.fst Aˣ P).comp (unitLifts θ).subtype)) θ
      ((MonoidHom.snd Aˣ P).comp (unitLifts θ).subtype) where
  apply_eq x := x.2.symm
  surjective q := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (θ q)
    exact ⟨⟨((isUnit_of_isUnit_mk hI (ha ▸ hθ q)).unit, q), ha⟩, rfl⟩
  existsUnique_ker {a} ha := by
    have hu := Ideal.isUnit_of_sub_one_mem_jacobson _ (hI ha)
    refine ⟨⟨(hu.unit, 1), (Ideal.Quotient.eq.mpr ha).trans ((map_one _).trans (map_one θ).symm)⟩, ⟨rfl, rfl⟩, fun ⟨⟨u, q⟩, _⟩ ⟨h1, h2⟩ ↦ ?_⟩
    obtain rfl : q = 1 := h1
    exact Subtype.ext (Prod.ext (Units.ext h2) rfl)
  existsUnique_mul := by
    rintro ⟨⟨u, q⟩, hu⟩ ⟨⟨u', q'⟩, hu'⟩ e
    obtain rfl : q = q' := e
    have h1 : Ideal.Quotient.mk I u = Ideal.Quotient.mk I u' := Eq.trans hu (Eq.symm hu')
    have h2 : Ideal.Quotient.mk I ((u' * u⁻¹ : Aˣ) : A) = 1 := by
      rw [Units.val_mul, map_mul, ← h1, ← map_mul, Units.mul_inv, map_one]
    refine ⟨⟨(u' * u⁻¹, 1), h2.trans (map_one θ).symm⟩, ⟨rfl, Subtype.ext (Prod.ext (by simp) (one_mul q).symm)⟩,
      fun ⟨⟨v, r⟩, _⟩ ⟨h3, h4⟩ ↦ ?_⟩
    obtain rfl : r = 1 := h3
    exact Subtype.ext (Prod.ext (eq_mul_inv_of_mul_eq (congrArg (fun x ↦ x.1.1) h4).symm) rfl)

namespace ChartedLogPrism

/-- **The log prism over a chart by units** with a given prism over `R`. -/
noncomputable def ofPrismsOver (hθ : ∀ q, IsUnit (θ q)) (S : PrismsOver p R) : ChartedLogPrism p θ where
  base := S
  monoid := unitLifts (S.chart θ)
  str := (Units.coeHom S.ring).comp ((MonoidHom.fst _ P).comp (unitLifts (S.chart θ)).subtype)
  deltaLogStructure := .ofLogPair
    ((DeltaLogStructure.unitsPair p S.ring).comp ((MonoidHom.fst _ P).comp (unitLifts (S.chart θ)).subtype)) rfl
  proj := (MonoidHom.snd _ P).comp (unitLifts (S.chart θ)).subtype
  isLiftChart := isLiftChart_unitLifts S.ideal_le_jacobson fun q ↦ (hθ q).map S.structureMap

theorem isUnit_str (hθ : ∀ q, IsUnit (θ q)) (X : ChartedLogPrism p θ) (m : X.monoid) : IsUnit (X.str m) :=
  X.isLiftChart.isUnit_apply X.base.ideal_le_jacobson ((hθ (X.proj m)).map X.base.structureMap)

/-- Over a chart by units, a map of prisms over `R` extends to a map of log prisms. -/
theorem exists_hom (hθ : ∀ q, IsUnit (θ q)) {X Y : ChartedLogPrism p θ} (g : X.base ⟶ Y.base) : ∃ f : X ⟶ Y, Hom.base f = g := by
  have h1 (m : X.monoid) : ∃ n, Y.str n = PrismsOver.ringHom g (X.str m) ∧ Y.proj n = X.proj m := by
    obtain ⟨n, hn, hn'⟩ := Y.isLiftChart.exists_apply_eq Y.base.ideal_le_jacobson (q := X.proj m)
      ((X.isUnit_str hθ m).map (PrismsOver.ringHom g))
      ((congrArg (Ideal.quotientMap _ _ (PrismsOver.ideal_le_comap g)) (X.isLiftChart.apply_eq m).symm).trans
        (PrismsOver.quotientMap_structureMap g _))
    exact ⟨n, hn', hn⟩
  choose j hj hj' using h1
  have hu {m n : Y.monoid} (h : Y.proj m = Y.proj n) (h' : Y.str m = Y.str n) : m = n :=
    Y.isLiftChart.eq_of_apply_eq Y.base.ideal_le_jacobson h h' (Y.isUnit_str hθ m)
  exact ⟨⟨g, ⟨⟨j, hu (by rw [hj', map_one, map_one]) (by rw [hj, map_one, map_one, map_one])⟩, fun x y ↦
    hu (by rw [hj', map_mul, map_mul, hj', hj']) (by rw [hj, map_mul, map_mul, map_mul, hj, hj])⟩, hj,
    fun m ↦ deltaLog_eq (X.isUnit_str hθ m) g (hj m), hj'⟩, rfl⟩

/-- **Over a chart by units, log prisms are the same as prisms over `R`** (`proofs.md`, 6.7). -/
theorem isEquivalence_toPrismsOver (hθ : ∀ q, IsUnit (θ q)) : (toPrismsOver p θ).IsEquivalence where
  faithful := ⟨fun {X Y f g} h ↦ hom_ext h (MonoidHom.ext fun m ↦
    Y.isLiftChart.eq_of_apply_eq Y.base.ideal_le_jacobson (by rw [Hom.proj_monoidHom, Hom.proj_monoidHom])
      (by rw [Hom.str_monoidHom, Hom.str_monoidHom, show Hom.base f = Hom.base g from h]) (Y.isUnit_str hθ _))⟩
  full := ⟨fun g ↦ exists_hom hθ g⟩
  essSurj := ⟨fun S ↦ ⟨ofPrismsOver hθ S, ⟨Iso.refl S⟩⟩⟩

variable (p R) in
/-- **The theory over the trivial chart is the theory without log structures.** -/
noncomputable def trivialChartEquivalence : ChartedLogPrism p (1 : PUnit.{u + 1} →* R) ≌ PrismsOver p R :=
  have := isEquivalence_toPrismsOver (p := p) (θ := (1 : PUnit.{u + 1} →* R)) fun _ ↦ isUnit_one
  (toPrismsOver p _).asEquivalence

end ChartedLogPrism

end TauCeti
