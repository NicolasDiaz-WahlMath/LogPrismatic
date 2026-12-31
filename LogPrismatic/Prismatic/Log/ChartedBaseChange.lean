/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Category.OpfiberedInGroupoids
public import LogPrismatic.Prismatic.Log.Charted

/-!
# Base change of log prisms over a chart

A log prism over the chart `P → R` can be pushed forward along every map of prisms over `R`, and every map of log prisms over the
chart is such a pushforward. So the functor from log prisms over the chart to prisms over `R` is opfibered in groupoids
(`proofs.md`, 6.3 and 6.4). The rest of the theory uses only this statement, and not the construction of the pushforward.

## Main definitions

* `TauCeti.ChartedLogPrism.pushforward`: the base change along a map of prisms over `R`.

## Main results

* `TauCeti.ChartedLogPrism.existsUnique_desc`: all maps are cocartesian.
* The instance of `TauCeti.IsOpfiberedInGroupoids` for `TauCeti.ChartedLogPrism.toPrismsOver`.
* `TauCeti.ChartedLogPrism.isIso_iff`: a map is an isomorphism if and only if its map of prisms is one.

## Tau Ceti

There is no exact counterpart on the roadmaps. The nearest item is PrismaticCohomologyPartIV, §8.9.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti.ChartedLogPrism

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R}

section Pushforward

variable (X : ChartedLogPrism p θ) {S : PrismsOver p R} (f : X.base ⟶ S)

/-- The monoid of the base change. -/
abbrev PushforwardMonoid : Type u := X.isLiftChart.BaseChange (PrismsOver.ringHom f) (PrismsOver.ideal_le_comap f)

/-- The homomorphism to the pairs `(b, δ_log b)` that defines `δ_log` on the base change. -/
noncomputable def pushforwardPair : X.PushforwardMonoid f →* LogPair p S.ring :=
  IsLiftChart.BaseChange.lift _ _ _ ((LogPair.map (PrismsOver.ringHom f) (PrismsOver.map_delta f)).comp
      X.deltaLogStructure.toLogPair) ((DeltaLogStructure.unitsPair p S.ring).comp (oneAddUnits S.ideal).subtype) fun u ↦
    LogPair.isLogRing_proj.eq_of_apply_eq
      ((congrArg (PrismsOver.ringHom f) (X.isLiftChart.apply_unitHom u)).trans
        (coe_oneAddUnitsMap _ (PrismsOver.ideal_le_comap f) u).symm)
      ((congrArg IsUnit (congrArg (PrismsOver.ringHom f) (X.isLiftChart.apply_unitHom u))).mpr
        ((u : X.base.ringˣ).isUnit.map (PrismsOver.ringHom f)))

theorem pushforwardPair_of (m : X.monoid) :
    X.pushforwardPair f (IsLiftChart.BaseChange.of X.isLiftChart _ _ m) =
      LogPair.map (PrismsOver.ringHom f) (PrismsOver.map_delta f) (X.deltaLogStructure.toLogPair m) :=
  IsLiftChart.BaseChange.lift_of _ _ _ _ _ _ m

/-- **The base change** of a log prism over a chart along a map of prisms over `R` (`proofs.md`, 6.3). -/
noncomputable def pushforward : ChartedLogPrism p θ where
  base := S
  monoid := X.PushforwardMonoid f
  str := IsLiftChart.BaseChange.toRing _ _ _
  deltaLogStructure := .ofLogPair (X.pushforwardPair f) (IsLiftChart.BaseChange.hom_ext _ _ _
    (MonoidHom.ext fun m ↦ by simp [pushforwardPair]) (MonoidHom.ext fun u ↦ by
      simp [pushforwardPair, DeltaLogStructure.unitsPair]))
  proj := IsLiftChart.BaseChange.proj _ _ _
  isLiftChart := IsLiftChart.BaseChange.isLiftChart _ _ _ X.base.ideal_le_jacobson S.ideal_le_jacobson fun q ↦
    (PrismsOver.quotientMap_structureMap f (θ q)).symm

/-- The map from a log prism over a chart to its base change. -/
noncomputable def toPushforward : X ⟶ X.pushforward f where
  base := f
  monoidHom := IsLiftChart.BaseChange.of _ _ _
  str_monoidHom := IsLiftChart.BaseChange.toRing_of _ _ _
  deltaLog_monoidHom m := congrArg LogPair.snd (X.pushforwardPair_of f m)
  proj_monoidHom := IsLiftChart.BaseChange.proj_of _ _ _

end Pushforward

/-- **All maps are cocartesian** (`proofs.md`, 6.4 (a)). -/
theorem existsUnique_desc {X Y Z : ChartedLogPrism p θ} (f : X ⟶ Y) (g : X ⟶ Z) (k : Y.base ⟶ Z.base)
    (hk : Hom.base f ≫ k = Hom.base g) : ∃! h : Y ⟶ Z, Hom.base h = k ∧ f ≫ h = g := by
  have hk' (a : X.base.ring) : PrismsOver.ringHom k (PrismsOver.ringHom (Hom.base f) a) = PrismsOver.ringHom (Hom.base g) a := by
    rw [← hk, PrismsOver.ringHom_comp]
    rfl
  obtain ⟨j, ⟨h1, h2, h3⟩, hu⟩ := X.isLiftChart.existsUnique_desc Y.isLiftChart X.base.ideal_le_jacobson
    Y.base.ideal_le_jacobson Z.isLiftChart (PrismsOver.ideal_le_comap (Hom.base f)) (PrismsOver.ideal_le_comap k)
    (Hom.str_monoidHom f) (Hom.proj_monoidHom f) (l := Hom.monoidHom g) (fun m ↦ (Hom.str_monoidHom g m).trans (hk' _).symm)
    (Hom.proj_monoidHom g)
  have h3' (m : X.monoid) : j (Hom.monoidHom f m) = Hom.monoidHom g m := DFunLike.congr_fun h3 m
  have hδ (n : Y.monoid) :
      Z.deltaLogStructure.deltaLog (j n) = PrismsOver.ringHom k (Y.deltaLogStructure.deltaLog n) := by
    obtain ⟨m, hm⟩ := X.isLiftChart.surjective (Y.proj n)
    obtain ⟨u, rfl⟩ := Y.isLiftChart.exists_unitHom_mul Y.base.ideal_le_jacobson (m := Hom.monoidHom f m) (m' := n)
      ((Hom.proj_monoidHom f m).trans hm)
    have h4 : Z.deltaLogStructure.deltaLog (j (Y.isLiftChart.unitHom u)) =
        PrismsOver.ringHom k (Y.deltaLogStructure.deltaLog (Y.isLiftChart.unitHom u)) :=
      deltaLog_eq (by rw [Y.isLiftChart.apply_unitHom]; exact Units.isUnit _) k (h1 _)
    rw [map_mul, DeltaLogStructure.deltaLog_mul, DeltaLogStructure.deltaLog_mul, h4, h3', Hom.deltaLog_monoidHom,
      Hom.deltaLog_monoidHom, map_add, map_add, map_mul, map_mul, map_natCast, hk']
  refine ⟨⟨k, j, h1, hδ, h2⟩, ⟨rfl, hom_ext hk h3⟩, fun h ⟨h4, h5⟩ ↦ hom_ext h4 (hu _ ⟨fun n ↦ ?_, Hom.proj_monoidHom h, ?_⟩)⟩
  · rw [Hom.str_monoidHom, h4]
  · exact congrArg Hom.monoidHom h5

/-- **The functor to prisms over `R` is opfibered in groupoids** (`proofs.md`, 6.4). -/
instance : IsOpfiberedInGroupoids (toPrismsOver p θ) where
  exists_lift {X S} g := ⟨X.pushforward g, X.toPushforward g, Iso.refl S, by
    change g ≫ 𝟙 S = g
    exact Category.comp_id g⟩
  existsUnique_desc := existsUnique_desc

/-- **A map is an isomorphism if and only if its map of prisms is one** (`proofs.md`, 6.4 (b)). -/
theorem isIso_iff {X Y : ChartedLogPrism p θ} (f : X ⟶ Y) : IsIso f ↔ IsIso (Hom.base f) :=
  IsOpfiberedInGroupoids.isIso_iff (toPrismsOver p θ) f

end TauCeti.ChartedLogPrism
