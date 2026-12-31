/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.LiftChart
public import LogPrismatic.Prismatic.Log.Strict
public import LogPrismatic.Prismatic.PrismsOver

/-!
# Log prisms over a chart

Let `θ : P → R` be a homomorphism from a monoid to the multiplicative monoid of a ring, for example `ℕ ^ d → R`, `e j ↦ T j`. A
*charted log prism* over `(R, P)` is a bounded prism `(A, I)` with a ring map `R → A / I` and a prelog prism `(A, I, M)`, such that
`M` is the monoid of all lifts of the chart `P → R → A / I`: there is a homomorphism `M → P`, compatible with `M → A`, that is a
torsor under `1 + I`. No sheaves are needed. This is `proofs.md`, 6.1 and 6.5.

## Main definitions

* `TauCeti.ChartedLogPrism p θ`: the category of charted log prisms.
* `TauCeti.ChartedLogPrism.toPrismsOver`: the functor to prisms over `R`.
* `TauCeti.ChartedLogPrism.toPrelog`: the functor to prelog prisms.
* `TauCeti.ChartedLogPrism.restrict`: restriction along a map of charts `(R, P) → (R', P')`.

## Main results

* `TauCeti.ChartedLogPrism.strict_toPrelog_map`: all maps are strict.

## Tau Ceti

There is no exact counterpart on the roadmaps. The nearest item is PrismaticCohomologyPartIV, §8.9. By Du, Liu, Moon and Shimizu,
*Log prismatic F-crystals and purity*, Lemma 2.1, a log prism whose reduction has the chart `P` gives such an object.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P]

/-- The chart `P → R → A / I` of `A / I`. -/
def PrismsOver.chart (S : PrismsOver p R) (θ : P →* R) : P →* S.ring ⧸ S.ideal := (S.structureMap : R →* _).comp θ

@[simp] theorem PrismsOver.chart_apply (S : PrismsOver p R) (θ : P →* R) (q : P) :
    S.chart θ q = S.structureMap (θ q) := rfl

variable (p) in
/-- **Log prisms over a chart** `θ : P → R` (`proofs.md`, 6.1). -/
structure ChartedLogPrism (θ : P →* R) where
  /-- The bounded prism `(A, I)` with the map `R → A / I`. -/
  base : PrismsOver p R
  /-- The monoid `M`. -/
  monoid : Type u
  [commMonoid : CommMonoid monoid]
  /-- The structure map `M → A`. -/
  str : monoid →* base.ring
  /-- The operation `δ_log`. -/
  deltaLogStructure : DeltaLogStructure p str
  /-- The map `M → P`. -/
  proj : monoid →* P
  /-- `M → P` is a torsor under `1 + I`. -/
  isLiftChart : IsLiftChart base.ideal str (base.chart θ) proj

namespace ChartedLogPrism

attribute [instance] commMonoid

variable {θ : P →* R}

/-- Maps of charted log prisms: maps of prelog prisms that are compatible with the maps from `R` and to `P`. -/
structure Hom (X Y : ChartedLogPrism p θ) where
  /-- The map of prisms over `R`. -/
  base : X.base ⟶ Y.base
  /-- The map of monoids. -/
  monoidHom : X.monoid →* Y.monoid
  str_monoidHom (m : X.monoid) : Y.str (monoidHom m) = PrismsOver.ringHom base (X.str m)
  deltaLog_monoidHom (m : X.monoid) :
    Y.deltaLogStructure.deltaLog (monoidHom m) = PrismsOver.ringHom base (X.deltaLogStructure.deltaLog m)
  proj_monoidHom (m : X.monoid) : Y.proj (monoidHom m) = X.proj m

theorem Hom.ext' {X Y : ChartedLogPrism p θ} {f g : Hom X Y} (h : f.base = g.base) (h' : f.monoidHom = g.monoidHom) :
    f = g := by
  cases f
  cases g
  cases h
  cases h'
  rfl

@[simps]
instance : Category (ChartedLogPrism p θ) where
  Hom := Hom
  id X :=
    { base := 𝟙 _
      monoidHom := .id _
      str_monoidHom := fun _ ↦ (RingHom.congr_fun (PrismsOver.ringHom_id X.base) _).symm
      deltaLog_monoidHom := fun _ ↦ (RingHom.congr_fun (PrismsOver.ringHom_id X.base) _).symm
      proj_monoidHom := fun _ ↦ rfl }
  comp f g :=
    { base := f.base ≫ g.base
      monoidHom := g.monoidHom.comp f.monoidHom
      str_monoidHom := fun m ↦ (g.str_monoidHom _).trans ((congrArg _ (f.str_monoidHom m)).trans
        (RingHom.congr_fun (PrismsOver.ringHom_comp f.base g.base) _).symm)
      deltaLog_monoidHom := fun m ↦ (g.deltaLog_monoidHom _).trans ((congrArg _ (f.deltaLog_monoidHom m)).trans
        (RingHom.congr_fun (PrismsOver.ringHom_comp f.base g.base) _).symm)
      proj_monoidHom := fun m ↦ (g.proj_monoidHom _).trans (f.proj_monoidHom m) }
  id_comp f := Hom.ext' (Category.id_comp f.base) rfl
  comp_id f := Hom.ext' (Category.comp_id f.base) rfl
  assoc f g h := Hom.ext' (Category.assoc f.base g.base h.base) rfl

variable {X Y Z : ChartedLogPrism p θ}

theorem hom_ext {f g : X ⟶ Y} (h : Hom.base f = Hom.base g) (h' : Hom.monoidHom f = Hom.monoidHom g) : f = g :=
  Hom.ext' h h'

variable (p θ) in
/-- The functor to bounded prisms over `R`. -/
def toPrismsOver : ChartedLogPrism p θ ⥤ PrismsOver p R where
  obj X := X.base
  map f := Hom.base f

variable (p θ) in
/-- The functor to bounded prisms. -/
abbrev toPrism : ChartedLogPrism p θ ⥤ BoundedPrismCat.{u} p := toPrismsOver p θ ⋙ PrismsOver.toPrism p R

/-- The prelog prism of an object. -/
def prelogPrism (X : ChartedLogPrism p θ) : PrelogPrism p X.str := ⟨X.deltaLogStructure, X.base.right.prism⟩

/-- The map of prelog prisms of a map. -/
def toPrelogHom (f : X ⟶ Y) : PrelogPrism.Hom X.prelogPrism Y.prelogPrism where
  ringHom := PrismsOver.ringHom (Hom.base f)
  monoidHom := Hom.monoidHom f
  map_delta := PrismsOver.map_delta (Hom.base f)
  apply_monoidHom := Hom.str_monoidHom f
  deltaLog_monoidHom := Hom.deltaLog_monoidHom f
  map_ideal_le := (BoundedPrismCat.toHom (Hom.base f).right).map_ideal_le

variable (p θ) in
/-- The functor to prelog prisms. -/
def toPrelog : ChartedLogPrism p θ ⥤ PrelogPrismCat.{u} p where
  obj X := .of X.prelogPrism
  map f := toPrelogHom f
  map_id X := PrelogPrism.Hom.ext ((PrismsOver.ringHom_id X.base).trans (PrelogPrism.Hom.id_ringHom _).symm)
    (PrelogPrism.Hom.id_monoidHom _).symm
  map_comp f g := PrelogPrism.Hom.ext
    ((PrismsOver.ringHom_comp (Hom.base f) (Hom.base g)).trans
      (PrelogPrism.Hom.comp_ringHom (toPrelogHom g) (toPrelogHom f)).symm)
    (PrelogPrism.Hom.comp_monoidHom (toPrelogHom g) (toPrelogHom f)).symm

/-- **All maps are strict** (`proofs.md`, 6.4 (c)). -/
theorem strict_toPrelog_map (f : X ⟶ Y) : PrelogPrismCat.strict p ((toPrelog p θ).map f) :=
  (PrelogPrism.Hom.isStrict_congr (w := MonoidHom.ext (Hom.str_monoidHom f)) (toPrelogHom f) rfl rfl).mpr <|
    X.isLiftChart.isStrict Y.isLiftChart X.base.ideal_le_jacobson Y.base.ideal_le_jacobson
      (PrismsOver.ideal_le_comap (Hom.base f)) (Hom.proj_monoidHom f) _

/-- On an element of `M` whose image is a unit, `δ_log` is determined by this image. -/
theorem deltaLog_eq {m : X.monoid} (hu : IsUnit (X.str m)) (f : X.base ⟶ Y.base) {n : Y.monoid}
    (h : Y.str n = PrismsOver.ringHom f (X.str m)) :
    Y.deltaLogStructure.deltaLog n = PrismsOver.ringHom f (X.deltaLogStructure.deltaLog m) := by
  refine (((h ▸ hu.map _ : IsUnit (Y.str n)).pow p)).mul_left_cancel ?_
  rw [Y.deltaLogStructure.pow_mul_deltaLog, h, ← PrismsOver.map_delta, ← X.deltaLogStructure.pow_mul_deltaLog, map_mul, map_pow]

/-! ### Restriction along a map of charts -/

section Restrict

variable {R' : CommRingCat.{u}} {P' : Type u} [CommMonoid P'] {θ' : P' →* R'} {r : R ⟶ R'} {j : P →* P'}
  (w : θ'.comp j = (r.hom : R →* R').comp θ)

/-- **Restriction along a map of charts** `(R, P) → (R', P')`, on objects (`proofs.md`, 6.5): the monoid is `M ×_{P'} P`. -/
def restrictObj (X : ChartedLogPrism p θ') : ChartedLogPrism p θ where
  base := (PrismsOver.restrict p r).obj X.base
  monoid := IsLiftChart.fiberProduct X.proj j
  str := X.str.comp ((MonoidHom.fst _ _).comp (IsLiftChart.fiberProduct X.proj j).subtype)
  deltaLogStructure :=
    { deltaLog := fun x ↦ X.deltaLogStructure.deltaLog x.1.1
      deltaLog_one := X.deltaLogStructure.deltaLog_one
      pow_mul_deltaLog := fun x ↦ X.deltaLogStructure.pow_mul_deltaLog x.1.1
      deltaLog_mul := fun x y ↦ X.deltaLogStructure.deltaLog_mul x.1.1 y.1.1 }
  proj := (MonoidHom.snd _ _).comp (IsLiftChart.fiberProduct X.proj j).subtype
  isLiftChart := by
    have h : ((PrismsOver.restrict p r).obj X.base).chart θ = (X.base.chart θ').comp j :=
      MonoidHom.ext fun q ↦ congrArg X.base.structureMap (DFunLike.congr_fun w q).symm
    rw [h]
    exact X.isLiftChart.restrict j

/-- Restriction along a map of charts, on maps. -/
def restrictMap {X Y : ChartedLogPrism p θ'} (f : X ⟶ Y) : restrictObj w X ⟶ restrictObj w Y where
  base := (PrismsOver.restrict p r).map (Hom.base f)
  monoidHom := (((Hom.monoidHom f).prodMap (.id P)).comp (IsLiftChart.fiberProduct X.proj j).subtype).codRestrict _ fun x ↦
    IsLiftChart.mem_fiberProduct.mpr ((Hom.proj_monoidHom f _).trans x.2)
  str_monoidHom x := Hom.str_monoidHom f x.1.1
  deltaLog_monoidHom x := Hom.deltaLog_monoidHom f x.1.1
  proj_monoidHom _ := rfl

/-- **Restriction along a map of charts** `(R, P) → (R', P')` (`proofs.md`, 6.5). -/
def restrict : ChartedLogPrism p θ' ⥤ ChartedLogPrism p θ where
  obj := restrictObj w
  map := restrictMap w
  map_id X := hom_ext ((PrismsOver.restrict p r).map_id X.base) rfl
  map_comp f g := hom_ext ((PrismsOver.restrict p r).map_comp (Hom.base f) (Hom.base g)) rfl

/-- Restriction is compatible with the restriction of prisms over `R'` to prisms over `R`. -/
theorem restrict_comp_toPrismsOver :
    restrict w ⋙ toPrismsOver p θ = toPrismsOver p θ' ⋙ PrismsOver.restrict p r := rfl

end Restrict

end ChartedLogPrism

end TauCeti
