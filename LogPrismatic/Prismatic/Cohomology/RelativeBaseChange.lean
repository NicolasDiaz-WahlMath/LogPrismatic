/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Cohomology.Linear
public import LogPrismatic.Prismatic.Log.RelativeBaseChange

/-!
# Flat base change for the cohomology of relative log sites

Let `B` be a log prism over `(R₀, P₀)` with the ring `A`, and `M` a module over the rings `𝒪 / J ^ m` on the site of log prisms over `(R, P)` and
`B`, where `J = (p) + I`. Its cohomology is a module over `A / J ^ m`. For a flat map `B ⟶ B'` and a crystal `M` we show that the cohomology of
the restriction of `M` to the site over `B'` is the tensor product with `A' / J ^ m`, if there is a relative framed log prism that is flat over
`B` (`proofs.md`, 10.10 (b)). For `M = 𝒪 / J ^ m` this is the base change of prismatic cohomology.

## Main definitions

* `TauCeti.RelativeLogPrism.baseAction`: the action of `A / J ^ m`.

## Main results

* `TauCeti.RelativeLogPrism.isBaseChangeMap_cech`: the terms of the Čech complexes, for arbitrary maps `B ⟶ B'`.
* `TauCeti.RelativeLogPrism.exists_isBaseChangeMap_cohomology`, `TauCeti.RelativeLogPrism.IsFramed.exists_isBaseChangeMap_cohomology`:
  **flat base change**.

## Tau Ceti

Roadmap PrismaticCohomology, Part IV, §8.21.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti.RelativeLogPrism

open BoundedPrismCat (adicIdeal isFlat)
open ChartedLogPrism (Hom restrict Framing)
open OModule (IsCrystal)

variable {p : ℕ} [Fact p.Prime] {R₀ R₀' R R' : CommRingCat.{u}} {P₀ P : Type u} [CommMonoid P₀] [CommMonoid P] {θ₀ : P₀ →* R₀}
  {θ₀' : P₀ →* R₀'} {θ : P →* R} {θ' : P →* R'} {r : R₀ ⟶ R} {r₀ : R₀ ⟶ R₀'} {ρ : R ⟶ R'} {r' : R₀' ⟶ R'} {j : P₀ →* P}

section Action

variable {w : θ.comp j = (r.hom : R₀ →* R).comp θ₀} {B : ChartedLogPrism p θ₀} {m : ℕ}

variable (m) in
/-- The ring `A / J ^ m`, where `A` is the ring of `B`. -/
abbrev baseRing (B : ChartedLogPrism p θ₀) : Type u := ((adicIdeal p).level m).obj B.base.right

/-- **The action of `A / J ^ m`** on a module over `𝒪 / J ^ m`, where `A` is the ring of the base `B`. -/
def baseAction (M : OModule (((adicIdeal p).restrict (toPrism w B)).level m)) :
    ScalarAction (baseRing m B) M.toAb :=
  .ofOModule M (fun X ↦ (((adicIdeal p).level m).map (baseHom X)).hom) fun {X Y} f a ↦ by
    rw [← baseHom_comp f, Functor.map_comp]
    rfl

end Action

variable {hr : IsPushout r r₀ ρ r'} {w : θ.comp j = (r.hom : R₀ →* R).comp θ₀} {w' : θ'.comp j = (r'.hom : R₀' →* R').comp θ₀'}
  {w₀ : θ₀'.comp (.id P₀) = (r₀.hom : R₀ →* R₀').comp θ₀} {wρ : θ'.comp (.id P) = (ρ.hom : R →* R').comp θ}
  {B : ChartedLogPrism p θ₀} {B' : ChartedLogPrism p θ₀'} {β : B ⟶ (restrict w₀).obj B'} {S : RelativeLogPrism w B} {S' : RelativeLogPrism w' B'}
  {m : ℕ}

variable (hr w' wρ β) in
/-- The restriction of a module to the site over `B'`. -/
def restrictModule (M : OModule (((adicIdeal p).restrict (toPrism w B)).level m)) : OModule (((adicIdeal p).restrict (toPrism w' B')).level m) :=
  (OModule.restrict (changeBase hr w' wρ β)).obj M

theorem isCrystal_restrictModule {M : OModule (((adicIdeal p).restrict (toPrism w B)).level m)} (hM : IsCrystal _ M) :
    IsCrystal _ (restrictModule hr w' wρ β M) := hM.restrict (changeBase hr w' wρ β)

theorem baseHom_comp_changeBase {X : RelativeLogPrism w B} {X' : RelativeLogPrism w' B'} (ψ : X ⟶ (changeBase hr w' wρ β).obj X') :
    baseHom X ≫ (toPrism w B).map ψ = (Hom.base β).right ≫ baseHom X' := (baseHom_comp ψ).trans (baseHom_changeBase hr w' wρ β X')

variable (m β) in
/-- The map `A / J ^ m → A' / J ^ m`. -/
def baseMap : baseRing m B →+* baseRing m B' := (((adicIdeal p).level m).map (Hom.base β).right).hom

theorem level_map_comp_baseMap {X : RelativeLogPrism w B} {X' : RelativeLogPrism w' B'} (ψ : X ⟶ (changeBase hr w' wρ β).obj X') :
    (((adicIdeal p).level m).map ((toPrism w B).map ψ)).hom.comp (((adicIdeal p).level m).map (baseHom X)).hom =
      (((adicIdeal p).level m).map (baseHom X')).hom.comp (baseMap β m) :=
  hom_comp_eq (𝒪 := (adicIdeal p).level m) (baseHom_comp_changeBase ψ)

/-- The map of values that is given by a map to an object over `B'`. -/
def cechMap (M : OModule (((adicIdeal p).restrict (toPrism w B)).level m)) {X : RelativeLogPrism w B} {X' : RelativeLogPrism w' B'}
    (ψ : X ⟶ (changeBase hr w' wρ β).obj X') : (baseAction M).Obj X →ₛₗ[baseMap β m] (baseAction (restrictModule hr w' wρ β M)).Obj X' where
  toFun := M.map ψ
  map_add' := map_add (M.map ψ)
  map_smul' a x := (map_smulₛₗ (M.map ψ) ((((adicIdeal p).level m).map (baseHom X)).hom a) x).trans
    (congrArg (· • M.map ψ x) (RingHom.congr_fun (level_map_comp_baseMap ψ) a))

/-- **Base change of the values** of a crystal, along an arbitrary map `B ⟶ B'` (`proofs.md`, 10.10 (a)). For the self-coproducts these are the
terms of the Čech complexes. -/
theorem isBaseChangeMap_cech {M : OModule (((adicIdeal p).restrict (toPrism w B)).level m)} (hM : IsCrystal _ M) {X : RelativeLogPrism w B}
    {X' : RelativeLogPrism w' B'} {ψ : X ⟶ (changeBase hr w' wρ β).obj X'} (hψ : IsBaseChange ψ) (hX : isFlat p (baseHom X)) :
    IsBaseChangeMap (baseMap β m) (cechMap M ψ) :=
  IsBaseChangeMap.of_isPushout (A' := (((adicIdeal p).restrict (toPrism w B)).level m).obj X)
    (C := (((adicIdeal p).restrict (toPrism w B)).level m).obj ((changeBase hr w' wρ β).obj X')) (f := baseMap β m) (g := (((adicIdeal p).level m).map (baseHom X)).hom)
    (h := (((adicIdeal p).level m).map (baseHom X')).hom) (i := ((((adicIdeal p).restrict (toPrism w B)).level m).map ψ).hom)
    (hψ.isPushout_level hX m).flip (level_map_comp_baseMap ψ) (hM ψ)

/-- The base change maps commute with the differentials. -/
theorem cechMap_d (M : OModule (((adicIdeal p).restrict (toPrism w B)).level m)) {φ : S ⟶ (changeBase hr w' wρ β).obj S'} {T : CoproductNerve S}
    {T' : CoproductNerve S'} {ψ : ∀ n, T.obj n ⟶ (changeBase hr w' wρ β).obj (T'.obj n)}
    (hψ : ∀ n i, φ ≫ (changeBase hr w' wρ β).map (T'.ι n i) = T.ι n i ≫ ψ n) (n : ℕ) (x : (baseAction M).Obj (T.obj n)) :
    cechMap M (ψ (n + 1)) ((baseAction M).d T n x) = (baseAction (restrictModule hr w' wρ β M)).d T' n (cechMap M (ψ n) x) :=
  CechNerve.map_d_comp T T' (changeBase hr w' wρ β) M.toAb (fun i ↦ comp_changeBase_map hψ i.succAbove) x

section Cohomology

variable {M : OModule (((adicIdeal p).restrict (toPrism w B)).level m)} (hM : IsCrystal _ M) (hS : IsCechObject (toPrism w B) S)
  (hS' : IsCechObject (toPrism w' B') S') (hβ : isFlat p (Hom.base β).right)
include hS hS' hβ

/-- **Flat base change** (`proofs.md`, 10.10 (b)). Let `S` be a Čech object and `S'` its base change along a flat map `B ⟶ B'`, such that the
self-coproducts of `S'` are the base changes of those of `S`. Then the cohomology over `B'` is the tensor product of the cohomology over `B` with
`A' / J ^ m`, by the map that is given by the maps of Čech complexes. -/
theorem exists_isBaseChangeMap_cohomology {φ : S ⟶ (changeBase hr w' wρ β).obj S'} {T : CoproductNerve S} (hT : ∀ n, isFlat p (baseHom (T.obj n)))
    {T' : CoproductNerve S'} {ψ : ∀ n, T.obj n ⟶ (changeBase hr w' wρ β).obj (T'.obj n)} (hψ : ∀ n, IsBaseChange (ψ n))
    (hψ' : ∀ n i, φ ≫ (changeBase hr w' wρ β).map (T'.ι n i) = T.ι n i ≫ ψ n) (n : ℕ) :
    ∃ l : (baseAction M).Cohomology (isCoverAcyclic_of_isCrystal_level m hM) n →ₛₗ[baseMap β m]
        (baseAction (restrictModule hr w' wρ β M)).Cohomology (isCoverAcyclic_of_isCrystal_level m (isCrystal_restrictModule hM)) n,
      IsBaseChangeMap _ l ∧ ∀ x, l (hS.cohomologyLinearEquiv _ _ (exists_isCover_isOrientable w B) T n ((baseAction M).classMap T n x)) =
        hS'.cohomologyLinearEquiv _ _ (exists_isCover_isOrientable w' B') T' n ((baseAction (restrictModule hr w' wρ β M)).classMap T' n
          ((baseAction M).mapKer T _ T' (φ := baseMap β m) (m := fun n ↦ cechMap M (ψ n)) (cechMap_d M hψ') n x)) := by
  obtain ⟨l, hl, hl'⟩ := ScalarAction.exists_isBaseChangeMap_homology (baseAction M) T (baseAction (restrictModule hr w' wρ β M)) T'
    (φ := baseMap β m) ((BoundedPrismCat.isFlat_iff_level _).mp hβ m) (fun n ↦ isBaseChangeMap_cech hM (hψ n) (hT n)) (cechMap_d M hψ') n
  let e := hS.cohomologyLinearEquiv (baseAction M) (isCoverAcyclic_of_isCrystal_level m hM) (exists_isCover_isOrientable w B) T n
  let e' := hS'.cohomologyLinearEquiv (baseAction (restrictModule hr w' wρ β M))
    (isCoverAcyclic_of_isCrystal_level m (isCrystal_restrictModule hM)) (exists_isCover_isOrientable w' B') T' n
  have h (x) : ((e'.toLinearMap.comp l).comp e.symm.toLinearMap) (e x) = e' (l x) := congrArg (fun x ↦ e' (l x)) (e.symm_apply_apply x)
  exact ⟨(e'.toLinearMap.comp l).comp e.symm.toLinearMap, hl.conj e e' h, fun x ↦ (h _).trans (congrArg e' (hl' x))⟩

end Cohomology

/-- The self-coproducts of a Čech object that is flat over `B` are flat over `B`. So the terms of its Čech complex with values in `𝒪 / J ^ m` are
flat over `A / J ^ m` (`proofs.md`, 10.10 (a)). -/
theorem isFlat_baseHom_coproductNerve (hS : IsCechObject (toPrism w B) S) (h : isFlat p (baseHom S)) (n : ℕ) :
    isFlat p (baseHom (hS.coproductNerve.obj n)) := isFlat_baseHom_of_hom _ (hS.prismCover_ι n 0) h

/-- The structure sheaf on the site over `B'` is the restriction of the one on the site over `B`. -/
theorem restrictModule_unit : restrictModule hr w' wρ β (.unit (((adicIdeal p).restrict (toPrism w B)).level m)) = .unit _ := rfl

/-- **Flat base change for relative framed log prisms** (`proofs.md`, 10.10 (b)). If there is a relative framed log prism `S` that is flat over `B`,
and `B ⟶ B'` is flat, then the cohomology of a crystal over `B'` is the tensor product of the cohomology over `B` with `A' / J ^ m`. -/
theorem IsFramed.exists_isBaseChangeMap_cohomology {N N' : Type u} {x : N' → R} {s₀ : P₀ →* B.monoid} {σ : Framing x S.right}
    (hS : IsFramed s₀ σ) [IsCancelMul P] (b : RelativeGroupBasis j N) (hs₀ : ∀ q, B.proj (s₀ q) = q)
    (hs₀' : ∀ q, B.deltaLogStructure.deltaLog (s₀ q) = 0) (h : isFlat p (baseHom S)) (hβ : isFlat p (Hom.base β).right)
    {M : OModule (((adicIdeal p).restrict (toPrism w B)).level m)} (hM : IsCrystal _ M) (n : ℕ) :
    ∃ l : (baseAction M).Cohomology (isCoverAcyclic_of_isCrystal_level m hM) n →ₛₗ[baseMap β m]
        (baseAction (restrictModule hr w' wρ β M)).Cohomology (isCoverAcyclic_of_isCrystal_level m (isCrystal_restrictModule hM)) n,
      IsBaseChangeMap _ l := by
  obtain ⟨S', φ, hφ⟩ := exists_isBaseChange hr w' wρ β S h
  obtain ⟨σ', hS', -⟩ := hφ.exists_isFramed hs₀ hS
  have hC := hS.isCechObject b hs₀ hs₀'
  have hC' := hS'.isCechObject b (proj_mapSec hs₀) (deltaLog_mapSec hs₀')
  have hT := isFlat_baseHom_coproductNerve hC h
  obtain ⟨T', ψ, hψ, hψ'⟩ := hφ.exists_coproductNerve hC.coproductNerve hT
  obtain ⟨l, hl, -⟩ := RelativeLogPrism.exists_isBaseChangeMap_cohomology hM hC hC' hβ hT hψ hψ' n
  exact ⟨l, hl⟩

end TauCeti.RelativeLogPrism
