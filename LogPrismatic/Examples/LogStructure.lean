/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Examples.ChartedLogPrism
public import LogPrismatic.Prismatic.Log.EtaleStrict
public import LogPrismatic.Prismatic.Log.SheafSite
public import LogPrismatic.Prismatic.Log.SheafStrict
public import LogPrismatic.Prismatic.Log.Split
public import LogPrismatic.Prismatic.OverFp
import Mathlib.RingTheory.Unramified.Field

/-!
# Tests for log structures as sheaves

These are the tests of `proofs.md`, 8.13. Each of them would fail if a definition had a condition too much or too little.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure Logification

open EtalePrism (toPrism isFlat_map)

variable {p : ℕ} [Fact p.Prime]

/-! ### Étale maps -/

section Witt

variable {k K : Type u} [Field k] [CharP k p] [PerfectRing k p] [Field K] [CharP K p] [PerfectRing K p] (f : k →+* K)

/-- The map of prisms `(W(k), (p)) → (W(K), (p))`. -/
noncomputable def wittHom : BoundedPrismCat.of (Prism.wittVector (p := p) (k := k)) Prism.isBounded_wittVector ⟶
    BoundedPrismCat.of (Prism.wittVector (p := p) (k := K)) Prism.isBounded_wittVector :=
  homMk
    { toRingHom := WittVector.map f
      isDeltaMap := WittVector.isDeltaMap_map f
      map_ideal_le := by
        rw [Prism.wittVector_ideal, Prism.wittVector_ideal, Ideal.map_span, Set.image_singleton, map_natCast] }

/-- If `W(k) → W(K)` is étale, then `K` is finite over `k`. So a map that is flat but does not come from a finite extension is not étale. -/
example (h : isEtale p (wittHom (p := p) f)) : f.Finite := by
  have hK (F : Type u) [Field F] [CharP F p] [PerfectRing F p] :
      (Prism.wittVector (p := p) (k := F)).adicIdeal = RingHom.ker (WittVector.constantCoeff (p := p) (R := F)) := by
    rw [Prism.adicIdeal, Prism.wittVector_ideal, sup_idem, WittVector.ker_constantCoeff]
  let e (F : Type u) [Field F] [CharP F p] [PerfectRing F p] : (WittVector p F ⧸ (Prism.wittVector (p := p) (k := F)).adicIdeal) ≃+* F :=
    (Ideal.quotEquivOfEq (hK F)).trans (RingHom.quotientKerEquivOfSurjective (WittVector.constantCoeff_surjective p))
  have h1 := RingHom.Etale.stableUnderComposition _ _ (.of_bijective (e k).symm.bijective : (e k).symm.toRingHom.Etale)
    (RingHom.Etale.stableUnderComposition _ _ (etale_reductionRing_map h) (.of_bijective (e K).bijective : (e K).toRingHom.Etale))
  have h2 : ((e K).toRingHom.comp ((reductionRing p).map (wittHom f)).hom).comp (e k).symm.toRingHom = f := RingHom.ext fun x ↦ by
    obtain ⟨x, rfl⟩ := (e k).surjective x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun y ↦ e K (((reductionRing p).map (wittHom f)).hom y)) ((e k).symm_apply_apply _)
  have h3 : f.Etale := h2 ▸ h1
  algebraize [f]
  exact Algebra.FormallyUnramified.finite_of_free k K

end Witt

/-! ### Log structures -/

section Sheaf

variable {𝒪 : BoundedPrismCat.{u} p ⥤ CommRingCat.{u}} {X : BoundedPrismCat.{u} p}

/-- The structure sheaf with the identity is a log structure. -/
example [IsEtaleSheaf 𝒪] : IsLogStructure (𝒪 := 𝒪) (X := X) ⟨ringMonoid 𝒪 X, fun _ ↦ .id _, fun _ _ ↦ rfl⟩ where
  isMonoidSheaf := isMonoidSheaf_ringMonoid 𝒪
  isLogRing _ := isLogRing_iff_existsUnique.mpr fun u ↦ ⟨(u : 𝒪.obj _), rfl, fun _ h ↦ h⟩

/-- A log structure is trivial over a prism with `𝒪 = 0`, for example over the zero prism in `E(X)`. -/
theorem subsingleton_obj {L : PrelogStructure 𝒪 X} (hL : L.IsLogStructure) {B : EtalePrism X} (h : Subsingleton (𝒪.obj ((toPrism X).obj B))) :
    Subsingleton (L.monoid.obj B) :=
  ⟨fun _ _ ↦ (hL.isLogRing B).eq_of_apply_eq (Subsingleton.elim _ _) (isUnit_of_subsingleton _)⟩

/-- The monoid `ℕ`, in the universe `u`. -/
abbrev Nat' : Type u := Multiplicative (PUnit.{u + 1} →₀ ℕ)

/-- The chart `ℕ → A`, `1 ↦ 0`. -/
noncomputable abbrev zeroChart (A : Type u) [CommRing A] : Nat'.{u} →* A := coordChart fun _ ↦ 0

theorem isUnit_zeroChart {A : Type u} [CommRing A] [Nontrivial A] {n : Nat'.{u}} (h : IsUnit (zeroChart A n)) : n = 1 :=
  eq_one_of_isUnit_coordChart (fun _ ↦ not_isUnit_zero) n h

/-- The exponent of an element of the associated log ring of the zero chart is determined by the element. -/
theorem eq_of_of_mul_unit_eq {A : Type u} [CommRing A] [Nontrivial A] {α : Nat'.{u} →* A} (hα : α = zeroChart A) {m n : Nat'.{u}}
    {u v : Aˣ} (h : Logification.of α m * Logification.unit α u = Logification.of α n * Logification.unit α v) : m = n := by
  subst hα
  obtain ⟨s, t, h1, -⟩ := Logification.of_mul_unit_eq_iff.mp h
  have hs : (s : Nat'.{u}) = 1 := isUnit_zeroChart (mem_unitPart.mp s.2)
  have ht : (t : Nat'.{u}) = 1 := isUnit_zeroChart (mem_unitPart.mp t.2)
  rwa [hs, ht, mul_one, mul_one] at h1

theorem of_eq_of_mul_unit_one {A M : Type*} [CommRing A] [CommMonoid M] (α : M →* A) (m : M) : of α m = of α m * unit α 1 := by
  rw [map_one, mul_one]

theorem ringStr_constRing_zeroChart (B : EtalePrism X) : (constRing (X := X) (zeroChart X.obj)).ringStr B = zeroChart ((toPrism X).obj B).obj :=
  coordChart_hom_ext fun j ↦ by
    refine (congrArg (toHom B.str).toRingHom (coordChart_coord _ j)).trans ((map_zero _).trans ?_)
    exact (coordChart_coord (fun _ ↦ (0 : ((toPrism X).obj B).obj)) j).symm

/-- **The associated log rings do not form a sheaf** (`proofs.md`, 8.13, test 1): for the chart `ℕ → A`, `1 ↦ 0`, the sections over `B × B` with
exponents `1` and `0` on the two factors do not come from `ℕ`. So the associated sheaf in 8.5 is needed. -/
example [Nontrivial X.obj] : ¬IsMonoidSheaf (covers X) (constRing (X := X) (zeroChart X.obj)).logify.monoid := fun h ↦ by
  let α : Nat'.{u} →* X.obj := (constRing (X := X) (zeroChart X.obj)).ringStr (self X)
  have h1 := HasUniqueGluing.commutesWithFiniteProducts (U := toPrism X) h (EtalePrism.proj fun _ : Bool ↦ self X) ⟨EtalePrism.isLimitPi _⟩
  obtain ⟨x, hx⟩ := h1.2 fun i ↦ (Logification.of α (if i then coord ⟨⟩ else 1) : Logification α)
  obtain ⟨m, u, rfl⟩ := Logification.exists_eq x
  have h2 (i : Bool) : m = if i then coord ⟨⟩ else 1 := by
    let f := EtalePrism.proj (fun _ : Bool ↦ self X) i
    have h3 : Logification.map (α := (constRing (zeroChart X.obj)).ringStr _) (β := α) (toHom ((toPrism X).map f)).toRingHom.toMonoidHom (.id _)
        (MonoidHom.ext ((constRing (zeroChart X.obj)).ringStr_map f)) (of _ m * unit _ u) = of α (if i then coord ⟨⟩ else 1) := congrFun hx i
    have h4 := ((map_mul _ _ _).trans (congrArg₂ _ (map_of ..) (map_unit ..))).symm.trans h3
    exact eq_of_of_mul_unit_eq (A := X.obj) (α := α) (v := 1) (ringStr_constRing_zeroChart (self X)) (h4.trans (of_eq_of_mul_unit_one α _))
  have h3 : coord ⟨⟩ = (1 : Nat'.{u}) := (h2 true).symm.trans (h2 false)
  have h4 := DFunLike.congr_fun (congrArg Multiplicative.toAdd h3) ⟨⟩
  rw [coord_eq] at h4
  simp at h4

/-- A homomorphism from a trivial log structure to one with a section that is not a unit does not give an inverse image. -/
example {L L' : PrelogStructure 𝒪 X} (hL : L.IsLogStructure) (hu : ∀ B x, IsUnit (L.str B x)) (h : HomOver (𝟙 X) L.monoid L'.monoid)
    {B : EtalePrism X} {y : L'.monoid.obj B} (hy : ¬IsUnit (L'.str B y)) : ¬IsInverseImage h := fun H ↦ by
  obtain ⟨s, ⟨hs, -⟩, -⟩ := H.existsUnique_factor hL (HomOver.id _) (isOver_id L)
  have h1 : L.str B ((s.app B).hom y) = L'.str B y := congrArg (fun t : L'.monoid ⟶ ringMonoid 𝒪 X ↦ (t.app B).hom y) hs
  exact hy (h1 ▸ hu B _)

end Sheaf

/-! ### Log prisms with sheaves -/

section SheafLogPrism

variable {R : CommRingCat.{u}}

/-- On every prism over `R` there is a log prism with sheaves over the chart `ℕ → R`, `1 ↦ 0`. -/
example (S : PrismsOver p R) : ∃ X : SheafLogPrism p (zeroChart R), Nonempty (X.base ≅ S) := by
  let Y : ChartedLogPrism p (zeroChart R) := (CoordLogPrism.functor p _).obj (zeroCoordLogPrism S)
  exact ⟨(SheafLogPrism.toCharted p (zeroChart R)).objPreimage Y,
    ⟨(ChartedLogPrism.toPrismsOver p _).mapIso ((SheafLogPrism.toCharted p (zeroChart R)).objObjPreimageIso Y)⟩⟩

/-- **The chart condition is needed** (`proofs.md`, 8.13, test 5): the log structure of a log prism over the chart `ℕ → R`, `1 ↦ 0`, also has a
homomorphism from the trivial monoid, but this is not a chart. -/
example (X : SheafLogPrism p (zeroChart R)) [Nontrivial (X.base.ring ⧸ X.base.ideal)] (h) :
    ¬IsChart (P := PUnit) (φ := (1 : PUnit →* (quotientRing p).obj X.base.right)) (X.isLogStructure.reduction X.isCancelMul) 1 h := fun H ↦ by
  have h1 : IsUnit (X.chart (coord ⟨⟩)) := H.isAssociated.isUnit (fun B _ ↦ isUnit_one.map ((quotientRing p).map B.str).hom) _ _
  have h2 : X.log.reduction.str (self X.base.right) (X.chart (coord ⟨⟩)) = 0 :=
    ((X.str_chart _).trans (toSelf_eq (𝒪 := quotientRing p) X.base.right _)).trans ((congrArg X.base.structureMap (coordChart_coord _ _)).trans (map_zero _))
  have h3 := h1.map (X.log.reduction.str (self X.base.right))
  rw [h2] at h3
  exact not_isUnit_zero (M₀ := X.base.ring ⧸ X.base.ideal) h3

/-- For the trivial chart, log prisms with sheaves are prisms over `R`. -/
example : (SheafLogPrism.toPrismsOver p (1 : PUnit.{u + 1} →* R)).IsEquivalence := SheafLogPrism.isEquivalence_toPrismsOver fun _ ↦ isUnit_one

end SheafLogPrism

/-! ### Charts that agree étale locally -/

section Local

variable {ι : Type} [Finite ι] (A : ι → Type) [∀ i, CommRing (A i)] {P : Type} [CommMonoid P] (a : ∀ i, P →* A i)

/-- The chart `P → ∏ A i`, `q ↦ (a i q)`. -/
def diagonalChart : P →* CommRingCat.of (∀ i, A i) := MonoidHom.pi a

/-- The chart `P ^ ι → ∏ A i`, `q ↦ (a i (q i))`. -/
def productChart : (ι → P) →* CommRingCat.of (∀ i, A i) := MonoidHom.pi fun i ↦ (a i).comp (Pi.evalMonoidHom _ i)

omit [Finite ι] in
theorem productChart_comp : (productChart A a).comp (Pi.constMonoidHom ι P) =
    ((𝟙 (CommRingCat.of (∀ i, A i)) : _ ⟶ _).hom : CommRingCat.of (∀ i, A i) →* CommRingCat.of (∀ i, A i)).comp (diagonalChart A a) := rfl

/-- The projection makes `A i` an algebra over the product. -/
local instance algebraEval (i : ι) : Algebra (∀ i, A i) (A i) := (Pi.evalRingHom A i).toAlgebra

/-- The projections of a finite product are étale. -/
local instance etale_eval (i : ι) : Algebra.Etale (∀ i, A i) (A i) := by
  classical
  have h1 : IsLocalization.Away (Pi.single i 1 : ∀ i, A i) (A i) := by
    refine IsLocalization.away_of_isIdempotentElem ?_ (le_antisymm (fun x hx ↦ ?_) ?_) (fun x ↦ ⟨Pi.single i x, Pi.single_eq_same i x⟩)
    · rw [IsIdempotentElem, ← Pi.single_mul, mul_one]
    · refine Ideal.mem_span_singleton.mpr ⟨x, funext fun j ↦ ?_⟩
      obtain rfl | hj := eq_or_ne j i
      · simpa using (show x j = 0 from hx)
      · simp [hj]
    · refine (Ideal.span_singleton_le_iff_mem _).mpr ?_
      change 1 - (Pi.single i 1 : ∀ i, A i) i = 0
      rw [Pi.single_eq_same, sub_self]
  exact .of_isLocalizationAway (Pi.single i 1 : ∀ i, A i)

omit [Finite ι] in
/-- Over `A i` the diagonal `P → P ^ ι` is strict, because the other coordinates of `P ^ ι` go to `1`. -/
theorem bijective_map_const (i : ι) (w) : Function.Bijective (Logification.map (α := a i) (β := (a i).comp (Pi.evalMonoidHom _ i)) (.id _)
    (Pi.constMonoidHom ι P) w) := by
  classical
  let r : Logification ((a i).comp (Pi.evalMonoidHom (fun _ ↦ P) i)) →* Logification (a i) :=
    Logification.map (α := (a i).comp (Pi.evalMonoidHom (fun _ ↦ P) i)) (β := a i) (.id _) (Pi.evalMonoidHom (fun _ ↦ P) i) rfl
  refine MonoidHom.bijective_of_comp_eq_id (g := r) (Logification.hom_ext (MonoidHom.ext fun m ↦ ?_) (MonoidHom.ext fun u ↦ ?_))
    (Logification.hom_ext (MonoidHom.ext fun q ↦ ?_) (MonoidHom.ext fun u ↦ ?_))
  · simp [r]
  · simp [r]
  · have h1 (q : ι → P) : (Function.update q i 1) i = 1 := Function.update_self i 1 q
    have h2 (q : ι → P) : Function.update q i 1 ∈ unitPart ((a i).comp (Pi.evalMonoidHom (fun _ ↦ P) i)) := mem_unitPart.mpr (by simp)
    let c : ι → P := Function.const ι (q i)
    have h3 : Logification.map (.id _) (Pi.constMonoidHom ι P) w (r (of _ q)) = of _ c := by simp [r, c]; rfl
    refine h3.trans ?_
    have h4 := (of_mul_unit_eq_iff (α := (a i).comp (Pi.evalMonoidHom (fun _ ↦ P) i)) (m := c) (n := q) (u := 1) (v := 1)).mpr
      ⟨⟨_, h2 q⟩, ⟨_, h2 c⟩, funext fun j ↦ ?_, ?_⟩
    · simpa using h4
    · obtain rfl | hj := eq_or_ne j i
      · simp [c]
      · simp [c, hj, mul_comm]
    · refine congrArg (1 * ·) (Units.ext ?_)
      simp
  · simp [r]

/-- **Étale local independence of the chart, an example that is not covered by the global statement** (`proofs.md`, 8.11, remark 2): for a finite
product of rings and `a i : P → A i`, the chart `P → ∏ A i` can be replaced by `P ^ ι → ∏ A i`. -/
example [IsCancelMul P] : (ChartedLogPrism.restrict (p := p) (productChart_comp A a)).IsEquivalence := by
  have : @Module.FaithfullyFlat (CommRingCat.of (∀ i, A i)) (∀ i, A i) _ _ (Pi.module _ _ _) :=
    inferInstanceAs (Module.FaithfullyFlat (∀ i, A i) (∀ i, A i))
  exact ChartedLogPrism.isEquivalence_restrict_of_etale A (w' := fun _ ↦ rfl) fun i ↦ bijective_map_const A a i _

end Local

end TauCeti
