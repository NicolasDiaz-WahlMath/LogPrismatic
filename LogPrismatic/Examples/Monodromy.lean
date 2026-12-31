/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.LocallyCharted
public import LogPrismatic.Log.Chart
public import LogPrismatic.Prismatic.Etale.Spf
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# A log structure with charts only étale locally

This is test 1 of `proofs.md`, 9.13. Let `𝔽_q` be the extension of degree two of `𝔽_p`. There is a log structure on `Spec 𝔽_p` that looks over
`𝔽_q` like the one of a node, with two branches, and such that the Frobenius exchanges the two branches. It is locally charted, but it has no chart
over `𝔽_p`. So the definition of locally charted log structures cannot be replaced by the existence of a chart.

For the construction let `T ^ 2 + b T + c` be a polynomial with two different roots in `𝔽_q`. The log structure is the one associated with the
free monoids on the sets of roots in the algebras `B`, where all generators are sent to `0`.

## Main definitions

* `EtaleGeometry.Root b c B`: the roots of the polynomial.
* `EtaleGeometry.branches`: the prelog structure.

## Main results

* `EtaleGeometry.isLocallyCharted_branches`: the log structure is locally charted.
* `EtaleGeometry.not_hasIntegralChart_branches`: it has no chart if an automorphism exchanges the two roots.
* `SpfCat.exists_isLocallyCharted_not_hasIntegralChart_zmod`: the example over `Spf 𝔽_p`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

namespace EtaleGeometry

open PrelogStructure HomOver Logification

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {X : 𝒜}

/-- If `s` and `t` generate the unit ideal of `red B`, then `B` has an étale cover by an object on which `s` is a unit and one on which `t` is. -/
theorem exists_isCovering_isUnit {B : Et X} (s : Bool → red.obj ((incl X).obj B)) (h : Ideal.span (Set.range s) = ⊤) :
    ∃ (C : Bool → Et X) (f : ∀ i, B ⟶ C i), (covers X).IsCovering f ∧ ∀ i, IsUnit ((red.map ((incl X).map (f i))).hom (s i)) := by
  have H (i : Bool) : ∃ (C : Et X) (f : B ⟶ C), IsUnit ((red.map ((incl X).map f)).hom (s i)) ∧
      ∀ J : Ideal (red.obj ((incl X).obj B)), J.map (red.map ((incl X).map f)).hom = ⊤ → s i ∈ J.radical := by
    let E := Localization.Away (s i)
    let a : red.obj ((incl X).obj B) ⟶ .of E := CommRingCat.ofHom (algebraMap _ E)
    obtain ⟨Y, g, hg, e, he⟩ := exists_isEt _ a (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (s i)))
    obtain ⟨C, f, e', he'⟩ := exists_map g hg
    have h1 : red.map ((incl X).map f) = a ≫ e.inv ≫ red.map e'.inv := by
      rw [← he, Category.assoc, e.hom_inv_id_assoc, ← red.map_comp, ← he', Category.assoc, e'.hom_inv_id, Category.comp_id]
    refine ⟨C, f, ?_, fun J hJ ↦ ?_⟩
    · rw [h1]
      exact (IsLocalization.Away.algebraMap_isUnit (S := E) (s i)).map (e.inv ≫ red.map e'.inv).hom
    · have h2 : a = red.map ((incl X).map f) ≫ red.map e'.hom ≫ e.hom := by
        rw [← Category.assoc, ← red.map_comp, he', he]
      have h3 : J.map (algebraMap _ E) = ⊤ := by
        change J.map a.hom = ⊤
        rw [h2, CommRingCat.hom_comp, ← Ideal.map_map, hJ, Ideal.map_top]
      have h4 : ¬Disjoint (Submonoid.powers (s i) : Set (red.obj ((incl X).obj B))) J := fun h ↦
        (IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers (s i)) E J).mpr h h3
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Set.not_disjoint_iff.mp h4
      exact ⟨n, hn⟩
  choose C f h1 h2 using H
  refine ⟨C, f, (isCovering_iff _).mpr fun J hJ ↦ Ideal.radical_eq_top.mp ?_, h1⟩
  rw [← top_le_iff, ← h, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact h2 i J (hJ i)

/-! ### The prelog structure -/

section Root

variable (b c : red.obj X)

/-- The roots of `T ^ 2 + b T + c` in `red B`. -/
def Root (B : Et X) : Type u :=
  {y : red.obj ((incl X).obj B) // y ^ 2 + (red.map (ofBase B)).hom b * y + (red.map (ofBase B)).hom c = 0}

variable {b c}

theorem red_map_ofBase {B C : Et X} (f : B ⟶ C) (x : red.obj X) :
    (red.map ((incl X).map f)).hom ((red.map (ofBase B)).hom x) = (red.map (ofBase C)).hom x := by
  rw [← ofBase_map f, red.map_comp]
  rfl

/-- The image of a root. -/
def Root.map {B C : Et X} (f : B ⟶ C) (y : Root b c B) : Root b c C :=
  ⟨(red.map ((incl X).map f)).hom y.1, by
    have h := congrArg (red.map ((incl X).map f)).hom y.2
    rwa [map_add, map_add, map_mul, map_pow, red_map_ofBase, red_map_ofBase, map_zero] at h⟩

theorem Root.map_id {B : Et X} (y : Root b c B) : y.map (𝟙 B) = y := Subtype.ext (by
  change (red.map ((incl X).map (𝟙 B))).hom y.1 = y.1
  rw [(incl X).map_id, red.map_id]
  rfl)

theorem Root.map_comp {B C D : Et X} (f : B ⟶ C) (g : C ⟶ D) (y : Root b c B) : y.map (f ≫ g) = (y.map f).map g := Subtype.ext (by
  change (red.map ((incl X).map (f ≫ g))).hom y.1 = _
  rw [(incl X).map_comp, red.map_comp]
  rfl)

/-- Locally every root is one of two given roots whose difference is a unit. -/
theorem Root.exists_isCovering {B : Et X} {y₀ y₁ : Root b c B} (h : IsUnit (y₀.1 - y₁.1)) (y : Root b c B) :
    ∃ (C : Bool → Et X) (f : ∀ i, B ⟶ C i), (covers X).IsCovering f ∧ ∀ i, y.map (f i) = y₀.map (f i) ∨ y.map (f i) = y₁.map (f i) := by
  have h0 := y₀.2
  have h1 := y₁.2
  have h2 := y.2
  set b' := (red.map (ofBase B)).hom b
  set c' := (red.map (ofBase B)).hom c
  have h3 : y₀.1 + y₁.1 + b' = 0 := (h.mul_right_eq_zero (b := y₀.1 + y₁.1 + b')).mp (by linear_combination h0 - h1)
  have h4 : (y.1 - y₀.1) * (y.1 - y₁.1) = 0 := by linear_combination h2 - h0 + (y₀.1 - y.1) * h3
  obtain ⟨C, f, hf, H⟩ := exists_isCovering_isUnit (fun i ↦ if i then y.1 - y₁.1 else y.1 - y₀.1) (by
    refine Ideal.eq_top_of_isUnit_mem _ ?_ h
    have := sub_mem (Ideal.subset_span (Set.mem_range_self true)) (Ideal.subset_span (Set.mem_range_self
      (f := fun i : Bool ↦ if i then y.1 - y₁.1 else y.1 - y₀.1) false))
    simpa using this)
  refine ⟨C, f, hf, fun i ↦ ?_⟩
  have h5 := congrArg (red.map ((incl X).map (f i))).hom h4
  rw [map_mul, map_zero] at h5
  have h6 := H i
  obtain _ | _ := i
  · exact .inr (Subtype.ext (sub_eq_zero.mp ((map_sub _ _ _).symm.trans ((h6.mul_right_eq_zero).mp h5))))
  · exact .inl (Subtype.ext (sub_eq_zero.mp ((map_sub _ _ _).symm.trans ((h6.mul_left_eq_zero).mp h5))))

variable (b c)

/-- The free monoids on the roots. -/
noncomputable def branchMonoid : Et X ⥤ CommMonCat.{u} where
  obj B := .of (Multiplicative (Root b c B →₀ ℕ))
  map f := CommMonCat.ofHom (coordChart fun y ↦ coord (y.map f))
  map_id B := CommMonCat.hom_ext (coordChart_hom_ext fun y ↦ (coordChart_coord _ y).trans (congrArg coord y.map_id))
  map_comp {_ C D} f g := CommMonCat.hom_ext (coordChart_hom_ext fun y ↦ by
    refine (coordChart_coord _ y).trans ((congrArg coord (y.map_comp f g)).trans (Eq.symm ?_))
    exact (congrArg (coordChart fun y : Root b c C ↦ coord (y.map g)) (coordChart_coord (fun y ↦ coord (y.map f)) y)).trans (coordChart_coord _ _))

variable (𝒪 : 𝒜 ⥤ CommRingCat.{u})

/-- The structure maps: all generators are sent to `0`. -/
noncomputable def branchStr (B : Et X) : (branchMonoid b c).obj B →* 𝒪.obj ((incl X).obj B) := coordChart fun _ : Root b c B ↦ 0

theorem branchStr_coord {B : Et X} (y : Root b c B) : branchStr b c 𝒪 B (coord y) = 0 := coordChart_coord _ y

theorem branchStr_map {B C : Et X} (f : B ⟶ C) (x : (branchMonoid b c).obj B) :
    branchStr b c 𝒪 C (((branchMonoid b c).map f).hom x) = (𝒪.map ((incl X).map f)).hom (branchStr b c 𝒪 B x) := by
  have h : (branchStr b c 𝒪 C).comp ((branchMonoid b c).map f).hom =
      ((𝒪.map ((incl X).map f)).hom : _ →* _).comp (branchStr b c 𝒪 B) := coordChart_hom_ext fun y ↦ by
    refine (congrArg (branchStr b c 𝒪 C) (coordChart_coord _ y)).trans ((coordChart_coord _ _).trans ?_)
    exact (map_zero _).symm.trans (congrArg (𝒪.map ((incl X).map f)).hom (branchStr_coord b c 𝒪 y).symm)
  exact DFunLike.congr_fun h x

/-- **The prelog structure of the branches**: the free monoid on the roots, where all generators are sent to `0`. -/
noncomputable def branches : PrelogStructure 𝒪 X where
  monoid := branchMonoid b c
  str := branchStr b c 𝒪
  str_map := branchStr_map b c 𝒪

variable {b c}

/-- The free monoid of rank two. -/
abbrev TwoBranches : Type u := Multiplicative (ULift.{u} Bool →₀ ℕ)

/-- The homomorphism from the free monoid of rank two that is given by two roots. -/
noncomputable def branchHom {B : Et X} (y : ULift.{u} Bool → Root b c B) : TwoBranches.{u} →* (branches b c 𝒪).monoid.obj B :=
  coordChart fun i ↦ coord (y i)

theorem branchHom_coord {B : Et X} (y : ULift.{u} Bool → Root b c B) (i : ULift.{u} Bool) : branchHom 𝒪 y (coord i) = coord (y i) :=
  coordChart_coord _ i

theorem branches_map_coord {B C : Et X} (f : B ⟶ C) (y : Root b c B) :
    ((branches b c 𝒪).monoid.map f).hom (coord y) = coord (y.map f) := coordChart_coord _ y

theorem map_branchHom {B C : Et X} (f : B ⟶ C) (y : ULift.{u} Bool → Root b c B) (m : TwoBranches.{u}) :
    ((branches b c 𝒪).monoid.map f).hom (branchHom 𝒪 y m) = branchHom 𝒪 (fun i ↦ (y i).map f) m := by
  have h : ((branches b c 𝒪).monoid.map f).hom.comp (branchHom 𝒪 y) = branchHom 𝒪 fun i ↦ (y i).map f := coordChart_hom_ext fun i ↦
    (congrArg _ (branchHom_coord 𝒪 y i)).trans ((branches_map_coord 𝒪 f (y i)).trans (branchHom_coord 𝒪 (fun i ↦ (y i).map f) i).symm)
  exact DFunLike.congr_fun h m

theorem branchHom_injective {B : Et X} {y : ULift.{u} Bool → Root b c B} (hy : Function.Injective y) : Function.Injective (branchHom 𝒪 y) := by
  classical
  let g : (branches b c 𝒪).monoid.obj B →* TwoBranches.{u} := coordChart fun r ↦ if r = y ⟨false⟩ then coord ⟨false⟩ else coord ⟨true⟩
  have h : g.comp (branchHom 𝒪 y) = .id _ := coordChart_hom_ext fun i ↦ by
    refine (congrArg g (coordChart_coord _ i)).trans ((coordChart_coord _ (y i)).trans ?_)
    obtain ⟨_ | _⟩ := i
    · simp
    · simp [hy.eq_iff]
  exact Function.LeftInverse.injective (DFunLike.congr_fun h)

/-- Locally all sections of `branches` come from the free monoid of rank two. -/
theorem exists_isCovering_branchHom {B : Et X} {y : ULift.{u} Bool → Root b c B} (h : IsUnit ((y ⟨false⟩).1 - (y ⟨true⟩).1))
    (m : (branches b c 𝒪).monoid.obj B) : ∃ (ι : Type) (_ : Finite ι) (C : ι → Et X) (f : ∀ i, B ⟶ C i), (covers X).IsCovering f ∧
      ∀ i, ∃ n, ((branches b c 𝒪).monoid.map (f i)).hom m = branchHom 𝒪 (fun j ↦ (y j).map (f i)) n := by
  let Q (m : (branches b c 𝒪).monoid.obj B) : Prop := ∃ (ι : Type) (_ : Finite ι) (C : ι → Et X) (f : ∀ i, B ⟶ C i), (covers X).IsCovering f ∧
      ∀ i, ∃ n, ((branches b c 𝒪).monoid.map (f i)).hom m = branchHom 𝒪 (fun j ↦ (y j).map (f i)) n
  let S : Submonoid ((branches b c 𝒪).monoid.obj B) := {
    carrier := {m | Q m}
    one_mem' := ⟨Unit, inferInstance, _, _, (covers X).isCovering_id B, fun _ ↦ ⟨1, (map_one _).trans (map_one _).symm⟩⟩
    mul_mem' := fun {m₁ m₂} ⟨ι, _, C, f, hf, H⟩ ⟨κ, _, D, g, hg, H'⟩ ↦ by
      choose E u v w hv using fun i ↦ (covers X).exists_baseChange hg (f i)
      refine ⟨Σ _ : ι, κ, inferInstance, _, _, (covers X).isCovering_sigma hf hv, fun a ↦ ?_⟩
      obtain ⟨n₁, h1⟩ := H a.1
      obtain ⟨n₂, h2⟩ := H' a.2
      refine ⟨n₁ * n₂, ?_⟩
      rw [map_mul, map_mul]
      congr 1
      · rw [map_comp_apply, h1, map_branchHom]
        exact congrArg (branchHom 𝒪 · n₁) (funext fun j ↦ ((y j).map_comp _ _).symm)
      · rw [← w a.1 a.2, map_comp_apply, h2, map_branchHom]
        exact congrArg (branchHom 𝒪 · n₂) (funext fun j ↦ ((y j).map_comp _ _).symm) }
  have hS (r : Root b c B) : coord r ∈ S := by
    obtain ⟨C, f, hf, H⟩ := Root.exists_isCovering h r
    refine ⟨Bool, inferInstance, C, f, hf, fun i ↦ ?_⟩
    rw [branches_map_coord]
    obtain H | H := H i
    · exact ⟨coord ⟨false⟩, by rw [H]; exact (branchHom_coord 𝒪 (fun j ↦ (y j).map (f i)) _).symm⟩
    · exact ⟨coord ⟨true⟩, by rw [H]; exact (branchHom_coord 𝒪 (fun j ↦ (y j).map (f i)) _).symm⟩
  have h1 : S.subtype.comp (coordChart fun r ↦ ⟨coord r, hS r⟩) = .id _ := coordChart_hom_ext fun r ↦ congrArg S.subtype (coordChart_coord _ r)
  have h2 : (coordChart (fun r ↦ (⟨coord r, hS r⟩ : S)) m : (branches b c 𝒪).monoid.obj B) = m := DFunLike.congr_fun h1 m
  have h3 : m ∈ S := by
    rw [← h2]
    exact Subtype.property _
  exact h3

/-- The exponent and the unit of an element of the associated log ring are determined by the element. -/
theorem eq_of_of_mul_unit_eq_coordChart {A J : Type u} [CommRing A] [Nontrivial A] {m n : Multiplicative (J →₀ ℕ)} {u v : Aˣ}
    (h : of (coordChart fun _ : J ↦ (0 : A)) m * unit _ u = of _ n * unit _ v) : m = n := by
  have h0 {s : Multiplicative (J →₀ ℕ)} (h : IsUnit (coordChart (fun _ : J ↦ (0 : A)) s)) : s = 1 :=
    eq_one_of_isUnit_coordChart (fun _ ↦ not_isUnit_zero) s h
  obtain ⟨s, t, h1, -⟩ := of_mul_unit_eq_iff.mp h
  rwa [h0 (mem_unitPart.mp s.2), h0 (mem_unitPart.mp t.2), mul_one, mul_one] at h1

/-! ### The chart over an object with two roots -/

section Chart

variable {D : Et X} (y : ULift.{u} Bool → Root b c D)

/-- The map from `D` to an object of `Et D`, seen in `Et X`. -/
noncomputable def toRes (B : Et ((incl X).obj D)) : D ⟶ (res (isEt_ofBase D)).obj B :=
  homMk (ofBase B ≫ (resIso (isEt_ofBase D) B).inv) (ofBase_resIso_inv _ B)

theorem toRes_map {B C : Et ((incl X).obj D)} (f : B ⟶ C) : toRes B ≫ (res (isEt_ofBase D)).map f = toRes C := hom_ext (by
  rw [Functor.map_comp, toRes, map_homMk, res_map, Category.assoc, Iso.inv_hom_id_assoc, ofBase_map_assoc, toRes, map_homMk])

/-- The two roots over an object of `Et D`. -/
noncomputable def resRoot (B : Et ((incl X).obj D)) (i : ULift.{u} Bool) : Root b c ((res (isEt_ofBase D)).obj B) := (y i).map (toRes B)

theorem resRoot_map {B C : Et ((incl X).obj D)} (f : B ⟶ C) (i : ULift.{u} Bool) :
    (resRoot y B i).map ((res (isEt_ofBase D)).map f) = resRoot y C i :=
  ((y i).map_comp _ _).symm.trans (congrArg (y i).map (toRes_map f))

/-- The chart `ℕ ^ 2 → 𝒪(D)` that sends the generators to `0`. -/
noncomputable def twoBranchesChart (Y : 𝒜) : TwoBranches.{u} →* 𝒪.obj Y := coordChart fun _ ↦ 0

theorem branchStr_comp_branchHom {B : Et X} (z : ULift.{u} Bool → Root b c B) {Y : 𝒜} (f : 𝒪.obj Y →+* 𝒪.obj ((incl X).obj B)) :
    (branchStr b c 𝒪 B).comp (branchHom 𝒪 z) = (f : _ →* _).comp (twoBranchesChart 𝒪 Y) := coordChart_hom_ext fun i ↦ by
  refine (congrArg _ (branchHom_coord 𝒪 z i)).trans ((branchStr_coord b c 𝒪 (z i)).trans ?_)
  exact (map_zero f).symm.trans (congrArg f (coordChart_coord (fun _ : ULift.{u} Bool ↦ (0 : 𝒪.obj Y)) i).symm)

/-- The comparison of the two prelog structures on the étale site of `D`. -/
noncomputable def twoBranchesHom : (const (twoBranchesChart 𝒪 ((incl X).obj D))).logify.monoid ⟶
    res (isEt_ofBase D) ⋙ (branches b c 𝒪).logify.monoid where
  app B := CommMonCat.ofHom (Logification.map (𝒪.map (resIso (isEt_ofBase D) B).inv).hom (branchHom 𝒪 (resRoot y B))
    (branchStr_comp_branchHom 𝒪 (resRoot y B) ((𝒪.map (resIso (isEt_ofBase D) B).inv).hom.comp (𝒪.map (ofBase B)).hom)))
  naturality B C f := CommMonCat.hom_ext (Logification.hom_ext (MonoidHom.ext fun m ↦ by
      refine (congrArg _ (Logification.map_of ..)).trans ((Logification.map_of ..).trans ?_)
      refine .trans ?_ ((congrArg _ (Logification.map_of ..)).trans (Logification.map_of ..)).symm
      refine congrArg _ ((congrArg (branchHom 𝒪 · m) (funext fun i ↦ (resRoot_map y f i).symm)).trans ?_)
      exact (map_branchHom 𝒪 ((res (isEt_ofBase D)).map f) (resRoot y B) m).symm) (MonoidHom.ext fun v ↦ by
      refine (congrArg _ (Logification.map_unit ..)).trans ((Logification.map_unit ..).trans ?_)
      refine .trans ?_ ((congrArg _ (Logification.map_unit ..)).trans (Logification.map_unit ..)).symm
      refine congrArg _ (Units.ext ?_)
      refine (ring_map_comp ((incl _).map f) (resIso (isEt_ofBase D) C).inv v.1).symm.trans (.trans ?_
        (ring_map_comp (resIso (isEt_ofBase D) B).inv ((incl X).map ((res (isEt_ofBase D)).map f)) v.1))
      exact congrArg (fun k ↦ (𝒪.map k).hom v.1) (by rw [res_map, Iso.inv_hom_id_assoc])))

theorem twoBranchesHom_of_mul_unit (B : Et ((incl X).obj D)) (m : TwoBranches.{u}) (v : (𝒪.obj ((incl ((incl X).obj D)).obj B))ˣ) :
    ((twoBranchesHom 𝒪 y).app B).hom
        (of ((const (twoBranchesChart 𝒪 ((incl X).obj D))).str B) m * unit ((const (twoBranchesChart 𝒪 ((incl X).obj D))).str B) v) =
      of (branchStr b c 𝒪 ((res (isEt_ofBase D)).obj B)) (branchHom 𝒪 (resRoot y B) m) *
        unit (branchStr b c 𝒪 ((res (isEt_ofBase D)).obj B)) (Units.map (𝒪.map (resIso (isEt_ofBase D) B).inv).hom.toMonoidHom v) :=
  (map_mul _ _ _).trans (congrArg₂ _ (Logification.map_of ..) (Logification.map_unit ..))

theorem isUnit_resRoot_sub (hy : IsUnit ((y ⟨false⟩).1 - (y ⟨true⟩).1)) (B : Et ((incl X).obj D)) :
    IsUnit ((resRoot y B ⟨false⟩).1 - (resRoot y B ⟨true⟩).1) := by
  have h := hy.map (red.map ((incl X).map (toRes B))).hom
  rwa [map_sub] at h

/-- Two sections with a unit as difference are different on objects with a nonzero ring. -/
theorem injective_of_isUnit_sub {B : Et X} [Nontrivial (red.obj ((incl X).obj B))] {z : ULift.{u} Bool → Root b c B}
    (hz : IsUnit ((z ⟨false⟩).1 - (z ⟨true⟩).1)) : Function.Injective z := by
  have h : z ⟨false⟩ ≠ z ⟨true⟩ := fun e ↦ not_isUnit_zero (sub_self (z ⟨true⟩).1 ▸ e ▸ hz)
  rintro ⟨_ | _⟩ ⟨_ | _⟩ e
  · rfl
  · exact (h e).elim
  · exact (h e.symm).elim
  · rfl

variable [IsEtaleSheaf 𝒪]

/-- The values of the structure sheaf on objects with the zero ring. -/
theorem subsingleton_of_subsingleton_red_obj (B : Et X) [Subsingleton (red.obj ((incl X).obj B))] : Subsingleton (𝒪.obj ((incl X).obj B)) :=
  subsingleton_of_subsingleton_red (isMonoidSheaf_ringMonoid 𝒪) B

/-- Over an object with two roots the prelog structure of the branches is locally the free monoid of rank two. -/
theorem isLocallyBijective_twoBranchesHom (hy : IsUnit ((y ⟨false⟩).1 - (y ⟨true⟩).1)) :
    IsLocallyBijective (covers ((incl X).obj D)) (twoBranchesHom 𝒪 y) where
  exists_map_eq {B s t} e := by
    refine ⟨Unit, inferInstance, _, _, (covers _).isCovering_id B, fun _ ↦ congrArg _ ?_⟩
    let f := 𝒪.map (resIso (isEt_ofBase D) B).inv
    have hf : Function.Bijective f.hom := ConcreteCategory.bijective_of_isIso f
    obtain h | h := subsingleton_or_nontrivial (𝒪.obj ((incl ((incl X).obj D)).obj B))
    · exact (isLogRing_toRing _).eq_of_apply_eq (Subsingleton.elim _ _) (isUnit_of_subsingleton _)
    have h1 : Nontrivial (𝒪.obj ((incl X).obj ((res (isEt_ofBase D)).obj B))) := hf.1.nontrivial
    have h2 : Nontrivial (red.obj ((incl X).obj ((res (isEt_ofBase D)).obj B))) := not_subsingleton_iff_nontrivial.mp fun h ↦
      not_subsingleton _ (subsingleton_of_subsingleton_red_obj 𝒪 ((res (isEt_ofBase D)).obj B))
    obtain ⟨m, u, rfl⟩ := Logification.exists_eq s
    obtain ⟨n, v, rfl⟩ := Logification.exists_eq t
    replace e := (twoBranchesHom_of_mul_unit 𝒪 y B m u).symm.trans (e.trans (twoBranchesHom_of_mul_unit 𝒪 y B n v))
    obtain rfl : m = n := branchHom_injective 𝒪 (injective_of_isUnit_sub (isUnit_resRoot_sub y hy B)) (eq_of_of_mul_unit_eq_coordChart e)
    have : IsCancelMul (Logification (branchStr b c 𝒪 ((res (isEt_ofBase D)).obj B))) :=
      Logification.isCancelMul (M := Multiplicative (Root b c _ →₀ ℕ))
    have h3 := congrArg (Logification.toRing _) (mul_left_cancel e)
    rw [toRing_unit, toRing_unit] at h3
    rw [Units.ext (hf.1 h3)]
  exists_app_eq {B} s := by
    obtain ⟨m, v, rfl⟩ := Logification.exists_eq s
    obtain ⟨ι, _, Z, a, ha, H⟩ := exists_isCovering_branchHom 𝒪 (isUnit_resRoot_sub y hy B) m
    obtain ⟨Z', a', u, ha', hu⟩ := exists_isCovering_res (isEt_ofBase D) ha
    refine ⟨ι, inferInstance, Z', a', ha', fun i ↦ ?_⟩
    obtain ⟨n, hn⟩ := H i
    have h1 : (res (isEt_ofBase D)).map (a' i) = a i ≫ (u i).inv := by rw [← hu i, Category.assoc, (u i).hom_inv_id, Category.comp_id]
    have h2 : ((branches b c 𝒪).monoid.map ((res (isEt_ofBase D)).map (a' i))).hom m = branchHom 𝒪 (resRoot y (Z' i)) n := by
      rw [h1, map_comp_apply, hn, map_branchHom]
      refine congrArg (branchHom 𝒪 · n) (funext fun j ↦ ?_)
      rw [← Root.map_comp, ← h1, resRoot_map]
    let w : (𝒪.obj ((incl X).obj ((res (isEt_ofBase D)).obj (Z' i))))ˣ := Units.map (𝒪.map ((incl X).map ((res (isEt_ofBase D)).map (a' i)))).hom.toMonoidHom v
    refine ⟨of ((const (twoBranchesChart 𝒪 ((incl X).obj D))).str (Z' i)) n * unit ((const (twoBranchesChart 𝒪 ((incl X).obj D))).str (Z' i)) (Units.map (𝒪.map (resIso (isEt_ofBase D) (Z' i)).hom).hom.toMonoidHom w), ?_⟩
    refine (twoBranchesHom_of_mul_unit 𝒪 y (Z' i) n _).trans (Eq.trans ?_ (map_mul _ _ _).symm)
    refine congrArg₂ _ ((congrArg _ h2.symm).trans (Logification.map_of ..).symm) (Eq.trans (congrArg _ (Units.ext ?_)) (Logification.map_unit ..).symm)
    refine (ring_map_comp (resIso (isEt_ofBase D) (Z' i)).hom (resIso (isEt_ofBase D) (Z' i)).inv w.1).symm.trans ?_
    rw [Iso.hom_inv_id, 𝒪.map_id]
    rfl

variable {𝒪} {L : PrelogStructure 𝒪 X} {η : (branches b c 𝒪).logify.monoid ⟶ L.monoid} (hη : IsAssociated η)
include hη

/-- **Over an object with two roots the log structure of the branches has a chart** by the free monoid of rank two. -/
theorem hasIntegralChart_restrict_branches (hy : IsUnit ((y ⟨false⟩).1 - (y ⟨true⟩).1)) :
    (L.restrict (isEt_ofBase D)).HasIntegralChart := by
  let ζ : (const (twoBranchesChart 𝒪 ((incl X).obj D))).logify.monoid ⟶ (L.restrict (isEt_ofBase D)).monoid :=
    twoBranchesHom 𝒪 y ≫ Functor.whiskerLeft (res (isEt_ofBase D)) η
  have h : IsAssociated ζ := {
    isLogStructure := hη.isLogStructure.restrict _
    isLocallyBijective := (isLocallyBijective_twoBranchesHom 𝒪 y hy).comp (hη.isLocallyBijective.res _)
    str_app := fun B x ↦ by
      refine (congrArg (𝒪.map (resIso (isEt_ofBase D) B).hom).hom ((hη.str_app _ _).trans (Logification.toRing_map ..))).trans ?_
      refine (ring_map_comp (resIso (isEt_ofBase D) B).inv (resIso (isEt_ofBase D) B).hom _).symm.trans ?_
      rw [Iso.inv_hom_id, 𝒪.map_id]
      rfl }
  exact ⟨TwoBranches.{u}, inferInstance, inferInstance, _, _, _, _, h.isChart⟩

end Chart

/-! ### There is no chart over the base -/

section NoChart

/-- Different coordinates are different. -/
theorem coord_injective {J : Type u} : Function.Injective (coord (J := J)) := fun i j h ↦ by
  rw [coord_eq, coord_eq] at h
  exact Finsupp.single_left_injective one_ne_zero (Multiplicative.ofAdd.injective h)

/-- The pushout of two nonzero algebras over a field is nonzero. -/
theorem nontrivial_of_isPushout {K R S T : CommRingCat.{u}} (hK : IsField K) [Nontrivial R] [Nontrivial S] {f : K ⟶ R} {g : K ⟶ S}
    {h : R ⟶ T} {i : S ⟶ T} (sq : IsPushout f g h i) : Nontrivial T := by
  let _ := hK.toField
  algebraize [f.hom, g.hom]
  have e := (CommRingCat.isPushout_tensorProduct K R S).isoIsPushout _ _ sq
  exact (ConcreteCategory.bijective_of_isIso e.hom).1.nontrivial

variable {𝒪} (h𝒪 : ∀ B : Et X, Nontrivial (red.obj ((incl X).obj B)) → Nontrivial (𝒪.obj ((incl X).obj B)))
variable {L : PrelogStructure 𝒪 X} {η : (branches b c 𝒪).logify.monoid ⟶ L.monoid} (hη : IsAssociated η)

/-- The section of the log structure that is given by a root. -/
noncomputable def rootSection (η : (branches b c 𝒪).logify.monoid ⟶ L.monoid) {B : Et X} (r : Root b c B) : L.monoid.obj B :=
  (η.app B).hom (of (branchStr b c 𝒪 B) (coord r))

theorem map_rootSection {B C : Et X} (f : B ⟶ C) (r : Root b c B) : (L.monoid.map f).hom (rootSection η r) = rootSection η (r.map f) := by
  refine (app_map_apply η f _).symm.trans (congrArg (η.app C).hom ?_)
  exact (Logification.map_of ..).trans (congrArg _ (branches_map_coord 𝒪 f r))

/-- A cover of an object with a nonzero ring has a member with a nonzero ring. -/
theorem exists_nontrivial {ι : Type} [Finite ι] {B : Et X} [Nontrivial (red.obj ((incl X).obj B))] {C : ι → Et X} {f : ∀ i, B ⟶ C i}
    (hf : (covers X).IsCovering f) : ∃ i, Nontrivial (red.obj ((incl X).obj (C i))) := by
  by_contra! h
  exact bot_ne_top ((isCovering_iff f).mp hf ⊥ fun i ↦ Subsingleton.elim _ _)

include h𝒪 hη

/-- Two roots with a unit as difference do not give the same section up to units. -/
theorem rootSection_mul_ne {B : Et X} [Nontrivial (red.obj ((incl X).obj B))] {r s : Root b c B} (h : IsUnit (r.1 - s.1)) {x y : L.monoid.obj B}
    (hx : IsUnit x) (hy : IsUnit y) : rootSection η r * x ≠ rootSection η s * y := fun e ↦ by
  -- units come from the associated log rings
  have key {x : L.monoid.obj B} (hx : IsUnit x) : ∃ v, (η.app B).hom (unit (branchStr b c 𝒪 B) v) = x := by
    let v := (hx.map (L.str B)).unit
    refine ⟨v, (hη.isLogStructure.isLogRing B).eq_of_apply_eq ?_ ?_⟩
    · exact (hη.str_app B _).trans (toRing_unit v)
    · exact ((hη.str_app B _).trans (toRing_unit v)) ▸ v.isUnit
  obtain ⟨u, rfl⟩ := key hx
  obtain ⟨v, rfl⟩ := key hy
  have e' : (η.app B).hom (of (branchStr b c 𝒪 B) (coord r) * unit (branchStr b c 𝒪 B) u) =
      (η.app B).hom (of (branchStr b c 𝒪 B) (coord s) * unit (branchStr b c 𝒪 B) v) := (map_mul _ _ _).trans (e.trans (map_mul _ _ _).symm)
  obtain ⟨ι, _, C, f, hf, H⟩ := hη.isLocallyBijective.exists_map_eq e'
  obtain ⟨i, hi⟩ := exists_nontrivial hf
  have h1 : Nontrivial (𝒪.obj ((incl X).obj (C i))) := h𝒪 _ hi
  have h2 : of (branchStr b c 𝒪 (C i)) (coord (r.map (f i))) * unit _ (Units.map (𝒪.map ((incl X).map (f i))).hom.toMonoidHom u) =
      of (branchStr b c 𝒪 (C i)) (coord (s.map (f i))) * unit _ (Units.map (𝒪.map ((incl X).map (f i))).hom.toMonoidHom v) := by
    refine Eq.trans ?_ ((H i).trans ?_)
    · refine Eq.trans ?_ (map_mul _ _ _).symm
      exact congrArg₂ _ ((congrArg _ (branches_map_coord 𝒪 (f i) r).symm).trans (Logification.map_of ..).symm) (Logification.map_unit ..).symm
    · refine (map_mul _ _ _).trans ?_
      exact congrArg₂ _ ((Logification.map_of ..).trans (congrArg _ (branches_map_coord 𝒪 (f i) s))) (Logification.map_unit ..)
  have h3 : coord (r.map (f i)) = coord (s.map (f i)) := eq_of_of_mul_unit_eq_coordChart h2
  have h4 : r.map (f i) = s.map (f i) := coord_injective h3
  have h5 := h.map (red.map ((incl X).map (f i))).hom
  rw [map_sub, show (red.map ((incl X).map (f i))).hom r.1 = (red.map ((incl X).map (f i))).hom s.1 from congrArg Subtype.val h4, sub_self] at h5
  exact not_isUnit_zero h5

/-- **The log structure of the branches has no chart** if there is an object `D` whose ring is a field, with a root `r` and an automorphism `σ`
that moves `r`. -/
theorem not_hasIntegralChart_branches [IsEtaleSheaf 𝒪] {D : Et X} (hD : IsField (red.obj ((incl X).obj D))) (r : Root b c D) (σ : D ⟶ D)
    (hσ : IsUnit ((r.map σ).1 - r.1)) : ¬L.HasIntegralChart := by
  rintro ⟨P, _, _, φ, hL, ψ, hψ, hc⟩
  have : Nontrivial (red.obj ((incl X).obj D)) := hD.nontrivial
  obtain ⟨ι, _, C, f, hf, H⟩ := hc.exists_app_eq (rootSection η r)
  obtain ⟨i, hi⟩ := exists_nontrivial hf
  obtain ⟨z, hz⟩ := H i
  obtain ⟨q, u, rfl⟩ := Logification.exists_eq z
  -- the two pullbacks along `D ⟶ C i` and `D ⟶ D ⟶ C i`
  obtain ⟨E, a, a', w, sq⟩ := exists_isPushout_map (f i) (σ ≫ f i)
  have hE : Nontrivial (red.obj ((incl X).obj E)) := nontrivial_of_isPushout hD (isEt_of_isPushout sq (isEt_map (f i))).2
  let ζ := constHom hL ψ hψ
  have h1 : (L.monoid.map (fromSelf (C i))).hom (ψ q) * (ζ.app (C i)).hom (unit _ u) = rootSection η (r.map (f i)) := by
    refine Eq.trans ?_ (hz.trans (map_rootSection (f i) r))
    exact (congrArg (· * _) (constHom_of hL ψ hψ (C i) q).symm).trans (map_mul _ _ _).symm
  have hu : IsUnit ((ζ.app (C i)).hom (unit _ u)) :=
    ((Group.isUnit u).map (unit ((const φ).str (C i)))).map (ζ.app (C i)).hom
  -- both have the same image of `ψ q`
  have h2 (k : C i ⟶ E) : (L.monoid.map (fromSelf E)).hom (ψ q) * (L.monoid.map k).hom ((ζ.app (C i)).hom (unit _ u)) =
      rootSection η (r.map (f i ≫ k)) := by
    refine Eq.trans ?_ ((congrArg (L.monoid.map k).hom h1).trans ((map_rootSection k _).trans (congrArg _ (r.map_comp _ _).symm)))
    refine (congrArg (· * _) ?_).trans (map_mul _ _ _).symm
    exact (congrArg (fun a ↦ (L.monoid.map a).hom (ψ q)) (self_hom_ext _ _)).trans (map_comp_apply L.monoid (fromSelf (C i)) k (ψ q))
  obtain ⟨x, hx⟩ := hu.map (L.monoid.map a).hom
  obtain ⟨y, hy⟩ := hu.map (L.monoid.map a').hom
  have h3 := h2 a
  have h4 := h2 a'
  rw [w, Category.assoc, r.map_comp σ, ← hx] at h3
  rw [← hy] at h4
  have h5 : IsUnit (((r.map σ).map (f i ≫ a')).1 - (r.map (f i ≫ a')).1) := by
    have h := hσ.map (red.map ((incl X).map (f i ≫ a'))).hom
    rwa [map_sub] at h
  refine rootSection_mul_ne h𝒪 hη h5 y.isUnit x.isUnit ?_
  rw [← h3, ← h4, mul_right_comm]

end NoChart

end Root

/-! ### The example -/

variable {b c : red.obj X} {𝒪 : 𝒜 ⥤ CommRingCat.{u}}

/-- A nonzero object over a point is an étale cover of it. -/
theorem isCovering_fromSelf_of_isField (hX : IsField (red.obj X)) {D : Et X} [Nontrivial (red.obj ((incl X).obj D))] :
    (covers X).IsCovering fun _ : Unit ↦ fromSelf D :=
  isCovering_fromSelf (fun J hJ ↦ by
    have h1 : J ≠ ⊥ := by
      rintro rfl
      exact bot_ne_top (Ideal.map_bot.symm.trans (hJ ()))
    obtain ⟨z, hz, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    obtain ⟨w, hw⟩ := hX.mul_inv_cancel h0
    exact Ideal.eq_top_of_isUnit_mem _ hz (.of_mul_eq_one w hw)) (fun _ ↦ Iso.refl _) fun _ ↦ Category.comp_id (ofBase D)

/-- **The log structure of the branches is locally charted** if there is an object with two roots. -/
theorem isLocallyCharted_branches [IsEtaleSheaf 𝒪] (hX : IsField (red.obj X)) {L : PrelogStructure 𝒪 X}
    {η : (branches b c 𝒪).logify.monoid ⟶ L.monoid} (hη : IsAssociated η) {D : Et X} [Nontrivial (red.obj ((incl X).obj D))]
    (y : ULift.{u} Bool → Root b c D) (hy : IsUnit ((y ⟨false⟩).1 - (y ⟨true⟩).1)) : L.IsLocallyCharted :=
  ⟨Unit, inferInstance, fun _ ↦ D, isCovering_fromSelf_of_isField hX, fun _ ↦ hasIntegralChart_restrict_branches y hη hy⟩

/-- **A locally charted log structure without a chart.** The object `X` is a point, that is, `red X` is a field, `K` is an étale extension with an
automorphism `τ`, and `x` is an element with `τ x ≠ x` that satisfies a polynomial of degree two over `red X` with roots `x` and `τ x`. -/
theorem exists_isLocallyCharted_not_hasIntegralChart [IsEtaleSheaf 𝒪]
    (h𝒪 : ∀ B : Et X, Nontrivial (red.obj ((incl X).obj B)) → Nontrivial (𝒪.obj ((incl X).obj B))) (hX : IsField (red.obj X))
    {K : CommRingCat.{u}} (hK : IsField K) (a : red.obj X ⟶ K) (ha : a.hom.Etale) (τ : K ⟶ K) (hτ : a ≫ τ = a) (x : K) (hx : τ.hom x ≠ x)
    (hb : a.hom b = -(x + τ.hom x)) (hc : a.hom c = x * τ.hom x) : ∃ L : PrelogStructure 𝒪 X, L.IsLocallyCharted ∧ ¬L.HasIntegralChart := by
  obtain ⟨Y, f, hf, e, he⟩ := exists_isEt X a ha
  obtain ⟨D, e', he'⟩ := exists_over f hf
  let ε : red.obj ((incl X).obj D) ≅ K := red.mapIso e' ≪≫ e
  have hε : red.map (ofBase D) ≫ ε.hom = a := by
    rw [← he, ← he', red.map_comp, Category.assoc]
    rfl
  have hε' : red.map (ofBase D) = a ≫ ε.inv := by rw [← hε, Category.assoc, ε.hom_inv_id, Category.comp_id]
  have hD : IsField (red.obj ((incl X).obj D)) :=
    (RingEquiv.ofBijective ε.hom.hom (ConcreteCategory.bijective_of_isIso ε.hom)).toMulEquiv.isField hK
  have := hD.nontrivial
  obtain ⟨σ₀, ⟨h1, h2⟩, -⟩ := existsUnique_lift (isEt_ofBase D) (ofBase D) (ε.hom ≫ τ ≫ ε.inv) (by
    rw [reassoc_of% hε, reassoc_of% hτ, hε'])
  let σ : D ⟶ D := homMk σ₀ h1
  have hσ (z : K) : (red.map ((incl X).map σ)).hom (ε.inv.hom z) = ε.inv.hom (τ.hom z) := by
    have h3 : ε.inv ≫ red.map ((incl X).map σ) = τ ≫ ε.inv := by rw [map_homMk, h2, ε.inv_hom_id_assoc]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom h3) z
  let r : Root b c D := ⟨ε.inv.hom x, by
    rw [hε']
    change ε.inv.hom x ^ 2 + ε.inv.hom (a.hom b) * ε.inv.hom x + ε.inv.hom (a.hom c) = 0
    rw [← map_pow, ← map_mul, ← map_add, ← map_add, hb, hc, ← map_zero ε.inv.hom]
    exact congrArg _ (by ring)⟩
  have hr : (r.map σ).1 = ε.inv.hom (τ.hom x) := hσ x
  have hu : IsUnit ((r.map σ).1 - r.1) := by
    rw [hr]
    change IsUnit (ε.inv.hom (τ.hom x) - ε.inv.hom x)
    rw [← map_sub]
    let _ := hK.toField
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx)).map ε.inv.hom
  obtain ⟨L, η, hη⟩ := exists_isAssociated (branches b c 𝒪)
  exact ⟨L, isLocallyCharted_branches hX hη (fun i ↦ if i.down then r else r.map σ) hu, not_hasIntegralChart_branches h𝒪 hη hD r σ hu⟩

end EtaleGeometry

namespace SpfCat

open EtaleGeometry (PrelogStructure)

variable {p : ℕ} [Fact p.Prime]

/-- The structure sheaf is nonzero where its reduction is nonzero. -/
theorem nontrivial_structureRing (X : SpfCat.{u} p) (h : Nontrivial ((red p).obj X)) : Nontrivial ((structureRing p).obj X) :=
  (mkRed X).domain_nontrivial

instance isAdicComplete_zmod : IsAdicComplete (Ideal.span {(p : ZMod p)}) (ZMod p) := by
  rw [CharP.cast_eq_zero, Ideal.span_singleton_eq_bot.mpr rfl]
  infer_instance

variable (p) in
/-- **Test 1 of `proofs.md`, 9.13**: over `Spf 𝔽_p` there is a locally charted log structure without a chart. -/
theorem exists_isLocallyCharted_not_hasIntegralChart_zmod :
    ∃ L : PrelogStructure (structureRing.{0} p) (ring (.of (ZMod p))), L.IsLocallyCharted ∧ ¬L.HasIntegralChart := by
  let k := ZMod p
  let K := GaloisField p 2
  have hp : Ideal.span {(p : k)} = ⊥ := by rw [CharP.cast_eq_zero, Ideal.span_singleton_eq_bot]
  let e : ((red.{0} p).obj (ring (.of k))) ≃+* k := RingEquiv.trans (Ideal.quotEquivOfEq hp) (RingEquiv.quotientBot k)
  have hcard : Nat.card Gal(K/k) = 2 := (IsGalois.card_aut_eq_finrank k K).trans (GaloisField.finrank p two_ne_zero)
  have := Nat.finite_of_card_ne_zero (hcard ▸ two_ne_zero)
  obtain ⟨τ, hτ, H⟩ : ∃ τ : Gal(K/k), τ ≠ 1 ∧ ∀ f, f = 1 ∨ f = τ := by
    obtain ⟨x, y, hxy, h⟩ := Nat.card_eq_two_iff.mp hcard
    have H (f : Gal(K/k)) : f = x ∨ f = y := by simpa using h.ge (Set.mem_univ f)
    obtain h1 | h1 := H 1
    · exact ⟨y, fun h ↦ hxy (h1 ▸ h ▸ rfl), fun f ↦ h1 ▸ H f⟩
    · exact ⟨x, fun h ↦ hxy (h.trans h1), fun f ↦ h1 ▸ (H f).symm⟩
  have hττ : τ * τ = 1 := (H _).resolve_right fun h ↦ hτ (mul_eq_left.mp h)
  obtain ⟨x, hx⟩ : ∃ x, τ x ≠ x := by
    by_contra! h
    exact hτ (AlgEquiv.ext h)
  have hx' : τ (τ x) = x := DFunLike.congr_fun hττ x
  have h2 (z : K) (hz : τ z = z) : ∃ b : k, algebraMap k K b = z := (IsGalois.mem_range_algebraMap_iff_fixed z).mpr fun f ↦ by
    obtain rfl | rfl := H f
    · rfl
    · exact hz
  obtain ⟨b, hb⟩ := h2 (-(x + τ x)) (by rw [map_neg, map_add, hx', add_comm])
  obtain ⟨c, hc⟩ := h2 (x * τ x) (by rw [map_mul, hx', mul_comm])
  have : Algebra.FormallyEtale k K := .of_isSeparable k K
  have : Algebra.Etale k K := { finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  have hK : (algebraMap k K).Etale := RingHom.etale_algebraMap.mpr this
  refine EtaleGeometry.exists_isLocallyCharted_not_hasIntegralChart (b := e.symm b) (c := e.symm c) (K := .of K) (fun B ↦ nontrivial_structureRing _)
    (e.toMulEquiv.isField (Field.toIsField k)) (Field.toIsField K) (CommRingCat.ofHom ((algebraMap k K).comp e.toRingHom)) ?_
    (CommRingCat.ofHom τ) ?_ x hx ?_ ?_
  · exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective e.bijective) hK
  · ext z
    exact τ.commutes _
  · exact (congrArg (algebraMap k K) (e.apply_symm_apply b)).trans hb
  · exact (congrArg (algebraMap k K) (e.apply_symm_apply c)).trans hc

end SpfCat

end TauCeti
