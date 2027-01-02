/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.Functor
public import TauCeti.AlgebraicGeometry.FormalScheme.Basic
public import TauCeti.AlgebraicGeometry.FormalScheme.Restrict
import TauCeti.AlgebraicGeometry.FormalScheme.GlueMorphisms
import TauCeti.AlgebraicGeometry.FormalScheme.Spf.HomEquiv

/-!
# The functor of points of a formal scheme

A formal scheme `X` gives the functor `T ↦ Hom(Spf T, X)` on `p`-complete rings, where `Spf T` has the `p`-adic topology. It is additive, and open
covers of `X` give étale locally surjective families of functors (`proofs.md`, 11.10). So the constructions for functors on complete rings apply to
formal schemes. This file mentions neither prisms nor log structures.

Nothing here needs that `X` is a `p`-adic formal scheme. But the functor only sees maps from `p`-adic formal schemes to `X`.

## Main definitions

* `CompleteRing.spf T`: the formal spectrum of a `p`-complete ring for the `p`-adic topology, and `CompleteRing.spfMap f`.
* `FormalScheme.points p X`: the functor of points, and `FormalScheme.pointsMap p g` for a map `g` of formal schemes.

## Main results

* `FormalScheme.bijective_ofPoint_spf`: the points of `Spf R` are the maps of rings out of `R`.
* The instance `FormalFunctor.IsAdditive (X.points p)`.
* `FormalScheme.isEtaleLocallySurjective_of_iSup_eq_top`: open covers are étale locally surjective.
* `FormalScheme.isDisjointUnion_of_disjoint`: a formal scheme that is covered by disjoint open subsets is their disjoint union.
* `FormalScheme.bijective_pointsInf`, `FormalScheme.bijective_pointsInf₃`: the points of an intersection are those of the fibre product.

## Tau Ceti

Roadmap PrismaticCohomology, §1.0. The file uses the formal schemes of Tau Ceti.
-/

@[expose] public section

universe u w

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace TauCeti

variable {p : ℕ}

namespace CompleteRing

/-- The `p`-adic topology. It is an instance only in the files on formal schemes. -/
abbrev topology (T : CompleteRing.{u} p) : TopologicalSpace T.ring := (Ideal.span {(p : T.ring)}).adicTopology

attribute [local instance] topology

theorem isAdic (T : CompleteRing.{u} p) : IsAdic (Ideal.span {(p : T.ring)}) := rfl

instance (T : CompleteRing.{u} p) : IsTopologicalRing T.ring := (Ideal.span {(p : T.ring)}).adic_basis.toRing_subgroups_basis.toRingFilterBasis.isTopologicalRing

instance (T : CompleteRing.{u} p) : IsAdicRing T.ring := ⟨⟨_, Submodule.fg_span_singleton _, T.isAdic, T.isAdicComplete⟩⟩

/-- A ring map from a `p`-complete ring to an adic ring is continuous if `p` is topologically nilpotent in the target. -/
theorem continuous_of_natCast_mem_radical {T : CompleteRing.{u} p} {B : Type*} [CommRing B] [TopologicalSpace B] {J : Ideal B} (hJ : IsAdic J)
    (h : (p : B) ∈ J.radical) (f : T.ring →+* B) : Continuous f :=
  T.isAdic.continuous_of_map_le_radical hJ (Submodule.fg_span_singleton _) <| by
    rw [map_span_natCast]
    exact (Ideal.span_singleton_le_iff_mem _).mpr h

/-- All ring maps between `p`-complete rings are continuous. -/
theorem continuous_hom {T S : CompleteRing.{u} p} (f : T.ring →+* S.ring) : Continuous f :=
  continuous_of_natCast_mem_radical S.isAdic (Ideal.le_radical (Ideal.mem_span_singleton_self _)) f

/-- **The formal spectrum** of a `p`-complete ring, for the `p`-adic topology. -/
noncomputable abbrev spf (T : CompleteRing.{u} p) : FormalScheme.{u} := FormalScheme.ofSpf T.ring

/-- A map of complete rings as a ring map. -/
abbrev ringHom {T S : CompleteRing.{u} p} (f : T ⟶ S) : T.ring →+* S.ring := ((toRing p).map f).hom

/-- The map of formal spectra for a map of `p`-complete rings. -/
noncomputable def spfMap {T S : CompleteRing.{u} p} (f : T ⟶ S) : S.spf ⟶ T.spf :=
  FormalScheme.ofSpfMap (ringHom f) (continuous_hom _)

theorem spfMap_hom {T S : CompleteRing.{u} p} (f : T ⟶ S) : (spfMap f).hom = FormalScheme.Spf.map (ringHom f) (continuous_hom _) :=
  FormalScheme.forgetToLocallyRingedSpace_map_ofSpfMap _ _

theorem spfMap_id (T : CompleteRing.{u} p) : spfMap (𝟙 T) = 𝟙 T.spf := FormalScheme.ofSpfMap_id

theorem spfMap_comp {T S R : CompleteRing.{u} p} (f : T ⟶ S) (g : S ⟶ R) : spfMap (f ≫ g) = spfMap g ≫ spfMap f :=
  FormalScheme.ofSpfMap_comp (ringHom g) (continuous_hom _) (ringHom f) (continuous_hom _)

/-- The prime ideal of a point of the formal spectrum. -/
def prime {T : CompleteRing.{u} p} (q : T.spf) : PrimeSpectrum T.ring := Subtype.val (p := (· ∈ FormalScheme.Spf.carrier T.ring)) q

/-- On points, `spfMap f` is the preimage of prime ideals. -/
theorem mem_prime_spfMap_iff {T S : CompleteRing.{u} p} (f : T ⟶ S) (q : S.spf) (x : T.ring) :
    x ∈ (prime ((spfMap f).hom.base q)).asIdeal ↔ ringHom f x ∈ (prime q).asIdeal := by
  have h := FormalScheme.ofSpfMap_base_apply (ringHom f) (continuous_hom _) q
  have h1 := FormalScheme.Spf.coe_comap_apply (ringHom f) (continuous_hom _) q
  have h2 : prime ((spfMap f).hom.base q) = PrimeSpectrum.comap (ringHom f) (prime q) := (congrArg Subtype.val h).trans h1
  rw [h2]
  rfl

end CompleteRing

attribute [local instance] CompleteRing.topology

namespace FormalScheme

/-! ### Open immersions -/

section OpenImmersion

variable {W Y Z : FormalScheme.{u}} (j : W ⟶ Z) [hj : LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map j)]

/-- Maps to a formal scheme with image in an open subset factor through it. -/
theorem exists_lift (g : Y ⟶ Z) (h : Set.range g.hom.base ⊆ Set.range j.hom.base) : ∃ l : Y ⟶ W, l ≫ j = g :=
  ⟨forgetToLocallyRingedSpace.preimage (LocallyRingedSpace.IsOpenImmersion.lift (forgetToLocallyRingedSpace.map j) (forgetToLocallyRingedSpace.map g) h),
    forgetToLocallyRingedSpace.map_injective (by
      rw [Functor.map_comp, Functor.map_preimage]
      exact LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _)⟩

include hj in
theorem eq_of_comp_eq {a b : Y ⟶ W} (h : a ≫ j = b ≫ j) : a = b := by
  have : Mono (forgetToLocallyRingedSpace.map j) := inferInstance
  have h1 := congrArg forgetToLocallyRingedSpace.map h
  rw [Functor.map_comp, Functor.map_comp] at h1
  exact forgetToLocallyRingedSpace.map_injective ((cancel_mono _).mp h1)

end OpenImmersion

theorem base_comp_apply {W Y Z : FormalScheme.{u}} (f : W ⟶ Y) (g : Y ⟶ Z) (x : W) : (f ≫ g).hom.base x = g.hom.base (f.hom.base x) := rfl

/-- **Gluing maps on disjoint open pieces.** -/
theorem existsUnique_of_disjoint {Z X : FormalScheme.{u}} {ι : Type w} {W : ι → FormalScheme.{u}} (j : ∀ i, W i ⟶ Z)
    [∀ i, LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map (j i))] (hc : ∀ z : Z, ∃ i, z ∈ Set.range (j i).hom.base)
    (hd : ∀ i i', i ≠ i' → Disjoint (Set.range (j i).hom.base) (Set.range (j i').hom.base)) (t : ∀ i, W i ⟶ X) :
    ∃! g : Z ⟶ X, ∀ i, j i ≫ g = t i := by
  let U (i : ι) : Opens Z := ⟨Set.range (j i).hom.base,
    (‹∀ i, LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map (j i))› i).base_open.isOpen_range⟩
  have hU : ⨆ i, U i = ⊤ := Opens.ext (Set.eq_univ_of_forall fun z ↦ by
    obtain ⟨i, hi⟩ := hc z
    exact Opens.mem_iSup.mpr ⟨i, hi⟩)
  have hr (i : ι) : Set.range (Z.ofRestrict (U i)).hom.base = Set.range (j i).hom.base := range_ofRestrict Z (U i)
  choose k hk using fun i ↦ exists_lift (j i) (Z.ofRestrict (U i)) (hr i).le
  choose k' hk' using fun i ↦ exists_lift (Z.ofRestrict (U i)) (j i) (hr i).ge
  have hkk (i : ι) : k' i ≫ k i = 𝟙 _ := eq_of_comp_eq (j i) (by rw [Category.assoc, hk, hk', Category.id_comp])
  have hf (i i' : ι) : Z.restrictHomOfLE (inf_le_left : U i ⊓ U i' ≤ U i) ≫ k i ≫ t i = Z.restrictHomOfLE inf_le_right ≫ k i' ≫ t i' := by
    obtain rfl | h := eq_or_ne i i'
    · rfl
    · have h1 : IsEmpty (Z.restrict (U i ⊓ U i')) := ⟨fun z ↦ Set.disjoint_left.mp (hd i i' h) z.2.1 z.2.2⟩
      exact hom_ext_of_ofRestrict (fun i : PEmpty.{1} ↦ i.elim) (Opens.ext (Set.eq_univ_of_forall fun z ↦ h1.elim z).symm.symm) fun i ↦ i.elim
  refine ⟨glueMorphisms U hU (fun i ↦ k i ≫ t i) hf, fun i ↦ ?_, fun g hg ↦ hom_ext_of_ofRestrict U hU fun i ↦ ?_⟩
  · rw [← hk' i, Category.assoc, ofRestrict_glueMorphisms, ← Category.assoc, hkk, Category.id_comp]
  · rw [ofRestrict_glueMorphisms, ← hk i, Category.assoc, hg]

/-! ### The functor of points -/

variable (p) in
/-- **The functor of points** `T ↦ Hom(Spf T, X)` on `p`-complete rings (`proofs.md`, 11.10). -/
noncomputable def points (X : FormalScheme.{u}) : FormalFunctor.{u} p where
  obj T := T.spf ⟶ X
  map f := TypeCat.ofHom fun t ↦ CompleteRing.spfMap f ≫ t
  map_id T := ConcreteCategory.hom_ext _ _ fun t ↦ by
    change CompleteRing.spfMap (𝟙 T) ≫ t = t
    rw [CompleteRing.spfMap_id, Category.id_comp]
  map_comp f g := ConcreteCategory.hom_ext _ _ fun t ↦ by
    change CompleteRing.spfMap (f ≫ g) ≫ t = CompleteRing.spfMap g ≫ CompleteRing.spfMap f ≫ t
    rw [CompleteRing.spfMap_comp, Category.assoc]

variable (p) in
/-- The map on points for a map of formal schemes. -/
noncomputable def pointsMap {X Y : FormalScheme.{u}} (g : X ⟶ Y) : X.points p ⟶ Y.points p where
  app _ := TypeCat.ofHom fun t ↦ t ≫ g
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun t ↦ Category.assoc (CompleteRing.spfMap f) t g

theorem pointsMap_app_apply {X Y : FormalScheme.{u}} (g : X ⟶ Y) {T : CompleteRing.{u} p} (t : T.spf ⟶ X) :
    (pointsMap p g).app T (show (X.points p).obj T from t) = t ≫ g := rfl

/-! ### Additivity -/

/-- An element of an adic ring is a unit if it is in no open prime ideal. -/
theorem isUnit_of_forall_notMem {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] {b : B}
    (h : ∀ q : Spf.carrier B, b ∉ (q : PrimeSpectrum B).asIdeal) : IsUnit b := by
  by_contra hb
  obtain ⟨m, hm, hbm⟩ := exists_max_ideal_of_mem_nonunits hb
  exact h (Spf.pointOfIsMaximal m) (by rwa [Spf.pointOfIsMaximal_asIdeal])

/-- **Direct factors give open immersions.** Let `f : T ⟶ S` be surjective with kernel generated by `1 - e` for an idempotent `e`. Then
`Spf S → Spf T` is the open immersion with image `D(e)`. -/
theorem isOpenImmersion_spfMap {T S : CompleteRing.{u} p} {f : T ⟶ S} (hf : Function.Surjective (CompleteRing.ringHom f)) {e : T.ring}
    (he : CompleteRing.ringHom f e = 1) (hker : ∀ x, CompleteRing.ringHom f x = 0 → x * e = 0) :
    LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map (CompleteRing.spfMap f)) ∧
      Set.range (CompleteRing.spfMap f).hom.base = {q | e ∉ (CompleteRing.prime q).asIdeal} := by
  let C := AdicRing.CompletedAway T.ring e
  let u : T.ring →+* S.ring := CompleteRing.ringHom f
  let ι : Spf C ⟶ Spf T.ring := Spf.basicOpenι e
  let σ : T.ring →+* C := Spf.sectionsHom ι
  have hσ : Continuous σ := Spf.continuous_sectionsHom ι
  have hσ' : Spf.map σ hσ = ι := Spf.map_sectionsHom ι
  have hr : Set.range ι.base = {q | e ∉ (CompleteRing.prime q).asIdeal} :=
    (Spf.range_basicOpenι e).trans (Set.ext fun q ↦ Spf.mem_basicOpen (A := T.ring))
  let m : Spf S.ring ⟶ Spf T.ring := Spf.map u (CompleteRing.continuous_hom _)
  have hm0 : (CompleteRing.spfMap f).hom = m := CompleteRing.spfMap_hom f
  -- `Spf S → Spf T` factors through `D(e)`
  have hm : Set.range m.base ⊆ Set.range ι.base := by
    rw [hr]
    rintro _ ⟨q, rfl⟩ hq
    rw [← hm0] at hq
    have h1 := (CompleteRing.mem_prime_spfMap_iff f q e).mp hq
    rw [he] at h1
    exact (CompleteRing.prime q).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  let l : Spf S.ring ⟶ Spf C := LocallyRingedSpace.IsOpenImmersion.lift ι m hm
  have hl : l ≫ ι = m := LocallyRingedSpace.IsOpenImmersion.lift_fac ι m hm
  -- the element `e` is `1` on `D(e)`, so the map to the sections on `D(e)` factors through `S`
  have h1 : σ e = 1 := by
    have h2 : IsUnit (σ e) := isUnit_of_forall_notMem fun q hq ↦ by
      have h3 : ι.base q ∈ {q | e ∉ (CompleteRing.prime q).asIdeal} := hr ▸ Set.mem_range_self q
      refine h3 ?_
      have h4 : ι.base q = Spf.comap σ hσ q := by rw [← hσ', Spf.map_base]; exact TopCat.ofHom_apply (Spf.comap σ hσ) q
      have h5 : CompleteRing.prime (ι.base q) = PrimeSpectrum.comap σ (q : PrimeSpectrum C) :=
        (congrArg Subtype.val h4).trans (Spf.coe_comap_apply σ hσ q)
      rw [h5]
      exact hq
    have h3 : e * e = e := by
      have h4 := hker (e - 1) (by rw [map_sub, he, map_one, sub_self])
      rwa [sub_mul, one_mul, sub_eq_zero] at h4
    exact h2.mul_eq_left.mp (by rw [← map_mul, h3])
  let h : S.ring →+* C := RingHom.liftOfSurjective u hf ⟨σ, fun x hx ↦ by
    have h2 := congrArg σ (hker x hx)
    rwa [map_mul, h1, mul_one, map_zero] at h2⟩
  have hh : h.comp u = σ := RingHom.liftOfRightInverse_comp _ _ _ _
  have hh' : Continuous h := by
    obtain ⟨-, hJ, -⟩ := IsAdicRing.ideal_spec C
    refine CompleteRing.continuous_of_natCast_mem_radical hJ ?_ h
    have h2 := T.isAdic.map_le_radical_of_continuous hJ hσ
    rw [CompleteRing.map_span_natCast] at h2
    exact h2 (Ideal.mem_span_singleton_self _)
  let g : C →+* S.ring := Spf.sectionsHom l
  have hg : g.comp σ = u := by rw [← Spf.sectionsHom_comp, hl, Spf.sectionsHom_map]
  have hgh : g.comp h = RingHom.id _ := (RingHom.cancel_right hf).mp (by rw [RingHom.comp_assoc, hh, hg, RingHom.id_comp])
  have h2 : l ≫ Spf.map h hh' = 𝟙 _ := Spf.sectionsHom_injective (by
    rw [Spf.sectionsHom_comp, Spf.sectionsHom_map, ← Spf.map_id, Spf.sectionsHom_map]
    exact hgh)
  have h3 : Spf.map h hh' ≫ l = 𝟙 _ := (cancel_mono ι).mp (by
    rw [Category.assoc, hl, Category.id_comp, ← Spf.map_comp, ← hσ']
    congr 1)
  have hl' : IsIso l := ⟨_, h2, h3⟩
  have h4 : LocallyRingedSpace.IsOpenImmersion m := by rw [← hl]; infer_instance
  rw [forgetToLocallyRingedSpace_map, hm0]
  refine ⟨h4, hm.trans hr.le |>.antisymm ?_⟩
  rw [← hr]
  rintro _ ⟨q, rfl⟩
  refine ⟨(Spf.map h hh').base q, ?_⟩
  have h5 : Spf.map h hh' ≫ m = ι := by rw [← hl, ← Category.assoc, h3, Category.id_comp]
  exact congrArg (fun k : Spf C ⟶ Spf T.ring ↦ k.base q) h5

/-- **The functor of points is additive** (`proofs.md`, 11.10 (a)). -/
instance (X : FormalScheme.{u}) : FormalFunctor.IsAdditive (X.points p) where
  bijective {ι _ T S} f hf := by
    classical
    choose e he using fun i ↦ hf.2 (Pi.single i 1)
    have he₁ (i : ι) : CompleteRing.ringHom (f i) (e i) = 1 := (congrFun (he i) i).trans (Pi.single_eq_same _ _)
    have he₀ {i j : ι} (h : j ≠ i) : CompleteRing.ringHom (f j) (e i) = 0 := (congrFun (he i) j).trans (Pi.single_eq_of_ne h _)
    have hs (i : ι) : Function.Surjective (CompleteRing.ringHom (f i)) := fun y ↦ by
      obtain ⟨x, hx⟩ := hf.2 (Pi.single i y)
      exact ⟨x, (congrFun hx i).trans (Pi.single_eq_same _ _)⟩
    have hk (i : ι) (x : T.ring) (hx : CompleteRing.ringHom (f i) x = 0) : x * e i = 0 := hf.1 (funext fun j ↦ by
      refine (map_mul (CompleteRing.ringHom (f j)) _ _).trans (.trans ?_ (map_zero (CompleteRing.ringHom (f j))).symm)
      obtain rfl | h := eq_or_ne j i
      · rw [hx, zero_mul]
      · rw [he₀ h, mul_zero])
    have hi (i : ι) := (isOpenImmersion_spfMap (hs i) (he₁ i) (hk i)).1
    have hr (i : ι) := (isOpenImmersion_spfMap (hs i) (he₁ i) (hk i)).2
    have key := existsUnique_of_disjoint (Z := T.spf) (X := X) (fun i ↦ CompleteRing.spfMap (f i)) (fun q ↦ ?_) (fun i j hij ↦ ?_)
    · refine ⟨fun a b hab ↦ (key fun i ↦ CompleteRing.spfMap (f i) ≫ b).unique (fun i ↦ congrFun hab i) fun _ ↦ rfl, fun t ↦ ?_⟩
      obtain ⟨g, hg, -⟩ := key t
      exact ⟨g, funext hg⟩
    · by_contra! h
      have := Fintype.ofFinite ι
      have h1 : ∑ i, e i = 1 := hf.1 (funext fun j ↦ by
        refine (map_sum (CompleteRing.ringHom (f j)) _ _).trans (.trans ?_ (map_one (CompleteRing.ringHom (f j))).symm)
        rw [Finset.sum_eq_single j (fun i _ h ↦ he₀ h.symm) (by simp), he₁])
      refine (CompleteRing.prime q).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (h1 ▸ sum_mem fun i _ ↦ ?_))
      by_contra h2
      exact h i ((hr i).ge h2)
    · rw [hr, hr, Set.disjoint_left]
      intro q h1 h2
      have h3 : e i * e j = 0 := by
        have h4 := hk j (e i) (he₀ hij.symm)
        exact h4
      exact ((CompleteRing.prime q).isPrime.mem_or_mem (h3 ▸ zero_mem _)).elim h1 h2

/-! ### The affine case -/

/-- **The points of `Spf R`** are the maps of rings out of `R` (`proofs.md`, 11.10). -/
theorem bijective_ofPoint_spf (R T : CompleteRing.{u} p) :
    Function.Bijective ((FormalFunctor.ofPoint (X := points p R.spf) (T := R) (𝟙 R.spf)).app T) := by
  have h (f : R ⟶ T) : ((FormalFunctor.ofPoint (X := points p R.spf) (T := R) (𝟙 R.spf)).app T f : T.spf ⟶ R.spf) = CompleteRing.spfMap f :=
    Category.comp_id (CompleteRing.spfMap f)
  refine ⟨fun f g hfg ↦ ?_, fun t ↦ ?_⟩
  · rw [h, h] at hfg
    have h1 : Spf.map (CompleteRing.ringHom f) (CompleteRing.continuous_hom _) = Spf.map (CompleteRing.ringHom g) (CompleteRing.continuous_hom _)  := by
      rw [← CompleteRing.spfMap_hom, ← CompleteRing.spfMap_hom, hfg]
    have h2 := congrArg Spf.sectionsHom h1
    rw [Spf.sectionsHom_map, Spf.sectionsHom_map] at h2
    exact CommRingCat.hom_ext h2
  · let t' : T.spf ⟶ R.spf := t
    let φ : R.ring →+* T.ring := Spf.sectionsHom t'.hom
    refine ⟨(CommRingCat.ofHom φ : R.ring ⟶ T.ring), (h _).trans ?_⟩
    exact InducedCategory.hom_ext ((CompleteRing.spfMap_hom _).trans (Spf.map_sectionsHom t'.hom))

/-! ### Open covers -/

/-- The localizations at elements that generate the unit ideal are a covering, in terms of ideals. -/
private theorem eq_top_of_localization {A : Type u} [CommRing A] {ι : Type} {x : ι → A} (hx : Ideal.span (Set.range x) = ⊤) {B : ι → Type u}
    [∀ i, CommRing (B i)] (g : ∀ i, A →+* B i) (e : ∀ i, B i ≃+* Localization.Away (x i)) (he : ∀ i a, e i (g i a) = algebraMap _ _ a) (J : Ideal A)
    (hJ : ∀ i, J.map (g i) = ⊤) : J = ⊤ := by
  by_contra h
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J h
  obtain ⟨i, hi⟩ : ∃ i, x i ∉ m := by
    by_contra! h1
    exact hm.ne_top (top_le_iff.mp (hx ▸ Ideal.span_le.mpr (Set.range_subset_iff.mpr h1)))
  have h2 := (IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (x i)) (Localization.Away (x i)) m hm.isPrime
    ((Ideal.disjoint_powers_iff_notMem _ hm.isPrime.isRadical).mpr hi)).ne_top
  have h3 : (e i : B i →+* _).comp (g i) = algebraMap A (Localization.Away (x i)) := RingHom.ext (he i)
  refine h2 (top_le_iff.mp (.trans ?_ (Ideal.map_mono hJm)))
  rw [← h3, ← Ideal.map_map, hJ i, Ideal.map_top]

/-- **Étale coverings that refine an open cover** of `Spf T`. The members are completed localizations of `T`. -/
theorem exists_isEtaleCovering (T : CompleteRing.{u} p) {κ : Type w} (U : κ → Opens T.spf) (hU : ⨆ i, U i = ⊤) :
    ∃ (ι : Type) (_ : Finite ι) (S : ι → CompleteRing.{u} p) (f : ∀ j, T ⟶ S j), CompleteRing.IsEtaleCovering f ∧
      ∀ j, ∃ i, Set.range (CompleteRing.spfMap (f j)).hom.base ⊆ (U i : Set T.spf) := by
  let s : Set T.ring := {x | ∃ i, ∀ q : T.spf, x ∉ (CompleteRing.prime q).asIdeal → q ∈ U i}
  have hs (q : T.spf) : ∃ x ∈ s, x ∉ (CompleteRing.prime q).asIdeal := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU ▸ Opens.mem_top q)
    obtain ⟨_, ⟨x, rfl⟩, h1, h2⟩ := (Opens.isBasis_iff_nbhd.mp (Spf.isBasis_basicOpen (A := T.ring))) hi
    exact ⟨x, ⟨i, fun q hq ↦ h2 (Spf.mem_basicOpen.mpr hq)⟩, Spf.mem_basicOpen.mp h1⟩
  have hs' : Ideal.span s = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨x, hx, hx'⟩ := hs (Spf.pointOfIsMaximal m)
    exact hx' ((Spf.pointOfIsMaximal_asIdeal m).ge (hsm (Ideal.subset_span hx)))
  obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).mp hs'
  let x (j : Fin t.card) : T.ring := (t.equivFin.symm j).1
  have hx (j : Fin t.card) : x j ∈ s := hts (t.equivFin.symm j).2
  let π : T.ring →+* T.ring ⧸ Ideal.span {(p : T.ring)} := Ideal.Quotient.mk _
  choose S f hf e he using fun j ↦ CompleteRing.exists_isEtale T (Localization.Away (π (x j)))
  refine ⟨Fin t.card, inferInstance, S, f, ⟨hf, fun J hJ ↦ ?_⟩, fun j ↦ ?_⟩
  · refine eq_top_of_localization (x := fun j ↦ π (x j)) ?_ (fun j ↦ ((CompleteRing.reductionRing p).map (f j)).hom) e (fun j ↦ ?_) J hJ
    · have h1 : Set.range x = t := by
        rw [show x = Subtype.val ∘ t.equivFin.symm from rfl, t.equivFin.symm.surjective.range_comp]
        exact Subtype.range_coe
      rw [show (fun j ↦ π (x j)) = π ∘ x from rfl, Set.range_comp, h1, ← Ideal.map_span, ht, Ideal.map_top]
    · exact Ideal.Quotient.mk_surjective.forall.mpr (he j)
  · obtain ⟨i, hi⟩ := hx j
    refine ⟨i, ?_⟩
    rintro _ ⟨q, rfl⟩
    refine hi _ fun h ↦ ?_
    have h1 := (CompleteRing.mem_prime_spfMap_iff (f j) q (x j)).mp h
    have h2 : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : (S j).ring)}) (CompleteRing.ringHom (f j) (x j))) := by
      refine (MulEquiv.isUnit_map (e j)).mp ?_
      exact (congrArg IsUnit (he j (x j))).mpr (IsLocalization.Away.algebraMap_isUnit _)
    have h3 : Ideal.span {(p : (S j).ring)} ≤ (CompleteRing.prime q).asIdeal := (Spf.mem_carrier_iff_le (S j).isAdic).mp q.2
    have h4 := (h2.map (Ideal.Quotient.factor h3))
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr h1] at h4
    have := (CompleteRing.prime q).isPrime
    exact not_isUnit_zero h4

variable {X : FormalScheme.{u}} {κ : Type w} (U : κ → Opens X)

/-- **Open covers are étale locally surjective** (`proofs.md`, 11.10 (b)). The cover may be infinite. -/
theorem isEtaleLocallySurjective_of_iSup_eq_top (hU : ⨆ i, U i = ⊤) :
    FormalFunctor.IsEtaleLocallySurjective fun i ↦ pointsMap p (X.ofRestrict (U i)) := fun T t ↦ by
  let t' : T.spf ⟶ X := t
  let V (i : κ) : Opens T.spf := (Opens.map t'.hom.base).obj (U i)
  have hV : ⨆ i, V i = ⊤ := Opens.ext (Set.eq_univ_of_forall fun q ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU ▸ Opens.mem_top (t'.hom.base q))
    exact Opens.mem_iSup.mpr ⟨i, hi⟩)
  obtain ⟨ι, hι, S, f, hf, h⟩ := exists_isEtaleCovering T V hV
  refine ⟨ι, hι, S, f, hf, fun j ↦ ?_⟩
  obtain ⟨i, hi⟩ := h j
  obtain ⟨l, hl⟩ := exists_lift (X.ofRestrict (U i)) (CompleteRing.spfMap (f j) ≫ t') (by
    refine .trans ?_ (range_ofRestrict X (U i)).ge
    rintro _ ⟨q, rfl⟩
    exact hi ⟨q, rfl⟩)
  exact ⟨i, l, hl⟩

/-- **Disjoint unions** (`proofs.md`, 11.10 (a)): a formal scheme with an open cover by disjoint subsets is their disjoint union. -/
theorem isDisjointUnion_of_disjoint (hU : ⨆ i, U i = ⊤) (hd : Pairwise fun i j ↦ Disjoint (U i) (U j)) :
    FormalFunctor.IsDisjointUnion fun i ↦ pointsMap p (X.ofRestrict (U i)) where
  isEtaleLocallySurjective := isEtaleLocallySurjective_of_iSup_eq_top U hU
  eq {T} hT {i j} x y h := by
    let x' : T.spf ⟶ X.restrict (U i) := x
    let y' : T.spf ⟶ X.restrict (U j) := y
    have h' : x' ≫ X.ofRestrict (U i) = y' ≫ X.ofRestrict (U j) := h
    obtain rfl : i = j := by
      by_contra hij
      obtain ⟨m, hm⟩ := Ideal.exists_maximal T.ring
      let q : T.spf := Spf.pointOfIsMaximal m
      have h1 : (X.ofRestrict (U i)).hom.base (x'.hom.base q) ∈ (U i : Set X) := (range_ofRestrict X (U i)).le ⟨_, rfl⟩
      have h2 : (X.ofRestrict (U j)).hom.base (y'.hom.base q) ∈ (U j : Set X) := (range_ofRestrict X (U j)).le ⟨_, rfl⟩
      have h3 : (X.ofRestrict (U i)).hom.base (x'.hom.base q) = (X.ofRestrict (U j)).hom.base (y'.hom.base q) :=
        congrArg (fun k : T.spf ⟶ X ↦ k.hom.base q) h'
      exact Set.disjoint_left.mp (Opens.coe_disjoint.mpr (hd hij)) h1 (h3 ▸ h2)
    obtain rfl : x = y := eq_of_comp_eq (X.ofRestrict (U i)) h'
    rfl

variable {U}

theorem comp_restrictHomOfLE_ofRestrict {V W : Opens X} (h : V ≤ W) {Y : FormalScheme.{u}} (t : Y ⟶ X.restrict V) :
    (t ≫ X.restrictHomOfLE h) ≫ X.ofRestrict W = t ≫ X.ofRestrict V := by
  rw [Category.assoc, restrictHomOfLE_ofRestrict]

variable (p) in
/-- The map from the points of an intersection of open subsets to the fibre product. -/
noncomputable def pointsInf (U V : Opens X) :
    (X.restrict (U ⊓ V)).points p ⟶ FormalFunctor.fiberProd (pointsMap p (X.ofRestrict U)) (pointsMap p (X.ofRestrict V)) where
  app _ := TypeCat.ofHom fun t ↦ ⟨(t ≫ X.restrictHomOfLE inf_le_left, t ≫ X.restrictHomOfLE inf_le_right),
    (comp_restrictHomOfLE_ofRestrict _ t).trans (comp_restrictHomOfLE_ofRestrict _ t).symm⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext (Prod.ext (Category.assoc (CompleteRing.spfMap f) t _)
    (Category.assoc (CompleteRing.spfMap f) t _))

variable (p) in
/-- The map from the points of an intersection of three open subsets to the fibre product. -/
noncomputable def pointsInf₃ (U V W : Opens X) : (X.restrict (U ⊓ V ⊓ W)).points p ⟶
    FormalFunctor.fiberProd (FormalFunctor.fiberFst (pointsMap p (X.ofRestrict U)) (pointsMap p (X.ofRestrict V)) ≫ pointsMap p (X.ofRestrict U))
      (pointsMap p (X.ofRestrict W)) where
  app _ := TypeCat.ofHom fun t ↦ ⟨(⟨(t ≫ X.restrictHomOfLE (inf_le_left.trans inf_le_left), t ≫ X.restrictHomOfLE (inf_le_left.trans inf_le_right)),
    (comp_restrictHomOfLE_ofRestrict _ t).trans (comp_restrictHomOfLE_ofRestrict _ t).symm⟩, t ≫ X.restrictHomOfLE inf_le_right),
    (comp_restrictHomOfLE_ofRestrict _ t).trans (comp_restrictHomOfLE_ofRestrict _ t).symm⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (Category.assoc (CompleteRing.spfMap f) t _)
    (Category.assoc (CompleteRing.spfMap f) t _))) (Category.assoc (CompleteRing.spfMap f) t _))

/-- Maps to an open subset are determined by their composition with the inclusion into a larger one. -/
private theorem eq_of_comp_restrictHomOfLE_eq {V W : Opens X} (h : V ≤ W) {Y : FormalScheme.{u}} {s t : Y ⟶ X.restrict V}
    (hst : s ≫ X.restrictHomOfLE h = t ≫ X.restrictHomOfLE h) : s = t :=
  eq_of_comp_eq (X.ofRestrict V) ((comp_restrictHomOfLE_ofRestrict h s).symm.trans
    ((congrArg (· ≫ X.ofRestrict W) hst).trans (comp_restrictHomOfLE_ofRestrict h t)))

private theorem range_comp_ofRestrict_subset {U : Opens X} {Y : FormalScheme.{u}} {x : Y ⟶ X.restrict U} {g : Y ⟶ X} (h : x ≫ X.ofRestrict U = g) :
    Set.range g.hom.base ⊆ (U : Set X) := by
  subst h
  rintro _ ⟨q, rfl⟩
  exact (range_ofRestrict X U).le ⟨x.hom.base q, rfl⟩

private theorem comp_restrictHomOfLE_eq {V W : Opens X} (h : V ≤ W) {Y : FormalScheme.{u}} {l : Y ⟶ X.restrict V} {x : Y ⟶ X.restrict W} {g : Y ⟶ X}
    (hl : l ≫ X.ofRestrict V = g) (hx : x ≫ X.ofRestrict W = g) : l ≫ X.restrictHomOfLE h = x :=
  eq_of_comp_eq (X.ofRestrict W) ((comp_restrictHomOfLE_ofRestrict h l).trans (hl.trans hx.symm))

/-- **The fibre product of two open subsets is their intersection** (`proofs.md`, 11.10 (c)). -/
theorem bijective_pointsInf (U V : Opens X) (T : CompleteRing.{u} p) : Function.Bijective ((pointsInf p U V).app T) := by
  refine ⟨fun s t h ↦ eq_of_comp_restrictHomOfLE_eq (Y := T.spf) inf_le_left (congrArg (fun z ↦ z.1.1) h), fun ⟨⟨x, y⟩, h⟩ ↦ ?_⟩
  let g : T.spf ⟶ X := (x : T.spf ⟶ X.restrict U) ≫ X.ofRestrict U
  have hx : (x : T.spf ⟶ X.restrict U) ≫ X.ofRestrict U = g := rfl
  have hy : (y : T.spf ⟶ X.restrict V) ≫ X.ofRestrict V = g := h.symm
  obtain ⟨l, hl⟩ := exists_lift (X.ofRestrict (U ⊓ V)) g
    ((Set.subset_inter (range_comp_ofRestrict_subset hx) (range_comp_ofRestrict_subset hy)).trans (range_ofRestrict X (U ⊓ V)).ge)
  exact ⟨l, Subtype.ext (Prod.ext (comp_restrictHomOfLE_eq _ hl hx) (comp_restrictHomOfLE_eq _ hl hy))⟩

/-- The same for three open subsets. -/
theorem bijective_pointsInf₃ (U V W : Opens X) (T : CompleteRing.{u} p) : Function.Bijective ((pointsInf₃ p U V W).app T) := by
  refine ⟨fun s t h ↦ eq_of_comp_restrictHomOfLE_eq (Y := T.spf) inf_le_right (congrArg (fun z ↦ z.1.2) h), fun ⟨⟨⟨⟨x, y⟩, h⟩, z⟩, h'⟩ ↦ ?_⟩
  let g : T.spf ⟶ X := (x : T.spf ⟶ X.restrict U) ≫ X.ofRestrict U
  have hx : (x : T.spf ⟶ X.restrict U) ≫ X.ofRestrict U = g := rfl
  have hy : (y : T.spf ⟶ X.restrict V) ≫ X.ofRestrict V = g := h.symm
  have hz : (z : T.spf ⟶ X.restrict W) ≫ X.ofRestrict W = g := h'.symm
  obtain ⟨l, hl⟩ := exists_lift (X.ofRestrict (U ⊓ V ⊓ W)) g
    ((Set.subset_inter (Set.subset_inter (range_comp_ofRestrict_subset hx) (range_comp_ofRestrict_subset hy)) (range_comp_ofRestrict_subset hz)).trans
      (range_ofRestrict X (U ⊓ V ⊓ W)).ge)
  exact ⟨l, Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (comp_restrictHomOfLE_eq _ hl hx) (comp_restrictHomOfLE_eq _ hl hy)))
    (comp_restrictHomOfLE_eq _ hl hz))⟩

end FormalScheme

end TauCeti
