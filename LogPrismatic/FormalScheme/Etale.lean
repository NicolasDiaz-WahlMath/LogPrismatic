/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.SpecialFibreSheaf
public import LogPrismatic.FormalScheme.PAdic
public import LogPrismatic.Prismatic.Etale.Points
import TauCeti.AlgebraicGeometry.FormalScheme.SchemeOverSpf.Basic

/-!
# The étale points of a `p`-adic formal scheme

Let `X` be a `p`-adic formal scheme. This file constructs the special fibre of its functor of points, in the sense of
`LogPrismatic.Etale.SpecialFibre`, and proves that the functor is étale locally given by étale points (`proofs.md`, 11.11). So `X` has an étale site, whose
objects are the étale points.

## Main definitions

* `SpfCat.redι T`: the map `Spec (𝒪(T) / p) → Spf 𝒪(T)`.
* `FormalScheme.specialFibreOnSpf p X`: the special fibre of the functor of points.
* `FormalScheme.etalePoints p X`: the étale points.
* `FormalScheme.etaleSheafEquiv`: sheaves on their site are sheaves on the small étale site of the special fibre.

## Main results

* `FormalScheme.isEtalePoint_of_isOpenImmersion`: open immersions `Spf R → X` are étale points.
* `FormalScheme.isCovered`: the étale points cover the special fibre.
* `FormalScheme.isLocallyEtale`: every point factors through an étale point, étale locally.

## Tau Ceti

Roadmap PrismaticCohomology, §1.0.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace TauCeti

open EtaleGeometry

variable {p : ℕ} [Fact p.Prime]

attribute [local instance] CompleteRing.topology

namespace SpfCat

theorem natCast_red_eq_zero (T : SpfCat.{u} p) : (p : (red p).obj T) = 0 := by
  rw [← map_natCast (mkRed T) p, ← RingHom.mem_ker, ker_mkRed]
  exact Ideal.mem_span_singleton_self _

/-- The quotient map `𝒪(T) → 𝒪(T) / p`. -/
def toRed : ∀ T : SpfCat.{u} p, ((completeRing p).obj T).ring →+* (red p).obj T
  | ring R => mkRed (ring R)
  | quot X => mkRed (quot X)

theorem toRed_surjective : ∀ T : SpfCat.{u} p, Function.Surjective (toRed T)
  | ring R => mkRed_surjective (ring R)
  | quot X => mkRed_surjective (quot X)

theorem ker_toRed : ∀ T : SpfCat.{u} p, RingHom.ker (toRed T) = Ideal.span {(p : ((completeRing p).obj T).ring)}
  | ring R => ker_mkRed (ring R)
  | quot X => ker_mkRed (quot X)

theorem toRed_map : ∀ {T T' : SpfCat.{u} p} (f : T ⟶ T') (x : ((completeRing p).obj T).ring),
    toRed T' (CompleteRing.ringHom ((completeRing p).map f) x) = ((red p).map f).hom (toRed T x)
  | ring _, ring _, f, x => mkRed_map f x
  | ring _, quot _, f, x => mkRed_map f x
  | quot _, quot _, f, x => mkRed_map f x
  | quot _, ring _, f, _ => f.elim

/-- The isomorphism from the quotient of `𝒪(T)` by `p`. -/
def quotToRed (T : SpfCat.{u} p) : CommRingCat.of (((completeRing p).obj T).ring ⧸ Ideal.span {(p : ((completeRing p).obj T).ring)}) ⟶ (red p).obj T :=
  CommRingCat.ofHom (Ideal.Quotient.lift _ (toRed T) fun _ hx ↦ RingHom.mem_ker.mp ((ker_toRed T).ge hx))

theorem mk_quotToRed (T : SpfCat.{u} p) : CommRingCat.ofHom (Ideal.Quotient.mk _) ≫ quotToRed T = CommRingCat.ofHom (toRed T) := rfl

instance (T : SpfCat.{u} p) : IsIso (quotToRed T) := (ConcreteCategory.isIso_iff_bijective _).mpr
  ⟨RingHom.lift_injective_of_ker_le_ideal _ _ (ker_toRed T).le, Ideal.Quotient.lift_surjective_of_surjective _ _ (toRed_surjective T)⟩

/-- **The inclusion of the special fibre** `Spec (𝒪(T) / p) → Spf 𝒪(T)`. -/
noncomputable def redι (T : SpfCat.{u} p) : FormalScheme.ofScheme.obj (Spec ((red p).obj T)) ⟶ ((completeRing p).obj T).spf :=
  FormalScheme.ofScheme.map (Spec.map (quotToRed T)) ≫ FormalScheme.specQuotientι (CompleteRing.isAdic _)

theorem toSpec_redι (T : SpfCat.{u} p) : FormalScheme.toSpec (redι T) = Spec.map (CommRingCat.ofHom (toRed T)) := by
  unfold redι
  rw [FormalScheme.toSpec_ofScheme_map_comp, FormalScheme.toSpec_specQuotientι, ← Spec.map_comp, mk_quotToRed]

omit [Fact p.Prime] in
theorem toSpec_comp_spfMap {W : Scheme.{u}} {R S : CompleteRing.{u} p} (f : FormalScheme.ofScheme.obj W ⟶ S.spf) (g : R ⟶ S) :
    FormalScheme.toSpec (f ≫ CompleteRing.spfMap g) = FormalScheme.toSpec f ≫ Spec.map (CommRingCat.ofHom (CompleteRing.ringHom g)) := by
  refine ext_of_isAffine ((cancel_epi (Scheme.ΓSpecIso (.of R.ring)).inv).mp ?_)
  rw [FormalScheme.ΓSpecIso_inv_toSpec_appTop, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, FormalScheme.ΓSpecIso_inv_toSpec_appTop]
  exact CommRingCat.hom_ext (FormalScheme.sectionsHom_comp_ofSpfMap f _ (CompleteRing.continuous_hom _))

theorem redι_map {T T' : SpfCat.{u} p} (f : T ⟶ T') :
    redι T' ≫ CompleteRing.spfMap ((completeRing p).map f) = FormalScheme.ofScheme.map (Spec.map ((red p).map f)) ≫ redι T := by
  refine FormalScheme.toSpec_injective ?_
  rw [toSpec_comp_spfMap, toSpec_redι, FormalScheme.toSpec_ofScheme_map_comp, toSpec_redι, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (toRed_map f)))

theorem redι_surjective (T : SpfCat.{u} p) : Function.Surjective (redι T).hom.base := by
  have h3 : Function.Surjective (Spec.map (quotToRed T)) := (Spec.map (quotToRed T)).homeomorph.surjective
  have h4 : Function.Surjective (FormalScheme.specQuotientι (CompleteRing.isAdic ((completeRing p).obj T))).hom.base := by
    rw [show (FormalScheme.specQuotientι (CompleteRing.isAdic ((completeRing p).obj T))).hom = _ from
      FormalScheme.forgetToLocallyRingedSpace_map_specQuotientι _]
    exact (FormalScheme.Spf.fromSpecQuotient_isHomeomorph _).surjective
  exact h4.comp h3

instance (T : SpfCat.{u} p) : Mono (redι T) := by
  unfold redι
  infer_instance

/-- Maps to `Spf 𝒪(T)` from schemes on which `p = 0` factor through the special fibre. -/
theorem exists_comp_redι_eq {T : SpfCat.{u} p} {W : Scheme.{u}} (hW : FormalScheme.NatCastEqZero p (FormalScheme.ofScheme.obj W))
    (f : FormalScheme.ofScheme.obj W ⟶ ((completeRing p).obj T).spf) :
    ∃ g : W ⟶ Spec ((red p).obj T), FormalScheme.ofScheme.map g ≫ redι T = f := by
  obtain ⟨g, hg⟩ := (FormalScheme.exists_ofScheme_map_comp_specQuotientι_eq_iff (CompleteRing.isAdic _) f).mpr
    ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ((map_natCast _ p).trans (hW _))))
  refine ⟨g ≫ inv (Spec.map (quotToRed T)), ?_⟩
  unfold redι
  rw [← Category.assoc, ← Functor.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id, hg]

theorem completeRing_map_homOfRing {R : CompleteRing.{u} p} : ∀ {T : SpfCat.{u} p} (f : R ⟶ (completeRing p).obj T),
    (completeRing p).map (homOfRing f) = f
  | ring _, _ => rfl
  | quot _, _ => rfl

theorem homOfRing_completeRing_map {R : CompleteRing.{u} p} : ∀ {T : SpfCat.{u} p} (f : ring R ⟶ T), homOfRing ((completeRing p).map f) = f
  | ring _, _ => rfl
  | quot _, _ => rfl

end SpfCat

namespace FormalScheme

open SpfCat

variable {X : FormalScheme.{u}} [IsPAdic p X]

/-- The reduction of a point. -/
noncomputable def redPoint {T : SpfCat.{u} p} (t : ((completeRing p).obj T).spf ⟶ X) : Spec ((red p).obj T) ⟶ specialFibre p X :=
  (existsUnique_specialFibre_lift (natCastEqZero_spec (natCast_red_eq_zero T)) (redι T ≫ t)).choose

theorem redPoint_comp {T : SpfCat.{u} p} (t : ((completeRing p).obj T).spf ⟶ X) :
    ofScheme.map (redPoint t) ≫ specialFibreι p X = redι T ≫ t :=
  (existsUnique_specialFibre_lift (natCastEqZero_spec (natCast_red_eq_zero T)) (redι T ≫ t)).choose_spec.1

omit [Fact p.Prime] in
theorem specialFibre_hom_ext {W : Scheme.{u}} {f g : W ⟶ specialFibre p X}
    (h : ofScheme.map f ≫ specialFibreι p X = ofScheme.map g ≫ specialFibreι p X) : f = g :=
  ofScheme.map_injective ((cancel_mono _).mp h)

theorem comp_redPoint_eq {W T : SpfCat.{u} p} {t : ((completeRing p).obj T).spf ⟶ X} {t' : ((completeRing p).obj W).spf ⟶ X}
    {g : Spec ((red p).obj W) ⟶ Spec ((red p).obj T)} (h : ofScheme.map g ≫ redι T ≫ t = redι W ≫ t') : g ≫ redPoint t = redPoint t' :=
  specialFibre_hom_ext (by rw [Functor.map_comp, Category.assoc, redPoint_comp, h, redPoint_comp])

theorem redPoint_map {T T' : SpfCat.{u} p} (f : T ⟶ T') (t : ((completeRing p).obj T).spf ⟶ X) :
    redPoint (CompleteRing.spfMap ((completeRing p).map f) ≫ t) = Spec.map ((red p).map f) ≫ redPoint t := specialFibre_hom_ext (by
  rw [redPoint_comp, Functor.map_comp, Category.assoc, redPoint_comp, ← Category.assoc, redι_map, Category.assoc])

variable (p X) in
/-- **The special fibre of the functor of points** of a `p`-adic formal scheme. -/
noncomputable def specialFibreOnSpf : SpecialFibre (X.points p).onSpf where
  scheme := specialFibre p X
  pt {T} t := redPoint (T := T) t
  pt_map f t := redPoint_map f t

/-- The reduction of an open immersion `Spf R → X` is an open immersion. -/
theorem isOpenImmersion_redPoint {T : SpfCat.{u} p} (j : ((completeRing p).obj T).spf ⟶ X)
    [hj : LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map j)] :
    IsOpenImmersion (redPoint j) := by
  let ι := specialFibreι p X
  let U : (specialFibre p X).Opens := ⟨ι.hom.base ⁻¹' Set.range j.hom.base, hj.base_open.isOpen_range.preimage ι.hom.base.hom.continuous⟩
  have hb (y : Spec ((red p).obj T)) : ι.hom.base (redPoint j y) = j.hom.base ((redι T).hom.base y) :=
    congrArg (fun k : ofScheme.obj (Spec ((red p).obj T)) ⟶ X ↦ k.hom.base y) (redPoint_comp j)
  obtain ⟨l, hl⟩ := exists_lift j (ofScheme.map U.ι ≫ ι) (by
    rintro _ ⟨y, rfl⟩
    exact y.2)
  obtain ⟨m, hm⟩ := exists_comp_redι_eq (natCastEqZero_specialFibre.of_hom (ofScheme.map U.ι)) l
  have h1 : m ≫ redPoint j = U.ι := specialFibre_hom_ext (by
    rw [Functor.map_comp, Category.assoc, redPoint_comp, ← Category.assoc, hm]
    exact hl)
  let k : Spec ((red p).obj T) ⟶ U := IsOpenImmersion.lift U.ι (redPoint j) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact ⟨_, (hb y).symm⟩)
  have hk : k ≫ U.ι = redPoint j := IsOpenImmersion.lift_fac _ _ _
  have h2 : m ≫ k = 𝟙 _ := (cancel_mono U.ι).mp (by rw [Category.assoc, hk, h1, Category.id_comp])
  have h3 : k ≫ m = 𝟙 _ := ofScheme.map_injective ((cancel_mono (redι T)).mp (eq_of_comp_eq j (by
    have h3 : (ofScheme.map (k ≫ m) ≫ redι T) ≫ j = ofScheme.map k ≫ l ≫ j := by
      rw [← hm, Functor.map_comp]
      simp only [Category.assoc]
    rw [h3, hl, ← Category.assoc, ← Functor.map_comp, hk, redPoint_comp, CategoryTheory.Functor.map_id, Category.id_comp])))
  have : IsIso k := ⟨m, h3, h2⟩
  rw [← hk]
  infer_instance

/-- If the reduction of a point factors through an open immersion, then so does the point. -/
theorem exists_lift_of_redPoint {S T : SpfCat.{u} p} (j : ((completeRing p).obj S).spf ⟶ X)
    [LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map j)] {t : ((completeRing p).obj T).spf ⟶ X} {g₀ : (red p).obj S ⟶ (red p).obj T}
    (h : Spec.map g₀ ≫ redPoint j = redPoint t) : ∃ l : ((completeRing p).obj T).spf ⟶ ((completeRing p).obj S).spf, l ≫ j = t :=
  exists_lift j t (by
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := redι_surjective T y
    have h2 : redι T ≫ t = ofScheme.map (Spec.map g₀) ≫ redι S ≫ j := by
      rw [← redPoint_comp, ← redPoint_comp, ← h, Functor.map_comp, Category.assoc]
    exact ⟨_, (congrArg (fun k : ofScheme.obj (Spec ((red p).obj T)) ⟶ X ↦ k.hom.base z) h2).symm⟩)

/-- **Open immersions are étale points** (`proofs.md`, 11.11). -/
theorem isEtalePoint_of_isOpenImmersion {R : CompleteRing.{u} p} (j : R.spf ⟶ X)
    [hj : LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map j)] : (specialFibreOnSpf p X).IsEtalePoint (S := ring R) j := by
  have h1 : IsOpenImmersion (redPoint (T := ring R) j) := @isOpenImmersion_redPoint _ _ _ _ (ring R) j hj
  refine ⟨show Etale (redPoint (T := ring R) j) from inferInstance, fun {T} t g₀ h ↦ ?_⟩
  obtain ⟨l, hl⟩ : ∃ l : ((completeRing p).obj T).spf ⟶ R.spf, l ≫ j = t := @exists_lift_of_redPoint _ _ _ _ (ring R) T j hj t g₀ h
  obtain ⟨g, hg⟩ : ∃ g : R ⟶ (completeRing p).obj T, CompleteRing.spfMap g = l := by
    obtain ⟨g, hg⟩ := (bijective_ofPoint_spf R ((completeRing p).obj T)).2 l
    exact ⟨g, (Category.comp_id (CompleteRing.spfMap g)).symm.trans hg⟩
  have h3 : (X.points p).onSpf.map (homOfRing g) j = t := by
    refine (congrArg (fun k : R ⟶ (completeRing p).obj T ↦ CompleteRing.spfMap k ≫ j) (completeRing_map_homOfRing g)).trans ?_
    exact (congrArg (· ≫ j) hg).trans hl
  refine ⟨homOfRing g, ⟨?_, h3⟩, fun k ⟨_, hk⟩ ↦ ?_⟩
  · refine Spec.map_injective ((cancel_mono (redPoint (T := ring R) j)).mp (.trans ?_ h.symm))
    exact ((specialFibreOnSpf p X).pt_map (homOfRing g) _).symm.trans (congrArg (specialFibreOnSpf p X).pt h3)
  · rw [← homOfRing_completeRing_map k]
    refine congrArg _ ((bijective_ofPoint_spf R ((completeRing p).obj T)).1 ?_)
    refine (Category.comp_id (CompleteRing.spfMap _)).trans (.trans (eq_of_comp_eq j ?_) (Category.comp_id (CompleteRing.spfMap _)).symm)
    exact Eq.trans hk (hl.symm.trans (congrArg (· ≫ j) hg.symm))

variable (p X) in
/-- **The étale points cover the special fibre** of a `p`-adic formal scheme (`proofs.md`, 11.11). -/
theorem isCovered : (specialFibreOnSpf p X).IsCovered := fun y ↦ by
  choose R j hj hx using IsPAdic.exists_spf (p := p) (X := X)
  let x := (specialFibreι p X).hom.base y
  obtain ⟨z, hz⟩ := hx x
  obtain ⟨w, rfl⟩ := redι_surjective (ring (R x)) z
  refine ⟨ring (R x), j x, @isEtalePoint_of_isOpenImmersion _ _ _ _ (R x) (j x) (hj x), w,
    (isHomeomorph_specialFibreι (p := p) (X := X)).injective (.trans ?_ hz)⟩
  exact congrArg (fun k : ofScheme.obj (Spec ((red p).obj (ring (R _)))) ⟶ X ↦ k.hom.base w) (redPoint_comp (T := ring (R _)) (j _))

variable (p X) in
/-- **A `p`-adic formal scheme is étale locally given by étale points** (`proofs.md`, 11.11). -/
theorem isLocallyEtale : (specialFibreOnSpf p X).IsLocallyEtale := (isCovered p X).isLocallyEtale

/-- The objects `Spf (A / I)` for bounded prisms `(A, I)` are not étale points, because they have no maps to the objects `Spf R`. So the étale points are
maps `Spf R → X` for complete rings `R`. -/
theorem exists_eq_ring_of_isEtalePoint : ∀ {S : SpfCat.{u} p} {s : (X.points p).onSpf.obj S}, (specialFibreOnSpf p X).IsEtalePoint s → ∃ R, S = ring R
  | ring R, _, _ => ⟨R, rfl⟩
  | quot A, s, hs => by
    let T := ring ((completeRing p).obj (quot A))
    obtain ⟨g, hg⟩ := exists_comp_redι_eq (T := quot A) (natCastEqZero_spec (natCast_red_eq_zero T)) (redι T)
    have h : g ≫ redPoint (T := quot A) s = redPoint (T := T) s := comp_redPoint_eq (W := T) (T := quot A)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (s : ((completeRing p).obj (quot A)).spf ⟶ X)) hg))
    obtain ⟨k, -, -⟩ := hs.existsUnique (T := T) s (Spec.preimage g) ((congrArg (· ≫ redPoint (T := quot A) s) (Spec.map_preimage g)).trans h)
    exact k.elim

variable (p X) in
/-- **The étale points** of a `p`-adic formal scheme. Their site `(etalePoints p X).Site` is the étale site of `X`, with the affine formal schemes `Spf S`
as objects. -/
noncomputable abbrev etalePoints : EtalePoints (X.points p).onSpf := SpecialFibre.etalePoints (isLocallyEtale p X)

/-- The image of the reduction of a point is the image of the point. -/
theorem range_redPoint {T : SpfCat.{u} p} (t : ((completeRing p).obj T).spf ⟶ X) :
    Set.range (redPoint t) = (specialFibreι p X).hom.base ⁻¹' Set.range t.hom.base := by
  have h (y : Spec ((red p).obj T)) : (specialFibreι p X).hom.base (redPoint t y) = t.hom.base ((redι T).hom.base y) :=
    congrArg (fun k : ofScheme.obj (Spec ((red p).obj T)) ⟶ X ↦ k.hom.base y) (redPoint_comp t)
  refine Set.Subset.antisymm ?_ fun x ⟨z, hz⟩ ↦ ?_
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, (h y).symm⟩
  · obtain ⟨y, rfl⟩ := redι_surjective T z
    exact ⟨y, (isHomeomorph_specialFibreι (p := p) (X := X)).injective ((h y).trans hz)⟩

variable (p X) in
/-- **Étale points** `v : Spf R → X` for complete rings `R`. -/
def IsEtalePoint {R : CompleteRing.{u} p} (v : R.spf ⟶ X) : Prop := (specialFibreOnSpf p X).IsEtalePoint (S := ring R) v

/-- **Sheaves on the étale site of `X` are the sheaves on the small étale site of the scheme `X₁`**, its special fibre (`proofs.md`, 11.11 (b), (c)). -/
noncomputable def etaleSheafEquiv (A : Type*) [Category* A] [HasLimitsOfSize.{u, u} A] :
    Sheaf (etalePoints p X).covers.topology A ≌ Sheaf (specialFibre p X).smallEtaleTopology A :=
  SpecialFibre.sheafEquiv (isLocallyEtale p X) (isCovered p X) A

end FormalScheme

end TauCeti
