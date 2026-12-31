/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Etale.StructureSheaf
public import LogPrismatic.Prismatic.UnitTorsor
public import LogPrismatic.Log.Reduction

/-!
# Restriction of a log structure to `A / I`

Let `L` be an integral log structure on the étale site of a bounded prism `(A, I)`, for the structure sheaf `𝒪(B) = B`. We show that
`B ↦ L(B) / (1 + I B)` is a log structure for the sheaf `B ↦ B / I B` (`proofs.md`, 8.6). In particular it is a sheaf, although no
associated sheaf is taken. The reason is that the group `1 + I` has no torsors for covers of bounded prisms (`proofs.md`, 8.3). So the
sections of the restriction lift to `L`, and the lifts of a section are a torsor under `1 + I B`.

## Main definitions

* `EtaleGeometry.PrelogStructure.reduction`: the prelog structure `B ↦ L(B) / (1 + I B)`.

## Main results

* `EtaleGeometry.PrelogStructure.IsLogStructure.reduction`: it is a log structure, if `L` is an integral one.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.5 and §8.20.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037, 3.8.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat

open EtalePrism (toPrism isFlat_map)

variable {p : ℕ} [Fact p.Prime]

namespace EtaleGeometry

variable {X X' : BoundedPrismCat.{u} p} {g : X ⟶ X'}

namespace PrelogStructure

/-- The structure map of a prelog structure for `𝒪(B) = B`. -/
def ringStr (L : PrelogStructure (ring p) X) (B : EtalePrism X) : L.monoid.obj B →* ((toPrism X).obj B).obj := L.str B

theorem ringStr_map (L : PrelogStructure (ring p) X) {B C : EtalePrism X} (f : B ⟶ C) (x : L.monoid.obj B) :
    L.ringStr C ((L.monoid.map f).hom x) = (toHom ((toPrism X).map f)).toRingHom (L.ringStr B x) := L.str_map f x

theorem IsLogStructure.isLogRing_ringStr {L : PrelogStructure (ring p) X} (hL : L.IsLogStructure) (B : EtalePrism X) :
    IsLogRing (L.ringStr B) := hL.isLogRing B

/-- The images of global sections under a homomorphism over the structure sheaves. -/
theorem IsOver.ringStr_sections {L : PrelogStructure (ring p) X} {L' : PrelogStructure (ring p) X'} {h : HomOver g L.monoid L'.monoid}
    (hh : IsOver g h) (x : L.monoid.obj (self X)) :
    L'.ringStr (self X') (h.sections x) = (toHom g).toRingHom (L.ringStr (self X) x) :=
  (hh (B := self X) (B' := self X') _ (ofBase_selfMap g) x).trans (congrArg (fun k : X ⟶ X' ↦ (toHom k).toRingHom _) (selfMap_eq g))

theorem ideal_le_comap {Y Z : BoundedPrismCat.{u} p} (f : Y ⟶ Z) : Y.prism.ideal ≤ Z.prism.ideal.comap (toHom f).toRingHom :=
  Ideal.map_le_iff_le_comap.mp (toHom f).map_ideal_le

/-- **The restriction of a log structure to `A / I`** (`proofs.md`, 8.6): the monoids are `L(B) / (1 + I B)`. -/
noncomputable def reduction (L : PrelogStructure (ring p) X) : PrelogStructure (quotientRing p) X where
  monoid := {
    obj B := .of (Reduction ((toPrism X).obj B).prism.ideal (L.ringStr B))
    map f := CommMonCat.ofHom (Reduction.map _ (ideal_le_comap ((toPrism X).map f)) (L.monoid.map f).hom (L.ringStr_map f))
    map_id B := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := Reduction.mk_surjective _ _ x
      exact congrArg (Reduction.mk _ _) (map_id_apply L.monoid B x))
    map_comp f f' := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := Reduction.mk_surjective _ _ x
      exact congrArg (Reduction.mk _ _) (map_comp_apply L.monoid f f' x)) }
  str B := Reduction.toRing _ _
  str_map f x := by
    obtain ⟨x, rfl⟩ := Reduction.mk_surjective _ _ x
    exact congrArg (Ideal.Quotient.mk _) (L.ringStr_map f x)

variable (L : PrelogStructure (ring p) X)

/-- The projection from `L(B)` to `L(B) / (1 + I B)`. -/
def toReduction (B : EtalePrism X) : L.monoid.obj B →* L.reduction.monoid.obj B := Reduction.mk _ _

theorem toReduction_surjective (B : EtalePrism X) : Function.Surjective (L.toReduction B) := Reduction.mk_surjective _ _

theorem reduction_map_toReduction {B C : EtalePrism X} (f : B ⟶ C) (x : L.monoid.obj B) :
    (L.reduction.monoid.map f).hom (L.toReduction B x) = L.toReduction C ((L.monoid.map f).hom x) := rfl

theorem reduction_str_toReduction (B : EtalePrism X) (x : L.monoid.obj B) :
    L.reduction.str B (L.toReduction B x) = Ideal.Quotient.mk _ (L.ringStr B x) := rfl

variable {L}

/-- The maps of the restrictions of a map of prelog structures. -/
noncomputable def reductionHomOver {L' : PrelogStructure (ring p) X'} (h : HomOver g L.monoid L'.monoid) (hh : IsOver g h) :
    HomOver g L.reduction.monoid L'.reduction.monoid where
  app k w := Reduction.map _ (ideal_le_comap k) (h.app k w) (hh k w)
  map_app k w f' x := by
    obtain ⟨x, rfl⟩ := Reduction.mk_surjective _ _ x
    exact congrArg (Reduction.mk _ _) (h.map_app k w f' x)
  app_map f k w x := by
    obtain ⟨x, rfl⟩ := Reduction.mk_surjective _ _ x
    exact congrArg (Reduction.mk _ _) (h.app_map f k w x)

theorem reductionHomOver_app {L' : PrelogStructure (ring p) X'} (h : HomOver g L.monoid L'.monoid) (hh : IsOver g h) {B : EtalePrism X}
    {B' : EtalePrism X'} (k : (toPrism X).obj B ⟶ (toPrism X').obj B') (w : B.str ≫ k = g ≫ B'.str) (x : L.monoid.obj B) :
    (reductionHomOver h hh).app k w (L.toReduction B x) = L'.toReduction B' (h.app k w x) := rfl

namespace IsLogStructure

variable (hL : L.IsLogStructure)
include hL

/-- Sections with the same restriction differ by an element of `1 + I B`. -/
theorem exists_eq_mul {B : EtalePrism X} {x y : L.monoid.obj B} (h : L.toReduction B x = L.toReduction B y) :
    ∃ v : L.monoid.obj B, L.ringStr B v - 1 ∈ ((toPrism X).obj B).prism.ideal ∧ y = v * x := by
  obtain ⟨u, hu⟩ := Reduction.exists_eq_unitsHom_mul (hL.isLogRing_ringStr B) ((toPrism X).obj B).prism.ideal_le_jacobson h
  refine ⟨_, ?_, hu⟩
  rw [(hL.isLogRing_ringStr B).apply_unitsHom]
  exact mem_oneAddUnits.mp u.2

omit hL in
theorem toReduction_mul {B : EtalePrism X} {v : L.monoid.obj B} (hv : L.ringStr B v - 1 ∈ ((toPrism X).obj B).prism.ideal)
    (x : L.monoid.obj B) : L.toReduction B (v * x) = L.toReduction B x :=
  Reduction.mk_eq_iff.mpr ⟨1, v, by rw [map_one, sub_self]; exact zero_mem _, hv, one_mul _⟩

omit hL in
theorem isUnit_of_sub_one_mem {Y : BoundedPrismCat.{u} p} {a : Y.obj} (ha : a - 1 ∈ Y.prism.ideal) : IsUnit a :=
  Ideal.isUnit_of_sub_one_mem_jacobson _ (Y.prism.ideal_le_jacobson ha)

/-- Elements of `L(B)` with images in `1 + I B` are determined by them. -/
theorem eq_of_str_eq {B : EtalePrism X} {v w : L.monoid.obj B} (hv : IsUnit (L.ringStr B v)) (h : L.ringStr B v = L.ringStr B w) : v = w :=
  (hL.isLogRing_ringStr B).eq_of_apply_eq h hv

omit hL in
/-- `1 + I` is a sheaf: its sections can be glued. -/
theorem exists_glue_one_add {ι : Type} [Finite ι] {B : EtalePrism X} {C : ι → EtalePrism X} {f : ∀ i, B ⟶ C i}
    (hf : isCover p (lift fun i ↦ (toPrism X).map (f i))) (v : ∀ i, ((toPrism X).obj (C i)).obj)
    (hv : ∀ i, v i - 1 ∈ ((toPrism X).obj (C i)).prism.ideal)
    (h : ∀ (i j) {Z : EtalePrism X} (a : C i ⟶ Z) (b : C j ⟶ Z), f i ≫ a = f j ≫ b →
      (toHom ((toPrism X).map a)).toRingHom (v i) = (toHom ((toPrism X).map b)).toRingHom (v j)) :
    ∃ w : ((toPrism X).obj B).obj, w - 1 ∈ ((toPrism X).obj B).prism.ideal ∧ ∀ i, (toHom ((toPrism X).map (f i))).toRingHom w = v i := by
  obtain ⟨w, hw, -⟩ := IsEtaleSheaf.hasUniqueGluing (𝒪 := ring p) X f hf v h
  have hw' (i : ι) : (toHom ((toPrism X).map (f i))).toRingHom w = v i := hw i
  refine ⟨w, Ideal.Quotient.eq.mp ?_, hw'⟩
  refine (IsEtaleSheaf.hasUniqueGluing (𝒪 := quotientRing p) X f hf (fun i ↦ (1 : (quotientRing p).obj ((toPrism X).obj (C i)))) fun i j Z a b _ ↦
    (map_one ((quotientRing p).map ((toPrism X).map a)).hom).trans (map_one ((quotientRing p).map ((toPrism X).map b)).hom).symm).unique
      (fun i ↦ ?_) (fun i ↦ map_one ((quotientRing p).map ((toPrism X).map (f i))).hom)
  exact (congrArg (Ideal.Quotient.mk _) (hw' i)).trans (Ideal.Quotient.eq.mpr (hv i))

variable (hc : ∀ B, IsCancelMul (L.monoid.obj B))
include hc

/-- The restriction of an integral log structure to `A / I` is separated. -/
theorem reduction_ext {ι : Type} [Finite ι] {B : EtalePrism X} {C : ι → EtalePrism X} {f : ∀ i, B ⟶ C i}
    (hf : isCover p (lift fun i ↦ (toPrism X).map (f i))) {x y : L.reduction.monoid.obj B}
    (h : ∀ i, (L.reduction.monoid.map (f i)).hom x = (L.reduction.monoid.map (f i)).hom y) : x = y := by
  obtain ⟨x, rfl⟩ := L.toReduction_surjective B x
  obtain ⟨y, rfl⟩ := L.toReduction_surjective B y
  choose v hv hxy using fun i ↦ hL.exists_eq_mul (h i)
  have key (i j : ι) {Z : EtalePrism X} (a : C i ⟶ Z) (b : C j ⟶ Z) (e : f i ≫ a = f j ≫ b) :
      (L.monoid.map a).hom (v i) = (L.monoid.map b).hom (v j) := by
    have := hc Z
    refine mul_right_cancel (b := (L.monoid.map (f i ≫ a)).hom x) ?_
    have h1 := congrArg (L.monoid.map a).hom (hxy i)
    have h2 := congrArg (L.monoid.map b).hom (hxy j)
    rw [map_mul, ← map_comp_apply, ← map_comp_apply] at h1 h2
    rw [← h1, e, h2]
  obtain ⟨w, hw, hw'⟩ := exists_glue_one_add hf (fun i ↦ L.ringStr (C i) (v i)) hv fun i j Z a b e ↦ by
    rw [← L.ringStr_map, ← L.ringStr_map, key i j a b e]
  have hwu := isUnit_of_sub_one_mem hw
  let w' := (hL.isLogRing_ringStr B).unitsHom hwu.unit
  have hw₁ : L.ringStr B w' = w := (hL.isLogRing_ringStr B).apply_unitsHom hwu.unit
  have h1 : y = w' * x := IsMonoidSheaf.ext hL.isMonoidSheaf hf fun i ↦ by
    rw [map_mul, hxy i]
    refine congrArg (· * _) (hL.eq_of_str_eq (isUnit_of_sub_one_mem (hv i)) ?_)
    exact (hw' i).symm.trans ((congrArg _ hw₁.symm).trans (L.ringStr_map (f i) w').symm)
  rw [h1]
  exact (toReduction_mul (by rwa [hw₁]) x).symm

/-- **The restriction of an integral log structure to `A / I` is a sheaf** (`proofs.md`, 8.6 (a)). -/
theorem isMonoidSheaf_reduction : IsMonoidSheaf (covers X) L.reduction.monoid := by
  refine (isSheaf_flatTopology_iff_hasUniqueGluing (U := toPrism X)).mp (isSheaf_flatTopology_iff.mpr ⟨?_, ?_⟩)
  · intro ι _ Y P π hπ
    refine ⟨fun x y h ↦ hL.reduction_ext hc (isCover_lift_proj hπ.some) (congrFun h), fun s ↦ ?_⟩
    choose t ht using fun i ↦ L.toReduction_surjective (Y i) (s i)
    obtain ⟨m, hm⟩ := (HasUniqueGluing.commutesWithFiniteProducts (U := toPrism X) hL.isMonoidSheaf π hπ).2 t
    exact ⟨L.toReduction P m, funext fun i ↦ (congrArg (L.toReduction (Y i)) (congrFun hm i)).trans (ht i)⟩
  · intro B C f hf s hs
    obtain ⟨m, rfl⟩ := L.toReduction_surjective C s
    have hfl : isFlat p ((toPrism X).map f) := isFlat_map f
    obtain ⟨D, p₀, p₁, sq, sq'⟩ := HasFlatPushouts.exists_isPushout (U := toPrism X) f f hfl
    obtain ⟨E, p₀₁, p₁₂, sr, sr'⟩ := HasFlatPushouts.exists_isPushout (U := toPrism X) p₁ p₀ (isFlat_map p₁)
    have w : f ≫ p₀ ≫ p₀₁ = f ≫ p₁ ≫ p₁₂ := by rw [reassoc_of% sq.w, sr.w, reassoc_of% sq.w]
    let p₀₂ : D ⟶ E := sq.desc _ _ w
    have w₀ : p₀ ≫ p₀₂ = p₀ ≫ p₀₁ := sq.inl_desc _ _ w
    have w₁ : p₁ ≫ p₀₂ = p₁ ≫ p₁₂ := sq.inr_desc _ _ w
    have := hc D
    have := hc E
    obtain ⟨u, hu, hu'⟩ := hL.exists_eq_mul (hs p₀ p₁ sq.w).symm
    change (L.monoid.map p₀).hom m = u * (L.monoid.map p₁).hom m at hu'
    have hcoc : (L.monoid.map p₀₂).hom u = (L.monoid.map p₀₁).hom u * (L.monoid.map p₁₂).hom u := by
      refine mul_right_cancel (b := (L.monoid.map (p₁ ≫ p₁₂)).hom m) ?_
      have h0 := congrArg (L.monoid.map p₀₂).hom hu'
      have h1 := congrArg (L.monoid.map p₀₁).hom hu'
      have h2 := congrArg (L.monoid.map p₁₂).hom hu'
      rw [map_mul, ← map_comp_apply, ← map_comp_apply] at h0 h1 h2
      rw [mul_assoc, ← h2, ← sr.w, ← h1, ← w₀, h0, w₁]
    obtain ⟨v, hv, hv'⟩ := exists_eq_mul_of_cocycle hf sq' sr' (p₀₂ := (toPrism X).map p₀₂) (by rw [← Functor.map_comp, w₀, Functor.map_comp])
      (by rw [← Functor.map_comp, w₁, Functor.map_comp]) hu (by rw [← L.ringStr_map, hcoc, map_mul, L.ringStr_map, L.ringStr_map])
    have hvu := isUnit_of_sub_one_mem hv
    let v₁ := (hL.isLogRing_ringStr C).unitsHom hvu.unit
    let v₂ := (hL.isLogRing_ringStr C).unitsHom hvu.unit⁻¹
    have hv₁ : L.ringStr C v₁ = v := (hL.isLogRing_ringStr C).apply_unitsHom hvu.unit
    have hv₂ : v₁ * v₂ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have h3 : (L.monoid.map p₀).hom v₁ = u * (L.monoid.map p₁).hom v₁ := by
      refine hL.eq_of_str_eq ?_ ?_
      · exact L.ringStr_map p₀ v₁ ▸ (hv₁ ▸ hvu).map _
      · refine (L.ringStr_map p₀ v₁).trans ?_
        rw [hv₁, hv']
        exact ((map_mul (L.ringStr D) _ _).trans (congrArg _ ((L.ringStr_map p₁ v₁).trans (congrArg _ hv₁)))).symm
    have h4 : (L.monoid.map p₀).hom (v₂ * m) = (L.monoid.map p₁).hom (v₂ * m) := by
      refine mul_left_cancel (a := (L.monoid.map p₀).hom v₁) ?_
      rw [← map_mul, ← mul_assoc, hv₂, one_mul, hu', h3, mul_assoc, ← map_mul, ← mul_assoc, hv₂, one_mul]
    obtain ⟨n, hn, -⟩ := HasUniqueGluing.isSheafForMap (U := toPrism X) hL.isMonoidSheaf hf (v₂ * m) fun {Z} a b hab ↦ by
      change (L.monoid.map a).hom _ = (L.monoid.map b).hom _
      rw [← sq.inl_desc a b hab, map_comp_apply, h4, ← map_comp_apply, sq.inr_desc]
    change (L.monoid.map f).hom n = v₂ * m at hn
    have h5 : m = v₁ * (v₂ * m) := by rw [← mul_assoc, hv₂, one_mul]
    have h6 : L.toReduction C ((L.monoid.map f).hom n) = L.toReduction C m := by
      rw [hn]
      conv_rhs => rw [h5]
      exact (toReduction_mul (by rwa [hv₁]) _).symm
    exact ⟨L.toReduction B n, h6, fun y hy ↦ hL.reduction_ext hc (isCover_lift_unit hf) fun _ ↦ hy.trans h6.symm⟩

/-- **The restriction of an integral log structure to `A / I` is a log structure** (`proofs.md`, 8.6 (a)). -/
theorem reduction : L.reduction.IsLogStructure :=
  ⟨hL.isMonoidSheaf_reduction hc, fun B ↦ Reduction.isLogRing_toRing (hL.isLogRing_ringStr B) ((toPrism X).obj B).prism.ideal_le_jacobson⟩

/-- The lifts of a section of the restriction are a torsor under `1 + I B` (`proofs.md`, 8.6 (b)). -/
theorem isLiftChart_toReduction (B : EtalePrism X) :
    IsLiftChart ((toPrism X).obj B).prism.ideal (L.ringStr B) (L.reduction.str B) (L.toReduction B) :=
  have := hc B
  Reduction.isLiftChart (hL.isLogRing_ringStr B) ((toPrism X).obj B).prism.ideal_le_jacobson

end IsLogStructure

end PrelogStructure

end EtaleGeometry

end TauCeti
