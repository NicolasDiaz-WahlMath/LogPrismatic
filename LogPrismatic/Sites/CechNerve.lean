/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# Čech complexes without chosen pushouts

Let `𝒟` be a category whose arrows go in the direction of the rings. For a map `f : X ⟶ Y` let `Y ^ (n)` be the pushout of `n + 1` copies of `Y`
over `X`, and for an object `S` let `S ^ (n)` be the coproduct of `n + 1` copies. Both are given by their universal property, as maps out of
`n + 1` copies of an object that satisfy a relation. For a functor `F` to abelian groups we define the complex
`F (Y ^ (0)) → F (Y ^ (1)) → …`, whose differentials are the alternating sums. This is part of `proofs.md`, 10.1.

Mathlib has such complexes in categories that have all the pushouts. Here only those that occur have to exist.

## Main definitions

* `CechNerve S r`: objects `S ^ (n)`, such that maps `S ^ (n) ⟶ Z` are families of `n + 1` maps `S ⟶ Z` that are related by `r`.
* `CoproductNerve S`, `PushoutNerve f`: no relation, and the relation to agree on `X`.
* `CechNerve.cosimplicial`, `CechNerve.complex`: the cosimplicial object, and the complex of a functor to abelian groups.
* `CechNerve.homologyMk`: the class of a cocycle.
* `PushoutNerve.IsResolution`: `0 → F X → F (Y ^ (0)) → F (Y ^ (1)) → …` is exact.

## Main results

* `PushoutNerve.isResolution_of_split`: the sequence is exact if `f` has a retraction.

## Tau Ceti

Roadmap PrismaticCohomology, §1.8. Tau Ceti has the Čech complex of a family in a category with finite products.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace TauCeti

universe t v w

variable {𝒟 : Type w} [Category.{v} 𝒟]

/-- Objects `S ^ (n)` such that maps `S ^ (n) ⟶ Z` are families of `n + 1` maps `S ⟶ Z` that are related by `r`. -/
structure CechNerve (S : 𝒟) (r : ∀ ⦃Z : 𝒟⦄, (S ⟶ Z) → (S ⟶ Z) → Prop) where
  /-- The object `S ^ (n)`. -/
  obj : ℕ → 𝒟
  /-- The `n + 1` maps `S ⟶ S ^ (n)`. -/
  ι : ∀ n, Fin (n + 1) → (S ⟶ obj n)
  rel : ∀ n i j, r (ι n i) (ι n j)
  existsUnique : ∀ {n : ℕ} {Z : 𝒟} (a : Fin (n + 1) → (S ⟶ Z)), (∀ i j, r (a i) (a j)) → ∃! b : obj n ⟶ Z, ∀ i, ι n i ≫ b = a i

/-- The coproducts of `n + 1` copies of `S`. -/
abbrev CoproductNerve (S : 𝒟) := CechNerve S fun _ _ _ ↦ True

/-- The pushouts of `n + 1` copies of `Y` over `X`. -/
abbrev PushoutNerve {X Y : 𝒟} (f : X ⟶ Y) := CechNerve Y fun _ a b ↦ f ≫ a = f ≫ b

namespace CechNerve

variable {S : 𝒟} {r : ∀ ⦃Z : 𝒟⦄, (S ⟶ Z) → (S ⟶ Z) → Prop} (T : CechNerve S r)

/-- The map out of `S ^ (n)` that is given by `n + 1` maps. -/
noncomputable def desc {n : ℕ} {Z : 𝒟} (a : Fin (n + 1) → (S ⟶ Z)) (ha : ∀ i j, r (a i) (a j)) : T.obj n ⟶ Z := (T.existsUnique a ha).choose

@[reassoc (attr := simp)]
theorem ι_desc {n : ℕ} {Z : 𝒟} (a : Fin (n + 1) → (S ⟶ Z)) (ha : ∀ i j, r (a i) (a j)) (i : Fin (n + 1)) : T.ι n i ≫ T.desc a ha = a i :=
  (T.existsUnique a ha).choose_spec.1 i

theorem hom_ext {n : ℕ} {Z : 𝒟} {b b' : T.obj n ⟶ Z} (hb : ∀ i j, r (T.ι n i ≫ b) (T.ι n j ≫ b)) (h : ∀ i, T.ι n i ≫ b = T.ι n i ≫ b') :
    b = b' := (T.existsUnique _ hb).unique (fun _ ↦ rfl) fun i ↦ (h i).symm

/-- The map `S ^ (m) ⟶ S ^ (n)` of a map of index sets. -/
noncomputable def map {m n : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) : T.obj m ⟶ T.obj n := T.desc (fun i ↦ T.ι n (θ i)) fun _ _ ↦ T.rel _ _ _

@[reassoc (attr := simp)]
theorem ι_map {m n : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1)) : T.ι m i ≫ T.map θ = T.ι n (θ i) := T.ι_desc _ _ i

/-- The cosimplicial object `n ↦ S ^ (n)`. -/
noncomputable def cosimplicial : CosimplicialObject 𝒟 where
  obj n := T.obj n.len
  map θ := T.map θ.toOrderHom
  map_id n := (T.existsUnique (T.ι n.len) (T.rel _)).unique (fun i ↦ T.ι_map _ i) fun i ↦ Category.comp_id _
  map_comp θ θ' := (T.existsUnique (fun i ↦ T.ι _ (θ'.toOrderHom (θ.toOrderHom i))) fun _ _ ↦ T.rel _ _ _).unique
    (fun i ↦ T.ι_map _ i) fun i ↦ by rw [T.ι_map_assoc, T.ι_map]

/-- The map `S ^ (n) ⟶ S ^ (n + 1)` that leaves out the index `i`. -/
noncomputable def δ {n : ℕ} (i : Fin (n + 2)) : T.obj n ⟶ T.obj (n + 1) := T.map i.succAbove

@[reassoc (attr := simp)]
theorem ι_δ {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) : T.ι n k ≫ T.δ i = T.ι (n + 1) (i.succAbove k) := T.ι_map _ k

theorem cosimplicial_δ {n : ℕ} (i : Fin (n + 2)) : T.cosimplicial.δ i = T.δ i := rfl

variable (F : 𝒟 ⥤ AddCommGrpCat.{t})

/-- **The Čech complex** `F (S ^ (0)) → F (S ^ (1)) → …`. -/
noncomputable def complex : CochainComplex AddCommGrpCat.{t} ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj (((CosimplicialObject.whiskering _ _).obj F).obj T.cosimplicial)

theorem complex_X (n : ℕ) : (T.complex F).X n = F.obj (T.obj n) := rfl

/-- The differential, on elements. -/
noncomputable def d (n : ℕ) : F.obj (T.obj n) →+ F.obj (T.obj (n + 1)) := ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (F.map (T.δ i)).hom

theorem d_apply {n : ℕ} (x : F.obj (T.obj n)) : T.d F n x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F.map (T.δ i) x := by
  rw [d, _root_.sum_apply]
  rfl

theorem complex_d (n : ℕ) : (T.complex F).d n (n + 1) = AddCommGrpCat.ofHom (T.d F n) := by
  have h (Z : CosimplicialObject AddCommGrpCat.{t}) : ((AlgebraicTopology.alternatingCofaceMapComplex _).obj Z).d n (n + 1) =
      AddCommGrpCat.ofHom (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (Z.δ i).hom) := by
    exact (CochainComplex.of_d (fun n ↦ Z.obj ⦋n⦌) (AlgebraicTopology.AlternatingCofaceMapComplex.objD Z) n).trans
      (AddCommGrpCat.hom_ext (map_sum AddCommGrpCat.homAddEquiv _ _))
  exact h _

theorem d_d {n : ℕ} (x : F.obj (T.obj n)) : T.d F (n + 1) (T.d F n x) = 0 := by
  have h := (T.complex F).d_comp_d n (n + 1) (n + 1 + 1)
  rw [complex_d, complex_d] at h
  exact ConcreteCategory.congr_hom h x

/-- Exactness in positive degrees, in terms of elements. -/
theorem exactAt_complex_iff {n : ℕ} : (T.complex F).ExactAt (n + 1) ↔ ∀ x, T.d F (n + 1) x = 0 → ∃ y, T.d F n y = x := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) ((ComplexShape.up _).prev_eq' rfl) ((ComplexShape.up _).next_eq' rfl),
    ShortComplex.ab_exact_iff]
  change (∀ x, (T.complex F).d (n + 1) (n + 1 + 1) x = 0 → ∃ y, (T.complex F).d n (n + 1) y = x) ↔ _
  rw [complex_d, complex_d]
  rfl

/-- **The class of a cocycle** in the cohomology of the complex. -/
noncomputable def homologyMk (n : ℕ) : (T.d F n).ker →+ (T.complex F).homology n :=
  ((T.complex F).liftCycles (AddCommGrpCat.ofHom (T.d F n).ker.subtype) (n + 1) ((ComplexShape.up _).next_eq' rfl) (by
    rw [complex_d]; ext x; exact x.2) ≫ (T.complex F).homologyπ n).hom

theorem homologyMk_surjective (n : ℕ) : Function.Surjective (T.homologyMk F n) := fun y ↦ by
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((T.complex F).homologyπ n)).mp inferInstance y
  have h1 : T.d F n ((T.complex F).iCycles n z) = 0 := by
    have h := ConcreteCategory.congr_hom ((T.complex F).iCycles_d n (n + 1)) z
    rw [complex_d] at h
    exact h
  refine ⟨⟨_, h1⟩, congrArg ((T.complex F).homologyπ n) ?_⟩
  refine (AddCommGrpCat.mono_iff_injective ((T.complex F).iCycles n)).mp inferInstance ?_
  exact ConcreteCategory.congr_hom ((T.complex F).liftCycles_i _ _ _ _) _

private theorem homologyMk_eq_zero_iff' (m n : ℕ) (hm : (ComplexShape.up ℕ).prev n = m) (x : (T.d F n).ker) :
    T.homologyMk F n x = 0 ↔ ∃ y, (T.complex F).d m n y = x.1 := by
  have h := (ShortComplex.ab_exact_iff _).mp (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _
    ((T.complex F).toCycles_comp_homologyπ m n)) ((T.complex F).homologyIsCokernel m n hm))
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := h _ hx
    refine ⟨y, (ConcreteCategory.congr_hom ((T.complex F).toCycles_i m n) y).symm.trans ((congrArg ((T.complex F).iCycles n) hy).trans ?_)⟩
    exact ConcreteCategory.congr_hom ((T.complex F).liftCycles_i _ _ _ _) _
  · rintro ⟨y, hy⟩
    have h1 := ConcreteCategory.congr_hom ((T.complex F).toCycles_comp_homologyπ m n) y
    refine (congrArg ((T.complex F).homologyπ n) ?_).trans h1
    refine (AddCommGrpCat.mono_iff_injective ((T.complex F).iCycles n)).mp inferInstance ?_
    exact (ConcreteCategory.congr_hom ((T.complex F).liftCycles_i _ _ _ _) _).trans
      (hy.symm.trans (ConcreteCategory.congr_hom ((T.complex F).toCycles_i m n) y).symm)

theorem homologyMk_eq_zero_iff {n : ℕ} (x : (T.d F (n + 1)).ker) : T.homologyMk F (n + 1) x = 0 ↔ ∃ y, T.d F n y = x.1 := by
  rw [T.homologyMk_eq_zero_iff' F n (n + 1) ((ComplexShape.up _).prev_eq' rfl), complex_d]
  rfl

theorem homologyMk_zero_eq_zero_iff (x : (T.d F 0).ker) : T.homologyMk F 0 x = 0 ↔ x = 0 := by
  rw [T.homologyMk_eq_zero_iff' F _ 0 rfl, (T.complex F).shape _ _ (by simp)]
  exact ⟨fun ⟨y, hy⟩ ↦ Subtype.ext hy.symm, fun h ↦ ⟨0, by rw [h]; rfl⟩⟩

/-- The differential in degree `0`. -/
theorem d_zero_apply (x : F.obj (T.obj 0)) : T.d F 0 x = F.map (T.δ 0) x - F.map (T.δ 1) x := by
  rw [d_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, one_smul, sub_eq_add_neg]

/-- The differential is natural in `F`. -/
theorem d_naturality {F F' : 𝒟 ⥤ AddCommGrpCat.{t}} (φ : F ⟶ F') {n : ℕ} (x : F.obj (T.obj n)) :
    T.d F' n (φ.app _ x) = φ.app _ (T.d F n x) := by
  rw [d_apply, d_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, φ.naturality]

/-- The differential is compatible with maps of nerves. -/
theorem map_d {S' : 𝒟} {r' : ∀ ⦃Z : 𝒟⦄, (S' ⟶ Z) → (S' ⟶ Z) → Prop} {T' : CechNerve S' r'} {h : ∀ n, T.obj n ⟶ T'.obj n}
    (hδ : ∀ {n} (i : Fin (n + 2)), T.δ i ≫ h (n + 1) = h n ≫ T'.δ i) {n : ℕ} (x : F.obj (T.obj n)) :
    F.map (h (n + 1)) (T.d F n x) = T'.d F n (F.map (h n) x) := by
  rw [d_apply, d_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp, ← F.map_comp, hδ]

end CechNerve

namespace PushoutNerve

variable {X Y : 𝒟} {f : X ⟶ Y} (T : PushoutNerve f)

/-- The map `X ⟶ Y ^ (n)`. -/
def base (n : ℕ) : X ⟶ T.obj n := f ≫ T.ι n 0

@[reassoc]
theorem comp_ι {n : ℕ} (i : Fin (n + 1)) : f ≫ T.ι n i = T.base n := T.rel n i 0

theorem hom_ext {n : ℕ} {Z : 𝒟} {b b' : T.obj n ⟶ Z} (h : ∀ i, T.ι n i ≫ b = T.ι n i ≫ b') : b = b' :=
  CechNerve.hom_ext T (fun i j ↦ by rw [T.comp_ι_assoc, T.comp_ι_assoc]) h

@[reassoc (attr := simp)]
theorem base_δ {n : ℕ} (i : Fin (n + 2)) : T.base n ≫ CechNerve.δ T i = T.base (n + 1) := by
  rw [← T.comp_ι 0, Category.assoc, CechNerve.ι_δ, T.comp_ι]

variable (F : 𝒟 ⥤ AddCommGrpCat.{t})

/-- The sequence `0 → F X → F (Y ^ (0)) → F (Y ^ (1)) → …` is exact. -/
structure IsResolution : Prop where
  injective : ∀ x, F.map (T.base 0) x = 0 → x = 0
  exact_zero : ∀ y, CechNerve.d T F 0 y = 0 → ∃ x, F.map (T.base 0) x = y
  exact_succ : ∀ n y, CechNerve.d T F (n + 1) y = 0 → ∃ x, CechNerve.d T F n x = y

theorem IsResolution.exactAt {F : 𝒟 ⥤ AddCommGrpCat.{t}} (h : T.IsResolution F) (n : ℕ) : (CechNerve.complex T F).ExactAt (n + 1) :=
  (CechNerve.exactAt_complex_iff T F).mpr (h.exact_succ n)

theorem d_base (x : F.obj X) : CechNerve.d T F 0 (F.map (T.base 0) x) = 0 := by
  rw [CechNerve.d_zero_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp, ← F.map_comp, T.base_δ,
    T.base_δ, sub_self]

section Split

variable {s : Y ⟶ X} (hs : f ≫ s = 𝟙 X)

include hs in
private theorem rel_cons {n : ℕ} (i j : Fin (n + 2)) : f ≫ Fin.cons (α := fun _ ↦ Y ⟶ T.obj n) (s ≫ T.base n) (T.ι n) i =
    f ≫ Fin.cons (α := fun _ ↦ Y ⟶ T.obj n) (s ≫ T.base n) (T.ι n) j := by
  have h (i : Fin (n + 2)) : f ≫ Fin.cons (α := fun _ ↦ Y ⟶ T.obj n) (s ≫ T.base n) (T.ι n) i = T.base n := by
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero, reassoc_of% hs]
    | succ i => rw [Fin.cons_succ, T.comp_ι]
  rw [h, h]

/-- The contraction. -/
private noncomputable def contraction (n : ℕ) : T.obj (n + 1) ⟶ T.obj n := CechNerve.desc T _ (T.rel_cons hs)

@[reassoc]
private theorem ι_zero_contraction (n : ℕ) : T.ι (n + 1) 0 ≫ T.contraction hs n = s ≫ T.base n := CechNerve.ι_desc T _ _ 0

@[reassoc]
private theorem ι_succ_contraction {n : ℕ} (i : Fin (n + 1)) : T.ι (n + 1) i.succ ≫ T.contraction hs n = T.ι n i :=
  CechNerve.ι_desc T _ _ i.succ

private theorem δ_zero_contraction (n : ℕ) : CechNerve.δ T 0 ≫ T.contraction hs n = 𝟙 _ := T.hom_ext fun i ↦ by
  rw [CechNerve.ι_δ_assoc, Fin.zero_succAbove, ι_succ_contraction, Category.comp_id]

private theorem δ_succ_contraction {n : ℕ} (i : Fin (n + 2)) :
    CechNerve.δ T i.succ ≫ T.contraction hs (n + 1) = T.contraction hs n ≫ CechNerve.δ T i := T.hom_ext fun j ↦ by
  induction j using Fin.cases with
  | zero => rw [CechNerve.ι_δ_assoc, Fin.succ_succAbove_zero, ι_zero_contraction, ι_zero_contraction_assoc, T.base_δ]
  | succ j => rw [CechNerve.ι_δ_assoc, Fin.succ_succAbove_succ, ι_succ_contraction, ι_succ_contraction_assoc, CechNerve.ι_δ]

include hs in
/-- **The sequence is exact if `f` has a retraction.** -/
theorem isResolution_of_split : T.IsResolution F where
  injective x hx := by
    have h1 : T.base 0 ≫ CechNerve.desc T (fun _ ↦ s) (fun _ _ ↦ rfl) = 𝟙 X := by
      rw [← T.comp_ι 0, Category.assoc, CechNerve.ι_desc, hs]
    have h2 := congrArg (F.map (CechNerve.desc T (fun _ ↦ s) (fun _ _ ↦ rfl))) hx
    rwa [← ConcreteCategory.comp_apply, ← F.map_comp, h1, F.map_id, map_zero] at h2
  exact_zero y hy := by
    refine ⟨F.map (CechNerve.desc T (fun _ ↦ s) (fun _ _ ↦ rfl)) y, ?_⟩
    have h1 : CechNerve.δ T 1 ≫ T.contraction hs 0 = CechNerve.desc T (fun _ ↦ s) (fun _ _ ↦ rfl) ≫ T.base 0 := T.hom_ext fun i ↦ by
      obtain rfl := Fin.fin_one_eq_zero i
      rw [CechNerve.ι_δ_assoc, CechNerve.ι_desc_assoc]
      exact T.ι_zero_contraction hs 0
    have h2 := congrArg (F.map (T.contraction hs 0)) hy
    rw [CechNerve.d_zero_apply, map_sub, map_zero, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp, ← F.map_comp,
      δ_zero_contraction, h1, F.map_id, sub_eq_zero] at h2
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← h2]
    rfl
  exact_succ n y hy := by
    refine ⟨F.map (T.contraction hs n) y, ?_⟩
    have h2 := congrArg (F.map (T.contraction hs (n + 1))) hy
    rw [CechNerve.d_apply, map_sum, map_zero, Fin.sum_univ_succ] at h2
    have h3 (i : Fin (n + 2)) : F.map (T.contraction hs (n + 1)) ((-1 : ℤ) ^ (i.succ : ℕ) • F.map (CechNerve.δ T i.succ) y) =
        -((-1 : ℤ) ^ (i : ℕ) • F.map (CechNerve.δ T i) (F.map (T.contraction hs n) y)) := by
      rw [map_zsmul, ← ConcreteCategory.comp_apply, ← F.map_comp, δ_succ_contraction, F.map_comp, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
      rfl
    rw [Finset.sum_congr rfl fun i _ ↦ h3 i, Finset.sum_neg_distrib, ← CechNerve.d_apply, Fin.val_zero, pow_zero, one_smul,
      ← ConcreteCategory.comp_apply, ← F.map_comp, δ_zero_contraction, F.map_id, ← sub_eq_add_neg, sub_eq_zero] at h2
    exact h2.symm

end Split

end PushoutNerve

end TauCeti
