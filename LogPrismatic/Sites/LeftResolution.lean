/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# `Ext` and left resolutions

Let `… ⟶ K₁ ⟶ K₀` be a chain complex in an abelian category that is exact in positive degrees, so that it is a left resolution of
`Q = K.opcycles 0`, the cokernel of `K₁ ⟶ K₀`. A map `f : Kₙ ⟶ F` that vanishes on `Kₙ₊₁` has a class in `Extⁿ(Q, F)`. Assume
`Extᵇ(Kₐ, F) = 0` for all `a` and `0 < b < n`. Then the classes are the elements of `Extⁿ(Q, F)` that vanish in `Extⁿ(K₀, F)`, and the class of
`f` is zero if and only if `f` extends to `Kₙ₋₁`. So `Hⁿ(Hom(K, F))` is the kernel of `Extⁿ(Q, F) → Extⁿ(K₀, F)`. This is `proofs.md`, 10.2.

## Main definitions

* `ChainComplex.cocycles K F n`: the maps `Kₙ ⟶ F` that vanish on `Kₙ₊₁`.
* `ChainComplex.cocycleClass`: the class of such a map.
* `ChainComplex.opcyclesIso`: `K.opcycles 0 ≅ Q` for a right exact augmentation `K₀ ⟶ Q`.

## Main results

* `ChainComplex.exists_cocycleClass_eq_iff`: which elements are classes.
* `ChainComplex.cocycleClass_eq_zero_iff`: which classes are zero.

## Tau Ceti

Tau Ceti has the vanishing that follows from this, in `Algebra/Homology/Ext/ChainResolution.lean`. A computation of `Ext` by a left
resolution with acyclic terms in Mathlib or Tau Ceti can replace this file.
-/

public section

open CategoryTheory Limits Abelian

universe w v u

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] (K : ChainComplex C ℕ) (F : C)

/-- The maps `Kₙ ⟶ F` that vanish on `Kₙ₊₁`. -/
@[expose] def cocycles (n : ℕ) : AddSubgroup (K.X n ⟶ F) where
  carrier := {f | K.d (n + 1) n ≫ f = 0}
  zero_mem' := comp_zero
  add_mem' {f g} hf hg := by
    change _ ≫ (f + g) = 0
    rw [Preadditive.comp_add, show _ ≫ f = 0 from hf, show _ ≫ g = 0 from hg, add_zero]
  neg_mem' {f} hf := by
    change _ ≫ (-f) = 0
    rw [Preadditive.comp_neg, show _ ≫ f = 0 from hf, neg_zero]

variable {K F}

theorem mem_cocycles {n : ℕ} {f : K.X n ⟶ F} : f ∈ cocycles K F n ↔ K.d (n + 1) n ≫ f = 0 := Iff.rfl

/-- Composition with a map `F ⟶ G`. -/
@[expose] def cocycles.map {G : C} (φ : F ⟶ G) {n : ℕ} (f : cocycles K F n) : cocycles K G n :=
  ⟨f.1 ≫ φ, by rw [mem_cocycles, ← Category.assoc, mem_cocycles.mp f.2, zero_comp]⟩

/-- The map on the cokernel of `Kₙ₊₁ ⟶ Kₙ`. -/
private noncomputable def desc {n : ℕ} (f : cocycles K F n) : K.opcycles n ⟶ F :=
  K.descOpcycles f.1 (n + 1) (by simp) f.2

@[reassoc (attr := simp)]
private theorem p_desc {n : ℕ} (f : cocycles K F n) : K.pOpcycles n ≫ desc f = f.1 := K.p_descOpcycles _ _ _ _

/-- A right exact augmentation `K₀ ⟶ Q` identifies `Q` with the cokernel of `K₁ ⟶ K₀`. -/
noncomputable def opcyclesIso {Q : C} {ε : K.X 0 ⟶ Q} [Epi ε] {h0 : K.d 1 0 ≫ ε = 0} (hε : (ShortComplex.mk _ _ h0).Exact) :
    K.opcycles 0 ≅ Q := (K.opcyclesIsCokernel 1 0 (by simp)).coconePointUniqueUpToIso hε.gIsCokernel

@[reassoc (attr := simp)]
theorem p_opcyclesIso_hom {Q : C} {ε : K.X 0 ⟶ Q} [Epi ε] {h0 : K.d 1 0 ≫ ε = 0} (hε : (ShortComplex.mk _ _ h0).Exact) :
    K.pOpcycles 0 ≫ (opcyclesIso hε).hom = ε :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.opcyclesIsCokernel 1 0 (by simp)) _ WalkingParallelPair.one

variable [HasExt.{w} C] (hK : ∀ n, K.ExactAt (n + 1))

omit [HasExt.{w} C] in
private theorem shortExact (hK : ∀ n, K.ExactAt (n + 1)) (n : ℕ) :
    (ShortComplex.mk (K.fromOpcycles (n + 1) n) (K.pOpcycles n) (K.fromOpcycles_pOpcycles (n + 1) n)).ShortExact :=
  K.shortExact_mk_fromOpcycles_pOpcycles (n + 1) n rfl (hK n)

/-- The class of the resolution in `Extⁿ(Q, K.opcycles n)`. -/
private noncomputable def resolutionClass : ∀ n, Ext.{w} (K.opcycles 0) (K.opcycles n) n
  | 0 => Ext.mk₀ (𝟙 _)
  | n + 1 => (resolutionClass n).comp (shortExact hK n).extClass rfl

private theorem resolutionClass_zero_comp {a i : ℕ} (x : Ext.{w} (K.opcycles 0) F a) (h : 0 + a = i) :
    (resolutionClass hK 0).comp x h = (Ext.mk₀ (𝟙 _)).comp x h := (rfl)

private theorem comp_resolutionClass_succ {n a i : ℕ} (x : Ext.{w} (K.opcycles (n + 1)) F a) (h : n + 1 + a = i) :
    (resolutionClass hK (n + 1)).comp x h =
      (resolutionClass hK n).comp ((shortExact hK n).extClass.comp x (add_comm 1 a)) (by omega) := by
  rw [show resolutionClass hK (n + 1) = (resolutionClass hK n).comp (shortExact hK n).extClass rfl from rfl]
  exact Ext.comp_assoc _ _ _ _ _ (by omega)

attribute [local irreducible] resolutionClass

/-- **The class of a map** `Kₙ ⟶ F` that vanishes on `Kₙ₊₁`. -/
noncomputable def cocycleClass (n : ℕ) : cocycles K F n →+ Ext.{w} (K.opcycles 0) F n where
  toFun f := (resolutionClass hK n).comp (Ext.mk₀ (desc f)) (add_zero n)
  map_zero' := by
    rw [show desc (0 : cocycles K F n) = 0 by rw [← cancel_epi (K.pOpcycles n), p_desc, comp_zero]; rfl, Ext.mk₀_zero, Ext.comp_zero]
  map_add' f g := by
    rw [show desc (f + g) = desc f + desc g by
      rw [← cancel_epi (K.pOpcycles n), Preadditive.comp_add, p_desc, p_desc, p_desc]; rfl, Ext.mk₀_add, Ext.comp_add]

private theorem cocycleClass_eq {n : ℕ} (f : cocycles K F n) :
    cocycleClass.{w} hK n f = (resolutionClass hK n).comp (Ext.mk₀ (desc f)) (add_zero n) := (rfl)

/-- The class is natural in `F`. -/
theorem cocycleClass_map {G : C} (φ : F ⟶ G) {n : ℕ} (f : cocycles K F n) :
    cocycleClass hK n (cocycles.map φ f) = (cocycleClass hK n f).comp (Ext.mk₀ φ) (add_zero n) := by
  rw [cocycleClass_eq, cocycleClass_eq, show desc (cocycles.map φ f) = desc f ≫ φ by
    rw [← cancel_epi (K.pOpcycles n), p_desc, p_desc_assoc]; rfl, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]

/-- Composition with the class of the resolution, in the degrees in which it is injective. -/
private theorem comp_eq_zero {i : ℕ} (hF : ∀ a b, b + 1 < i → Subsingleton (Ext.{w} (K.X a) F (b + 1))) :
    ∀ {n a : ℕ} (h : n + (a + 1) = i) {x : Ext.{w} (K.opcycles n) F (a + 1)}, (resolutionClass hK n).comp x h = 0 → x = 0
  | 0, a, h, x, hx => by
    obtain rfl : a + 1 = i := by omega
    rwa [resolutionClass_zero_comp, Ext.mk₀_id_comp] at hx
  | n + 1, a, h, x, hx => by
    rw [comp_resolutionClass_succ] at hx
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ (shortExact hK n) F x (add_comm 1 (a + 1)) (comp_eq_zero hF _ hx)
    have := hF n a (by omega)
    rw [Subsingleton.elim y 0, Ext.comp_zero]

private theorem exists_comp_eq {i : ℕ} (hF : ∀ a b, b + 1 < i → Subsingleton (Ext.{w} (K.X a) F (b + 1)))
    {x : Ext.{w} (K.opcycles 0) F i} (hx : (Ext.mk₀ (K.pOpcycles 0)).comp x (zero_add i) = 0) {n a : ℕ} (h : n + 1 + a = i) :
    ∃ y : Ext.{w} (K.opcycles (n + 1)) F a, (resolutionClass hK (n + 1)).comp y h = x := by
  induction n generalizing a with
  | zero =>
    obtain rfl : i = a + 1 := by omega
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ (shortExact hK 0) F x hx (add_comm 1 a)
    exact ⟨y, by rw [comp_resolutionClass_succ, resolutionClass_zero_comp, Ext.mk₀_id_comp, hy]⟩
  | succ n ih =>
    obtain ⟨y, rfl⟩ := ih (a := a + 1) (by omega)
    have := hF (n + 1) a (by omega)
    obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ (shortExact hK (n + 1)) F y (Subsingleton.elim _ _) (n₀ := a) (by omega)
    exact ⟨z, comp_resolutionClass_succ ..⟩

private theorem mk₀_comp_cocycleClass {n : ℕ} (f : cocycles K F (n + 1)) :
    (Ext.mk₀ (K.pOpcycles 0)).comp (cocycleClass.{w} hK (n + 1) f) (zero_add _) = 0 := by
  have h : ∀ {n a i : ℕ} (x : Ext.{w} (K.opcycles (n + 1)) F a) (h : n + 1 + a = i),
      (Ext.mk₀ (K.pOpcycles 0)).comp ((resolutionClass hK (n + 1)).comp x h) (zero_add _) = 0 := by
    intro n
    induction n with
    | zero =>
      intro a i x h
      obtain rfl : a + 1 = i := by omega
      rw [comp_resolutionClass_succ, resolutionClass_zero_comp, Ext.mk₀_id_comp]
      exact (shortExact hK 0).comp_extClass_assoc _ _
    | succ n ih =>
      intro a i x h
      rw [comp_resolutionClass_succ]
      exact ih _ _
  rw [cocycleClass_eq]
  exact h _ _

/-- **The elements of `Extⁿ⁺¹(Q, F)` that vanish on `K₀` are the classes** of the maps `Kₙ₊₁ ⟶ F` that vanish on `Kₙ₊₂`. -/
theorem exists_cocycleClass_eq_iff {n : ℕ} (hF : ∀ a b, b < n → Subsingleton (Ext.{w} (K.X a) F (b + 1)))
    {x : Ext.{w} (K.opcycles 0) F (n + 1)} :
    (∃ f, cocycleClass hK (n + 1) f = x) ↔ (Ext.mk₀ (K.pOpcycles 0)).comp x (zero_add _) = 0 := by
  refine ⟨fun ⟨f, hf⟩ ↦ hf ▸ mk₀_comp_cocycleClass hK f, fun hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := exists_comp_eq hK (fun a b h ↦ hF a b (by omega)) hx (n := n) (a := 0) rfl
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  refine ⟨⟨K.pOpcycles (n + 1) ≫ g, by rw [mem_cocycles, K.d_pOpcycles_assoc, zero_comp]⟩, ?_⟩
  rw [cocycleClass_eq, show desc _ = g by rw [← cancel_epi (K.pOpcycles (n + 1)), p_desc]]

/-- **A class is zero** if and only if the map extends to `Kₙ`. -/
theorem cocycleClass_eq_zero_iff {n : ℕ} (hF : ∀ a b, b < n → Subsingleton (Ext.{w} (K.X a) F (b + 1))) {f : cocycles K F (n + 1)} :
    cocycleClass.{w} hK (n + 1) f = 0 ↔ ∃ g, K.d (n + 1) n ≫ g = f.1 := by
  rw [cocycleClass_eq, comp_resolutionClass_succ]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ (shortExact hK n) F _ (add_zero 1)
      (comp_eq_zero hK (fun a b h ↦ hF a b (by omega)) (n := n) (a := 0) rfl h)
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [Ext.mk₀_comp_mk₀] at hy
    refine ⟨g, ?_⟩
    rw [← p_desc f, ← (Ext.mk₀_bijective _ _).1 hy, K.p_fromOpcycles_assoc]
  · rintro ⟨g, hg⟩
    have h1 : desc f = K.fromOpcycles (n + 1) n ≫ g := by
      rw [← cancel_epi (K.pOpcycles (n + 1)), p_desc, K.p_fromOpcycles_assoc, hg]
    rw [h1, ← Ext.mk₀_comp_mk₀]
    rw [show (shortExact hK n).extClass.comp ((Ext.mk₀ (K.fromOpcycles (n + 1) n)).comp (Ext.mk₀ g) (zero_add 0)) (add_zero 1) = 0 from
      (shortExact hK n).extClass_comp_assoc _, Ext.comp_zero]

/-- In degree `0` the class is an isomorphism. -/
theorem cocycleClass_zero_bijective : Function.Bijective (cocycleClass.{w} (F := F) hK 0) := by
  have h (f : cocycles K F 0) : cocycleClass.{w} hK 0 f = Ext.mk₀ (desc f) := by
    rw [cocycleClass_eq, resolutionClass_zero_comp, Ext.mk₀_id_comp]
  refine ⟨fun f g hfg ↦ ?_, fun x ↦ ?_⟩
  · rw [h, h] at hfg
    exact Subtype.ext (by rw [← p_desc f, ← p_desc g, (Ext.mk₀_bijective _ _).1 hfg])
  · obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    refine ⟨⟨K.pOpcycles 0 ≫ g, by rw [mem_cocycles, K.d_pOpcycles_assoc, zero_comp]⟩, ?_⟩
    rw [h, show desc _ = g by rw [← cancel_epi (K.pOpcycles 0), p_desc]]

end ChainComplex
