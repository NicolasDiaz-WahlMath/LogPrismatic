/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Basic.Finite.Sigma

/-!
# Topologies given by finite covering families

The sites in this library are opposites of categories of rings or prisms, and their topologies are given by finite families of maps
`X ⟶ Y i`. This file has the axioms for such families, the topology that they generate, and its sheaves in terms of elements. It does
not mention rings, so that the same results apply to prisms and to the étale site of a ring (`proofs.md`, 8.2 and 9.2).

## Main definitions

* `CoveringFamilies 𝒞`: finite covering families `X ⟶ Y i` in `𝒞`, which contain the identities and are stable under composition and
  base change.
* `CoveringFamilies.topology`: the topology on `𝒞ᵒᵖ`.
* `CoveringFamilies.HasUniqueGluing`: the sheaf condition for a functor on `𝒞`, in terms of elements.

## Main results

* `CoveringFamilies.hasUniqueGluing_of_isSheaf`: sheaves have unique gluing.
* `CoveringFamilies.isSheaf_iff_hasUniqueGluing`: the two conditions are equivalent.

## Tau Ceti

General category theory. Mathlib has `CategoryTheory.Precoverage` for families of any size, in terms of presieves.
-/

@[expose] public section

universe v w t

open CategoryTheory Opposite

namespace TauCeti

/-- **Finite covering families** `X ⟶ Y i` in a category `𝒞`. They define a topology on `𝒞ᵒᵖ`. -/
structure CoveringFamilies (𝒞 : Type w) [Category.{v} 𝒞] where
  /-- The family `f` is covering. -/
  IsCovering {ι : Type} [Finite ι] {X : 𝒞} {Y : ι → 𝒞} (f : ∀ i, X ⟶ Y i) : Prop
  isCovering_id (X : 𝒞) : IsCovering fun _ : Unit ↦ 𝟙 X
  isCovering_sigma {ι : Type} [Finite ι] {X : 𝒞} {Y : ι → 𝒞} {f : ∀ i, X ⟶ Y i} (hf : IsCovering f) {κ : ι → Type} [∀ i, Finite (κ i)]
    {Z : ∀ i, κ i → 𝒞} {g : ∀ i j, Y i ⟶ Z i j} (hg : ∀ i, IsCovering (g i)) : IsCovering fun a : Σ i, κ i ↦ f a.1 ≫ g a.1 a.2
  exists_baseChange {ι : Type} [Finite ι] {X X' : 𝒞} {Y : ι → 𝒞} {f : ∀ i, X ⟶ Y i} (hf : IsCovering f) (g : X ⟶ X') :
    ∃ (B : ι → 𝒞) (h : ∀ i, Y i ⟶ B i) (k : ∀ i, X' ⟶ B i), (∀ i, f i ≫ h i = g ≫ k i) ∧ IsCovering k

namespace CoveringFamilies

variable {𝒞 : Type w} [Category.{v} 𝒞] (T : CoveringFamilies 𝒞)

/-- The topology on `𝒞ᵒᵖ`: the covering sieves are those that contain a covering family. -/
def topology : GrothendieckTopology 𝒞ᵒᵖ where
  sieves X := {S | ∃ (ι : Type) (_ : Finite ι) (Y : ι → 𝒞) (f : ∀ i, X.unop ⟶ Y i), (∀ i, S (f i).op) ∧ T.IsCovering f}
  top_mem' X := ⟨Unit, inferInstance, _, _, fun _ ↦ trivial, T.isCovering_id X.unop⟩
  pullback_stable' X Y S g := fun ⟨ι, hι, Z, f, hf, hc⟩ ↦ by
    obtain ⟨B, h, k, w, hk⟩ := T.exists_baseChange hc g.unop
    refine ⟨ι, hι, B, k, fun i ↦ ?_, hk⟩
    have h1 : (k i).op ≫ g = (h i).op ≫ (f i).op := congrArg Quiver.Hom.op (w i).symm
    change S.arrows ((k i).op ≫ g)
    rw [h1]
    exact S.downward_closed (hf i) (h i).op
  transitive' X S := fun ⟨ι, hι, Z, f, hf, hc⟩ R H ↦ by
    choose κ hκ W g hg hc' using fun i ↦ H (hf i)
    exact ⟨Σ i, κ i, inferInstance, _, _, fun a ↦ hg a.1 a.2, T.isCovering_sigma hc hc'⟩

theorem mem_topology_iff {X : 𝒞ᵒᵖ} {S : Sieve X} : S ∈ T.topology X ↔
    ∃ (ι : Type) (_ : Finite ι) (Y : ι → 𝒞) (f : ∀ i, X.unop ⟶ Y i), (∀ i, S (f i).op) ∧ T.IsCovering f := Iff.rfl

/-- **Unique gluing** along finite covering families, in terms of elements. -/
def HasUniqueGluing (G : 𝒞 ⥤ Type t) : Prop :=
  ∀ {ι : Type} [Finite ι] {X : 𝒞} {Y : ι → 𝒞} (f : ∀ i, X ⟶ Y i), T.IsCovering f →
    ∀ s : ∀ i, G.obj (Y i), (∀ (i j) {Z : 𝒞} (a : Y i ⟶ Z) (b : Y j ⟶ Z), f i ≫ a = f j ≫ b → G.map a (s i) = G.map b (s j)) →
      ∃! x, ∀ i, G.map (f i) x = s i

variable {T}

theorem hasUniqueGluing_of_isSheaf {G : 𝒞 ⥤ Type t} (h : Presieve.IsSheaf T.topology (unopUnop 𝒞 ⋙ G)) : T.HasUniqueGluing G :=
  fun {_ _ X Y} f hf s hs ↦ by
    have h1 := h _ (T.mem_topology_iff (X := op X) (S := Sieve.generate (.ofArrows (fun i ↦ op (Y i)) fun i ↦ (f i).op)) |>.mpr
      ⟨_, inferInstance, Y, f, fun i ↦ Sieve.le_generate _ _ _ (Presieve.ofArrows.mk i), hf⟩)
    exact (Presieve.isSheafFor_arrows_iff _ _).mp ((Presieve.isSheafFor_iff_generate _).mpr h1) s
      fun i j Z a b e ↦ hs i j a.unop b.unop (congrArg Quiver.Hom.unop e)

theorem isSheaf_of_hasUniqueGluing {G : 𝒞 ⥤ Type t} (h : T.HasUniqueGluing G) : Presieve.IsSheaf T.topology (unopUnop 𝒞 ⋙ G) :=
  fun X S ⟨ι, hι, Y, f, hf, hc⟩ x hx ↦ by
    have hx' {Y Y' Z : 𝒞} (g : X.unop ⟶ Y) (g' : X.unop ⟶ Y') (hg : S g.op) (hg' : S g'.op) (a : Y ⟶ Z) (b : Y' ⟶ Z) (e : g ≫ a = g' ≫ b) :
        G.map a (x g.op hg) = G.map b (x g'.op hg') := hx a.op b.op hg hg' (congrArg Quiver.Hom.op e)
    obtain ⟨t, ht, hu⟩ := h f hc (fun i ↦ x (f i).op (hf i)) fun i j Z a b e ↦ hx' (f i) (f j) _ _ a b e
    refine ⟨t, fun Z g hg ↦ ?_, fun t' ht' ↦ hu t' fun i ↦ ht' _ (hf i)⟩
    obtain ⟨B, k, l, w, hl⟩ := T.exists_baseChange hc g.unop
    refine (h l hl (fun i ↦ G.map (l i) (x g hg)) fun i j W a b e ↦ ?_).unique (fun i ↦ ?_) fun i ↦ rfl
    · rw [← G.map_comp_apply, ← G.map_comp_apply, e]
    · refine (G.map_comp_apply g.unop (l i) t).symm.trans ((congrArg (fun m ↦ G.map m t) (w i)).symm.trans ?_)
      exact (G.map_comp_apply _ _ _).trans ((congrArg (G.map (k i)) (ht i)).trans (hx' (f i) g.unop (hf i) hg (k i) (l i) (w i)))

/-- **The sheaf condition** for the topology in terms of elements. -/
theorem isSheaf_iff_hasUniqueGluing {G : 𝒞 ⥤ Type t} : Presieve.IsSheaf T.topology (unopUnop 𝒞 ⋙ G) ↔ T.HasUniqueGluing G :=
  ⟨hasUniqueGluing_of_isSheaf, isSheaf_of_hasUniqueGluing⟩

end CoveringFamilies

end TauCeti
