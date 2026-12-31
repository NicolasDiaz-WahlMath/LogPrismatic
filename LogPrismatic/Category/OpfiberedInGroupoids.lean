/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.PrismsOver

/-!
# Functors that are opfibered in groupoids

A functor `U : 𝒞 ⥤ 𝒟` is *opfibered in groupoids* if every map `U X ⟶ S` lifts to a map `X ⟶ Y`, and every map of `𝒞` is
cocartesian. Then `𝒞` has those pushouts whose images exist in `𝒟`, and `U` preserves them. The example is the functor from log
prisms over a chart to prisms (`proofs.md`, 6.4 and 6.6 (a)).

## Main definitions

* `TauCeti.IsOpfiberedInGroupoids U`: the property, with lifts up to isomorphism.

## Main results

* `TauCeti.IsOpfiberedInGroupoids.isIso_iff`: `U` reflects isomorphisms.
* `TauCeti.IsOpfiberedInGroupoids.exists_isPushout`: pushouts lift along `U`.

## Tau Ceti

General category theory. Mathlib has cocartesian maps (`CategoryTheory.Functor.IsStronglyCocartesian`), but not functors for which
all maps are cocartesian. If it gets them, they replace this file.
-/

@[expose] public section

universe v v' w w'

open CategoryTheory Limits

namespace TauCeti

variable {𝒞 : Type w} [Category.{v} 𝒞] {𝒟 : Type w'} [Category.{v'} 𝒟]

/-- `U` is **opfibered in groupoids**: maps lift, up to isomorphism, and all maps of `𝒞` are cocartesian. -/
class IsOpfiberedInGroupoids (U : 𝒞 ⥤ 𝒟) : Prop where
  exists_lift : ∀ {X : 𝒞} {S : 𝒟} (g : U.obj X ⟶ S), ∃ (Y : 𝒞) (f : X ⟶ Y) (e : U.obj Y ≅ S), U.map f ≫ e.hom = g
  existsUnique_desc : ∀ {X Y Z : 𝒞} (f : X ⟶ Y) (g : X ⟶ Z) (k : U.obj Y ⟶ U.obj Z), U.map f ≫ k = U.map g →
    ∃! h : Y ⟶ Z, U.map h = k ∧ f ≫ h = g

namespace IsOpfiberedInGroupoids

variable (U : 𝒞 ⥤ 𝒟) [IsOpfiberedInGroupoids U] {X Y Z : 𝒞}

theorem hom_ext (f : X ⟶ Y) {g h : Y ⟶ Z} (H : U.map g = U.map h) (H' : f ≫ g = f ≫ h) : g = h :=
  (existsUnique_desc (U := U) f (f ≫ h) (U.map h) (U.map_comp _ _).symm).unique ⟨H, H'⟩ ⟨rfl, rfl⟩

/-- A map is an isomorphism if and only if its image is one. -/
theorem isIso_iff (f : X ⟶ Y) : IsIso f ↔ IsIso (U.map f) := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := existsUnique_desc (U := U) f (𝟙 X) (inv (U.map f)) (by simp)
  exact ⟨g, hg', hom_ext U f (by simp [hg]) (by rw [reassoc_of% hg', Category.comp_id])⟩

/-- **Pushouts lift along `U`.** -/
theorem exists_isPushout (f : X ⟶ Y) (g : X ⟶ Z) {D : 𝒟} {a : U.obj Y ⟶ D} {b : U.obj Z ⟶ D}
    (sq : IsPushout (U.map f) (U.map g) a b) :
    ∃ (W : 𝒞) (h : Y ⟶ W) (i : Z ⟶ W), IsPushout f g h i ∧ IsPushout (U.map f) (U.map g) (U.map h) (U.map i) := by
  obtain ⟨W, h, e, he⟩ := exists_lift (U := U) a
  obtain ⟨i, ⟨hi, hi'⟩, -⟩ := existsUnique_desc (U := U) g (f ≫ h) (b ≫ e.inv) (by
    rw [← Category.assoc, ← sq.w, Category.assoc, ← he]
    simp)
  have sq' : IsPushout (U.map f) (U.map g) (U.map h) (U.map i) :=
    sq.of_iso (.refl _) (.refl _) (.refl _) e.symm (by simp) (by simp) (by simp [← he]) (by simp [hi])
  refine ⟨W, h, i, isPushout_of_existsUnique hi'.symm fun T y z hyz ↦ ?_, sq'⟩
  have w : U.map f ≫ U.map y = U.map g ≫ U.map z := by rw [← U.map_comp, hyz, U.map_comp]
  obtain ⟨d, ⟨hd, hd'⟩, -⟩ := existsUnique_desc (U := U) h y (sq'.desc _ _ w) (sq'.inl_desc _ _ w)
  refine ⟨d, ⟨hd', hom_ext U g ?_ ?_⟩, fun d' ⟨h1, h2⟩ ↦ hom_ext U h (sq'.hom_ext ?_ ?_) (h1.trans hd'.symm)⟩
  · rw [U.map_comp, hd, sq'.inr_desc]
  · rw [reassoc_of% hi', hd', hyz]
  · rw [← U.map_comp, ← U.map_comp, h1, hd']
  · rw [← U.map_comp, h2, hd, sq'.inr_desc]

end IsOpfiberedInGroupoids

end TauCeti
