/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.Restriction
public import Mathlib.CategoryTheory.Elements

/-!
# Étale points of a functor

Let `𝒜` be a category with étale sites, for example the affine formal schemes, and let `Y` be a functor from `𝒜` to sets. We think of `Y` as a
space and of the elements `s ∈ Y S` as maps `S → Y`. The étale maps `S → Y` form the *affine étale site* of `Y`. For a functor `Y` there is no good
definition of étale maps in general, so they are given as data: a class of points, called *étale points*, with the properties of étale
maps that are needed for inverse images of sheaves (`proofs.md`, 11.13). For a formal scheme they are the étale maps from affine formal schemes.

## Main definitions

* `EtaleGeometry.IsEtaleCover c`: étale covers of an object of `𝒜`.
* `EtaleGeometry.EtalePoints Y`: a class of étale points.
* `EtaleGeometry.EtalePoints.Site`: the category of étale points.
* `EtaleGeometry.EtalePoints.under z : Et S ⥤ 𝔼.Site` for an étale point `z = (S, s)`.

## Tau Ceti

Together with `LogPrismatic.Etale.Geometry`.
-/

@[expose] public section

universe u w

open CategoryTheory

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜]

/-! ### Étale covers -/

/-- **Étale covers** of `T`: finite families of étale maps that are jointly surjective. -/
structure IsEtaleCover {T : 𝒜} {ι : Type} {C : ι → 𝒜} (c : ∀ i, T ⟶ C i) : Prop where
  isEt (i : ι) : isEt (c i)
  eq_top (J : Ideal (red.obj T)) (hJ : ∀ i, J.map (red.map (c i)).hom = ⊤) : J = ⊤

/-- The members of an étale cover of an object of `Et T` are objects of `Et T`. -/
theorem IsEtaleCover.exists_isCovering {T : 𝒜} {B : Et T} {ι : Type} [Finite ι] {C : ι → 𝒜} {c : ∀ i, (incl T).obj B ⟶ C i} (hc : IsEtaleCover c) :
    ∃ (D : ι → Et T) (f : ∀ i, B ⟶ D i) (e : ∀ i, (incl T).obj (D i) ≅ C i), (covers T).IsCovering f ∧ ∀ i, (incl T).map (f i) ≫ (e i).hom = c i := by
  choose D f e he using fun i ↦ exists_map (c i) (hc.isEt i)
  refine ⟨D, f, e, (isCovering_iff _).mpr fun J hJ ↦ hc.eq_top J fun i ↦ ?_, he⟩
  rw [← he, red.map_comp, CommRingCat.hom_comp, ← Ideal.map_map, hJ, Ideal.map_top]

theorem isEtaleCover_of_isCovering {T : 𝒜} {B : Et T} {ι : Type} [Finite ι] {C : ι → Et T} {f : ∀ i, B ⟶ C i} (hf : (covers T).IsCovering f) :
    IsEtaleCover fun i ↦ (incl T).map (f i) := ⟨fun i ↦ isEt_map (f i), (isCovering_iff _).mp hf⟩

/-- The base change of an étale cover. -/
theorem IsEtaleCover.exists_isPushout {T T' : 𝒜} (g : T ⟶ T') {ι : Type} [Finite ι] {C : ι → 𝒜} {c : ∀ i, T ⟶ C i} (hc : IsEtaleCover c) :
    ∃ (C' : ι → 𝒜) (c' : ∀ i, T' ⟶ C' i) (h : ∀ i, C i ⟶ C' i), IsEtaleCover c' ∧ ∀ i, IsPushout (c i) g (h i) (c' i) := by
  choose C' h c' sq h1 h2 using fun i ↦ EtaleGeometry.exists_isPushout (hc.isEt i) g
  exact ⟨C', c', h, ⟨h1, fun J hJ ↦ ideal_eq_top_of_isPushout h2 (faithfullyFlat_pi _
    (fun i ↦ (RingHom.Etale.iff_flat_and_formallyUnramified.mp (isEt_red (hc.isEt i))).1) hc.eq_top) hJ⟩, sq⟩

/-! ### Étale points -/

/-- **A class of étale points** of a functor `Y`: points that behave like étale maps to `Y`. The first two conditions say that étale maps can be
composed, and that maps between étale points are étale. The last three say that the étale points through which a given point `t` factors form
a filtered category, étale locally on the source of `t`. -/
structure EtalePoints (Y : 𝒜 ⥤ Type w) where
  /-- The point is étale. -/
  mem {S : 𝒜} : Y.obj S → Prop
  mem_map {S S' : 𝒜} {f : S ⟶ S'} (hf : isEt f) {s : Y.obj S} (hs : mem s) : mem (Y.map f s)
  isEt {S S' : 𝒜} {f : S ⟶ S'} {s : Y.obj S} (hs : mem s) (hs' : mem (Y.map f s)) : isEt f
  /-- Every point factors through an étale point, étale locally. -/
  exists_point {T : 𝒜} (t : Y.obj T) : ∃ (ι : Type) (_ : Finite ι) (C : ι → 𝒜) (c : ∀ i, T ⟶ C i), IsEtaleCover c ∧
    ∀ i, ∃ (S : 𝒜) (s : Y.obj S) (a : S ⟶ C i), mem s ∧ Y.map a s = Y.map (c i) t
  /-- Two such factorizations factor through a third one, étale locally. -/
  exists_common {T S₁ S₂ : 𝒜} {s₁ : Y.obj S₁} {s₂ : Y.obj S₂} (h₁ : mem s₁) (h₂ : mem s₂) (a₁ : S₁ ⟶ T) (a₂ : S₂ ⟶ T)
    (h : Y.map a₁ s₁ = Y.map a₂ s₂) : ∃ (ι : Type) (_ : Finite ι) (C : ι → 𝒜) (c : ∀ i, T ⟶ C i), IsEtaleCover c ∧
      ∀ i, ∃ (S : 𝒜) (b₁ : S₁ ⟶ S) (b₂ : S₂ ⟶ S) (a : S ⟶ C i), mem (Y.map b₁ s₁) ∧ Y.map b₁ s₁ = Y.map b₂ s₂ ∧ b₁ ≫ a = a₁ ≫ c i ∧
        b₂ ≫ a = a₂ ≫ c i
  /-- Two maps between étale points that become equal over `t` are equalized, étale locally. -/
  exists_equalizer {T S₁ S₂ : 𝒜} {s₁ : Y.obj S₁} {f g : S₁ ⟶ S₂} (h₁ : mem s₁) (h₂ : mem (Y.map f s₁)) (hfg : Y.map f s₁ = Y.map g s₁) (a : S₂ ⟶ T)
    (h : f ≫ a = g ≫ a) : ∃ (ι : Type) (_ : Finite ι) (C : ι → 𝒜) (c : ∀ i, T ⟶ C i), IsEtaleCover c ∧
      ∀ i, ∃ (S : 𝒜) (b : S₂ ⟶ S) (a' : S ⟶ C i), TauCeti.EtaleGeometry.isEt b ∧ f ≫ b = g ≫ b ∧ b ≫ a' = a ≫ c i

namespace EtalePoints

variable {Y : 𝒜 ⥤ Type w} (𝔼 : EtalePoints Y)

/-- **The affine étale site** of `Y`: the category of étale points. A map `(S, s) ⟶ (S', s')` is a map `S ⟶ S'` in `𝒜` that sends `s` to `s'`. -/
abbrev Site : Type _ := ObjectProperty.FullSubcategory fun z : Y.Elements ↦ 𝔼.mem z.val

variable {𝔼}

/-- The étale point given by an element of `Y S`. -/
abbrev Site.mk {S : 𝒜} (s : Y.obj S) (hs : 𝔼.mem s) : 𝔼.Site := ⟨Y.elementsMk S s, hs⟩

/-- The source of an étale point. -/
abbrev Site.src (z : 𝔼.Site) : 𝒜 := z.obj.obj

/-- The point. -/
abbrev Site.pt (z : 𝔼.Site) : Y.obj z.src := z.obj.val

/-- The map of sources. -/
abbrev Site.base {z z' : 𝔼.Site} (f : z ⟶ z') : z.src ⟶ z'.src := f.hom.hom

theorem Site.map_pt {z z' : 𝔼.Site} (f : z ⟶ z') : Y.map (Site.base f) z.pt = z'.pt := f.hom.map_val

/-- Maps of étale points. -/
@[reducible] def Site.homMk {z z' : 𝔼.Site} (f : z.src ⟶ z'.src) (h : Y.map f z.pt = z'.pt) : z ⟶ z' := ObjectProperty.homMk (Functor.Elements.homMk f h)

theorem Site.base_homMk {z z' : 𝔼.Site} (f : z.src ⟶ z'.src) (h : Y.map f z.pt = z'.pt) : Site.base (Site.homMk f h) = f := rfl

theorem Site.hom_ext {z z' : 𝔼.Site} {f g : z ⟶ z'} (h : Site.base f = Site.base g) : f = g :=
  ObjectProperty.hom_ext _ (Functor.Elements.Hom.ext h)

theorem Site.base_comp {z z' z'' : 𝔼.Site} (f : z ⟶ z') (g : z' ⟶ z'') : Site.base (f ≫ g) = Site.base f ≫ Site.base g := rfl

theorem Site.base_id (z : 𝔼.Site) : Site.base (𝟙 z) = 𝟙 z.src := rfl

theorem Site.isEt_base {z z' : 𝔼.Site} (f : z ⟶ z') : TauCeti.EtaleGeometry.isEt (Site.base f) :=
  𝔼.isEt z.property ((Site.map_pt f).symm ▸ z'.property)

/-- **The objects that are étale over an étale point** are étale points. -/
@[reducible] def under (z : 𝔼.Site) : Et z.src ⥤ 𝔼.Site where
  obj B := .mk (Y.map (ofBase B) z.pt) (𝔼.mem_map (isEt_ofBase B) z.property)
  map f := Site.homMk ((incl _).map f) ((Y.map_comp_apply _ _ _).symm.trans (congrArg (fun k ↦ Y.map k z.pt) (ofBase_map f)))
  map_id B := Site.hom_ext ((incl _).map_id B)
  map_comp f g := Site.hom_ext ((incl _).map_comp f g)

/-- The structure map of an object of `Et S`, as a map of étale points. -/
def toUnder (z : 𝔼.Site) (B : Et z.src) : z ⟶ (under z).obj B := Site.homMk (ofBase B) rfl

theorem toUnder_map (z : 𝔼.Site) {B C : Et z.src} (f : B ⟶ C) : toUnder z B ≫ (under z).map f = toUnder z C := Site.hom_ext (ofBase_map f)

/-- Every map of étale points comes from an object of `Et S`. -/
theorem exists_under {z z' : 𝔼.Site} (f : z ⟶ z') : ∃ (B : Et z.src) (e : (under z).obj B ≅ z'), toUnder z B ≫ e.hom = f := by
  obtain ⟨B, e, he⟩ := exists_over (Site.base f) (Site.isEt_base f)
  have h1 : Y.map e.hom (Y.map (ofBase B) z.pt) = z'.pt :=
    (Y.map_comp_apply _ _ _).symm.trans ((congrArg (fun k ↦ Y.map k z.pt) he).trans (Site.map_pt f))
  have h2 : Y.map e.inv z'.pt = Y.map (ofBase B) z.pt := by
    rw [← h1, ← Y.map_comp_apply, e.hom_inv_id, Y.map_id_apply]
  exact ⟨B, ⟨Site.homMk e.hom h1, Site.homMk e.inv h2, Site.hom_ext e.hom_inv_id, Site.hom_ext e.inv_hom_id⟩, Site.hom_ext he⟩

end EtalePoints

end EtaleGeometry

end TauCeti
