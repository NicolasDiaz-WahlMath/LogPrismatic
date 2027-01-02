/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.LogFamily
public import LogPrismatic.Etale.Restriction

/-!
# The category of log structures on a functor

Let `Y` be a functor from a category with étale sites to sets. We define homomorphisms of log structures on `Y` over the structure sheaf, and compare
the sections of a log structure at a point with the global sections at the images of the point.

## Main definitions

* `EtaleGeometry.LogFamily.Hom`, with the category structure on `LogFamily 𝒪 Y`.
* `EtaleGeometry.LogFamily.localEquiv`: for `t ∈ Y T` and `B` in `Et T` the sections of `𝓛_t` over `B` are the global sections of `𝓛_{t|B}`.

## Main results

* `EtaleGeometry.PrelogStructure.IsLogStructure.of_iso`: a prelog structure that is isomorphic to a log structure is one.
* `EtaleGeometry.LogFamily.localEquiv_app`: `localEquiv` is compatible with the homomorphisms of the family.

## Tau Ceti

Together with `LogPrismatic.Etale.Geometry`.
-/

@[expose] public section

universe u w

open CategoryTheory Limits

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {𝒪 : 𝒜 ⥤ CommRingCat.{u}}

open PrelogStructure

/-- A prelog structure that is isomorphic to a log structure is one. -/
theorem PrelogStructure.IsLogStructure.of_iso {X : 𝒜} {L L' : PrelogStructure 𝒪 X} (hL : L.IsLogStructure) (e : L.monoid ≅ L'.monoid)
    (he : e.hom ≫ L'.strHom = L.strHom) : L'.IsLogStructure where
  isMonoidSheaf {ι _ B C} f hf s hs := by
    obtain ⟨y, hy, hu⟩ := hL.isMonoidSheaf f hf (fun i ↦ (e.inv.app _).hom (s i)) fun i j Z a b h ↦
      (app_map_apply e.inv a (s i)).symm.trans ((congrArg (e.inv.app Z).hom (hs i j a b h)).trans (app_map_apply e.inv b (s j)))
    have h1 (Z : Et X) (x : L'.monoid.obj Z) : (e.hom.app Z).hom ((e.inv.app Z).hom x) = x :=
      congrArg (fun t : L'.monoid ⟶ L'.monoid ↦ (t.app Z).hom x) e.inv_hom_id
    have h2 (Z : Et X) (x : L.monoid.obj Z) : (e.inv.app Z).hom ((e.hom.app Z).hom x) = x :=
      congrArg (fun t : L.monoid ⟶ L.monoid ↦ (t.app Z).hom x) e.hom_inv_id
    refine ⟨(e.hom.app B).hom y, fun i ↦ ?_, fun z hz ↦ ?_⟩
    · exact (app_map_apply e.hom (f i) y).symm.trans ((congrArg (e.hom.app _).hom (hy i)).trans (h1 _ _))
    · rw [← hu ((e.inv.app B).hom z) fun i ↦ (app_map_apply e.inv (f i) z).symm.trans (congrArg (e.inv.app _).hom (hz i)), h1]
  isLogRing B := by
    let e' : L'.monoid.obj B ≃* L.monoid.obj B := ((e.app B).symm).commMonCatIsoToMulEquiv
    have h1 : L'.str B = (L.str B).comp e'.toMonoidHom := MonoidHom.ext fun x ↦ by
      refine Eq.trans ?_ (str_app_of_comp_strHom he B _)
      exact congrArg (L'.str B) (congrArg (fun t : L'.monoid ⟶ L'.monoid ↦ (t.app B).hom x) e.inv_hom_id).symm
    rw [h1]
    exact (hL.isLogRing B).comp_mulEquiv e'

namespace LogFamily

variable {Y : 𝒜 ⥤ Type w}

/-- **Homomorphisms of log structures on `Y`**: homomorphisms over the structure sheaf for all points, compatible with the maps. -/
@[ext]
structure Hom (𝓛 𝓛' : LogFamily 𝒪 Y) where
  /-- The homomorphism at a point. -/
  app {X : 𝒜} (y : Y.obj X) : (𝓛.log y).monoid ⟶ (𝓛'.log y).monoid
  app_strHom {X : 𝒜} (y : Y.obj X) : app y ≫ (𝓛'.log y).strHom = (𝓛.log y).strHom
  naturality {X X' : 𝒜} (f : X ⟶ X') {y : Y.obj X} {y' : Y.obj X'} (h : Y.map f y = y') : (𝓛.map f h).postcomp (app y') = (𝓛'.map f h).precomp (app y)

instance : Category (LogFamily 𝒪 Y) where
  Hom := Hom
  id 𝓛 := ⟨fun _ ↦ 𝟙 _, fun _ ↦ Category.id_comp _, fun _ _ _ _ ↦ rfl⟩
  comp φ ψ := {
    app y := φ.app y ≫ ψ.app y
    app_strHom y := by rw [Category.assoc, ψ.app_strHom, φ.app_strHom]
    naturality {X X'} f {y y'} h := (congrArg (fun t : HomOver f _ _ ↦ t.postcomp (ψ.app y')) (φ.naturality f h)).trans
      (congrArg (fun t : HomOver f _ _ ↦ t.precomp (φ.app y)) (ψ.naturality f h)) }
  id_comp φ := Hom.ext (by funext X y; exact Category.id_comp (φ.app y))
  comp_id φ := Hom.ext (by funext X y; exact Category.comp_id (φ.app y))
  assoc φ ψ χ := Hom.ext (by funext X y; exact Category.assoc _ _ _)

@[ext]
theorem hom_ext {𝓛 𝓛' : LogFamily 𝒪 Y} {φ ψ : 𝓛 ⟶ 𝓛'} (h : ∀ {X : 𝒜} (y : Y.obj X), Hom.app φ y = Hom.app ψ y) : φ = ψ :=
  Hom.ext (by funext X y; exact h y)

theorem id_app (𝓛 : LogFamily 𝒪 Y) {X : 𝒜} (y : Y.obj X) : Hom.app (𝟙 𝓛) y = 𝟙 _ := rfl

theorem comp_app {𝓛 𝓛' 𝓛'' : LogFamily 𝒪 Y} (φ : 𝓛 ⟶ 𝓛') (ψ : 𝓛' ⟶ 𝓛'') {X : 𝒜} (y : Y.obj X) : Hom.app (φ ≫ ψ) y = Hom.app φ y ≫ Hom.app ψ y := rfl

theorem Hom.naturality_apply {𝓛 𝓛' : LogFamily 𝒪 Y} (φ : Hom 𝓛 𝓛') {X X' : 𝒜} (f : X ⟶ X') {y : Y.obj X} {y' : Y.obj X'} (h : Y.map f y = y')
    {B : Et X} {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = f ≫ ofBase B') (x : (𝓛.log y).monoid.obj B) :
    ((φ.app y').app B').hom ((𝓛.map f h).app k w x) = (𝓛'.map f h).app k w (((φ.app y).app B).hom x) :=
  congrArg (fun t : HomOver f (𝓛.log y).monoid (𝓛'.log y').monoid ↦ t.app k w x) (φ.naturality f h)

section Local

variable (𝓛 : LogFamily 𝒪 Y) {T T' : 𝒜} {t : Y.obj T} {t' : Y.obj T'}

instance isIso_retr (X : 𝒜) : IsIso (retr X) := ⟨ofBase (self X), retr_ofBase X, ofBase_retr X⟩

instance isIso_ofBase_self (X : 𝒜) : IsIso (ofBase (self X)) := ⟨retr X, ofBase_retr X, retr_ofBase X⟩

instance isIso_selfMap {X X' : 𝒜} (g : X ⟶ X') [IsIso g] : IsIso (selfMap g) := by
  unfold selfMap
  infer_instance

/-- For `t ∈ Y T` and `B` in `Et T` the sections of `𝓛_t` over `B` are the global sections of `𝓛_{t|B}`. -/
noncomputable def localEquiv (t : Y.obj T) (B : Et T) :
    (𝓛.log t).monoid.obj B ≃* (𝓛.log (Y.map (ofBase B) t)).monoid.obj (self ((incl T).obj B)) :=
  MulEquiv.ofBijective ((𝓛.map (ofBase B) rfl).app (ofBase (self _)) rfl)
    ((isInverseImage_iff_bijective (isEt_ofBase B) (𝓛.isLogStructure _) (𝓛.isLogStructure _) (𝓛.isInverseImage _ _).isOver).mp
      (𝓛.isInverseImage _ _) _ _ inferInstance)

theorem localEquiv_apply (t : Y.obj T) (B : Et T) (x : (𝓛.log t).monoid.obj B) :
    𝓛.localEquiv t B x = (𝓛.map (ofBase B) rfl).app (ofBase (self _)) rfl x := rfl

theorem localEquiv_app {g : T ⟶ T'} (ht : Y.map g t = t') {B : Et T} {B' : Et T'} (k : (incl T).obj B ⟶ (incl T').obj B')
    (w : ofBase B ≫ k = g ≫ ofBase B') (hk : Y.map k (Y.map (ofBase B) t) = Y.map (ofBase B') t') (x : (𝓛.log t).monoid.obj B) :
    𝓛.localEquiv t' B' ((𝓛.map g ht).app k w x) = (𝓛.map k hk).sections (𝓛.localEquiv t B x) := by
  have h1 : Y.map (g ≫ ofBase B') t = Y.map (ofBase B') t' := by rw [Y.map_comp_apply, ht]
  have h2 := 𝓛.isComp (f := g) (f' := ofBase B') rfl ht rfl h1 k (ofBase (self _)) w rfl (by rw [← Category.assoc, w]) x
  have h3 := 𝓛.isComp (f := ofBase B) (f' := k) w rfl hk h1 (ofBase (self _)) (selfMap k) rfl (ofBase_selfMap k) (by
    rw [ofBase_selfMap, ← Category.assoc, w]) x
  rw [localEquiv_apply, localEquiv_apply, ← h2]
  exact (HomOver.app_congr _ (ofBase_selfMap k).symm _ x).trans h3

theorem localEquiv_map {B C : Et T} (f : B ⟶ C) (hf : Y.map ((incl T).map f) (Y.map (ofBase B) t) = Y.map (ofBase C) t) (x : (𝓛.log t).monoid.obj B) :
    𝓛.localEquiv t C (((𝓛.log t).monoid.map f).hom x) = (𝓛.map ((incl T).map f) hf).sections (𝓛.localEquiv t B x) := by
  rw [← 𝓛.localEquiv_app (Y.map_id_apply T t) ((incl T).map f) (HomOver.ofBase_map_id f) hf, 𝓛.map_id, HomOver.id_app]

theorem localEquiv_hom {𝓛 𝓛' : LogFamily 𝒪 Y} (φ : 𝓛 ⟶ 𝓛') (B : Et T) (x : (𝓛.log t).monoid.obj B) :
    𝓛'.localEquiv t B (((Hom.app φ t).app B).hom x) = ((Hom.app φ _).app _).hom (𝓛.localEquiv t B x) :=
  (Hom.naturality_apply φ _ _ _ _ x).symm

theorem str_localEquiv (B : Et T) (x : (𝓛.log t).monoid.obj B) :
    (𝓛.log _).str _ (𝓛.localEquiv t B x) = (𝒪.map (ofBase (self _))).hom ((𝓛.log t).str B x) := (𝓛.isInverseImage _ _).isOver _ _ x

end Local

end LogFamily

end EtaleGeometry

end TauCeti
