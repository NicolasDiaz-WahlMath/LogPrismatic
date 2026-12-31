/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.LogStructure

/-!
# Change of charts of log structures

Let `f : P → Q` be a homomorphism of monoids over `𝒪(X)`. If the map from the associated log rings of `P` to those of `Q` is locally
bijective on the étale site of `X`, then homomorphisms and charts from `Q` to a log structure are the same as homomorphisms and charts
from `P` (`proofs.md`, 8.5 (d) and step 2 of 8.11).

## Main definitions

* `EtaleGeometry.PrelogStructure.constMap`: the map of the associated log rings.

## Main results

* `EtaleGeometry.PrelogStructure.isChart_comp_iff`: charts.
* `EtaleGeometry.PrelogStructure.eq_of_comp_eq`, `EtaleGeometry.PrelogStructure.exists_extension`: homomorphisms.

## Tau Ceti

Together with `LogPrismatic.Etale.Geometry`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜]

namespace EtaleGeometry

section

variable {X : 𝒜} {F G F' : Et X ⥤ CommMonCat.{u}} {η : F ⟶ G}

/-- Maps to a sheaf are determined after a locally bijective map. -/
theorem natTrans_ext (hη : IsLocallyBijective (covers X) η) (hF' : IsMonoidSheaf (covers X) F') {a b : G ⟶ F'} (h : η ≫ a = η ≫ b) :
    a = b := by
  have h1 (c : G ⟶ F') : (HomOver.ofNatTrans c).precomp η = HomOver.ofNatTrans (η ≫ c) := rfl
  have h2 := (HomOver.existsUnique_extend hη hF' (HomOver.ofNatTrans (η ≫ a))).unique (h1 a) ((h1 b).trans (congrArg _ h.symm))
  rw [← HomOver.toNatTrans_ofNatTrans a, h2, HomOver.toNatTrans_ofNatTrans]

/-- Maps to a sheaf extend along locally bijective maps. -/
theorem exists_natTrans (hη : IsLocallyBijective (covers X) η) (hF' : IsMonoidSheaf (covers X) F') (a : F ⟶ F') : ∃ b : G ⟶ F', η ≫ b = a := by
  obtain ⟨t, ht, -⟩ := HomOver.existsUnique_extend hη hF' (HomOver.ofNatTrans a)
  refine ⟨t.toNatTrans, ?_⟩
  have h1 : (HomOver.ofNatTrans (η ≫ t.toNatTrans)) = HomOver.ofNatTrans a :=
    (congrArg (fun k ↦ HomOver.precomp η k) (HomOver.ofNatTrans_toNatTrans t)).trans ht
  rw [← HomOver.toNatTrans_ofNatTrans (η ≫ _), h1, HomOver.toNatTrans_ofNatTrans]

end

namespace PrelogStructure

variable {𝒪 : 𝒜 ⥤ CommRingCat.{u}} {X : 𝒜} {P Q : Type u} [CommMonoid P] [CommMonoid Q]
  {φ : P →* 𝒪.obj X} {φ' : Q →* 𝒪.obj X} {f : P →* Q} (w : φ'.comp f = φ)

include w in
theorem const_str_comp (B : Et X) : ((const φ').str B).comp f = (MonoidHom.id _).comp ((const φ).str B) :=
  MonoidHom.ext fun x ↦ congrArg (𝒪.map (ofBase B)).hom (DFunLike.congr_fun w x)

/-- The map of the associated log rings that is induced by a homomorphism of prelog rings. -/
noncomputable def constMap : (const φ).logify.monoid ⟶ (const φ').logify.monoid where
  app B := CommMonCat.ofHom (Logification.map (.id _) f (const_str_comp w B))
  naturality B C k := by
    refine CommMonCat.hom_ext (Logification.hom_ext_of_isLogRing ((const φ').isLogRing_logify C) (f := (𝒪.map ((incl X).map k)).hom.toMonoidHom)
      (MonoidHom.ext fun x ↦ ?_) (MonoidHom.ext fun x ↦ ?_) (MonoidHom.ext fun x ↦ ?_))
    · exact (Logification.toRing_map ..).trans ((const φ).logify.str_map k x)
    · exact ((const φ').logify.str_map k _).trans (congrArg _ (Logification.toRing_map ..))
    · refine (congrArg _ (Logification.map_of ..)).trans ((Logification.map_of ..).trans ?_)
      exact ((congrArg ((const φ').logify.monoid.map k).hom (Logification.map_of ..)).trans (Logification.map_of ..)).symm

theorem constMap_strHom : constMap w ≫ (const φ').logify.strHom = (const φ).logify.strHom := by
  ext B x
  exact Logification.toRing_map (α := (const φ).str B) (β := (const φ').str B) ..

theorem constMap_of (B : Et X) (x : P) :
    ((constMap w).app B).hom (Logification.of ((const φ).str B) x) = Logification.of ((const φ').str B) (f x) := Logification.map_of ..

section

variable {L : PrelogStructure 𝒪 X} (hL : L.IsLogStructure)

theorem constMap_constHom {ψ : Q →* L.monoid.obj (self X)} (h : ∀ x, L.str (self X) (ψ x) = toSelf X (φ' x))
    (h' : ∀ x, L.str (self X) (ψ.comp f x) = toSelf X (φ x)) : constMap w ≫ constHom hL ψ h = constHom hL (ψ.comp f) h' := by
  ext B x
  refine DFunLike.congr_fun (Logification.hom_ext_of_isLogRing (hL.isLogRing B) (α := (const φ).str B) (f := .id _)
    (g := ((constMap w ≫ constHom hL ψ h).app B).hom) (MonoidHom.ext fun x ↦ ?_) (MonoidHom.ext (str_constHom hL _ h' B))
      (MonoidHom.ext fun m ↦ ?_)) x
  · exact (str_constHom hL ψ h B _).trans (Logification.toRing_map ..)
  · exact (congrArg _ (constMap_of w B m)).trans ((constHom_of ..).trans (constHom_of hL (ψ.comp f) h' B m).symm)

theorem IsChart.congr {φ₁ : P →* 𝒪.obj X} {ψ ψ₁ : P →* L.monoid.obj (self X)} {h : ∀ x, L.str (self X) (ψ x) = toSelf X (φ x)}
    (H : IsChart hL ψ h) (e : φ = φ₁) (e' : ψ = ψ₁) (h₁ : ∀ x, L.str (self X) (ψ₁ x) = toSelf X (φ₁ x)) : IsChart hL ψ₁ h₁ := by
  subst e e'
  exact H

variable (H : IsLocallyBijective (covers X) (constMap w))
include H hL

/-- **Change of charts**: `Q → L(X)` is a chart if and only if `P → Q → L(X)` is one (`proofs.md`, step 2 of 8.11). -/
theorem isChart_comp_iff {ψ : Q →* L.monoid.obj (self X)} (h : ∀ x, L.str (self X) (ψ x) = toSelf X (φ' x))
    (h' : ∀ x, L.str (self X) (ψ.comp f x) = toSelf X (φ x)) : IsChart hL (ψ.comp f) h' ↔ IsChart hL ψ h := by
  rw [IsChart, IsChart, ← constMap_constHom w hL h h']
  exact ⟨H.of_comp, H.comp⟩

/-- Homomorphisms from `Q` to the global sections of a log structure are determined on `P`. -/
theorem eq_of_comp_eq {ψ ψ' : Q →* L.monoid.obj (self X)} (h : ∀ x, L.str (self X) (ψ x) = toSelf X (φ' x))
    (h' : ∀ x, L.str (self X) (ψ' x) = toSelf X (φ' x)) (e : ψ.comp f = ψ'.comp f) : ψ = ψ' := by
  have h₀ (x : P) : L.str (self X) (ψ.comp f x) = toSelf X (φ x) := (h (f x)).trans (congrArg _ (DFunLike.congr_fun w x))
  have h₀' (x : P) : L.str (self X) (ψ'.comp f x) = toSelf X (φ x) := (h' (f x)).trans (congrArg _ (DFunLike.congr_fun w x))
  have h1 : constHom hL ψ h = constHom hL ψ' h' := natTrans_ext H hL.isMonoidSheaf (by
    rw [constMap_constHom w hL h h₀, constMap_constHom w hL h' h₀']
    congr 1)
  exact MonoidHom.ext fun x ↦ (constSections_constHom hL ψ h x).symm.trans
    ((congrArg (fun k ↦ constSections k x) h1).trans (constSections_constHom hL ψ' h' x))

/-- Homomorphisms from `P` to the global sections of a log structure extend to `Q`. -/
theorem exists_extension [IsEtaleSheaf 𝒪] (ψ : P →* L.monoid.obj (self X)) (h : ∀ x, L.str (self X) (ψ x) = toSelf X (φ x)) :
    ∃ ψ' : Q →* L.monoid.obj (self X), ψ'.comp f = ψ ∧ ∀ x, L.str (self X) (ψ' x) = toSelf X (φ' x) := by
  obtain ⟨b, hb⟩ := exists_natTrans H hL.isMonoidSheaf (constHom hL ψ h)
  have h1 : b ≫ L.strHom = (const φ').logify.strHom := natTrans_ext H (isMonoidSheaf_ringMonoid 𝒪) (by
    rw [← Category.assoc, hb, constMap_strHom]
    ext B x
    exact str_constHom hL ψ h B x)
  refine ⟨constSections b, MonoidHom.ext fun x ↦ ?_, fun x ↦ ?_⟩
  · refine (congrArg (b.app (self X)).hom (constMap_of w (self X) x)).symm.trans (Eq.trans ?_ (constSections_constHom hL ψ h x))
    exact congrArg (fun k : (const φ).logify.monoid ⟶ L.monoid ↦ constSections k x) hb
  · refine (congrArg (fun k : (const φ').logify.monoid ⟶ ringMonoid 𝒪 X ↦ (k.app (self X)).hom (Logification.of _ x)) h1).trans ?_
    exact (Logification.toRing_of (α := (const φ').str (self X)) x).trans (const_str_self φ' x)

end

end PrelogStructure

end EtaleGeometry

end TauCeti
