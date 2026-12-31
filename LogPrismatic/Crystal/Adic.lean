/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Extension

/-!
# Rings with ideals: the quotients modulo the powers

Let `𝒪` be a functor from `𝒟` to commutative rings, with an ideal `J X` of every `𝒪 X` such that `J Y = J X · 𝒪 Y` for all maps
`X ⟶ Y`. The quotients `𝒪 X / J X ^ n` form a functor on `𝒟` for every `n`, and all of them together a functor on `𝒟 × ℕᵒᵖ`. A module
over the second functor is a compatible system of modules over the `𝒪 X / J X ^ n`. This is used in `proofs.md`, 5.7 and 5.9.

## Main definitions

* `IdealOn 𝒪`: the ideals `J X`.
* `IdealOn.truncate`, `IdealOn.level n`: the functors `(X, n) ↦ 𝒪 X / J X ^ n` and `X ↦ 𝒪 X / J X ^ n`.
* `IsAdicCoverClass J K`: maps that are faithfully flat modulo all `J ^ n`, with pushouts whose quotients modulo `J ^ n` are the tensor
  products.

## Main results

* `IsAdicCoverClass.level`, `IsAdicCoverClass.truncate`: such maps satisfy descent for modules over the quotients.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2.
-/

@[expose] public section

open CategoryTheory Opposite

namespace TauCeti

universe u v w

variable {𝒟 : Type w} [Category.{v} 𝒟]

/-- Ideals of the rings `𝒪 X` that are compatible with all maps. -/
structure IdealOn (𝒪 : 𝒟 ⥤ CommRingCat.{u}) where
  /-- The ideal of `𝒪 X`. -/
  ideal : ∀ X, Ideal (𝒪.obj X)
  map_ideal : ∀ {X Y : 𝒟} (f : X ⟶ Y), (ideal X).map (𝒪.map f).hom = ideal Y

namespace IdealOn

variable {𝒪 : 𝒟 ⥤ CommRingCat.{u}} (J : IdealOn 𝒪)

theorem map_pow {X Y : 𝒟} (f : X ⟶ Y) (n : ℕ) : (J.ideal X ^ n).map (𝒪.map f).hom = J.ideal Y ^ n := by
  rw [Ideal.map_pow, J.map_ideal]

theorem pow_le_comap {X Y : 𝒟} (f : X ⟶ Y) {m n : ℕ} (h : m ≤ n) :
    J.ideal X ^ n ≤ (J.ideal Y ^ m).comap (𝒪.map f).hom := by
  rw [← Ideal.map_le_iff_le_comap, J.map_pow]
  exact Ideal.pow_le_pow_right h

/-- The quotients `𝒪 X / J X ^ n`. -/
def truncate : 𝒟 × ℕᵒᵖ ⥤ CommRingCat.{u} where
  obj p := .of (𝒪.obj p.1 ⧸ J.ideal p.1 ^ p.2.unop)
  map {_ p'} f := CommRingCat.ofHom (Ideal.quotientMap (J.ideal p'.1 ^ p'.2.unop) (𝒪.map f.1).hom
    (J.pow_le_comap f.1 (leOfHom f.2.unop)))
  map_id _ := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦
    congrArg (Ideal.Quotient.mk _) (hom_id _ a)))
  map_comp f g := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦
    congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun (hom_comp f.1 g.1) a).symm))

/-- The quotients `𝒪 X / J X ^ n` for a fixed `n`. -/
abbrev level (n : ℕ) : 𝒟 ⥤ CommRingCat.{u} := Prod.sectL 𝒟 (op n) ⋙ J.truncate

/-- The quotient map. -/
def quot (X : 𝒟) (n : ℕᵒᵖ) : 𝒪.obj X →+* J.truncate.obj (X, n) := Ideal.Quotient.mk _

theorem quot_surjective (X : 𝒟) (n : ℕᵒᵖ) : Function.Surjective (J.quot X n) := Ideal.Quotient.mk_surjective

theorem ker_quot (X : 𝒟) (n : ℕᵒᵖ) : RingHom.ker (J.quot X n) = J.ideal X ^ n.unop := Ideal.mk_ker

theorem truncate_map_comp_quot {p p' : 𝒟 × ℕᵒᵖ} (f : p ⟶ p') :
    (J.truncate.map f).hom.comp (J.quot p.1 p.2) = (J.quot p'.1 p'.2).comp (𝒪.map f.1).hom := rfl

/-- The class of maps `(f, id)` with `f` in `K`. -/
def levelwise (K : MorphismProperty 𝒟) : MorphismProperty (𝒟 × ℕᵒᵖ) := fun p p' f ↦ K f.1 ∧ p.2 = p'.2

end IdealOn

variable {𝒪 : 𝒟 ⥤ CommRingCat.{u}}

namespace IdealOn

variable (J : IdealOn 𝒪)

/-- For every map `X ⟶ Y` and `m ≤ n` the ring `𝒪 Y / J Y ^ m` is the tensor product of `𝒪 Y / J Y ^ n` and `𝒪 X / J X ^ m`. -/
theorem isPushout_truncate_transition {X Y : 𝒟} (f : X ⟶ Y) {n m : ℕᵒᵖ} (e : n ⟶ m) :
    IsPushout (J.truncate.map (X := (X, n)) (Y := (Y, n)) ⟨f, 𝟙 n⟩) (J.truncate.map (X := (X, n)) (Y := (X, m)) ⟨𝟙 X, e⟩)
      (J.truncate.map (X := (Y, n)) (Y := (Y, m)) ⟨𝟙 Y, e⟩) (J.truncate.map (X := (X, m)) (Y := (Y, m)) ⟨f, 𝟙 m⟩) := by
  have hX : (J.quot X m) = (J.truncate.map (X := (X, n)) (Y := (X, m)) ⟨𝟙 X, e⟩).hom.comp (J.quot X n) :=
    ((J.truncate_map_comp_quot (p := (X, n)) (p' := (X, m)) ⟨𝟙 X, e⟩).trans (RingHom.ext fun a ↦
      congrArg (J.quot X m) (hom_id X a))).symm
  have hY : (J.quot Y m) = (J.truncate.map (X := (Y, n)) (Y := (Y, m)) ⟨𝟙 Y, e⟩).hom.comp (J.quot Y n) :=
    ((J.truncate_map_comp_quot (p := (Y, n)) (p' := (Y, m)) ⟨𝟙 Y, e⟩).trans (RingHom.ext fun a ↦
      congrArg (J.quot Y m) (hom_id Y a))).symm
  have hX' (x) : J.quot X m x = (J.truncate.map (X := (X, n)) (Y := (X, m)) ⟨𝟙 X, e⟩).hom (J.quot X n x) := RingHom.congr_fun hX x
  refine .mk' ?_ (fun T c c' h1 h2 ↦ ?_) fun T a b hab ↦ ?_
  · rw [← J.truncate.map_comp, ← J.truncate.map_comp]
    exact congrArg _ (Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm) (Subsingleton.elim _ _))
  · refine CommRingCat.hom_ext (RingHom.cancel_right (J.quot_surjective Y m) |>.mp ?_)
    rw [hY, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
    exact congrArg (fun k ↦ k.hom.comp (J.quot Y n)) h1
  · have h1 : ∀ y ∈ J.ideal Y ^ m.unop, a.hom (J.quot Y n y) = 0 := by
      have h2 : J.ideal Y ^ m.unop ≤ RingHom.ker (a.hom.comp (J.quot Y n)) := by
        rw [← J.map_pow f, Ideal.map_le_iff_le_comap]
        intro x hx
        have h3 := RingHom.congr_fun (congrArg (fun k ↦ k.hom.comp (J.quot X n)) hab) x
        refine h3.trans ?_
        change b.hom ((J.truncate.map (X := (X, n)) (Y := (X, m)) ⟨𝟙 X, e⟩).hom (J.quot X n x)) = 0
        rw [← hX', show J.quot X m x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      exact h2
    refine ⟨CommRingCat.ofHom (Ideal.Quotient.lift (J.ideal Y ^ m.unop) (a.hom.comp (J.quot Y n)) h1), CommRingCat.hom_ext ?_,
      CommRingCat.hom_ext ?_⟩
    · refine RingHom.cancel_right (J.quot_surjective Y n) |>.mp (RingHom.ext fun y ↦ ?_)
      change Ideal.Quotient.lift (J.ideal Y ^ m.unop) (a.hom.comp (J.quot Y n)) h1 ((J.truncate.map (X := (Y, n)) (Y := (Y, m)) ⟨𝟙 Y, e⟩).hom (J.quot Y n y)) = _
      rw [← RingHom.comp_apply, ← hY]
      rfl
    · refine RingHom.cancel_right (J.quot_surjective X m) |>.mp (RingHom.ext fun x ↦ ?_)
      have h3 := RingHom.congr_fun (congrArg (fun k ↦ k.hom.comp (J.quot X n)) hab) x
      refine h3.trans ?_
      change b.hom ((J.truncate.map (X := (X, n)) (Y := (X, m)) ⟨𝟙 X, e⟩).hom (J.quot X n x)) = _
      rw [← hX']
      rfl

end IdealOn

/-- A class of maps that are faithfully flat modulo the powers of `J` and have pushouts, which are preserved by the quotients modulo
the powers of `J`. The pushout in `𝒪` itself need not be a tensor product. -/
structure IsAdicCoverClass (J : IdealOn 𝒪) (K : MorphismProperty 𝒟) : Prop where
  faithfullyFlat : ∀ {X Y : 𝒟} (f : X ⟶ Y), K f → ∀ n, ((J.level n).map f).hom.FaithfullyFlat
  exists_isPushout : ∀ {X Y X' : 𝒟} (f : X ⟶ Y) (g : X ⟶ X'), K f → ∃ (B : 𝒟) (h : Y ⟶ B) (i : X' ⟶ B),
    IsPushout f g h i ∧ K i ∧ ∀ n, IsPushout ((J.level n).map f) ((J.level n).map g) ((J.level n).map h) ((J.level n).map i)

namespace IsAdicCoverClass

variable {J : IdealOn 𝒪} {K : MorphismProperty 𝒟} (HK : IsAdicCoverClass J K)
include HK

theorem exists_isPushout_truncate {X Y X' : 𝒟} (f : X ⟶ Y) (g : X ⟶ X') (hf : K f) : ∃ (B : 𝒟) (h : Y ⟶ B) (i : X' ⟶ B),
    IsPushout f g h i ∧ K i ∧ ∀ {n m : ℕᵒᵖ} (e : n ⟶ m),
      IsPushout (J.truncate.map (X := (X, n)) (Y := (Y, n)) ⟨f, 𝟙 n⟩) (J.truncate.map (X := (X, n)) (Y := (X', m)) ⟨g, e⟩)
        (J.truncate.map (X := (Y, n)) (Y := (B, m)) ⟨h, e⟩) (J.truncate.map (X := (X', m)) (Y := (B, m)) ⟨i, 𝟙 m⟩) := by
  obtain ⟨B, h, i, sq, hi, H⟩ := HK.exists_isPushout f g hf
  refine ⟨B, h, i, sq, hi, fun {n m} e ↦ ?_⟩
  have h1 := (J.isPushout_truncate_transition f e).paste_vert (H m.unop)
  have h2 : ∀ {Z Z' : 𝒟} (k : Z ⟶ Z'), J.truncate.map (X := (Z, n)) (Y := (Z, m)) ⟨𝟙 Z, e⟩ ≫ (J.level m.unop).map k =
      J.truncate.map (X := (Z, n)) (Y := (Z', m)) ⟨k, e⟩ := fun k ↦
    (J.truncate.map_comp _ _).symm.trans (congrArg _ (Prod.ext (Category.id_comp k) (Subsingleton.elim _ _)))
  rw [h2, h2] at h1
  exact h1

/-- Descent for modules over the quotients modulo `J ^ n`, for a fixed `n`. -/
theorem level (n : ℕ) : IsCoverClass (J.level n) K where
  faithfullyFlat f hf := HK.faithfullyFlat f hf n
  exists_isPushout f g hf := by
    obtain ⟨B, h, i, sq, hi, H⟩ := HK.exists_isPushout f g hf
    exact ⟨B, h, i, sq, hi, H n⟩

/-- Descent for compatible systems of modules over all quotients. -/
theorem truncate : IsCoverClass J.truncate (IdealOn.levelwise K) where
  faithfullyFlat {X Y} f hf := by
    obtain ⟨X, n⟩ := X
    obtain ⟨Y, m⟩ := Y
    obtain ⟨hf, h : n = m⟩ := hf
    subst h
    exact HK.faithfullyFlat f.1 hf n.unop
  exists_isPushout {X Y X'} f g hf := by
    obtain ⟨X, n⟩ := X
    obtain ⟨Y, m⟩ := Y
    obtain ⟨X', m'⟩ := X'
    obtain ⟨hf, h : n = m⟩ := hf
    subst h
    obtain ⟨f, e⟩ := f
    obtain ⟨g, e'⟩ := g
    obtain rfl : e = 𝟙 _ := Subsingleton.elim _ _
    obtain ⟨B, h, i, sq, hi, H⟩ := HK.exists_isPushout_truncate f g hf
    refine ⟨(B, m'), ⟨h, e'⟩, ⟨i, 𝟙 _⟩, .mk' ?_ (fun T c c' h1 h2 ↦ ?_) fun T a b hab ↦ ?_, ⟨hi, rfl⟩, H e'⟩
    · exact Prod.ext sq.w (Subsingleton.elim _ _)
    · exact Prod.ext (sq.hom_ext (congrArg Prod.fst h1) (congrArg Prod.fst h2)) (Subsingleton.elim _ _)
    · exact ⟨⟨sq.desc a.1 b.1 (congrArg Prod.fst hab), b.2⟩, Prod.ext (sq.inl_desc _ _ _) (Subsingleton.elim _ _),
        Prod.ext (sq.inr_desc _ _ _) (Subsingleton.elim _ _)⟩

end IsAdicCoverClass

end TauCeti
