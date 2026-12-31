/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.CompletedAlgebra
public import TauCeti.RingTheory.DeltaRing.TensorProduct
public import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Category.Ring.LinearAlgebra

/-!
# Pushouts of bounded prisms along flat maps

Let `(A, I) → (B, I B)` be a flat map and `(A, I) → (C, I C)` any map of bounded prisms, and let `K = (p) + I`. The `K`-adic
completion `D` of `B ⊗ C` over `A` gives a bounded prism `(D, I D)`, which is the pushout. This is `proofs.md`, 5.3 (b). The
reduction of `D` modulo `K ^ n` is the tensor product of the reductions.

## Main results

* `TauCeti.isPushout_quotientMap`: reductions of a completed pushout of rings.
* `TauCeti.Prism.Hom.exists_pushout`: the pushout of bounded prisms.

## Tau Ceti

Roadmap PrismaticCohomology, §1.1.
-/

public section

universe u

open CategoryTheory TauCeti.DerivedDeRham

open scoped TensorProduct

namespace TauCeti

/-- A commutative square with the universal property is a pushout. -/
theorem isPushout_of_existsUnique {𝒞 : Type*} [Category* 𝒞] {X Y Z P : 𝒞} {f : X ⟶ Y} {g : X ⟶ Z} {i : Y ⟶ P} {j : Z ⟶ P}
    (w : f ≫ i = g ≫ j) (h : ∀ (T : 𝒞) (a : Y ⟶ T) (b : Z ⟶ T), f ≫ a = g ≫ b → ∃! l : P ⟶ T, i ≫ l = a ∧ j ≫ l = b) :
    IsPushout f g i j := by
  choose l hl hl' using h
  exact ⟨⟨w⟩, ⟨Limits.PushoutCocone.IsColimit.mk w (fun s ↦ l _ s.inl s.inr s.condition)
    (fun s ↦ (hl _ _ _ s.condition).1) (fun s ↦ (hl _ _ _ s.condition).2) fun s m h1 h2 ↦ hl' _ _ _ s.condition m ⟨h1, h2⟩⟩⟩

/-- **Reductions of a completed pushout.** Let `E` be the pushout of `B` and `C` over `A`, and `q : E → D` a map such that
`E → E / L E` factors through `D` and `E → D / L D` is surjective, for an ideal `L` of `A`. Then `D / L D` is the pushout of
`B / L B` and `C / L C` over `A / L`. -/
theorem isPushout_quotientMap {A B C D E : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    {f : A →+* B} {g : A →+* C} {i' : B →+* E} {j' : C →+* E}
    (hE : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom i') (CommRingCat.ofHom j'))
    {i : B →+* D} {j : C →+* D} (q : E →+* D) (hi : q.comp i' = i) (hj : q.comp j' = j) {LA : Ideal A} {LB : Ideal B}
    {LC : Ideal C} {LD : Ideal D} (hf : LA ≤ LB.comap f) (hg : LA ≤ LC.comap g) (hi' : LB ≤ LD.comap i)
    (hj' : LC ≤ LD.comap j) (hD : LD = LA.map (i.comp f)) (r : D →+* E ⧸ LA.map (i'.comp f))
    (hr : r.comp q = Ideal.Quotient.mk _) (hq : ∀ d, ∃ e, d - q e ∈ LD) :
    IsPushout (CommRingCat.ofHom (Ideal.quotientMap LB f hf)) (CommRingCat.ofHom (Ideal.quotientMap LC g hg))
      (CommRingCat.ofHom (Ideal.quotientMap LD i hi')) (CommRingCat.ofHom (Ideal.quotientMap LD j hj')) := by
  have hw : i'.comp f = j'.comp g := congrArg CommRingCat.Hom.hom hE.w
  have hw' : i.comp f = j.comp g := by rw [← hi, ← hj, RingHom.comp_assoc, hw, RingHom.comp_assoc]
  refine isPushout_of_existsUnique (by ext x; exact congrArg (Ideal.Quotient.mk LD) (RingHom.congr_fun hw' x))
    fun T a b hab ↦ ?_
  let a' : B →+* T := a.hom.comp (Ideal.Quotient.mk LB)
  let b' : C →+* T := b.hom.comp (Ideal.Quotient.mk LC)
  have hab' : a'.comp f = b'.comp g := RingHom.ext fun x ↦
    congrArg (fun h ↦ h.hom (Ideal.Quotient.mk LA x)) hab
  have hab'' : CommRingCat.ofHom f ≫ CommRingCat.ofHom a' = CommRingCat.ofHom g ≫ CommRingCat.ofHom b' :=
    CommRingCat.hom_ext hab'
  let e : E →+* T := (hE.desc (CommRingCat.ofHom a') (CommRingCat.ofHom b') hab'').hom
  have he1 : e.comp i' = a' := congrArg CommRingCat.Hom.hom (hE.inl_desc _ _ hab'')
  have he2 : e.comp j' = b' := congrArg CommRingCat.Hom.hom (hE.inr_desc _ _ hab'')
  let e' : E ⧸ LA.map (i'.comp f) →+* T := Ideal.Quotient.lift _ e fun x hx ↦ by
    have h : LA.map (i'.comp f) ≤ RingHom.ker e := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
      have h1 : e (i' (f x)) = a.hom (Ideal.Quotient.mk LB (f x)) := RingHom.congr_fun he1 (f x)
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, h1, Ideal.Quotient.eq_zero_iff_mem.mpr (show f x ∈ LB from hf hx), map_zero]
    exact h hx
  have hrq (x : E) : r (q x) = Ideal.Quotient.mk _ x := RingHom.congr_fun hr x
  let d : D ⧸ LD →+* T := Ideal.Quotient.lift _ (e'.comp r) fun x hx ↦ by
    have h : LD ≤ RingHom.ker (e'.comp r) := hD ▸ Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
      have h1 : i (f x) = q (i' (f x)) := (RingHom.congr_fun hi (f x)).symm
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, h1, hrq,
        Ideal.Quotient.eq_zero_iff_mem.mpr (show i' (f x) ∈ _ from Ideal.mem_map_of_mem (i'.comp f) hx), map_zero]
    exact h hx
  have hd (x : E) : d (Ideal.Quotient.mk LD (q x)) = e x := by
    change e' (r (q x)) = e x
    rw [hrq]
    rfl
  refine ⟨CommRingCat.ofHom d, ⟨?_, ?_⟩, fun l ⟨h1, h2⟩ ↦ ?_⟩
  · ext x
    change d (Ideal.Quotient.mk LD (i x)) = _
    rw [← hi, RingHom.comp_apply, hd]
    exact RingHom.congr_fun he1 x
  · ext x
    change d (Ideal.Quotient.mk LD (j x)) = _
    rw [← hj, RingHom.comp_apply, hd]
    exact RingHom.congr_fun he2 x
  · have h3 : CommRingCat.ofHom ((l.hom.comp (Ideal.Quotient.mk LD)).comp q) = CommRingCat.ofHom e := by
      refine hE.hom_ext ?_ ?_
      · refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
        refine Eq.trans ?_ (RingHom.congr_fun he1 x).symm
        refine Eq.trans ?_ (congrArg (fun h ↦ h.hom (Ideal.Quotient.mk LB x)) h1)
        exact congrArg (fun y ↦ l.hom (Ideal.Quotient.mk LD y)) (RingHom.congr_fun hi x)
      · refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
        refine Eq.trans ?_ (RingHom.congr_fun he2 x).symm
        refine Eq.trans ?_ (congrArg (fun h ↦ h.hom (Ideal.Quotient.mk LC x)) h2)
        exact congrArg (fun y ↦ l.hom (Ideal.Quotient.mk LD y)) (RingHom.congr_fun hj x)
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := hq x
    rw [Ideal.Quotient.eq.mpr hy]
    exact (congrArg (fun h ↦ h.hom y) h3).trans (hd y).symm

namespace Prism.Hom

variable {p : ℕ} [Fact p.Prime] {A B C : Type u} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B] [CommRing C]
  [DeltaRing p C] {P : Prism p A} {Q : Prism p B} {R : Prism p C}

/-- **Pushouts of bounded prisms along a flat map** (Bhatt and Scholze, proof of Corollary 3.12). The reductions of the pushout
are the pushouts of the reductions. -/
theorem exists_pushout (hP : P.IsBounded) (hQ : Q.IsBounded) (hR : R.IsBounded) (f : Hom P Q) (g : Hom P R)
    (hf : f.IsFlat) :
    ∃ (D : Type u) (_ : CommRing D) (_ : DeltaRing p D) (S : Prism p D) (_ : S.IsBounded) (i : Hom Q S) (j : Hom R S),
      i.comp f = j.comp g ∧
      (∀ n, IsPushout (CommRingCat.ofHom (f.reduction n)) (CommRingCat.ofHom (g.reduction n))
        (CommRingCat.ofHom (i.reduction n)) (CommRingCat.ofHom (j.reduction n))) ∧
      ∀ (T : Type u) (_ : CommRing T) (_ : DeltaRing p T) (U : Prism p T) (_ : U.IsBounded) (a : Hom Q U) (b : Hom R U),
        a.comp f = b.comp g → ∃! l : Hom S U, l.comp i = a ∧ l.comp j = b := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  have hf' : DeltaRing.IsDeltaMap p (algebraMap A B) := f.isDeltaMap
  have hg' : DeltaRing.IsDeltaMap p (algebraMap A C) := g.isDeltaMap
  let E := B ⊗[A] C
  let dE : DeltaRing p E := DeltaRing.tensorProduct p hf' hg'
  let i' : B →+* E := Algebra.TensorProduct.includeLeftRingHom
  let j' : C →+* E := (Algebra.TensorProduct.includeRight : C →ₐ[A] E).toRingHom
  have hi' : DeltaRing.IsDeltaMap p i' := DeltaRing.isDeltaMap_includeLeft_tensorProduct hf' hg'
  have hj' : DeltaRing.IsDeltaMap p j' := DeltaRing.isDeltaMap_includeRight_tensorProduct hf' hg'
  have hE : IsPushout (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom) (CommRingCat.ofHom i')
    (CommRingCat.ofHom j') := CommRingCat.isPushout_tensorProduct A B C
  have hw' : i'.comp f.toRingHom = j'.comp g.toRingHom := congrArg CommRingCat.Hom.hom hE.w
  have hL (n : ℕ) : (P.adicIdeal ^ n).map (i'.comp f.toRingHom) = (R.adicIdeal ^ n).map j' := by
    rw [hw', ← Ideal.map_map, g.map_adicIdeal_pow]
  have hL' (n : ℕ) : (P.adicIdeal ^ n).map (i'.comp f.toRingHom) = (Q.adicIdeal ^ n).map i' := by
    rw [← Ideal.map_map, f.map_adicIdeal_pow]
  let := j'.toAlgebra
  have hstable : (RingHom.toMorphismProperty RingHom.Flat).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr RingHom.Flat.isStableUnderBaseChange
  have hflat (n : ℕ) : (Ideal.quotientMap ((R.adicIdeal ^ n).map (algebraMap C E)) (algebraMap C E) Ideal.le_comap_map).Flat := by
    have h1 : Q.adicIdeal ^ n ≤ ((R.adicIdeal ^ n).map j').comap i' := by rw [← hL, hL']; exact Ideal.le_comap_map
    have h2 := isPushout_quotientMap (LA := P.adicIdeal ^ n) (LB := Q.adicIdeal ^ n) (LC := R.adicIdeal ^ n)
      (LD := (R.adicIdeal ^ n).map j') hE (.id E) rfl rfl (Ideal.map_le_iff_le_comap.mp (f.map_adicIdeal_pow n).le)
      (Ideal.map_le_iff_le_comap.mp (g.map_adicIdeal_pow n).le) h1 Ideal.le_comap_map (hL n).symm (Ideal.Quotient.mk _) rfl
      fun d ↦ ⟨d, by simp⟩
    exact MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty RingHom.Flat) h2.flip
      ((f.isFlat_iff_forall_reduction hP hQ).mp hf n)
  obtain ⟨D, _, dD, S, hSb, j₁, q, -, hq, hqj, hSn, hu⟩ := exists_completion hR hj' hflat
  replace hqj : q.comp j' = j₁.toRingHom := hqj
  have hw : (q.comp i').comp f.toRingHom = j₁.toRingHom.comp g.toRingHom := by
    rw [RingHom.comp_assoc, hw', ← RingHom.comp_assoc, hqj]
  let i₁ : Hom Q S := ⟨q.comp i', hq.comp hi', by
    rw [← j₁.map_ideal_eq, ← f.map_ideal_eq, ← g.map_ideal_eq, Ideal.map_map, Ideal.map_map, hw]⟩
  refine ⟨D, _, dD, S, hSb, i₁, j₁,
    Hom.ext ((comp_toRingHom i₁ f).trans (hw.trans (comp_toRingHom j₁ g).symm)), fun n ↦ ?_, ?_⟩
  · have h1 : (P.adicIdeal ^ n).map (i'.comp f.toRingHom) ≤ (S.adicIdeal ^ n).comap q := by rw [hL, (hSn n).1]; rfl
    have h2 : Function.Bijective (Ideal.quotientMap (S.adicIdeal ^ n) q h1) := by
      refine ⟨Ideal.quotientMap_injective' (by rw [hL, (hSn n).1]; rfl), fun d ↦ ?_⟩
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
      obtain ⟨e, he⟩ := (hSn n).2 d
      exact ⟨Ideal.Quotient.mk _ e, (Ideal.Quotient.eq.mpr he).symm⟩
    let r := RingEquiv.ofBijective _ h2
    refine isPushout_quotientMap hE q rfl hqj _ _ _ _ ?_ (r.symm.toRingHom.comp (Ideal.Quotient.mk _)) ?_ (hSn n).2
    · rw [← (i₁.comp f).map_adicIdeal_pow, comp_toRingHom]
    · exact RingHom.ext fun x ↦ r.symm_apply_eq.mpr rfl
  · intro T _ _ U hU a b hab
    have hab' : a.toRingHom.comp f.toRingHom = b.toRingHom.comp g.toRingHom := by
      rw [← comp_toRingHom, ← comp_toRingHom, hab]
    obtain ⟨k, ⟨hk, hka, hkb⟩, -⟩ := DeltaRing.existsUnique_isDeltaMap_tensorProduct hf' hg' a.isDeltaMap b.isDeltaMap hab'
    obtain ⟨l, hl, hl'⟩ := hu T _ _ U hU b k hk hkb
    have hl0 : l.toRingHom.comp q = k := hl
    refine ⟨l, ⟨Hom.ext ((comp_toRingHom _ _).trans ?_), Hom.ext ((comp_toRingHom _ _).trans ?_)⟩, fun l' ⟨h1, h2⟩ ↦ hl' _ ?_⟩
    · exact (congrArg (·.comp i') hl0).trans hka
    · rw [← hqj]
      exact (congrArg (·.comp j') hl0).trans hkb
    · have h4 : CommRingCat.ofHom (l'.toRingHom.comp q) = CommRingCat.ofHom k := hE.hom_ext
        (CommRingCat.hom_ext (((comp_toRingHom l' i₁).symm.trans (congrArg Hom.toRingHom h1)).trans hka.symm))
        (CommRingCat.hom_ext ((((congrArg l'.toRingHom.comp hqj).trans (comp_toRingHom l' j₁).symm).trans
          (congrArg Hom.toRingHom h2)).trans hkb.symm))
      exact congrArg CommRingCat.Hom.hom h4

end Prism.Hom

end TauCeti
