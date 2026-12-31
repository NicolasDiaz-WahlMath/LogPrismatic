/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.InverseImage
public import LogPrismatic.Prismatic.Etale.LogReduction

/-!
# Strictness modulo `I`

Let `M` and `M'` be integral log structures on the étale sites of bounded prisms `(A, I)` and `(A', I')`, and let `h : M ⟶ g_* M'` be a
homomorphism over a map `g` of prisms. We show that `h` is strict if and only if the homomorphism of the restrictions to `A / I` and `A' / I'`
is (`proofs.md`, 9.5). No charts are needed.

## Main definitions

* `EtaleGeometry.PrelogStructure.overRing N`: the fibre product of a prelog structure `N` for `A / I` with `A`.

## Main results

* `EtaleGeometry.PrelogStructure.IsInverseImage.reduction`: the restriction of a strict homomorphism is strict.
* `EtaleGeometry.PrelogStructure.isInverseImage_reductionHomOver_iff`: `h` is strict if and only if its restriction is.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.0a.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat

open EtalePrism (toPrism)

variable {p : ℕ} [Fact p.Prime]

namespace EtaleGeometry

variable {X X' X'' : BoundedPrismCat.{u} p} {g : X ⟶ X'} {g' : X' ⟶ X''} {g'' : X ⟶ X''}

namespace PrelogStructure

open HomOver

/-! ### Prelog structures for `A / I` as prelog structures for `A` -/

section OverRing

variable (N : PrelogStructure (quotientRing p) X)

/-- The monoid of the pairs of a section `n` of `N` and an element of `B` with the same image in `B / I B`. -/
def overRingSubmonoid (B : EtalePrism X) : Submonoid (N.monoid.obj B × ((toPrism X).obj B).obj) where
  carrier := {x | N.str B x.1 = Ideal.Quotient.mk ((toPrism X).obj B).prism.ideal x.2}
  one_mem' := (map_one _).trans (map_one (Ideal.Quotient.mk ((toPrism X).obj B).prism.ideal)).symm
  mul_mem' {x y} hx hy := (map_mul (N.str B) x.1 y.1).trans ((congrArg₂ (· * ·) hx hy).trans
    (map_mul (Ideal.Quotient.mk ((toPrism X).obj B).prism.ideal) x.2 y.2).symm)

/-- **The fibre product** of `N` and `𝒪` over `𝒪 / I`: a prelog structure for `(A, I) ↦ A`. -/
def overRing : PrelogStructure (ring p) X where
  monoid := {
    obj B := .of (N.overRingSubmonoid B)
    map {_ C} f := CommMonCat.ofHom {
      toFun x := (⟨((N.monoid.map f).hom x.1.1, (toHom ((toPrism X).map f)).toRingHom x.1.2),
        (N.str_map f x.1.1).trans (congrArg ((quotientRing p).map ((toPrism X).map f)).hom x.2)⟩ : N.overRingSubmonoid C)
      map_one' := Subtype.ext (Prod.ext (map_one (N.monoid.map f).hom) (map_one (toHom ((toPrism X).map f)).toRingHom))
      map_mul' x y := Subtype.ext (Prod.ext (map_mul (N.monoid.map f).hom x.1.1 y.1.1)
        (map_mul (toHom ((toPrism X).map f)).toRingHom x.1.2 y.1.2)) }
    map_id B := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ Subtype.ext (Prod.ext (map_id_apply N.monoid B x.1.1)
      (map_id_apply (ringMonoid (ring p) X) B x.1.2)))
    map_comp f f' := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ Subtype.ext (Prod.ext (map_comp_apply N.monoid f f' x.1.1)
      (map_comp_apply (ringMonoid (ring p) X) f f' x.1.2))) }
  str B := (MonoidHom.snd _ _).comp (N.overRingSubmonoid B).subtype
  str_map _ _ := rfl

/-- The projection to `N`. -/
def overRingFst : N.overRing.monoid ⟶ N.monoid where
  app B := CommMonCat.ofHom ((MonoidHom.fst _ _).comp (N.overRingSubmonoid B).subtype)

variable {N}

theorem overRing_ext {B : EtalePrism X} {x y : N.overRing.monoid.obj B} (h : (N.overRingFst.app B).hom x = (N.overRingFst.app B).hom y)
    (h' : N.overRing.ringStr B x = N.overRing.ringStr B y) : x = y := Subtype.ext (Prod.ext h h')

theorem str_overRingFst {B : EtalePrism X} (x : N.overRing.monoid.obj B) :
    N.str B ((N.overRingFst.app B).hom x) = Ideal.Quotient.mk _ (N.overRing.ringStr B x) := x.2

theorem IsLogStructure.overRing (hN : N.IsLogStructure) : N.overRing.IsLogStructure where
  isMonoidSheaf {ι _ B C} f hf s hs := by
    obtain ⟨a, ha, -⟩ := IsMonoidSheaf.existsUnique (isMonoidSheaf_ringMonoid (X := X) (ring p)) hf (fun i ↦ N.overRing.str (C i) (s i)) fun i j Z b c e ↦
      (N.overRing.str_map b (s i)).symm.trans ((congrArg (N.overRing.str Z) (hs i j b c e)).trans (N.overRing.str_map c (s j)))
    obtain ⟨n, hn, -⟩ := IsMonoidSheaf.existsUnique hN.isMonoidSheaf hf (fun i ↦ (N.overRingFst.app (C i)).hom (s i)) fun i j Z b c e ↦
      (app_map_apply N.overRingFst b (s i)).symm.trans ((congrArg (N.overRingFst.app Z).hom (hs i j b c e)).trans (app_map_apply N.overRingFst c (s j)))
    have h1 : N.str B n = Ideal.Quotient.mk ((toPrism X).obj B).prism.ideal a :=
      IsMonoidSheaf.ext (isMonoidSheaf_ringMonoid (X := X) (quotientRing p)) hf fun i ↦ by
        refine (N.str_map (f i) n).symm.trans ((congrArg (N.str (C i)) (hn i)).trans ((str_overRingFst (s i)).trans ?_))
        exact congrArg (Ideal.Quotient.mk ((toPrism X).obj (C i)).prism.ideal) (ha i).symm
    refine ⟨⟨(n, a), h1⟩, fun i ↦ overRing_ext (hn i) (ha i), fun y hy ↦ overRing_ext ?_ ?_⟩
    · exact IsMonoidSheaf.ext hN.isMonoidSheaf hf fun i ↦ (app_map_apply N.overRingFst (f i) y).symm.trans
        ((congrArg (N.overRingFst.app (C i)).hom (hy i)).trans (hn i).symm)
    · exact IsMonoidSheaf.ext (isMonoidSheaf_ringMonoid (X := X) (ring p)) hf fun i ↦ (N.overRing.str_map (f i) y).symm.trans
        ((congrArg (N.overRing.str (C i)) (hy i)).trans (ha i).symm)
  isLogRing B := by
    refine isLogRing_iff_existsUnique.mpr fun v ↦ ?_
    let v' : ((quotientRing p).obj ((toPrism X).obj B))ˣ := Units.map (Ideal.Quotient.mk ((toPrism X).obj B).prism.ideal).toMonoidHom v
    obtain ⟨n, hn, hn'⟩ := isLogRing_iff_existsUnique.mp (hN.isLogRing B) v'
    refine ⟨⟨(n, v.val), hn⟩, rfl, fun y hy ↦ overRing_ext (hn' _ ?_) hy⟩
    exact (str_overRingFst y).trans (congrArg (Ideal.Quotient.mk ((toPrism X).obj B).prism.ideal) hy)

end OverRing

/-! ### Homomorphisms from the restriction -/

variable {L : PrelogStructure (ring p) X} {L' : PrelogStructure (ring p) X'} {L'' : PrelogStructure (ring p) X''}
  {N : PrelogStructure (quotientRing p) X'}

/-- The projection `L ⟶ L.reduction`. -/
noncomputable def toReductionHom (L : PrelogStructure (ring p) X) : L.monoid ⟶ L.reduction.monoid where
  app B := CommMonCat.ofHom (L.toReduction B)

/-- A homomorphism from the restriction of `L` to `N`, as a homomorphism from `L` to the fibre product. -/
noncomputable def toOverRing (t : HomOver g L.reduction.monoid N.monoid) (ht : IsOver g t) : HomOver g L.monoid N.overRing.monoid where
  app {B B'} k w :=
    { toFun x := (⟨(t.app k w (L.toReduction B x), (toHom k).toRingHom (L.ringStr B x)), ht k w (L.toReduction B x)⟩ : N.overRingSubmonoid B')
      map_one' := Subtype.ext (Prod.ext (map_one ((t.app k w).comp (L.toReduction B))) (map_one ((toHom k).toRingHom.toMonoidHom.comp (L.ringStr B))))
      map_mul' x y := Subtype.ext (Prod.ext (map_mul ((t.app k w).comp (L.toReduction B)) x y)
        (map_mul ((toHom k).toRingHom.toMonoidHom.comp (L.ringStr B)) x y)) }
  map_app k w f' x := overRing_ext (t.map_app k w f' _) (ring_map_comp (𝒪 := ring p) k ((toPrism X').map f') (L.str _ x)).symm
  app_map f k w x := overRing_ext (t.app_map f k w (L.toReduction _ x)) ((congrArg ((ring p).map k).hom (L.str_map f x)).trans (ring_map_comp (𝒪 := ring p) ((toPrism X).map f) k (L.str _ x)).symm)

theorem isOver_toOverRing (t : HomOver g L.reduction.monoid N.monoid) (ht : IsOver g t) : IsOver g (toOverRing t ht) := fun _ _ _ ↦ rfl

theorem toOverRing_postcomp (t : HomOver g L.reduction.monoid N.monoid) (ht : IsOver g t) :
    (toOverRing t ht).postcomp N.overRingFst = t.precomp L.toReductionHom := rfl

/-- Homomorphisms from `L` to the fibre product come from homomorphisms from the restriction. -/
theorem exists_ofOverRing (hN : N.IsLogStructure) (s : HomOver g L.monoid N.overRing.monoid) (hs : IsOver g s) :
    ∃ t : HomOver g L.reduction.monoid N.monoid, IsOver g t ∧ t.precomp L.toReductionHom = s.postcomp N.overRingFst := by
  have h1 {B : EtalePrism X} {B' : EtalePrism X'} (k : (toPrism X).obj B ⟶ (toPrism X').obj B') (w : B.str ≫ k = g ≫ B'.str) {v : L.monoid.obj B}
      (hv : L.ringStr B v - 1 ∈ ((toPrism X).obj B).prism.ideal) : (N.overRingFst.app B').hom (s.app k w v) = 1 := by
    have h2 : N.str B' ((N.overRingFst.app B').hom (s.app k w v)) = 1 := by
      refine (str_overRingFst _).trans ((congrArg (Ideal.Quotient.mk ((toPrism X').obj B').prism.ideal) (hs k w v)).trans ?_)
      refine Eq.trans ?_ (map_one (Ideal.Quotient.mk ((toPrism X').obj B').prism.ideal))
      exact Ideal.Quotient.eq.mpr (by
        have := ideal_le_comap k hv
        rwa [Ideal.mem_comap, map_sub, map_one] at this)
    exact (hN.isLogRing B').eq_of_apply_eq (h2.trans (map_one _).symm) (h2 ▸ isUnit_one)
  let t : HomOver g L.reduction.monoid N.monoid := {
    app {B B'} k w := (reductionCon ((toPrism X).obj B).prism.ideal (L.ringStr B)).lift ((N.overRingFst.app B').hom.comp (s.app k w))
      fun x y ⟨u, v, hu, hv, e⟩ ↦ by
        have h2 := congrArg (fun z ↦ (N.overRingFst.app B').hom (s.app k w z)) e
        simp only [map_mul] at h2
        rwa [h1 k w hu, h1 k w hv, one_mul, one_mul] at h2
    map_app k w f' x := by
      obtain ⟨x, rfl⟩ := L.toReduction_surjective _ x
      exact (s.postcomp N.overRingFst).map_app k w f' x
    app_map f k w x := by
      obtain ⟨x, rfl⟩ := L.toReduction_surjective _ x
      exact (s.postcomp N.overRingFst).app_map f k w x }
  refine ⟨t, fun {B B'} k w x ↦ ?_, rfl⟩
  obtain ⟨x, rfl⟩ := L.toReduction_surjective B x
  exact (str_overRingFst (s.app k w x)).trans (congrArg (Ideal.Quotient.mk ((toPrism X').obj B').prism.ideal) (hs k w x))

/-- Homomorphisms from the restriction are determined by their composition with the projection. -/
theorem reduction_hom_ext {F : EtalePrism X' ⥤ CommMonCat.{u}} {t t' : HomOver g L.reduction.monoid F}
    (h : t.precomp L.toReductionHom = t'.precomp L.toReductionHom) : t = t' := by
  ext B B' k w x
  obtain ⟨x, rfl⟩ := L.toReduction_surjective B x
  exact congrArg (fun a : HomOver g L.monoid F ↦ a.app k w x) h

/-! ### Restriction of homomorphisms -/

theorem isOver_reductionHomOver (h : HomOver g L.monoid L'.monoid) (hh : IsOver g h) : IsOver g (reductionHomOver h hh) := fun {B B'} k w x ↦ by
  obtain ⟨x, rfl⟩ := L.toReduction_surjective B x
  exact congrArg (Ideal.Quotient.mk ((toPrism X').obj B').prism.ideal) (hh k w x)

theorem isComp_reductionHomOver {h : HomOver g L.monoid L'.monoid} {h' : HomOver g' L'.monoid L''.monoid} {h'' : HomOver g'' L.monoid L''.monoid}
    (H : IsComp h h' h'') (hh : IsOver g h) (hh' : IsOver g' h') (hh'' : IsOver g'' h'') :
    IsComp (reductionHomOver h hh) (reductionHomOver h' hh') (reductionHomOver h'' hh'') := fun {B _ B''} u v hu hv w x ↦ by
  obtain ⟨x, rfl⟩ := L.toReduction_surjective B x
  exact congrArg (L''.toReduction B'') (H u v hu hv w x)

variable {h : HomOver g L.monoid L'.monoid} (hL' : L'.IsLogStructure) (hc : ∀ B, IsCancelMul (L.monoid.obj B)) (hc' : ∀ B, IsCancelMul (L'.monoid.obj B))

include hc' in
/-- **The restriction of a strict homomorphism is strict** (`proofs.md`, 9.5). -/
theorem IsInverseImage.reduction (H : IsInverseImage h) : IsInverseImage (reductionHomOver h H.isOver) where
  isLogStructure := H.isLogStructure.reduction hc'
  isOver := isOver_reductionHomOver h H.isOver
  existsUnique_factor {N} hN t ht := by
    obtain ⟨s, ⟨hs, hs'⟩, hu⟩ := H.existsUnique_factor hN.overRing (toOverRing t ht) (isOver_toOverRing t ht)
    obtain ⟨r, hr, hr'⟩ := exists_ofOverRing hN (ofNatTrans s) (isOver_ofNatTrans_iff.mpr hs)
    have h1 (B : EtalePrism X') (x : L'.monoid.obj B) : (r.toNatTrans.app B).hom (L'.toReduction B x) = (N.overRingFst.app B).hom ((s.app B).hom x) := by
      have h2 := congrArg (fun a : HomOver (𝟙 X') L'.monoid N.monoid ↦ (a.toNatTrans.app B).hom x) hr'
      refine h2.trans (congrArg (N.overRingFst.app B).hom ?_)
      exact congrArg (fun a : L'.monoid ⟶ N.overRing.monoid ↦ (a.app B).hom x) (toNatTrans_ofNatTrans s)
    refine ⟨r.toNatTrans, ⟨isOver_ofNatTrans_iff.mp (by rwa [ofNatTrans_toNatTrans]), reduction_hom_ext ?_⟩, fun r' ⟨h2, h3⟩ ↦ ?_⟩
    · ext B B' k w x
      refine (h1 B' (h.app k w x)).trans ?_
      exact congrArg (fun a : HomOver g L.monoid N.overRing.monoid ↦ (N.overRingFst.app B').hom (a.app k w x)) hs'
    · let s' : L'.monoid ⟶ N.overRing.monoid := (toOverRing (ofNatTrans r') (isOver_ofNatTrans_iff.mpr h2)).toNatTrans
      have h4 (B : EtalePrism X') (x : L'.monoid.obj B) : (N.overRingFst.app B).hom ((s'.app B).hom x) = (r'.app B).hom (L'.toReduction B x) :=
        congrArg (fun a : L'.reduction.monoid ⟶ N.monoid ↦ (a.app B).hom (L'.toReduction B x)) (toNatTrans_ofNatTrans r')
      have h5 : s' ≫ N.overRing.strHom = L'.strHom := isOver_ofNatTrans_iff.mp (by
        rw [ofNatTrans_toNatTrans]; exact isOver_toOverRing _ _)
      have h6 : s' = s := hu s' ⟨h5, by
        ext B B' k w x
        refine overRing_ext ((h4 B' _).trans ?_) ?_
        · exact congrArg (fun a : HomOver g L.reduction.monoid N.monoid ↦ a.app k w (L.toReduction B x)) h3
        · exact (str_app_of_comp_strHom h5 B' _).trans (H.isOver k w x)⟩
      ext B x
      obtain ⟨x, rfl⟩ := L'.toReduction_surjective B x
      exact ((h4 B x).symm.trans (congrArg (fun a : L'.monoid ⟶ N.overRing.monoid ↦ (N.overRingFst.app B).hom ((a.app B).hom x)) h6)).trans (h1 B x).symm

/-- A homomorphism of integral log structures over the identity is bijective if its restriction is. -/
theorem bijective_of_bijective_reduction {L L₁ : PrelogStructure (ring p) X} (hL : L.IsLogStructure) (hL₁ : L₁.IsLogStructure)
    (hc₁ : ∀ B, IsCancelMul (L₁.monoid.obj B)) {k : HomOver (𝟙 X) L.monoid L₁.monoid} (hk : IsOver (𝟙 X) k)
    (H : ∀ B, Function.Bijective ((reductionHomOver k hk).toNatTrans.app B).hom) (B : EtalePrism X) :
    Function.Bijective (k.toNatTrans.app B).hom := by
  have hstr (x : L.monoid.obj B) : L₁.ringStr B ((k.toNatTrans.app B).hom x) = L.ringStr B x :=
    (hk _ (comp_id_eq B) x).trans (map_id_apply (ringMonoid (ring p) X) B (L.ringStr B x))
  have hred (x : L.monoid.obj B) : ((reductionHomOver k hk).toNatTrans.app B).hom (L.toReduction B x) = L₁.toReduction B ((k.toNatTrans.app B).hom x) := rfl
  have := hc₁ B
  refine ⟨fun x y e ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hL.exists_eq_mul ((H B).1 (a₁ := L.toReduction B x) (a₂ := L.toReduction B y) (by rw [hred, hred, e]))
    have h1 : (k.toNatTrans.app B).hom v = 1 := mul_right_cancel (b := (k.toNatTrans.app B).hom x) (by rw [← map_mul, ← e, one_mul])
    have h2 : L.ringStr B v = 1 := by rw [← hstr, h1, map_one]
    rw [hL.eq_of_str_eq (v := v) (w := 1) (h2 ▸ isUnit_one) (h2.trans (map_one _).symm), one_mul]
  · obtain ⟨x, hx⟩ := (H B).2 (L₁.toReduction B z)
    obtain ⟨x, rfl⟩ := L.toReduction_surjective B x
    obtain ⟨v, hv, rfl⟩ := hL₁.exists_eq_mul (x := (k.toNatTrans.app B).hom x) (y := z) hx
    have hvu := IsLogStructure.isUnit_of_sub_one_mem hv
    refine ⟨(hL.isLogRing_ringStr B).unitsHom hvu.unit * x, ?_⟩
    rw [map_mul]
    refine congrArg (· * _) (hL₁.eq_of_str_eq ?_ ?_).symm
    · exact hvu
    · rw [hstr]
      exact ((hL.isLogRing_ringStr B).apply_unitsHom hvu.unit).symm

include hL' hc hc' in
/-- **Strictness modulo `I`** (`proofs.md`, 9.5). -/
theorem isInverseImage_reductionHomOver_iff (hh : IsOver g h) : IsInverseImage (reductionHomOver h hh) ↔ IsInverseImage h := by
  refine ⟨fun H ↦ ?_, fun H ↦ H.reduction hc'⟩
  obtain ⟨L₁, h₀, H₀⟩ := exists_isInverseImage L g
  obtain ⟨k, ⟨hk, hk'⟩, -⟩ := H₀.existsUnique_factor_over (Category.comp_id g) hL' h hh
  have hc₁ := H₀.isCancelMul hc
  have H₁ : IsInverseImage (reductionHomOver k hk) := ((H₀.reduction hc₁).comp_iff (Category.comp_id g) (isOver_reductionHomOver k hk)
    (isComp_reductionHomOver hk' H₀.isOver hk hh)).mpr H
  have := isIso_of_bijective (s := k.toNatTrans) (bijective_of_bijective_reduction H₀.isLogStructure hL' hc' hk (H₁.bijective_of_id (H₀.isLogStructure.reduction hc₁)))
  rw [hk'.eq_postcomp]
  exact H₀.postcomp_iso hL' (asIso k.toNatTrans) (isOver_ofNatTrans_iff.mp (by rwa [asIso_hom, ofNatTrans_toNatTrans]))

end PrelogStructure

end EtaleGeometry

end TauCeti
