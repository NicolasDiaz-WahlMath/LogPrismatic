/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.DisjointCover
public import LogPrismatic.Etale.Restriction

/-!
# Locally charted log structures

A log structure is *locally charted* if it has charts by integral monoids on the members of an étale cover (`proofs.md`, 9.4). Fine log
structures are locally charted.

## Main definitions

* `EtaleGeometry.PrelogStructure.HasIntegralChart`, `EtaleGeometry.PrelogStructure.IsLocallyCharted`.

## Main results

* `EtaleGeometry.PrelogStructure.isChart_of_cover`: a homomorphism `P → L(X)` is a chart if it is one on the members of an étale cover.
* `EtaleGeometry.IsDisjointCover.hasIntegralChart`: **product charts**. If `X` is the disjoint union of the `Y i` and `L` has charts on the `Y i`
  with monoids `P i`, then it has a chart on `X` with the monoid `∏ P i`.
* `EtaleGeometry.PrelogStructure.IsLocallyCharted.isCancelMul`, `EtaleGeometry.PrelogStructure.IsLocallyCharted.of_isInverseImage`.

## Tau Ceti

Together with `LogPrismatic.Etale.Geometry`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜]

namespace EtaleGeometry

open HomOver

variable {𝒪 : 𝒜 ⥤ CommRingCat.{u}} {X X' : 𝒜} {g : X ⟶ X'}

namespace PrelogStructure

/-! ### Charts are local -/

section

variable [IsEtaleSheaf 𝒪] {P : Type u} [CommMonoid P] {L : PrelogStructure 𝒪 X}

omit [IsEtaleSheaf 𝒪] in
theorem str_sections_comp {φ : P →* 𝒪.obj X} {ψ : P →* L.monoid.obj (self X)} (hψ : ∀ x, L.str (self X) (ψ x) = toSelf X (φ x))
    {L' : PrelogStructure 𝒪 X'} {h : HomOver g L.monoid L'.monoid} (hh : IsOver g h) (x : P) :
    L'.str (self X') (h.sections.comp ψ x) = toSelf X' (((𝒪.map g).hom.toMonoidHom.comp φ) x) :=
  (hh.str_sections (ψ x)).trans ((congrArg _ (hψ x)).trans (map_selfMap_toSelf (φ x)))

/-- **Charts can be tested on an étale cover.** -/
theorem isChart_of_cover (hL : L.IsLogStructure) {φ : P →* 𝒪.obj X} {ψ : P →* L.monoid.obj (self X)}
    (hψ : ∀ x, L.str (self X) (ψ x) = toSelf X (φ x)) {ι : Type} [Finite ι] {Y : ι → 𝒜} {a : ∀ i, X ⟶ Y i} (ha : ∀ i, isEt (a i))
    (hc : ∀ J : Ideal (red.obj X), (∀ i, J.map (red.map (a i)).hom = ⊤) → J = ⊤) {N : ∀ i, PrelogStructure 𝒪 (Y i)}
    {h : ∀ i, HomOver (a i) L.monoid (N i).monoid} (H : ∀ i, IsInverseImage (h i))
    (H' : ∀ i, IsChart (H i).isLogStructure ((h i).sections.comp ψ) (str_sections_comp hψ (H i).isOver)) : IsChart hL ψ hψ := by
  obtain ⟨L₀, η, hη⟩ := exists_isAssociated (const φ)
  have h1 (x : P) : L.str (self X) (ψ x) = toSelf X ((𝒪.map (𝟙 X)).hom (φ x)) :=
    (hψ x).trans (congrArg (toSelf X) (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (𝒪.map_id X)) (φ x)).symm)
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := hη.existsUnique_of_const (g := 𝟙 X) hL ψ h1
  choose t ht using fun i ↦ exists_isComp s (h i) (Category.id_comp (a i))
  have h2 : IsInverseImage s := isInverseImage_of_cover hL hs ha hc H (fun i ↦ Category.id_comp (a i)) (h₂ := t) (fun i ↦ ht i) fun i ↦ by
      have ho : IsOver (a i) (t i) := IsOver.of_isComp (Category.id_comp (a i)) hs (H i).isOver (ht i)
      refine (hη.isChart.isInverseImage_iff (H i).isLogStructure ho (str_sections_comp hη.str_constSections ho)).mpr ?_
      exact (H' i).congr _ rfl (MonoidHom.ext fun x ↦ ((HomOver.IsComp.sections (Category.id_comp (a i)) (ht i) _).trans (congrArg _ (hs' x))).symm) _
  have h3 := (hη.isChart.isInverseImage_iff hL hs (str_sections_comp hη.str_constSections hs)).mp h2
  exact h3.congr _ (MonoidHom.ext fun x ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom (𝒪.map_id X)) (φ x)) (MonoidHom.ext hs') _

/-- The composition of a chart with a strict homomorphism of monoids is a chart. -/
theorem IsChart.comp_isStrict {Q : Type u} [CommMonoid Q] {hL : L.IsLogStructure} {φ : P →* 𝒪.obj X} {ψ : P →* L.monoid.obj (self X)}
    {hψ : ∀ x, L.str (self X) (ψ x) = toSelf X (φ x)} (H : IsChart hL ψ hψ) {f : Q →* P}
    (hf : IsStrict (α := φ.comp f) (β := φ) (.id _) f rfl) : IsChart hL (ψ.comp f) (φ := φ.comp f) fun x ↦ hψ (f x) := by
  obtain ⟨L₀, η, hη⟩ := exists_isAssociated (const (φ.comp f))
  have hid (x : 𝒪.obj X) : (𝒪.map (𝟙 X)).hom x = x := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (𝒪.map_id X)) x
  have hid' : ((𝒪.map (𝟙 X)).hom : _ →* _) = MonoidHom.id (𝒪.obj X) := MonoidHom.ext hid
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := hη.existsUnique_of_const (g := 𝟙 X) hL (ψ.comp f) fun x ↦ (hψ (f x)).trans (congrArg (toSelf X) (hid _).symm)
  have key : ∀ (r : 𝒪.obj X →* 𝒪.obj X) (_ : r = .id _) (w : φ.comp f = r.comp (φ.comp f)), IsStrict r f w := by
    rintro _ rfl w
    exact hf
  have h2 : IsInverseImage s := hη.isInverseImage H.isAssociated (j := f) (key _ hid' (by rw [hid']; rfl)) hs fun x ↦
    (hs' x).trans (constSections_constHom hL ψ hψ (f x)).symm
  have h3 := (hη.isChart.isInverseImage_iff hL hs (str_sections_comp hη.str_constSections hs)).mp h2
  exact h3.congr _ (MonoidHom.ext fun x ↦ hid _) (MonoidHom.ext hs') _

end

/-! ### Integral charts -/

/-- The log structure `L` has a chart by an integral monoid. -/
def HasIntegralChart (L : PrelogStructure 𝒪 X) : Prop := ∃ (P : Type u) (_ : CommMonoid P) (_ : IsCancelMul P) (φ : P →* 𝒪.obj X)
  (hL : L.IsLogStructure) (ψ : P →* L.monoid.obj (self X)) (h : ∀ x, L.str (self X) (ψ x) = toSelf X (φ x)), IsChart hL ψ h

/-- **Locally charted log structures** (`proofs.md`, 9.4): there are charts by integral monoids on the members of an étale cover. -/
def IsLocallyCharted (L : PrelogStructure 𝒪 X) : Prop := ∃ (ι : Type) (_ : Finite ι) (B : ι → Et X), (covers X).IsCovering (fun i ↦ fromSelf (B i)) ∧
  ∀ i, (L.restrict (isEt_ofBase (B i))).HasIntegralChart

theorem HasIntegralChart.isLogStructure {L : PrelogStructure 𝒪 X} : L.HasIntegralChart → L.IsLogStructure := fun ⟨_, _, _, _, h, _⟩ ↦ h

variable {L : PrelogStructure 𝒪 X} {L' : PrelogStructure 𝒪 X'} {h : HomOver g L.monoid L'.monoid}

theorem HasIntegralChart.of_isInverseImage [IsEtaleSheaf 𝒪] (H : L.HasIntegralChart) (hh : IsInverseImage h) : L'.HasIntegralChart := by
  obtain ⟨P, _, _, φ, hL, ψ, hψ, hc⟩ := H
  exact ⟨P, _, inferInstance, _, hh.isLogStructure, _, _, (hc.isInverseImage_iff hh.isLogStructure hh.isOver (str_sections_comp hψ hh.isOver)).mp hh⟩

theorem HasIntegralChart.isCancelMul (H : L.HasIntegralChart) (B : Et X) : IsCancelMul (L.monoid.obj B) := by
  obtain ⟨P, _, hP, φ, hL, ψ, hψ, hc⟩ := H
  exact hc.isAssociated.isCancelMul (fun _ ↦ hP) B

/-- Inverse images along the sides of a triangle. -/
theorem IsInverseImage.exists_factor [IsEtaleSheaf 𝒪] (H : IsInverseImage h) {X'' : 𝒜} {g' : X' ⟶ X''} {g'' : X ⟶ X''} (hg : g ≫ g' = g'')
    {L'' : PrelogStructure 𝒪 X''} {t : HomOver g'' L.monoid L''.monoid} (ht : IsInverseImage t) :
    ∃ s : HomOver g' L'.monoid L''.monoid, IsInverseImage s ∧ IsComp h s t := by
  obtain ⟨s, ⟨h1, h2⟩, -⟩ := H.existsUnique_factor_over hg ht.isLogStructure t ht.isOver
  exact ⟨s, (H.comp_iff hg h1 h2).mpr ht, h2⟩

/-- A composition of inverse images. -/
theorem IsInverseImage.exists_comp [IsEtaleSheaf 𝒪] (H : IsInverseImage h) {X'' : 𝒜} {g' : X' ⟶ X''} {g'' : X ⟶ X''} (hg : g ≫ g' = g'')
    {L'' : PrelogStructure 𝒪 X''} {s : HomOver g' L'.monoid L''.monoid} (hs : IsInverseImage s) :
    ∃ t : HomOver g'' L.monoid L''.monoid, IsInverseImage t ∧ IsComp h s t := by
  obtain ⟨t, ht⟩ := exists_isComp h s hg
  exact ⟨t, (H.comp_iff hg hs.isOver ht).mp hs, ht⟩

/-- **Inverse images of locally charted log structures are locally charted** (`proofs.md`, 9.4 (a)). -/
theorem IsLocallyCharted.of_isInverseImage [IsEtaleSheaf 𝒪] (H : L.IsLocallyCharted) (hL : L.IsLogStructure) (hh : IsInverseImage h) :
    L'.IsLocallyCharted := by
  obtain ⟨ι, _, B, hB, H⟩ := H
  obtain ⟨C, f', k, hf', hk⟩ := exists_isCovering_over (g := g) hB (selfMap g) (ofBase_selfMap g)
  refine ⟨ι, inferInstance, C, ?_, fun i ↦ ?_⟩
  · rwa [show (fun i ↦ fromSelf (C i)) = f' from funext fun i ↦ self_hom_ext _ _]
  · obtain ⟨t, ht, -⟩ := hh.exists_comp (hk i).2.symm (isInverseImage_restrictHom (isEt_ofBase (C i)) hh.isLogStructure)
    obtain ⟨s, hs, -⟩ := (isInverseImage_restrictHom (isEt_ofBase (B i)) hL).exists_factor rfl ht
    exact (H i).of_isInverseImage hs

/-- **Locally charted log structures are integral** (`proofs.md`, 9.4 (a)). -/
theorem IsLocallyCharted.isCancelMul (H : L.IsLocallyCharted) (hL : L.IsLogStructure) (B : Et X) : IsCancelMul (L.monoid.obj B) := by
  obtain ⟨ι, _, C, hC, H⟩ := H
  obtain ⟨D, u, v, w, hv⟩ := (covers X).exists_baseChange hC (fromSelf B)
  have key (i : ι) : IsCancelMul (L.monoid.obj (D i)) := by
    obtain ⟨E, e, he⟩ := exists_over ((incl X).map (u i)) (isEt_map (u i))
    have w' : ofBase (D i) ≫ e.inv = ofBase (C i) ≫ ofBase E := by
      rw [Iso.comp_inv_eq, Category.assoc, he, ofBase_map]
    have h1 := (isInverseImage_iff_bijective (isEt_ofBase (C i)) hL (hL.restrict _) (L.isOver_restrictHom _)).mp
      (isInverseImage_restrictHom (isEt_ofBase (C i)) hL) e.inv w' inferInstance
    have := (H i).isCancelMul E
    exact h1.1.isCancelMul _ (map_mul _)
  have h2 : IsLeftCancelMul (L.monoid.obj B) := ⟨fun x y z e ↦ IsMonoidSheaf.ext hL.isMonoidSheaf hv fun i ↦ by
    have := key i
    have h3 := congrArg (L.monoid.map (v i)).hom e
    exact mul_left_cancel (a := (L.monoid.map (v i)).hom x) ((map_mul _ _ _).symm.trans (h3.trans (map_mul _ _ _)))⟩
  exact CommMagma.IsLeftCancelMul.toIsCancelMul _

end PrelogStructure

/-! ### Product charts -/

open PrelogStructure

/-- **Product charts** (`proofs.md`, 9.4 (b)): a log structure on a disjoint union has a chart by an integral monoid if it has one on each piece. -/
theorem IsDisjointCover.hasIntegralChart [IsEtaleSheaf 𝒪] {ι : Type} [Finite ι] {Y : ι → 𝒜} {a : ∀ i, X ⟶ Y i} (ha : IsDisjointCover a)
    {L : PrelogStructure 𝒪 X} (hL : L.IsLogStructure) {N : ∀ i, PrelogStructure 𝒪 (Y i)} {h : ∀ i, HomOver (a i) L.monoid (N i).monoid}
    (hh : ∀ i, IsInverseImage (h i)) (H : ∀ i, (N i).HasIntegralChart) : L.HasIntegralChart := by
  classical
  choose P _ _ φ hN ψ hψ hc using H
  let f (i : ι) : (∀ j, P j) →* P i := Pi.evalMonoidHom P i
  obtain ⟨s, hs, -⟩ := ha.existsUnique_lift hL.isMonoidSheaf
    (fun i ↦ (isInverseImage_iff_bijective (ha.isEt i) hL (hh i).isLogStructure (hh i).isOver).mp (hh i))
    (fun i ↦ Category.id_comp (a i)) (F := (Functor.const (Et X)).obj (.of (∀ j, P j))) fun i ↦ ofConst ((ψ i).comp (f i))
  let Ψ : (∀ j, P j) →* L.monoid.obj (self X) := s.sections
  have h1 (i : ι) (x : ∀ j, P j) : (h i).sections (Ψ x) = ψ i (x i) :=
    (HomOver.IsComp.sections (Category.id_comp (a i)) (hs i) x).symm.trans (sections_ofConst _ x)
  let Φ : (∀ j, P j) →* 𝒪.obj X := ((𝒪.map (retr X)).hom : _ →* _).comp ((L.str (self X)).comp Ψ)
  have h2 (x : ∀ j, P j) : L.str (self X) (Ψ x) = toSelf X (Φ x) := by
    refine Eq.trans ?_ (ring_map_comp (retr X) (ofBase (self X)) _)
    rw [retr_ofBase, 𝒪.map_id]
    rfl
  refine ⟨∀ j, P j, inferInstance, inferInstance, Φ, hL, Ψ, h2, isChart_of_cover hL h2 ha.isEt ha.isCovering hh fun i ↦ ?_⟩
  have h3 : IsStrict (α := (φ i).comp (f i)) (β := φ i) (.id _) (f i) rfl := IsStrict.of_section (MonoidHom.mulSingle P i) rfl
    (fun y ↦ Pi.mulSingle_eq_same i y) fun x ↦ ⟨Function.update x i 1, funext fun j ↦ by
      obtain rfl | hj := eq_or_ne j i
      · simp [f]
      · simp [f, hj], Function.update_self ..⟩
  exact ((hc i).comp_isStrict h3).congr (ψ₁ := (h i).sections.comp Ψ) _ (MonoidHom.ext fun x ↦ toSelf_injective (𝒪 := 𝒪) (Y i) ((hψ i (x i)).symm.trans
    ((congrArg _ (h1 i x).symm).trans (str_sections_comp h2 (hh i).isOver x)))) (MonoidHom.ext fun x ↦ (h1 i x).symm) _

end EtaleGeometry

end TauCeti
