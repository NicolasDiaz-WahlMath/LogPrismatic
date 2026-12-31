/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.ChangeOfChart
public import LogPrismatic.Etale.Pullback
public import LogPrismatic.Log.Reduction

/-!
# Inverse images of log structures

Let `g : X ⟶ X'` be a map in a category with étale sites and `L` a log structure on `Et X`. An inverse image of `L` is a log structure `L'`
on `Et X'` with a homomorphism `h : L ⟶ g_* L'` such that every homomorphism from `L` to `g_*` of a log structure factors through exactly
one homomorphism from `L'` (`proofs.md`, 8.9 and 9.3). We also say that `h` is strict. Inverse images always exist, and inverse images of
integral log structures are integral. No charts are needed for this.

## Main definitions

* `EtaleGeometry.PrelogStructure.IsInverseImage h`: the property.

## Main results

* `EtaleGeometry.PrelogStructure.exists_isInverseImage`: existence.
* `EtaleGeometry.PrelogStructure.IsInverseImage.existsUnique_factor_over`: the universal property for homomorphisms over a second map
  `X' ⟶ X''`.
* `EtaleGeometry.PrelogStructure.IsInverseImage.comp_iff`: if `h` is strict, then `h'` is strict if and only if the composition is.
* `EtaleGeometry.PrelogStructure.IsInverseImage.isCancelMul`: inverse images of integral log structures are integral.
* `EtaleGeometry.PrelogStructure.IsAssociated.isInverseImage`: strict maps of prelog rings induce inverse images.
* `EtaleGeometry.PrelogStructure.IsChart.isInverseImage_iff`: strictness in terms of a chart.

## Tau Ceti

Together with `LogPrismatic.Etale.Geometry`.

## References

* K. Kato, *Logarithmic structures of Fontaine–Illusie*, 1.4.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜]

namespace PrelogStructure

open HomOver

variable {𝒪 : 𝒜 ⥤ CommRingCat.{u}} {X X' X'' : 𝒜} {g : X ⟶ X'} {g' : X' ⟶ X''} {g'' : X ⟶ X''}

/-- **Inverse images** (`proofs.md`, 8.9): `h` makes the log structure `L'` an inverse image of `L`. -/
structure IsInverseImage {L : PrelogStructure 𝒪 X} {L' : PrelogStructure 𝒪 X'} (h : HomOver g L.monoid L'.monoid) : Prop where
  isLogStructure : L'.IsLogStructure
  isOver : IsOver g h
  existsUnique_factor {L'' : PrelogStructure 𝒪 X'} (hL'' : L''.IsLogStructure) (t : HomOver g L.monoid L''.monoid) (ht : IsOver g t) :
    ∃! s : L'.monoid ⟶ L''.monoid, s ≫ L''.strHom = L'.strHom ∧ h.postcomp s = t

theorem str_app_of_comp_strHom {L L' : PrelogStructure 𝒪 X} {s : L.monoid ⟶ L'.monoid} (h : s ≫ L'.strHom = L.strHom) (B : Et X)
    (x : L.monoid.obj B) : L'.str B ((s.app B).hom x) = L.str B x :=
  congrArg (fun t : L.monoid ⟶ ringMonoid 𝒪 X ↦ (t.app B).hom x) h

theorem isOver_ofNatTrans_iff {L L' : PrelogStructure 𝒪 X} {s : L.monoid ⟶ L'.monoid} :
    IsOver (𝟙 X) (HomOver.ofNatTrans s) ↔ s ≫ L'.strHom = L.strHom := by
  refine ⟨fun H ↦ ?_, fun H B B' k w x ↦ ?_⟩
  · ext B x
    have h1 := H ((incl X).map (𝟙 B)) (ofBase_map_id _) x
    rw [ofNatTrans_app, map_id_apply] at h1
    refine h1.trans ?_
    rw [CategoryTheory.Functor.map_id, 𝒪.map_id]
    rfl
  · have h1 : k = (incl X).map (homMk k (w.trans (Category.id_comp _))) := (map_homMk _ _).symm
    rw [(ofNatTrans s).app_congr h1 w, ofNatTrans_app, L'.str_map, str_app_of_comp_strHom H, ← h1]

theorem IsOver.postcomp {L : PrelogStructure 𝒪 X} {L' L'' : PrelogStructure 𝒪 X'} {h : HomOver g L.monoid L'.monoid} (hh : IsOver g h)
    {s : L'.monoid ⟶ L''.monoid} (hs : s ≫ L''.strHom = L'.strHom) : IsOver g (h.postcomp s) := fun k w x ↦
  (str_app_of_comp_strHom hs _ _).trans (hh k w x)

theorem IsOver.precomp {L M : PrelogStructure 𝒪 X} {L' : PrelogStructure 𝒪 X'} {h : HomOver g L.monoid L'.monoid} (hh : IsOver g h)
    {s : M.monoid ⟶ L.monoid} (hs : s ≫ L.strHom = M.strHom) : IsOver g (h.precomp s) := fun k w x ↦
  (hh k w _).trans (congrArg _ (str_app_of_comp_strHom hs _ x))

/-- A composition of homomorphisms over the structure sheaves is one. -/
theorem IsOver.of_isComp {L : PrelogStructure 𝒪 X} {L' : PrelogStructure 𝒪 X'} {L'' : PrelogStructure 𝒪 X''} (hg : g ≫ g' = g'')
    {h : HomOver g L.monoid L'.monoid} {h' : HomOver g' L'.monoid L''.monoid} {h'' : HomOver g'' L.monoid L''.monoid} (hh : IsOver g h)
    (hh' : IsOver g' h') (H : IsComp h h' h'') : IsOver g'' h'' := by
  subst hg
  rw [IsComp.unique rfl H (isComp_comp h h')]
  exact IsOver.comp hh hh'

theorem sections_postcomp {L : PrelogStructure 𝒪 X} {L' L'' : PrelogStructure 𝒪 X'} (h : HomOver g L.monoid L'.monoid)
    (s : L'.monoid ⟶ L''.monoid) (x : L.monoid.obj (self X)) : (h.postcomp s).sections x = (s.app _).hom (h.sections x) := rfl

theorem sections_ofNatTrans {F G : Et X ⥤ CommMonCat.{u}} (s : F ⟶ G) (x : F.obj (self X)) :
    (HomOver.ofNatTrans s).sections x = (s.app _).hom x := by
  rw [← (ofNatTrans s).sections_eq ((incl X).map (𝟙 _)) (ofBase_map_id _), ofNatTrans_app, map_id_apply]

theorem isIso_of_bijective {F G : Et X ⥤ CommMonCat.{u}} {s : F ⟶ G} (h : ∀ B, Function.Bijective (s.app B).hom) : IsIso s :=
  have (B : Et X) : IsIso (s.app B) := (ConcreteCategory.isIso_iff_bijective (s.app B)).mpr (h B)
  NatIso.isIso_of_isIso_app s

/-! ### Existence, and the universal property over a second map -/

/-- Inverse images exist, with a stronger universal property than in the definition. -/
private theorem exists_strong [IsEtaleSheaf 𝒪] (L : PrelogStructure 𝒪 X) (g : X ⟶ X') :
    ∃ (L' : PrelogStructure 𝒪 X') (h : HomOver g L.monoid L'.monoid), L'.IsLogStructure ∧ IsOver g h ∧
      (∀ {X'' : 𝒜} {g' : X' ⟶ X''} {g'' : X ⟶ X''} (_ : g ≫ g' = g'') {L'' : PrelogStructure 𝒪 X''} (_ : L''.IsLogStructure)
        (t : HomOver g'' L.monoid L''.monoid) (_ : IsOver g'' t), ∃! s : HomOver g' L'.monoid L''.monoid, IsOver g' s ∧ IsComp h s t) ∧
      ((∀ B, IsCancelMul (L.monoid.obj B)) → ∀ B', IsCancelMul (L'.monoid.obj B')) := by
  obtain ⟨N, h₀, hN, hc⟩ := exists_pullback g L.monoid
  obtain ⟨r, hr, -⟩ := hN (Category.comp_id g) ((ringHomOver 𝒪 g).precomp L.strHom)
  let M : PrelogStructure 𝒪 X' := {
    monoid := N
    str B := (r.toNatTrans.app B).hom
    str_map f x := app_map_apply r.toNatTrans f x }
  have hh₀ : IsOver (M' := M) g h₀ := isOver_iff.mpr hr.eq_postcomp.symm
  obtain ⟨L', η, hη⟩ := exists_isAssociated M
  have hη' : (M.toLogify ≫ η) ≫ L'.strHom = M.strHom := by
    ext B x
    exact (hη.str_app B _).trans (Logification.toRing_of x)
  refine ⟨L', h₀.postcomp (M.toLogify ≫ η), hη.isLogStructure, IsOver.postcomp (L' := M) hh₀ hη', fun {X'' g' g''} hg L'' hL'' t ht ↦ ?_,
    fun h ↦ hη.isCancelMul (hc h)⟩
  obtain ⟨s, hs, hs'⟩ := hN hg t
  have h1 : IsOver (M := M) g' s := isOver_iff.mpr ((hN hg (t.postcomp L''.strHom)).unique
    (y₁ := s.postcomp L''.strHom) (y₂ := (ringHomOver 𝒪 g').precomp M.strHom) (fun u v hu hv w x ↦ congrArg (L''.str _) (hs u v hu hv w x))
    (fun u v hu hv w x ↦ (ht _ w x).trans ((ring_map_comp u v _).trans (congrArg _ (hh₀ u hu x).symm))))
  obtain ⟨s₁, ⟨h2, h3⟩, h4⟩ := hη.existsUnique_extend hL'' s h1
  refine ⟨s₁, ⟨h2, ?_⟩, fun s₂ ⟨h5, h6⟩ ↦ h4 s₂ ⟨h5, hs' _ h6⟩⟩
  change IsComp h₀ (s₁.precomp (M.toLogify ≫ η)) t
  rwa [h3]

variable {L : PrelogStructure 𝒪 X} {L' L₁' L₂' : PrelogStructure 𝒪 X'} {L'' : PrelogStructure 𝒪 X''}

/-- Two inverse images are isomorphic. -/
theorem IsInverseImage.exists_iso {h₁ : HomOver g L.monoid L₁'.monoid} {h₂ : HomOver g L.monoid L₂'.monoid} (H₁ : IsInverseImage h₁)
    (H₂ : IsInverseImage h₂) : ∃ e : L₁'.monoid ≅ L₂'.monoid, e.hom ≫ L₂'.strHom = L₁'.strHom ∧ h₁.postcomp e.hom = h₂ := by
  obtain ⟨a, ⟨ha, ha'⟩, -⟩ := H₁.existsUnique_factor H₂.isLogStructure h₂ H₂.isOver
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := H₂.existsUnique_factor H₁.isLogStructure h₁ H₁.isOver
  refine ⟨⟨a, b, (H₁.existsUnique_factor H₁.isLogStructure h₁ H₁.isOver).unique ⟨by rw [Category.assoc, hb, ha], ?_⟩ ⟨Category.id_comp _, rfl⟩,
    (H₂.existsUnique_factor H₂.isLogStructure h₂ H₂.isOver).unique ⟨by rw [Category.assoc, ha, hb], ?_⟩ ⟨Category.id_comp _, rfl⟩⟩, ha, ha'⟩
  · exact (congrArg (fun k ↦ HomOver.postcomp k b) ha').trans hb'
  · exact (congrArg (fun k ↦ HomOver.postcomp k a) hb').trans ha'

/-- A log structure that is isomorphic to an inverse image is one. -/
theorem IsInverseImage.postcomp_iso {h : HomOver g L.monoid L₁'.monoid} (H : IsInverseImage h) (hL : L₂'.IsLogStructure)
    (e : L₁'.monoid ≅ L₂'.monoid) (he : e.hom ≫ L₂'.strHom = L₁'.strHom) : IsInverseImage (h.postcomp e.hom) where
  isLogStructure := hL
  isOver := IsOver.postcomp H.isOver he
  existsUnique_factor {L₃} hL₃ t ht := by
    obtain ⟨s, ⟨hs, hs'⟩, hu⟩ := H.existsUnique_factor hL₃ t ht
    refine ⟨e.inv ≫ s, ⟨?_, ?_⟩, fun s₁ ⟨h1, h2⟩ ↦ ?_⟩
    · rw [Category.assoc, hs, Iso.inv_comp_eq, he]
    · refine Eq.trans ?_ hs'
      change h.postcomp (e.hom ≫ e.inv ≫ s) = _
      rw [e.hom_inv_id_assoc]
    · rw [← hu (e.hom ≫ s₁) ⟨by rw [Category.assoc, h1, he], h2⟩, e.inv_hom_id_assoc]

section

variable [IsEtaleSheaf 𝒪]

/-- **Existence of inverse images** (`proofs.md`, 9.3 (a)). -/
theorem exists_isInverseImage (L : PrelogStructure 𝒪 X) (g : X ⟶ X') :
    ∃ (L' : PrelogStructure 𝒪 X') (h : HomOver g L.monoid L'.monoid), IsInverseImage h := by
  obtain ⟨L', h, hL', hh, H, -⟩ := exists_strong L g
  refine ⟨L', h, hL', hh, fun {L''} hL'' t ht ↦ ?_⟩
  obtain ⟨s, ⟨hs, hs'⟩, hu⟩ := H (Category.comp_id g) hL'' t ht
  refine ⟨s.toNatTrans, ⟨isOver_ofNatTrans_iff.mp (by rwa [ofNatTrans_toNatTrans]), hs'.eq_postcomp.symm⟩, fun s₁ ⟨h1, h2⟩ ↦ ?_⟩
  rw [← hu (ofNatTrans s₁) ⟨isOver_ofNatTrans_iff.mpr h1, h2 ▸ isComp_postcomp h s₁⟩, toNatTrans_ofNatTrans]

variable {h : HomOver g L.monoid L'.monoid}

/-- Every inverse image has the properties of the one constructed above. -/
private theorem IsInverseImage.exists_iso_strong (H : IsInverseImage h) : ∃ (L₀ : PrelogStructure 𝒪 X') (h₀ : HomOver g L.monoid L₀.monoid)
    (e : L₀.monoid ≅ L'.monoid), e.hom ≫ L'.strHom = L₀.strHom ∧ h₀.postcomp e.hom = h ∧
      (∀ {X'' : 𝒜} {g' : X' ⟶ X''} {g'' : X ⟶ X''} (_ : g ≫ g' = g'') {L'' : PrelogStructure 𝒪 X''} (_ : L''.IsLogStructure)
        (t : HomOver g'' L.monoid L''.monoid) (_ : IsOver g'' t), ∃! s : HomOver g' L₀.monoid L''.monoid, IsOver g' s ∧ IsComp h₀ s t) ∧
      ((∀ B, IsCancelMul (L.monoid.obj B)) → ∀ B', IsCancelMul (L₀.monoid.obj B')) := by
  obtain ⟨L₀, h₀, hL₀, hh₀, H₀, hc⟩ := exists_strong L g
  have H₁ : IsInverseImage h₀ := ⟨hL₀, hh₀, fun {L''} hL'' t ht ↦ by
    obtain ⟨s, ⟨hs, hs'⟩, hu⟩ := H₀ (Category.comp_id g) hL'' t ht
    refine ⟨s.toNatTrans, ⟨isOver_ofNatTrans_iff.mp (by rwa [ofNatTrans_toNatTrans]), hs'.eq_postcomp.symm⟩, fun s₁ ⟨h1, h2⟩ ↦ ?_⟩
    rw [← hu (ofNatTrans s₁) ⟨isOver_ofNatTrans_iff.mpr h1, h2 ▸ isComp_postcomp h₀ s₁⟩, toNatTrans_ofNatTrans]⟩
  obtain ⟨e, he, he'⟩ := H₁.exists_iso H
  exact ⟨L₀, h₀, e, he, he', H₀, hc⟩

/-- **The universal property of inverse images over a second map** (`proofs.md`, 9.3 (b)). -/
theorem IsInverseImage.existsUnique_factor_over (H : IsInverseImage h) (hg : g ≫ g' = g'') (hL'' : L''.IsLogStructure)
    (t : HomOver g'' L.monoid L''.monoid) (ht : IsOver g'' t) : ∃! s : HomOver g' L'.monoid L''.monoid, IsOver g' s ∧ IsComp h s t := by
  obtain ⟨L₀, h₀, e, he, rfl, H₀, -⟩ := H.exists_iso_strong
  obtain ⟨s, ⟨hs, hs'⟩, hu⟩ := H₀ hg hL'' t ht
  have he' : e.inv ≫ L₀.strHom = L'.strHom := by rw [Iso.inv_comp_eq, he]
  have key (a : L₀.monoid ⟶ L₀.monoid) (ha : a = 𝟙 _) : s.precomp a = s := by subst ha; rfl
  refine ⟨s.precomp e.inv, ⟨IsOver.precomp hs he', ?_⟩, fun s₁ ⟨h1, h2⟩ ↦ ?_⟩
  · change IsComp h₀ (s.precomp (e.hom ≫ e.inv)) t
    rwa [key _ e.hom_inv_id]
  · rw [← hu (s₁.precomp e.hom) ⟨IsOver.precomp h1 he, h2⟩]
    change _ = s₁.precomp (e.inv ≫ e.hom)
    rw [e.inv_hom_id]
    rfl

/-- **Inverse images of integral log structures are integral.** -/
theorem IsInverseImage.isCancelMul (H : IsInverseImage h) (hc : ∀ B, IsCancelMul (L.monoid.obj B)) (B' : Et X') :
    IsCancelMul (L'.monoid.obj B') := by
  obtain ⟨L₀, h₀, e, -, -, -, H₀⟩ := H.exists_iso_strong
  have := H₀ hc B'
  have h1 : Function.Injective (e.inv.app B').hom := (ConcreteCategory.bijective_of_isIso (e.inv.app B')).1
  exact Function.Injective.isCancelMul (e.inv.app B').hom h1 (map_mul _)

variable {h' : HomOver g' L'.monoid L''.monoid} {h'' : HomOver g'' L.monoid L''.monoid}

/-- **Composition of strict homomorphisms** (`proofs.md`, 9.3 (b)): if `h` is strict, then `h'` is strict if and only if the composition of
`h` and `h'` is. -/
theorem IsInverseImage.comp_iff (H : IsInverseImage h) (hg : g ≫ g' = g'') (hh' : IsOver g' h') (hc : IsComp h h' h'') :
    IsInverseImage h' ↔ IsInverseImage h'' := by
  have hh'' : IsOver g'' h'' := IsOver.of_isComp hg H.isOver hh' hc
  have key {L₃ : PrelogStructure 𝒪 X''} (s : L''.monoid ⟶ L₃.monoid) : IsComp h (h'.postcomp s) (h''.postcomp s) := fun u v hu hv w x ↦
    congrArg (s.app _).hom (hc u v hu hv w x)
  refine ⟨fun H' ↦ ⟨H'.isLogStructure, hh'', fun {L₃} hL₃ t ht ↦ ?_⟩, fun H'' ↦ ⟨H''.isLogStructure, hh', fun {L₃} hL₃ t ht ↦ ?_⟩⟩
  · obtain ⟨s, ⟨hs, hs'⟩, hu⟩ := H.existsUnique_factor_over hg hL₃ t ht
    obtain ⟨r, ⟨hr, rfl⟩, hu'⟩ := H'.existsUnique_factor hL₃ s hs
    refine ⟨r, ⟨hr, IsComp.unique hg (key r) hs'⟩, fun r' ⟨h1, h2⟩ ↦ hu' r' ⟨h1, hu _ ⟨IsOver.postcomp hh' h1, ?_⟩⟩⟩
    exact h2 ▸ key r'
  · obtain ⟨t', ht'⟩ := exists_isComp h t hg
    have h1 : IsOver g'' t' := IsOver.of_isComp hg H.isOver ht ht'
    obtain ⟨r, ⟨hr, rfl⟩, hu⟩ := H''.existsUnique_factor hL₃ t' h1
    refine ⟨r, ⟨hr, (H.existsUnique_factor_over hg hL₃ _ h1).unique ⟨IsOver.postcomp hh' hr, key r⟩ ⟨ht, ht'⟩⟩, fun r' ⟨h2, h3⟩ ↦ hu r' ⟨h2, ?_⟩⟩
    exact IsComp.unique hg (key r') (h3 ▸ ht')

end

/-- The identity is strict. -/
theorem isInverseImage_id (hL : L.IsLogStructure) : IsInverseImage (HomOver.id L.monoid) where
  isLogStructure := hL
  isOver := isOver_id L
  existsUnique_factor {L''} hL'' t ht := by
    have key (s : L.monoid ⟶ L''.monoid) : (HomOver.id L.monoid).postcomp s = ofNatTrans s := by
      ext B B' k w x
      have h1 : k = (incl X).map (homMk k (w.trans (Category.id_comp _))) := (map_homMk _ _).symm
      rw [postcomp_app, (HomOver.id _).app_congr h1, id_app, app_map_apply, (ofNatTrans s).app_congr h1, ofNatTrans_app]
    refine ⟨t.toNatTrans, ⟨isOver_ofNatTrans_iff.mp (by rwa [ofNatTrans_toNatTrans]), ?_⟩, fun s ⟨_, h2⟩ ↦ ?_⟩
    · rw [key, ofNatTrans_toNatTrans]
    · rw [← h2, key, toNatTrans_ofNatTrans]

/-- **A strict homomorphism over the identity is an isomorphism.** -/
theorem IsInverseImage.bijective_of_id {L₁ : PrelogStructure 𝒪 X} {h : HomOver (𝟙 X) L.monoid L₁.monoid} (H : IsInverseImage h) (hL : L.IsLogStructure)
    (B : Et X) : Function.Bijective (h.toNatTrans.app B).hom := by
  obtain ⟨e, -, he⟩ := (isInverseImage_id hL).exists_iso H
  have h1 : h.toNatTrans = e.hom := by
    ext B x
    rw [← he, toNatTrans_app, postcomp_app, id_app_id]
  rw [h1]
  exact ConcreteCategory.bijective_of_isIso (e.hom.app B)

/-! ### Charts -/

section

variable [IsEtaleSheaf 𝒪] {P P' : Type u} [CommMonoid P] [CommMonoid P'] {φ : P →* 𝒪.obj X} {φ' : P' →* 𝒪.obj X'}
  {η : (const φ).logify.monoid ⟶ L.monoid} {η' : (const φ').logify.monoid ⟶ L'.monoid}

/-- **Strict maps of prelog rings induce inverse images** (`proofs.md`, 8.9). -/
theorem IsAssociated.isInverseImage (hη : IsAssociated η) (hη' : IsAssociated η') {j : P →* P'}
    {w : φ'.comp j = ((𝒪.map g).hom : _ →* _).comp φ} (H : IsStrict (α := φ) (β := φ') ((𝒪.map g).hom) j w)
    {h : HomOver g L.monoid L'.monoid} (hh : IsOver g h) (hj : ∀ x, h.sections (constSections η x) = constSections η' (j x)) :
    IsInverseImage h where
  isLogStructure := hη'.isLogStructure
  isOver := hh
  existsUnique_factor {L''} hL'' t ht := by
    have ht' (x : P) : L''.str (self X') (t.sections (constSections η x)) = toSelf X' ((𝒪.map g).hom (φ x)) :=
      (ht _ (ofBase_selfMap g) _).trans ((congrArg _ (hη.str_constSections x)).trans (map_selfMap_toSelf (φ x)))
    obtain ⟨ψ, h1, h2⟩ := H.exists_extension (hL''.isLogRing (self X')) (ρ := (toSelf (𝒪 := 𝒪) X' : _ →* _)) (a := t.sections.comp (constSections η))
      (MonoidHom.ext ht')
    have hid (x : 𝒪.obj X') : (𝒪.map (𝟙 X')).hom x = x := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (𝒪.map_id X')) x
    obtain ⟨s, ⟨h3, h4⟩, h5⟩ := hη'.existsUnique_of_const (g := 𝟙 X') hL'' ψ fun x ↦
      (DFunLike.congr_fun h1 x).trans (congrArg (toSelf X') (hid (φ' x)).symm)
    have key {s : L'.monoid ⟶ L''.monoid} (hs : s ≫ L''.strHom = L'.strHom) :
        h.postcomp s = t ↔ ∀ x, (ofNatTrans s).sections (constSections η' x) = ψ x := by
      have e₀ (x : P) : (h.postcomp s).sections (constSections η x) = (ofNatTrans s).sections (constSections η' (j x)) := by
        rw [sections_postcomp, sections_ofNatTrans, hj]
      constructor
      · intro e
        refine DFunLike.congr_fun (H.hom_ext (hL''.isLogRing (self X')) (ρ := (toSelf (𝒪 := 𝒪) X' : _ →* _))
          (a := (ofNatTrans s).sections.comp (constSections η')) (b := ψ) (MonoidHom.ext fun x ↦ ?_) h1 (MonoidHom.ext fun x ↦ ?_))
        · exact (congrArg _ (sections_ofNatTrans s _)).trans ((str_app_of_comp_strHom hs _ _).trans (hη'.str_constSections x))
        · exact (e₀ x).symm.trans ((congrArg (fun k : HomOver g L.monoid L''.monoid ↦ k.sections (constSections η x)) e).trans
            (DFunLike.congr_fun h2 x).symm)
      · intro e
        refine (hη.existsUnique_of_const (g := g) hL'' (t.sections.comp (constSections η)) ht').unique ⟨IsOver.postcomp hh hs, fun x ↦ ?_⟩
          ⟨ht, fun _ ↦ rfl⟩
        exact (e₀ x).trans ((e (j x)).trans (DFunLike.congr_fun h2 x))
    refine ⟨s.toNatTrans, ⟨isOver_ofNatTrans_iff.mp (by rwa [ofNatTrans_toNatTrans]), (key (isOver_ofNatTrans_iff.mp
      (by rwa [ofNatTrans_toNatTrans]))).mpr (by rwa [ofNatTrans_toNatTrans])⟩, fun s' ⟨h6, h7⟩ ↦ ?_⟩
    rw [← h5 _ ⟨isOver_ofNatTrans_iff.mpr h6, (key h6).mp h7⟩, toNatTrans_ofNatTrans]

/-- **Existence of inverse images** for log structures associated with a prelog ring `P → 𝒪(X)` (`proofs.md`, 8.9 (a)): the log structure
associated with `P → 𝒪(X) → 𝒪(X')`. -/
theorem IsAssociated.exists_isInverseImage (hη : IsAssociated η) (g : X ⟶ X') : ∃ (L' : PrelogStructure 𝒪 X')
    (η' : (const ((𝒪.map g).hom.toMonoidHom.comp φ)).logify.monoid ⟶ L'.monoid) (h : HomOver g L.monoid L'.monoid),
      IsAssociated η' ∧ IsInverseImage h ∧ ∀ x, h.sections (constSections η x) = constSections η' x := by
  obtain ⟨L', η', hη'⟩ := exists_isAssociated (const ((𝒪.map g).hom.toMonoidHom.comp φ))
  obtain ⟨h, ⟨h1, h2⟩, -⟩ := hη.existsUnique_of_const (g := g) hη'.isLogStructure (constSections η') hη'.str_constSections
  exact ⟨L', η', h, hη', hη.isInverseImage hη' (j := .id P) (IsStrict.baseChange _ φ) h1 h2, h2⟩

omit [IsEtaleSheaf 𝒪] in
/-- Homomorphisms from a log structure with a chart, composed with a map of log structures. -/
theorem constHom_comp {L L₁ : PrelogStructure 𝒪 X} (hL : L.IsLogStructure) (hL₁ : L₁.IsLogStructure) {ψ : P →* L.monoid.obj (self X)}
    (h : ∀ x, L.str (self X) (ψ x) = toSelf X (φ x)) {s : L.monoid ⟶ L₁.monoid} (hs : s ≫ L₁.strHom = L.strHom)
    (h' : ∀ x, L₁.str (self X) ((s.app _).hom.comp ψ x) = toSelf X (φ x)) :
    constHom hL ψ h ≫ s = constHom hL₁ ((s.app _).hom.comp ψ) h' := by
  ext B x
  refine DFunLike.congr_fun (Logification.hom_ext_of_isLogRing (hL₁.isLogRing B) (α := (const φ).str B) (f := .id _)
    (g := ((constHom hL ψ h ≫ s).app B).hom) (MonoidHom.ext fun x ↦ ?_) (MonoidHom.ext (str_constHom hL₁ _ h' B)) (MonoidHom.ext fun m ↦ ?_)) x
  · exact (str_app_of_comp_strHom hs B _).trans (str_constHom hL ψ h B x)
  · refine (congrArg (s.app B).hom (constHom_of hL ψ h B m)).trans (Eq.trans ?_ (constHom_of hL₁ _ h' B m).symm)
    exact app_map_apply s (fromSelf B) (ψ m)

/-- **Strictness in terms of charts** (`proofs.md`, 9.3 (c)): if `P → L(X)` is a chart, then `h` is strict if and only if the composition
`P → L(X) → L'(X')` is a chart. -/
theorem IsChart.isInverseImage_iff {hL : L.IsLogStructure} {ψ : P →* L.monoid.obj (self X)} {hψ : ∀ x, L.str (self X) (ψ x) = toSelf X (φ x)}
    (H : IsChart hL ψ hψ) (hL' : L'.IsLogStructure) {h : HomOver g L.monoid L'.monoid} (hh : IsOver g h)
    (h' : ∀ x, L'.str (self X') (h.sections.comp ψ x) = toSelf X' (((𝒪.map g).hom.toMonoidHom.comp φ) x)) :
    IsInverseImage h ↔ IsChart hL' (h.sections.comp ψ) h' := by
  constructor
  · intro H'
    obtain ⟨L₁, η₁, h₁, hη₁, H₁, e₁⟩ := H.isAssociated.exists_isInverseImage g
    obtain ⟨e, he, rfl⟩ := H₁.exists_iso H'
    have h2 : (h₁.postcomp e.hom).sections.comp ψ = ((e.hom.app _).hom).comp (constSections η₁) := MonoidHom.ext fun x ↦ by
      refine (sections_postcomp h₁ e.hom (ψ x)).trans (congrArg (e.hom.app _).hom ?_)
      rw [← e₁, constSections_constHom]
    have h3 := constHom_comp hη₁.isLogStructure hL' hη₁.str_constSections he (by rw [← h2]; exact h')
    refine IsChart.congr (P := P) (ψ := ((e.hom.app _).hom).comp (constSections η₁)) hL' (h := by rw [← h2]; exact h') ?_ rfl h2.symm h'
    rw [IsChart, ← h3]
    exact hη₁.isChart.comp (.of_bijective fun B ↦ ConcreteCategory.bijective_of_isIso (e.hom.app B))
  · intro H'
    refine H.isAssociated.isInverseImage H'.isAssociated (j := .id P) (IsStrict.baseChange _ φ) hh fun x ↦ ?_
    rw [constSections_constHom, constSections_constHom]
    rfl

end

end PrelogStructure

end EtaleGeometry

end TauCeti
