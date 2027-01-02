/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Category.CoveringFamilies
public import LogPrismatic.Flat.Family
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Categories whose objects have étale sites

Log structures are needed on two kinds of étale sites: that of `Spf R` for a `p`-complete ring `R`, and that of `Spf A` for a bounded
prism `(A, I)`, with both sheaves of rings `𝒪` and `𝒪 / I` (`proofs.md`, 8.1, 9.2 and 9.3). The theory of log structures uses only a few
properties of these sites, and also has to compare sites of different objects. We collect the properties in a class.

An *étale geometry* on a category `𝒜` consists of a functor `red` from `𝒜` to rings, a class of étale maps, and for every object `X`
the category `Et X` of the objects that are étale over `X`. The two main axioms are:

* maps out of `Z`, for an étale map `Y ⟶ Z`, are determined by their restrictions to `Y` and by their images under `red`;
* every étale `red X`-algebra is `red Y` for some étale map `X ⟶ Y`.

For a `p`-complete ring `red R = R / p`, and for a bounded prism `red (A, I) = A / ((p) + I)`. So `Et X` is equivalent to the category
of étale `red X`-algebras. We keep it as a separate field, so that in the examples it is the category that one expects.

## Main definitions

* `EtaleGeometry 𝒜`: the class.
* `EtaleGeometry.covers X`: the covering families in `Et X`.

## Main results

* `EtaleGeometry.exists_isPushout`: étale maps have pushouts along all maps.
* `EtaleGeometry.exists_isCovering_over`: the pushout of a covering family along a map `X ⟶ X'`.
* The instance `EssentiallySmall (Et X)`.

## Tau Ceti

[PrismaticCohomologyPartI], §0.28. If Tau Ceti gets étale sites of formal schemes, they give an instance of this class.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

/-- **A category whose objects have étale sites**, see the introduction to this file. -/
class EtaleGeometry (𝒜 : Type (u + 1)) [Category.{u} 𝒜] where
  /-- The functor to rings that describes étale maps, for example `R ↦ R / p`. -/
  red : 𝒜 ⥤ CommRingCat.{u}
  /-- The étale maps. -/
  isEt : MorphismProperty 𝒜
  /-- The category of the objects that are étale over `X`. -/
  Et : 𝒜 → Type (u + 1)
  /-- The maps in `Et X`. -/
  [category (X : 𝒜) : Category.{u} (Et X)]
  /-- The underlying objects of `𝒜`. -/
  incl (X : 𝒜) : Et X ⥤ 𝒜
  /-- The structure map. -/
  ofBase {X : 𝒜} (B : Et X) : X ⟶ (incl X).obj B
  ofBase_map {X : 𝒜} {B C : Et X} (f : B ⟶ C) : ofBase B ≫ (incl X).map f = ofBase C
  /-- Maps in `Et X` are the maps under `X`. -/
  homMk {X : 𝒜} {B C : Et X} (k : (incl X).obj B ⟶ (incl X).obj C) (w : ofBase B ≫ k = ofBase C) : B ⟶ C
  map_homMk {X : 𝒜} {B C : Et X} (k : (incl X).obj B ⟶ (incl X).obj C) (w : ofBase B ≫ k = ofBase C) : (incl X).map (homMk k w) = k
  hom_ext {X : 𝒜} {B C : Et X} {f g : B ⟶ C} (h : (incl X).map f = (incl X).map g) : f = g
  /-- The object `X` of `Et X`. -/
  self (X : 𝒜) : Et X
  /-- The identification of `self X` with `X`. -/
  retr (X : 𝒜) : (incl X).obj (self X) ⟶ X
  ofBase_retr (X : 𝒜) : ofBase (self X) ≫ retr X = 𝟙 X
  retr_ofBase (X : 𝒜) : retr X ≫ ofBase (self X) = 𝟙 _
  isEt_ofBase {X : 𝒜} (B : Et X) : isEt (ofBase B)
  exists_over {X Y : 𝒜} (f : X ⟶ Y) (hf : isEt f) : ∃ (B : Et X) (e : (incl X).obj B ≅ Y), ofBase B ≫ e.hom = f
  isEt_of_isIso {X Y : 𝒜} (f : X ⟶ Y) [IsIso f] : isEt f
  isEt_comp {X Y Z : 𝒜} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : isEt f) (hg : isEt g) : isEt (f ≫ g)
  isEt_of_postcomp {X Y Z : 𝒜} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : isEt f) (hfg : isEt (f ≫ g)) : isEt g
  isEt_red {X Y : 𝒜} {f : X ⟶ Y} (hf : isEt f) : (red.map f).hom.Etale
  existsUnique_lift {Y Z T : 𝒜} {f : Y ⟶ Z} (hf : isEt f) (t : Y ⟶ T) (g₀ : red.obj Z ⟶ red.obj T) (h : red.map f ≫ g₀ = red.map t) :
    ∃! g : Z ⟶ T, f ≫ g = t ∧ red.map g = g₀
  exists_isEt (X : 𝒜) {E : CommRingCat.{u}} (a : red.obj X ⟶ E) (ha : a.hom.Etale) :
    ∃ (Y : 𝒜) (f : X ⟶ Y), isEt f ∧ ∃ e : red.obj Y ≅ E, red.map f ≫ e.hom = a
  /-- The covering families in `Et X`. -/
  IsCovering {X : 𝒜} {ι : Type} [Finite ι] {B : Et X} {C : ι → Et X} (f : ∀ i, B ⟶ C i) : Prop
  isCovering_iff {X : 𝒜} {ι : Type} [Finite ι] {B : Et X} {C : ι → Et X} (f : ∀ i, B ⟶ C i) :
    IsCovering f ↔ ∀ J : Ideal (red.obj ((incl X).obj B)), (∀ i, J.map (red.map ((incl X).map (f i))).hom = ⊤) → J = ⊤

namespace EtaleGeometry

attribute [instance_reducible, instance] category

attribute [reassoc] ofBase_map

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {X X' : 𝒜}

/-- An étale map is an isomorphism if its reduction is one. -/
theorem isIso_of_isEt {Y Z : 𝒜} {f : Y ⟶ Z} (hf : isEt f) [IsIso (red.map f)] : IsIso f := by
  obtain ⟨g, ⟨h1, h2⟩, -⟩ := existsUnique_lift hf (𝟙 Y) (inv (red.map f)) (by rw [IsIso.hom_inv_id, red.map_id])
  refine ⟨g, h1, (existsUnique_lift hf f (𝟙 _) (Category.comp_id _)).unique ⟨?_, ?_⟩ ⟨Category.comp_id f, red.map_id _⟩⟩
  · rw [← Category.assoc, h1, Category.id_comp]
  · rw [red.map_comp, h2, IsIso.inv_hom_id]

/-! ### Pushouts -/

/-- **Étale maps have pushouts along all maps** (`proofs.md`, 8.1 (d) and 9.2 (c)). They are étale, and `red` preserves them. -/
theorem exists_isPushout {Y Z T : 𝒜} {f : Y ⟶ Z} (hf : isEt f) (g : Y ⟶ T) : ∃ (D : 𝒜) (h : Z ⟶ D) (i : T ⟶ D),
    IsPushout f g h i ∧ isEt i ∧ IsPushout (red.map f) (red.map g) (red.map h) (red.map i) := by
  have sq := IsPushout.of_hasPushout (red.map f) (red.map g)
  have h1 : (pushout.inr (red.map f) (red.map g)).hom.Etale := by
    have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr RingHom.Etale.isStableUnderBaseChange
    exact MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty RingHom.Etale) sq.flip (isEt_red hf)
  obtain ⟨D, i, hi, e, he⟩ := exists_isEt T _ h1
  obtain ⟨h, ⟨hh, hh'⟩, -⟩ := existsUnique_lift hf (g ≫ i) (pushout.inl _ _ ≫ e.inv) (by
    rw [reassoc_of% sq.w, ← he, Category.assoc, e.hom_inv_id, Category.comp_id, red.map_comp])
  have sq' : IsPushout (red.map f) (red.map g) (red.map h) (red.map i) :=
    sq.of_iso (.refl _) (.refl _) (.refl _) e.symm (by simp) (by simp) (by simp [hh']) (by simp [← he])
  refine ⟨D, h, i, ⟨⟨hh⟩, ⟨PushoutCocone.IsColimit.mk hh (fun s ↦ (existsUnique_lift hi s.inr (sq'.desc (red.map s.inl) (red.map s.inr)
    (by rw [← red.map_comp, s.condition, red.map_comp])) (sq'.inr_desc _ _ _)).choose) (fun s ↦ ?_) (fun s ↦ ?_) fun s m h1 h2 ↦ ?_⟩⟩,
      hi, sq'⟩
  all_goals
    have H := (existsUnique_lift hi s.inr (sq'.desc (red.map s.inl) (red.map s.inr)
      (by rw [← red.map_comp, s.condition, red.map_comp])) (sq'.inr_desc _ _ _)).choose_spec
  · refine (existsUnique_lift hf (g ≫ s.inr) (red.map s.inl) (by rw [← red.map_comp, s.condition])).unique ⟨?_, ?_⟩ ⟨s.condition, rfl⟩
    · rw [reassoc_of% hh, H.1.1]
    · rw [red.map_comp, H.1.2, sq'.inl_desc]
  · exact H.1.1
  · refine H.2 m ⟨h2, sq'.hom_ext ?_ ?_⟩
    · rw [← red.map_comp, h1, sq'.inl_desc]
    · rw [← red.map_comp, h2, sq'.inr_desc]

/-- Every pushout along an étale map is as in `exists_isPushout`. -/
theorem isEt_of_isPushout {Y Z T D : 𝒜} {f : Y ⟶ Z} {g : Y ⟶ T} {h : Z ⟶ D} {i : T ⟶ D} (sq : IsPushout f g h i) (hf : isEt f) :
    isEt i ∧ IsPushout (red.map f) (red.map g) (red.map h) (red.map i) := by
  obtain ⟨D', h', i', sq', hi', sr⟩ := exists_isPushout hf g
  let e := sq'.isoIsPushout _ _ sq
  have hi : i' ≫ e.hom = i := sq'.inr_isoIsPushout_hom _ _ sq
  have hh : h' ≫ e.hom = h := sq'.inl_isoIsPushout_hom _ _ sq
  refine ⟨hi ▸ isEt_comp hi' (isEt_of_isIso e.hom), sr.of_iso (.refl _) (.refl _) (.refl _) (red.mapIso e) ?_ ?_ ?_ ?_⟩
  · simp
  · simp
  · simp [← hh]
  · simp [← hi]

/-! ### The category `Et X` -/

/-- Maps in `Et X` are étale. -/
theorem isEt_map {B C : Et X} (f : B ⟶ C) : isEt ((incl X).map f) :=
  isEt_of_postcomp (isEt_ofBase B) ((ofBase_map f).symm ▸ isEt_ofBase C)

/-- Every object receives a map from `self X`. -/
def fromSelf (B : Et X) : self X ⟶ B := homMk (retr X ≫ ofBase B) (by rw [← Category.assoc, ofBase_retr, Category.id_comp])

theorem self_hom_ext {B : Et X} (f g : self X ⟶ B) : f = g := hom_ext (by
  rw [← Category.id_comp ((incl X).map f), ← Category.id_comp ((incl X).map g), ← retr_ofBase, Category.assoc, Category.assoc, ofBase_map, ofBase_map])

/-- Maps out of `self X` are determined by their restriction to `X`. -/
theorem eq_of_ofBase_self {Y : 𝒜} {k k' : (incl X).obj (self X) ⟶ Y} (h : ofBase (self X) ≫ k = ofBase (self X) ≫ k') : k = k' := by
  rw [← Category.id_comp k, ← Category.id_comp k', ← retr_ofBase, Category.assoc, Category.assoc, h]

theorem homMk_comp {B C D : Et X} (k : (incl X).obj B ⟶ (incl X).obj C) (w : ofBase B ≫ k = ofBase C) (f : C ⟶ D) :
    homMk k w ≫ f = homMk (k ≫ (incl X).map f) (by rw [← Category.assoc, w, ofBase_map]) :=
  hom_ext (by rw [Functor.map_comp, map_homMk, map_homMk])

theorem comp_homMk {B C D : Et X} (f : B ⟶ C) (k : (incl X).obj C ⟶ (incl X).obj D) (w : ofBase C ≫ k = ofBase D) :
    f ≫ homMk k w = homMk ((incl X).map f ≫ k) (by rw [← Category.assoc, ofBase_map, w]) :=
  hom_ext (by rw [Functor.map_comp, map_homMk, map_homMk])

/-- An étale map from an object of `Et X` gives an object of `Et X`. -/
theorem exists_map {B : Et X} {Y : 𝒜} (f : (incl X).obj B ⟶ Y) (hf : isEt f) :
    ∃ (C : Et X) (f' : B ⟶ C) (e : (incl X).obj C ≅ Y), (incl X).map f' ≫ e.hom = f := by
  obtain ⟨C, e, he⟩ := exists_over (ofBase B ≫ f) (isEt_comp (isEt_ofBase B) hf)
  refine ⟨C, homMk (f ≫ e.inv) ?_, e, ?_⟩
  · rw [← Category.assoc, ← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  · rw [map_homMk, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- The category `Et X` has pushouts, and they are pushouts in `𝒜`. -/
theorem exists_isPushout_map {B C D : Et X} (f : B ⟶ C) (g : B ⟶ D) : ∃ (E : Et X) (h : C ⟶ E) (i : D ⟶ E),
    f ≫ h = g ≫ i ∧ IsPushout ((incl X).map f) ((incl X).map g) ((incl X).map h) ((incl X).map i) := by
  obtain ⟨Y, h, i, sq, hi, -⟩ := exists_isPushout (isEt_map f) ((incl X).map g)
  obtain ⟨E, i', e, he⟩ := exists_map i hi
  have w : ofBase C ≫ h ≫ e.inv = ofBase E := by
    rw [← ofBase_map f, Category.assoc, reassoc_of% sq.w, ← he, Category.assoc, e.hom_inv_id, Category.comp_id, ofBase_map_assoc, ofBase_map]
  have h1 : (incl X).map (homMk (h ≫ e.inv) w) = h ≫ e.inv := map_homMk _ _
  have h2 : (incl X).map i' = i ≫ e.inv := by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  have sq' : IsPushout ((incl X).map f) ((incl X).map g) ((incl X).map (homMk (h ≫ e.inv) w)) ((incl X).map i') :=
    sq.of_iso (.refl _) (.refl _) (.refl _) e.symm (by simp) (by simp) (by simp [h1]) (by simp [h2])
  exact ⟨E, _, i', hom_ext (by rw [Functor.map_comp, sq'.w, Functor.map_comp]), sq'⟩

/-! ### Covering families -/

/-- **Base change of covering families**, in terms of pushouts. -/
theorem isCovering_of_isPushout {ι : Type} [Finite ι] {B : Et X} {C : ι → Et X} {f : ∀ i, B ⟶ C i} (hf : IsCovering f)
    {B' : Et X'} {C' : ι → Et X'} {f' : ∀ i, B' ⟶ C' i} {k : (incl X).obj B ⟶ (incl X').obj B'}
    {h : ∀ i, (incl X).obj (C i) ⟶ (incl X').obj (C' i)} (sq : ∀ i, IsPushout ((incl X).map (f i)) k (h i) ((incl X').map (f' i))) :
    IsCovering f' := by
  rw [isCovering_iff] at hf ⊢
  intro J hJ
  refine ideal_eq_top_of_isPushout (fun i ↦ (isEt_of_isPushout (sq i) (isEt_map (f i))).2) (faithfullyFlat_pi _ (fun i ↦ ?_) hf) hJ
  exact (RingHom.Etale.iff_flat_and_formallyUnramified.mp (isEt_red (isEt_map (f i)))).1

/-- **The pushout of a covering family** along a map over `g : X ⟶ X'` is a covering family (`proofs.md`, 8.2 (c)). -/
theorem exists_isCovering_over {g : X ⟶ X'} {ι : Type} [Finite ι] {B : Et X} {C : ι → Et X} {f : ∀ i, B ⟶ C i} (hf : IsCovering f)
    {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B') : ∃ (C' : ι → Et X') (f' : ∀ i, B' ⟶ C' i)
      (h : ∀ i, (incl X).obj (C i) ⟶ (incl X').obj (C' i)), IsCovering f' ∧
        ∀ i, (incl X).map (f i) ≫ h i = k ≫ (incl X').map (f' i) ∧ ofBase (C i) ≫ h i = g ≫ ofBase (C' i) := by
  have H (i : ι) : ∃ (C' : Et X') (f' : B' ⟶ C') (h : (incl X).obj (C i) ⟶ (incl X').obj C'),
      IsPushout ((incl X).map (f i)) k h ((incl X').map f') := by
    obtain ⟨D, h, j, sq, hj, -⟩ := exists_isPushout (isEt_map (f i)) k
    obtain ⟨C', f', e, he⟩ := exists_map j hj
    have h2 : (incl X').map f' = j ≫ e.inv := by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact ⟨C', f', h ≫ e.inv, sq.of_iso (.refl _) (.refl _) (.refl _) e.symm (by simp) (by simp) (by simp) (by simp [h2])⟩
  choose C' f' h sq using H
  refine ⟨C', f', h, isCovering_of_isPushout hf sq, fun i ↦ ⟨(sq i).w, ?_⟩⟩
  rw [← ofBase_map (f i), Category.assoc, (sq i).w, reassoc_of% w, ofBase_map]

theorem isCovering_unit {B C : Et X} (f : B ⟶ C) [IsIso f] : IsCovering fun _ : Unit ↦ f := (isCovering_iff _).mpr fun J hJ ↦ by
  have h1 := hJ ()
  have h2 : (red.map ((incl X).map (inv f))).hom.comp (red.map ((incl X).map f)).hom = .id _ := by
    rw [← CommRingCat.hom_comp, ← red.map_comp, ← (incl X).map_comp, IsIso.hom_inv_id, (incl X).map_id, red.map_id]; rfl
  rw [← Ideal.map_id J, ← h2, ← Ideal.map_map, h1, Ideal.map_top]

variable (X) in
/-- **The covering families** in the category `Et X`. -/
def covers : CoveringFamilies (Et X) where
  IsCovering := IsCovering
  isCovering_id _ := isCovering_unit _
  isCovering_sigma {ι _ B C f} hf {κ _ D g} hg := (isCovering_iff _).mpr fun J hJ ↦ (isCovering_iff _).mp hf J fun i ↦
    (isCovering_iff _).mp (hg i) _ fun j ↦ by
      rw [Ideal.map_map, ← CommRingCat.hom_comp, ← red.map_comp, ← Functor.map_comp]
      exact hJ ⟨i, j⟩
  exists_baseChange {ι _ B B' C f} hf g := by
    choose D h k w sq using fun i ↦ exists_isPushout_map (f i) g
    exact ⟨D, h, k, w, isCovering_of_isPushout hf sq⟩

/-- Two maps in `Et X` out of `B` that become equal in an object `T` of `𝒜` factor through a third one. -/
theorem exists_common {B C₁ C₂ : Et X} (f₁ : B ⟶ C₁) (f₂ : B ⟶ C₂) {T : 𝒜} (h₁ : (incl X).obj C₁ ⟶ T) (h₂ : (incl X).obj C₂ ⟶ T)
    (h : (incl X).map f₁ ≫ h₁ = (incl X).map f₂ ≫ h₂) : ∃ (D : Et X) (a₁ : C₁ ⟶ D) (a₂ : C₂ ⟶ D) (d : (incl X).obj D ⟶ T),
      f₁ ≫ a₁ = f₂ ≫ a₂ ∧ (incl X).map a₁ ≫ d = h₁ ∧ (incl X).map a₂ ≫ d = h₂ := by
  obtain ⟨D, a₁, a₂, w, sq⟩ := exists_isPushout_map f₁ f₂
  exact ⟨D, a₁, a₂, sq.desc _ _ h, w, sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩

/-- The pushout of an object of `Et X` along `g : X ⟶ X'`. -/
theorem exists_isPushout_ofBase (g : X ⟶ X') (B : Et X) : ∃ (B' : Et X') (k : (incl X).obj B ⟶ (incl X').obj B'),
    IsPushout (ofBase B) g k (ofBase B') := by
  obtain ⟨D, k, i, sq, hi, -⟩ := exists_isPushout (isEt_ofBase B) g
  obtain ⟨B', e, he⟩ := exists_over i hi
  have h2 : ofBase B' = i ≫ e.inv := by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  exact ⟨B', k ≫ e.inv, sq.of_iso (.refl _) (.refl _) (.refl _) e.symm (by simp) (by simp) (by simp) (by simp [h2])⟩

/-! ### Size -/

/-- A finitely generated algebra is a quotient of a polynomial ring in finitely many variables. -/
theorem _root_.RingHom.FiniteType.exists_quotient_ringEquiv {A B : Type u} [CommRing A] [CommRing B] {f : A →+* B} (hf : f.FiniteType) :
    ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) A)) (e : (MvPolynomial (Fin n) A ⧸ I) ≃+* B),
      ∀ x, e (Ideal.Quotient.mk I (MvPolynomial.C x)) = f x := by
  algebraize [f]
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType A B›
  refine ⟨n, RingHom.ker g.toRingHom, RingHom.quotientKerEquivOfSurjective (f := g.toRingHom) hg, fun x ↦ ?_⟩
  exact (RingHom.kerLift_mk g.toRingHom _).trans (g.commutes x)

/-- Objects of `Et X` with isomorphic images under `red` are isomorphic. -/
theorem nonempty_iso {B C : Et X} (e : red.obj ((incl X).obj B) ≅ red.obj ((incl X).obj C)) (h : red.map (ofBase B) ≫ e.hom = red.map (ofBase C)) :
    Nonempty (B ≅ C) := by
  have h' : red.map (ofBase C) ≫ e.inv = red.map (ofBase B) := by rw [← h, Category.assoc, e.hom_inv_id, Category.comp_id]
  obtain ⟨a, ⟨ha, ha'⟩, -⟩ := existsUnique_lift (isEt_ofBase B) (ofBase C) e.hom h
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := existsUnique_lift (isEt_ofBase C) (ofBase B) e.inv h'
  refine ⟨homMk a ha, homMk b hb, hom_ext ?_, hom_ext ?_⟩
  · rw [Functor.map_comp, map_homMk, map_homMk, CategoryTheory.Functor.map_id]
    exact (existsUnique_lift (isEt_ofBase B) (ofBase B) (𝟙 _) (Category.comp_id _)).unique ⟨by rw [reassoc_of% ha, hb],
      by rw [red.map_comp, ha', hb', e.hom_inv_id]⟩ ⟨Category.comp_id _, red.map_id _⟩
  · rw [Functor.map_comp, map_homMk, map_homMk, CategoryTheory.Functor.map_id]
    exact (existsUnique_lift (isEt_ofBase C) (ofBase C) (𝟙 _) (Category.comp_id _)).unique ⟨by rw [reassoc_of% hb, ha],
      by rw [red.map_comp, ha', hb', e.inv_hom_id]⟩ ⟨Category.comp_id _, red.map_id _⟩

/-- **The category `Et X` is essentially small** (`proofs.md`, 8.2 (b) and 9.2 (a)). -/
instance : EssentiallySmall.{u} (Et X) := by
  let A₁ := red.obj X
  have key (B : Et X) : ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) A₁)) (e : (MvPolynomial (Fin n) A₁ ⧸ I) ≃+* red.obj ((incl X).obj B)),
      ∀ x, e (Ideal.Quotient.mk I (MvPolynomial.C x)) = (red.map (ofBase B)).hom x := by
    refine RingHom.FiniteType.exists_quotient_ringEquiv (f := (red.map (ofBase B)).hom) ?_
    have h := isEt_red (isEt_ofBase B)
    algebraize [(red.map (ofBase B)).hom]
    exact (inferInstance : Algebra.FiniteType (red.obj X) (red.obj ((incl X).obj B)))
  choose n I e he using key
  have : LocallySmall.{u} (Et X) := inferInstance
  refine essentiallySmall_iff.{u} _ |>.mpr ⟨?_, inferInstance⟩
  let F (B : Skeleton (Et X)) : Σ n : ℕ, Ideal (MvPolynomial (Fin n) A₁) := ⟨n (Quotient.out B), I (Quotient.out B)⟩
  refine small_of_injective (f := F) fun B C h ↦ ?_
  have h1 (n' : ℕ) (I' : Ideal (MvPolynomial (Fin n') A₁)) (h : (⟨n', I'⟩ : Σ n : ℕ, Ideal (MvPolynomial (Fin n) A₁)) = F C) :
      ∃ e' : (MvPolynomial (Fin n') A₁ ⧸ I') ≃+* red.obj ((incl X).obj (Quotient.out C)),
        ∀ x, e' (Ideal.Quotient.mk I' (MvPolynomial.C x)) = (red.map (ofBase (Quotient.out C))).hom x := by
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq h
    exact ⟨e _, he _⟩
  obtain ⟨e', he'⟩ := h1 _ _ h
  refine Quotient.out_equiv_out.mp (nonempty_iso ((e (Quotient.out B)).symm.trans e').toCommRingCatIso (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)))
  exact (congrArg e' ((congrArg (e (Quotient.out B)).symm (he (Quotient.out B) x).symm).trans
    ((e (Quotient.out B)).symm_apply_apply _))).trans (he' x)

end EtaleGeometry

end TauCeti
