/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.InverseImage

/-!
# Restriction of log structures along étale maps

Let `g : X ⟶ X'` be an étale map. Objects that are étale over `X'` are étale over `X`, so a log structure on the étale site of `X` can be
restricted to that of `X'`. We show that the restriction is the inverse image, and that strictness can be tested on an étale cover
(`proofs.md`, 9.3 (d) and (e)).

## Main definitions

* `EtaleGeometry.res hg`: the functor `Et X' ⥤ Et X` for an étale map `g : X ⟶ X'`.
* `EtaleGeometry.PrelogStructure.restrict hg L`: the restriction of a prelog structure.

## Main results

* `EtaleGeometry.PrelogStructure.isInverseImage_restrictHom`: the restriction is an inverse image.
* `EtaleGeometry.PrelogStructure.isInverseImage_iff_bijective`: over an étale map, a homomorphism is strict if and only if it is bijective on
  the sections over objects that are étale over `X'`.
* `EtaleGeometry.PrelogStructure.isInverseImage_of_cover`: strictness is local.

## Tau Ceti

Roadmap CrystallineCohomology, CR.5:log-algebra.1.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {X X' : 𝒜} {g : X ⟶ X'}

theorem isIso_homMk {B C : Et X} (k : (incl X).obj B ⟶ (incl X).obj C) (w : ofBase B ≫ k = ofBase C) [IsIso k] : IsIso (homMk k w) :=
  ⟨homMk (inv k) (by rw [← w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]),
    hom_ext (by rw [Functor.map_comp, map_homMk, map_homMk, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]),
    hom_ext (by rw [Functor.map_comp, map_homMk, map_homMk, IsIso.inv_hom_id, CategoryTheory.Functor.map_id])⟩

/-- An étale cover `X ⟶ Y i` of `X`, as a covering family in `Et X`. -/
theorem isCovering_fromSelf {ι : Type} [Finite ι] {Y : ι → 𝒜} {a : ∀ i, X ⟶ Y i}
    (hc : ∀ J : Ideal (red.obj X), (∀ i, J.map (red.map (a i)).hom = ⊤) → J = ⊤) {G : ι → Et X} (e : ∀ i, (incl X).obj (G i) ≅ Y i)
    (he : ∀ i, ofBase (G i) ≫ (e i).hom = a i) : IsCovering fun i ↦ fromSelf (G i) := (isCovering_iff _).mpr fun J hJ ↦ by
  have h6 (i : ι) : (red.map (retr X)) ≫ red.map (a i) = red.map ((incl X).map (fromSelf (G i))) ≫ red.map (e i).hom := by
    rw [← red.map_comp, ← red.map_comp, fromSelf, map_homMk, Category.assoc, he]
  have h7 : J.map (red.map (retr X)).hom = ⊤ := hc _ fun i ↦ by
    rw [Ideal.map_map, ← CommRingCat.hom_comp, h6, CommRingCat.hom_comp, ← Ideal.map_map, hJ i, Ideal.map_top]
  have h8 := congrArg (Ideal.map (red.map (ofBase (self X))).hom) h7
  rwa [Ideal.map_map, ← CommRingCat.hom_comp, ← red.map_comp, retr_ofBase, red.map_id, Ideal.map_top, CommRingCat.hom_id, Ideal.map_id] at h8

/-! ### The restriction functor -/

section Res

variable (hg : isEt g)

/-- An object of `Et X'` as an object of `Et X`. -/
noncomputable def resObj (B : Et X') : Et X := (exists_over (g ≫ ofBase B) (isEt_comp hg (isEt_ofBase B))).choose

/-- The object `resObj hg B` is `B`, up to isomorphism. -/
noncomputable def resIso (B : Et X') : (incl X).obj (resObj hg B) ≅ (incl X').obj B :=
  (exists_over (g ≫ ofBase B) (isEt_comp hg (isEt_ofBase B))).choose_spec.choose

@[reassoc]
theorem ofBase_resIso (B : Et X') : ofBase (resObj hg B) ≫ (resIso hg B).hom = g ≫ ofBase B :=
  (exists_over (g ≫ ofBase B) (isEt_comp hg (isEt_ofBase B))).choose_spec.choose_spec

theorem ofBase_resIso_inv (B : Et X') : g ≫ ofBase B ≫ (resIso hg B).inv = ofBase (resObj hg B) := by
  rw [← ofBase_resIso_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The functor `Et X' ⥤ Et X`** for an étale map `g : X ⟶ X'`. -/
noncomputable abbrev res : Et X' ⥤ Et X where
  obj := resObj hg
  map {B C} f := homMk ((resIso hg B).hom ≫ (incl X').map f ≫ (resIso hg C).inv) (by
    rw [ofBase_resIso_assoc, ofBase_map_assoc, ofBase_resIso_inv])
  map_id B := hom_ext (by rw [map_homMk, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id])
  map_comp f f' := hom_ext (by rw [map_homMk, Functor.map_comp, Functor.map_comp, map_homMk, map_homMk]; simp)

theorem res_map (hg : isEt g) {B C : Et X'} (f : B ⟶ C) :
    (incl X).map ((res hg).map f) = (resIso hg B).hom ≫ (incl X').map f ≫ (resIso hg C).inv := map_homMk _ _

theorem res_map_resIso {B C : Et X'} (f : B ⟶ C) :
    (incl X).map ((res hg).map f) ≫ (resIso hg C).hom = (resIso hg B).hom ≫ (incl X').map f := by
  rw [res_map, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem isCovering_res {ι : Type} [Finite ι] {B : Et X'} {C : ι → Et X'} {f : ∀ i, B ⟶ C i} (hf : IsCovering f) :
    IsCovering fun i ↦ (res hg).map (f i) :=
  isCovering_of_isPushout hf (k := (resIso hg B).inv) (h := fun i ↦ (resIso hg (C i)).inv) fun i ↦
    IsPushout.of_vert_isIso ⟨by rw [res_map, Iso.inv_hom_id_assoc]⟩

/-- An object of `Et X` that receives a map from `res hg B` comes from `Et X'`. -/
theorem exists_res_map {B : Et X'} {Z : Et X} (a : (res hg).obj B ⟶ Z) :
    ∃ (Z' : Et X') (a' : B ⟶ Z') (u : (res hg).obj Z' ≅ Z), (res hg).map a' ≫ u.hom = a := by
  obtain ⟨Z', a', e, he⟩ := exists_map ((resIso hg B).inv ≫ (incl X).map a) (isEt_comp (isEt_of_isIso _) (isEt_map a))
  have h1 : (incl X').map a' = (resIso hg B).inv ≫ (incl X).map a ≫ e.inv := by
    rw [← Category.assoc, ← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  let k := (resIso hg Z').hom ≫ e.hom
  have w : ofBase ((res hg).obj Z') ≫ k = ofBase Z := by
    refine (ofBase_resIso_assoc hg Z' _).trans ?_
    rw [← ofBase_map a', Category.assoc, he, ← Category.assoc, ← Category.assoc, Category.assoc g, ofBase_resIso_inv]
    exact ofBase_map a
  have : IsIso (homMk k w) := isIso_homMk k w
  refine ⟨Z', a', asIso (homMk k w), hom_ext ?_⟩
  rw [Functor.map_comp, res_map, asIso_hom, map_homMk, h1]
  simp [k]

/-- A covering family of `res hg B` in `Et X` comes from a covering family of `B` in `Et X'`. -/
theorem exists_isCovering_res {ι : Type} [Finite ι] {B : Et X'} {Z : ι → Et X} {a : ∀ i, (res hg).obj B ⟶ Z i} (ha : (covers X).IsCovering a) :
    ∃ (Z' : ι → Et X') (a' : ∀ i, B ⟶ Z' i) (u : ∀ i, (res hg).obj (Z' i) ≅ Z i), (covers X').IsCovering a' ∧ ∀ i, (res hg).map (a' i) ≫ (u i).hom = a i := by
  choose Z' a' u hu using fun i ↦ exists_res_map hg (a i)
  refine ⟨Z', a', u, isCovering_of_isPushout ha (k := (resIso hg B).hom) (h := fun i ↦ (incl X).map (u i).inv ≫ (resIso hg (Z' i)).hom) fun i ↦ ?_, hu⟩
  have h1 : IsIso ((incl X).map (u i).inv) := inferInstance
  refine IsPushout.of_vert_isIso ⟨?_⟩
  rw [← hu i, ← Functor.map_comp_assoc, Category.assoc, (u i).hom_inv_id, Category.comp_id, res_map_resIso]

/-- The restriction of a locally bijective map along an étale map is locally bijective. -/
theorem _root_.TauCeti.IsLocallyBijective.res {F G : Et X ⥤ CommMonCat.{u}} {η : F ⟶ G} (h : IsLocallyBijective (covers X) η) :
    IsLocallyBijective (covers X') (Functor.whiskerLeft (EtaleGeometry.res hg) η) where
  exists_map_eq {B x y} e := by
    obtain ⟨ι, _, Z, a, ha, H⟩ := h.exists_map_eq (X := (EtaleGeometry.res hg).obj B) (x := x) (y := y) e
    obtain ⟨Z', a', u, ha', hu⟩ := exists_isCovering_res hg ha
    refine ⟨ι, inferInstance, Z', a', ha', fun i ↦ ?_⟩
    have h1 : (EtaleGeometry.res hg).map (a' i) = a i ≫ (u i).inv := by rw [← hu i, Category.assoc, (u i).hom_inv_id, Category.comp_id]
    change (F.map ((EtaleGeometry.res hg).map (a' i))).hom x = (F.map ((EtaleGeometry.res hg).map (a' i))).hom y
    rw [h1, map_comp_apply, map_comp_apply, H i]
  exists_app_eq {B} s := by
    obtain ⟨ι, _, Z, a, ha, H⟩ := h.exists_app_eq (X := (EtaleGeometry.res hg).obj B) s
    obtain ⟨Z', a', u, ha', hu⟩ := exists_isCovering_res hg ha
    refine ⟨ι, inferInstance, Z', a', ha', fun i ↦ ?_⟩
    obtain ⟨x, hx⟩ := H i
    have h1 : (EtaleGeometry.res hg).map (a' i) = a i ≫ (u i).inv := by rw [← hu i, Category.assoc, (u i).hom_inv_id, Category.comp_id]
    refine ⟨(F.map (u i).inv).hom x, ?_⟩
    change (η.app _).hom ((F.map (u i).inv).hom x) = (G.map ((EtaleGeometry.res hg).map (a' i))).hom s
    rw [h1, map_comp_apply, app_map_apply, hx]

end Res

namespace PrelogStructure

open HomOver

variable {𝒪 : 𝒜 ⥤ CommRingCat.{u}} (hg : isEt g) (L : PrelogStructure 𝒪 X)

/-! ### The restriction -/

/-- **The restriction** of a prelog structure along an étale map. -/
noncomputable def restrict : PrelogStructure 𝒪 X' where
  monoid := res hg ⋙ L.monoid
  str B := ((𝒪.map (resIso hg B).hom).hom : _ →* _).comp (L.str (resObj hg B))
  str_map {_ C} f x := (congrArg (𝒪.map (resIso hg C).hom).hom (L.str_map ((res hg).map f) x)).trans
    ((ring_map_comp _ _ _).symm.trans ((congrArg (fun k ↦ (𝒪.map k).hom (L.str _ x)) (res_map_resIso hg f)).trans (ring_map_comp _ _ _)))

/-- The homomorphism to the restriction. -/
noncomputable def restrictHom : HomOver g L.monoid (L.restrict hg).monoid where
  app {_ B'} k w := (L.monoid.map (homMk (C := resObj hg B') (k ≫ (resIso hg B').inv) (by
    rw [← Category.assoc, w, Category.assoc, ofBase_resIso_inv]))).hom
  map_app k w f' x := (map_comp_apply L.monoid _ ((res hg).map f') x).symm.trans (congrArg (fun a ↦ (L.monoid.map a).hom x) (hom_ext (by
    simp [map_homMk])))
  app_map f k w x := (map_comp_apply L.monoid f _ x).symm.trans (congrArg (fun a ↦ (L.monoid.map a).hom x) (hom_ext (by
    rw [Functor.map_comp, map_homMk, map_homMk, Category.assoc])))

theorem restrictHom_app {B : Et X} {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B')
    (f : B ⟶ resObj hg B') (hf : (incl X).map f ≫ (resIso hg B').hom = k) (x : L.monoid.obj B) :
    (L.restrictHom hg).app k w x = (L.monoid.map f).hom x :=
  congrArg (fun a ↦ (L.monoid.map a).hom x) (hom_ext (by subst hf; simp [map_homMk]))

theorem restrictHom_resIso (B' : Et X') (x : L.monoid.obj (resObj hg B')) :
    (L.restrictHom hg).app (resIso hg B').hom (ofBase_resIso hg B') x = x :=
  (L.restrictHom_app hg _ _ (𝟙 _) (by rw [CategoryTheory.Functor.map_id, Category.id_comp]) x).trans (map_id_apply _ _ x)

theorem isOver_restrictHom : IsOver g (L.restrictHom hg) := fun {B B'} k w x ↦ by
  refine (congrArg (𝒪.map (resIso hg B').hom).hom (L.str_map (homMk _ _) x)).trans ((ring_map_comp _ _ _).symm.trans ?_)
  exact congrArg (fun k ↦ (𝒪.map k).hom (L.str B x)) (by rw [map_homMk, Category.assoc, Iso.inv_hom_id, Category.comp_id])

variable {L}

theorem IsLogStructure.restrict (hL : L.IsLogStructure) : (L.restrict hg).IsLogStructure where
  isMonoidSheaf {_ _ B C} f hf s hs := by
    refine hL.isMonoidSheaf _ (isCovering_res hg hf) s fun i j Z a b e ↦ ?_
    obtain ⟨Z', a', u, rfl⟩ := exists_res_map hg a
    let b₀ : (incl X').obj (C j) ⟶ (incl X').obj Z' := (resIso hg (C j)).inv ≫ (incl X).map (b ≫ u.inv) ≫ (resIso hg Z').hom
    have hb₀ : (incl X').map (f j) ≫ b₀ = (incl X').map (f i ≫ a') := by
      have h1 : (res hg).map (f j) ≫ b ≫ u.inv = (res hg).map (f i ≫ a') := by
        rw [← Category.assoc, ← e, Category.assoc, Category.assoc, u.hom_inv_id, Category.comp_id, Functor.map_comp]
      have h2 : (incl X').map (f j) ≫ (resIso hg (C j)).inv = (resIso hg B).inv ≫ (incl X).map ((res hg).map (f j)) := by
        rw [res_map, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, h2, Category.assoc, ← Functor.map_comp_assoc, h1, res_map_resIso, Iso.inv_hom_id_assoc]
    let b' : C j ⟶ Z' := homMk b₀ (by rw [← ofBase_map (f j), Category.assoc, hb₀, ofBase_map])
    have hb' : (res hg).map b' ≫ u.hom = b := by
      have h1 : (res hg).map b' = b ≫ u.inv := hom_ext (by rw [res_map, map_homMk]; simp [b₀])
      rw [h1, Category.assoc, u.inv_hom_id, Category.comp_id]
    have h1 := hs i j a' b' (hom_ext (by rw [Functor.map_comp (incl X') (f j), map_homMk, hb₀]))
    rw [← hb']
    exact (map_comp_apply L.monoid _ _ _).trans ((congrArg (L.monoid.map u.hom).hom h1).trans (map_comp_apply L.monoid _ _ _).symm)
  isLogRing B := by
    refine isLogRing_iff_existsUnique.mpr fun v ↦ ?_
    have h1 (r : 𝒪.obj ((incl X).obj (resObj hg B))) : (𝒪.map (resIso hg B).inv).hom ((𝒪.map (resIso hg B).hom).hom r) = r := by
      rw [← ring_map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]; rfl
    have h2 (r : 𝒪.obj ((incl X').obj B)) : (𝒪.map (resIso hg B).hom).hom ((𝒪.map (resIso hg B).inv).hom r) = r := by
      rw [← ring_map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]; rfl
    refine (existsUnique_congr fun x ↦ ?_).mp (isLogRing_iff_existsUnique.mp (hL.isLogRing (resObj hg B)) (Units.map (𝒪.map (resIso hg B).inv).hom.toMonoidHom v))
    exact ⟨fun h ↦ (congrArg (𝒪.map (resIso hg B).hom).hom h).trans (h2 _), fun h ↦ (h1 _).symm.trans (congrArg (𝒪.map (resIso hg B).inv).hom h)⟩

/-- **The restriction along an étale map is the inverse image.** -/
theorem isInverseImage_restrictHom (hL : L.IsLogStructure) : IsInverseImage (L.restrictHom hg) where
  isLogStructure := hL.restrict hg
  isOver := L.isOver_restrictHom hg
  existsUnique_factor {N} hN t ht := by
    let s : (L.restrict hg).monoid ⟶ N.monoid := {
      app B := CommMonCat.ofHom (t.app (resIso hg B).hom (ofBase_resIso hg B))
      naturality B C f := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ (t.app_map ((res hg).map f) _ (ofBase_resIso hg C) x).trans
        ((t.app_congr (res_map_resIso hg f) _ x).trans (t.map_app _ (ofBase_resIso hg B) f x).symm)) }
    refine ⟨s, ⟨?_, ?_⟩, fun s' ⟨h1, h2⟩ ↦ ?_⟩
    · ext B x
      exact ht (resIso hg B).hom (ofBase_resIso hg B) x
    · ext B B' k w x
      refine (t.app_map _ (resIso hg B').hom (ofBase_resIso hg B') x).trans (t.app_congr ?_ _ x)
      rw [map_homMk, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · ext B x
      refine Eq.trans ?_ (congrArg (fun a : HomOver g L.monoid N.monoid ↦ a.app (resIso hg B).hom (ofBase_resIso hg B) x) h2)
      exact congrArg (s'.app B).hom (L.restrictHom_resIso hg B x).symm

variable {L' : PrelogStructure 𝒪 X'} {h : HomOver g L.monoid L'.monoid}

include hg in
/-- **Strictness over étale maps** (`proofs.md`, 9.3 (d)): the sections of `L'` over an object that is étale over `X'` are the sections of `L`
over the same object. -/
theorem isInverseImage_iff_bijective (hL : L.IsLogStructure) (hL' : L'.IsLogStructure) (hh : IsOver g h) : IsInverseImage h ↔
    ∀ {B : Et X} {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B'), IsIso k → Function.Bijective (h.app k w) := by
  have H := isInverseImage_restrictHom hg hL
  refine ⟨fun H' B B' k w hk ↦ ?_, fun H' ↦ ?_⟩
  · obtain ⟨e, -, rfl⟩ := H.exists_iso H'
    have w' : ofBase B ≫ k ≫ (resIso hg B').inv = ofBase (resObj hg B') := by rw [← Category.assoc, w, Category.assoc, ofBase_resIso_inv]
    have : IsIso (homMk (C := resObj hg B') (k ≫ (resIso hg B').inv) w') := isIso_homMk _ _
    exact (ConcreteCategory.bijective_of_isIso (e.hom.app B')).comp (ConcreteCategory.bijective_of_isIso (L.monoid.map (homMk _ w')))
  · obtain ⟨s, ⟨hs, rfl⟩, -⟩ := H.existsUnique_factor hL' h hh
    have h1 (B : Et X') : Function.Bijective (s.app B).hom := by
      refine (Function.Bijective.of_comp_iff (s.app B).hom ?_).mp (H' (resIso hg B).hom (ofBase_resIso hg B) inferInstance)
      rw [show ⇑((L.restrictHom hg).app (resIso hg B).hom (ofBase_resIso hg B)) = id from funext (L.restrictHom_resIso hg B)]
      exact Function.bijective_id
    have := isIso_of_bijective h1
    exact H.postcomp_iso hL' (asIso s) hs

/-- **Strictness is local** (`proofs.md`, 9.3 (e)): it can be tested on an étale cover of `X'`. -/
theorem isInverseImage_of_cover [IsEtaleSheaf 𝒪] (hL' : L'.IsLogStructure) (hh : IsOver g h) {ι : Type} [Finite ι] {Y : ι → 𝒜}
    {a : ∀ i, X' ⟶ Y i} (ha : ∀ i, isEt (a i)) (hc : ∀ J : Ideal (red.obj X'), (∀ i, J.map (red.map (a i)).hom = ⊤) → J = ⊤)
    {N : ∀ i, PrelogStructure 𝒪 (Y i)} {h₁ : ∀ i, HomOver (a i) L'.monoid (N i).monoid} (H₁ : ∀ i, IsInverseImage (h₁ i))
    {b : ∀ i, X ⟶ Y i} (hb : ∀ i, g ≫ a i = b i) {h₂ : ∀ i, HomOver (b i) L.monoid (N i).monoid} (hcomp : ∀ i, IsComp h (h₁ i) (h₂ i))
    (H₂ : ∀ i, IsInverseImage (h₂ i)) : IsInverseImage h := by
  obtain ⟨L₁, h₀, H₀⟩ := exists_isInverseImage L g
  obtain ⟨s, ⟨hs, rfl⟩, -⟩ := H₀.existsUnique_factor hL' h hh
  have h3 (i : ι) : IsInverseImage ((h₁ i).precomp s) := (H₀.comp_iff (hb i) (IsOver.precomp (H₁ i).isOver hs)
    fun u v hu hv w x ↦ hcomp i u v hu hv w x).mpr (H₂ i)
  have h4 : IsLocallyBijective (covers X') s := .of_exists_isCover fun B ↦ by
    choose G e he using fun i ↦ exists_over (a i) (ha i)
    have h5 : (covers X').IsCovering fun i ↦ fromSelf (G i) := isCovering_fromSelf hc e he
    obtain ⟨D, u, v, w, hv⟩ := (covers X').exists_baseChange h5 (fromSelf B)
    refine ⟨ι, inferInstance, D, v, hv, fun i ↦ ?_⟩
    obtain ⟨E, e', he'⟩ := exists_over ((e i).inv ≫ (incl X').map (u i)) (isEt_comp (isEt_of_isIso _) (isEt_map (u i)))
    have w' : ofBase (D i) ≫ e'.inv = a i ≫ ofBase E := by
      rw [Iso.comp_inv_eq, Category.assoc, he', ← he i, Category.assoc, Iso.hom_inv_id_assoc, ofBase_map]
    exact (Function.Bijective.of_comp_iff' ((isInverseImage_iff_bijective (ha i) hL' (H₁ i).isLogStructure (H₁ i).isOver).mp (H₁ i) e'.inv w'
      inferInstance) _).mp ((isInverseImage_iff_bijective (ha i) H₀.isLogStructure (H₁ i).isLogStructure (h3 i).isOver).mp (h3 i) e'.inv w' inferInstance)
  have := isIso_of_bijective (h4.bijective H₀.isLogStructure.isMonoidSheaf hL'.isMonoidSheaf)
  exact H₀.postcomp_iso hL' (asIso s) hs

end PrelogStructure

end EtaleGeometry

end TauCeti
