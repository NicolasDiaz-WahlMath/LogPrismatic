/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.Restriction

/-!
# Log structures on disjoint unions

Let `a i : X ⟶ Y i` be finitely many étale maps that present `X` as the disjoint union of the `Y i`, in the geometric direction. A log structure
on `X` is the same as a family of log structures on the `Y i`. We construct the log structure on `X` and prove its universal property. This
gives finite products of log prisms (`proofs.md`, 9.8 (c)).

## Main definitions

* `EtaleGeometry.IsDisjointCover a`: the family `a` is an étale cover by disjoint pieces.
* `EtaleGeometry.HomOver.BijectiveOnIsos h`: `h` is bijective on the sections over objects that are étale over the target.

## Main results

* `EtaleGeometry.IsDisjointCover.of_isPushout`: disjoint covers are stable under base change.
* `EtaleGeometry.IsDisjointCover.bijective`: the sections of a sheaf on `X` are the families of sections on the `Y i`.
* `EtaleGeometry.IsDisjointCover.bijective_ring`: the same for the sheaf of rings.
* `EtaleGeometry.IsDisjointCover.existsUnique_lift`: homomorphisms to a sheaf on `X` are families of homomorphisms.
* `EtaleGeometry.IsDisjointCover.exists_logStructure`: log structures on the `Y i` come from a log structure on `X`.

## Tau Ceti

Roadmap CrystallineCohomology, CR.5:log-algebra.1.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {X X' : 𝒜}

/-- A finite family of étale maps `a i : X ⟶ Y i` that presents `X` as the disjoint union of the `Y i`. -/
structure IsDisjointCover {ι : Type} [Finite ι] {Y : ι → 𝒜} (a : ∀ i, X ⟶ Y i) : Prop where
  isEt (i : ι) : isEt (a i)
  isCovering (J : Ideal (red.obj X)) (h : ∀ i, J.map (red.map (a i)).hom = ⊤) : J = ⊤
  epi (i : ι) : Epi (a i)
  disjoint {i j : ι} (hij : i ≠ j) {Z : 𝒜} (b : Y i ⟶ Z) (c : Y j ⟶ Z) (w : a i ≫ b = a j ≫ c) : Subsingleton (red.obj Z)

/-- Homomorphisms over `g` that are bijective on the sections over objects that are étale over the target of `g`. -/
def HomOver.BijectiveOnIsos {g : X ⟶ X'} {F : Et X ⥤ CommMonCat.{u}} {F' : Et X' ⥤ CommMonCat.{u}} (h : HomOver g F F') : Prop :=
  ∀ {B : Et X} {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B'), IsIso k → Function.Bijective (h.app k w)

/-- The sections of a sheaf over the empty object. -/
theorem subsingleton_of_subsingleton_red {F : Et X ⥤ CommMonCat.{u}} (hF : IsMonoidSheaf (covers X) F) (B : Et X)
    [Subsingleton (red.obj ((incl X).obj B))] : Subsingleton (F.obj B) := by
  have h1 : (covers X).IsCovering (X := B) (Y := fun e : Empty ↦ e.elim) (fun e ↦ e.elim) := (isCovering_iff _).mpr fun J _ ↦ by
    rw [Ideal.eq_top_iff_one, Subsingleton.elim (1 : red.obj ((incl X).obj B)) 0]
    exact zero_mem J
  exact ⟨fun x y ↦ hF.ext h1 fun e ↦ e.elim⟩

namespace IsDisjointCover

open HomOver

variable {ι : Type} [Finite ι] {Y : ι → 𝒜} {a : ∀ i, X' ⟶ Y i} (ha : IsDisjointCover a)
include ha

/-- Disjoint unions, up to isomorphism. -/
theorem iso_comp (e : X ≅ X') : IsDisjointCover fun i ↦ e.hom ≫ a i where
  isEt i := isEt_comp (isEt_of_isIso e.hom) (ha.isEt i)
  isCovering J h := by
    have h1 : J.map (red.map e.hom).hom = ⊤ := ha.isCovering _ fun i ↦ by
      rw [Ideal.map_map, ← CommRingCat.hom_comp, ← red.map_comp, h i]
    have h2 := congrArg (Ideal.map (red.map e.inv).hom) h1
    rwa [Ideal.map_map, ← CommRingCat.hom_comp, ← red.map_comp, e.hom_inv_id, red.map_id, Ideal.map_top, CommRingCat.hom_id, Ideal.map_id] at h2
  epi i := have := ha.epi i; epi_comp _ _
  disjoint hij Z b c w := ha.disjoint hij b c (by rwa [Category.assoc, Category.assoc, cancel_epi] at w)

/-- **Base change** of disjoint unions. -/
theorem of_isPushout {g : X' ⟶ X} {Z : ι → 𝒜} {h : ∀ i, Y i ⟶ Z i} {k : ∀ i, X ⟶ Z i} (sq : ∀ i, IsPushout (a i) g (h i) (k i)) :
    IsDisjointCover k where
  isEt i := (isEt_of_isPushout (sq i) (ha.isEt i)).1
  isCovering _ := ideal_eq_top_of_isPushout (fun i ↦ (isEt_of_isPushout (sq i) (ha.isEt i)).2)
    (faithfullyFlat_pi _ (fun i ↦ (RingHom.Etale.iff_flat_and_formallyUnramified.mp (isEt_red (ha.isEt i))).1) ha.isCovering)
  epi i := ⟨fun b c w ↦ (sq i).hom_ext (by
    have := ha.epi i
    rw [← cancel_epi (a i), ← Category.assoc, ← Category.assoc, (sq i).w, Category.assoc, Category.assoc, w]) w⟩
  disjoint {i j} hij Z b c w := ha.disjoint hij (h i ≫ b) (h j ≫ c) (by
    rw [← Category.assoc, ← Category.assoc, (sq i).w, (sq j).w, Category.assoc, Category.assoc, w])

/-- **The sections of a sheaf** on a disjoint union are the families of sections on the pieces. -/
theorem bijective {F : Et X' ⥤ CommMonCat.{u}} (hF : IsMonoidSheaf (covers X') F) {G : ∀ i, Et (Y i) ⥤ CommMonCat.{u}}
    {h : ∀ i, HomOver (a i) F (G i)} (hh : ∀ i, (h i).BijectiveOnIsos) (B : Et X') :
    Function.Bijective fun (x : F.obj B) (i : ι) ↦ (h i).app (toPush (a i) B) (isPushout_toPush (a i) B).w x := by
  have hB (i : ι) := isPushout_toPush (a i) B
  choose C e he using fun i ↦ exists_over (a i ≫ ofBase (pushObj (a i) B)) (isEt_comp (ha.isEt i) (isEt_ofBase _))
  have hf (i : ι) : ofBase B ≫ toPush (a i) B ≫ (e i).inv = ofBase (C i) := by
    rw [← Category.assoc, (hB i).w, ← he i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let f (i : ι) : B ⟶ C i := homMk (toPush (a i) B ≫ (e i).inv) (hf i)
  have hfe (i : ι) : (incl X').map (f i) ≫ (e i).hom = toPush (a i) B := by
    rw [map_homMk, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcov : (covers X').IsCovering f := by
    choose D d hd using fun i ↦ exists_over (a i) (ha.isEt i)
    refine isCovering_of_isPushout (isCovering_fromSelf ha.isCovering d hd) (k := (incl X').map (fromSelf B))
      (h := fun i ↦ (d i).hom ≫ ofBase (pushObj (a i) B) ≫ (e i).inv) fun i ↦ ?_
    have h1 : IsPushout (a i) (ofBase B) (ofBase (pushObj (a i) B)) (toPush (a i) B) := (hB i).flip
    refine h1.of_iso (⟨ofBase _, retr _, ofBase_retr _, retr_ofBase _⟩ : X' ≅ (incl X').obj (self X')) (d i).symm (.refl _) (e i).symm ?_ ?_ ?_ ?_
    · change a i ≫ (d i).inv = ofBase (self X') ≫ (incl X').map (fromSelf (D i))
      rw [ofBase_map, ← hd i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · change ofBase B ≫ 𝟙 _ = ofBase (self X') ≫ (incl X').map (fromSelf B)
      rw [ofBase_map, Category.comp_id]
    · simp
    · simp [f, map_homMk]
  have h2 : Function.Bijective fun (x : F.obj B) (i : ι) ↦ (F.map (f i)).hom x := by
    refine (Function.bijective_iff_existsUnique _).mpr fun s ↦ ?_
    have h3 := hF.existsUnique hcov s fun i j Z u v w ↦ by
      by_cases hij : i = j
      · subst hij
        have h4 : u = v := hom_ext (by
          have := ha.epi i
          have h5 (u : C i ⟶ Z) : a i ≫ ofBase (pushObj (a i) B) ≫ (e i).inv ≫ (incl X').map u = ofBase Z := by
            rw [← Category.assoc, ← he i, Category.assoc, Iso.hom_inv_id_assoc, ofBase_map]
          have h6 (u : C i ⟶ Z) : toPush (a i) B ≫ (e i).inv ≫ (incl X').map u = (incl X').map (f i ≫ u) := by
            rw [Functor.map_comp, ← hfe i, Category.assoc, Iso.hom_inv_id_assoc]
          rw [← cancel_epi (e i).inv]
          exact (hB i).hom_ext (by rw [h6, h6, w]) (by rw [← cancel_epi (a i), h5, h5]))
        rw [h4]
      · have h4 : Subsingleton (red.obj ((incl X').obj Z)) := ha.disjoint hij
          (ofBase (pushObj (a i) B) ≫ (e i).inv ≫ (incl X').map u) (ofBase (pushObj (a j) B) ≫ (e j).inv ≫ (incl X').map v) (by
            rw [← Category.assoc, ← he i, ← Category.assoc (a j), ← he j]
            simp [ofBase_map])
        exact (subsingleton_of_subsingleton_red hF Z).elim _ _
    exact (existsUnique_congr fun x ↦ funext_iff).mpr h3
  have h3 (i : ι) := hh i (e i).hom (he i) inferInstance
  convert (Function.Bijective.piMap h3).comp h2 using 1
  funext x i
  exact ((h i).app_congr (hfe i).symm _ x).trans ((h i).app_map (f i) (e i).hom (he i) x).symm

/-- **Homomorphisms to a sheaf** on a disjoint union are the families of homomorphisms to the pieces. -/
theorem existsUnique_lift {F' : Et X' ⥤ CommMonCat.{u}} (hF' : IsMonoidSheaf (covers X') F') {G : ∀ i, Et (Y i) ⥤ CommMonCat.{u}}
    {h : ∀ i, HomOver (a i) F' (G i)} (hh : ∀ i, (h i).BijectiveOnIsos) {g : X ⟶ X'} {b : ∀ i, X ⟶ Y i} (hb : ∀ i, g ≫ a i = b i)
    {F : Et X ⥤ CommMonCat.{u}} (t : ∀ i, HomOver (b i) F (G i)) : ∃! s : HomOver g F F', ∀ i, IsComp s (h i) (t i) := by
  have key (B' : Et X') := (Function.bijective_iff_existsUnique _).mp (ha.bijective hF' hh B')
  have ext {B' : Et X'} {z z' : F'.obj B'} (H : ∀ i, (h i).app (toPush (a i) B') (isPushout_toPush (a i) B').w z =
      (h i).app (toPush (a i) B') (isPushout_toPush (a i) B').w z') : z = z' := (ha.bijective hF' hh B').1 (funext H)
  have w' {B : Et X} {B' : Et X'} {k : (incl X).obj B ⟶ (incl X').obj B'} (w : ofBase B ≫ k = g ≫ ofBase B') (i : ι) :
      ofBase B ≫ k ≫ toPush (a i) B' = b i ≫ ofBase (pushObj (a i) B') := by
    rw [reassoc_of% w, (isPushout_toPush (a i) B').w, ← hb, Category.assoc]
  have ex {B : Et X} {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B') (x : F.obj B) :
      ∃ z : F'.obj B', ∀ i, (h i).app (toPush (a i) B') (isPushout_toPush (a i) B').w z = (t i).app (k ≫ toPush (a i) B') (w' w i) x := by
    obtain ⟨z, hz, -⟩ := key B' fun i ↦ (t i).app (k ≫ toPush (a i) B') (w' w i) x
    exact ⟨z, congrFun hz⟩
  choose v hv using @ex
  let s : HomOver g F F' := {
    app k w := {
      toFun := v k w
      map_one' := ext fun i ↦ by rw [hv, map_one, map_one]
      map_mul' x y := ext fun i ↦ by rw [hv, map_mul, map_mul, hv, hv] }
    map_app {B B' C'} k w f' x := ext fun i ↦ by
      have w₁ : ofBase B ≫ k ≫ (incl X').map f' = g ≫ ofBase C' := by rw [reassoc_of% w, ofBase_map]
      refine ((h i).app_map f' (toPush (a i) C') (isPushout_toPush (a i) C').w (v k w x)).trans (.trans ?_ (hv _ w₁ x i).symm)
      refine ((h i).app_congr (toPush_map_push f').symm _ _).trans (((h i).map_app _ (isPushout_toPush (a i) B').w _ _).symm.trans ?_)
      refine (congrArg ((G i).map ((push (a i)).map f')).hom (hv k w x i)).trans (((t i).map_app _ (w' w i) _ x).trans ?_)
      exact (t i).app_congr (by rw [Category.assoc, toPush_map_push, Category.assoc]) _ x
    app_map {B C B'} f k w x := ext fun i ↦ by
      have w₁ : ofBase B ≫ (incl X).map f ≫ k = g ≫ ofBase B' := by rw [ofBase_map_assoc, w]
      refine (hv k w _ i).trans (((t i).app_map f _ (w' w i) x).trans (.trans ?_ (hv _ w₁ x i).symm))
      exact (t i).app_congr (Category.assoc _ _ _).symm _ x }
  refine ⟨s, fun i B B' B'' u u' hu hu' w x ↦ ?_, fun s' hs' ↦ ?_⟩
  · refine Eq.trans ?_ (((h i).map_app _ (isPushout_toPush (a i) B').w (pushDesc u' hu') (v u hu x)).trans ((h i).app_congr (toPush_pushDesc u' hu') _ _))
    refine .trans ?_ (congrArg ((G i).map (pushDesc u' hu')).hom (hv u hu x i)).symm
    refine .trans ?_ ((t i).map_app _ (w' hu i) _ x).symm
    exact (t i).app_congr (by rw [Category.assoc, toPush_pushDesc]) _ x
  · ext B B' k w x
    exact ext fun i ↦ (hs' i k (toPush (a i) B') w (isPushout_toPush (a i) B').w (w' w i) x).symm.trans (hv k w x i).symm

variable {𝒪 : 𝒜 ⥤ CommRingCat.{u}} [IsEtaleSheaf 𝒪]

omit ha [Finite ι] [IsEtaleSheaf 𝒪] in
theorem bijectiveOnIsos_ringHomOver (g : X ⟶ X') : (ringHomOver 𝒪 g).BijectiveOnIsos := fun k _ _ ↦
  ConcreteCategory.bijective_of_isIso (𝒪.map k)

/-- **The functions** on a disjoint union are the families of functions on the pieces. -/
theorem bijective_ring : Function.Bijective fun (x : 𝒪.obj X') (i : ι) ↦ (𝒪.map (a i)).hom x := by
  have h1 := ha.bijective (isMonoidSheaf_ringMonoid 𝒪) (fun i ↦ bijectiveOnIsos_ringHomOver (𝒪 := 𝒪) (a i)) (self X')
  have h2 (i : ι) : IsIso (ofBase (pushObj (a i) (self X'))) := by
    have : IsIso (ofBase (self X')) := ⟨retr X', ofBase_retr X', retr_ofBase X'⟩
    exact (isPushout_toPush (a i) (self X')).isIso_inr_of_isIso
  have h3 : Function.Bijective (𝒪.map (ofBase (self X'))).hom :=
    have : IsIso (ofBase (self X')) := ⟨retr X', ofBase_retr X', retr_ofBase X'⟩
    ConcreteCategory.bijective_of_isIso _
  have h4 : Function.Bijective (Pi.map fun i ↦ ((𝒪.map (ofBase (pushObj (a i) (self X')))).hom : 𝒪.obj (Y i) → _)) :=
    Function.Bijective.piMap fun i ↦ ConcreteCategory.bijective_of_isIso (𝒪.map (ofBase (pushObj (a i) (self X'))))
  refine h4.of_comp_iff' _ |>.mp ?_
  refine (congrArg Function.Bijective (funext fun x ↦ funext fun i ↦ ?_)).mpr (h1.comp h3)
  exact (ring_map_comp _ _ x).symm.trans ((congrArg (fun k ↦ (𝒪.map k).hom x) (isPushout_toPush (a i) (self X')).w.symm).trans (ring_map_comp _ _ x))

open PrelogStructure

/-- **Log structures on the pieces** of a disjoint union come from a log structure on the union. -/
theorem exists_logStructure {N : ∀ i, PrelogStructure 𝒪 (Y i)} (hN : ∀ i, (N i).IsLogStructure) :
    ∃ (M : PrelogStructure 𝒪 X') (π : ∀ i, HomOver (a i) M.monoid (N i).monoid), M.IsLogStructure ∧ (∀ i, IsInverseImage (π i)) ∧
      ((∀ i B, IsCancelMul ((N i).monoid.obj B)) → ∀ B, IsCancelMul (M.monoid.obj B)) := by
  let F : Et X' ⥤ CommMonCat.{u} := {
    obj B := .of (∀ i, (N i).monoid.obj (pushObj (a i) B))
    map f := CommMonCat.ofHom (MonoidHom.pi fun i ↦ ((N i).monoid.map ((push (a i)).map f)).hom.comp (Pi.evalMonoidHom _ i))
    map_id B := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ funext fun i ↦
      (congrArg (fun k ↦ ((N i).monoid.map k).hom (x i)) ((push (a i)).map_id B)).trans (map_id_apply (N i).monoid _ (x i)))
    map_comp f f' := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ funext fun i ↦
      (congrArg (fun k ↦ ((N i).monoid.map k).hom (x i)) ((push (a i)).map_comp f f')).trans (map_comp_apply (N i).monoid _ _ (x i))) }
  let π (i : ι) : HomOver (a i) F (N i).monoid := .ofPushHom { app B := CommMonCat.ofHom (Pi.evalMonoidHom _ i) }
  have hF : IsMonoidSheaf (covers X') F := fun {κ _ B C} f hf s hs ↦ by
    choose x hx hx' using fun i ↦ isMonoidSheaf_push (a i) (hN i).isMonoidSheaf f hf (fun j ↦ s j i) fun j j' Z b c e ↦ congrFun (hs j j' b c e) i
    exact ⟨x, fun j ↦ funext fun i ↦ hx i j, fun y hy ↦ funext fun i ↦ hx' i (y i) fun j ↦ congrFun (hy j) i⟩
  have hπ (B : Et X') (x : F.obj B) (i : ι) : (π i).app (toPush (a i) B) (isPushout_toPush (a i) B).w x = x i :=
    congrArg (fun η : F ⟶ push (a i) ⋙ (N i).monoid ↦ (η.app B).hom x) (HomOver.toPushHom_ofPushHom _)
  have h𝒪 (i : ι) : (ringHomOver 𝒪 (a i)).BijectiveOnIsos := bijectiveOnIsos_ringHomOver (a i)
  obtain ⟨s, hs, -⟩ := ha.existsUnique_lift (isMonoidSheaf_ringMonoid 𝒪) h𝒪 (g := 𝟙 X') (b := a) (fun i ↦ Category.id_comp (a i))
    fun i ↦ (π i).postcomp (N i).strHom
  let M : PrelogStructure 𝒪 X' := {
    monoid := F
    str B := (s.toNatTrans.app B).hom
    str_map f x := app_map_apply s.toNatTrans f x }
  have hover (i : ι) : IsOver (M := M) (a i) (π i) := fun {B B'} k w x ↦ by
    have h1 := hs i (𝟙 _) k (comp_id_eq B) w ((congrArg (ofBase B ≫ ·) (Category.id_comp k)).trans w) x
    exact (congrArg ((N i).str B') ((π i).app_congr (Category.id_comp k).symm w x)).trans h1
  have hstr {B : Et X'} (x : F.obj B) (u : 𝒪.obj ((incl X').obj B)) :
      M.str B x = u ↔ ∀ i, (N i).str _ (x i) = (𝒪.map (toPush (a i) B)).hom u := by
    refine (ha.bijective (isMonoidSheaf_ringMonoid 𝒪) h𝒪 B).1.eq_iff.symm.trans (funext_iff.trans (forall_congr' fun i ↦ ?_))
    have h1 := hover i (toPush (a i) B) (isPushout_toPush (a i) B).w x
    rw [hπ] at h1
    rw [h1]
    rfl
  have hM : M.IsLogStructure := by
    refine ⟨hF, fun B ↦ isLogRing_iff_existsUnique.mpr fun u ↦ ?_⟩
    choose m hm hm' using fun i ↦ isLogRing_iff_existsUnique.mp ((hN i).isLogRing (pushObj (a i) B)) (Units.map (𝒪.map (toPush (a i) B)).hom.toMonoidHom u)
    exact ⟨m, (hstr m _).mpr hm, fun y hy ↦ funext fun i ↦ hm' i (y i) ((hstr y _).mp hy i)⟩
  refine ⟨M, π, hM, fun i ↦ (isInverseImage_iff_bijective (ha.isEt i) hM (hN i) (hover i)).mpr fun {B B'} k w hk ↦ ?_,
    fun H B ↦ have (i : ι) := H i (pushObj (a i) B); inferInstanceAs (IsCancelMul (∀ i, (N i).monoid.obj (pushObj (a i) B)))⟩
  have h1 (j : ι) (hj : i ≠ j) : Subsingleton ((N j).monoid.obj (pushObj (a j) B)) := by
    have := ha.disjoint hj (ofBase B' ≫ inv k ≫ toPush (a j) B) (ofBase (pushObj (a j) B)) (by
      rw [← Category.assoc, ← w, Category.assoc, IsIso.hom_inv_id_assoc, (isPushout_toPush (a j) B).w])
    exact subsingleton_of_subsingleton_red (hN j).isMonoidSheaf _
  have h2 : Function.Bijective fun x : F.obj B ↦ x i := by
    classical
    refine ⟨fun x y e ↦ funext fun j ↦ ?_, fun z ↦ ⟨Function.update 1 i z, Function.update_self ..⟩⟩
    by_cases hj : i = j
    · subst hj; exact e
    · exact (h1 j hj).elim _ _
  have := ha.epi i
  have h3 : IsIso (pushDesc k w) := by
    refine ⟨homMk (inv k ≫ toPush (a i) B) ?_, push_hom_ext ?_, hom_ext ?_⟩
    · rw [← cancel_epi (a i), ← reassoc_of% w, IsIso.hom_inv_id_assoc, (isPushout_toPush (a i) B).w]
    · rw [Functor.map_comp, toPush_pushDesc_assoc, map_homMk, IsIso.hom_inv_id_assoc, CategoryTheory.Functor.map_id, Category.comp_id]
    · rw [Functor.map_comp, map_homMk, Category.assoc, toPush_pushDesc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact (ConcreteCategory.bijective_of_isIso ((N i).monoid.map (pushDesc k w))).comp h2

/-- A homomorphism to a prelog structure on a disjoint union is compatible with the structure maps if its components are. -/
theorem isOver_of_isComp {L : PrelogStructure 𝒪 X} {M : PrelogStructure 𝒪 X'} {N : ∀ i, PrelogStructure 𝒪 (Y i)} {g : X ⟶ X'}
    {b : ∀ i, X ⟶ Y i} (hb : ∀ i, g ≫ a i = b i) {π : ∀ i, HomOver (a i) M.monoid (N i).monoid} (hπ : ∀ i, IsOver (a i) (π i))
    {t : ∀ i, HomOver (b i) L.monoid (N i).monoid} (ht : ∀ i, IsOver (b i) (t i)) {s : HomOver g L.monoid M.monoid}
    (hs : ∀ i, IsComp s (π i) (t i)) : IsOver g s := fun {B B'} k w x ↦ by
  refine (ha.bijective (isMonoidSheaf_ringMonoid 𝒪) (fun i ↦ bijectiveOnIsos_ringHomOver (a i)) B').1 (funext fun i ↦ ?_)
  have w' : ofBase B ≫ k ≫ toPush (a i) B' = b i ≫ ofBase (pushObj (a i) B') := by
    rw [reassoc_of% w, (isPushout_toPush (a i) B').w, ← hb, Category.assoc]
  have h1 := hπ i (toPush (a i) B') (isPushout_toPush (a i) B').w (s.app k w x)
  have h2 := hs i k (toPush (a i) B') w (isPushout_toPush (a i) B').w w' x
  exact h1.symm.trans ((congrArg _ h2).symm.trans ((ht i _ w' x).trans (ring_map_comp k (toPush (a i) B') _)))

end IsDisjointCover

end EtaleGeometry

end TauCeti
