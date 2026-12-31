/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.HomOver
public import LogPrismatic.Log.Logification

/-!
# Log structures on étale sites

Let `𝒜` be a category with étale sites and let `𝒪` be a sheaf of rings on all of them. For bounded prisms the examples are `𝒪(B) = B`
and `𝒪(B) = B / I B`. A prelog structure on `Et X` is a presheaf of monoids with a homomorphism to `𝒪`. It is a log structure if it is a
sheaf and all its values are log rings (`proofs.md`, 8.4 and 9.3). Every prelog structure has an associated log structure (`proofs.md`,
8.5).

## Main definitions

* `EtaleGeometry.PrelogStructure 𝒪 X`, `EtaleGeometry.PrelogStructure.IsLogStructure`: prelog structures and log structures.
* `EtaleGeometry.PrelogStructure.logify`: the prelog structure `B ↦ M(B)^a`, which consists of log rings but need not be a sheaf.
* `EtaleGeometry.PrelogStructure.IsAssociated`: the condition that a map from `M.logify` to a log structure `L` makes `L` the log structure
  associated with `M`.
* `EtaleGeometry.PrelogStructure.const`: the prelog structure of a prelog ring `P → 𝒪(X)`.

## Main results

* `EtaleGeometry.PrelogStructure.exists_isAssociated`: existence of the associated log structure.
* `EtaleGeometry.PrelogStructure.IsAssociated.existsUnique_extend`: its universal property, for homomorphisms over a map `X ⟶ X'`.
* `EtaleGeometry.PrelogStructure.IsAssociated.isCancelMul`: it is integral if the values of `M` are.

## Tau Ceti

Together with `LogPrismatic.Etale.Geometry`.

## References

* K. Kato, *Logarithmic structures of Fontaine–Illusie*, 1.1 to 1.3.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜]

/-- A functor from `𝒜` to rings is an étale sheaf if its restrictions to the categories `Et X` are sheaves. -/
class IsEtaleSheaf (𝒪 : 𝒜 ⥤ CommRingCat.{u}) : Prop where
  hasUniqueGluing (X : 𝒜) : (covers X).HasUniqueGluing (incl X ⋙ 𝒪 ⋙ forget CommRingCat)

namespace EtaleGeometry

variable (𝒪 : 𝒜 ⥤ CommRingCat.{u}) {X X' : 𝒜} (g : X ⟶ X')

/-- The sheaf of rings `𝒪` on `E(X)`, with its multiplication. -/
def ringMonoid (X : 𝒜) : Et X ⥤ CommMonCat.{u} where
  obj B := .of (𝒪.obj ((incl X).obj B))
  map f := CommMonCat.ofHom ((𝒪.map ((incl X).map f)).hom : _ →* _)
  map_id B := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    ((congrArg 𝒪.map ((incl X).map_id B)).trans (𝒪.map_id _))) x)
  map_comp f f' := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    ((congrArg 𝒪.map ((incl X).map_comp f f')).trans (𝒪.map_comp _ _))) x)

omit [EtaleGeometry 𝒜] in
variable {𝒪} in
theorem ring_map_comp {Y Y' Y'' : 𝒜} (k : Y ⟶ Y') (k' : Y' ⟶ Y'') (x : 𝒪.obj Y) :
    (𝒪.map (k ≫ k')).hom x = (𝒪.map k').hom ((𝒪.map k).hom x) := by rw [𝒪.map_comp]; rfl

theorem isMonoidSheaf_ringMonoid [h : IsEtaleSheaf 𝒪] : IsMonoidSheaf (covers X) (ringMonoid 𝒪 X) :=
  fun f hf s hs ↦ h.hasUniqueGluing X f hf s hs

/-- The homomorphism `𝒪 ⟶ g_* 𝒪`. -/
def ringHomOver : HomOver g (ringMonoid 𝒪 X) (ringMonoid 𝒪 X') where
  app k _ := (𝒪.map k).hom.toMonoidHom
  map_app k _ f' x := (ring_map_comp k ((incl X').map f') x).symm
  app_map f k _ x := (ring_map_comp ((incl X).map f) k x).symm

/-- **A prelog structure** on the étale site of `X`, for the sheaf of rings `𝒪` (`proofs.md`, 8.4). -/
structure PrelogStructure (X : 𝒜) where
  /-- The presheaf of monoids. -/
  monoid : Et X ⥤ CommMonCat.{u}
  /-- The structure map. -/
  str (B : Et X) : monoid.obj B →* 𝒪.obj ((incl X).obj B)
  str_map {B C : Et X} (f : B ⟶ C) (x : monoid.obj B) :
    str C ((monoid.map f).hom x) = (𝒪.map ((incl X).map f)).hom (str B x)

namespace PrelogStructure

variable {𝒪}

/-- The structure map as a map of functors. -/
def strHom (M : PrelogStructure 𝒪 X) : M.monoid ⟶ ringMonoid 𝒪 X where
  app B := CommMonCat.ofHom (M.str B)
  naturality _ _ f := CommMonCat.hom_ext (MonoidHom.ext (M.str_map f))

/-- **Log structures** (`proofs.md`, 8.4): sheaves whose values are log rings. -/
structure IsLogStructure (M : PrelogStructure 𝒪 X) : Prop where
  isMonoidSheaf : IsMonoidSheaf (covers X) M.monoid
  isLogRing (B : Et X) : IsLogRing (M.str B)

/-- A homomorphism `M ⟶ g_* M'` is compatible with the structure maps. -/
def IsOver {M : PrelogStructure 𝒪 X} {M' : PrelogStructure 𝒪 X'} (h : HomOver g M.monoid M'.monoid) : Prop :=
  ∀ {B : Et X} {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B')
    (x : M.monoid.obj B), M'.str B' (h.app k w x) = (𝒪.map k).hom (M.str B x)

variable {g}

theorem isOver_id (M : PrelogStructure 𝒪 X) : IsOver (𝟙 X) (HomOver.id M.monoid) := fun k w x ↦
  (M.str_map (homMk k (w.trans (Category.id_comp _))) x).trans (congrArg (fun a ↦ (𝒪.map a).hom (M.str _ x)) (map_homMk _ _))

theorem IsOver.comp {X'' : 𝒜} {g' : X' ⟶ X''} {M : PrelogStructure 𝒪 X} {M' : PrelogStructure 𝒪 X'}
    {M'' : PrelogStructure 𝒪 X''} {h : HomOver g M.monoid M'.monoid} {h' : HomOver g' M'.monoid M''.monoid} (hh : IsOver g h)
    (hh' : IsOver g' h') : IsOver (g ≫ g') (h.comp h') := fun {B B''} k w x ↦ by
  obtain ⟨B', a, b, sq, hb, rfl⟩ := HomOver.exists_factor k w
  rw [HomOver.comp_app h h' a b sq.w hb rfl, hh' b hb, hh a sq.w]
  exact (ring_map_comp a b _).symm

theorem isOver_iff {M : PrelogStructure 𝒪 X} {M' : PrelogStructure 𝒪 X'} {h : HomOver g M.monoid M'.monoid} :
    IsOver g h ↔ h.postcomp M'.strHom = (ringHomOver 𝒪 g).precomp M.strHom := by
  refine ⟨fun H ↦ ?_, fun H B B' k w x ↦ ?_⟩
  · ext B B' k w x
    exact H k w x
  · exact congrArg (fun t : HomOver g M.monoid (ringMonoid 𝒪 X') ↦ t.app k w x) H

section Logify

variable (M : PrelogStructure 𝒪 X)

theorem str_comp_map {B C : Et X} (f : B ⟶ C) : (M.str C).comp (M.monoid.map f).hom =
    ((𝒪.map ((incl X).map f)).hom : _ →* _).comp (M.str B) := MonoidHom.ext (M.str_map f)

/-- **The associated log rings** `B ↦ M(B)^a` form a prelog structure. -/
noncomputable def logify : PrelogStructure 𝒪 X where
  monoid := {
    obj B := .of (Logification (M.str B))
    map {B C} f := CommMonCat.ofHom (Logification.map _ _ (M.str_comp_map f))
    map_id B := CommMonCat.hom_ext (Logification.hom_ext (MonoidHom.ext fun m ↦ (Logification.map_of ..).trans
      (congrArg _ (map_id_apply M.monoid B m))) (MonoidHom.ext fun u ↦ (Logification.map_unit ..).trans
        (congrArg _ (Units.ext (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
          ((congrArg 𝒪.map ((incl X).map_id B)).trans (𝒪.map_id _))) _)))))
    map_comp {B C D} f f' := CommMonCat.hom_ext (Logification.hom_ext (MonoidHom.ext fun m ↦ by
      refine (Logification.map_of ..).trans ((congrArg _ (map_comp_apply M.monoid f f' m)).trans ?_)
      exact ((congrArg _ (Logification.map_of ..)).trans (Logification.map_of ..)).symm) (MonoidHom.ext fun u ↦ by
        refine (Logification.map_unit ..).trans (.trans ?_
          ((congrArg _ (Logification.map_unit ..)).trans (Logification.map_unit ..)).symm)
        exact congrArg _ (Units.ext (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
          ((congrArg 𝒪.map ((incl X).map_comp f f')).trans (𝒪.map_comp _ _))) _)))) }
  str B := Logification.toRing (M.str B)
  str_map f x := Logification.toRing_map _ _ (M.str_comp_map f) x

theorem isLogRing_logify (B : Et X) : IsLogRing (M.logify.str B) := Logification.isLogRing_toRing _

/-- The map from `M` to the associated log rings. -/
noncomputable def toLogify : M.monoid ⟶ M.logify.monoid where
  app B := CommMonCat.ofHom (Logification.of (M.str B))
  naturality _ _ f := CommMonCat.hom_ext (Logification.map_comp_of _ _ (M.str_comp_map f)).symm

variable {M}

/-- Homomorphisms to log rings extend to the associated log rings. -/
theorem existsUnique_logify {L : PrelogStructure 𝒪 X'} (hL : ∀ B, IsLogRing (L.str B)) (h : HomOver g M.monoid L.monoid)
    (hh : IsOver g h) : ∃! h' : HomOver g M.logify.monoid L.monoid, IsOver g h' ∧ h'.precomp M.toLogify = h := by
  have w {B : Et X} {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B') :
      (L.str B').comp (h.app k w) = ((𝒪.map k).hom : _ →* _).comp (M.str B) := MonoidHom.ext (hh k w)
  have huniq : ∀ {B : Et X} {B' : Et X'} (k : (incl X).obj B ⟶ (incl X').obj B')
      {a b : Logification (M.str B) →* L.monoid.obj B'}, (∀ x, L.str B' (a x) = (𝒪.map k).hom (Logification.toRing _ x)) →
        (∀ x, L.str B' (b x) = (𝒪.map k).hom (Logification.toRing _ x)) → (∀ m, a (Logification.of _ m) = b (Logification.of _ m)) →
          ∀ x, a x = b x := fun k a b ha hb hab ↦ DFunLike.congr_fun (Logification.hom_ext_of_isLogRing (hL _)
    (f := ((𝒪.map k).hom : _ →* _)) (MonoidHom.ext ha) (MonoidHom.ext hb) (MonoidHom.ext hab))
  let h' : HomOver g M.logify.monoid L.monoid := {
    app {B B'} k wk := Logification.lift (hL B') _ (h.app k wk) (w k wk)
    map_app {B B' C'} k wk f' := by
      have wk' : ofBase B ≫ k ≫ (incl X').map f' = g ≫ ofBase C' := by rw [reassoc_of% wk, ofBase_map]
      refine huniq (k ≫ (incl X').map f') (a := (L.monoid.map f').hom.comp (Logification.lift (hL B') _ (h.app k wk) (w k wk)))
        (b := Logification.lift (hL C') _ (h.app _ wk') (w _ wk')) (fun x ↦ ?_) (fun x ↦ Logification.apply_lift ..) fun m ↦ ?_
      · refine (L.str_map f' _).trans ((congrArg _ (Logification.apply_lift ..)).trans ?_)
        exact (ring_map_comp k ((incl X').map f') _).symm
      · refine (congrArg _ (Logification.lift_of ..)).trans ((h.map_app k wk f' m).trans (Logification.lift_of ..).symm)
    app_map {B C B'} f k wk := by
      have wk' : ofBase B ≫ (incl X).map f ≫ k = g ≫ ofBase B' := by rw [ofBase_map_assoc, wk]
      refine huniq ((incl X).map f ≫ k) (a := (Logification.lift (hL B') _ (h.app k wk) (w k wk)).comp (M.logify.monoid.map f).hom)
        (b := Logification.lift (hL B') _ (h.app _ wk') (w _ wk')) (fun x ↦ ?_) (fun x ↦ Logification.apply_lift ..) fun m ↦ ?_
      · refine (Logification.apply_lift ..).trans ((congrArg _ (M.logify.str_map f x)).trans ?_)
        exact (ring_map_comp ((incl X).map f) k _).symm
      · refine (congrArg _ (Logification.map_of ..)).trans ((Logification.lift_of ..).trans
          ((h.app_map f k wk m).trans (Logification.lift_of ..).symm)) }
  refine ⟨h', ⟨fun k wk x ↦ Logification.apply_lift .., ?_⟩, fun h₁ ⟨h2, h3⟩ ↦ ?_⟩
  · ext B B' k wk m
    exact Logification.lift_of ..
  · ext B B' k wk x
    refine huniq k (h2 k wk) (fun x ↦ Logification.apply_lift ..) (fun m ↦ ?_) x
    exact (congrArg (fun t : HomOver g M.monoid L.monoid ↦ t.app k wk m) h3).trans (Logification.lift_of ..).symm

end Logify

/-- **The associated log structure** (`proofs.md`, 8.5): `L` is a log structure, and the map from `M.logify` to `L` is locally bijective and
compatible with the structure maps. -/
structure IsAssociated {M L : PrelogStructure 𝒪 X} (η : M.logify.monoid ⟶ L.monoid) : Prop where
  isLogStructure : L.IsLogStructure
  str_app (B : Et X) (x : Logification (M.str B)) : L.str B ((η.app B).hom x) = Logification.toRing (M.str B) x
  isLocallyBijective : IsLocallyBijective (covers X) η

namespace IsAssociated

variable [IsEtaleSheaf 𝒪] {M L : PrelogStructure 𝒪 X} {η : M.logify.monoid ⟶ L.monoid}

/-- **The universal property of the associated log structure** (`proofs.md`, 8.5 (b)). -/
theorem existsUnique_extend (hη : IsAssociated η) {L' : PrelogStructure 𝒪 X'} (hL' : L'.IsLogStructure) (h : HomOver g M.monoid L'.monoid)
    (hh : IsOver g h) : ∃! h' : HomOver g L.monoid L'.monoid, IsOver g h' ∧ h'.precomp (M.toLogify ≫ η) = h := by
  obtain ⟨h₁, ⟨h1, h2⟩, h3⟩ := existsUnique_logify hL'.isLogRing h hh
  obtain ⟨h₂, h4, h5⟩ := HomOver.existsUnique_extend hη.isLocallyBijective hL'.isMonoidSheaf h₁
  have hstr : η ≫ L.strHom = M.logify.strHom := by
    ext B x
    exact hη.str_app B x
  refine ⟨h₂, ⟨isOver_iff.mpr ?_, ?_⟩, fun k ⟨h6, h7⟩ ↦ h5 k (h3 _ ⟨fun a w x ↦ ?_, h7⟩)⟩
  · refine (HomOver.existsUnique_extend hη.isLocallyBijective (isMonoidSheaf_ringMonoid 𝒪) (h₁.postcomp L'.strHom)).unique ?_ ?_
    · exact congrArg (·.postcomp L'.strHom) h4
    · exact (congrArg (fun a ↦ (ringHomOver 𝒪 g).precomp a) hstr).trans (isOver_iff.mp h1).symm
  · exact (congrArg (fun k : HomOver g M.logify.monoid L'.monoid ↦ k.precomp M.toLogify) h4).trans h2
  · exact (h6 a w _).trans (congrArg _ (hη.str_app _ x))

omit [IsEtaleSheaf 𝒪] in
/-- If all images in `𝒪` are units, the associated log structure is trivial: all its sections are units (`proofs.md`, 8.12). -/
theorem isUnit (hη : IsAssociated η) (hM : ∀ B x, IsUnit (M.str B x)) (B : Et X) (y : L.monoid.obj B) : IsUnit y := by
  obtain ⟨ι, _, C, f, hf, H⟩ := hη.isLocallyBijective.exists_app_eq y
  refine IsMonoidSheaf.isUnit hη.isLogStructure.isMonoidSheaf hf fun i ↦ ?_
  obtain ⟨x, hx⟩ := H i
  obtain ⟨m, u, rfl⟩ := Logification.exists_eq x
  rw [← hx]
  refine IsUnit.map (η.app (C i)).hom ((M.isLogRing_logify (C i)).isUnit_of_apply ?_)
  refine (congrArg IsUnit ((map_mul _ _ _).trans (congrArg₂ _ (Logification.toRing_of m) (Logification.toRing_unit u)))).mpr ?_
  exact (hM _ m).mul u.isUnit

omit [IsEtaleSheaf 𝒪] in
/-- The log structure associated with an integral prelog structure is integral. -/
theorem isCancelMul (hη : IsAssociated η) (hM : ∀ B, IsCancelMul (M.monoid.obj B)) (B : Et X) : IsCancelMul (L.monoid.obj B) :=
  hη.isLocallyBijective.isCancelMul hη.isLogStructure.isMonoidSheaf (fun B ↦ have := hM B; Logification.isCancelMul) B

end IsAssociated

/-- **Existence of the associated log structure** (`proofs.md`, 8.5 (a)). -/
theorem exists_isAssociated [IsEtaleSheaf 𝒪] (M : PrelogStructure 𝒪 X) : ∃ (L : PrelogStructure 𝒪 X) (η : M.logify.monoid ⟶ L.monoid),
    IsAssociated η := by
  obtain ⟨G, η, hG, hη⟩ := exists_isLocallyBijective (T := covers X) M.logify.monoid
  obtain ⟨s, hs, -⟩ := HomOver.existsUnique_extend hη (isMonoidSheaf_ringMonoid 𝒪) ((ringHomOver 𝒪 (𝟙 X)).precomp M.logify.strHom)
  let L : PrelogStructure 𝒪 X := {
    monoid := G
    str B := (s.toNatTrans.app B).hom
    str_map f x := app_map_apply s.toNatTrans f x }
  have hstr (B : Et X) (x : Logification (M.str B)) : L.str B ((η.app B).hom x) = Logification.toRing (M.str B) x := by
    refine (congrArg (fun t : HomOver (𝟙 X) M.logify.monoid (ringMonoid 𝒪 X) ↦ t.app (𝟙 _) _ x) hs).trans ?_
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (𝒪.map_id _)) _
  refine ⟨L, η, ⟨hG, fun B ↦ isLogRing_iff_existsUnique.mpr fun u ↦ ⟨(η.app B).hom (Logification.unit _ u), ?_, fun x hx ↦ ?_⟩⟩, hstr, hη⟩
  · exact (hstr B _).trans (Logification.toRing_unit u)
  · obtain ⟨ι, _, C, f, hf, H⟩ := hη.exists_app_eq x
    refine hG.ext hf fun i ↦ ?_
    obtain ⟨y, hy⟩ := H i
    refine hy.symm.trans (.trans (congrArg _ ?_) (app_map_apply η (f i) _))
    refine ((M.isLogRing_logify (C i)).eq_of_apply_eq ?_ ?_)
    · refine (hstr _ y).symm.trans ((congrArg _ hy).trans ((L.str_map (f i) x).trans ((congrArg _ hx).trans ?_)))
      exact ((M.logify.str_map (f i) _).trans (congrArg _ (Logification.toRing_unit u))).symm
    · refine ((hstr _ y).symm.trans ((congrArg _ hy).trans ((L.str_map (f i) x).trans (congrArg _ hx)))) ▸ ?_
      exact u.isUnit.map _

end PrelogStructure

/-! ### Charts -/

section Const

variable {g} {P : Type u} [CommMonoid P]

variable (g) in
/-- The map `self X ⟶ self X'` given by `g : X ⟶ X'`. -/
def selfMap : (incl X).obj (self X) ⟶ (incl X').obj (self X') := retr X ≫ g ≫ ofBase (self X')

variable (g) in
theorem ofBase_selfMap : ofBase (self X) ≫ selfMap g = g ≫ ofBase (self X') := by
  rw [selfMap, ← Category.assoc, ofBase_retr, Category.id_comp]

/-- The homomorphism on global sections of a homomorphism `F ⟶ g_* F'`. -/
def HomOver.sections {F : Et X ⥤ CommMonCat.{u}} {F' : Et X' ⥤ CommMonCat.{u}} (h : HomOver g F F') :
    F.obj (self X) →* F'.obj (self X') := h.app (selfMap g) (ofBase_selfMap g)

/-- The value of a homomorphism at any map `self X ⟶ self X'` over `g`. -/
theorem HomOver.sections_eq {F : Et X ⥤ CommMonCat.{u}} {F' : Et X' ⥤ CommMonCat.{u}} (h : HomOver g F F')
    (k : (incl X).obj (self X) ⟶ (incl X').obj (self X')) (w : ofBase (self X) ≫ k = g ≫ ofBase (self X')) (x : F.obj (self X)) :
    h.app k w x = h.sections x := h.app_congr (eq_of_ofBase_self (w.trans (ofBase_selfMap g).symm)) w x

@[simp]
theorem HomOver.sections_id {F : Et X ⥤ CommMonCat.{u}} (x : F.obj (self X)) : (HomOver.id F).sections x = x :=
  ((id F).sections_eq (𝟙 _) (comp_id_eq _) x).symm.trans (id_app_id _ x)

/-- Global sections are compatible with composition. -/
theorem HomOver.IsComp.sections {X'' : 𝒜} {g' : X' ⟶ X''} {g'' : X ⟶ X''} (hg : g ≫ g' = g'') {F : Et X ⥤ CommMonCat.{u}}
    {F' : Et X' ⥤ CommMonCat.{u}} {F'' : Et X'' ⥤ CommMonCat.{u}} {h : HomOver g F F'} {h' : HomOver g' F' F''} {h'' : HomOver g'' F F''}
    (H : IsComp h h' h'') (x : F.obj (self X)) : h''.sections x = h'.sections (h.sections x) := by
  have w : ofBase (self X) ≫ selfMap g ≫ selfMap g' = g'' ≫ ofBase (self X'') := by
    rw [reassoc_of% ofBase_selfMap g, ofBase_selfMap g', ← hg, Category.assoc]
  exact (h''.sections_eq _ w x).symm.trans (H _ _ (ofBase_selfMap g) (ofBase_selfMap g') w x)

@[simp]
theorem HomOver.sections_comp {X'' : 𝒜} {g' : X' ⟶ X''} {F : Et X ⥤ CommMonCat.{u}}
    {F' : Et X' ⥤ CommMonCat.{u}} {F'' : Et X'' ⥤ CommMonCat.{u}} (h : HomOver g F F') (h' : HomOver g' F' F'')
    (x : F.obj (self X)) : (h.comp h').sections x = h'.sections (h.sections x) := HomOver.IsComp.sections rfl (isComp_comp h h') x

/-- All values of a homomorphism on sections that come from global sections. -/
theorem HomOver.app_map_fromSelf {F : Et X ⥤ CommMonCat.{u}} {F' : Et X' ⥤ CommMonCat.{u}} (t : HomOver g F F') {B : Et X} {B' : Et X'}
    (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B') (x : F.obj (self X)) :
    t.app k w ((F.map (fromSelf B)).hom x) = (F'.map (fromSelf B')).hom (t.sections x) := by
  refine (t.app_map (fromSelf B) k w x).trans (Eq.trans (t.app_congr (eq_of_ofBase_self ?_) _ x) (t.map_app _ (ofBase_selfMap g) (fromSelf B') x).symm)
  rw [ofBase_map_assoc, w, reassoc_of% ofBase_selfMap g, ofBase_map]

/-- A homomorphism from a constant functor is given by a homomorphism to the global sections. -/
def HomOver.ofConst {F' : Et X' ⥤ CommMonCat.{u}} (ψ : P →* F'.obj (self X')) :
    HomOver g ((Functor.const (Et X)).obj (.of P)) F' where
  app {_ B'} _ _ := (F'.map (fromSelf B')).hom.comp ψ
  map_app {_ B' C'} _ _ f' x := (map_comp_apply F' _ f' (ψ x)).symm.trans
    (congrArg (fun a ↦ (F'.map a).hom (ψ x)) (self_hom_ext (fromSelf B' ≫ f') (fromSelf C')))
  app_map _ _ _ _ := rfl

theorem HomOver.ofConst_app {F' : Et X' ⥤ CommMonCat.{u}} (ψ : P →* F'.obj (self X')) {B : Et X} {B' : Et X'}
    (k : (incl X).obj B ⟶ (incl X').obj B') (w : ofBase B ≫ k = g ≫ ofBase B') (x : P) :
    (ofConst (g := g) ψ).app k w x = (F'.map (fromSelf B')).hom (ψ x) := rfl

/-- Homomorphisms from constant functors are determined by their values on global sections. -/
theorem HomOver.ext_of_const {F' : Et X' ⥤ CommMonCat.{u}} {t t' : HomOver g ((Functor.const (Et X)).obj (.of P)) F'}
    (h : ∀ x : P, t.sections x = t'.sections x) : t = t' := by
  ext B B' k w x
  exact (t.app_map_fromSelf k w x).trans ((congrArg _ (h x)).trans (t'.app_map_fromSelf k w x).symm)

theorem HomOver.sections_ofConst {F' : Et X' ⥤ CommMonCat.{u}} (ψ : P →* F'.obj (self X')) (x : P) :
    (ofConst (g := g) ψ).sections x = ψ x :=
  (congrArg (fun a ↦ (F'.map a).hom (ψ x)) (self_hom_ext (fromSelf (self X')) (𝟙 _))).trans (map_id_apply F' _ (ψ x))

variable {𝒪} in
/-- The ring `𝒪(X)` as the ring of the object `self X`. -/
def toSelf (X : 𝒜) : 𝒪.obj X →+* 𝒪.obj ((incl X).obj (self X)) := (𝒪.map (ofBase (self X))).hom

variable {𝒪} in
theorem toSelf_injective (X : 𝒜) : Function.Injective (toSelf (𝒪 := 𝒪) X) := fun x y h ↦ by
  have key (z : 𝒪.obj X) : (𝒪.map (retr X)).hom (toSelf X z) = z := by
    rw [toSelf, ← ring_map_comp, ofBase_retr, 𝒪.map_id]; rfl
  rw [← key x, h, key]

variable {𝒪} in
theorem map_selfMap_toSelf (x : 𝒪.obj X) : (𝒪.map (selfMap g)).hom (toSelf X x) = toSelf X' ((𝒪.map g).hom x) := by
  rw [toSelf, toSelf, ← ring_map_comp, ← ring_map_comp, ofBase_selfMap]

variable {𝒪} in
theorem map_fromSelf_toSelf (B : Et X) (x : 𝒪.obj X) : (𝒪.map ((incl X).map (fromSelf B))).hom (toSelf X x) = (𝒪.map (ofBase B)).hom x := by
  rw [toSelf, ← ring_map_comp, ofBase_map]

namespace PrelogStructure

variable {𝒪}

/-- **The constant prelog structure** of a prelog ring `P → 𝒪(X)`: its value at `B` is `P → 𝒪(X) → 𝒪(B)`. -/
def const (φ : P →* 𝒪.obj X) : PrelogStructure 𝒪 X where
  monoid := (Functor.const _).obj (.of P)
  str B := (𝒪.map (ofBase B)).hom.toMonoidHom.comp φ
  str_map f x := (congrArg (fun a ↦ (𝒪.map a).hom (φ x)) (ofBase_map f).symm).trans (ring_map_comp _ _ _)

theorem const_str (φ : P →* 𝒪.obj X) (B : Et X) (x : P) : (const φ).str B x = (𝒪.map (ofBase B)).hom (φ x) := rfl

theorem const_str_self (φ : P →* 𝒪.obj X) (x : P) : (const φ).str (self X) x = toSelf X (φ x) := rfl

theorem isOver_ofConst {φ : P →* 𝒪.obj X} {L : PrelogStructure 𝒪 X'} {ψ : P →* L.monoid.obj (self X')}
    (h : ∀ x, L.str (self X') (ψ x) = toSelf X' ((𝒪.map g).hom (φ x))) : IsOver (M := const φ) g (HomOver.ofConst ψ) := fun {B B'} k w x ↦ by
  refine (L.str_map (fromSelf B') (ψ x)).trans ((congrArg _ (h x)).trans ((map_fromSelf_toSelf B' _).trans ?_))
  exact (ring_map_comp _ _ _).symm.trans ((congrArg (fun a ↦ (𝒪.map a).hom (φ x)) w.symm).trans (ring_map_comp _ _ _))

/-- Homomorphisms over the structure sheaves, on global sections. -/
theorem IsOver.str_sections {M : PrelogStructure 𝒪 X} {M' : PrelogStructure 𝒪 X'} {h : HomOver g M.monoid M'.monoid} (H : IsOver g h)
    (x : M.monoid.obj (self X)) : M'.str (self X') (h.sections x) = (𝒪.map (selfMap g)).hom (M.str (self X) x) := H _ _ x

/-- The homomorphism from `P` to the global sections of a log structure associated with a prelog ring `P → 𝒪(X)`. -/
noncomputable def constSections {φ : P →* 𝒪.obj X} {L : PrelogStructure 𝒪 X} (η : (const φ).logify.monoid ⟶ L.monoid) :
    P →* L.monoid.obj (self X) := (η.app (self X)).hom.comp (Logification.of ((const φ).str (self X)))

/-- **Maps out of a log structure associated with a prelog ring** `P → 𝒪(X)`, to a log structure over a map `X ⟶ X'`: they are the
homomorphisms from `P` to its global sections over `𝒪(X) → 𝒪(X')` (`proofs.md`, proof of 8.9). -/
theorem IsAssociated.existsUnique_of_const [IsEtaleSheaf 𝒪] {φ : P →* 𝒪.obj X} {L : PrelogStructure 𝒪 X} {η : (const φ).logify.monoid ⟶ L.monoid}
    (hη : IsAssociated η) {L' : PrelogStructure 𝒪 X'} (hL' : L'.IsLogStructure) (ψ : P →* L'.monoid.obj (self X'))
    (h : ∀ x, L'.str (self X') (ψ x) = toSelf X' ((𝒪.map g).hom (φ x))) : ∃! t : HomOver g L.monoid L'.monoid, IsOver g t ∧
      ∀ x, t.sections (constSections η x) = ψ x := by
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := hη.existsUnique_extend hL' (HomOver.ofConst ψ) (isOver_ofConst h)
  refine ⟨t, ⟨h1, fun x ↦ ?_⟩, fun t' ⟨h4, h5⟩ ↦ h3 t' ⟨h4, HomOver.ext_of_const fun x ↦ (h5 x).trans (HomOver.sections_ofConst ψ x).symm⟩⟩
  exact (congrArg (fun t : HomOver g ((Functor.const _).obj (.of P)) L'.monoid ↦ t.sections x) h2).trans (HomOver.sections_ofConst ψ x)

section Chart

variable {φ : P →* 𝒪.obj X} {L : PrelogStructure 𝒪 X} (hL : L.IsLogStructure) (ψ : P →* L.monoid.obj (self X))
  (h : ∀ x, L.str (self X) (ψ x) = toSelf X (φ x))

include h in
theorem str_map_fromSelf (B : Et X) (x : P) : L.str B ((L.monoid.map (fromSelf B)).hom (ψ x)) = (𝒪.map (ofBase B)).hom (φ x) :=
  (L.str_map (fromSelf B) (ψ x)).trans ((congrArg _ (h x)).trans (map_fromSelf_toSelf B _))

/-- The map from the associated log rings of a prelog ring `P → 𝒪(X)` to a log structure `L` that is given by `P → L(X)`. -/
noncomputable def constHom : (const φ).logify.monoid ⟶ L.monoid where
  app B := CommMonCat.ofHom (Logification.lift (hL.isLogRing B) (.id _) ((L.monoid.map (fromSelf B)).hom.comp ψ)
    (MonoidHom.ext (str_map_fromSelf ψ h B)))
  naturality B C f := by
    refine CommMonCat.hom_ext (Logification.hom_ext_of_isLogRing (hL.isLogRing C) (f := (𝒪.map ((incl X).map f)).hom.toMonoidHom)
      (MonoidHom.ext fun x ↦ ?_) (MonoidHom.ext fun x ↦ ?_) (MonoidHom.ext fun x ↦ ?_))
    · exact (Logification.apply_lift ..).trans ((const φ).logify.str_map f x)
    · exact (L.str_map f _).trans (congrArg _ (Logification.apply_lift ..))
    · refine (congrArg _ (Logification.map_of ..)).trans ((Logification.lift_of ..).trans (.trans ?_ (congrArg _ (Logification.lift_of ..)).symm))
      exact (congrArg (fun a ↦ (L.monoid.map a).hom (ψ x)) (self_hom_ext (fromSelf C) (fromSelf B ≫ f))).trans
        (map_comp_apply L.monoid (fromSelf B) f (ψ x))

theorem constHom_of (B : Et X) (x : P) : ((constHom hL ψ h).app B).hom (Logification.of _ x) = (L.monoid.map (fromSelf B)).hom (ψ x) :=
  Logification.lift_of ..

theorem str_constHom (B : Et X) (x : (const φ).logify.monoid.obj B) :
    L.str B (((constHom hL ψ h).app B).hom x) = (const φ).logify.str B x := Logification.apply_lift ..

/-- **Charts** (`proofs.md`, 8.7): a homomorphism from `P` to the global sections of a log structure `L` is a chart if `L` is the log structure
associated with `P`. -/
def IsChart : Prop := IsLocallyBijective (covers X) (constHom hL ψ h)

variable {hL ψ h} in
theorem IsChart.isAssociated (H : IsChart hL ψ h) : IsAssociated (constHom hL ψ h) := ⟨hL, str_constHom hL ψ h, H⟩

theorem constSections_constHom (x : P) : constSections (constHom hL ψ h) x = ψ x :=
  (constHom_of hL ψ h (self X) x).trans ((congrArg (fun a ↦ (L.monoid.map a).hom (ψ x)) (self_hom_ext (fromSelf (self X)) (𝟙 _))).trans
    (map_id_apply L.monoid (self X) (ψ x)))

end Chart

section

variable {φ : P →* 𝒪.obj X} {L : PrelogStructure 𝒪 X} {η : (const φ).logify.monoid ⟶ L.monoid} (hη : IsAssociated η)
include hη

theorem IsAssociated.str_constSections (x : P) : L.str (self X) (constSections η x) = toSelf X (φ x) :=
  (hη.str_app _ _).trans (Logification.toRing_of x)

theorem IsAssociated.eq_constHom : constHom hη.isLogStructure (constSections η) hη.str_constSections = η := by
  ext B x
  refine DFunLike.congr_fun (Logification.hom_ext_of_isLogRing (hη.isLogStructure.isLogRing B) (α := (const φ).str B) (f := .id _)
    (MonoidHom.ext (str_constHom hη.isLogStructure _ hη.str_constSections B)) (MonoidHom.ext (hη.str_app B)) (MonoidHom.ext fun m ↦ ?_)) x
  refine (constHom_of ..).trans ?_
  exact (app_map_apply η (fromSelf B) _).symm.trans (congrArg (η.app B).hom (Logification.map_of ..))

/-- If `L` is the log structure associated with `P → 𝒪(X)`, then `P → L(X)` is a chart. -/
theorem IsAssociated.isChart : IsChart hη.isLogStructure (constSections η) hη.str_constSections := by
  rw [IsChart, hη.eq_constHom]
  exact hη.isLocallyBijective

end

end PrelogStructure

end Const

end EtaleGeometry

end TauCeti
