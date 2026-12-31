/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Etale.LogReduction
public import LogPrismatic.DeltaRing.Log.Lift

/-!
# `δ_log`-structures on the étale site of a bounded prism

A `δ_log`-structure on a prelog structure for `𝒪(B) = B` consists of `δ_log`-structures on its values that are compatible with all maps.
It extends uniquely to the associated log structure (`proofs.md`, 8.5 (c)). As for log rings, no computation with `δ_log` is needed: the
prelog rings `R(B) = {(a, d) : a ^ p * d = δ a}` form a log structure, and a `δ_log`-structure is a homomorphism to it.

## Main definitions

* `EtaleGeometry.PrelogStructure.DeltaLog M`: the `δ_log`-structures on `M`.
* `EtaleGeometry.PrelogStructure.DeltaLog.IsCompatible`: homomorphisms over a map of prisms that are compatible with `δ_log`.
* `EtaleGeometry.logPair X`: the log structure `B ↦ R(B)`.

## Main results

* `EtaleGeometry.PrelogStructure.IsAssociated.existsUnique_deltaLog`: the extension to the associated log structure.
* `EtaleGeometry.PrelogStructure.IsAssociated.isCompatible`: compatibility with `δ_log` can be tested before passing to the associated log
  structure.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.4 and §8.5.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037, 2.14, 2.15.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat

open EtalePrism (toPrism isFlat_map)

variable {p : ℕ} [Fact p.Prime]

namespace EtaleGeometry

variable {X X' X'' : BoundedPrismCat.{u} p} {g : X ⟶ X'} {g' : X' ⟶ X''}

open PrelogStructure

/-- The homomorphism `R(Y) → R(Z)` of a map of bounded prisms. -/
def mapLogPair {Y Z : BoundedPrismCat.{u} p} (k : Y ⟶ Z) : LogPair p Y.obj →* LogPair p Z.obj :=
  LogPair.map (toHom k).toRingHom (toHom k).map_delta

theorem mapLogPair_comp {Y Y' Y'' : BoundedPrismCat.{u} p} (k : Y ⟶ Y') (k' : Y' ⟶ Y'') (x : LogPair p Y.obj) :
    mapLogPair (k ≫ k') x = mapLogPair k' (mapLogPair k x) :=
  LogPair.ext (RingHom.congr_fun (toRingHom_comp k k') x.fst) (RingHom.congr_fun (toRingHom_comp k k') x.snd)

theorem mapLogPair_id {Y : BoundedPrismCat.{u} p} (x : LogPair p Y.obj) : mapLogPair (𝟙 Y) x = x :=
  LogPair.ext (RingHom.congr_fun (PrismCat.id_toRingHom Y.obj) x.fst) (RingHom.congr_fun (PrismCat.id_toRingHom Y.obj) x.snd)

/-- The prelog structure `B ↦ R(B)`. -/
def logPair (X : BoundedPrismCat.{u} p) : PrelogStructure (ring p) X where
  monoid := {
    obj B := .of (LogPair p ((toPrism X).obj B).obj)
    map f := CommMonCat.ofHom (mapLogPair ((toPrism X).map f))
    map_id _ := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ (congrArg (mapLogPair · x) ((toPrism X).map_id _)).trans (mapLogPair_id x))
    map_comp f f' := CommMonCat.hom_ext (MonoidHom.ext fun x ↦
      (congrArg (mapLogPair · x) ((toPrism X).map_comp f f')).trans (mapLogPair_comp _ _ x)) }
  str B := LogPair.proj p ((toPrism X).obj B).obj
  str_map _ _ := rfl

/-- **The log rings `R(B)` form a log structure** (`proofs.md`, proof of 8.5 (c)). -/
theorem isLogStructure_logPair : (logPair X).IsLogStructure := by
  refine ⟨fun {ι _ B C} f hf (s : ∀ i, LogPair p ((toPrism X).obj (C i)).obj) hs ↦ ?_,
    fun B ↦ LogPair.isLogRing_proj (p := p) (A := ((toPrism X).obj B).obj)⟩
  have hs' (i j : ι) {Z : EtalePrism X} (a : C i ⟶ Z) (b : C j ⟶ Z) (e : f i ≫ a = f j ≫ b) :
      mapLogPair ((toPrism X).map a) (s i) = mapLogPair ((toPrism X).map b) (s j) := hs i j a b e
  obtain ⟨a, ha, hau⟩ := IsEtaleSheaf.hasUniqueGluing (𝒪 := ring p) X f hf (fun i ↦ (s i).fst) fun i j Z a b e ↦
    congrArg LogPair.fst (hs' i j a b e)
  obtain ⟨d, hd, hdu⟩ := IsEtaleSheaf.hasUniqueGluing (𝒪 := ring p) X f hf (fun i ↦ (s i).snd) fun i j Z a b e ↦
    congrArg LogPair.snd (hs' i j a b e)
  have ha' (i : ι) : (toHom ((toPrism X).map (f i))).toRingHom a = (s i).fst := ha i
  have hd' (i : ι) : (toHom ((toPrism X).map (f i))).toRingHom d = (s i).snd := hd i
  let a₀ : ((toPrism X).obj B).obj := a
  let d₀ : ((toPrism X).obj B).obj := d
  let e₀ : ((toPrism X).obj B).obj := DeltaRing.delta p a₀
  have he (i : ι) : (toHom ((toPrism X).map (f i))).toRingHom e₀ = DeltaRing.delta p (s i).fst :=
    ((toHom ((toPrism X).map (f i))).map_delta a₀).trans (congrArg _ (ha' i))
  have h1 : a₀ ^ p * d₀ = e₀ := by
    refine (IsEtaleSheaf.hasUniqueGluing (𝒪 := ring p) X f hf (fun i ↦ (toHom ((toPrism X).map (f i))).toRingHom e₀)
      fun i j Z a' b' e ↦ ?_).unique (fun i ↦ ?_) (fun i ↦ rfl)
    · refine (ring_map_comp (𝒪 := ring p) ((toPrism X).map (f i)) ((toPrism X).map a') e₀).symm.trans (.trans ?_
        (ring_map_comp (𝒪 := ring p) ((toPrism X).map (f j)) ((toPrism X).map b') e₀))
      rw [← Functor.map_comp, e, Functor.map_comp]
    · change (toHom ((toPrism X).map (f i))).toRingHom (a₀ ^ p * d₀) = _
      rw [map_mul, map_pow, ha', hd', he, (s i).pow_mul_snd]
  refine ⟨(⟨a₀, d₀, h1⟩ : LogPair p ((toPrism X).obj B).obj), fun i ↦ LogPair.ext (ha' i) (hd' i), fun (x : LogPair p _) hx ↦ ?_⟩
  exact LogPair.ext (hau x.fst fun i ↦ congrArg LogPair.fst (hx i)) (hdu x.snd fun i ↦ congrArg LogPair.snd (hx i))

namespace PrelogStructure

/-- **A `δ_log`-structure** on a prelog structure for `𝒪(B) = B` (`proofs.md`, 8.4). -/
structure DeltaLog (M : PrelogStructure (ring p) X) where
  /-- The `δ_log`-structures of the values. -/
  val (B : EtalePrism X) : DeltaLogStructure p (M.ringStr B)
  val_map {B C : EtalePrism X} (f : B ⟶ C) (x : M.monoid.obj B) :
    (val C).deltaLog ((M.monoid.map f).hom x) = (toHom ((toPrism X).map f)).toRingHom ((val B).deltaLog x)

namespace DeltaLog

variable {M : PrelogStructure (ring p) X} {M' : PrelogStructure (ring p) X'}

@[ext]
theorem ext {D D' : DeltaLog M} (h : ∀ B x, (D.val B).deltaLog x = (D'.val B).deltaLog x) : D = D' := by
  obtain ⟨v, _⟩ := D
  obtain ⟨v', _⟩ := D'
  have : v = v' := funext fun B ↦ DeltaLogStructure.toLogPair_injective (MonoidHom.ext fun x ↦ LogPair.ext rfl (h B x))
  subst this
  rfl

variable (D : DeltaLog M) (D' : DeltaLog M')

variable (g) in
/-- The homomorphism `M ⟶ g_* R` of a `δ_log`-structure on `M`. -/
def toHomOver : HomOver g M.monoid (logPair X').monoid where
  app {B _} k _ := (mapLogPair k).comp (D.val B).toLogPair
  map_app k _ f' _ := (mapLogPair_comp k ((toPrism X').map f') _).symm
  app_map {B C _} f k _ x := by
    refine Eq.trans ?_ (mapLogPair_comp ((toPrism X).map f) k _).symm
    exact congrArg (mapLogPair k) (LogPair.ext (M.ringStr_map f x) (D.val_map f x))

theorem isOver_toHomOver : IsOver (M' := logPair X') g (D.toHomOver g) := fun _ _ _ ↦ rfl

/-- The `δ_log`-structure of a homomorphism to `R`. -/
def ofHomOver (t : HomOver (𝟙 X) M.monoid (logPair X).monoid) (ht : IsOver (M' := logPair X) (𝟙 X) t) : DeltaLog M where
  val B := .ofLogPair (t.toNatTrans.app B).hom (MonoidHom.ext fun x ↦ (ht (𝟙 _) _ x).trans
    (RingHom.congr_fun (congrArg CommRingCat.Hom.hom ((ring p).map_id _)) _))
  val_map f x := congrArg LogPair.snd (app_map_apply t.toNatTrans f x)

/-- A homomorphism `M ⟶ g_* M'` over the structure sheaves is compatible with `δ_log`. -/
def IsCompatible (h : HomOver g M.monoid M'.monoid) : Prop :=
  ∀ {B : EtalePrism X} {B' : EtalePrism X'} (k : (toPrism X).obj B ⟶ (toPrism X').obj B') (w : B.str ≫ k = g ≫ B'.str)
    (x : M.monoid.obj B), (D'.val B').deltaLog (h.app k w x) = (toHom k).toRingHom ((D.val B).deltaLog x)

variable {D D'} in
/-- The values of `δ_log` on the images of global sections. -/
theorem IsCompatible.deltaLog_sections {h : HomOver g M.monoid M'.monoid} (hh : D.IsCompatible D' h) (x : M.monoid.obj (self X)) :
    (D'.val (self X')).deltaLog (h.sections x) = (toHom g).toRingHom ((D.val (self X)).deltaLog x) :=
  (hh (B := self X) (B' := self X') _ (ofBase_selfMap g) x).trans (congrArg (fun k : X ⟶ X' ↦ (toHom k).toRingHom _) (selfMap_eq g))

theorem val_fromSelf (B : EtalePrism X) (x : M.monoid.obj (self X)) :
    (D.val B).deltaLog ((M.monoid.map (fromSelf B)).hom x) = (toHom B.str).toRingHom ((D.val (self X)).deltaLog x) :=
  (D.val_map (fromSelf B) x).trans (congrArg (fun k : X ⟶ (toPrism X).obj B ↦ (toHom k).toRingHom _) (map_fromSelf_eq B))

theorem isCompatible_id : D.IsCompatible D (HomOver.id M.monoid) := fun k w x ↦
  D.val_map (homMk k (w.trans (Category.id_comp _))) x

variable {D D'} in
theorem IsCompatible.comp {M'' : PrelogStructure (ring p) X''} {D'' : DeltaLog M''} {h : HomOver g M.monoid M'.monoid}
    {h' : HomOver g' M'.monoid M''.monoid} (hh : D.IsCompatible D' h) (hh' : D'.IsCompatible D'' h') :
    D.IsCompatible D'' (h.comp h') := fun {B B''} k w x ↦ by
  obtain ⟨B', a, b, sq, hb, rfl⟩ := HomOver.exists_factor k w
  rw [HomOver.comp_app h h' a b sq.w hb rfl, hh' b hb, hh a sq.w]
  exact (RingHom.congr_fun (toRingHom_comp a b) _).symm

end DeltaLog

namespace IsAssociated

variable {M L : PrelogStructure (ring p) X} {η : M.logify.monoid ⟶ L.monoid} (hη : IsAssociated η)
include hη

/-- **Compatibility with `δ_log`** can be tested before passing to the associated log structure (`proofs.md`, 8.5 (c)). -/
theorem isCompatible (D : DeltaLog L) {L' : PrelogStructure (ring p) X'} (D' : DeltaLog L') (h : HomOver g L.monoid L'.monoid)
    (hh : IsOver g h) (H : ∀ {B : EtalePrism X} {B' : EtalePrism X'} (k : (toPrism X).obj B ⟶ (toPrism X').obj B')
      (w : B.str ≫ k = g ≫ B'.str) (x : M.monoid.obj B), (D'.val B').deltaLog (h.app k w (((M.toLogify ≫ η).app B).hom x)) =
        (toHom k).toRingHom ((D.val B).deltaLog (((M.toLogify ≫ η).app B).hom x))) : D.IsCompatible D' h := by
  let t : HomOver g L.monoid (logPair X').monoid := h.postcomp (D'.toHomOver (𝟙 X')).toNatTrans
  have ht {B : EtalePrism X} {B' : EtalePrism X'} (k : (toPrism X).obj B ⟶ (toPrism X').obj B') (w : B.str ≫ k = g ≫ B'.str)
      (x : L.monoid.obj B) : t.app k w x = (D'.val B').toLogPair (h.app k w x) := mapLogPair_id _
  have h1 : IsOver (M' := logPair X') g t := fun k w x ↦ (congrArg LogPair.fst (ht k w x)).trans (hh k w x)
  have h2 : (D.toHomOver g).precomp (M.toLogify ≫ η) = t.precomp (M.toLogify ≫ η) := by
    ext B B' k w x
    exact (LogPair.ext (hh k w _).symm (H k w x).symm).trans (ht k w _).symm
  have h0 : IsOver (M := M) (M' := logPair X') g ((D.toHomOver g).precomp (M.toLogify ≫ η)) := fun {B _} k w x ↦
    (D.isOver_toHomOver k w (((M.toLogify ≫ η).app B).hom x)).trans
      (congrArg ((ring p).map k).hom ((hη.str_app B _).trans (Logification.toRing_of x)))
  have h3 := (hη.existsUnique_extend isLogStructure_logPair ((D.toHomOver g).precomp (M.toLogify ≫ η)) h0).unique
    (y₁ := D.toHomOver g) (y₂ := t) ⟨D.isOver_toHomOver, rfl⟩ ⟨h1, h2.symm⟩
  intro B B' k w x
  have h4 := (congrArg (fun a : HomOver g L.monoid (logPair X').monoid ↦ LogPair.snd (a.app k w x)) h3).symm
  exact (congrArg LogPair.snd (ht k w x)).symm.trans h4

/-- **`δ_log`-structures extend uniquely to the associated log structure** (`proofs.md`, 8.5 (c)). -/
theorem existsUnique_deltaLog (D : DeltaLog M) : ∃! D' : DeltaLog L,
    ∀ B x, (D'.val B).deltaLog (((M.toLogify ≫ η).app B).hom x) = (D.val B).deltaLog x := by
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := hη.existsUnique_extend isLogStructure_logPair (D.toHomOver (𝟙 X)) D.isOver_toHomOver
  refine ⟨.ofHomOver t h1, fun B x ↦ ?_, fun D' hD' ↦ ?_⟩
  · refine (congrArg (fun a : HomOver (𝟙 X) M.monoid (logPair X).monoid ↦ LogPair.snd ((a.toNatTrans.app B).hom x)) h2).trans ?_
    exact congrArg LogPair.snd (mapLogPair_id ((D.val B).toLogPair x))
  · have h4 := h3 (D'.toHomOver (𝟙 X)) ⟨D'.isOver_toHomOver, ?_⟩
    · ext B x
      refine Eq.trans ?_ (congrArg (fun a : HomOver (𝟙 X) L.monoid (logPair X).monoid ↦ LogPair.snd ((a.toNatTrans.app B).hom x)) h4)
      exact (congrArg LogPair.snd (mapLogPair_id ((D'.val B).toLogPair x))).symm
    · ext B B' k w x
      exact congrArg (mapLogPair k) (LogPair.ext ((hη.str_app _ _).trans (Logification.toRing_of _)) (hD' B x))

end IsAssociated

end PrelogStructure

end EtaleGeometry

end TauCeti
