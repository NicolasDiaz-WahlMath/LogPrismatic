/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.DisjointCover
public import LogPrismatic.Prismatic.Etale.DeltaLog

/-!
# `δ_log`-structures on inverse images and disjoint unions

A `δ_log`-structure on a log structure `L` extends in exactly one way to its inverse images, and compatibility with `δ_log` can be tested
before passing to the inverse image (`proofs.md`, 9.8 (b)). Both follow from the universal property of the inverse image, applied to the log
structure `R` whose homomorphisms are the `δ_log`-structures. In the same way `δ_log`-structures on a disjoint union are families of
`δ_log`-structures on the pieces (`proofs.md`, 9.8 (c)).

## Main results

* `EtaleGeometry.PrelogStructure.IsInverseImage.exists_deltaLog`
* `EtaleGeometry.PrelogStructure.IsInverseImage.isCompatible`
* `EtaleGeometry.IsDisjointCover.exists_deltaLog`, `EtaleGeometry.IsDisjointCover.isCompatible`

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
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

variable {L : PrelogStructure (ring p) X} {L' : PrelogStructure (ring p) X'} {L'' : PrelogStructure (ring p) X''}
  {D : DeltaLog L} {D' : DeltaLog L'} {D'' : DeltaLog L''} {h : HomOver g L.monoid L'.monoid}

/-- A homomorphism that is compatible with `δ_log`, as a composition with the homomorphisms to `R`. -/
theorem DeltaLog.IsCompatible.isComp (H : D.IsCompatible D' h) (hh : IsOver g h) : IsComp h (D'.toHomOver g') (D.toHomOver (g ≫ g')) :=
  fun u v hu _ _ x ↦ (mapLogPair_comp u v ((D.val _).toLogPair x)).trans
    (congrArg (mapLogPair v) (LogPair.ext (hh u hu x).symm (H u hu x).symm))

/-- **Compatibility with `δ_log`** can be tested after composition with a strict homomorphism (`proofs.md`, 9.8 (b)). -/
theorem IsInverseImage.isCompatible (H : IsInverseImage h) (hg : g ≫ g' = g'') {h' : HomOver g' L'.monoid L''.monoid} (hh' : IsOver g' h')
    {h'' : HomOver g'' L.monoid L''.monoid} (hc : IsComp h h' h'') (h1 : D.IsCompatible D' h) (h2 : D.IsCompatible D'' h'') :
    D'.IsCompatible D'' h' := by
  subst hg
  have h3 : IsComp h (h'.postcomp (D''.toHomOver (𝟙 X'')).toNatTrans) (D.toHomOver (g ≫ g')) := fun u v hu hv w x ↦ by
    refine Eq.trans ?_ (mapLogPair_id _).symm
    refine LogPair.ext ?_ ?_
    · exact ((congrArg (L''.str _) (hc u v hu hv w x)).symm.trans (IsOver.of_isComp rfl H.isOver hh' hc _ w x)).symm
    · exact ((congrArg (D''.val _).deltaLog (hc u v hu hv w x)).symm.trans (h2 _ w x)).symm
  have h4 : IsOver (M' := logPair X'') g' (h'.postcomp (D''.toHomOver (𝟙 X'')).toNatTrans) := fun k w x ↦
    (congrArg LogPair.fst (mapLogPair_id _)).trans (hh' k w x)
  have h5 := (H.existsUnique_factor_over rfl isLogStructure_logPair _ (D.isOver_toHomOver (g := g ≫ g'))).unique ⟨h4, h3⟩
    ⟨D'.isOver_toHomOver, h1.isComp H.isOver⟩
  intro B B' k w x
  exact (congrArg LogPair.snd (mapLogPair_id _)).symm.trans
    (congrArg (fun t : HomOver g' L'.monoid (logPair X'').monoid ↦ LogPair.snd (t.app k w x)) h5)

/-- **`δ_log`-structures extend to inverse images** (`proofs.md`, 9.8 (b)). -/
theorem IsInverseImage.exists_deltaLog (H : IsInverseImage h) (D : DeltaLog L) : ∃ D' : DeltaLog L', D.IsCompatible D' h := by
  obtain ⟨s, ⟨h1, h2⟩, -⟩ := H.existsUnique_factor_over (Category.comp_id g) isLogStructure_logPair (D.toHomOver g) D.isOver_toHomOver
  refine ⟨.ofHomOver s h1, fun {B B'} k w x ↦ ?_⟩
  have h3 := h2 (B := B) (B' := B') (B'' := B') k (𝟙 _) w (comp_id_eq (𝒜 := BoundedPrismCat.{u} p) B') ((congrArg (B.str ≫ ·) (Category.comp_id k)).trans w) x
  refine (congrArg LogPair.snd h3).symm.trans ?_
  exact congrArg (fun a : (toPrism X).obj B ⟶ (toPrism X').obj B' ↦ (toHom a).toRingHom ((D.val B).deltaLog x)) (Category.comp_id k)

end PrelogStructure

namespace IsDisjointCover

open HomOver PrelogStructure

/-- The homomorphism `R ⟶ g_* R`. -/
def logPairHom (g : X ⟶ X') : HomOver g (logPair X).monoid (logPair X').monoid where
  app k _ := mapLogPair k
  map_app k _ f' x := (mapLogPair_comp k ((toPrism X').map f') x).symm
  app_map f k _ x := (mapLogPair_comp ((toPrism X).map f) k x).symm

theorem bijectiveOnIsos_logPairHom (g : X ⟶ X') : (logPairHom g).BijectiveOnIsos := fun k _ _ ↦ by
  refine Function.bijective_iff_has_inverse.mpr ⟨mapLogPair (inv k), fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (mapLogPair_comp k (inv k) x).symm.trans ((congrArg (mapLogPair · x) (IsIso.hom_inv_id k)).trans (mapLogPair_id x))
  · exact (mapLogPair_comp (inv k) k x).symm.trans ((congrArg (mapLogPair · x) (IsIso.inv_hom_id k)).trans (mapLogPair_id x))

variable {ι : Type} [Finite ι] {Y : ι → BoundedPrismCat.{u} p} {a : ∀ i, X' ⟶ Y i} (ha : IsDisjointCover a) {M : PrelogStructure (ring p) X'}
  {N : ∀ i, PrelogStructure (ring p) (Y i)} {D : ∀ i, DeltaLog (N i)} {π : ∀ i, HomOver (a i) M.monoid (N i).monoid}
include ha

/-- **`δ_log`-structures on the pieces** of a disjoint union come from a `δ_log`-structure on the union. -/
theorem exists_deltaLog (D : ∀ i, DeltaLog (N i)) (hπ : ∀ i, IsOver (a i) (π i)) : ∃ E : DeltaLog M, ∀ i, E.IsCompatible (D i) (π i) := by
  obtain ⟨s, hs, -⟩ := ha.existsUnique_lift isLogStructure_logPair.isMonoidSheaf (fun i ↦ bijectiveOnIsos_logPairHom (a i)) (g := 𝟙 X') (b := a)
    (fun i ↦ Category.id_comp (a i)) fun i ↦ (π i).postcomp ((D i).toHomOver (𝟙 (Y i))).toNatTrans
  have h0 (i : ι) : IsOver (M' := logPair (Y i)) (a i) ((π i).postcomp ((D i).toHomOver (𝟙 (Y i))).toNatTrans) := fun k w x ↦
    (congrArg LogPair.fst (mapLogPair_id _)).trans (hπ i k w x)
  have h1 : IsOver (M' := logPair X') (𝟙 X') s := ha.isOver_of_isComp (M := logPair X') (N := fun i ↦ logPair (Y i)) (fun i ↦ Category.id_comp (a i))
    (fun i _ _ _ _ _ ↦ rfl) (fun i ↦ h0 i) hs
  refine ⟨.ofHomOver s h1, fun i {B B'} k w x ↦ ?_⟩
  have h2 := hs i (𝟙 _) k (comp_id_eq (𝒜 := BoundedPrismCat.{u} p) B) w ((congrArg (B.str ≫ ·) (Category.id_comp k)).trans w) x
  refine Eq.trans ?_ (congrArg LogPair.snd h2)
  refine Eq.trans ?_ (congrArg LogPair.snd (mapLogPair_id _)).symm
  exact congrArg ((D i).val B').deltaLog ((π i).app_congr (Category.id_comp k).symm w x)

/-- A homomorphism to a log structure on a disjoint union is compatible with `δ_log` if its components are. -/
theorem isCompatible {E : DeltaLog M} (hE : ∀ i, E.IsCompatible (D i) (π i)) {L : PrelogStructure (ring p) X} {D₀ : DeltaLog L}
    {b : ∀ i, X ⟶ Y i} (hb : ∀ i, g ≫ a i = b i) {t : ∀ i, HomOver (b i) L.monoid (N i).monoid} (ht : ∀ i, D₀.IsCompatible (D i) (t i))
    {s : HomOver g L.monoid M.monoid} (hs : ∀ i, IsComp s (π i) (t i)) : D₀.IsCompatible E s := fun {B B'} k w x ↦ by
  refine (ha.bijective (isMonoidSheaf_ringMonoid (ring p)) (fun i ↦ bijectiveOnIsos_ringHomOver (a i)) B').1 (funext fun i ↦ ?_)
  have w' : ofBase B ≫ k ≫ toPush (a i) B' = b i ≫ ofBase (pushObj (a i) B') := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toPush (a i) B') w).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (g ≫ ·) (isPushout_toPush (a i) B').w).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hb i)))
  have h1 := hE i (toPush (a i) B') (isPushout_toPush (a i) B').w (s.app k w x)
  have h2 := hs i k (toPush (a i) B') w (isPushout_toPush (a i) B').w w' x
  exact h1.symm.trans ((congrArg _ h2).symm.trans ((ht i _ w' x).trans (ring_map_comp (𝒪 := ring p) k (toPush (a i) B') _)))

end IsDisjointCover

end EtaleGeometry

end TauCeti
