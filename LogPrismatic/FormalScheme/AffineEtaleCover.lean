/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.AffineCover
public import LogPrismatic.FormalScheme.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Affine étale covers of a `p`-adic formal scheme

If the special fibre of `X` has affine diagonal, for example if it is separated, then étale points that cover `X` are an affine étale cover in the sense of
`LogPrismatic.Etale.Functor` (`proofs.md`, 11.12). So the description of crystals by framed objects applies to `X`.

## Main results

* `FormalScheme.isAffineEtaleCover`: finite covers of `X` by étale points are affine étale covers.
* `FormalScheme.exists_isAffineEtaleCover`: if `X` is quasi-compact, every cover by étale points has a finite subfamily that is an affine étale cover.

## Tau Ceti

Roadmap PrismaticCohomology, §1.0.
-/

@[expose] public section

universe u w

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

namespace TauCeti

open EtaleGeometry SpfCat

variable {p : ℕ} [Fact p.Prime]

attribute [local instance] CompleteRing.topology

/-- Étale maps out of `Spf R` go to complete rings. -/
theorem SpfCat.exists_eq_ring_of_isEt {R : CompleteRing.{u} p} : ∀ {Z : SpfCat.{u} p} {f : ring R ⟶ Z}, EtaleGeometry.isEt f → ∃ S, Z = ring S
  | ring S, _, _ => ⟨S, rfl⟩
  | quot _, _, h => h.elim

namespace FormalScheme

variable {X : FormalScheme.{u}} [IsPAdic p X]

/-- **Affine étale covers** (`proofs.md`, 11.12 (b)): finite families of étale points that cover `X` are affine étale covers, if the special fibre has
affine diagonal. -/
theorem isAffineEtaleCover [IsAffineHom (pullback.diagonal (terminal.from (specialFibre p X)))] {ι : Type} {R : ι → CompleteRing.{u} p}
    {v : ∀ i, (R i).spf ⟶ X} (hv : ∀ i, IsEtalePoint p X (v i)) (hc : ∀ x : X, ∃ i, x ∈ Set.range (v i).hom.base) :
    FormalFunctor.IsAffineEtaleCover (X := X.points p) v := fun T t ↦ by
  have hX : IsAffineHom (pullback.diagonal (terminal.from (specialFibreOnSpf p X).scheme)) := ‹_›
  obtain ⟨T', f, r, h1, h2, h3⟩ := SpecialFibre.exists_isEtaleCover_fiberProduct (𝔛 := specialFibreOnSpf p X) (T := ring T) (R := fun i ↦ ring (R i))
    (v := v) hv (fun x ↦ by
      obtain ⟨i, hi⟩ := hc ((specialFibreι p X).hom.base x)
      exact ⟨i, (range_redPoint (T := ring (R i)) (v i)).ge hi⟩) t
  choose S hS using fun i ↦ exists_eq_ring_of_isEt (h1.isEt i)
  obtain rfl : T' = fun i ↦ ring (S i) := funext hS
  exact ⟨S, f, r, ⟨h1.isEt, h1.eq_top⟩, h2, fun i W g s h ↦ h3 i (ring W) g s h⟩

variable (p) in
/-- **Refinements** (`proofs.md`, 11.12 (c)): if `X` is quasi-compact and the special fibre has affine diagonal, then every family of étale points that
covers `X` has a finite subfamily that is an affine étale cover. -/
theorem exists_isAffineEtaleCover [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from (specialFibre p X)))] {κ : Type w}
    {R : κ → CompleteRing.{u} p} {v : ∀ k, (R k).spf ⟶ X} (hv : ∀ k, IsEtalePoint p X (v k)) (hc : ∀ x : X, ∃ k, x ∈ Set.range (v k).hom.base) :
    ∃ (ι : Type) (_ : Finite ι) (e : ι → κ), FormalFunctor.IsAffineEtaleCover (X := X.points p) fun i ↦ v (e i) := by
  have ho (k : κ) : IsOpen (Set.range (v k).hom.base) := by
    have h1 : Etale (redPoint (T := ring (R k)) (v k)) := (hv k).etale
    have h2 : IsOpen ((specialFibreι p X).hom.base ⁻¹' Set.range (v k).hom.base) :=
      range_redPoint (T := ring (R k)) (v k) ▸ (Scheme.Hom.isOpenMap (redPoint (T := ring (R k)) (v k))).isOpen_range
    have h3 := (isHomeomorph_specialFibreι (p := p) (X := X)).isOpenMap _ h2
    rwa [Set.image_preimage_eq _ (isHomeomorph_specialFibreι (p := p) (X := X)).surjective] at h3
  have hX : IsCompact (Set.univ : Set X) := CompactSpace.isCompact_univ (X := X.toTopCat)
  obtain ⟨t, ht⟩ := hX.elim_finite_subcover (fun k ↦ Set.range (v k).hom.base) ho fun x _ ↦ Set.mem_iUnion.mpr (hc x)
  refine ⟨Fin t.card, inferInstance, fun i ↦ t.equivFin.symm i, isAffineEtaleCover (fun i ↦ hv _) fun x ↦ ?_⟩
  obtain ⟨k, hk, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  obtain ⟨j, hj⟩ := t.equivFin.symm.surjective ⟨k, hk⟩
  obtain rfl : (t.equivFin.symm j).1 = k := congrArg Subtype.val hj
  exact ⟨j, hx⟩

end FormalScheme

end TauCeti
