/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.Strict
public import LogPrismatic.Prismatic.NoTorsion

/-!
# Base change of prelog prisms along completely flat algebras

Let `(A, I, M)` be a prelog prism with `(A, I)` bounded, and `B` a `δ`-ring over `A` that is derived `(p, I)`-complete and
`(p, I)`-completely flat. Then `(B, I B, M)` is a prelog prism, and `(A, I, M) → (B, I B, M)` is strict and flat. This is
`proofs.md`, 2.5 (b).

## Main definitions

* `TauCeti.PrelogPrism.flatBaseChange`: the prelog prism `(B, I B, M)`.

## Main results

* `TauCeti.PrelogPrism.isStrict_toBaseChange`: the map to a base change is strict.
* `TauCeti.PrelogPrism.isFlat_toFlatBaseChange`: the map to `(B, I B, M)` is flat.
* `TauCeti.PrelogPrism.flatBaseChange_eq_pushforward`: the base change is a pushforward, so it has the universal property
  `TauCeti.PrelogPrism.pushforwardEquiv`.

## Tau Ceti

Roadmap PrismaticCohomologyPartIV, §8.8. It is `TauCeti.PrelogPrism.baseChange` without the assumption on `I`-torsion.
-/

public section

universe u

open TauCeti.DerivedDeRham

namespace TauCeti.PrelogPrism

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B] [Algebra A B]
  {M : Type*} [CommMonoid M] {α : M →* A} (P : PrelogPrism p α)

/-- The map from a prelog prism to a base change is strict. -/
theorem isStrict_toBaseChange (hf : DeltaRing.IsDeltaMap p (algebraMap A B))
    (hB : IsDerivedComplete (Ideal.span {(p : B)} ⊔ P.ideal.map (algebraMap A B)) B)
    (ht : ∀ b : B, (∀ a ∈ P.ideal, algebraMap A B a * b = 0) → b = 0) : (P.toBaseChange hf hB ht).IsStrict :=
  (Hom.isStrict_congr (f := (algebraMap A B : A →* B)) (h := .id M) (w := rfl) _
    (congrArg _ (P.toBaseChange_ringHom hf hB ht)) (P.toBaseChange_monoidHom hf hB ht)).mpr (.baseChange _ α)

variable (hP : P.IsBounded) (hf : DeltaRing.IsDeltaMap p (algebraMap A B))
  (hB : IsDerivedComplete (Ideal.span {(p : B)} ⊔ P.ideal.map (algebraMap A B)) B)
  (hflat : IsCompletelyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) (ModuleCat.of A B))

/-- **The prelog prism `(B, I B, M)`** for a completely flat `δ`-algebra `B` over a bounded prism `(A, I)`. -/
def flatBaseChange : PrelogPrism p ((algebraMap A B : A →* B).comp α) :=
  P.baseChange hf hB (hP.eq_zero_of_isCompletelyFlatModule hB hflat)

/-- The map `(A, I, M) → (B, I B, M)`. -/
def toFlatBaseChange : Hom P (P.flatBaseChange hP hf hB hflat) := P.toBaseChange hf hB _

@[simp]
theorem ideal_flatBaseChange : (P.flatBaseChange hP hf hB hflat).ideal = P.ideal.map (algebraMap A B) :=
  P.ideal_baseChange ..

@[simp]
theorem toPrism_flatBaseChange :
    (P.flatBaseChange hP hf hB hflat).toPrism = P.toPrism.flatBaseChange hP hf hB hflat := by
  rw [Prism.flatBaseChange_eq]
  exact P.toPrism_baseChange ..

@[simp]
theorem toFlatBaseChange_ringHom : (P.toFlatBaseChange hP hf hB hflat).ringHom = algebraMap A B :=
  P.toBaseChange_ringHom ..

@[simp]
theorem toFlatBaseChange_monoidHom : (P.toFlatBaseChange hP hf hB hflat).monoidHom = .id M :=
  P.toBaseChange_monoidHom ..

/-- The map `(A, I, M) → (B, I B, M)` is strict. -/
theorem isStrict_toFlatBaseChange : (P.toFlatBaseChange hP hf hB hflat).IsStrict := P.isStrict_toBaseChange hf hB _

/-- The map `(A, I, M) → (B, I B, M)` is flat. -/
theorem isFlat_toFlatBaseChange : (P.toFlatBaseChange hP hf hB hflat).toPrismHom.IsFlat := by
  rw [Prism.Hom.isFlat_iff]
  have h : (P.toFlatBaseChange hP hf hB hflat).toPrismHom.toRingHom = algebraMap A B := by simp
  rw [Prism.Hom.module, h]
  let e : B ≃ₗ[A] (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B) :=
    { AddEquiv.refl B with map_smul' := fun a b ↦ Algebra.smul_def a b }
  exact hflat.of_iso e.toModuleIso

/-- The base change is the pushforward along the map of prisms `(A, I) → (B, I B)`: both have the same `δ_log` and the same
prism. -/
theorem flatBaseChange_eq_pushforward (f : Prism.Hom P.toPrism (P.toPrism.flatBaseChange hP hf hB hflat))
    (h : f.toRingHom = algebraMap A B) :
    (∀ m, (P.flatBaseChange hP hf hB hflat).deltaLog m = (P.pushforward f).deltaLog m) ∧
      (P.flatBaseChange hP hf hB hflat).toPrism = (P.pushforward f).toPrism := by
  refine ⟨fun m ↦ ?_, by simp⟩
  rw [deltaLog_pushforward, h]
  exact (congrArg (fun D : DeltaLogStructure p _ ↦ D.deltaLog m) (P.toDeltaLogStructure_baseChange hf hB _)).trans
    (DeltaLogStructure.deltaLog_map ..)

end TauCeti.PrelogPrism
