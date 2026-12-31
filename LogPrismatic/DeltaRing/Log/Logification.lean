/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.DeltaRing.Log.Lift
public import LogPrismatic.Log.Logification
public import TauCeti.RingTheory.DeltaRing.Log.Logification

/-!
# `δ_log` on the associated log ring

A `δ_log`-structure on a prelog ring extends to exactly one on the associated log ring, and maps to log rings with
`δ_log`-structure extend. This is `proofs.md`, 1.6 and 1.7, and Koshikawa, *Logarithmic prismatic cohomology I*,
Proposition 2.14. The extension is `TauCeti.DeltaLogStructure.logification` in Tau Ceti. This file adds the extension of maps. The
proof uses that `δ_log`-structures are homomorphisms to a monoid `R(A)` that is itself a log ring, so that the universal property of
the associated log ring applies.

## Main definitions

* `TauCeti.DeltaLogStructure.Hom.liftLogification`: a map of `δ_log`-rings to a log ring extends.
* `TauCeti.DeltaLogStructure.coprodUnits`: the extension to a monoid `M × V` with a map `V →* Aˣ`.

## Main results

* `TauCeti.DeltaLogStructure.existsUnique_logification`: existence and uniqueness.
* `TauCeti.DeltaLogStructure.deltaLog_logification`: the formula.
* `TauCeti.DeltaLogStructure.coprodUnits_unique`: uniqueness on `M × V`.

## Tau Ceti

Roadmap PrismaticCohomologyPartIV, §8.5 (1).
-/

@[expose] public section

namespace TauCeti.DeltaLogStructure

open DeltaRing Logification

variable {p : ℕ} {A B M N V : Type*} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B] [CommMonoid M]
  [CommMonoid N] [CommMonoid V] {α : M →* A} {β : N →* B}

theorem Hom.comp_monoidHom_eq {D : DeltaLogStructure p α} {E : DeltaLogStructure p β} (f : Hom D E) : β.comp f.monoidHom = (f.ringHom : A →* B).comp α :=
  MonoidHom.ext f.apply_monoidHom

section CoprodUnits

/-- The homomorphism `Aˣ →* R(A)`. -/
noncomputable def unitsPair (p : ℕ) (A : Type*) [CommRing A] [DeltaRing p A] : Aˣ →* LogPair p A := (units p A).toLogPair

/-- The extension of `δ_log` to the monoid `M × V`, for a homomorphism `v : V →* Aˣ` (`proofs.md`, 1.7). -/
noncomputable def coprodUnits (D : DeltaLogStructure p α) (v : V →* Aˣ) :
    DeltaLogStructure p (α.coprod ((Units.coeHom A).comp v)) :=
  ofLogPair (D.toLogPair.coprod ((unitsPair p A).comp v)) (MonoidHom.ext fun _ ↦ rfl)

@[simp]
theorem deltaLog_coprodUnits_inl (D : DeltaLogStructure p α) (v : V →* Aˣ) (m : M) :
    (D.coprodUnits v).deltaLog (m, 1) = D.deltaLog m := by
  simp [coprodUnits]

theorem coprodUnits_unique (D : DeltaLogStructure p α) (v : V →* Aˣ)
    (E : DeltaLogStructure p (α.coprod ((Units.coeHom A).comp v))) (h : ∀ m, E.deltaLog (m, 1) = D.deltaLog m) :
    E = D.coprodUnits v := by
  ext ⟨m, x⟩
  have h1 : ((m, x) : M × V) = (m, 1) * (1, x) := by simp
  have h2 : (α.coprod ((Units.coeHom A).comp v)) (1, x) = v x := by simp
  rw [h1, deltaLog_mul, deltaLog_mul, h, deltaLog_coprodUnits_inl, E.deltaLog_eq_deltaLog_units h2,
    (D.coprodUnits v).deltaLog_eq_deltaLog_units h2]

end CoprodUnits

variable [Fact p.Prime]

/-- The formula for `δ_log` on the associated log ring. -/
theorem deltaLog_logification (D : DeltaLogStructure p α) (m : M) (u : Aˣ) :
    D.logification.deltaLog (of α m * unit α u) = D.deltaLog m + delta p (u : A) * ((u⁻¹ : Aˣ) : A) ^ p +
      p * D.deltaLog m * (delta p (u : A) * ((u⁻¹ : Aˣ) : A) ^ p) := by
  rw [deltaLog_mul, deltaLog_logification_toLogification, deltaLog_logification_unitsToLogification, deltaLog_units]

/-- **A `δ_log`-structure extends uniquely to the associated log ring** (Koshikawa, Proposition 2.14 (1)). Nothing is assumed
about the image of `p` in `A`. -/
theorem existsUnique_logification (D : DeltaLogStructure p α) :
    ∃! E : DeltaLogStructure p (toRing α), ∀ m, E.deltaLog (of α m) = D.deltaLog m :=
  ⟨D.logification, D.deltaLog_logification_toLogification, fun _ h ↦ D.eq_logification h⟩

section Lift

variable {D : DeltaLogStructure p α} {E : DeltaLogStructure p β}

/-- **A map of `δ_log`-rings to a log ring extends to the associated log ring** (`proofs.md`, 1.6 (b)). -/
noncomputable def Hom.liftLogification (hβ : IsLogRing β) (f : Hom D E) : Hom D.logification E where
  ringHom := f.ringHom
  monoidHom := lift hβ (f.ringHom : A →* B) f.monoidHom f.comp_monoidHom_eq
  map_delta := f.map_delta
  apply_monoidHom m := apply_lift hβ (f.ringHom : A →* B) f.monoidHom f.comp_monoidHom_eq m
  deltaLog_monoidHom := by
    refine (toLogPair_comp_iff D.logification E f.ringHom f.map_delta _ (comp_lift ..)).mp ?_
    refine hom_ext_of_isLogRing LogPair.isLogRing_proj (f := (f.ringHom : A →* B)) ?_ rfl ?_
    · rw [← MonoidHom.comp_assoc, proj_comp_toLogPair, comp_lift]
    · rw [MonoidHom.comp_assoc, lift_comp_of]
      refine MonoidHom.ext fun m ↦ LogPair.ext ?_ ?_
      · simp
      · simp

@[simp] theorem Hom.liftLogification_ringHom (hβ : IsLogRing β) (f : Hom D E) : (f.liftLogification hβ).ringHom = f.ringHom := rfl

theorem Hom.liftLogification_monoidHom (hβ : IsLogRing β) (f : Hom D E) :
    (f.liftLogification hβ).monoidHom = lift hβ (f.ringHom : A →* B) f.monoidHom f.comp_monoidHom_eq := rfl

theorem Hom.liftLogification_comp_toLogification (hβ : IsLogRing β) (f : Hom D E) : (f.liftLogification hβ).comp D.toLogification = f :=
  Hom.ext (by rw [comp_ringHom, toLogification_ringHom, RingHom.comp_id]; rfl)
    (by rw [comp_monoidHom, toLogification_monoidHom, liftLogification_monoidHom]; exact lift_comp_of ..)

theorem Hom.eq_liftLogification (hβ : IsLogRing β) (f : Hom D E) {g : Hom D.logification E} (h : g.comp D.toLogification = f) :
    g = f.liftLogification hβ := by
  have h1 : g.ringHom = f.ringHom := by
    rw [← h]
    rw [comp_ringHom, toLogification_ringHom, RingHom.comp_id]
  refine Hom.ext h1 (eq_lift _ _ _ _ (h1 ▸ g.comp_monoidHom_eq) ?_)
  rw [← h]
  rw [comp_monoidHom, toLogification_monoidHom]

end Lift

end TauCeti.DeltaLogStructure
