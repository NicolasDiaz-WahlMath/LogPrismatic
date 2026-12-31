/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.Strict
public import LogPrismatic.Prismatic.Log.Category

/-!
# Strict maps of prelog prisms

The pushforward `(B, J, M)` of a prelog prism `(A, I, M)` along a map of prisms `(A, I) → (B, J)`, and strict maps, for which
the log structure of the target is induced by the one of the source. This is `proofs.md`, 2.3 and 2.4.

## Main definitions

* `TauCeti.PrelogPrism.pushforward`: the pushforward.
* `TauCeti.PrelogPrism.Hom.IsStrict`: strict maps.
* `TauCeti.PrelogPrismCat.strict`: strict maps as a property of morphisms.

## Main results

* `TauCeti.PrelogPrism.pushforwardEquiv`: the universal property of the pushforward.
* `TauCeti.PrelogPrism.Hom.isStrict_toPushforward`, `TauCeti.PrelogPrism.Hom.isStrict_toLogify`.
* `TauCeti.PrelogPrism.Hom.IsStrict.comp_iff`: if `f` is strict, then `g ∘ f` is strict if and only if `g` is.
* `TauCeti.PrelogPrismCat.strict_logification_iff`: a map is strict if and only if its logification is.
* `TauCeti.PrelogPrismCat.strict_triv`: maps between trivial log structures are strict.

## Tau Ceti

Used in the roadmap BreuilKisinModules, Layer 4. The pushforward is a variant of `TauCeti.PrelogPrism.baseChange` that starts
from a map of prisms.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

namespace PrelogPrism

variable {A B C M N L : Type*} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B] [CommRing C] [DeltaRing p C]
  [CommMonoid M] [CommMonoid N] [CommMonoid L] {α : M →* A} {β : N →* B} {γ : L →* C}

section Pushforward

variable (P : PrelogPrism p α) {Q : Prism p B} (f : Prism.Hom P.toPrism Q)

/-- **The pushforward** `(B, J, M)` of `(A, I, M)` along a map of prisms `(A, I) → (B, J)`, with `δ_log` the composite
`M → A → B`. -/
def pushforward : PrelogPrism p ((f.toRingHom : A →* B).comp α) :=
  ⟨P.toDeltaLogStructure.map f.toRingHom f.map_delta, Q⟩

@[simp] theorem toPrism_pushforward : (P.pushforward f).toPrism = Q := rfl

@[simp]
theorem deltaLog_pushforward (m : M) : (P.pushforward f).deltaLog m = f.toRingHom (P.deltaLog m) :=
  DeltaLogStructure.deltaLog_map ..

/-- The map from a prelog prism to its pushforward. -/
def toPushforward : Hom P (P.pushforward f) where
  ringHom := f.toRingHom
  monoidHom := .id M
  map_delta := f.map_delta
  apply_monoidHom _ := rfl
  deltaLog_monoidHom _ := deltaLog_pushforward ..
  map_ideal_le := f.map_ideal_le

@[simp] theorem toPushforward_ringHom : (P.toPushforward f).ringHom = f.toRingHom := rfl
@[simp] theorem toPushforward_monoidHom : (P.toPushforward f).monoidHom = .id M := rfl

/-- **The universal property of the pushforward** (`proofs.md`, 2.3): maps `(B, J, M) → (C, K, L)` over a map of prisms `g`
are the maps `(A, I, M) → (C, K, L)` over `g ∘ f`. -/
def pushforwardEquiv {R : PrelogPrism p γ} (g : Prism.Hom Q R.toPrism) :
    {h : Hom (P.pushforward f) R // h.ringHom = g.toRingHom} ≃
      {h : Hom P R // h.ringHom = g.toRingHom.comp f.toRingHom} where
  toFun h := ⟨h.1.comp (P.toPushforward f), by rw [Hom.comp_ringHom, h.2, toPushforward_ringHom]⟩
  invFun h := ⟨{
    ringHom := g.toRingHom
    monoidHom := h.1.monoidHom
    map_delta := g.map_delta
    apply_monoidHom := fun m ↦ (h.1.apply_monoidHom m).trans (DFunLike.congr_fun h.2 _)
    deltaLog_monoidHom := fun m ↦ (h.1.deltaLog_monoidHom m).trans
      ((DFunLike.congr_fun h.2 _).trans (congrArg g.toRingHom (deltaLog_pushforward ..).symm))
    map_ideal_le := g.map_ideal_le }, rfl⟩
  left_inv h := Subtype.ext (Hom.ext h.2.symm (by simp))
  right_inv h := Subtype.ext (Hom.ext (by simp [h.2]) (by simp))

end Pushforward

namespace Hom

variable {P : PrelogPrism p α} {Q : PrelogPrism p β} {R : PrelogPrism p γ}

theorem comp_monoidHom_eq (f : Hom P Q) : β.comp f.monoidHom = (f.ringHom : A →* B).comp α :=
  MonoidHom.ext f.apply_monoidHom

/-- **Strict maps** of prelog prisms: the log structure of the target is the one induced by the source. This depends only on
the prelog rings. -/
def IsStrict (f : Hom P Q) : Prop := TauCeti.IsStrict (f.ringHom : A →* B) f.monoidHom f.comp_monoidHom_eq

theorem isStrict_congr {f : A →* B} {h : M →* N} {w : β.comp h = f.comp α} (F : Hom P Q) (h1 : (F.ringHom : A →* B) = f)
    (h2 : F.monoidHom = h) : F.IsStrict ↔ TauCeti.IsStrict f h w := by
  subst h1 h2
  exact Iff.rfl

theorem isStrict_id (P : PrelogPrism p α) : (Hom.id P).IsStrict :=
  (isStrict_congr (w := rfl) (Hom.id P) (by rw [id_ringHom]; rfl) (id_monoidHom P)).mpr
    (.of_bijective Function.bijective_id _)

/-- **Cancellation of strict maps** (`proofs.md`, 2.4 (b)). -/
theorem IsStrict.comp_iff {f : Hom P Q} (hf : f.IsStrict) (g : Hom Q R) : (g.comp f).IsStrict ↔ g.IsStrict := by
  have w : γ.comp (g.monoidHom.comp f.monoidHom) = ((g.ringHom : B →* C).comp (f.ringHom : A →* B)).comp α := by
    rw [← MonoidHom.comp_assoc, g.comp_monoidHom_eq, MonoidHom.comp_assoc, f.comp_monoidHom_eq, MonoidHom.comp_assoc]
  rw [isStrict_congr (w := w) (g.comp f) (by rw [comp_ringHom]; rfl) (comp_monoidHom g f)]
  exact TauCeti.IsStrict.comp_iff hf w

theorem IsStrict.comp {g : Hom Q R} {f : Hom P Q} (hg : g.IsStrict) (hf : f.IsStrict) : (g.comp f).IsStrict :=
  (hf.comp_iff g).mpr hg

/-- The map to the associated log ring is strict. -/
theorem isStrict_toLogify (P : PrelogPrism p α) : P.toLogify.IsStrict := 
  (isStrict_congr P.toLogify (by rw [P.toLogify_ringHom]; rfl) P.toLogify_monoidHom).mpr (TauCeti.IsStrict.of α)

/-- The map to a pushforward is strict. -/
theorem isStrict_toPushforward (P : PrelogPrism p α) {Q : Prism p B} (f : Prism.Hom P.toPrism Q) :
    (P.toPushforward f).IsStrict := TauCeti.IsStrict.baseChange _ α

/-- If all elements of the source monoid map to units, then a map is strict if and only if the same holds for the target. -/
theorem isStrict_iff_forall_isUnit (f : Hom P Q) (hα : ∀ m, IsUnit (α m)) : f.IsStrict ↔ ∀ n, IsUnit (β n) :=
  TauCeti.isStrict_iff_forall_isUnit hα

end Hom

end PrelogPrism

namespace PrelogPrismCat

open Logification

variable {X Y Z : PrelogPrismCat.{u} p}

variable (p) in
/-- Strict maps, as a property of morphisms. -/
def strict : MorphismProperty (PrelogPrismCat.{u} p) := fun _ _ f ↦ PrelogPrism.Hom.IsStrict f

instance : (strict.{u} p).IsMultiplicative where
  id_mem X := PrelogPrism.Hom.isStrict_id X.prelogPrism
  comp_mem _ _ hf hg := PrelogPrism.Hom.IsStrict.comp hg hf

/-- If `f` is strict, then `f ≫ g` is strict if and only if `g` is. -/
theorem strict_comp_iff {f : X ⟶ Y} (hf : strict p f) (g : Y ⟶ Z) : strict p (f ≫ g) ↔ strict p g :=
  PrelogPrism.Hom.IsStrict.comp_iff hf g

theorem strict_toLogify (X : PrelogPrismCat.{u} p) : strict p (toLogify X) :=
  PrelogPrism.Hom.isStrict_toLogify X.prelogPrism

/-- Isomorphisms are strict. -/
theorem strict_of_isIso (f : X ⟶ Y) [IsIso f] : strict p f :=
  bijective_map_of_bijective (α := (ringHom f : X.carrier →* Y.carrier).comp X.str) ((isIso_iff_bijective f).mp ‹_›).2
    (str_comp_monoidHom f)

/-- Between log rings, a map that is the identity on the ring, or more generally bijective on it, is strict if and only if it
is an isomorphism (`proofs.md`, 2.4 (a)). -/
theorem strict_iff_isIso (hX : IsLogRing X.str) (hY : IsLogRing Y.str) (f : X ⟶ Y)
    (hf : Function.Bijective (ringHom f)) : strict p f ↔ IsIso f := by
  refine ⟨fun h ↦ (isIso_iff_bijective f).mpr ⟨hf, ?_⟩, fun _ ↦ strict_of_isIso f⟩
  exact (isStrict_id_iff_bijective (α := (ringHom f : X.carrier →* Y.carrier).comp X.str) (hX.comp_of_bijective hf) hY
    (monoidHom f) (str_comp_monoidHom f)).mp h

/-- **A map is strict if and only if its logification is** (`proofs.md`, 2.4 (c)). -/
theorem strict_logification_iff (f : X ⟶ Y) : strict p (logification.map f).hom ↔ strict p f := by
  have h : toLogify X ≫ (logification.map f).hom = f ≫ toLogify Y := toLogify_liftLogify _ _
  refine (strict_comp_iff (strict_toLogify X) (logification.map f).hom).symm.trans ?_
  refine (iff_of_eq (congrArg (fun k ↦ strict p k) h)).trans ?_
  have w : (Logification.toRing Y.str).comp ((Logification.of Y.str).comp (monoidHom f)) =
      (ringHom f : X.carrier →* Y.carrier).comp X.str := by
    rw [← MonoidHom.comp_assoc, Logification.toRing_comp_of, str_comp_monoidHom]
  refine (PrelogPrism.Hom.isStrict_congr (w := w) (f ≫ toLogify Y) ?_ ?_).trans ?_
  · refine congrArg (MonoidHom.ofClass ·) ((comp_ringHom f (toLogify Y)).trans ?_)
    exact (congrArg (RingHom.comp · (ringHom f)) Y.prelogPrism.toLogify_ringHom).trans (RingHom.id_comp _)
  · refine (comp_monoidHom f (toLogify Y)).trans ?_
    exact congrArg (MonoidHom.comp · (monoidHom f)) Y.prelogPrism.toLogify_monoidHom
  · exact TauCeti.IsStrict.comp_iff_right (TauCeti.IsStrict.of Y.str) w

/-- **Maps between trivial log structures are strict** (`proofs.md`, 2.4 (d)). -/
theorem strict_triv {X Y : PrismCat.{u} p} (f : X ⟶ Y) : strict p (triv.map f).hom :=
  (PrelogPrism.Hom.isStrict_iff_forall_isUnit (triv.map f).hom fun u : X.carrierˣ ↦ u.isUnit).mpr
    fun u : Y.carrierˣ ↦ u.isUnit

end PrelogPrismCat

end TauCeti
