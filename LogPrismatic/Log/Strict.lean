/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.Logification

/-!
# Strict maps of prelog rings

A map of prelog rings from `α : M →* A` to `β : N →* B` is *strict* if the log structure of the target is the one induced by
the source: the map from the associated log ring of `M → B` to the one of `β` is an isomorphism. This is the part of
`proofs.md`, 2.4, that does not mention prisms.

## Main definitions

* `TauCeti.IsStrict f h w`: the map given by `f : A →* B` and `h : M →* N` is strict.

## Main results

* `TauCeti.IsStrict.comp_iff`: if `F` is strict, then `G ∘ F` is strict if and only if `G` is.
* `TauCeti.IsStrict.of`: the map to the associated log ring is strict.
* `TauCeti.IsStrict.prod_units`: changing the generators of a chart by units gives a strict map.
* `TauCeti.IsStrict.map_iff`: a map is strict if and only if the map of associated log rings is.
* `TauCeti.IsStrict.of_section`: a surjection of prelog rings over the same ring is strict if it has a section, up to elements that map to `1`.
* `TauCeti.isStrict_id_iff_bijective`: for log rings over the same ring, strict maps are isomorphisms.

## Tau Ceti

Strict maps are used in the roadmap BreuilKisinModules, Layer 4. This file does not mention prisms.
-/

@[expose] public section

namespace TauCeti

open Logification

variable {A B C M N L : Type*} [CommRing A] [CommRing B] [CommRing C] [CommMonoid M] [CommMonoid N] [CommMonoid L]
  {α : M →* A} {β : N →* B} {γ : L →* C}

/-- A map of prelog rings is **strict** if it induces an isomorphism from the associated log ring of the source, taken over
the ring of the target, to the associated log ring of the target. -/
def IsStrict (f : A →* B) (h : M →* N) (w : β.comp h = f.comp α) : Prop :=
  Function.Bijective (map (α := f.comp α) (β := β) (.id B) h w)

namespace IsStrict

theorem baseChange (f : A →* B) (α : M →* A) : IsStrict (α := α) (β := f.comp α) f (.id M) rfl := by
  have h : map (α := f.comp α) (β := f.comp α) (.id B) (.id M) rfl = .id _ := map_id _
  rw [IsStrict, h]
  exact Function.bijective_id

/-- A strict map stays strict if both sides are taken over another ring. -/
theorem map_ring {β : N →* A} {h : M →* N} {w : β.comp h = (MonoidHom.id A).comp α}
    (H : Function.Bijective (map (.id A) h w)) (g : A →* C) (w' : (g.comp β).comp h = (MonoidHom.id C).comp (g.comp α)) :
    Function.Bijective (map (.id C) h w') := by
  -- The square of `M → N → (N over A)^a` and `M → (M over A)^a → (N over A)^a`, over `C`.
  have wα : (g.comp (toRing α)).comp (of α) = (MonoidHom.id C).comp (g.comp α) := by
    rw [MonoidHom.comp_assoc, toRing_comp_of]; rfl
  have wβ : (g.comp (toRing β)).comp (of β) = (MonoidHom.id C).comp (g.comp β) := by
    rw [MonoidHom.comp_assoc, toRing_comp_of]; rfl
  have w2 : (g.comp (toRing β)).comp (map (.id A) h w) = (MonoidHom.id C).comp (g.comp (toRing α)) := by
    rw [MonoidHom.comp_assoc, toRing_comp_map]; rfl
  have h1 := bijective_map_of α g
  have h2 := bijective_map_of β g
  have h3 := bijective_map_of_bijective H w2
  have h4 : (map (.id C) (of β) wβ).comp (map (.id C) h w') =
      (map (.id C) (map (.id A) h w) w2).comp (map (.id C) (of α) wα) := by
    have w3 : (g.comp (toRing β)).comp ((of β).comp h) = (MonoidHom.id C).comp (g.comp α) := by
      rw [← MonoidHom.comp_assoc, wβ, MonoidHom.comp_assoc, w']; rfl
    rw [map_id_comp_map_id _ _ _ _ w3, map_id_comp_map_id _ _ _ _ (by rw [map_comp_of, w3])]
    simp only [map_comp_of]
  refine (Function.Bijective.of_comp_iff' h2 _).mp ?_
  have h5 := h3.comp h1
  rwa [← MonoidHom.coe_comp, ← h4, MonoidHom.coe_comp] at h5

/-- **Cancellation of strict maps** (`proofs.md`, 2.4 (b)). -/
theorem comp_iff {f : A →* B} {h : M →* N} {w : β.comp h = f.comp α} (H : IsStrict f h w) {g : B →* C} {k : N →* L}
    {w' : γ.comp k = g.comp β} (w'' : γ.comp (k.comp h) = (g.comp f).comp α) :
    IsStrict (g.comp f) (k.comp h) w'' ↔ IsStrict g k w' := by
  have w1 : (g.comp β).comp h = (MonoidHom.id C).comp ((g.comp f).comp α) := by
    rw [MonoidHom.comp_assoc, w]; rfl
  have h1 : Function.Bijective (map (.id C) h w1) := map_ring H g w1
  have h2 : map (α := (g.comp f).comp α) (β := γ) (.id C) (k.comp h) w'' =
      (map (α := g.comp β) (.id C) k w').comp (map (.id C) h w1) := (map_id_comp_map_id ..).symm
  rw [IsStrict, h2, MonoidHom.coe_comp]
  exact Function.Bijective.of_comp_iff _ h1

theorem comp {f : A →* B} {h : M →* N} {w : β.comp h = f.comp α} {g : B →* C} {k : N →* L} {w' : γ.comp k = g.comp β}
    (G : IsStrict g k w') (H : IsStrict f h w) (w'' : γ.comp (k.comp h) = (g.comp f).comp α) :
    IsStrict (g.comp f) (k.comp h) w'' := (H.comp_iff w'').mpr G

/-- A map over the identity of the ring that is an isomorphism of monoids is strict. -/
theorem of_bijective {β : N →* A} {h : M →* N} (hh : Function.Bijective h) (w : β.comp h = (MonoidHom.id A).comp α) :
    IsStrict (.id A) h w := bijective_map_of_bijective (α := (MonoidHom.id A).comp α) hh w

/-- The map from a prelog ring to its associated log ring is strict. -/
theorem of (α : M →* A) : IsStrict (.id A) (Logification.of α) (toRing_comp_of (α := α)) := bijective_map_of α (.id A)

/-- Adding units to the monoid gives a strict map. -/
theorem inl (α : M →* A) (v : N →* Aˣ) (w : (α.coprod ((Units.coeHom A).comp v)).comp (.inl M N) = (MonoidHom.id A).comp α) :
    IsStrict (.id A) (.inl M N) w := bijective_map_inl α v

/-- If `G` is strict, then `G ∘ F` is strict if and only if `F` is, when `G` is a map over the identity of the ring. -/
theorem comp_iff_right {f : A →* B} {h : M →* N} {w : β.comp h = f.comp α} {γ : L →* B} {k : N →* L}
    {w' : γ.comp k = (MonoidHom.id B).comp β} (G : IsStrict (.id B) k w') (w'' : γ.comp (k.comp h) = f.comp α) :
    IsStrict f (k.comp h) w'' ↔ IsStrict f h w := by
  have h3 : map (α := f.comp α) (β := γ) (.id B) (k.comp h) w'' =
      (map (α := β) (.id B) k w').comp (map (α := f.comp α) (.id B) h w) := (map_id_comp_map_id ..).symm
  rw [IsStrict, h3, MonoidHom.coe_comp]
  exact Function.Bijective.of_comp_iff' G _

/-- A map of prelog rings is strict if and only if the map of associated log rings is (`proofs.md`, 2.4 (c)). -/
theorem map_iff (f : A →* B) (h : M →* N) (w : β.comp h = f.comp α) :
    IsStrict f (map f h w) (toRing_comp_map f h w) ↔ IsStrict f h w := by
  have w1 : (toRing β).comp ((Logification.of β).comp h) = f.comp α := by
    rw [← MonoidHom.comp_assoc, toRing_comp_of, w]
  have h1 : IsStrict f ((Logification.of β).comp h) w1 ↔ IsStrict f h w := (IsStrict.of β).comp_iff_right w1
  have h2 : IsStrict f ((map f h w).comp (Logification.of α)) (by rw [map_comp_of, w1]) ↔
      IsStrict f (map f h w) (toRing_comp_map f h w) := (IsStrict.of α).comp_iff (g := f) _
  rw [← h1, ← h2]
  simp only [map_comp_of]

/-- **Changing the generators of a chart by units**: if `α m = β m * v (χ m)` with a homomorphism `χ : M →* V` and
`v : V →* Aˣ`, then `m ↦ (m, χ m)` is a strict map from `α` to the chart `(m, x) ↦ β m * v x` on `M × V`. -/
theorem prod_units {β : M →* A} (χ : M →* N) (v : N →* Aˣ)
    (w : (β.coprod ((Units.coeHom A).comp v)).comp ((MonoidHom.id M).prod χ) = (MonoidHom.id A).comp α) :
    IsStrict (.id A) ((MonoidHom.id M).prod χ) w := by
  -- First pass from `N` to the group `Aˣ`.
  let g : M × N →* M × Aˣ := (MonoidHom.id M).prodMap v
  have wg : (β.coprod (Units.coeHom A)).comp g = (MonoidHom.id A).comp (β.coprod ((Units.coeHom A).comp v)) :=
    MonoidHom.ext fun _ ↦ rfl
  have hg : IsStrict (.id A) g wg := by
    refine ((IsStrict.inl β v (MonoidHom.ext fun m ↦ by simp)).comp_iff (g := .id A) (k := g) (w' := wg)
      (MonoidHom.ext fun m ↦ by simp [g])).mp ?_
    have h1 : g.comp (.inl M N) = .inl M Aˣ := MonoidHom.ext fun m ↦ by simp [g]
    simp only [h1]
    exact IsStrict.inl β (.id Aˣ) (MonoidHom.ext fun m ↦ by simp)
  -- Over `Aˣ` the map is the inclusion of `M`, followed by the automorphism `(m, u) ↦ (m, v (χ m) * u)`.
  let e : M × Aˣ →* M × Aˣ := (MonoidHom.fst M Aˣ).prod ((v.comp χ).coprod (.id Aˣ))
  have he : Function.Bijective e := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ (x.1, (v (χ x.1))⁻¹ * x.2), fun x ↦ ?_, fun x ↦ ?_⟩ <;>
      simp [e]
  have we : (β.coprod (Units.coeHom A)).comp e = (MonoidHom.id A).comp (α.coprod (Units.coeHom A)) := by
    refine MonoidHom.ext fun ⟨m, u⟩ ↦ ?_
    have h1 : β m * v (χ m) = α m := DFunLike.congr_fun w m
    simp [e, ← h1, mul_assoc]
  have h2 : e.comp (.inl M Aˣ) = g.comp ((MonoidHom.id M).prod χ) := MonoidHom.ext fun m ↦ by simp [e, g]
  refine (hg.comp_iff_right (f := .id A) (w := w) (MonoidHom.ext fun m ↦ ?_)).mp ?_
  · exact (DFunLike.congr_fun wg _).trans (DFunLike.congr_fun w m)
  · simp only [← h2]
    exact IsStrict.comp (.of_bijective he we) (IsStrict.inl α (.id Aˣ) (MonoidHom.ext fun m ↦ by simp)) _

end IsStrict

/-- A surjection of prelog rings over the same ring is strict if it has a section, up to elements that map to `1`. -/
theorem IsStrict.of_section {P Q : Type*} [CommMonoid P] [CommMonoid Q] {α : P →* A} {θ : Q →* A} {f : P →* Q} (s : Q →* P)
    (w : θ.comp f = (MonoidHom.id A).comp α) (hs : ∀ y, f (s y) = y) (h : ∀ x, ∃ r, x = s (f x) * r ∧ f r = 1) : IsStrict (.id A) f w := by
  have w' : ((MonoidHom.id A).comp α).comp s = (MonoidHom.id A).comp θ := MonoidHom.ext fun y ↦
    (DFunLike.congr_fun w (s y)).symm.trans (congrArg θ (hs y))
  refine Function.bijective_iff_has_inverse.mpr ⟨Logification.map (.id A) s w', fun x ↦ ?_, fun y ↦ ?_⟩
  · refine DFunLike.congr_fun (f := (Logification.map (.id A) s w').comp (Logification.map (.id A) f w)) (g := .id _)
      (Logification.hom_ext (MonoidHom.ext fun x ↦ ?_) (MonoidHom.ext fun v ↦ ?_)) x
    · refine (congrArg _ (Logification.map_of ..)).trans ((Logification.map_of ..).trans ?_)
      obtain ⟨r, h1, h2⟩ := h x
      have h3 : Logification.toRing ((MonoidHom.id A).comp α) (Logification.of _ r) = 1 :=
        (Logification.toRing_of r).trans ((DFunLike.congr_fun w r).symm.trans ((congrArg θ h2).trans (map_one θ)))
      have h4 : Logification.of ((MonoidHom.id A).comp α) r = 1 :=
        (Logification.isLogRing_toRing _).eq_of_apply_eq (h3.trans (map_one _).symm) (h3 ▸ isUnit_one)
      exact ((congrArg (Logification.of ((MonoidHom.id A).comp α)) h1).trans ((map_mul _ _ _).trans ((congrArg (_ * ·) h4).trans (mul_one _)))).symm
    · exact (congrArg _ (Logification.map_unit ..)).trans (Logification.map_unit ..)
  · refine DFunLike.congr_fun (f := (Logification.map (.id A) f w).comp (Logification.map (.id A) s w')) (g := .id _)
      (Logification.hom_ext (MonoidHom.ext fun x ↦ ?_) (MonoidHom.ext fun v ↦ ?_)) y
    · exact (congrArg _ (Logification.map_of ..)).trans ((Logification.map_of ..).trans (congrArg _ (hs x)))
    · exact (congrArg _ (Logification.map_unit ..)).trans (Logification.map_unit ..)

/-- Between log rings over the same ring, the strict maps are the isomorphisms. -/
theorem isStrict_id_iff_bijective {β : N →* A} (hα : IsLogRing α) (hβ : IsLogRing β) (h : M →* N)
    (w : β.comp h = (MonoidHom.id A).comp α) : IsStrict (.id A) h w ↔ Function.Bijective h := by
  refine ⟨fun H ↦ ?_, fun H ↦ .of_bijective H w⟩
  have h1 : Function.Bijective ((map (α := (MonoidHom.id A).comp α) (.id A) h w).comp (of ((MonoidHom.id A).comp α))) := by
    rw [MonoidHom.coe_comp]
    exact Function.Bijective.comp H (bijective_of (α := (MonoidHom.id A).comp α) hα)
  rw [map_comp_of, MonoidHom.coe_comp] at h1
  exact (Function.Bijective.of_comp_iff' (bijective_of hβ) _).mp h1

/-- The units are all of the associated log ring if and only if `α` takes values in the units. -/
theorem Logification.bijective_unit_iff : Function.Bijective (unit α) ↔ ∀ m, IsUnit (α m) := by
  refine ⟨fun h m ↦ ?_, fun h ↦ ⟨fun u v huv ↦ ?_, fun x ↦ ?_⟩⟩
  · obtain ⟨u, hu⟩ := h.2 (of α m)
    rw [← toRing_of, ← hu, toRing_unit]
    exact u.isUnit
  · exact Units.ext (by simpa using congrArg (toRing α) huv)
  · obtain ⟨m, u, rfl⟩ := exists_eq x
    exact ⟨unitPartHom α ⟨m, mem_unitPart.mpr (h m)⟩ * u, by rw [map_mul, ← of_eq_unit]⟩

/-- If the source has no elements besides units, then a map is strict if and only if the target has none (`proofs.md`,
2.4 (d)). -/
theorem isStrict_iff_forall_isUnit {f : A →* B} {h : M →* N} {w : β.comp h = f.comp α} (hα : ∀ m, IsUnit (α m)) :
    IsStrict f h w ↔ ∀ n, IsUnit (β n) := by
  have h1 : Function.Bijective (unit (f.comp α)) := bijective_unit_iff.mpr fun m ↦ (hα m).map f
  have h2 : (map (α := f.comp α) (.id B) h w).comp (unit (f.comp α)) = unit β :=
    MonoidHom.ext fun u ↦ (map_unit ..).trans (congrArg _ (Units.ext rfl))
  rw [← bijective_unit_iff, ← h2, MonoidHom.coe_comp]
  exact (Function.Bijective.of_comp_iff _ h1).symm

end TauCeti
