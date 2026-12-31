/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.LogRing
public import TauCeti.Algebra.Group.Logification

/-!
# The associated log ring

The log ring of a prelog ring `α : M →* A` is the pushout of `M ← α ⁻¹ (Aˣ) → Aˣ`. It is the universal log ring with a
map from `α`. This is `proofs.md`, 1.2, 1.4 and 1.7.

The construction is `MonoidHom.Logification` in Tau Ceti. This file gives short names to it and its maps, and adds the universal
property among log rings, functoriality, and the changes of `A` and of `M` that do not change the result.

## Main definitions

* `TauCeti.Logification α`: Tau Ceti's monoid of the associated log ring, with the maps `Logification.of` from `M` and
  `Logification.unit` from `Aˣ`, and the structure map `Logification.toRing`.
* `TauCeti.Logification.desc`: the universal property as a pushout.
* `TauCeti.Logification.lift`: the universal property among log rings, over a map of rings.
* `TauCeti.Logification.map`: functoriality.

## Main results

* `TauCeti.Logification.isLogRing_toRing`: it is a log ring.
* `TauCeti.Logification.bijective_of`: nothing changes for a log ring.
* `TauCeti.Logification.isCancelMul`: it is integral if `M` is.
* `TauCeti.Logification.bijective_map_of`: the log ring over `B` may be computed from `M` or from its log ring over `A`.
* `TauCeti.Logification.bijective_map_inl`: units can be added to `M`.

## Tau Ceti

Roadmap CrystallineCohomology, CR.5:log-algebra.1. This file does not mention prisms. The construction itself is there already.
-/

public section

namespace TauCeti

variable {A B C M N L : Type*} [CommRing A] [CommRing B] [CommRing C] [CommMonoid M] [CommMonoid N] [CommMonoid L]

theorem _root_.MonoidHom.bijective_of_comp_eq_id {f : M →* N} {g : N →* M} (h : g.comp f = .id M) (h' : f.comp g = .id N) :
    Function.Bijective f :=
  Function.bijective_iff_has_inverse.mpr ⟨g, DFunLike.congr_fun h, DFunLike.congr_fun h'⟩

/-- The elements of `M` whose image is a unit. -/
def unitPart (α : M →* A) : Submonoid M := (IsUnit.submonoid A).comap α

theorem mem_unitPart {α : M →* A} {m : M} : m ∈ unitPart α ↔ IsUnit (α m) := .rfl

/-- The map `α ⁻¹ (Aˣ) → Aˣ`. -/
noncomputable def unitPartHom (α : M →* A) : unitPart α →* Aˣ :=
  Units.liftRight (α.comp (unitPart α).subtype) (fun s ↦ s.2.unit) fun _ ↦ rfl

@[simp]
theorem coe_unitPartHom (α : M →* A) (s : unitPart α) : (unitPartHom α s : A) = α s := (rfl)

/-- The monoid of the **associated log ring** of a prelog ring `α : M →* A`. -/
abbrev Logification (α : M →* A) : Type _ := α.Logification

namespace Logification

section Basic

variable (α : M →* A)

/-- The map from `M` to the associated log ring. -/
abbrev of : M →* Logification α := α.toLogification

/-- The map from `Aˣ` to the associated log ring. -/
abbrev unit : Aˣ →* Logification α := α.unitsToLogification

/-- The structure map of the associated log ring. -/
abbrev toRing : Logification α →* A := α.logificationHom

variable {α}

/-- Every element of the associated log ring is `m * u`, with `m` from `M` and `u` from `Aˣ`. -/
theorem exists_eq (x : Logification α) : ∃ m u, x = of α m * unit α u := by
  induction x using MonoidHom.Logification.induction_on with
  | h m u => exact ⟨m, u, rfl⟩

theorem of_mul_unit_eq_iff {m n : M} {u v : Aˣ} : of α m * unit α u = of α n * unit α v ↔
    ∃ s t : unitPart α, m * s = n * t ∧ u * unitPartHom α t = v * unitPartHom α s := by
  refine (α.toLogification_mul_unitsToLogification_eq_iff).trans ⟨?_, ?_⟩
  · rintro ⟨s, t, hs, ht, h, h'⟩
    refine ⟨⟨s, hs⟩, ⟨t, ht⟩, by simpa only [mul_comm] using h, Units.ext ?_⟩
    simpa only [Units.val_mul, coe_unitPartHom, mul_comm] using h'
  · rintro ⟨s, t, h, h'⟩
    refine ⟨s, t, s.2, t.2, by simpa only [mul_comm] using h, ?_⟩
    simpa only [Units.val_mul, coe_unitPartHom, mul_comm] using congrArg Units.val h'

theorem of_eq_unit (s : unitPart α) : of α s = unit α (unitPartHom α s) :=
  α.toLogification_eq_unitsToLogification (coe_unitPartHom α s).symm

theorem hom_ext {f g : Logification α →* N} (h : f.comp (of α) = g.comp (of α))
    (h' : f.comp (unit α) = g.comp (unit α)) : f = g := MonoidHom.Logification.hom_ext h h'

/-- **The associated log ring is a pushout** of `M ← α ⁻¹ (Aˣ) → Aˣ`. -/
noncomputable def desc (g : M →* N) (j : Aˣ →* N) (h : ∀ s : unitPart α, g s = j (unitPartHom α s)) :
    Logification α →* N :=
  α.logificationLift g j fun m u hu ↦
    (h ⟨m, mem_unitPart.mpr (hu ▸ u.isUnit)⟩).trans (congrArg j (Units.ext ((coe_unitPartHom α _).trans hu)))

@[simp]
theorem desc_of (g : M →* N) (j : Aˣ →* N) (h) (m : M) : desc (α := α) g j h (of α m) = g m :=
  MonoidHom.logificationLift_toLogification ..

@[simp]
theorem desc_unit (g : M →* N) (j : Aˣ →* N) (h) (u : Aˣ) : desc (α := α) g j h (unit α u) = j u :=
  MonoidHom.logificationLift_unitsToLogification ..

theorem toRing_of (m : M) : toRing α (of α m) = α m := α.logificationHom_toLogification m
theorem toRing_unit (u : Aˣ) : toRing α (unit α u) = u := α.logificationHom_unitsToLogification u
theorem toRing_comp_of : (toRing α).comp (of α) = α := α.logificationHom_comp_toLogification
theorem toRing_comp_unit : (toRing α).comp (unit α) = Units.coeHom A := MonoidHom.ext toRing_unit

variable (α) in
/-- The associated log ring is a log ring. -/
theorem isLogRing_toRing : IsLogRing (toRing α) :=
  ⟨isUnit_of_map_unit (toRing α) _, α.unitsMap_logificationHom_bijective⟩

/-- If `M` is integral, so is the associated log ring. -/
theorem isCancelMul [IsCancelMul M] : IsCancelMul (Logification α) := by
  have h : IsRightCancelMul (Logification α) := ⟨fun z x y h ↦ by
    obtain ⟨k, w, rfl⟩ := exists_eq z
    obtain ⟨m, u, rfl⟩ := exists_eq x
    obtain ⟨n, v, rfl⟩ := exists_eq y
    change _ * _ = _ * _ at h
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul, mul_mul_mul_comm, ← map_mul, ← map_mul] at h
    obtain ⟨s, t, h1, h2⟩ := of_mul_unit_eq_iff.mp h
    refine of_mul_unit_eq_iff.mpr ⟨s, t, ?_, ?_⟩
    · rwa [mul_right_comm, mul_right_comm n, mul_left_inj] at h1
    · rwa [mul_right_comm, mul_right_comm v, mul_left_inj] at h2⟩
  exact { mul_left_cancel := fun a b c hbc ↦ h.mul_right_cancel a (by simpa only [mul_comm] using hbc),
          mul_right_cancel := h.mul_right_cancel }

end Basic

section Lift

variable {α : M →* A} {β : N →* B}

/-- Two homomorphisms from the associated log ring to a log ring are equal if they agree on `M` and over `B`. -/
theorem hom_ext_of_isLogRing (hβ : IsLogRing β) {f : A →* B} {g g' : Logification α →* N}
    (hg : β.comp g = f.comp (toRing α)) (hg' : β.comp g' = f.comp (toRing α)) (h : g.comp (of α) = g'.comp (of α)) :
    g = g' := by
  have h1 (u : Aˣ) : β (g (unit α u)) = f u := (DFunLike.congr_fun hg _).trans (congrArg f (toRing_unit u))
  have h2 (u : Aˣ) : β (g' (unit α u)) = f u := (DFunLike.congr_fun hg' _).trans (congrArg f (toRing_unit u))
  exact hom_ext h (hβ.hom_ext_of_isUnit (MonoidHom.ext fun u ↦ (h1 u).trans (h2 u).symm)
    fun u ↦ by rw [MonoidHom.comp_apply, h1]; exact u.isUnit.map f)

/-- **The universal property of the associated log ring** (`proofs.md`, 1.2 (c)): a map of prelog rings to a log ring
extends to the associated log ring. Only the multiplicative part of the map `f` of rings is used. -/
noncomputable def lift (hβ : IsLogRing β) (f : A →* B) (h : M →* N) (w : β.comp h = f.comp α) : Logification α →* N :=
  desc h (hβ.unitsHom.comp (Units.map f)) fun s ↦
    hβ.eq_unitsHom (DFunLike.congr_fun w (s : M))

variable (hβ : IsLogRing β) (f : A →* B) (h : M →* N) (w : β.comp h = f.comp α)

@[simp] theorem lift_of (m : M) : lift hβ f h w (of α m) = h m := desc_of ..
theorem lift_comp_of : (lift hβ f h w).comp (of α) = h := MonoidHom.ext (lift_of hβ f h w)

theorem comp_lift : β.comp (lift hβ f h w) = f.comp (toRing α) :=
  hom_ext (by rw [MonoidHom.comp_assoc, lift_comp_of, w, MonoidHom.comp_assoc, toRing_comp_of])
    (MonoidHom.ext fun u ↦ by simp [lift])

@[simp] theorem apply_lift (x : Logification α) : β (lift hβ f h w x) = f (toRing α x) :=
  DFunLike.congr_fun (comp_lift hβ f h w) x

theorem eq_lift {g : Logification α →* N} (hg : β.comp g = f.comp (toRing α)) (hg' : g.comp (of α) = h) :
    g = lift hβ f h w :=
  hom_ext_of_isLogRing hβ hg (comp_lift hβ f h w) (hg'.trans (lift_comp_of hβ f h w).symm)

/-- If `α` is a log ring, it agrees with its associated log ring. -/
theorem bijective_of (hα : IsLogRing α) : Function.Bijective (of α) := by
  let g := lift hα (.id A) (.id M) rfl
  have h1 : g.comp (of α) = .id M := lift_comp_of ..
  have h2 : (of α).comp g = .id _ := hom_ext_of_isLogRing (isLogRing_toRing α) (f := .id A)
    (by rw [← MonoidHom.comp_assoc, toRing_comp_of, comp_lift]) rfl (by rw [MonoidHom.comp_assoc, h1]; rfl)
  exact MonoidHom.bijective_of_comp_eq_id h1 h2

end Lift

section Map

variable {α : M →* A} {β : N →* B} {γ : L →* C}

/-- The map of associated log rings given by a map of prelog rings. -/
noncomputable def map (f : A →* B) (h : M →* N) (w : β.comp h = f.comp α) : Logification α →* Logification β :=
  lift (isLogRing_toRing β) f ((of β).comp h) (by rw [← MonoidHom.comp_assoc, toRing_comp_of, w])

@[simp]
theorem map_of (f : A →* B) (h : M →* N) (w : β.comp h = f.comp α) (m : M) : map f h w (of α m) = of β (h m) :=
  lift_of ..

theorem map_comp_of (f : A →* B) (h : M →* N) (w : β.comp h = f.comp α) :
    (map f h w).comp (of α) = (of β).comp h := lift_comp_of ..

theorem toRing_comp_map (f : A →* B) (h : M →* N) (w : β.comp h = f.comp α) :
    (toRing β).comp (map f h w) = f.comp (toRing α) := comp_lift ..

@[simp]
theorem toRing_map (f : A →* B) (h : M →* N) (w : β.comp h = f.comp α) (x : Logification α) :
    toRing β (map f h w x) = f (toRing α x) := apply_lift ..

@[simp]
theorem map_unit (f : A →* B) (h : M →* N) (w : β.comp h = f.comp α) (u : Aˣ) :
    map f h w (unit α u) = unit β (Units.map f u) :=
  (isLogRing_toRing β).eq_of_apply_eq (by simp) (by simpa using u.isUnit.map f)

theorem eq_map {f : A →* B} {h : M →* N} (w : β.comp h = f.comp α) {g : Logification α →* Logification β}
    (hg : (toRing β).comp g = f.comp (toRing α)) (hg' : g.comp (of α) = (of β).comp h) : g = map f h w :=
  eq_lift _ _ _ _ hg hg'

theorem map_id (w : α.comp (MonoidHom.id M) = (MonoidHom.id A).comp α) :
    map (.id A) (.id M) w = .id (Logification α) :=
  (eq_map w (MonoidHom.ext fun _ ↦ rfl) (MonoidHom.ext fun _ ↦ rfl)).symm

theorem map_comp_map (g : B →* C) (k : N →* L) (w' : γ.comp k = g.comp β) (f : A →* B) (h : M →* N)
    (w : β.comp h = f.comp α) : (map g k w').comp (map f h w) =
      map (g.comp f) (k.comp h) (by rw [← MonoidHom.comp_assoc, w', MonoidHom.comp_assoc, w, MonoidHom.comp_assoc]) :=
  eq_map _ (by rw [← MonoidHom.comp_assoc, toRing_comp_map, MonoidHom.comp_assoc, toRing_comp_map, MonoidHom.comp_assoc])
    (by rw [MonoidHom.comp_assoc, map_comp_of, ← MonoidHom.comp_assoc, map_comp_of, MonoidHom.comp_assoc])

/-- The case of `TauCeti.Logification.map_comp_map` where the ring does not change. -/
theorem map_id_comp_map_id {β : N →* A} {γ : L →* A} (k : N →* L) (w' : γ.comp k = (MonoidHom.id A).comp β) (h : M →* N)
    (w : β.comp h = (MonoidHom.id A).comp α) (w'' : γ.comp (k.comp h) = (MonoidHom.id A).comp α) :
    (map (.id A) k w').comp (map (.id A) h w) = map (.id A) (k.comp h) w'' :=
  eq_map w'' (by rw [← MonoidHom.comp_assoc, toRing_comp_map, MonoidHom.comp_assoc, toRing_comp_map]; rfl)
    (by rw [MonoidHom.comp_assoc, map_comp_of, ← MonoidHom.comp_assoc, map_comp_of, MonoidHom.comp_assoc])

theorem bijective_map_mulEquiv {β : N →* A} (e : M ≃* N) (w : β.comp e.toMonoidHom = (MonoidHom.id A).comp α) :
    Function.Bijective (map (.id A) e.toMonoidHom w) := by
  have w' : α.comp e.symm.toMonoidHom = (MonoidHom.id A).comp β := MonoidHom.ext fun n ↦
    (DFunLike.congr_fun w (e.symm n)).symm.trans (congrArg β (e.apply_symm_apply n))
  refine MonoidHom.bijective_of_comp_eq_id (g := map (.id A) e.symm.toMonoidHom w') ?_ ?_
  · refine hom_ext_of_isLogRing (isLogRing_toRing _) (f := .id A) ?_ rfl (MonoidHom.ext fun m ↦ ?_)
    · rw [← MonoidHom.comp_assoc, toRing_comp_map, MonoidHom.comp_assoc, toRing_comp_map]; rfl
    · simp
  · refine hom_ext_of_isLogRing (isLogRing_toRing _) (f := .id A) ?_ rfl (MonoidHom.ext fun m ↦ ?_)
    · rw [← MonoidHom.comp_assoc, toRing_comp_map, MonoidHom.comp_assoc, toRing_comp_map]; rfl
    · simp

theorem bijective_map_of_bijective {β : N →* A} {h : M →* N} (hh : Function.Bijective h)
    (w : β.comp h = (MonoidHom.id A).comp α) : Function.Bijective (map (.id A) h w) := by
  obtain ⟨e, rfl⟩ : ∃ e : M ≃* N, e.toMonoidHom = h := ⟨.ofBijective h hh, rfl⟩
  exact bijective_map_mulEquiv e w

/-- **Change of the ring** (`proofs.md`, 1.4): over `B`, the monoid `M` and its associated log ring over `A` have the same
associated log ring. -/
theorem bijective_map_of (α : M →* A) (f : A →* B) :
    Function.Bijective (map (α := f.comp α) (β := f.comp (toRing α)) (.id B) (of α)
      (by rw [MonoidHom.comp_assoc, toRing_comp_of]; rfl)) := by
  let g : Logification (f.comp (toRing α)) →* Logification (f.comp α) :=
    lift (isLogRing_toRing _) (.id B) (map f (.id M) rfl) (toRing_comp_map ..)
  refine MonoidHom.bijective_of_comp_eq_id (g := g) ?_ ?_
  · refine hom_ext_of_isLogRing (isLogRing_toRing _) (f := .id B) ?_ rfl (MonoidHom.ext fun m ↦ ?_)
    · rw [← MonoidHom.comp_assoc, comp_lift, MonoidHom.comp_assoc, toRing_comp_map]; rfl
    · simp [g]
  · refine hom_ext_of_isLogRing (isLogRing_toRing _) (f := .id B) ?_ rfl ?_
    · rw [← MonoidHom.comp_assoc, toRing_comp_map, MonoidHom.comp_assoc, comp_lift]; rfl
    · rw [MonoidHom.comp_assoc, lift_comp_of]
      refine hom_ext_of_isLogRing (isLogRing_toRing _) (f := f) ?_ ?_ (MonoidHom.ext fun m ↦ by simp)
      · rw [← MonoidHom.comp_assoc, toRing_comp_map, MonoidHom.comp_assoc, toRing_comp_map]; rfl
      · exact toRing_comp_of

/-- **Adding units** (`proofs.md`, 1.7): a chart `M` and the chart `M × V`, with a map from `V` to the units of `A`, have the
same associated log ring. -/
theorem bijective_map_inl (α : M →* A) (v : N →* Aˣ) :
    Function.Bijective (map (α := α) (β := α.coprod ((Units.coeHom A).comp v)) (.id A) (.inl M N)
      (by ext; simp)) := by
  let g : Logification (α.coprod ((Units.coeHom A).comp v)) →* Logification α :=
    lift (isLogRing_toRing _) (.id A) ((of α).coprod ((unit α).comp v)) (by ext x; simp)
  refine MonoidHom.bijective_of_comp_eq_id (g := g) ?_ ?_
  · refine hom_ext_of_isLogRing (isLogRing_toRing _) (f := .id A) ?_ rfl (MonoidHom.ext fun m ↦ ?_)
    · rw [← MonoidHom.comp_assoc, comp_lift, MonoidHom.comp_assoc, toRing_comp_map]; rfl
    · simp [g]
  · refine hom_ext_of_isLogRing (isLogRing_toRing _) (f := .id A) ?_ rfl ?_
    · rw [← MonoidHom.comp_assoc, toRing_comp_map, MonoidHom.comp_assoc, comp_lift]; rfl
    · rw [MonoidHom.comp_assoc, lift_comp_of]
      let β := α.coprod ((Units.coeHom A).comp v)
      refine MonoidHom.ext fun ⟨m, n⟩ ↦ ?_
      have h1 : of β (1, n) = unit β (v n) :=
        (isLogRing_toRing β).eq_of_apply_eq (by simp [β]) (by simp [β])
      have h2 : ((m, n) : M × N) = (m, 1) * (1, n) := by simp
      rw [h2, map_mul, map_mul]
      congr 1
      · simp
      · simpa using h1.symm

end Map

end Logification

end TauCeti
