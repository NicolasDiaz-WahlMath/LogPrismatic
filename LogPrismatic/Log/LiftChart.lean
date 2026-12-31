/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.Strict
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic.LinearCombination

/-!
# The monoid of all lifts of a chart

Let `I` be an ideal of `A` and `θ : P →* A ⧸ I` a chart of `A ⧸ I`. A prelog ring `α : M →* A` with a homomorphism `π : M →* P` is
the monoid of all lifts of the chart if `π` is a torsor under the group `1 + I`. These monoids are the log structures of the log
prisms over a chart. This file is about one ring, or a map of rings, and does not mention `δ`. It contains the parts of
`proofs.md`, 6.1 to 6.4 and 6.9, that concern only rings and monoids.

## Main definitions

* `TauCeti.IsLiftChart I α θ π`: the definition.
* `TauCeti.oneAddUnits I`: the group `1 + I`, as a subgroup of `Aˣ`.
* `TauCeti.IsLiftChart.unitHom`: the inclusion of `1 + I` into `M`.
* `TauCeti.IsLiftChart.BaseChange`: the base change of `M` along a map of rings.

## Main results

* `TauCeti.IsLiftChart.bijective_of_hom`: a map between two such monoids over the same ring is bijective.
* `TauCeti.IsLiftChart.existsUnique_desc`: a map out of `M` extends uniquely along any map `M → N` over a map of rings.
* `TauCeti.IsLiftChart.isStrict`: all maps are strict.
* `TauCeti.IsLiftChart.logification`: for cancellative `P`, the associated log ring of `M` is the monoid of all lifts of the
  associated log ring of `P`.

## Tau Ceti

There is no exact counterpart on the roadmaps. The nearest item is PrismaticCohomologyPartIV, §8.9.
-/

@[expose] public section

namespace TauCeti

open Logification

variable {A B C M N L P P' : Type*} [CommRing A] [CommRing B] [CommRing C] [CommMonoid M] [CommMonoid N] [CommMonoid L]
  [CommMonoid P] [CommMonoid P']

/-- **The monoid of all lifts of a chart** `θ : P →* A ⧸ I`: a prelog ring `α : M →* A` with `π : M →* P` that is a torsor under
`1 + I` (`proofs.md`, 6.1). -/
structure IsLiftChart (I : Ideal A) (α : M →* A) (θ : P →* A ⧸ I) (π : M →* P) : Prop where
  apply_eq (m : M) : θ (π m) = Ideal.Quotient.mk I (α m)
  surjective : Function.Surjective π
  /-- `α` identifies the kernel of `π` with `1 + I`. -/
  existsUnique_ker {a : A} : a - 1 ∈ I → ∃! k, π k = 1 ∧ α k = a
  /-- The kernel acts simply transitively on the fibres of `π`. -/
  existsUnique_mul {m m' : M} : π m = π m' → ∃! k, π k = 1 ∧ m' = k * m

/-- The group `1 + I`, as a subgroup of `Aˣ`. -/
def oneAddUnits (I : Ideal A) : Subgroup Aˣ := (Units.map (Ideal.Quotient.mk I : A →* A ⧸ I)).ker

theorem mem_oneAddUnits {I : Ideal A} {u : Aˣ} : u ∈ oneAddUnits I ↔ (u : A) - 1 ∈ I := by
  rw [oneAddUnits, MonoidHom.mem_ker, ← Ideal.Quotient.eq, Units.ext_iff]
  rfl

theorem mk_oneAddUnits {I : Ideal A} (u : oneAddUnits I) : Ideal.Quotient.mk I (u : Aˣ) = 1 :=
  (Ideal.Quotient.eq.mpr (mem_oneAddUnits.mp u.2)).trans (map_one _)

/-- The map `1 + I → 1 + J` given by a map of rings with `f I ⊆ J`. -/
def oneAddUnitsMap {I : Ideal A} {J : Ideal B} (f : A →+* B) (hf : I ≤ J.comap f) : oneAddUnits I →* oneAddUnits J :=
  ((Units.map (f : A →* B)).comp (oneAddUnits I).subtype).codRestrict _ fun u ↦ mem_oneAddUnits.mpr (by
    have h := hf (mem_oneAddUnits.mp u.2)
    rwa [Ideal.mem_comap, map_sub, map_one] at h)

@[simp]
theorem coe_oneAddUnitsMap {I : Ideal A} {J : Ideal B} (f : A →+* B) (hf : I ≤ J.comap f) (u : oneAddUnits I) :
    ((oneAddUnitsMap f hf u : Bˣ) : B) = f (u : Aˣ) := rfl

theorem isUnit_of_isUnit_mk {I : Ideal A} (hI : I ≤ Ring.jacobson A) {a : A} (h : IsUnit (Ideal.Quotient.mk I a)) :
    IsUnit a := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := I) (↑h.unit⁻¹ : A ⧸ I)
  have h1 : a * b - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul, hb, map_one]
    exact h.mul_val_inv
  exact isUnit_of_mul_isUnit_left (Ideal.isUnit_of_sub_one_mem_jacobson _ (hI h1))

namespace IsLiftChart

variable {I : Ideal A} {J : Ideal B} {K : Ideal C} {α : M →* A} {β : N →* B} {γ : L →* C} {θ : P →* A ⧸ I} {θ' : P →* B ⧸ J}
  {θ'' : P →* C ⧸ K} {π : M →* P} {ρ : N →* P} {τ : L →* P}

section Basic

variable (h : IsLiftChart I α θ π)
include h

theorem sub_one_mem {k : M} (hk : π k = 1) : α k - 1 ∈ I := by
  rw [← Ideal.Quotient.eq, ← h.apply_eq, hk, map_one, map_one]

/-- The inclusion of `1 + I` into `M`. -/
noncomputable def unitHom : oneAddUnits I →* M where
  toFun u := (h.existsUnique_ker (mem_oneAddUnits.mp u.2)).choose
  map_one' := ((h.existsUnique_ker (mem_oneAddUnits.mp (1 : oneAddUnits I).2)).choose_spec.2 1 ⟨map_one _, map_one _⟩).symm
  map_mul' u v := by
    obtain ⟨h1, h1'⟩ := (h.existsUnique_ker (mem_oneAddUnits.mp u.2)).choose_spec.1
    obtain ⟨h2, h2'⟩ := (h.existsUnique_ker (mem_oneAddUnits.mp v.2)).choose_spec.1
    exact ((h.existsUnique_ker (mem_oneAddUnits.mp (u * v).2)).choose_spec.2 _
      ⟨by rw [map_mul, h1, h2, one_mul], by rw [map_mul, h1', h2']; rfl⟩).symm

@[simp] theorem proj_unitHom (u : oneAddUnits I) : π (h.unitHom u) = 1 :=
  (h.existsUnique_ker (mem_oneAddUnits.mp u.2)).choose_spec.1.1

@[simp] theorem apply_unitHom (u : oneAddUnits I) : α (h.unitHom u) = (u : Aˣ) :=
  (h.existsUnique_ker (mem_oneAddUnits.mp u.2)).choose_spec.1.2

theorem isUnit_unitHom (u : oneAddUnits I) : IsUnit (h.unitHom u) := (Group.isUnit u).map h.unitHom

/-- An element of the kernel is determined by its image in `A`. -/
theorem eq_unitHom {k : M} (hk : π k = 1) {u : oneAddUnits I} (hu : α k = (u : Aˣ)) : k = h.unitHom u :=
  (h.existsUnique_ker (mem_oneAddUnits.mp u.2)).unique ⟨hk, hu⟩ ⟨h.proj_unitHom u, h.apply_unitHom u⟩

theorem exists_eq_unitHom (hI : I ≤ Ring.jacobson A) {k : M} (hk : π k = 1) : ∃ u, k = h.unitHom u := by
  have h1 := h.sub_one_mem hk
  have h2 := Ideal.isUnit_of_sub_one_mem_jacobson _ (hI h1)
  exact ⟨⟨h2.unit, mem_oneAddUnits.mpr h1⟩, h.eq_unitHom hk rfl⟩

/-- Two elements of a fibre of `π` differ by an element of `1 + I`. -/
theorem exists_unitHom_mul (hI : I ≤ Ring.jacobson A) {m m' : M} (hm : π m = π m') : ∃ u, m' = h.unitHom u * m := by
  obtain ⟨k, ⟨hk, hk'⟩, -⟩ := h.existsUnique_mul hm
  obtain ⟨u, rfl⟩ := h.exists_eq_unitHom hI hk
  exact ⟨u, hk'⟩

/-- `1 + I` acts freely on `M`. -/
theorem unitHom_mul_injective {u v : oneAddUnits I} {m : M} (huv : h.unitHom u * m = h.unitHom v * m) : u = v := by
  have h1 : π m = π (h.unitHom v * m) := by simp
  have h2 := (h.existsUnique_mul h1).unique ⟨h.proj_unitHom u, huv.symm⟩ ⟨h.proj_unitHom v, rfl⟩
  exact Subtype.ext (Units.ext (by simpa using congrArg α h2))

/-- An element is a unit in `A` if its class is one in `A ⧸ I`. -/
theorem isUnit_apply (hI : I ≤ Ring.jacobson A) {m : M} (hm : IsUnit (θ (π m))) : IsUnit (α m) :=
  isUnit_of_isUnit_mk hI (h.apply_eq m ▸ hm)

/-- Every unit of `A` that lifts `θ q` is the image of an element over `q` (`proofs.md`, 6.2 (b)). -/
theorem exists_apply_eq (hI : I ≤ Ring.jacobson A) {q : P} {a : A} (ha : IsUnit a) (h' : Ideal.Quotient.mk I a = θ q) :
    ∃ m, π m = q ∧ α m = a := by
  obtain ⟨m, rfl⟩ := h.surjective q
  have hm : IsUnit (α m) := h.isUnit_apply hI (h' ▸ ha.map _)
  have h1 : Ideal.Quotient.mk I ((ha.unit * hm.unit⁻¹ : Aˣ) : A) = 1 := by
    rw [Units.val_mul, map_mul, IsUnit.unit_spec, h', h.apply_eq, ← map_mul, IsUnit.mul_val_inv, map_one]
  refine ⟨h.unitHom ⟨ha.unit * hm.unit⁻¹, mem_oneAddUnits.mpr (Ideal.Quotient.eq.mp (h1.trans (map_one _).symm))⟩ * m, by simp, ?_⟩
  rw [map_mul, apply_unitHom, Units.val_mul, mul_assoc, IsUnit.val_inv_mul, mul_one, IsUnit.unit_spec]

/-- Elements of a fibre of `π` with the same image are equal, if this image is a unit (`proofs.md`, 6.2 (b)). -/
theorem eq_of_apply_eq (hI : I ≤ Ring.jacobson A) {m m' : M} (hm : π m = π m') (hα : α m = α m') (hu : IsUnit (α m)) :
    m = m' := by
  obtain ⟨u, rfl⟩ := h.exists_unitHom_mul hI hm
  have h1 : ((u : Aˣ) : A) = 1 := by
    refine hu.mul_right_cancel ?_
    rw [one_mul]
    simpa using hα.symm
  obtain rfl : u = 1 := Subtype.ext (Units.ext h1)
  simp

/-- `M` is cancellative if `P` is (`proofs.md`, 6.2 (c)). -/
theorem isCancelMul (hI : I ≤ Ring.jacobson A) [IsCancelMul P] : IsCancelMul M :=
  have : IsLeftCancelMul M := ⟨fun x y z e ↦ by
    change x * y = x * z at e
    have h1 : π y = π z := mul_left_cancel (a := π x) (by rw [← map_mul, ← map_mul, e])
    obtain ⟨u, rfl⟩ := h.exists_unitHom_mul hI h1
    obtain rfl : u = 1 := h.unitHom_mul_injective (m := x * y) (by
      rw [map_one, one_mul, mul_left_comm]
      exact e.symm)
    simp⟩
  CommMagma.IsLeftCancelMul.toIsCancelMul M

/-- `P` is cancellative if `M` is (`proofs.md`, 6.2 (c)). -/
theorem isCancelMul_chart [IsCancelMul M] : IsCancelMul P :=
  have : IsLeftCancelMul P := ⟨fun p q r e ↦ by
    change p * q = p * r at e
    obtain ⟨x, rfl⟩ := h.surjective p
    obtain ⟨y, rfl⟩ := h.surjective q
    obtain ⟨z, rfl⟩ := h.surjective r
    obtain ⟨k, ⟨hk, hk'⟩, -⟩ := h.existsUnique_mul (m := x * y) (m' := x * z) (by rw [map_mul, e, map_mul])
    have h1 : z = k * y := mul_left_cancel (a := x) (hk'.trans (mul_left_comm k x y))
    rw [h1, map_mul, hk, one_mul]⟩
  CommMagma.IsLeftCancelMul.toIsCancelMul P

end Basic

/-- A construction of `IsLiftChart` from an inclusion of the group `1 + I`. -/
theorem of_unitHom {hI : I ≤ Ring.jacobson A} (hα : ∀ m, θ (π m) = Ideal.Quotient.mk I (α m)) (hπ : Function.Surjective π)
    (κ : oneAddUnits I →* M) (hκ : ∀ u, π (κ u) = 1) (hκ' : ∀ u, α (κ u) = (u : Aˣ)) (h1 : ∀ k, π k = 1 → ∃ u, k = κ u)
    (h2 : ∀ m m', π m = π m' → ∃ u, m' = κ u * m) (h3 : ∀ u m, κ u * m = m → u = 1) : IsLiftChart I α θ π where
  apply_eq := hα
  surjective := hπ
  existsUnique_ker {a} ha := by
    let u : oneAddUnits I := ⟨(Ideal.isUnit_of_sub_one_mem_jacobson _ (hI ha)).unit, mem_oneAddUnits.mpr ha⟩
    refine ⟨κ u, ⟨hκ u, hκ' u⟩, fun k ⟨hk, hk'⟩ ↦ ?_⟩
    obtain ⟨v, rfl⟩ := h1 k hk
    exact congrArg κ (Subtype.ext (Units.ext ((hκ' v).symm.trans hk')))
  existsUnique_mul {m m'} hm := by
    obtain ⟨u, rfl⟩ := h2 m m' hm
    refine ⟨κ u, ⟨hκ u, rfl⟩, fun k ⟨hk, hk'⟩ ↦ ?_⟩
    obtain ⟨v, rfl⟩ := h1 k hk
    have h4 : u⁻¹ * v = 1 := h3 _ m (by
      rw [map_mul, mul_assoc, ← hk', ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul])
    rw [inv_mul_eq_one.mp h4]

section Hom

variable (h : IsLiftChart I α θ π) (h' : IsLiftChart J β θ' ρ)
include h h'

/-- A map over the chart sends `1 + I` to `1 + J`. -/
theorem hom_unitHom {f : A →+* B} (hf : I ≤ J.comap f) {g : M →* N} (hg : ∀ m, β (g m) = f (α m))
    (hg' : ∀ m, ρ (g m) = π m) (u : oneAddUnits I) : g (h.unitHom u) = h'.unitHom (oneAddUnitsMap f hf u) :=
  h'.eq_unitHom (by rw [hg', proj_unitHom]) (by rw [hg, apply_unitHom, coe_oneAddUnitsMap])

/-- **Maps out of a chart** (`proofs.md`, 6.4 (a)): let `g : M → N` be a map over `f : A → B`, and `k : B → C`. A map `M → L` over
`k ∘ f` factors uniquely through a map `N → L` over `k`. -/
theorem existsUnique_desc (hI : I ≤ Ring.jacobson A) (hJ : J ≤ Ring.jacobson B) (h'' : IsLiftChart K γ θ'' τ) {f : A →+* B}
    (hf : I ≤ J.comap f) {k : B →+* C} (hk : J ≤ K.comap k) {g : M →* N} (hg : ∀ m, β (g m) = f (α m))
    (hg' : ∀ m, ρ (g m) = π m) {l : M →* L} (hl : ∀ m, γ (l m) = k (f (α m))) (hl' : ∀ m, τ (l m) = π m) :
    ∃! j : N →* L, (∀ n, γ (j n) = k (β n)) ∧ (∀ n, τ (j n) = ρ n) ∧ j.comp g = l := by
  let κ := h''.unitHom.comp (oneAddUnitsMap k hk)
  have key {u v : oneAddUnits J} {m m' : M} (e : h'.unitHom u * g m = h'.unitHom v * g m') : κ u * l m = κ v * l m' := by
    obtain ⟨w, rfl⟩ := h.exists_unitHom_mul hI (m := m) (m' := m') (by simpa [hg'] using congrArg ρ e)
    rw [map_mul, h.hom_unitHom h' hf hg hg', ← mul_assoc, ← map_mul] at e
    rw [h'.unitHom_mul_injective e, map_mul, map_mul, mul_assoc,
      h.hom_unitHom h'' (hf.trans (Ideal.comap_mono hk)) (f := k.comp f) hl hl']
    rfl
  have hex (n : N) : ∃ x : oneAddUnits J × M, n = h'.unitHom x.1 * g x.2 := by
    obtain ⟨m, hm⟩ := h.surjective (ρ n)
    obtain ⟨u, hu⟩ := h'.exists_unitHom_mul hJ (m := g m) (m' := n) (by rw [hg', hm])
    exact ⟨(u, m), hu⟩
  choose x hx using hex
  have hj {n : N} {u : oneAddUnits J} {m : M} (e : n = h'.unitHom u * g m) : κ (x n).1 * l (x n).2 = κ u * l m :=
    key ((hx n).symm.trans e)
  refine ⟨⟨⟨fun n ↦ κ (x n).1 * l (x n).2, ?_⟩, fun a b ↦ ?_⟩, ⟨fun n ↦ ?_, fun n ↦ ?_, ?_⟩, fun j ⟨h1, h2, h3⟩ ↦ ?_⟩
  · simpa using hj (n := 1) (u := 1) (m := 1) (by simp)
  · refine (hj (u := (x a).1 * (x b).1) (m := (x a).2 * (x b).2) ?_).trans ?_
    · rw [map_mul, map_mul, mul_mul_mul_comm, ← hx, ← hx]
    · rw [map_mul, map_mul, mul_mul_mul_comm]
  · change γ (κ (x n).1 * l (x n).2) = _
    rw [map_mul, hl]
    conv_rhs => rw [hx n]
    simp [κ, hg]
  · change τ (κ (x n).1 * l (x n).2) = _
    rw [map_mul, hl']
    conv_rhs => rw [hx n]
    simp [κ, hg']
  · refine MonoidHom.ext fun m ↦ ?_
    simpa using hj (n := g m) (u := 1) (m := m) (by simp)
  · refine MonoidHom.ext fun n ↦ ?_
    change _ = κ (x n).1 * l (x n).2
    conv_lhs => rw [hx n]
    rw [map_mul, h'.hom_unitHom h'' hk h1 h2, ← h3]
    rfl

end Hom

/-- **A map between two monoids of lifts of the same chart over the same ring is bijective** (`proofs.md`, 6.2 (a)). -/
theorem bijective_of_hom {β : N →* A} {θ' : P →* A ⧸ I} (h : IsLiftChart I α θ π) (h' : IsLiftChart I β θ' ρ)
    (hI : I ≤ Ring.jacobson A) {g : M →* N} (hg : ∀ m, β (g m) = α m) (hg' : ∀ m, ρ (g m) = π m) :
    Function.Bijective g := by
  have h1 (u : oneAddUnits I) : g (h.unitHom u) = h'.unitHom u := h.hom_unitHom h' (f := .id A) le_rfl hg hg' u
  refine ⟨fun m m' e ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := h.exists_unitHom_mul hI (m := m) (m' := m') (by rw [← hg', e, hg'])
    rw [map_mul, h1] at e
    obtain rfl : u = 1 := h'.unitHom_mul_injective (m := g m) (by rw [← e, map_one, one_mul])
    simp
  · obtain ⟨m, hm⟩ := h.surjective (ρ n)
    obtain ⟨u, rfl⟩ := h'.exists_unitHom_mul hI (m := g m) (m' := n) (by rw [hg', hm])
    exact ⟨h.unitHom u * m, by rw [map_mul, h1]⟩

/-! ### Base change -/

section BaseChange

variable (h : IsLiftChart I α θ π) (hI : I ≤ Ring.jacobson A) (f : A →+* B) (hf : I ≤ J.comap f)

/-- The relation `(v * m, w) ~ (m, f v * w)` on `M × (1 + J)`, for `v ∈ 1 + I`. -/
noncomputable def baseChangeCon : Con (M × oneAddUnits J) where
  r x y := ∃ u, x.1 = h.unitHom u * y.1 ∧ y.2 = oneAddUnitsMap f hf u * x.2
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp, by simp⟩
      symm := fun ⟨u, h1, h2⟩ ↦ ⟨u⁻¹, by rw [h1, ← mul_assoc, ← map_mul]; simp, by rw [h2, ← mul_assoc, ← map_mul]; simp⟩
      trans := fun ⟨u, h1, h2⟩ ⟨v, h3, h4⟩ ↦ ⟨u * v, by rw [h1, h3, map_mul, mul_assoc], by
        rw [h4, h2, map_mul, ← mul_assoc, mul_comm (oneAddUnitsMap f hf v)]⟩ }
  mul' := fun ⟨u, h1, h2⟩ ⟨v, h3, h4⟩ ↦ ⟨u * v, by
    rw [Prod.fst_mul, h1, h3, map_mul, mul_mul_mul_comm]; rfl, by
    rw [Prod.snd_mul, h2, h4, map_mul, mul_mul_mul_comm]; rfl⟩

/-- **The base change** of `M` along `f : A → B` (`proofs.md`, 6.3): the quotient of `M × (1 + J)` by `1 + I`. -/
def BaseChange : Type _ := (h.baseChangeCon f hf).Quotient

namespace BaseChange

noncomputable instance : CommMonoid (h.BaseChange f hf) := inferInstanceAs (CommMonoid (h.baseChangeCon f hf).Quotient)

/-- The quotient map. -/
noncomputable def mk : M × oneAddUnits J →* h.BaseChange f hf := (h.baseChangeCon f hf).mk'

/-- The map from `M` to its base change. -/
noncomputable def of : M →* h.BaseChange f hf := (mk h f hf).comp (.inl _ _)

/-- The inclusion of `1 + J`. -/
noncomputable def unit : oneAddUnits J →* h.BaseChange f hf := (mk h f hf).comp (.inr _ _)

theorem mk_eq_iff {x y : M × oneAddUnits J} :
    mk h f hf x = mk h f hf y ↔ ∃ u, x.1 = h.unitHom u * y.1 ∧ y.2 = oneAddUnitsMap f hf u * x.2 := Con.eq _

theorem mk_eq (m : M) (w : oneAddUnits J) : mk h f hf (m, w) = unit h f hf w * of h f hf m := by
  rw [of, unit, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul]
  simp

theorem exists_eq (x : h.BaseChange f hf) : ∃ w m, x = unit h f hf w * of h f hf m := by
  obtain ⟨⟨m, w⟩, rfl⟩ := Con.mk'_surjective x
  exact ⟨w, m, mk_eq h f hf m w⟩

/-- A homomorphism out of the base change. -/
noncomputable def lift (g : M →* L) (j : oneAddUnits J →* L) (H : ∀ u, g (h.unitHom u) = j (oneAddUnitsMap f hf u)) :
    h.BaseChange f hf →* L :=
  (h.baseChangeCon f hf).lift (g.coprod j) (by
    rintro ⟨m, w⟩ ⟨m', w'⟩ ⟨u, h1, h2⟩
    dsimp only at h1 h2
    change g m * j w = g m' * j w'
    rw [h1, h2, map_mul, map_mul, H, mul_right_comm, mul_comm])

@[simp] theorem lift_of (g : M →* L) (j : oneAddUnits J →* L) (H) (m : M) : lift h f hf g j H (of h f hf m) = g m := by
  change g m * j 1 = g m
  rw [map_one, mul_one]

@[simp] theorem lift_unit (g : M →* L) (j : oneAddUnits J →* L) (H) (w : oneAddUnits J) :
    lift h f hf g j H (unit h f hf w) = j w := by
  change g 1 * j w = j w
  rw [map_one, one_mul]

theorem hom_ext {g g' : h.BaseChange f hf →* L} (h1 : g.comp (of h f hf) = g'.comp (of h f hf))
    (h2 : g.comp (unit h f hf) = g'.comp (unit h f hf)) : g = g' := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨w, m, rfl⟩ := exists_eq h f hf x
  rw [map_mul, map_mul]
  exact congrArg₂ _ (DFunLike.congr_fun h2 w) (DFunLike.congr_fun h1 m)

/-- The structure map to `B`. -/
noncomputable def toRing : h.BaseChange f hf →* B :=
  lift h f hf ((f : A →* B).comp α) ((Units.coeHom B).comp (oneAddUnits J).subtype) fun u ↦ by simp

/-- The map to the chart. -/
noncomputable def proj : h.BaseChange f hf →* P := lift h f hf π 1 fun u ↦ by simp

@[simp] theorem toRing_of (m : M) : toRing h f hf (of h f hf m) = f (α m) := lift_of ..
@[simp] theorem toRing_unit (w : oneAddUnits J) : toRing h f hf (unit h f hf w) = (w : Bˣ) := lift_unit ..
@[simp] theorem proj_of (m : M) : proj h f hf (of h f hf m) = π m := lift_of ..
@[simp] theorem proj_unit (w : oneAddUnits J) : proj h f hf (unit h f hf w) = 1 := lift_unit ..

theorem of_unitHom (u : oneAddUnits I) : of h f hf (h.unitHom u) = unit h f hf (oneAddUnitsMap f hf u) :=
  (mk_eq_iff ..).mpr ⟨u, by simp, by simp⟩

/-- **The base change is the monoid of all lifts of the chart over `B`** (`proofs.md`, 6.3). -/
theorem isLiftChart (hI : I ≤ Ring.jacobson A) (hJ : J ≤ Ring.jacobson B) {θ' : P →* B ⧸ J}
    (H : ∀ q, θ' q = Ideal.quotientMap J f hf (θ q)) : IsLiftChart J (toRing h f hf) θ' (proj h f hf) := by
  have h0 {x y : h.BaseChange f hf} (hxy : proj h f hf x = proj h f hf y) : ∃ u, y = unit h f hf u * x := by
    obtain ⟨w, m, rfl⟩ := exists_eq h f hf x
    obtain ⟨w', m', rfl⟩ := exists_eq h f hf y
    obtain ⟨u, rfl⟩ := h.exists_unitHom_mul hI (m := m) (m' := m') (by simpa using hxy)
    refine ⟨w' * oneAddUnitsMap f hf u * w⁻¹, ?_⟩
    rw [map_mul (of h f hf), of_unitHom, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel_right]
  refine .of_unitHom (hI := hJ) (fun x ↦ ?_) (fun q ↦ ?_) (unit h f hf) (proj_unit h f hf) (toRing_unit h f hf)
    (fun k hk ↦ ?_) (fun x y ↦ h0) fun u x hx ↦ ?_
  · obtain ⟨w, m, rfl⟩ := exists_eq h f hf x
    rw [map_mul (proj h f hf), proj_unit, proj_of, one_mul, map_mul (toRing h f hf), toRing_unit, toRing_of, map_mul,
      mk_oneAddUnits, one_mul, H, h.apply_eq, Ideal.quotientMap_mk]
  · obtain ⟨m, rfl⟩ := h.surjective q
    exact ⟨of h f hf m, proj_of ..⟩
  · obtain ⟨u, hu⟩ := h0 (x := 1) (y := k) (by rw [hk, map_one])
    exact ⟨u, by rw [hu, mul_one]⟩
  · obtain ⟨w, m, rfl⟩ := exists_eq h f hf x
    rw [← mul_assoc, ← map_mul, ← mk_eq, ← mk_eq, mk_eq_iff] at hx
    obtain ⟨v, h1, h2⟩ := hx
    obtain rfl : v = 1 := h.unitHom_mul_injective (m := m) (by rw [map_one, one_mul]; exact h1.symm)
    rw [map_one, one_mul] at h2
    exact mul_eq_right.mp h2.symm

end BaseChange

end BaseChange

/-! ### Restriction along a map of charts -/

section Restrict

/-- The fibre product `M ×_{P'} P` of two homomorphisms, as a submonoid of `M × P`. -/
def fiberProduct (π : M →* P') (j : P →* P') : Submonoid (M × P) := (π.comp (.fst M P)).eqLocusM (j.comp (.snd M P))

theorem mem_fiberProduct {π : M →* P'} {j : P →* P'} {x : M × P} : x ∈ fiberProduct π j ↔ π x.1 = j x.2 := .rfl

/-- **Restriction along a map of charts** `P → P'` (`proofs.md`, 6.5): the lifts of `P` are `M ×_{P'} P`. -/
theorem restrict {θ : P' →* A ⧸ I} {π : M →* P'} (h : IsLiftChart I α θ π) (j : P →* P') :
    IsLiftChart I (α.comp ((MonoidHom.fst M P).comp (fiberProduct π j).subtype)) (θ.comp j)
      ((MonoidHom.snd M P).comp (fiberProduct π j).subtype) where
  apply_eq x := (congrArg θ (mem_fiberProduct.mp x.2).symm).trans (h.apply_eq _)
  surjective q := by
    obtain ⟨m, hm⟩ := h.surjective (j q)
    exact ⟨⟨(m, q), hm⟩, rfl⟩
  existsUnique_ker {a} ha := by
    obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := h.existsUnique_ker ha
    refine ⟨⟨(k, 1), mem_fiberProduct.mpr (by rw [hk, map_one])⟩, ⟨rfl, hk'⟩, fun ⟨⟨m, q⟩, hx⟩ ⟨h1, h2⟩ ↦ ?_⟩
    obtain rfl : q = 1 := h1
    exact Subtype.ext (Prod.ext (hu m ⟨by simpa using mem_fiberProduct.mp hx, h2⟩) rfl)
  existsUnique_mul := by
    rintro ⟨⟨m, q⟩, hm⟩ ⟨⟨m', q'⟩, hm'⟩ e
    obtain rfl : q = q' := e
    obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := h.existsUnique_mul ((mem_fiberProduct.mp hm).trans (mem_fiberProduct.mp hm').symm)
    refine ⟨⟨(k, 1), mem_fiberProduct.mpr (by rw [hk, map_one])⟩, ⟨rfl, Subtype.ext (Prod.ext hk' (one_mul q).symm)⟩,
      fun ⟨⟨n, r⟩, hx⟩ ⟨h1, h2⟩ ↦ ?_⟩
    obtain rfl : r = 1 := h1
    exact Subtype.ext (Prod.ext (hu n ⟨by simpa using mem_fiberProduct.mp hx, congrArg (fun x ↦ x.1.1) h2⟩) rfl)

end Restrict

/-! ### Strictness and associated log rings -/

section Logification

/-- An element of `1 + I` is the same in `M` and in `Aˣ`, as an element of the associated log ring. -/
theorem of_unitHom_eq (h : IsLiftChart I α θ π) (u : oneAddUnits I) : of α (h.unitHom u) = unit α u :=
  (isLogRing_toRing α).eq_of_apply_eq (by simp) (by simp)

/-- **All maps between monoids of lifts of the same chart are strict** (`proofs.md`, 6.4 (c)). No cancellation is needed. -/
theorem isStrict (h : IsLiftChart I α θ π) (h' : IsLiftChart J β θ' ρ) (hI : I ≤ Ring.jacobson A) (hJ : J ≤ Ring.jacobson B)
    {f : A →+* B} (hf : I ≤ J.comap f) {g : M →* N} (hg' : ∀ m, ρ (g m) = π m) (w : β.comp g = (f : A →* B).comp α) :
    IsStrict (f : A →* B) g w := by
  have hg (m : M) : β (g m) = f (α m) := DFunLike.congr_fun w m
  have hgu := h.hom_unitHom h' hf hg hg'
  -- Every element of `N` is the product of an element of `1 + J` and one of `M`.
  have hex (n : N) : ∃ u m, n = h'.unitHom u * g m := by
    obtain ⟨m, hm⟩ := h.surjective (ρ n)
    obtain ⟨u, hu⟩ := h'.exists_unitHom_mul hJ (m := g m) (m' := n) (by rw [hg', hm])
    exact ⟨u, m, hu⟩
  refine ⟨fun x y e ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨m, u, rfl⟩ := exists_eq x
    obtain ⟨m', u', rfl⟩ := exists_eq y
    simp only [map_mul, map_of, map_unit] at e
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩, h1, h2⟩ := of_mul_unit_eq_iff.mp e
    obtain ⟨a, s, rfl⟩ := hex s
    obtain ⟨b, t, rfl⟩ := hex t
    dsimp only at h1
    obtain ⟨c, hc⟩ := h.exists_unitHom_mul hI (m := m * s) (m' := m' * t) (by simpa [hg'] using congrArg ρ h1)
    obtain rfl : a = b * oneAddUnitsMap f hf c := h'.unitHom_mul_injective (m := g m * g s) <| by
      rw [mul_left_comm, h1, mul_left_comm, map_mul, mul_assoc, ← map_mul g, hc, map_mul, map_mul, hgu]
    rw [mem_unitPart, map_mul, apply_unitHom, hg] at hs ht
    refine of_mul_unit_eq_iff.mpr ⟨⟨h.unitHom c * s, ?_⟩, ⟨t, ?_⟩, ?_, ?_⟩
    · refine mem_unitPart.mpr (?_ : IsUnit (f (α (h.unitHom c * s))))
      rw [map_mul, map_mul, apply_unitHom]
      exact ((c : Aˣ).isUnit.map f).mul (isUnit_of_mul_isUnit_right hs)
    · exact mem_unitPart.mpr (isUnit_of_mul_isUnit_right ht)
    · exact (mul_left_comm _ _ _).trans hc.symm
    · refine Units.ext ((b : Bˣ).isUnit.mul_left_cancel ?_)
      have h3 := congrArg Units.val h2
      simp only [Units.val_mul, coe_unitPartHom, map_mul, apply_unitHom, hg, Units.coe_map, MonoidHom.id_apply,
        coe_oneAddUnitsMap] at h3
      simp only [Units.val_mul, coe_unitPartHom, MonoidHom.comp_apply, map_mul, apply_unitHom, MonoidHom.coe_ofClass]
      linear_combination h3
  · obtain ⟨n, u, rfl⟩ := exists_eq x
    obtain ⟨a, m, rfl⟩ := hex n
    refine ⟨of _ m * unit _ ((a : Bˣ) * u), ?_⟩
    rw [map_mul, map_of, map_unit, map_mul (of β), h'.of_unitHom_eq, map_mul, map_mul, mul_left_comm, mul_assoc]
    rfl

/-- **The associated log ring** (`proofs.md`, 6.9 (a)): if `P` is cancellative, then the associated log ring of `M` is the monoid
of all lifts of the associated log ring of the chart `P → A ⧸ I`. -/
theorem logification [IsCancelMul P] (h : IsLiftChart I α θ π) (hI : I ≤ Ring.jacobson A)
    (w : θ.comp π = (Ideal.Quotient.mk I : A →* A ⧸ I).comp α) :
    IsLiftChart I (toRing α) (toRing θ) (map (Ideal.Quotient.mk I : A →* A ⧸ I) π w) := by
  have hM := h.isCancelMul hI
  have hM' : IsCancelMul (Logification α) := Logification.isCancelMul
  have key {x y : Logification α} (e : map (Ideal.Quotient.mk I : A →* A ⧸ I) π w x = map _ π w y) :
      ∃ c : oneAddUnits I, y = unit α c * x := by
    obtain ⟨m, u, rfl⟩ := exists_eq x
    obtain ⟨m', u', rfl⟩ := exists_eq y
    simp only [map_mul, map_of, map_unit] at e
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩, h1, h2⟩ := of_mul_unit_eq_iff.mp e
    obtain ⟨s, rfl⟩ := h.surjective s
    obtain ⟨t, rfl⟩ := h.surjective t
    obtain ⟨v, hv⟩ := h.exists_unitHom_mul hI (m := m * s) (m' := m' * t) (by simpa using h1)
    have hs' := h.isUnit_apply hI (mem_unitPart.mp hs)
    have ht' := h.isUnit_apply hI (mem_unitPart.mp ht)
    -- The images of `s` and `t` in the associated log ring are units of `A`.
    have h3 : of α m' * unit α ht'.unit = unit α v * (of α m * unit α hs'.unit) := by
      have hs2 : of α s = unit α hs'.unit :=
        (of_eq_unit ⟨s, mem_unitPart.mpr hs'⟩).trans (congrArg _ (Units.ext (coe_unitPartHom ..)))
      have ht2 : of α t = unit α ht'.unit :=
        (of_eq_unit ⟨t, mem_unitPart.mpr ht'⟩).trans (congrArg _ (Units.ext (coe_unitPartHom ..)))
      rw [← hs2, ← ht2, ← map_mul, hv, map_mul, map_mul, h.of_unitHom_eq]
    refine ⟨⟨v * hs'.unit * u' * (ht'.unit * u)⁻¹, ?_⟩, ?_⟩
    · have h4 : Units.map (Ideal.Quotient.mk I : A →* A ⧸ I) u * unitPartHom θ ⟨π t, ht⟩ =
          Units.map (Ideal.Quotient.mk I : A →* A ⧸ I) u' * unitPartHom θ ⟨π s, hs⟩ := h2
      have h5 {m : M} (hm : IsUnit (θ (π m))) : unitPartHom θ ⟨π m, mem_unitPart.mpr hm⟩ =
          Units.map (Ideal.Quotient.mk I : A →* A ⧸ I) (h.isUnit_apply hI hm).unit := Units.ext ((coe_unitPartHom ..).trans (h.apply_eq m))
      rw [h5 (mem_unitPart.mp ht), h5 (mem_unitPart.mp hs), ← map_mul, ← map_mul] at h4
      refine MonoidHom.mem_ker.mpr ?_
      rw [map_mul, map_inv, mul_comm ht'.unit, h4, mul_assoc (v : Aˣ), map_mul,
        mul_comm hs'.unit, MonoidHom.mem_ker.mp v.2, one_mul, mul_inv_cancel]
    · have h6 : of α m' = unit α (v * hs'.unit * ht'.unit⁻¹) * of α m := by
        have h7 : unit α ht'.unit * unit α ht'.unit⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        rw [← mul_one (of α m'), ← h7, ← mul_assoc, h3, map_mul, map_mul]
        ac_rfl
      rw [h6, mul_assoc, mul_left_comm, ← map_mul, mul_left_comm (unit α _) (of α m), ← map_mul]
      congr 2
      change (v : Aˣ) * hs'.unit * ht'.unit⁻¹ * u' = v * hs'.unit * u' * (ht'.unit * u)⁻¹ * u
      rw [mul_right_comm, mul_inv, ← mul_assoc _ _ u⁻¹, inv_mul_cancel_right]
  refine .of_unitHom (hI := hI) (fun x ↦ toRing_map ..) (fun q ↦ ?_) ((unit α).comp (oneAddUnits I).subtype)
    (fun u ↦ ?_) (fun u ↦ toRing_unit _) (fun k hk ↦ ?_) (fun x y ↦ key) fun u x hx ↦ ?_
  · obtain ⟨q, r, rfl⟩ := exists_eq q
    obtain ⟨m, rfl⟩ := h.surjective q
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (r : A ⧸ I)
    have hu : IsUnit a := isUnit_of_isUnit_mk hI (ha ▸ r.isUnit)
    refine ⟨of α m * unit α hu.unit, ?_⟩
    rw [map_mul, map_of, map_unit]
    exact congrArg (of θ (π m) * unit θ ·) (Units.ext ha)
  · change map _ π w (unit α u) = 1
    rw [map_unit, MonoidHom.mem_ker.mp u.2, map_one]
  · obtain ⟨u, hu⟩ := key (x := 1) (y := k) (by rw [hk, map_one])
    exact ⟨u, by rw [hu, mul_one]; rfl⟩
  · have h1 : unit α (u : Aˣ) = 1 := mul_eq_right.mp hx
    have h2 := congrArg (toRing α) h1
    exact Subtype.ext (Units.ext (by simpa using h2))

end Logification

end IsLiftChart

end TauCeti
