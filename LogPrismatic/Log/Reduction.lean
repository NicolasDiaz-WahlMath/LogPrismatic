/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.LiftChart

/-!
# The reduction of a log ring modulo an ideal

Let `β : N → A` be a log ring and `I` an ideal in the Jacobson radical of `A`. The quotient `N / (1 + I)` with its map to `A / I` is a
log ring, the *reduction* of `N`. If `N` is cancellative, `N` is the monoid of all lifts of its reduction (`proofs.md`, 6.10 (a)).

## Main definitions

* `TauCeti.Reduction I β`: the quotient, with `Reduction.mk`, `Reduction.toRing` and `Reduction.map`.
* `TauCeti.IsLiftChart.reductionEquiv`: if a log ring `N` is the monoid of all lifts of a chart `Q → A / I`, then `Q` is its
  reduction.

## Main results

* `TauCeti.Reduction.isLogRing_toRing`, `TauCeti.Reduction.isLiftChart`.
* `TauCeti.IsLiftChart.bijective_lift_fst`: if `P → N / (1 + I)` is strict, the associated log ring of `N ×_{N / (1 + I)} P` is `N`.
* `TauCeti.IsStrict.hom_ext`, `TauCeti.IsStrict.exists_extension`: homomorphisms to a log ring extend uniquely along strict maps.

## Tau Ceti

Roadmap CrystallineCohomology, CR.5:log-algebra.1. This file is about rings and monoids only.
-/

@[expose] public section

namespace TauCeti

open Logification

variable {A B M N P Q : Type*} [CommRing A] [CommRing B] [CommMonoid M] [CommMonoid N] [CommMonoid P] [CommMonoid Q]

/-! ### Extension of homomorphisms along strict maps -/

namespace IsStrict

variable {R R' : Type*} [CommRing R] [CommRing R'] {θ : P →* R} {θ' : Q →* R'} {r : R →* R'} {j : P →* Q}
  {w : θ'.comp j = r.comp θ} {β : N →* B}

/-- Homomorphisms from `Q` to a log ring over a fixed map of rings are determined on `P`, if `P → Q` is strict. -/
theorem hom_ext (H : IsStrict r j w) (hβ : IsLogRing β) {ρ : R' →* B} {a b : Q →* N} (ha : β.comp a = ρ.comp θ')
    (hb : β.comp b = ρ.comp θ') (h : a.comp j = b.comp j) : a = b := by
  have h1 : (lift hβ ρ a ha).comp (map (α := r.comp θ) (.id R') j w) = (lift hβ ρ b hb).comp (map (.id R') j w) :=
    hom_ext_of_isLogRing hβ (f := ρ) (by rw [← MonoidHom.comp_assoc, comp_lift, MonoidHom.comp_assoc, toRing_comp_map]; rfl)
      (by rw [← MonoidHom.comp_assoc, comp_lift, MonoidHom.comp_assoc, toRing_comp_map]; rfl)
      (by rw [MonoidHom.comp_assoc, map_comp_of, ← MonoidHom.comp_assoc, lift_comp_of, MonoidHom.comp_assoc, map_comp_of,
        ← MonoidHom.comp_assoc, lift_comp_of, h])
  have h2 := (MonoidHom.cancel_right H.2).mp h1
  rw [← lift_comp_of hβ ρ a ha, h2, lift_comp_of]

/-- Homomorphisms from `P` to a log ring over a fixed map of rings extend to `Q`, if `P → Q` is strict. -/
theorem exists_extension (H : IsStrict r j w) (hβ : IsLogRing β) {ρ : R' →* B} {a : P →* N} (ha : β.comp a = ρ.comp (r.comp θ)) :
    ∃ b : Q →* N, β.comp b = ρ.comp θ' ∧ b.comp j = a := by
  let e := MulEquiv.ofBijective _ H
  have he : (toRing (r.comp θ)).comp e.symm.toMonoidHom = toRing θ' := MonoidHom.ext fun x ↦ by
    obtain ⟨x, rfl⟩ := e.surjective x
    exact (congrArg _ (e.symm_apply_apply x)).trans (toRing_map (.id R') j w x).symm
  refine ⟨(lift hβ ρ a ha).comp (e.symm.toMonoidHom.comp (Logification.of θ')), ?_, MonoidHom.ext fun q ↦ ?_⟩
  · rw [← MonoidHom.comp_assoc, comp_lift, MonoidHom.comp_assoc, ← MonoidHom.comp_assoc _ _ (toRing _), he, toRing_comp_of]
  · have h1 : e.symm (Logification.of θ' (j q)) = Logification.of (r.comp θ) q := e.symm_apply_eq.mpr (map_of (α := r.comp θ) (.id R') j w q).symm
    exact (congrArg _ h1).trans (lift_of ..)

/-- Strictness of `(R, P) → (R', Q)` only depends on `P → R'`. -/
theorem id_iff (w' : θ'.comp j = (MonoidHom.id R').comp (r.comp θ)) : IsStrict (.id R') j w' ↔ IsStrict r j w :=
  ((IsStrict.baseChange r θ).comp_iff w).symm

theorem congr {f f' : R →* R'} (hf : f = f') {h h' : P →* Q} (hh : h = h') (w : θ'.comp h = f.comp θ) (w' : θ'.comp h' = f'.comp θ) :
    IsStrict f h w ↔ IsStrict f' h' w' := by
  subst hf hh
  rfl

end IsStrict

/-! ### The reduction -/

theorem mul_mem_one_add {I : Ideal A} {β : N →* A} {u v : N} (hu : β u - 1 ∈ I) (hv : β v - 1 ∈ I) : β (u * v) - 1 ∈ I := by
  rw [← Ideal.Quotient.eq, map_one] at *
  rw [map_mul, map_mul, hu, hv, one_mul]

/-- The relation `u * x = v * y` for some `u`, `v` with images in `1 + I`. -/
def reductionCon (I : Ideal A) (β : N →* A) : Con N where
  r x y := ∃ u v, β u - 1 ∈ I ∧ β v - 1 ∈ I ∧ u * x = v * y
  iseqv :=
    { refl := fun _ ↦ ⟨1, 1, by simp, by simp, rfl⟩
      symm := fun ⟨u, v, hu, hv, h⟩ ↦ ⟨v, u, hv, hu, h.symm⟩
      trans := by
        rintro x y z ⟨u, v, hu, hv, h⟩ ⟨u', v', hu', hv', h'⟩
        exact ⟨u' * u, v * v', mul_mem_one_add hu' hu, mul_mem_one_add hv hv', by
          rw [mul_assoc, h, mul_left_comm, h', mul_assoc]⟩ }
  mul' := by
    rintro x y z t ⟨u, v, hu, hv, h⟩ ⟨u', v', hu', hv', h'⟩
    exact ⟨u * u', v * v', mul_mem_one_add hu hu', mul_mem_one_add hv hv', by rw [mul_mul_mul_comm, h, h', mul_mul_mul_comm]⟩

/-- **The reduction** `N / (1 + I)` of a log ring `N → A` modulo `I`. -/
def Reduction (I : Ideal A) (β : N →* A) : Type _ := (reductionCon I β).Quotient

namespace Reduction

variable (I : Ideal A) (β : N →* A)

noncomputable instance : CommMonoid (Reduction I β) := inferInstanceAs (CommMonoid (reductionCon I β).Quotient)

/-- The projection from the log ring to its reduction. -/
def mk : N →* Reduction I β := (reductionCon I β).mk'

variable {I β} in
theorem mk_eq_iff {x y : N} : mk I β x = mk I β y ↔ ∃ u v, β u - 1 ∈ I ∧ β v - 1 ∈ I ∧ u * x = v * y := Con.eq _

theorem mk_surjective : Function.Surjective (mk I β) := Con.mk'_surjective

/-- The map from the reduction to `A / I`. -/
def toRing : Reduction I β →* A ⧸ I := (reductionCon I β).lift ((Ideal.Quotient.mk I : A →* A ⧸ I).comp β) fun x y ⟨u, v, hu, hv, h⟩ ↦ by
  rw [← Ideal.Quotient.eq, map_one] at hu hv
  have h1 := congrArg (fun z ↦ Ideal.Quotient.mk I (β z)) h
  simp only [map_mul, hu, hv, one_mul] at h1
  exact h1

@[simp] theorem toRing_mk (x : N) : toRing I β (mk I β x) = Ideal.Quotient.mk I (β x) := rfl

variable {I β}

/-- The map of the reductions of a map of prelog rings. -/
noncomputable def map {J : Ideal B} {γ : M →* B} (f : A →+* B) (hf : I ≤ J.comap f) (h : N →* M) (w : ∀ n, γ (h n) = f (β n)) :
    Reduction I β →* Reduction J γ :=
  (reductionCon I β).lift ((mk J γ).comp h) fun x y ⟨u, v, hu, hv, e⟩ ↦ mk_eq_iff.mpr ⟨h u, h v,
    by simpa [w] using hf hu, by simpa [w] using hf hv, by rw [← map_mul, ← map_mul, e]⟩

@[simp] theorem map_mk {J : Ideal B} {γ : M →* B} (f : A →+* B) (hf : I ≤ J.comap f) (h : N →* M) (w : ∀ n, γ (h n) = f (β n)) (n : N) :
    map f hf h w (mk I β n) = mk J γ (h n) := rfl

/-- Elements with the same image differ by an element of `1 + I`. -/
theorem exists_eq_unitsHom_mul (hβ : IsLogRing β) (hI : I ≤ Ring.jacobson A) {x y : N} (h : mk I β x = mk I β y) :
    ∃ u : oneAddUnits I, y = hβ.unitsHom u * x := by
  obtain ⟨u, v, hu, hv, h⟩ := mk_eq_iff.mp h
  let u' : oneAddUnits I := ⟨(Ideal.isUnit_of_sub_one_mem_jacobson _ (hI hu)).unit, mem_oneAddUnits.mpr hu⟩
  let v' : oneAddUnits I := ⟨(Ideal.isUnit_of_sub_one_mem_jacobson _ (hI hv)).unit, mem_oneAddUnits.mpr hv⟩
  have h1 : u = hβ.unitsHom u' := hβ.eq_unitsHom rfl
  have h2 : v = hβ.unitsHom v' := hβ.eq_unitsHom rfl
  rw [h1, h2] at h
  refine ⟨v'⁻¹ * u', ?_⟩
  rw [Subgroup.coe_mul, map_mul, mul_assoc, h, ← mul_assoc, ← map_mul, Subgroup.coe_inv, inv_mul_cancel, map_one, one_mul]

theorem mk_unitsHom_mul (hβ : IsLogRing β) (u : oneAddUnits I) (x : N) : mk I β (hβ.unitsHom u * x) = mk I β x :=
  mk_eq_iff.mpr ⟨1, hβ.unitsHom u, by simp, by simpa using mem_oneAddUnits.mp u.2, one_mul _⟩

/-- **A cancellative log ring is the monoid of all lifts of its reduction** (`proofs.md`, 6.10 (a)). -/
theorem isLiftChart [IsCancelMul N] (hβ : IsLogRing β) (hI : I ≤ Ring.jacobson A) :
    IsLiftChart I β (toRing I β) (mk I β) :=
  .of_unitHom (hI := hI) (fun _ ↦ rfl) (mk_surjective I β) (hβ.unitsHom.comp (oneAddUnits I).subtype)
    (fun u ↦ by simpa using mk_unitsHom_mul hβ u 1) (fun u ↦ hβ.apply_unitsHom _)
    (fun k hk ↦ by simpa using exists_eq_unitsHom_mul hβ hI (x := 1) (y := k) ((map_one _).trans hk.symm))
    (fun m m' h ↦ exists_eq_unitsHom_mul hβ hI h) fun u m h ↦ by
      have h1 := congrArg β (mul_eq_right.mp h)
      exact Subtype.ext (Units.ext (by simpa using h1))

/-- **The reduction is a log ring** (`proofs.md`, 6.10 (a)). -/
theorem isLogRing_toRing (hβ : IsLogRing β) (hI : I ≤ Ring.jacobson A) : IsLogRing (toRing I β) := by
  refine isLogRing_iff_existsUnique.mpr fun u ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u : A ⧸ I)
  have hu : IsUnit a := isUnit_of_isUnit_mk hI (ha ▸ u.isUnit)
  refine ⟨mk I β (hβ.unitsHom hu.unit), by simp [ha], fun y hx ↦ ?_⟩
  obtain ⟨x, rfl⟩ := mk_surjective I β y
  have hx' : IsUnit (β x) := isUnit_of_isUnit_mk hI (by rw [← toRing_mk, hx]; exact u.isUnit)
  have h1 : hx'.unit * hu.unit⁻¹ ∈ oneAddUnits I := by
    refine MonoidHom.mem_ker.mpr ?_
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact Units.ext (hx.trans ha.symm)
  have h2 : x = hβ.unitsHom ((⟨_, h1⟩ : oneAddUnits I) : Aˣ) * hβ.unitsHom hu.unit := by
    rw [← map_mul, inv_mul_cancel_right]
    exact hβ.eq_unitsHom rfl
  rw [h2, mk_unitsHom_mul]

end Reduction

namespace IsLiftChart

variable {I : Ideal A} {β : N →* A} {θ : Q →* A ⧸ I} {π : N →* Q}

/-- **If a log ring is the monoid of all lifts of a chart, the chart is its reduction.** -/
noncomputable def reductionEquiv (h : IsLiftChart I β θ π) (hβ : IsLogRing β) (hI : I ≤ Ring.jacobson A) : Reduction I β ≃* Q :=
  have hπ {u : N} (hu : β u - 1 ∈ I) : π u = 1 := by
    let u' : oneAddUnits I := ⟨(Ideal.isUnit_of_sub_one_mem_jacobson _ (hI hu)).unit, mem_oneAddUnits.mpr hu⟩
    rw [hβ.eq_of_apply_eq (x := u) (y := h.unitHom u') (h.apply_unitHom u').symm u'.1.isUnit, h.proj_unitHom]
  MulEquiv.ofBijective ((reductionCon I β).lift π fun x y ⟨u, v, hu, hv, e⟩ ↦ by
    have h1 := congrArg π e
    rwa [map_mul, map_mul, hπ hu, hπ hv, one_mul, one_mul] at h1) ⟨fun x y e ↦ by
      obtain ⟨x, rfl⟩ := Reduction.mk_surjective I β x
      obtain ⟨y, rfl⟩ := Reduction.mk_surjective I β y
      obtain ⟨u, rfl⟩ := h.exists_unitHom_mul hI (m := x) (m' := y) e
      exact Reduction.mk_eq_iff.mpr ⟨h.unitHom u, 1, by simpa using mem_oneAddUnits.mp u.2, by simp, (one_mul _).symm⟩, fun q ↦ by
      obtain ⟨n, rfl⟩ := h.surjective q
      exact ⟨Reduction.mk I β n, rfl⟩⟩

@[simp] theorem reductionEquiv_mk (h : IsLiftChart I β θ π) (hβ : IsLogRing β) (hI : I ≤ Ring.jacobson A) (n : N) :
    h.reductionEquiv hβ hI (Reduction.mk I β n) = π n := rfl

theorem apply_reductionEquiv (h : IsLiftChart I β θ π) (hβ : IsLogRing β) (hI : I ≤ Ring.jacobson A) (x : Reduction I β) :
    θ (h.reductionEquiv hβ hI x) = Reduction.toRing I β x := by
  obtain ⟨n, rfl⟩ := Reduction.mk_surjective I β x
  exact h.apply_eq n

/-- A chart can be replaced by an isomorphic one. -/
theorem comp_mulEquiv {θ' : P →* A ⧸ I} (h : IsLiftChart I β θ π) (e : Q ≃* P) (he : ∀ q, θ' (e q) = θ q) :
    IsLiftChart I β θ' (e.toMonoidHom.comp π) where
  apply_eq n := (he _).trans (h.apply_eq n)
  surjective := e.surjective.comp h.surjective
  existsUnique_ker ha := by simpa using h.existsUnique_ker ha
  existsUnique_mul e' := by simpa using h.existsUnique_mul (e.injective e')

/-- **The associated log ring of `N ×_{N / (1 + I)} P` is `N`**, if `N` is a log ring and `P → N / (1 + I)` is strict
(`proofs.md`, 6.10 (b)). -/
theorem bijective_lift_fst [IsCancelMul N] [IsCancelMul P] (hβ : IsLogRing β) (hI : I ≤ Ring.jacobson A) {θ : P →* A ⧸ I}
    {σ : P →* Reduction I β} {w : (Reduction.toRing I β).comp σ = (MonoidHom.id (A ⧸ I)).comp θ} (H : IsStrict (.id (A ⧸ I)) σ w) :
    Function.Bijective (lift (α := β.comp ((MonoidHom.fst N P).comp (fiberProduct (Reduction.mk I β) σ).subtype)) hβ (.id A)
      ((MonoidHom.fst N P).comp (fiberProduct (Reduction.mk I β) σ).subtype) rfl) := by
  have hr := Reduction.isLogRing_toRing hβ hI
  have h0 : Function.Bijective (lift (α := θ) hr (.id (A ⧸ I)) σ w) := by
    refine ((bijective_of hr).of_comp_iff' _).mp ?_
    rw [← MonoidHom.coe_comp]
    refine (congrArg (fun f : _ →* _ ↦ Function.Bijective f) (?_ : _ = map (.id _) σ w)).mpr H
    exact eq_map w (by rw [← MonoidHom.comp_assoc, toRing_comp_of, comp_lift]) (by rw [MonoidHom.comp_assoc, lift_comp_of])
  let e := MulEquiv.ofBijective _ h0
  obtain rfl : (Reduction.toRing I β).comp σ = θ := w
  have h1 := (Reduction.isLiftChart hβ hI).restrict σ
  have w' : ((Reduction.toRing I β).comp σ).comp ((MonoidHom.snd N P).comp (fiberProduct (Reduction.mk I β) σ).subtype) =
      (Ideal.Quotient.mk I : A →* A ⧸ I).comp (β.comp ((MonoidHom.fst N P).comp (fiberProduct (Reduction.mk I β) σ).subtype)) :=
    MonoidHom.ext fun x ↦ h1.apply_eq x
  refine ((h1.logification hI w').comp_mulEquiv (θ' := Reduction.toRing I β) e fun q ↦ apply_lift ..).bijective_of_hom
    (Reduction.isLiftChart hβ hI) hI (fun x ↦ apply_lift ..) fun x ↦ ?_
  refine DFunLike.congr_fun (f := (Reduction.mk I β).comp (lift hβ (.id A) _ rfl)) (g := e.toMonoidHom.comp (map _ _ w'))
    (hom_ext_of_isLogRing hr (f := (Ideal.Quotient.mk I : A →* A ⧸ I)) ?_ ?_ (MonoidHom.ext fun y ↦ ?_)) x
  · exact MonoidHom.ext fun x ↦ congrArg (Ideal.Quotient.mk I) (apply_lift hβ (.id A) _ rfl x)
  · exact MonoidHom.ext fun x ↦ (apply_lift hr (.id (A ⧸ I)) σ _ _).trans (toRing_map _ _ w' x)
  · refine (congrArg (Reduction.mk I β) (lift_of hβ (.id A) _ rfl y)).trans ?_
    exact (mem_fiberProduct.mp y.2).trans ((congrArg e (map_of _ _ w' y)).trans (lift_of hr (.id (A ⧸ I)) σ _ _)).symm

end IsLiftChart

end TauCeti
