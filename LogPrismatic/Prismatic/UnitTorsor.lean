/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Site
import LogPrismatic.Flat.Cocycle
import LogPrismatic.Prismatic.PrismaticCrystal
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# The group `1 + I` has no torsors for covers of bounded prisms

Let `B ⟶ C` be a cover of bounded prisms, with the pushouts `D` and `D'` of two and three copies of `C`. A unit `u ∈ 1 + I D` with
`p₀₂ u = p₀₁ u * p₁₂ u` is of the form `p₀ v / p₁ v` with `v ∈ 1 + I C` (`proofs.md`, 8.3).

## Main results

* `BoundedPrismCat.mem_ideal_of_forall_exists`: the ideal of a bounded prism is closed.
* `BoundedPrismCat.exists_eq_mul_of_cocycle`: the statement above.

## Tau Ceti

Roadmap PrismaticCohomology, Part IV, §8.12. Tau Ceti has the cohomology of the structure sheaf on affine schemes, but not this
statement.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace TauCeti

namespace BoundedPrismCat

variable {p : ℕ} [Fact p.Prime]

/-- **The ideal of a bounded prism is closed**: an element that lies in `I` modulo all powers of `K = (p) + I` lies in `I`. -/
theorem mem_ideal_of_forall_exists (X : BoundedPrismCat.{u} p) {x : X.obj}
    (hx : ∀ n, ∃ y ∈ X.prism.ideal, x - y ∈ X.prism.adicIdeal ^ n) : x ∈ X.prism.ideal := by
  have h := X.isBounded_prism.isAdicComplete_quotient_ideal_pow 1
  rw [pow_one] at h
  refine Ideal.Quotient.eq_zero_iff_mem.mp (h.haus' _ fun n ↦ ?_)
  obtain ⟨y, hy, hxy⟩ := hx n
  rw [SModEq.zero]
  have h1 : Ideal.Quotient.mk X.prism.ideal x = Ideal.Quotient.mk X.prism.ideal (x - y) := by
    rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hy, sub_zero]
  have h2 : X.prism.adicIdeal ^ n ≤ Ideal.span {(p : X.obj)} ^ n ⊔ X.prism.ideal := by
    rw [Prism.adicIdeal]
    clear * -
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      refine (Ideal.mul_mono_left ih).trans ?_
      rw [Ideal.sup_mul, Ideal.mul_sup]
      exact sup_le (sup_le le_sup_left (le_sup_of_le_right Ideal.mul_le_right)) (le_sup_of_le_right Ideal.mul_le_left)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h2 hxy)
  rw [h1, ← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero]
  have h3 : Ideal.Quotient.mk X.prism.ideal a = a • (1 : X.obj ⧸ X.prism.ideal) := by
    rw [Algebra.smul_def, mul_one]; rfl
  rw [h3]
  exact Submodule.smul_mem_smul ha Submodule.mem_top

variable {B C D D' : BoundedPrismCat.{u} p} {f : B ⟶ C} {p₀ p₁ : C ⟶ D} {p₀₁ p₁₂ p₀₂ : D ⟶ D'}

/-- One step of the approximation. -/
private theorem exists_step (hf : isCover p f) (h₂ : IsPushout f f p₀ p₁) (h₃ : IsPushout p₁ p₀ p₀₁ p₁₂)
    (w₀ : p₀ ≫ p₀₂ = p₀ ≫ p₀₁) (w₁ : p₁ ≫ p₀₂ = p₁ ≫ p₁₂) {N : ℕ} {x : D.obj} (hx : x ∈ D.prism.ideal)
    (hxN : x ∈ D.prism.adicIdeal ^ N)
    (hc : (toHom p₀₂).toRingHom x - ((toHom p₀₁).toRingHom x + (toHom p₁₂).toRingHom x) ∈ D'.prism.adicIdeal ^ (N + 1)) :
    ∃ y : C.obj, y ∈ C.prism.ideal ∧ y ∈ C.prism.adicIdeal ^ N ∧
      (toHom p₀).toRingHom y - (toHom p₁).toRingHom y - x ∈ D.prism.adicIdeal ^ (N + 1) := by
  let q (X : BoundedPrismCat.{u} p) : X.obj →+* ((adicIdeal p).level (N + 1)).obj X := Ideal.Quotient.mk (X.prism.adicIdeal ^ (N + 1))
  have hq (X : BoundedPrismCat.{u} p) : Function.Surjective (q X) := Ideal.Quotient.mk_surjective
  have hq₀ (X : BoundedPrismCat.{u} p) {x : X.obj} : q X x = 0 ↔ x ∈ X.prism.adicIdeal ^ (N + 1) := Ideal.Quotient.eq_zero_iff_mem
  have hm {X Y : BoundedPrismCat.{u} p} (g : X ⟶ Y) (x : X.obj) :
      (((adicIdeal p).level (N + 1)).map g).hom (q X x) = q Y ((toHom g).toRingHom x) := rfl
  have hI {X Y : BoundedPrismCat.{u} p} (g : X ⟶ Y) (J : Ideal X.obj) :
      (J.map (q X)).map (((adicIdeal p).level (N + 1)).map g).hom = (J.map (toHom g).toRingHom).map (q Y) :=
    (Ideal.map_map (q X) _).trans (Ideal.map_map (I := J) (toHom g).toRingHom (q Y)).symm
  have h₂' := (of_isPushout h₂ (isCover_le_isFlat _ hf)).2.2 (N + 1)
  have hp₁ : isCover p p₁ := (of_isPushout h₂ (isCover_le_isFlat _ hf)).2.1 hf
  have h₃' := (of_isPushout h₃ (isCover_le_isFlat _ hp₁)).2.2 (N + 1)
  obtain ⟨z, hz, hzN, hz'⟩ := Amitsur.exists_eq_sub_of_isPushout ((isCover_iff_level f).mp hf (N + 1)) h₂' h₃'
    (p₀₂ := ((adicIdeal p).level (N + 1)).map p₀₂) (by rw [← Functor.map_comp, w₀, Functor.map_comp])
    (by rw [← Functor.map_comp, w₁, Functor.map_comp]) (B.prism.ideal.map (q B)) ((B.prism.adicIdeal ^ N).map (q B))
    (x := q D x) (by rw [hm, hm, hm, ← sub_eq_zero, ← map_add, ← map_sub]; exact (hq₀ D').mpr hc)
    (by
      rw [← Functor.map_comp, hI, (toHom _).map_ideal_eq]
      exact Ideal.mem_map_of_mem _ hx)
    (by
      rw [← Functor.map_comp, hI, (toHom _).map_adicIdeal_pow]
      exact Ideal.mem_map_of_mem _ hxN)
  rw [hI, (toHom _).map_ideal_eq] at hz
  rw [hI, (toHom _).map_adicIdeal_pow] at hzN
  obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (hq C)).mp hz
  obtain ⟨y', hy', hyy⟩ := (Ideal.mem_map_iff_of_surjective _ (hq C)).mp hzN
  refine ⟨y, hy, ?_, ?_⟩
  · have : y' - y ∈ C.prism.adicIdeal ^ (N + 1) := (hq₀ C).mp (by rw [map_sub, hyy, sub_self])
    have h1 := sub_mem hy' (Ideal.pow_le_pow_right N.le_succ this)
    rwa [sub_sub_cancel] at h1
  · refine (hq₀ D).mp ?_
    rw [map_sub, map_sub, ← hm, ← hm, hz', sub_self]

/-- **The group `1 + I` has no torsors for covers of bounded prisms** (`proofs.md`, 8.3). -/
theorem exists_eq_mul_of_cocycle (hf : isCover p f) (h₂ : IsPushout f f p₀ p₁) (h₃ : IsPushout p₁ p₀ p₀₁ p₁₂)
    (w₀ : p₀ ≫ p₀₂ = p₀ ≫ p₀₁) (w₁ : p₁ ≫ p₀₂ = p₁ ≫ p₁₂) {u : D.obj} (hu : u - 1 ∈ D.prism.ideal)
    (hc : (toHom p₀₂).toRingHom u = (toHom p₀₁).toRingHom u * (toHom p₁₂).toRingHom u) :
    ∃ v : C.obj, v - 1 ∈ C.prism.ideal ∧ (toHom p₀).toRingHom v = u * (toHom p₁).toRingHom v := by
  have hunit {X : BoundedPrismCat.{u} p} {x : X.obj} (hx : x - 1 ∈ X.prism.ideal) : IsUnit x := by
    have := TauCeti.Ring.isUnit_add_iff_of_mem_jacobson (a := 1) (X.prism.ideal_le_jacobson hx)
    simpa using this
  have key (N : ℕ) (v : C.obj) (hv : v - 1 ∈ C.prism.ideal)
      (hN : u * (toHom p₁).toRingHom v - (toHom p₀).toRingHom v ∈ D.prism.adicIdeal ^ (N + 1)) :
      ∃ v' : C.obj, v' - 1 ∈ C.prism.ideal ∧
        u * (toHom p₁).toRingHom v' - (toHom p₀).toRingHom v' ∈ D.prism.adicIdeal ^ (N + 2) ∧
        v' - v ∈ C.prism.adicIdeal ^ (N + 1) := by
    obtain ⟨w, hw⟩ := (hunit hv).exists_right_inv
    have hw1 : w - 1 ∈ C.prism.ideal := by
      have : w - 1 = -w * (v - 1) := by linear_combination hw
      rw [this]; exact Ideal.mul_mem_left _ _ hv
    have hvw : (toHom p₀).toRingHom v * (toHom p₀).toRingHom w = 1 := by rw [← map_mul, hw, map_one]
    have hmem {X Y : BoundedPrismCat.{u} p} (g : X ⟶ Y) {x : X.obj} (hx : x - 1 ∈ X.prism.ideal) :
        (toHom g).toRingHom x - 1 ∈ Y.prism.ideal := by
      rw [← (toHom g).map_ideal_eq, ← map_one (toHom g).toRingHom, ← map_sub]
      exact Ideal.mem_map_of_mem _ hx
    set x : D.obj := u * (toHom p₁).toRingHom v * (toHom p₀).toRingHom w - 1 with hxdef
    have hx : x ∈ D.prism.ideal := by
      have : x = (u - 1) * ((toHom p₁).toRingHom v * (toHom p₀).toRingHom w) +
          ((toHom p₁).toRingHom v - 1) * (toHom p₀).toRingHom w + ((toHom p₀).toRingHom w - 1) := by rw [hxdef]; ring
      rw [this]
      exact add_mem (add_mem (Ideal.mul_mem_right _ _ hu) (Ideal.mul_mem_right _ _ (hmem p₁ hv))) (hmem p₀ hw1)
    have hxN : x ∈ D.prism.adicIdeal ^ (N + 1) := by
      have : x = (u * (toHom p₁).toRingHom v - (toHom p₀).toRingHom v) * (toHom p₀).toRingHom w := by
        rw [hxdef]; linear_combination hvw
      rw [this]; exact Ideal.mul_mem_right _ _ hN
    have hcx : (toHom p₀₂).toRingHom x - ((toHom p₀₁).toRingHom x + (toHom p₁₂).toRingHom x) =
        (toHom p₀₁).toRingHom x * (toHom p₁₂).toRingHom x := by
      have e {X Y Y' Z : BoundedPrismCat.{u} p} {a : X ⟶ Y} {b : Y ⟶ Z} {a' : X ⟶ Y'} {b' : Y' ⟶ Z} (h : a ≫ b = a' ≫ b') (x : X.obj) :
          (toHom b).toRingHom ((toHom a).toRingHom x) = (toHom b').toRingHom ((toHom a').toRingHom x) :=
        RingHom.congr_fun (hom_comp_eq (𝒪 := ring p) h) x
      have e1 : (toHom p₁₂).toRingHom ((toHom p₀).toRingHom v) * (toHom p₁₂).toRingHom ((toHom p₀).toRingHom w) = 1 := by
        rw [← map_mul, hvw, map_one]
      rw [hxdef]
      simp only [map_sub, map_mul, map_one, hc, e w₀, e w₁, e h₃.w]
      linear_combination (-(toHom p₀₁).toRingHom u * (toHom p₁₂).toRingHom u * (toHom p₁₂).toRingHom ((toHom p₁).toRingHom v) *
        (toHom p₀₁).toRingHom ((toHom p₀).toRingHom w)) * e1
    obtain ⟨y, hy, hyN, hyx⟩ := exists_step hf h₂ h₃ w₀ w₁ hx hxN (by
      rw [hcx, ← (toHom p₀₁).map_adicIdeal_pow]
      have h1 := Ideal.mul_mem_mul (Ideal.mem_map_of_mem (toHom p₀₁).toRingHom hxN) (Ideal.mem_map_of_mem (toHom p₁₂).toRingHom hxN)
      rw [(toHom _).map_adicIdeal_pow, (toHom _).map_adicIdeal_pow, ← pow_add] at h1
      rw [(toHom _).map_adicIdeal_pow]
      exact Ideal.pow_le_pow_right (by omega) h1)
    refine ⟨v * (1 + y), ?_, ?_, ?_⟩
    · have : v * (1 + y) - 1 = v - 1 + v * y := by ring
      rw [this]; exact add_mem hv (Ideal.mul_mem_left _ _ hy)
    · have h1 : u * (toHom p₁).toRingHom (v * (1 + y)) - (toHom p₀).toRingHom (v * (1 + y)) =
          -((toHom p₀).toRingHom v * ((toHom p₀).toRingHom y - (toHom p₁).toRingHom y - x)) +
            (toHom p₀).toRingHom v * (x * (toHom p₁).toRingHom y) := by
        rw [hxdef]
        simp only [map_mul, map_add, map_one]
        linear_combination (-u * (toHom p₁).toRingHom v * (1 + (toHom p₁).toRingHom y)) * hvw
      rw [h1]
      refine add_mem (neg_mem (Ideal.mul_mem_left _ _ hyx)) (Ideal.mul_mem_left _ _ ?_)
      have h2 := Ideal.mul_mem_mul hxN (Ideal.mem_map_of_mem (toHom p₁).toRingHom hyN)
      rw [(toHom _).map_adicIdeal_pow, ← pow_add] at h2
      exact Ideal.pow_le_pow_right (by omega) h2
    · have : v * (1 + y) - v = v * y := by ring
      rw [this]; exact Ideal.mul_mem_left _ _ hyN
  choose next h1 h2 h3 using key
  let P (N : ℕ) (v : C.obj) : Prop := v - 1 ∈ C.prism.ideal ∧
    u * (toHom p₁).toRingHom v - (toHom p₀).toRingHom v ∈ D.prism.adicIdeal ^ (N + 1)
  have hP0 : P 0 1 := ⟨by rw [sub_self]; exact zero_mem _, by
    rw [map_one, map_one, mul_one, zero_add, pow_one]; exact Ideal.mem_sup_right hu⟩
  let s : ∀ N, {v : C.obj // P N v} := Nat.rec ⟨1, hP0⟩ fun N v ↦ ⟨next N v.1 v.2.1 v.2.2, h1 .., h2 N v.1 v.2.1 v.2.2⟩
  have := C.isBounded_prism.isAdicComplete
  obtain ⟨L, hL⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem (I := C.prism.adicIdeal) (M := C.obj) (u := fun n ↦ (s n).1)
    fun n ↦ by
      rw [smul_eq_mul, Ideal.mul_top]
      exact Ideal.pow_le_pow_right n.le_succ (h3 n (s n).1 (s n).2.1 (s n).2.2)
  simp only [smul_eq_mul, Ideal.mul_top] at hL
  refine ⟨L, C.mem_ideal_of_forall_exists fun n ↦ ⟨(s n).1 - 1, (s n).2.1, ?_⟩, ?_⟩
  · have : L - 1 - ((s n).1 - 1) = -((s n).1 - L) := by ring
    rw [this]; exact neg_mem (hL n)
  · have hD := D.isBounded_prism.isAdicComplete
    refine (sub_eq_zero.mp (hD.haus' _ fun n ↦ ?_)).symm
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have h4 (g : C ⟶ D) : (toHom g).toRingHom ((s n).1 - L) ∈ D.prism.adicIdeal ^ n := by
      rw [← (toHom g).map_adicIdeal_pow]; exact Ideal.mem_map_of_mem _ (hL n)
    have h5 : u * (toHom p₁).toRingHom L - (toHom p₀).toRingHom L = u * (toHom p₁).toRingHom (s n).1 - (toHom p₀).toRingHom (s n).1 -
        u * (toHom p₁).toRingHom ((s n).1 - L) + (toHom p₀).toRingHom ((s n).1 - L) := by
      rw [map_sub, map_sub]; ring
    rw [h5]
    exact add_mem (sub_mem (Ideal.pow_le_pow_right n.le_succ (s n).2.2) (Ideal.mul_mem_left _ _ (h4 p₁))) (h4 p₀)

end BoundedPrismCat

end TauCeti
