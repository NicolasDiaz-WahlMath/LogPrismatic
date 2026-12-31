/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Finite families of flat ring maps

Let `A → B i` be finitely many flat ring maps such that `A → ∏ B i` is faithfully flat. This is stable under base change. We need
this in terms of ideals: an ideal of `A'` that generates the unit ideal of all `B i ⊗ A'` is the unit ideal.

## Main results

* `TauCeti.faithfullyFlat_pi`: a criterion for `A → ∏ B i` to be faithfully flat.
* `TauCeti.ideal_eq_top_of_isPushout`: base change.

## Tau Ceti

General statements, suitable for Mathlib.
-/

public section

universe u

open CategoryTheory

open scoped TensorProduct

namespace TauCeti

variable {ι : Type} [Finite ι]

/-- A family of flat ring maps `A → B i` such that no proper ideal of `A` generates the unit ideal in all `B i`. -/
theorem faithfullyFlat_pi {A : Type u} [CommRing A] {B : ι → Type u} [∀ i, CommRing (B i)] (f : ∀ i, A →+* B i)
    (hf : ∀ i, (f i).Flat) (h : ∀ J : Ideal A, (∀ i, J.map (f i) = ⊤) → J = ⊤) : (RingHom.pi f).FaithfullyFlat := by
  classical
  have := Fintype.ofFinite ι
  let (i : ι) : Algebra A (B i) := (f i).toAlgebra
  have (i : ι) : Module.Flat A (B i) := hf i
  have h1 : Module.Flat A (∀ i, B i) :=
    (Module.Flat.equiv_iff (DirectSum.linearEquivFunOnFintype A ι B)).mp (Module.Flat.directSum_iff.mpr inferInstance)
  have h2 : Module.FaithfullyFlat A (∀ i, B i) := ⟨fun m hm hm' ↦ hm.ne_top (h m fun i ↦ by
    have h3 : m.map (algebraMap A (∀ i, B i)) = ⊤ := by
      rwa [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at hm'
    have h4 := congrArg (Ideal.map (Pi.evalRingHom B i)) h3
    rwa [Ideal.map_map, Ideal.map_top] at h4)⟩
  exact h2

/-- **Base change of a covering family**, in terms of ideals. -/
theorem ideal_eq_top_of_isPushout {A A' : CommRingCat.{u}} {B B' : ι → CommRingCat.{u}} {f : ∀ i, A ⟶ B i} {g : A ⟶ A'}
    {h : ∀ i, B i ⟶ B' i} {k : ∀ i, A' ⟶ B' i} (sq : ∀ i, IsPushout (f i) g (h i) (k i))
    (hf : (RingHom.pi fun i ↦ (f i).hom).FaithfullyFlat) {J : Ideal A'} (hJ : ∀ i, J.map (k i).hom = ⊤) : J = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  let (i : ι) : Algebra A (B i) := (f i).hom.toAlgebra
  let : Algebra A A' := g.hom.toAlgebra
  have : Module.FaithfullyFlat A (∀ i, B i) := hf
  have h1 (i : ι) : Subsingleton ((A' ⧸ J) ⊗[A] B i) := by
    let a : B i ⟶ CommRingCat.of ((A' ⧸ J) ⊗[A] B i) := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
    let b : A' ⟶ CommRingCat.of ((A' ⧸ J) ⊗[A] B i) :=
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom.comp (Ideal.Quotient.mk J))
    have hab : f i ≫ a = g ≫ b := CommRingCat.hom_ext (RingHom.ext fun x ↦ by
      exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := A' ⧸ J) (B := B i) x).symm)
    have hc : J.map (k i).hom ≤ RingHom.ker ((sq i).desc a b hab).hom := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
      have h2 : ((sq i).desc a b hab).hom ((k i).hom x) = b.hom x :=
        RingHom.congr_fun (congrArg CommRingCat.Hom.hom ((sq i).inr_desc a b hab)) x
      refine RingHom.mem_ker.mpr (h2.trans ?_)
      change (Ideal.Quotient.mk J x) ⊗ₜ[A] (1 : B i) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.zero_tmul]
    rw [hJ i] at hc
    have h3 : (1 : (A' ⧸ J) ⊗[A] B i) = 0 := (map_one _).symm.trans (hc (x := 1) trivial)
    exact subsingleton_of_zero_eq_one h3.symm
  have h2 : Subsingleton ((∀ i, B i) ⊗[A] (A' ⧸ J)) :=
    (TensorProduct.comm A _ _).toEquiv.subsingleton_congr.mpr
      (TensorProduct.piRight A A (A' ⧸ J) fun i ↦ B i).toEquiv.subsingleton
  have h3 : Subsingleton (A' ⧸ J) := (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right A (∀ i, B i)).mp h2
  exact Ideal.Quotient.subsingleton_iff.mp h3

end TauCeti
