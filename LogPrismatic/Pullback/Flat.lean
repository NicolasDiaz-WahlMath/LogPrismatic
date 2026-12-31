/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Pullback.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent

/-!
# Exactness and finiteness of the pullback

The pullback along `f : A →+* B` preserves surjections and finiteness. If `f` is flat, it is exact. If `f` is faithfully flat, it
reflects exactness, isomorphisms, and finiteness conditions.

Flatness is expressed by `[Module.Flat A (Along f)]` and `[Module.FaithfullyFlat A (Along f)]`,
which are `f.Flat` and `f.FaithfullyFlat`.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2. The file contains only what is needed for descent.
-/

@[expose] public section

namespace TauCeti

namespace Pullback

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
variable {M N P : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P]

/-! ### Exactness -/

theorem map_surjective {l : M →ₗ[A] N} (hl : Function.Surjective l) :
    Function.Surjective (map f l) := by
  rw [coe_map_eq_lTensor]
  exact LinearMap.lTensor_surjective _ hl

theorem map_exact_of_surjective {l : M →ₗ[A] N} {l' : N →ₗ[A] P} (h : Function.Exact l l')
    (hl' : Function.Surjective l') : Function.Exact (map f l) (map f l') := by
  rw [coe_map_eq_lTensor, coe_map_eq_lTensor]
  exact lTensor_exact _ h hl'

section Flat

variable [Module.Flat A (Along f)]

theorem map_injective {l : M →ₗ[A] N} (hl : Function.Injective l) :
    Function.Injective (map f l) := by
  rw [coe_map_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ hl

theorem map_exact {l : M →ₗ[A] N} {l' : N →ₗ[A] P} (h : Function.Exact l l') :
    Function.Exact (map f l) (map f l') := by
  rw [coe_map_eq_lTensor, coe_map_eq_lTensor]
  exact Module.Flat.lTensor_exact _ h

end Flat

section FaithfullyFlat

variable [Module.FaithfullyFlat A (Along f)]

theorem map_exact_iff {l : M →ₗ[A] N} {l' : N →ₗ[A] P} :
    Function.Exact (map f l) (map f l') ↔ Function.Exact l l' := by
  rw [coe_map_eq_lTensor, coe_map_eq_lTensor]
  exact Module.FaithfullyFlat.lTensor_exact_iff_exact A _ l l'

theorem map_injective_iff {l : M →ₗ[A] N} :
    Function.Injective (map f l) ↔ Function.Injective l := by
  rw [coe_map_eq_lTensor]
  exact Module.FaithfullyFlat.lTensor_injective_iff_injective A _ l

theorem map_surjective_iff {l : M →ₗ[A] N} :
    Function.Surjective (map f l) ↔ Function.Surjective l := by
  rw [coe_map_eq_lTensor]
  exact Module.FaithfullyFlat.lTensor_surjective_iff_surjective A _ l

theorem map_bijective_iff {l : M →ₗ[A] N} :
    Function.Bijective (map f l) ↔ Function.Bijective l :=
  and_congr (map_injective_iff f) (map_surjective_iff f)

theorem mk_injective : Function.Injective (mk f M) :=
  Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := Along f) M

theorem map_eq_zero_iff {l : M →ₗ[A] N} : map f l = 0 ↔ l = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero f⟩
  ext m
  apply mk_injective f
  rw [← map_mk, h]
  simp

theorem subsingleton_iff : Subsingleton (Pullback f M) ↔ Subsingleton M :=
  Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right A (Along f)

end FaithfullyFlat

/-! ### Finiteness -/

instance [Module.Finite A M] : Module.Finite B (Pullback f M) :=
  inferInstanceAs (Module.Finite (Along f) (TensorProduct A (Along f) M))

instance [Module.FinitePresentation A M] : Module.FinitePresentation B (Pullback f M) :=
  inferInstanceAs (Module.FinitePresentation (Along f) (TensorProduct A (Along f) M))

instance [Module.Projective A M] : Module.Projective B (Pullback f M) :=
  inferInstanceAs (Module.Projective (Along f) (TensorProduct A (Along f) M))

instance [Module.Free A M] : Module.Free B (Pullback f M) :=
  inferInstanceAs (Module.Free (Along f) (TensorProduct A (Along f) M))

instance [Module.Flat A M] : Module.Flat B (Pullback f M) :=
  inferInstanceAs (Module.Flat (Along f) (TensorProduct A (Along f) M))

theorem finite_of_faithfullyFlat [Module.FaithfullyFlat A (Along f)]
    [h : Module.Finite B (Pullback f M)] : Module.Finite A M :=
  haveI : Module.Finite (Along f) (TensorProduct A (Along f) M) := h
  .of_finite_tensorProduct_of_faithfullyFlat (Along f)

theorem finitePresentation_of_faithfullyFlat [Module.FaithfullyFlat A (Along f)]
    [h : Module.FinitePresentation B (Pullback f M)] : Module.FinitePresentation A M := by
  have : Module.Finite A M := finite_of_faithfullyFlat f
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A M
  refine Module.finitePresentation_of_surjective π hπ (Module.Finite.iff_fg.mp ?_)
  have hK : (map f π).ker.FG := Module.FinitePresentation.fg_ker _ (map_surjective f hπ)
  rw [(map_exact f (LinearMap.exact_subtype_ker_map π)).linearMap_ker_eq] at hK
  have : Module.Finite B (Pullback f π.ker) :=
    haveI := Module.Finite.iff_fg.mpr hK
    .equiv (LinearEquiv.ofInjective _ (map_injective f π.ker.subtype_injective)).symm
  exact finite_of_faithfullyFlat f

end Pullback

end TauCeti
