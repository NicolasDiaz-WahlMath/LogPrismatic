/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.PrismaticCrystal
public import LogPrismatic.Prismatic.PrismsOver
public import TauCeti.RingTheory.Prismatic.Crystalline
import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Categories of prisms with an initial object

The prism `(ℤ_p, (p))` is an initial object of `𝒫(𝔽_p)`, and a bounded prism `(A, I)` is an initial object of the relative category
`𝒫((A/I) / A)`. So the prismatic F-crystals on these categories are the F-crystals over one prism (`proofs.md`, 5.12).

## Main definitions

* `PrismsOver.padicInt`: the prism `(ℤ_p, (p))` over `𝔽_p`.
* `RelativePrismsOver.base`: the prism `(A, I)` over itself.

## Main results

* `PrismsOver.isInitialPadicInt`, `RelativePrismsOver.isInitialBase`.
* `isEquivalence_eval_padicInt`, `isEquivalence_eval_base`: F-crystals on these categories are Tau Ceti's F-crystals over the initial prism.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.5.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat

variable {p : ℕ} [Fact p.Prime]

/-! ### Maps out of the `p`-adic integers -/

/-- Two ring maps from `ℤ_p` to a ring that is Hausdorff for an ideal that contains `p` are equal. -/
theorem ringHom_padicInt_ext {A : Type*} [CommRing A] {I : Ideal A} [IsHausdorff I A] (hp : (p : A) ∈ I) (f g : ℤ_[p] →+* A) : f = g := by
  refine RingHom.ext fun x ↦ sub_eq_zero.mp (IsHausdorff.haus ‹_› _ fun n ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec n x)
  have h (k : ℤ_[p] →+* A) : k x = k y * p ^ n + (x.appr n : A) := by
    rw [← map_natCast k p, ← map_pow, ← map_mul, hy, map_sub, map_natCast, sub_add_cancel]
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, h f, h g, add_sub_add_right_eq_sub, ← sub_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hp n)

/-- The map from `ℤ / n` to a ring in which `n = 0`. -/
noncomputable def zmodRingHom {R : Type*} [CommRing R] {n : ℕ} (h : (n : R) = 0) : ZMod n →+* R :=
  have := ringChar.charP R
  ZMod.castHom (ringChar.dvd h) R

/-- A ring that is complete for an ideal that contains `p` has a map from `ℤ_p`. -/
theorem nonempty_ringHom_padicInt {A : Type*} [CommRing A] {I : Ideal A} [IsAdicComplete I A] (hp : (p : A) ∈ I) :
    Nonempty (ℤ_[p] →+* A) := by
  have h (n : ℕ) : ((p ^ n : ℕ) : A ⧸ I ^ n) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (I ^ n)), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
    exact Ideal.pow_mem_pow hp n
  exact ⟨IsAdicComplete.liftRingHom I (fun n ↦ (zmodRingHom (h n)).comp (PadicInt.toZModPow n)) fun {m n} hle ↦ by
    rw [← PadicInt.zmod_cast_comp_toZModPow m n hle, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
    exact congrArg (fun k : ZMod (p ^ n) →+* A ⧸ I ^ m ↦ k.comp (PadicInt.toZModPow n)) (Subsingleton.elim _ _)⟩

namespace PrismsOver

/-- The prism `(ℤ_p, (p))` over `𝔽_p`. -/
noncomputable def padicInt : PrismsOver p (.of (ZMod p)) :=
  StructuredArrow.mk (Y := BoundedPrismCat.of Prism.padicInt Prism.isBounded_padicInt) (CommRingCat.ofHom (zmodRingHom (by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    change (p : ℤ_[p]) ∈ Prism.padicInt.ideal
    rw [Prism.padicInt_ideal]
    exact Ideal.mem_span_singleton_self _)))

variable (X : PrismsOver p (.of (ZMod p)))

theorem natCast_mem_ideal : (p : X.right.obj) ∈ X.right.prism.ideal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  refine (map_natCast X.hom.hom p).symm.trans ?_
  change X.hom.hom ((p : ℕ) : ZMod p) = 0
  rw [ZMod.natCast_self, map_zero]

/-- The objects of `𝒫(𝔽_p)` are crystalline prisms. -/
theorem isCrystalline : X.right.prism.IsCrystalline := by
  refine (Prism.isCrystalline_iff _).mpr (Eq.symm ?_)
  refine DeltaRing.eq_of_le_of_natCast_mem_sup_map_frobenius (p := p) ?_ X.right.prism.ideal_le_jacobson X.right.prism.natCast_mem_jacobson
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  exact (Ideal.span_singleton_le_iff_mem _).mpr X.natCast_mem_ideal

/-- There is exactly one map from `(ℤ_p, (p))` to a prism over `𝔽_p`. -/
theorem nonempty_unique_hom : Nonempty (Unique (Prism.Hom Prism.padicInt X.right.prism)) := by
  have h1 := X.isCrystalline.isAdicComplete
  have hp := Ideal.mem_span_singleton_self (p : X.right.obj)
  obtain ⟨f⟩ := nonempty_ringHom_padicInt hp
  refine ⟨⟨⟨f, (DeltaRing.isDeltaMap_iff_comp_frobenius X.isCrystalline.isRegular_natCast f).mpr (ringHom_padicInt_ext hp _ _), ?_⟩⟩,
    fun _ ↦ Prism.Hom.ext (ringHom_padicInt_ext hp _ _)⟩
  rw [Prism.padicInt_ideal, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem]
  exact X.natCast_mem_ideal

/-- **`(ℤ_p, (p))` is an initial object of `𝒫(𝔽_p)`.** -/
noncomputable def isInitialPadicInt : IsInitial (padicInt (p := p)) :=
  IsInitial.ofUniqueHom (fun X ↦ StructuredArrow.homMk (BoundedPrismCat.homMk (X := padicInt.right) X.nonempty_unique_hom.some.default)
    (CommRingCat.hom_ext (Subsingleton.elim (α := ZMod p →+* _) _ _))) fun X _ ↦ StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
      (@Subsingleton.elim _ X.nonempty_unique_hom.some.instSubsingleton _ _))

end PrismsOver

/-- **Prismatic crystals in vector bundles on `𝒫(𝔽_p)`** are finite projective `ℤ_p`-modules. -/
theorem isEquivalence_eval_vectorBundle_padicInt :
    (VectorBundle.eval (𝒪 := PrismsOver.toPrism p (.of (ZMod p)) ⋙ ring p) PrismsOver.padicInt).IsEquivalence :=
  VectorBundle.isEquivalence_eval PrismsOver.isInitialPadicInt

/-- **Prismatic F-crystals on `𝒫(𝔽_p)`** are Tau Ceti's F-crystals over the prism `(ℤ_p, (p))`. -/
theorem isEquivalence_eval_padicInt :
    (PrismaticFCrystal.eval (PrismsOver.toPrism p (.of (ZMod p))) PrismsOver.padicInt).IsEquivalence :=
  FCrystal.isEquivalence_eval PrismsOver.isInitialPadicInt

/-- The Frobenius of the initial prism of `𝒫(𝔽_p)` is the identity. So an F-crystal is a finite free `ℤ_p`-module with an automorphism of
`M[1/p]`. -/
theorem frobenius_padicInt_right : DeltaRing.frobenius p (PrismsOver.padicInt (p := p)).right.obj = RingHom.id ℤ_[p] := frobenius_padicInt

namespace RelativePrismsOver

variable (A : BoundedPrismCat.{u} p)

/-- The relative category `𝒫((A/I) / A)`. -/
abbrev Base := RelativePrismsOver (Under.mk (𝟙 ((quotientRing p).obj A)))

/-- The prism `(A, I)` over itself. -/
noncomputable def base : Base A := StructuredArrow.mk (Y := Under.mk (𝟙 A)) (Under.homMk (𝟙 _) (by
  change 𝟙 _ ≫ 𝟙 _ = (quotientRing p).map (𝟙 A)
  rw [(quotientRing p).map_id, Category.comp_id]))

/-- **`(A, I)` is an initial object of `𝒫((A/I) / A)`.** -/
noncomputable def isInitialBase : IsInitial (base A) :=
  IsInitial.ofUniqueHom (fun X ↦ StructuredArrow.homMk (Under.homMk X.right.hom (Category.id_comp _)) (Under.UnderMorphism.ext (by
    have h := Under.w X.hom
    exact (Category.id_comp _).trans (h.symm.trans (Category.id_comp _)))))
    fun X m ↦ StructuredArrow.hom_ext _ _ (Under.UnderMorphism.ext ((Category.id_comp _).symm.trans (Under.w m.right)))

end RelativePrismsOver

/-- **Prismatic F-crystals on `𝒫((A/I) / A)`** are Tau Ceti's F-crystals over the prism `(A, I)`. -/
theorem isEquivalence_eval_base (A : BoundedPrismCat.{u} p) :
    (PrismaticFCrystal.eval (RelativePrismsOver.toPrism (Under.mk (𝟙 ((quotientRing p).obj A)))) (RelativePrismsOver.base A)).IsEquivalence :=
  FCrystal.isEquivalence_eval (RelativePrismsOver.isInitialBase A)

end TauCeti
