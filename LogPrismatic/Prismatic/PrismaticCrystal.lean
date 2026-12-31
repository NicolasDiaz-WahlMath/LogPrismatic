/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.FCrystalDatum
public import LogPrismatic.Crystal.Initial
public import LogPrismatic.Prismatic.Site

/-!
# Prismatic crystals and prismatic F-crystals

Let `U : 𝒞 ⥤ BoundedPrismCat p` be a functor, `X ↦ (A_X, I_X)`, for example the category `𝒫(R)` of bounded prisms over `R`. We apply the general
theory of crystals to the functor `X ↦ A_X` with its Frobenius and the localization `A_X → A_X[1/I_X]` (`proofs.md`, 5.9 to 5.11). The later stages use
the same definitions for categories of log prisms.

## Main definitions

* `BoundedPrismCat.frobenius`: the Frobenius of the functor `(A, I) ↦ A`.
* `BoundedPrismCat.toAwayRing`: the natural map `A → A[1/I]`.
* `PrismaticCrystal U`, `PrismaticVectorBundle U`, `PrismaticFCrystal U`: crystals of modules, of vector bundles, and F-crystals.
* `prismCover U`: the class of maps that become covers of bounded prisms.

## Main results

* `isAdicCoverClass_prismCover`: these maps satisfy descent.
* `PrismaticVectorBundle.cech`, `PrismaticFCrystal.cech`: the Čech description for an object `S` that covers every object.
* `PrismaticFCrystal.eval`: the value at `X` is an F-crystal over the prism `X` in the sense of Tau Ceti.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §§7.1, 7.2, 7.5.
-/

@[expose] public section

universe u v w

open CategoryTheory

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

namespace BoundedPrismCat

variable (p)

/-- The ideals `I` of the prisms `(A, I)`. They are compatible with maps by rigidity. -/
def prismIdeal : IdealOn (ring.{u} p) where
  ideal X := X.prism.ideal
  map_ideal f := (toHom f).map_ideal_eq

instance (X : BoundedPrismCat.{u} p) : Module.Invertible ((ring p).obj X) ((prismIdeal p).ideal X) := X.prism.invertible

/-- The Frobenius `φ : A → A`. -/
noncomputable def frobenius : ring.{u} p ⟶ ring p where
  app X := CommRingCat.ofHom (DeltaRing.frobenius p X.obj)
  naturality _ _ f := CommRingCat.hom_ext (toHom f).comp_frobenius.symm

/-- The functor `(A, I) ↦ A[1/I]`. -/
noncomputable abbrev awayRing : BoundedPrismCat.{u} p ⥤ CommRingCat.{u} := (prismIdeal p).away

/-- The map `A → A[1/I]`. -/
noncomputable abbrev toAwayRing : ring.{u} p ⟶ awayRing p := (prismIdeal p).toAway

theorem toAwayRing_injective (X : BoundedPrismCat.{u} p) : Function.Injective ((toAwayRing p).app X).hom :=
  AwayIdeal.isAwayIdeal.injective AwayIdeal.eq_zero_of_mul_eq_zero

instance : (adicIdeal.{u} p).IsComplete := ⟨fun X ↦ X.isBounded_prism.isAdicComplete⟩

end BoundedPrismCat

open BoundedPrismCat

variable {𝒞 : Type w} [Category.{v} 𝒞] (U : 𝒞 ⥤ BoundedPrismCat.{u} p)

/-- **Prismatic crystals** of modules on `𝒞`. -/
abbrev PrismaticCrystal := Crystal (U ⋙ ring p)

/-- **Prismatic crystals in vector bundles** on `𝒞`. -/
abbrev PrismaticVectorBundle := VectorBundle (U ⋙ ring p)

/-- **Prismatic F-crystals** on `𝒞`: a prismatic crystal in vector bundles `F` with an isomorphism `(φ^* F)[1/I] ≅ F[1/I]`. -/
abbrev PrismaticFCrystal := FCrystal (Functor.whiskerLeft U (frobenius p)) (Functor.whiskerLeft U (toAwayRing p))

/-- The maps of `𝒞` that become covers of bounded prisms. -/
abbrev prismCover : MorphismProperty 𝒞 := (isCover p).inverseImage U

theorem isAdicCoverClass_prismCover [HasFlatPushouts U] : IsAdicCoverClass ((adicIdeal p).restrict U) (prismCover U) where
  faithfullyFlat f hf := (isCover_iff_level (U.map f)).mp hf
  exists_isPushout f g hf := by
    have hf' := isCover_le_isFlat _ hf
    obtain ⟨B, h, i, sq, sq'⟩ := HasFlatPushouts.exists_isPushout (U := U) f g hf'
    obtain ⟨-, h1, h2⟩ := of_isPushout sq' hf'
    exact ⟨B, h, i, sq, h1 hf, h2⟩

theorem isAway_whiskerLeft : ((prismIdeal p).restrict U).IsAway (Functor.whiskerLeft U (toAwayRing p)) := fun X ↦
  (prismIdeal p).isAway_toAway (U.obj X)

section Cech

variable {U} {S : 𝒞} (T : SelfCoproducts (isUnder.self S)) (hS : ∀ X : 𝒞, ∃ (C : 𝒞) (f : X ⟶ C), prismCover U f ∧ isUnder S C)
  [HasFlatPushouts U]

/-- **Čech description of prismatic crystals in vector bundles** (`proofs.md`, 5.9). -/
noncomputable def PrismaticVectorBundle.cech :
    PrismaticVectorBundle U ≌ (T.ring ((isUnder S).ι ⋙ U ⋙ ring p)).VectorBundleDatum :=
  VectorBundle.equivalenceVectorBundleDatum T hS (isAdicCoverClass_prismCover U)

/-- **Čech description of prismatic F-crystals** (`proofs.md`, 5.11). -/
noncomputable def PrismaticFCrystal.cech :
    PrismaticFCrystal U ≌ T.FCrystalDatum (Functor.whiskerLeft (isUnder S).ι (Functor.whiskerLeft U (frobenius p)))
      (Functor.whiskerLeft (isUnder S).ι (Functor.whiskerLeft U (toAwayRing p))) :=
  FCrystal.equivalenceFCrystalDatum T hS (isAdicCoverClass_prismCover U) (isAway_whiskerLeft U) fun X ↦ toAwayRing_injective p (U.obj X)

end Cech

/-- The value of a prismatic F-crystal at `X`: an F-crystal over the prism `(A_X, I_X)`, as defined in Tau Ceti. -/
noncomputable def PrismaticFCrystal.eval (X : 𝒞) : PrismaticFCrystal U ⥤
    Prismatic.FCrystal.OverPrism (DeltaRing.frobenius p (U.obj X).obj) (AwayIdeal (U.obj X).prism.ideal) := FCrystal.eval X

end TauCeti
