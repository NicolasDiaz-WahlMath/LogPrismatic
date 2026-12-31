/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Adic
public import LogPrismatic.Prismatic.Product
public import LogPrismatic.Prismatic.Pushout
public import TauCeti.RingTheory.Prismatic.Category
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# The category of bounded prisms

The category of bounded prisms is `TauCeti.BoundedPrismCat p` in Tau Ceti. A *cover* is a completely faithfully flat map. The
category has pushouts along flat maps, and finite products (`proofs.md`, 5.3 and 5.4).

## Main definitions

* `TauCeti.BoundedPrismCat.ring`, `TauCeti.BoundedPrismCat.quotientRing`: the functors `(A, I) ↦ A` and `(A, I) ↦ A / I`.
* `TauCeti.BoundedPrismCat.adicIdeal`: the ideals `K = (p) + I`. So `(adicIdeal p).level n` is the functor `(A, I) ↦ A / K ^ n`.
* `TauCeti.BoundedPrismCat.isFlat`, `TauCeti.BoundedPrismCat.isCover`: flat maps and covers.
* `TauCeti.BoundedPrismCat.pi`: finite products.

## Main results

* `TauCeti.BoundedPrismCat.exists_isPushout`: pushouts along flat maps.
* `TauCeti.BoundedPrismCat.isAdicCoverClass`: covers satisfy descent modulo the powers of `K`.
* `TauCeti.BoundedPrismCat.isCover_iff`: a flat map is a cover if and only if no proper ideal that contains `K` generates the unit
  ideal.
* `TauCeti.BoundedPrismCat.isLimitPi`: the universal property of the product.

## Tau Ceti

Roadmap PrismaticCohomology, §1.1.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

namespace BoundedPrismCat

variable {p}

/-- The prism structure of an object. -/
abbrev prism (X : BoundedPrismCat.{u} p) : Prism p X.obj := X.obj.prism

theorem isBounded_prism (X : BoundedPrismCat.{u} p) : X.prism.IsBounded := X.property

variable {X Y Z : BoundedPrismCat.{u} p}

/-- The map of prisms that belongs to a morphism. -/
abbrev toHom (f : X ⟶ Y) : Prism.Hom X.prism Y.prism := f.hom

/-- The morphism that belongs to a map of prisms. -/
abbrev homMk (f : Prism.Hom X.prism Y.prism) : X ⟶ Y := ObjectProperty.homMk f

theorem hom_ext {f g : X ⟶ Y} (h : (toHom f).toRingHom = (toHom g).toRingHom) : f = g :=
  ObjectProperty.hom_ext _ (PrismCat.hom_ext h)

theorem toHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : toHom (f ≫ g) = (toHom g).comp (toHom f) := rfl

theorem toRingHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (toHom (f ≫ g)).toRingHom = (toHom g).toRingHom.comp (toHom f).toRingHom := PrismCat.comp_toRingHom f.hom g.hom

variable (p) in
/-- The functor `(A, I) ↦ A`. -/
def ring : BoundedPrismCat.{u} p ⥤ CommRingCat.{u} where
  obj X := .of X.obj
  map f := CommRingCat.ofHom (toHom f).toRingHom
  map_id X := congrArg CommRingCat.ofHom (PrismCat.id_toRingHom X.obj)
  map_comp f g := congrArg CommRingCat.ofHom (toRingHom_comp f g)

instance : (ring.{u} p).Faithful := ⟨fun h ↦ hom_ext (congrArg CommRingCat.Hom.hom h)⟩

variable (p) in
/-- The ideals `K = (p) + I`. -/
def adicIdeal : IdealOn (ring.{u} p) where
  ideal X := X.prism.adicIdeal
  map_ideal f := (toHom f).map_adicIdeal

variable (p) in
/-- The functor `(A, I) ↦ A / I`. -/
def quotientRing : BoundedPrismCat.{u} p ⥤ CommRingCat.{u} where
  obj X := .of (X.obj ⧸ X.prism.ideal)
  map {_ Y} f := CommRingCat.ofHom (Ideal.quotientMap Y.prism.ideal (toHom f).toRingHom
    (Ideal.map_le_iff_le_comap.mp (toHom f).map_ideal_le))
  map_id X := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦
    congrArg (Ideal.Quotient.mk _) (hom_id (𝒪 := ring p) X a)))
  map_comp f g := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦
    congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun (hom_comp (𝒪 := ring p) f g) a).symm))

variable (p) in
/-- Flat maps of bounded prisms. -/
def isFlat : MorphismProperty (BoundedPrismCat.{u} p) := fun _ _ f ↦ (toHom f).IsFlat

variable (p) in
/-- **Covers** of bounded prisms: completely faithfully flat maps. -/
def isCover : MorphismProperty (BoundedPrismCat.{u} p) := fun _ _ f ↦ (toHom f).IsFaithfullyFlat

theorem isFlat_iff_level (f : X ⟶ Y) : isFlat p f ↔ ∀ n, (((adicIdeal p).level n).map f).hom.Flat :=
  (toHom f).isFlat_iff_forall_reduction X.isBounded_prism Y.isBounded_prism

theorem isCover_iff_level (f : X ⟶ Y) : isCover p f ↔ ∀ n, (((adicIdeal p).level n).map f).hom.FaithfullyFlat :=
  (toHom f).isFaithfullyFlat_iff_forall_reduction X.isBounded_prism Y.isBounded_prism

theorem isCover_le_isFlat : isCover.{u} p ≤ isFlat p := fun _ _ f hf ↦
  (isFlat_iff_level f).mpr fun n ↦ ((isCover_iff_level f).mp hf n).flat

instance : (isFlat.{u} p).IsStableUnderComposition := ⟨fun f g hf hg ↦ (isFlat_iff_level _).mpr fun n ↦ by
  rw [Functor.map_comp, CommRingCat.hom_comp]
  exact ((isFlat_iff_level f).mp hf n).comp ((isFlat_iff_level g).mp hg n)⟩

instance : (isCover.{u} p).IsStableUnderComposition := ⟨fun f g hf hg ↦ (isCover_iff_level _).mpr fun n ↦ by
  rw [Functor.map_comp, CommRingCat.hom_comp]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _ ((isCover_iff_level f).mp hf n) ((isCover_iff_level g).mp hg n)⟩

theorem isCover_of_isIso (f : X ⟶ Y) [IsIso f] : isCover p f := (isCover_iff_level f).mpr fun n ↦
  .of_bijective (ConcreteCategory.bijective_of_isIso (((adicIdeal p).level n).map f))

instance : (isCover.{u} p).ContainsIdentities := ⟨fun X ↦ isCover_of_isIso (𝟙 X)⟩

instance : (isFlat.{u} p).ContainsIdentities := ⟨fun X ↦ isCover_le_isFlat _ (isCover_of_isIso (𝟙 X))⟩

instance : (isCover.{u} p).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦ isCover_of_isIso f

instance : (isFlat.{u} p).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦ isCover_le_isFlat _ (isCover_of_isIso f)

/-- A flat map is a cover if and only if no proper ideal that contains `K` generates the unit ideal. -/
theorem isCover_iff (f : X ⟶ Y) : isCover p f ↔ isFlat p f ∧
    ∀ J : Ideal X.obj, X.prism.adicIdeal ≤ J → J.map (toHom f).toRingHom = ⊤ → J = ⊤ :=
  (toHom f).isFaithfullyFlat_iff_forall_ideal X.isBounded_prism Y.isBounded_prism

/-! ### Pushouts -/

/-- **Pushouts along flat maps.** They are preserved by the reductions modulo the powers of `K`. -/
theorem exists_isPushout {X' : BoundedPrismCat.{u} p} (f : X ⟶ Y) (g : X ⟶ X') (hf : isFlat p f) :
    ∃ (B : BoundedPrismCat.{u} p) (h : Y ⟶ B) (i : X' ⟶ B), IsPushout f g h i ∧ isFlat p i ∧ (isCover p f → isCover p i) ∧
      ∀ n, IsPushout (((adicIdeal p).level n).map f) (((adicIdeal p).level n).map g) (((adicIdeal p).level n).map h)
        (((adicIdeal p).level n).map i) := by
  obtain ⟨D, _, _, S, hS, i, j, w, h1, h2⟩ := (toHom f).exists_pushout X.isBounded_prism Y.isBounded_prism X'.isBounded_prism
    (toHom g) hf
  let B := of S hS
  have h3 : ∀ n, IsPushout (((adicIdeal p).level n).map f) (((adicIdeal p).level n).map g)
    (((adicIdeal p).level n).map (homMk (X := Y) (Y := B) i)) (((adicIdeal p).level n).map (homMk (X := X') (Y := B) j)) := h1
  refine ⟨B, homMk i, homMk j, isPushout_of_existsUnique (ObjectProperty.hom_ext _ w) fun T a b hab ↦ ?_,
    (isFlat_iff_level _).mpr fun n ↦ ?_, fun hf ↦ (isCover_iff_level _).mpr fun n ↦ ?_, h3⟩
  · obtain ⟨l, ⟨hl, hl'⟩, hu⟩ := h2 _ _ _ T.prism T.isBounded_prism (toHom a) (toHom b) (congrArg toHom hab)
    exact ⟨homMk l, ⟨ObjectProperty.hom_ext _ hl, ObjectProperty.hom_ext _ hl'⟩, fun m hm ↦ ObjectProperty.hom_ext _
      (hu (toHom m) ⟨congrArg toHom hm.1, congrArg toHom hm.2⟩)⟩
  · have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr RingHom.Flat.isStableUnderBaseChange
    exact MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty RingHom.Flat) (h3 n).flip
      ((isFlat_iff_level f).mp hf n)
  · have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr RingHom.FaithfullyFlat.isStableUnderBaseChange
    exact MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty RingHom.FaithfullyFlat) (h3 n).flip
      ((isCover_iff_level f).mp hf n)

/-- **Covers satisfy descent** modulo the powers of `K`. -/
theorem isAdicCoverClass : IsAdicCoverClass (adicIdeal.{u} p) (isCover p) where
  faithfullyFlat f hf := (isCover_iff_level f).mp hf
  exists_isPushout f g hf := by
    obtain ⟨B, h, i, sq, -, hi, H⟩ := exists_isPushout f g (isCover_le_isFlat _ hf)
    exact ⟨B, h, i, sq, hi hf, H⟩

/-! ### Finite products -/

section Product

variable {ι : Type} [Finite ι] (X : ι → BoundedPrismCat.{u} p)

/-- **The product of finitely many bounded prisms.** -/
noncomputable def pi : BoundedPrismCat.{u} p := of (Prism.pi fun i ↦ (X i).prism) (.pi fun i ↦ (X i).isBounded_prism)

/-- The projections. -/
noncomputable def proj (i : ι) : pi X ⟶ X i := homMk (X := pi X) (Prism.piEval (fun i ↦ (X i).prism) i)

theorem proj_apply (i : ι) (x : ∀ i, (X i).obj) : (toHom (proj X i)).toRingHom x = x i := rfl

variable {X} in
/-- The map into the product with given components. -/
noncomputable def lift {Z : BoundedPrismCat.{u} p} (f : ∀ i, Z ⟶ X i) : Z ⟶ pi X :=
  homMk (Y := pi X) (Prism.piLift fun i ↦ toHom (f i))

@[reassoc (attr := simp)]
theorem lift_proj {Z : BoundedPrismCat.{u} p} (f : ∀ i, Z ⟶ X i) (i : ι) : lift f ≫ proj X i = f i :=
  hom_ext ((toRingHom_comp _ _).trans rfl)

/-- **The universal property of the product.** -/
noncomputable def isLimitPi : IsLimit (Fan.mk (pi X) (proj X)) :=
  Fan.IsLimit.mk _ (fun s ↦ lift s.proj) (fun s i ↦ lift_proj X s.proj i) fun _ _ hm ↦ hom_ext (RingHom.ext fun x ↦ funext fun i ↦
    RingHom.congr_fun ((toRingHom_comp _ _).symm.trans (congrArg (fun k ↦ (toHom k).toRingHom) (hm i))) x)

instance : HasFiniteProducts (BoundedPrismCat.{u} p) := ⟨fun _ ↦ ⟨fun F ↦
  have : HasLimit (Discrete.functor (F.obj ∘ Discrete.mk)) := ⟨⟨_, isLimitPi _⟩⟩
  hasLimit_of_iso Discrete.natIsoFunctor.symm⟩⟩

variable {X} in
theorem isFlat_lift_iff {Z : BoundedPrismCat.{u} p} (f : ∀ i, Z ⟶ X i) : isFlat p (lift f) ↔ ∀ i, isFlat p (f i) :=
  Prism.Hom.isFlat_piLift_iff Z.isBounded_prism (fun i ↦ (X i).isBounded_prism) _

variable {X} in
/-- A family of flat maps defines a cover of the product if and only if no proper ideal that contains `K` generates the unit ideal
in all members of the family. -/
theorem isCover_lift_iff {Z : BoundedPrismCat.{u} p} (f : ∀ i, Z ⟶ X i) : isCover p (lift f) ↔ (∀ i, isFlat p (f i)) ∧
    ∀ J : Ideal Z.obj, Z.prism.adicIdeal ≤ J → (∀ i, J.map (toHom (f i)).toRingHom = ⊤) → J = ⊤ := by
  rw [isCover_iff, isFlat_lift_iff]
  exact and_congr_right' (forall_congr' fun J ↦ imp_congr_right fun _ ↦ imp_congr_left (Prism.Hom.map_piLift_eq_top_iff _ J))

omit X in
/-- A covering family, followed by covers of its members, is a covering family. -/
theorem isCover_lift_comp {X : BoundedPrismCat.{u} p} {Y Z : ι → BoundedPrismCat.{u} p} {f : ∀ i, X ⟶ Y i}
    (hf : isCover p (lift f)) {g : ∀ i, Y i ⟶ Z i} (hg : ∀ i, isCover p (g i)) : isCover p (lift fun i ↦ f i ≫ g i) := by
  rw [isCover_lift_iff] at hf ⊢
  refine ⟨fun i ↦ (isFlat p).comp_mem _ _ (hf.1 i) (isCover_le_isFlat _ (hg i)), fun J hJ h ↦ hf.2 J hJ fun i ↦ ?_⟩
  refine ((isCover_iff _).mp (hg i)).2 _ ((toHom (f i)).map_adicIdeal.ge.trans (Ideal.map_mono hJ)) ?_
  rw [Ideal.map_map, ← toRingHom_comp, h i]

/-- The projections of a product are flat. -/
theorem isFlat_proj (i : ι) : isFlat p (proj X i) :=
  by
  have h : lift (proj X) = 𝟙 _ := (isLimitPi X).hom_ext fun ⟨i⟩ ↦ (lift_proj X _ i).trans (Category.id_comp _).symm
  exact (isFlat_lift_iff _).mp (h ▸ (isFlat p).id_mem _) i

end Product

end BoundedPrismCat

end TauCeti
