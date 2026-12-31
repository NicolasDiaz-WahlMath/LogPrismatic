/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.DeltaRing.EtaleCompletion
public import LogPrismatic.Prismatic.Sheaves
import LogPrismatic.Prismatic.CompletedAlgebra
import Mathlib.RingTheory.Etale.Pi

/-!
# Étale maps of bounded prisms

A map `(A, I) ⟶ (B, J)` of bounded prisms is étale if `A / K ^ n → B / K ^ n B` is étale for all `n`, where `K = (p) + I`. For a bounded
prism `X = (A, I)` the prisms that are étale over `X` form a category, which is equivalent to the category of étale `A / K`-algebras.
So it plays the role of the category of affine étale formal schemes over `Spf A` (`proofs.md`, 8.1).

## Main definitions

* `BoundedPrismCat.isEtale p`: étale maps.
* `EtalePrism X`: the category of étale prisms over `X`, with the functor `EtalePrism.toPrism X` to bounded prisms.

## Main results

* `BoundedPrismCat.isEtale_of_isPushout`, `isEtale_lift`, `isEtale_of_postcomp`: étale maps are stable under pushouts and finite
  products, and maps between étale prisms are étale.
* `BoundedPrismCat.existsUnique_hom_of_isEtale`: maps out of étale prisms are determined by their reductions modulo `K`, which can be
  prescribed.
* `BoundedPrismCat.exists_isEtale`: every étale `A / K`-algebra is the reduction of an étale prism.

## Tau Ceti

[PrismaticCohomologyPartI], §0.28, and Part IV, §8.0a. Tau Ceti has étale maps of schemes, but not of prisms.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

namespace BoundedPrismCat

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- **Étale maps** of bounded prisms: maps with étale reductions modulo the powers of `K = (p) + I`. -/
def isEtale : MorphismProperty (BoundedPrismCat.{u} p) := fun _ _ f ↦ ∀ n, (((adicIdeal p).level n).map f).hom.Etale

variable {X Y Z : BoundedPrismCat.{u} p}

theorem isEtale_iff (f : X ⟶ Y) : isEtale p f ↔ IsAdicallyEtale (toHom f).toRingHom X.prism.adicIdeal Y.prism.adicIdeal :=
  ⟨fun h ↦ ⟨Ideal.map_le_iff_le_comap.mp (toHom f).map_adicIdeal.le, fun n _ ↦ h n⟩,
    fun h n ↦ h.2 n ((adicIdeal p).pow_le_comap f le_rfl)⟩

theorem isEtale_le_isFlat : isEtale.{u} p ≤ isFlat p := fun _ _ f hf ↦
  (isFlat_iff_level f).mpr fun n ↦ (RingHom.Etale.iff_flat_and_formallyUnramified.mp (hf n)).1

theorem isEtale_of_isIso (f : X ⟶ Y) [IsIso f] : isEtale p f := fun n ↦
  .of_bijective (ConcreteCategory.bijective_of_isIso (((adicIdeal p).level n).map f))

instance : (isEtale.{u} p).ContainsIdentities := ⟨fun X ↦ isEtale_of_isIso (𝟙 X)⟩

instance : (isEtale.{u} p).IsStableUnderComposition := ⟨fun f g hf hg n ↦ by
  rw [Functor.map_comp, CommRingCat.hom_comp]
  exact RingHom.Etale.stableUnderComposition _ _ (hf n) (hg n)⟩

instance : (isEtale.{u} p).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦ isEtale_of_isIso f

/-- Étale maps are stable under pushouts. -/
theorem isEtale_of_isPushout {X' B : BoundedPrismCat.{u} p} {f : X ⟶ Y} {g : X ⟶ X'} {h : Y ⟶ B} {i : X' ⟶ B}
    (sq : IsPushout f g h i) (hf : isEtale p f) : isEtale p i := fun n ↦ by
  have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr RingHom.Etale.isStableUnderBaseChange
  exact MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty RingHom.Etale)
    ((of_isPushout sq (isEtale_le_isFlat _ hf)).2.2 n).flip (hf n)

/-- If `f` and `f ≫ g` are étale, then so is `g`. -/
theorem isEtale_of_postcomp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : isEtale p f) (hfg : isEtale p (f ≫ g)) : isEtale p g := fun n ↦ by
  have h1 := hf n
  have h2 := hfg n
  rw [Functor.map_comp, CommRingCat.hom_comp] at h2
  algebraize [(((adicIdeal p).level n).map f).hom, (((adicIdeal p).level n).map g).hom,
    (((adicIdeal p).level n).map g).hom.comp (((adicIdeal p).level n).map f).hom]
  exact Algebra.Etale.of_restrictScalars (((adicIdeal p).level n).obj X) (((adicIdeal p).level n).obj Y) (((adicIdeal p).level n).obj Z)

/-- A finite product of étale prisms is étale. -/
theorem isEtale_lift {ι : Type} [Finite ι] {Y : ι → BoundedPrismCat.{u} p} {f : ∀ i, X ⟶ Y i} (hf : ∀ i, isEtale p (f i)) :
    isEtale p (lift f) := fun n ↦ by
  have h1 : Function.Bijective fun (y : ((adicIdeal p).level n).obj (pi Y)) i ↦ (((adicIdeal p).level n).map (proj Y i)).hom y :=
    OModule.commutesWithProducts_level (adicIdeal p) n (commutesWithProducts_ring (U := 𝟭 _)) (proj Y) ⟨isLimitPi Y⟩
  have h2 : (RingHom.pi fun i ↦ (((adicIdeal p).level n).map (f i)).hom).Etale := by
    let (i : ι) := (((adicIdeal p).level n).map (f i)).hom.toAlgebra
    have (i : ι) : Algebra.Etale (((adicIdeal p).level n).obj X) (((adicIdeal p).level n).obj (Y i)) := hf i n
    exact (RingHom.etale_algebraMap (R := ((adicIdeal p).level n).obj X) (S := ∀ i, ((adicIdeal p).level n).obj (Y i))).mpr
      inferInstance
  let e := RingEquiv.ofBijective (RingHom.pi fun i ↦ (((adicIdeal p).level n).map (proj Y i)).hom) h1
  have h3 : (((adicIdeal p).level n).map (lift f)).hom = e.symm.toRingHom.comp
      (RingHom.pi fun i ↦ (((adicIdeal p).level n).map (f i)).hom) := RingHom.ext fun x ↦ e.injective (by
    refine Eq.trans (funext fun i ↦ ?_) (e.apply_symm_apply _).symm
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom ((((adicIdeal p).level n).map_comp _ _).symm.trans
      (congrArg ((adicIdeal p).level n).map (lift_proj Y f i)))) x)
  rw [h3]
  exact RingHom.Etale.stableUnderComposition _ _ h2 (.of_bijective e.symm.bijective)

/-- **Maps out of étale prisms** (`proofs.md`, 8.1 (b)): they are determined by their restriction to `X` and by their reductions
modulo `K`. -/
theorem existsUnique_hom_of_isEtale {f : X ⟶ Y} (hf : isEtale p f) (t : X ⟶ Z)
    (g₀ : Y.obj ⧸ Y.prism.adicIdeal →+* Z.obj ⧸ Z.prism.adicIdeal)
    (h : ∀ x, g₀ (Ideal.Quotient.mk _ ((toHom f).toRingHom x)) = Ideal.Quotient.mk _ ((toHom t).toRingHom x)) :
    ∃! g : Y ⟶ Z, f ≫ g = t ∧ ∀ y, Ideal.Quotient.mk _ ((toHom g).toRingHom y) = g₀ (Ideal.Quotient.mk _ y) := by
  have hf' := (isEtale_iff f).mp hf
  have hZ : IsAdicComplete Z.prism.adicIdeal Z.obj := Z.isBounded_prism.isAdicComplete
  have hp : (p : Z.obj) ∈ Z.prism.adicIdeal := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hK : ∀ y ∈ Y.prism.adicIdeal, (g₀.comp (Ideal.Quotient.mk _)) y = 0 := fun y hy ↦ by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]
  obtain ⟨g, hg, hg'⟩ := hf'.exists_lift (isCompleteKernelFiltration_pow (L := Z.prism.adicIdeal)) (toHom t).toRingHom
    (g₀.comp (Ideal.Quotient.mk _)) (RingHom.ext h) hK
  have hgK : Y.prism.adicIdeal ≤ Z.prism.adicIdeal.comap g := fun y hy ↦
    Ideal.Quotient.eq_zero_iff_mem (I := Z.prism.adicIdeal).mp ((RingHom.congr_fun hg' y).trans (hK y hy))
  have hδ : DeltaRing.IsDeltaMap p g := hf'.isDeltaMap (toHom f).isDeltaMap hp (hg ▸ (toHom t).isDeltaMap) hgK
  let k : Y ⟶ Z := homMk ⟨g, hδ, by rw [← (toHom f).map_ideal_eq, Ideal.map_map, hg, (toHom t).map_ideal_eq]⟩
  refine ⟨k, ⟨hom_ext ((toRingHom_comp f k).trans hg), fun y ↦ RingHom.congr_fun hg' y⟩, fun k' ⟨h1, h2⟩ ↦ hom_ext ?_⟩
  refine hf'.hom_ext (isCompleteKernelFiltration_pow (L := Z.prism.adicIdeal)) ?_ (RingHom.ext fun y ↦
    (h2 y).trans (RingHom.congr_fun hg' y).symm) fun y hy ↦ (h2 y).trans (hK y hy)
  exact (toRingHom_comp f k').symm.trans ((congrArg (fun k ↦ (toHom k).toRingHom) h1).trans hg.symm)

/-- **Étale prisms over `(A, I)` from étale `A / K`-algebras** (`proofs.md`, 8.1 (c)). -/
theorem exists_isEtale (X : BoundedPrismCat.{u} p) (E : Type u) [CommRing E] [Algebra (X.obj ⧸ X.prism.adicIdeal) E]
    [Algebra.Etale (X.obj ⧸ X.prism.adicIdeal) E] : ∃ (Y : BoundedPrismCat.{u} p) (f : X ⟶ Y), isEtale p f ∧
      ∃ e : Y.obj ⧸ Y.prism.adicIdeal ≃+* E, ∀ x, e (Ideal.Quotient.mk _ ((toHom f).toRingHom x)) =
        algebraMap (X.obj ⧸ X.prism.adicIdeal) E (Ideal.Quotient.mk _ x) := by
  obtain ⟨D, _, f, hD, hf, e, he⟩ := exists_isAdicallyEtale X.prism.fg_adicIdeal E
  have hp : (p : D) ∈ X.prism.adicIdeal.map f := by
    rw [← map_natCast f]; exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  obtain ⟨_, hδ⟩ := hf.exists_deltaRing hp
  let := f.toAlgebra
  have hf₁ (n : ℕ) : (Ideal.quotientMap ((X.prism.adicIdeal ^ n).map f) f Ideal.le_comap_map).Etale := by
    have h1 : ∀ (I : Ideal D) (_ : I = X.prism.adicIdeal.map f ^ n) (h : X.prism.adicIdeal ^ n ≤ I.comap f),
        (Ideal.quotientMap I f h).Etale := by
      rintro _ rfl h; exact hf.2 n h
    exact h1 _ (Ideal.map_pow _ _ _) _
  obtain ⟨T, _, _, S, hS, i, q, -, -, hqi, hq, -⟩ := Prism.exists_completion (E := D) X.isBounded_prism hδ fun n ↦
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp (hf₁ n)).1
  have hqn (n : ℕ) : Function.Bijective (Ideal.quotientMap (S.adicIdeal ^ n) q (hq n).1.ge) := by
    refine ⟨Ideal.quotientMap_injective' (hq n).1.le, fun d ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
    obtain ⟨e, he⟩ := (hq n).2 d
    exact ⟨Ideal.Quotient.mk _ e, (Ideal.Quotient.eq.mpr he).symm⟩
  let Y := of S hS
  refine ⟨Y, homMk i, fun n ↦ ?_, ?_⟩
  · have h1 : (((adicIdeal p).level n).map (homMk (X := X) (Y := Y) i)).hom = (Ideal.quotientMap (S.adicIdeal ^ n) q (hq n).1.ge).comp
        (Ideal.quotientMap _ f Ideal.le_comap_map) :=
      Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ congrArg (Ideal.Quotient.mk (S.adicIdeal ^ n)) (RingHom.congr_fun hqi x).symm)
    rw [h1]
    exact RingHom.Etale.stableUnderComposition _ _ (hf₁ n) (.of_bijective (hqn n))
  · have h1 : S.adicIdeal.comap q = X.prism.adicIdeal.map f := by
      have h1 := (hq 1).1
      rw [pow_one, pow_one] at h1
      exact h1
    let e' := RingEquiv.ofBijective (Ideal.quotientMap S.adicIdeal q h1.ge) ⟨Ideal.quotientMap_injective' h1.le, fun d ↦ by
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
      obtain ⟨e, he⟩ := (hq 1).2 d
      exact ⟨Ideal.Quotient.mk _ e, (Ideal.Quotient.eq.mpr (by rwa [pow_one] at he)).symm⟩⟩
    refine ⟨e'.symm.trans e, fun x ↦ ?_⟩
    rw [RingEquiv.trans_apply, ← he]
    refine congrArg e (e'.injective ?_)
    rw [e'.apply_symm_apply]
    exact congrArg (Ideal.Quotient.mk S.adicIdeal) (RingHom.congr_fun hqi x).symm

end BoundedPrismCat

open BoundedPrismCat

variable {p : ℕ} [Fact p.Prime]

/-- The condition on a bounded prism over `X` that it is étale. -/
def BoundedPrismCat.isEtaleOver (X : BoundedPrismCat.{u} p) : ObjectProperty (Under X) := fun Y ↦ isEtale p Y.hom

/-- **The category `E(A, I)`** of the bounded prisms that are étale over `X = (A, I)`, with all maps over `X`. -/
abbrev EtalePrism (X : BoundedPrismCat.{u} p) : Type (u + 1) :=
  (isEtaleOver X).FullSubcategory

namespace EtalePrism

variable (X : BoundedPrismCat.{u} p)

/-- The functor from étale prisms over `X` to bounded prisms. -/
abbrev toPrism : EtalePrism X ⥤ BoundedPrismCat.{u} p := ObjectProperty.ι _ ⋙ Under.forget X

variable {X}

/-- The structure map of an étale prism over `X`. -/
abbrev str (B : EtalePrism X) : X ⟶ (toPrism X).obj B := B.obj.hom

theorem isEtale_str (B : EtalePrism X) : isEtale p B.str := B.property

/-- The object given by an étale map. -/
abbrev mk {B : BoundedPrismCat.{u} p} (f : X ⟶ B) (hf : isEtale p f) : EtalePrism X := ⟨Under.mk f, hf⟩

/-- The object `X` of `E(X)`. -/
abbrev self (X : BoundedPrismCat.{u} p) : EtalePrism X := mk (𝟙 X) ((isEtale p).id_mem X)

/-- A map of prisms over `X`. -/
abbrev homMk {B C : EtalePrism X} (f : (toPrism X).obj B ⟶ (toPrism X).obj C) (w : B.str ≫ f = C.str) : B ⟶ C :=
  ObjectProperty.homMk (Under.homMk f w)

@[simp]
theorem str_map {B C : EtalePrism X} (f : B ⟶ C) : B.str ≫ (toPrism X).map f = C.str := Under.w f.hom

@[simp]
theorem str_map_assoc {B C : EtalePrism X} (f : B ⟶ C) {Z : BoundedPrismCat.{u} p} (h : (toPrism X).obj C ⟶ Z) :
    B.str ≫ (toPrism X).map f ≫ h = C.str ≫ h := by rw [← str_map f, Category.assoc]

theorem hom_ext {B C : EtalePrism X} {f g : B ⟶ C} (h : (toPrism X).map f = (toPrism X).map g) : f = g :=
  (toPrism X).map_injective h

/-- Every object receives a map from `X`. -/
abbrev fromSelf (B : EtalePrism X) : self X ⟶ B := homMk B.str (Category.id_comp _)

theorem self_hom_ext {B : EtalePrism X} (f g : self X ⟶ B) : f = g :=
  hom_ext ((Category.id_comp _).symm.trans ((str_map f).trans ((str_map g).symm.trans (Category.id_comp _))))

/-- Maps between étale prisms are étale. -/
theorem isEtale_map {B C : EtalePrism X} (f : B ⟶ C) : isEtale p ((toPrism X).map f) :=
  isEtale_of_postcomp B.isEtale_str ((str_map f).symm ▸ C.isEtale_str)

theorem isFlat_map {B C : EtalePrism X} (f : B ⟶ C) : isFlat p ((toPrism X).map f) := isEtale_le_isFlat _ (isEtale_map f)

variable (X) in
instance : HasFlatPushouts (toPrism X) := ⟨fun {B C B'} f g hf ↦ by
  obtain ⟨D, h, i, sq, -⟩ := exists_isPushout ((toPrism X).map f) ((toPrism X).map g) hf
  let D' : EtalePrism X := mk (B'.str ≫ i) ((isEtale p).comp_mem _ _ B'.isEtale_str (isEtale_of_isPushout sq (isEtale_map f)))
  have hh : C.str ≫ h = B'.str ≫ i := by rw [← str_map f, ← str_map g, Category.assoc, Category.assoc, sq.w]
  refine ⟨D', homMk h hh, homMk i rfl, isPushout_of_existsUnique (hom_ext sq.w) fun T a b hab ↦ ?_, sq⟩
  have w : (toPrism X).map f ≫ (toPrism X).map a = (toPrism X).map g ≫ (toPrism X).map b := by
    rw [← Functor.map_comp, hab, Functor.map_comp]
  refine ⟨homMk (sq.desc _ _ w) ((Category.assoc _ _ _).trans ((congrArg (B'.str ≫ ·) (sq.inr_desc _ _ w)).trans (str_map b))),
    ⟨hom_ext (sq.inl_desc _ _ w), hom_ext (sq.inr_desc _ _ w)⟩, fun k ⟨h1, h2⟩ ↦ hom_ext (sq.hom_ext ?_ ?_)⟩
  · exact (congrArg (toPrism X).map h1).trans (sq.inl_desc _ _ w).symm
  · exact (congrArg (toPrism X).map h2).trans (sq.inr_desc _ _ w).symm⟩

section Product

variable {ι : Type} [Finite ι] (B : ι → EtalePrism X)

/-- The product of finitely many étale prisms. -/
noncomputable abbrev pi : EtalePrism X := mk (BoundedPrismCat.lift fun i ↦ (B i).str) (isEtale_lift fun i ↦ (B i).isEtale_str)

/-- The projections. -/
noncomputable abbrev proj (i : ι) : pi B ⟶ B i := homMk (BoundedPrismCat.proj _ i) (BoundedPrismCat.lift_proj _ _ i)

/-- **The universal property of the product.** -/
noncomputable def isLimitPi : IsLimit (Fan.mk (pi B) (proj B)) :=
  Fan.IsLimit.mk _ (fun s ↦ homMk (BoundedPrismCat.lift fun i ↦ (toPrism X).map (s.proj i))
      (Fan.IsLimit.hom_ext (BoundedPrismCat.isLimitPi fun i ↦ (toPrism X).obj (B i)) _ _ fun i ↦
        (Category.assoc _ _ _).trans ((congrArg (s.pt.str ≫ ·) (BoundedPrismCat.lift_proj _ _ i)).trans
          ((str_map (s.proj i)).trans (BoundedPrismCat.lift_proj (fun i ↦ (toPrism X).obj (B i)) (fun i ↦ (B i).str) i).symm))))
    (fun _s i ↦ hom_ext (BoundedPrismCat.lift_proj _ _ i)) fun s _m hm ↦
      hom_ext (Fan.IsLimit.hom_ext (BoundedPrismCat.isLimitPi fun i ↦ (toPrism X).obj (B i)) _ _ fun i ↦
        (congrArg (toPrism X).map (hm i)).trans
          (BoundedPrismCat.lift_proj (fun i ↦ (toPrism X).obj (B i)) (fun i ↦ (toPrism X).map (s.proj i)) i).symm)

end Product

variable (X)

instance : HasFiniteProducts (EtalePrism X) := ⟨fun _ ↦ ⟨fun F ↦
  have : HasLimit (Discrete.functor (F.obj ∘ Discrete.mk)) := ⟨⟨_, isLimitPi _⟩⟩
  hasLimit_of_iso Discrete.natIsoFunctor.symm⟩⟩

instance : PreservesFiniteProducts (toPrism X) := ⟨fun n ↦ ⟨fun {K} ↦ by
  have : PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk)) (toPrism X) :=
    preservesLimit_of_preserves_limit_cone (isLimitPi _) (isLimitMapConeFanMkEquiv _ _ _ |>.symm (BoundedPrismCat.isLimitPi _))
  exact preservesLimit_of_iso_diagram _ Discrete.natIsoFunctor.symm⟩⟩

end EtalePrism

end TauCeti
