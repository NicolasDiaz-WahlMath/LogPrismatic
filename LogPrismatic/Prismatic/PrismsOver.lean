/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Site
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Over

/-!
# The prismatic site of a ring

Let `R` be a ring. The category `𝒫(R)` consists of the bounded prisms `(A, I)` with a ring map `R → A / I`. The *absolute prismatic
site* of `R` is its opposite, with the flat topology. For a bounded prism `A` and an `A / I`-algebra `R` the *relative* category
`𝒫(R / A)` consists of the bounded prisms `B` over `A` with a map of `A / I`-algebras `R → B / I B`. This is `proofs.md`, 5.5 (a).

## Main definitions

* `TauCeti.PrismsOver p R`, `TauCeti.RelativePrismsOver R`: the two categories.
* `TauCeti.PrismsOver.toPrism`, `TauCeti.RelativePrismsOver.toPrism`: the functors to bounded prisms.
* `TauCeti.PrismsOver.restrict`: the functor `𝒫(R') ⥤ 𝒫(R)` for a ring map `R → R'`.
* `TauCeti.PrismsOver.ring`, `TauCeti.PrismsOver.ideal`, `TauCeti.PrismsOver.structureMap`, `TauCeti.PrismsOver.ringHom`: the
  data of objects and maps.
* `TauCeti.PrismsOver.pi`, `TauCeti.PrismsOver.proj`, `TauCeti.PrismsOver.lift`: finite products, with `TauCeti.PrismsOver.isLimitPi`.

## Main results

* Both categories have finite products and pushouts along flat maps, which are preserved by the functor to bounded prisms.
  So `flatTopology (PrismsOver.toPrism p R)` is the topology of the site.

## Tau Ceti

Roadmap PrismaticCohomology, §1.1 and §1.2.
-/

@[expose] public section

universe u v w

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat

/-- A functor that creates pushouts has pushouts along flat maps. -/
theorem HasFlatPushouts.of_createsColimits {p : ℕ} [Fact p.Prime] {𝒞 : Type w} [Category.{v} 𝒞] (U : 𝒞 ⥤ BoundedPrismCat.{u} p)
    [CreatesColimitsOfShape WalkingSpan U] : HasFlatPushouts U where
  exists_isPushout f g hf := by
    obtain ⟨B, h, i, sq, -⟩ := BoundedPrismCat.exists_isPushout (U.map f) (U.map g) hf
    have h0 : HasPushout (U.map f) (U.map g) := sq.hasPushout
    have h1 : HasColimit (span f g ⋙ U) := hasColimit_of_iso (spanCompIso U f g)
    have h2 : HasPushout f g := hasColimit_of_created (span f g) U
    exact ⟨pushout f g, pushout.inl f g, pushout.inr f g, .of_hasPushout f g, (IsPushout.of_hasPushout f g).map U⟩

namespace BoundedPrismCat

variable (p : ℕ) [Fact p.Prime]

/-- The quotient `(∏ A i) / (∏ I i)` is the product of the `A i / I i`. -/
noncomputable def isLimitQuotientPi {ι : Type} [Finite ι] (X : ι → BoundedPrismCat.{u} p) :
    IsLimit (Fan.mk ((quotientRing p).obj (pi X)) fun i ↦ (quotientRing p).map (proj X i)) := by
  let f : ((quotientRing p).obj (pi X) : Type u) →+* ∀ i, (quotientRing p).obj (X i) :=
    RingHom.pi fun i ↦ ((quotientRing p).map (proj X i)).hom
  have hf (x : ∀ i, (X i).obj) (i : ι) : f (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk _ (x i) := rfl
  have h : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mp ((hf x i).symm.trans (congrFun hx i))
    · choose x hx using fun i ↦ Ideal.Quotient.mk_surjective (I := (X i).prism.ideal) (y i)
      exact ⟨Ideal.Quotient.mk _ x, funext fun i ↦ (hf x i).trans (hx i)⟩
  let e := RingEquiv.ofBijective f h
  refine Fan.IsLimit.mk _ (fun s ↦ CommRingCat.ofHom (e.symm.toRingHom.comp (RingHom.pi fun i ↦ (s.proj i).hom)))
    (fun s i ↦ CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)) fun s m hm ↦ CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
  · exact congrFun (e.apply_symm_apply fun i ↦ (s.proj i).hom x) i
  · exact (e.symm_apply_eq.mpr (funext fun i ↦ (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (hm i)) x).symm)).symm

instance : PreservesFiniteProducts (quotientRing.{u} p) := ⟨fun n ↦ ⟨fun {K} ↦ by
  have h1 : PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk)) (quotientRing.{u} p) :=
    preservesLimit_of_preserves_limit_cone (isLimitPi _) ((isLimitMapConeFanMkEquiv _ _ _).symm (isLimitQuotientPi p _))
  exact preservesLimit_of_iso_diagram _ (Discrete.natIsoFunctor (F := K)).symm⟩⟩

end BoundedPrismCat

section Absolute

variable (p : ℕ) [Fact p.Prime]

/-- **The category `𝒫(R)`** of bounded prisms `(A, I)` with a ring map `R → A / I`. -/
abbrev PrismsOver (R : CommRingCat.{u}) := StructuredArrow R (quotientRing.{u} p)

namespace PrismsOver

variable (R : CommRingCat.{u})

/-- The functor from `𝒫(R)` to bounded prisms. -/
abbrev toPrism : PrismsOver p R ⥤ BoundedPrismCat.{u} p := StructuredArrow.proj R (quotientRing.{u} p)

instance : HasFlatPushouts (toPrism p R) := .of_createsColimits _

instance : HasFiniteProducts (PrismsOver p R) := ⟨fun _ ↦ inferInstance⟩

instance : PreservesFiniteProducts (toPrism p R) := ⟨fun _ ↦ inferInstance⟩

variable {R}

/-- The functor `𝒫(R') ⥤ 𝒫(R)` for a ring map `R → R'`. -/
abbrev restrict {R' : CommRingCat.{u}} (f : R ⟶ R') : PrismsOver p R' ⥤ PrismsOver p R := StructuredArrow.map f

/-! The data of an object and of a map, in terms of rings. -/

section Data

variable {p} (S T : PrismsOver p R)

/-- The ring `A` of `(A, I)`. -/
abbrev ring : Type u := S.right.obj

/-- The ideal `I` of `(A, I)`. -/
abbrev ideal : Ideal S.ring := S.right.prism.ideal

theorem ideal_le_jacobson : S.ideal ≤ Ring.jacobson S.ring := S.right.prism.ideal_le_jacobson

/-- The map `R → A / I`. -/
def structureMap : R →+* S.ring ⧸ S.ideal := S.hom.hom

variable {S T}

/-- The map of rings `A → B` of a map `(A, I) → (B, J)`. -/
abbrev ringHom (f : S ⟶ T) : S.ring →+* T.ring := (toHom f.right).toRingHom

theorem ideal_le_comap (f : S ⟶ T) : S.ideal ≤ T.ideal.comap (ringHom f) :=
  Ideal.map_le_iff_le_comap.mp (toHom f.right).map_ideal_le

theorem quotientMap_structureMap (f : S ⟶ T) (r : R) :
    Ideal.quotientMap T.ideal (ringHom f) (ideal_le_comap f) (S.structureMap r) = T.structureMap r :=
  RingHom.congr_fun (congrArg CommRingCat.Hom.hom (StructuredArrow.w f)) r

theorem hom_ext {f g : S ⟶ T} (h : ringHom f = ringHom g) : f = g :=
  StructuredArrow.ext _ _ (BoundedPrismCat.hom_ext h)

@[simp] theorem ringHom_id (S : PrismsOver p R) : ringHom (𝟙 S) = .id S.ring := PrismCat.id_toRingHom S.right.obj

@[simp] theorem ringHom_comp {V : PrismsOver p R} (f : S ⟶ T) (g : T ⟶ V) :
    ringHom (f ≫ g) = (ringHom g).comp (ringHom f) := toRingHom_comp f.right g.right

theorem map_delta (f : S ⟶ T) (a : S.ring) : ringHom f (DeltaRing.delta p a) = DeltaRing.delta p (ringHom f a) :=
  (toHom f.right).map_delta a

theorem bijective_structureMap_of_iso (e : S ≅ T) (h : Function.Bijective T.structureMap) : Function.Bijective S.structureMap := by
  have h1 : S.hom ≫ (quotientRing p).map e.hom.right = T.hom := StructuredArrow.w e.hom
  have h2 : Function.Bijective (S.hom ≫ (quotientRing p).map e.hom.right).hom := h1 ▸ h
  exact (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso ((quotientRing p).map ((StructuredArrow.proj _ _).mapIso e).hom)) _).mp h2

variable (S) in
/-- The object given by a bounded prism `(A, I)` and a ring map `R → A / I`. -/
def mk {A : Type u} [CommRing A] [DeltaRing p A] (P : Prism p A) (hP : P.IsBounded) (ρ : R →+* A ⧸ P.ideal) : PrismsOver p R :=
  StructuredArrow.mk (S := R) (T := quotientRing.{u} p) (Y := .of P hP) (CommRingCat.ofHom ρ)

/-- A map of prisms that is compatible with the maps from `R`. -/
def homMk (f : Prism.Hom S.right.prism T.right.prism) (h : ∀ r, Ideal.quotientMap T.ideal f.toRingHom
    (Ideal.map_le_iff_le_comap.mp f.map_ideal_le) (S.structureMap r) = T.structureMap r) : S ⟶ T :=
  StructuredArrow.homMk (BoundedPrismCat.homMk f) (CommRingCat.hom_ext (RingHom.ext h))

@[simp] theorem ringHom_homMk (f : Prism.Hom S.right.prism T.right.prism) (h) : ringHom (homMk f h) = f.toRingHom := rfl

end Data

section Product

variable {p} {ι : Type} [Finite ι] (S : ι → PrismsOver p R)

/-- **The product of finitely many prisms over `R`**, on the product of the rings. -/
noncomputable def pi : PrismsOver p R :=
  StructuredArrow.mk (S := R) (T := quotientRing.{u} p) (Y := BoundedPrismCat.pi fun i ↦ (S i).right)
    (Fan.IsLimit.lift (isLimitQuotientPi p fun i ↦ (S i).right) fun i ↦ (S i).hom)

/-- The projections of the product. -/
noncomputable def proj (i : ι) : pi S ⟶ S i :=
  StructuredArrow.homMk (BoundedPrismCat.proj _ i) (Fan.IsLimit.fac (isLimitQuotientPi p fun i ↦ (S i).right) _ i)

theorem ringHom_proj (i : ι) (x : ∀ i, (S i).ring) : ringHom (proj S i) x = x i := rfl

theorem mem_ideal_pi {x : ∀ i, (S i).ring} : x ∈ (pi S).ideal ↔ ∀ i, x i ∈ (S i).ideal := .rfl

variable {S} in
/-- The map into the product with given components. -/
noncomputable def lift {T : PrismsOver p R} (f : ∀ i, T ⟶ S i) : T ⟶ pi S :=
  StructuredArrow.homMk (BoundedPrismCat.lift fun i ↦ (f i).right) (by
    refine Fan.IsLimit.hom_ext (isLimitQuotientPi p fun i ↦ (S i).right) _ _ fun i ↦ ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (T.hom ≫ ·) (((quotientRing p).map_comp _ _).symm.trans
      (congrArg (quotientRing p).map (BoundedPrismCat.lift_proj _ _ i)))).trans ?_
    exact (StructuredArrow.w (f i)).trans (StructuredArrow.w (proj S i)).symm)

theorem ringHom_lift {T : PrismsOver p R} (f : ∀ i, T ⟶ S i) (x : T.ring) : ringHom (lift f) x = fun i ↦ ringHom (f i) x := rfl

theorem lift_proj {T : PrismsOver p R} (f : ∀ i, T ⟶ S i) (i : ι) : lift f ≫ proj S i = f i :=
  StructuredArrow.ext _ _ (BoundedPrismCat.lift_proj _ _ i)

/-- **The universal property of the product.** -/
noncomputable def isLimitPi : IsLimit (Fan.mk (pi S) (proj S)) :=
  Fan.IsLimit.mk _ (fun s ↦ lift s.proj) (fun s i ↦ lift_proj S s.proj i) fun _ _ hm ↦ hom_ext (RingHom.ext fun x ↦ funext fun i ↦
    RingHom.congr_fun ((ringHom_comp _ _).symm.trans (congrArg ringHom (hm i))) x)

end Product

end PrismsOver

end Absolute

section Relative

variable {p : ℕ} [Fact p.Prime] {A : BoundedPrismCat.{u} p}

/-- **The relative category `𝒫(R / A)`** for a bounded prism `A = (A, I)` and an `A / I`-algebra `R`: bounded prisms `B` over `A` with a
map `R → B / I B` of `A / I`-algebras. -/
abbrev RelativePrismsOver (R : Under ((quotientRing.{u} p).obj A)) := StructuredArrow R (Under.post (X := A) (quotientRing.{u} p))

namespace RelativePrismsOver

variable (R : Under ((quotientRing.{u} p).obj A))

/-- The functor from `𝒫(R / A)` to bounded prisms. -/
abbrev toPrism : RelativePrismsOver R ⥤ BoundedPrismCat.{u} p := StructuredArrow.proj R _ ⋙ Under.forget A

instance : HasFlatPushouts (toPrism R) := .of_createsColimits _

instance : PreservesFiniteProducts (Under.post (X := A) (quotientRing.{u} p)) := ⟨fun n ↦
  have : PreservesLimitsOfShape (Discrete (Fin n)) (Under.post (X := A) (quotientRing.{u} p) ⋙ Under.forget _) :=
    inferInstanceAs (PreservesLimitsOfShape (Discrete (Fin n)) (Under.forget A ⋙ quotientRing.{u} p))
  preservesLimitsOfShape_of_reflects_of_preserves _ (Under.forget _)⟩

instance : HasFiniteProducts (RelativePrismsOver R) := ⟨fun _ ↦ inferInstance⟩

instance : PreservesFiniteProducts (toPrism R) := ⟨fun _ ↦ inferInstance⟩

end RelativePrismsOver

end Relative

end TauCeti
