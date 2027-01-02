/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.RelativeFraming
import LogPrismatic.Prismatic.Orientable

/-!
# Change of the base log prism

Let `B ⟶ B'` be a map of log prisms over the charts `(R₀, P₀) → (R₀', P₀)`, and `R' = R ⊗ R₀'` over `R₀`. A log prism over `(R', P)` with a
map from `B'` gives one over `(R, P)` with a map from `B`. We show that this functor has a left adjoint on the objects that are flat over `B`,
the base change, which is given by the completed tensor product of rings. It sends relative framed log prisms and their self-coproducts to
such (`proofs.md`, 10.10 (a)).

## Main definitions

* `TauCeti.RelativeLogPrism.changeBase`: the functor from log prisms over `(R', P)` and `B'` to log prisms over `(R, P)` and `B`.
* `TauCeti.RelativeLogPrism.IsBaseChange φ`: the map `φ` from `S` to the image of `S'` is a pushout on prisms.

## Main results

* `TauCeti.RelativeLogPrism.IsBaseChange.existsUnique`: the universal property.
* `TauCeti.RelativeLogPrism.exists_isBaseChange`: existence for objects that are flat over `B`.
* `TauCeti.RelativeLogPrism.IsBaseChange.exists_isFramed`, `TauCeti.RelativeLogPrism.IsBaseChange.exists_coproductNerve`: framed log prisms and
  their self-coproducts.

## Tau Ceti

Roadmap PrismaticCohomology, Part IV, §8.21.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

namespace ChartedLogPrism

/-! ### Change of the ring for a fixed monoid -/

section Ring

variable {R R' : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R} {θ' : P →* R'} {ρ : R ⟶ R'}
  (w : θ'.comp (.id P) = (ρ.hom : R →* R').comp θ)

/-- The monoid of a log prism and that of its restriction to another ring are the same. -/
def toRestrictMonoid (X : ChartedLogPrism p θ') : X.monoid →* (restrictObj w X).monoid :=
  ((MonoidHom.id _).prod X.proj).codRestrict _ fun _ ↦ rfl

theorem toRestrictMonoid_fst {X : ChartedLogPrism p θ'} (x : (restrictObj w X).monoid) : toRestrictMonoid w X x.1.1 = x :=
  Subtype.ext (Prod.ext rfl x.2)

theorem restrict_map_injective {X Y : ChartedLogPrism p θ'} {f g : X ⟶ Y} (h : (restrict w).map f = (restrict w).map g) : f = g :=
  hom_ext (StructuredArrow.ext _ _ (congrArg (fun k : restrictObj w X ⟶ restrictObj w Y ↦ (Hom.base k).right) h)) (MonoidHom.ext fun m ↦
    congrArg (fun k : restrictObj w X ⟶ restrictObj w Y ↦ (Hom.monoidHom k (toRestrictMonoid w X m)).1.1) h)

/-- **Maps of log prisms over `(R', P)`** are maps over `(R, P)` whose map of prisms is one over `R'`. -/
theorem exists_restrict_map_eq {X Y : ChartedLogPrism p θ'} (k : X.base ⟶ Y.base) (h : restrictObj w X ⟶ restrictObj w Y)
    (hk : Hom.base h = (PrismsOver.restrict p ρ).map k) : ∃ f : X ⟶ Y, (restrict w).map f = h ∧ Hom.base f = k := by
  have hk' : PrismsOver.ringHom (Hom.base h) = PrismsOver.ringHom k := congrArg PrismsOver.ringHom hk
  let f : X ⟶ Y :=
    { base := k
      monoidHom := ((MonoidHom.fst _ _).comp (IsLiftChart.fiberProduct Y.proj (.id P)).subtype).comp
        ((Hom.monoidHom h).comp (toRestrictMonoid w X))
      str_monoidHom := fun m ↦ (Hom.str_monoidHom h (toRestrictMonoid w X m)).trans (RingHom.congr_fun hk' _)
      deltaLog_monoidHom := fun m ↦ (Hom.deltaLog_monoidHom h (toRestrictMonoid w X m)).trans (RingHom.congr_fun hk' _)
      proj_monoidHom := fun m ↦ (Hom.monoidHom h (toRestrictMonoid w X m)).2.trans (Hom.proj_monoidHom h (toRestrictMonoid w X m)) }
  refine ⟨f, hom_ext hk.symm (MonoidHom.ext fun x ↦ Subtype.ext (Prod.ext ?_ (Hom.proj_monoidHom h x).symm)), rfl⟩
  exact congrArg (fun y ↦ (Hom.monoidHom h y).1.1) (toRestrictMonoid_fst w x)

variable (X : ChartedLogPrism p θ) {T : PrismsOver p R'} (g : X.base ⟶ (PrismsOver.restrict p ρ).obj T)

/-- The base change of a log prism along a map to a prism over another ring `R'`. -/
noncomputable def pushforwardRing : ChartedLogPrism p θ' where
  base := T
  monoid := (X.pushforward g).monoid
  str := (X.pushforward g).str
  deltaLogStructure := (X.pushforward g).deltaLogStructure
  proj := (X.pushforward g).proj
  isLiftChart := by
    have h : T.chart θ' = ((PrismsOver.restrict p ρ).obj T).chart θ := MonoidHom.ext fun q ↦ congrArg T.structureMap (DFunLike.congr_fun w q)
    rw [h]
    exact (X.pushforward g).isLiftChart

/-- The map to the base change. -/
noncomputable def toPushforwardRing : X ⟶ (restrict w).obj (X.pushforwardRing w g) where
  base := g
  monoidHom := (toRestrictMonoid w (X.pushforwardRing w g)).comp (Hom.monoidHom (X.toPushforward g))
  str_monoidHom := Hom.str_monoidHom (X.toPushforward g)
  deltaLog_monoidHom := Hom.deltaLog_monoidHom (X.toPushforward g)
  proj_monoidHom := Hom.proj_monoidHom (X.toPushforward g)

end Ring

/-! ### Restriction along a square of charts -/

section Square

variable {R₀ R₀' R R' : CommRingCat.{u}} {P₀ P : Type u} [CommMonoid P₀] [CommMonoid P] {θ₀ : P₀ →* R₀} {θ₀' : P₀ →* R₀'} {θ : P →* R}
  {θ' : P →* R'} {r : R₀ ⟶ R} {r₀ : R₀ ⟶ R₀'} {ρ : R ⟶ R'} {r' : R₀' ⟶ R'} {j : P₀ →* P} (hr : r ≫ ρ = r₀ ≫ r')
  (w : θ.comp j = (r.hom : R₀ →* R).comp θ₀) (w' : θ'.comp j = (r'.hom : R₀' →* R').comp θ₀')
  (w₀ : θ₀'.comp (.id P₀) = (r₀.hom : R₀ →* R₀').comp θ₀) (wρ : θ'.comp (.id P) = (ρ.hom : R →* R').comp θ)

/-- The two restrictions to `R₀` of a prism over `R'` agree. -/
def squareBase (T : PrismsOver p R') : (PrismsOver.restrict p r₀).obj ((PrismsOver.restrict p r').obj T) ≅
    (PrismsOver.restrict p r).obj ((PrismsOver.restrict p ρ).obj T) :=
  StructuredArrow.isoMk (Iso.refl _) (by
    change (r₀ ≫ r' ≫ T.hom) ≫ (BoundedPrismCat.quotientRing p).map (𝟙 _) = r ≫ ρ ≫ T.hom
    rw [(BoundedPrismCat.quotientRing p).map_id, Category.comp_id, ← Category.assoc, ← hr, Category.assoc])

theorem ringHom_squareBase (T : PrismsOver p R') : PrismsOver.ringHom (squareBase hr T).hom = .id _ := PrismCat.id_toRingHom _

/-- The two restrictions to `(R₀, P₀)` of a log prism over `(R', P)` agree. -/
def squareHom (X : ChartedLogPrism p θ') : (restrict w₀).obj ((restrict w').obj X) ⟶ (restrict w).obj ((restrict wρ).obj X) where
  base := (squareBase hr X.base).hom
  monoidHom :=
    { toFun := fun x ↦ ⟨(⟨(x.1.1.1.1, j x.1.2), x.1.1.2.trans (congrArg j x.2)⟩, x.1.2), rfl⟩
      map_one' := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (map_one j))) rfl)
      map_mul' := fun x y ↦ Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (map_mul j x.1.2 y.1.2))) rfl) }
  str_monoidHom _ := (RingHom.congr_fun (ringHom_squareBase hr X.base) _).symm
  deltaLog_monoidHom _ := (RingHom.congr_fun (ringHom_squareBase hr X.base) _).symm
  proj_monoidHom _ := rfl

instance isIso_squareHom (X : ChartedLogPrism p θ') : IsIso (squareHom hr w w' w₀ wρ X) :=
  (isIso_iff _).mpr (inferInstanceAs (IsIso (squareBase hr X.base).hom))

theorem squareHom_naturality {X Y : ChartedLogPrism p θ'} (f : X ⟶ Y) :
    (restrict w₀).map ((restrict w').map f) ≫ squareHom hr w w' w₀ wρ Y = squareHom hr w w' w₀ wρ X ≫ (restrict w).map ((restrict wρ).map f) :=
  hom_ext (StructuredArrow.ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)) rfl

end Square

end ChartedLogPrism

namespace RelativeLogPrism

open BoundedPrismCat (adicIdeal isFlat)
open ChartedLogPrism (Hom restrict squareHom Framing)

variable {R₀ R₀' R R' : CommRingCat.{u}} {P₀ P : Type u} [CommMonoid P₀] [CommMonoid P] {θ₀ : P₀ →* R₀} {θ₀' : P₀ →* R₀'} {θ : P →* R}
  {θ' : P →* R'} {r : R₀ ⟶ R} {r₀ : R₀ ⟶ R₀'} {ρ : R ⟶ R'} {r' : R₀' ⟶ R'} {j : P₀ →* P} (hr : IsPushout r r₀ ρ r')
  {w : θ.comp j = (r.hom : R₀ →* R).comp θ₀} (w' : θ'.comp j = (r'.hom : R₀' →* R').comp θ₀')
  {w₀ : θ₀'.comp (.id P₀) = (r₀.hom : R₀ →* R₀').comp θ₀} (wρ : θ'.comp (.id P) = (ρ.hom : R →* R').comp θ)
  {B : ChartedLogPrism p θ₀} {B' : ChartedLogPrism p θ₀'} (β : B ⟶ (restrict w₀).obj B')

/-- **Restriction along a change of the base** `B ⟶ B'` (`proofs.md`, 10.10). -/
def changeBase : RelativeLogPrism w' B' ⥤ RelativeLogPrism w B where
  obj Y := StructuredArrow.mk (β ≫ (restrict w₀).map Y.hom ≫ squareHom hr.w w w' w₀ wρ Y.right)
  map {Y Z} f := StructuredArrow.homMk ((restrict wρ).map f.right) (by
    change (β ≫ (restrict w₀).map Y.hom ≫ squareHom hr.w w w' w₀ wρ Y.right) ≫ (restrict w).map ((restrict wρ).map f.right) =
      β ≫ (restrict w₀).map Z.hom ≫ squareHom hr.w w w' w₀ wρ Z.right
    rw [Category.assoc, Category.assoc, ← ChartedLogPrism.squareHom_naturality, ← Category.assoc ((restrict w₀).map Y.hom), ← Functor.map_comp,
      StructuredArrow.w])
  map_id Y := StructuredArrow.ext _ _ ((restrict wρ).map_id Y.right)
  map_comp f g := StructuredArrow.ext _ _ ((restrict wρ).map_comp f.right g.right)

/-- The functor does not change the prism. -/
theorem changeBase_comp_toPrism : changeBase (w := w) hr w' wρ β ⋙ toPrism w B = toPrism w' B' := rfl

/-- The map of prisms from `B` to an object. -/
def baseHom (X : RelativeLogPrism w B) : B.base.right ⟶ (toPrism w B).obj X := (Hom.base X.hom).right

theorem baseHom_comp {X Y : RelativeLogPrism w B} (f : X ⟶ Y) : baseHom X ≫ (toPrism w B).map f = baseHom Y :=
  congrArg (fun k : B ⟶ (restrict w).obj Y.right ↦ (Hom.base k).right) (StructuredArrow.w f)

theorem baseHom_changeBase (Y : RelativeLogPrism w' B') :
    baseHom ((changeBase (w := w) hr w' wρ β).obj Y) = (Hom.base β).right ≫ baseHom Y :=
  congrArg ((Hom.base β).right ≫ ·) (Category.comp_id (baseHom Y))

variable {hr w' wρ β} {S : RelativeLogPrism w B} {S' : RelativeLogPrism w' B'}

/-- **The base change** of an object along `B ⟶ B'`: the square of prisms is a pushout (`proofs.md`, 10.10). -/
def IsBaseChange (φ : S ⟶ (changeBase hr w' wρ β).obj S') : Prop :=
  IsPushout (baseHom S) (Hom.base β).right ((toPrism w B).map φ) (baseHom S')

/-- **The universal property of the base change** (`proofs.md`, 10.10 (a)). -/
theorem IsBaseChange.existsUnique {φ : S ⟶ (changeBase hr w' wρ β).obj S'} (hφ : IsBaseChange φ) (Y : RelativeLogPrism w' B')
    (g : S ⟶ (changeBase hr w' wρ β).obj Y) : ∃! f : S' ⟶ Y, φ ≫ (changeBase hr w' wρ β).map f = g := by
  refine existsUnique_of_exists_of_unique ?_ fun f f' h h' ↦ ?_
  · -- the map of prisms, which is a map over `R'`
    have h1 : baseHom S ≫ (toPrism w B).map g = (Hom.base β).right ≫ baseHom Y := (baseHom_comp g).trans (baseHom_changeBase hr w' wρ β Y)
    let k₀ : (toPrism w' B').obj S' ⟶ (toPrism w' B').obj Y := hφ.desc _ _ h1
    have h2 : (toPrism w B).map φ ≫ k₀ = (toPrism w B).map g := hφ.inl_desc _ _ h1
    have h3 : baseHom S' ≫ k₀ = baseHom Y := hφ.inr_desc _ _ h1
    let k : S'.right.base ⟶ Y.right.base := StructuredArrow.homMk k₀ (by
      have h4 := StructuredArrow.w (Hom.base φ.right)
      have h5 := StructuredArrow.w (Hom.base g.right)
      have h6 := StructuredArrow.w (Hom.base S'.hom)
      have h7 := StructuredArrow.w (Hom.base Y.hom)
      refine hr.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (BoundedPrismCat.quotientRing p).map k₀) h4).symm.trans ?_)
        refine (Category.assoc _ _ _).trans ((congrArg (S.right.base.hom ≫ ·) ((BoundedPrismCat.quotientRing p).map_comp _ _).symm).trans ?_)
        exact (congrArg (fun k ↦ S.right.base.hom ≫ (BoundedPrismCat.quotientRing p).map k) h2).trans h5
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (BoundedPrismCat.quotientRing p).map k₀) h6).symm.trans ?_)
        refine (Category.assoc _ _ _).trans ((congrArg (B'.base.hom ≫ ·) ((BoundedPrismCat.quotientRing p).map_comp _ _).symm).trans ?_)
        exact (congrArg (fun k ↦ B'.base.hom ≫ (BoundedPrismCat.quotientRing p).map k) h3).trans h7)
    obtain ⟨h, ⟨hh, hh'⟩, -⟩ := ChartedLogPrism.existsUnique_desc φ.right g.right ((PrismsOver.restrict p ρ).map k) (StructuredArrow.ext _ _ h2)
    obtain ⟨f, hf, hf'⟩ := ChartedLogPrism.exists_restrict_map_eq wρ k h hh
    refine ⟨StructuredArrow.homMk f (ChartedLogPrism.restrict_map_injective w₀ ?_), StructuredArrow.ext _ _ ((congrArg (φ.right ≫ ·) hf).trans hh')⟩
    refine IsOpfiberedInGroupoids.hom_ext (ChartedLogPrism.toPrismsOver p θ₀) β (StructuredArrow.ext _ _ ?_) ?_
    · change (Hom.base S'.hom).right ≫ (Hom.base f).right = _
      rw [hf']
      exact h3
    · rw [← cancel_mono (squareHom hr.w w w' w₀ wρ Y.right), Functor.map_comp, Category.assoc, Category.assoc, ChartedLogPrism.squareHom_naturality, hf]
      have h4 := StructuredArrow.w φ
      have h5 := StructuredArrow.w g
      rw [← hh', Functor.map_comp, ← Category.assoc, h4] at h5
      refine Eq.trans ?_ (h5.trans (Category.assoc _ _ _).symm)
      change _ = (β ≫ (restrict w₀).map S'.hom ≫ squareHom hr.w w w' w₀ wρ S'.right) ≫ (restrict w).map h
      rw [Category.assoc, Category.assoc]
      rfl
  · have h1 : (toPrism w' B').map f = (toPrism w' B').map f' := hφ.hom_ext
      (((toPrism w B).map_comp _ _).symm.trans ((congrArg (toPrism w B).map (h.trans h'.symm)).trans ((toPrism w B).map_comp _ _)))
      ((baseHom_comp f).trans (baseHom_comp f').symm)
    refine StructuredArrow.ext _ _ (ChartedLogPrism.restrict_map_injective wρ ?_)
    exact IsOpfiberedInGroupoids.hom_ext (ChartedLogPrism.toPrismsOver p θ) φ.right (StructuredArrow.ext _ _ h1)
      (congrArg CommaMorphism.right (h.trans h'.symm))

/-- The base change is unique up to isomorphism. -/
theorem IsBaseChange.exists_iso {φ : S ⟶ (changeBase hr w' wρ β).obj S'} (hφ : IsBaseChange φ) {S₁ : RelativeLogPrism w' B'}
    {φ₁ : S ⟶ (changeBase hr w' wρ β).obj S₁} (h₁ : ∀ (Y : RelativeLogPrism w' B') (g : S ⟶ (changeBase hr w' wρ β).obj Y),
      ∃! f : S₁ ⟶ Y, φ₁ ≫ (changeBase hr w' wρ β).map f = g) : ∃ e : S' ≅ S₁, φ ≫ (changeBase hr w' wρ β).map e.hom = φ₁ := by
  obtain ⟨f, hf, -⟩ := hφ.existsUnique S₁ φ₁
  obtain ⟨g, hg, -⟩ := h₁ S' φ
  refine ⟨⟨f, g, (hφ.existsUnique S' φ).unique ?_ ?_, (h₁ S₁ φ₁).unique ?_ ?_⟩, hf⟩
  · rw [Functor.map_comp, reassoc_of% hf, hg]
  · rw [(changeBase hr w' wρ β).map_id, Category.comp_id]
  · rw [Functor.map_comp, reassoc_of% hg, hf]
  · rw [(changeBase hr w' wρ β).map_id, Category.comp_id]

variable (hr w' wρ β) in
/-- **The base change exists for objects that are flat over `B`** (`proofs.md`, 10.10). -/
theorem exists_isBaseChange (S : RelativeLogPrism w B) (hS : isFlat p (baseHom S)) :
    ∃ (S' : RelativeLogPrism w' B') (φ : S ⟶ (changeBase hr w' wρ β).obj S'), IsBaseChange φ := by
  obtain ⟨C, h, i, sq, -⟩ := BoundedPrismCat.exists_isPushout (baseHom S) (Hom.base β).right hS
  let Q := BoundedPrismCat.quotientRing p
  have h1 : B.base.hom ≫ Q.map (baseHom S) = r ≫ S.right.base.hom := StructuredArrow.w (Hom.base S.hom)
  have h2 : B.base.hom ≫ Q.map (Hom.base β).right = r₀ ≫ B'.base.hom := StructuredArrow.w (Hom.base β)
  have h3 : r ≫ S.right.base.hom ≫ Q.map h = r₀ ≫ B'.base.hom ≫ Q.map i := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q.map h) h1.symm).trans (.trans ?_ ((congrArg (· ≫ Q.map i) h2).trans
      (Category.assoc _ _ _))))
    refine (Category.assoc _ _ _).trans (.trans (congrArg (B.base.hom ≫ ·) ?_) (Category.assoc _ _ _).symm)
    exact (Q.map_comp _ _).symm.trans ((congrArg Q.map sq.w).trans (Q.map_comp _ _))
  let T : PrismsOver p R' := StructuredArrow.mk (Y := C) (hr.desc _ _ h3)
  let g : S.right.base ⟶ (PrismsOver.restrict p ρ).obj T := StructuredArrow.homMk h (hr.inl_desc _ _ h3).symm
  let g' : B'.base ⟶ (PrismsOver.restrict p r').obj T := StructuredArrow.homMk i (hr.inr_desc _ _ h3).symm
  let X : ChartedLogPrism p θ' := S.right.pushforwardRing wρ g
  let a : S.right ⟶ (restrict wρ).obj X := S.right.toPushforwardRing wρ g
  -- the map from `B'` is the one over the map of prisms `i` that is compatible with the map from `B`
  let b : B ⟶ (restrict w₀).obj ((restrict w').obj X) := (S.hom ≫ (restrict w).map a) ≫ inv (squareHom hr.w w w' w₀ wρ X)
  have hb : b ≫ squareHom hr.w w w' w₀ wρ X = S.hom ≫ (restrict w).map a := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hb' : (Hom.base b).right = baseHom S ≫ h :=
    (Category.comp_id (Hom.base b).right).symm.trans (congrArg (fun k ↦ (Hom.base k).right) hb)
  obtain ⟨l, ⟨hl, hl'⟩, -⟩ := ChartedLogPrism.existsUnique_desc β b ((PrismsOver.restrict p r₀).map g')
    (StructuredArrow.ext _ _ (sq.w.symm.trans hb'.symm))
  obtain ⟨f, hf, hf'⟩ := ChartedLogPrism.exists_restrict_map_eq w₀ g' l hl
  have h4 : S.hom ≫ (restrict w).map a = β ≫ (restrict w₀).map f ≫ squareHom hr.w w w' w₀ wρ X := by
    rw [hf, ← Category.assoc, hl', hb]
  refine ⟨StructuredArrow.mk f, StructuredArrow.homMk a h4, ?_⟩
  have h5 : baseHom (StructuredArrow.mk f : RelativeLogPrism w' B') = i := congrArg CommaMorphism.right hf'
  rw [IsBaseChange, h5]
  exact sq

/-! ### Framed log prisms -/

section Framing

variable {N N' : Type u} {x : N' → R}

/-- A framing of a log prism over `(R', P)` is a framing of its restriction to `(R, P)`. -/
def framingEquiv (wρ : θ'.comp (.id P) = (ρ.hom : R →* R').comp θ) (X : ChartedLogPrism p θ') :
    Framing (fun i ↦ ρ.hom (x i)) X ≃ Framing x ((restrict wρ).obj X) where
  toFun σ :=
    { sec := (ChartedLogPrism.toRestrictMonoid wρ X).comp σ.sec
      coord := σ.coord
      proj_sec := σ.proj_sec
      deltaLog_sec := σ.deltaLog_sec
      mk_coord := σ.mk_coord
      delta_coord := σ.delta_coord }
  invFun σ :=
    { sec := ((MonoidHom.fst _ _).comp (IsLiftChart.fiberProduct X.proj (.id P)).subtype).comp σ.sec
      coord := σ.coord
      proj_sec := fun q ↦ (σ.sec q).2.trans (σ.proj_sec q)
      deltaLog_sec := σ.deltaLog_sec
      mk_coord := σ.mk_coord
      delta_coord := σ.delta_coord }
  left_inv _ := rfl
  right_inv σ := Framing.ext (MonoidHom.ext fun q ↦ ChartedLogPrism.toRestrictMonoid_fst wρ (σ.sec q)) rfl

theorem framingEquiv_map {X Y : ChartedLogPrism p θ'} (σ : Framing (fun i ↦ ρ.hom (x i)) X) (f : X ⟶ Y) :
    framingEquiv wρ Y (σ.map f) = (framingEquiv wρ X σ).map ((restrict wρ).map f) := by
  refine Framing.ext (MonoidHom.ext fun q ↦ Subtype.ext (Prod.ext rfl ?_)) rfl
  exact Hom.proj_monoidHom f _

/-- The image of a section `s₀ : P₀ → M_B` in the monoid of `B'`. -/
def mapSec (β : B ⟶ (restrict w₀).obj B') (s₀ : P₀ →* B.monoid) : P₀ →* B'.monoid :=
  ((MonoidHom.fst _ _).comp (IsLiftChart.fiberProduct B'.proj (.id P₀)).subtype).comp ((Hom.monoidHom β).comp s₀)

variable {s₀ : P₀ →* B.monoid}

theorem proj_mapSec (hs₀ : ∀ q, B.proj (s₀ q) = q) (q : P₀) : B'.proj (mapSec β s₀ q) = q :=
  (Hom.monoidHom β (s₀ q)).2.trans ((Hom.proj_monoidHom β (s₀ q)).trans (hs₀ q))

theorem deltaLog_mapSec (hs₀ : ∀ q, B.deltaLogStructure.deltaLog (s₀ q) = 0) (q : P₀) : B'.deltaLogStructure.deltaLog (mapSec β s₀ q) = 0 :=
  (Hom.deltaLog_monoidHom β (s₀ q)).trans ((congrArg _ (hs₀ q)).trans (map_zero _))

variable (hr w w' wρ β) in
/-- Relative framings over `B'` are relative framings over `B`. -/
theorem isRelative_framingEquiv (hs₀ : ∀ q, B.proj (s₀ q) = q) {Y : RelativeLogPrism w' B'} {τ : Framing (fun i ↦ ρ.hom (x i)) Y.right} :
    IsRelative s₀ (X := (changeBase (w := w) hr w' wρ β).obj Y) (framingEquiv wρ Y.right τ) ↔ IsRelative (mapSec β s₀) τ := by
  constructor
  · exact fun h ↦ MonoidHom.ext fun q ↦ congrArg (fun m ↦ m.1.1) (DFunLike.congr_fun h q)
  · refine fun h ↦ MonoidHom.ext fun q ↦ Subtype.ext (Prod.ext (DFunLike.congr_fun h q) ?_)
    exact (τ.proj_sec (j q)).trans (congrArg j ((Hom.proj_monoidHom β (s₀ q)).trans (hs₀ q))).symm

/-- **The base change of a relative framed log prism is one** (`proofs.md`, 10.10 (a)). -/
theorem IsBaseChange.exists_isFramed {φ : S ⟶ (changeBase hr w' wρ β).obj S'} (hφ : IsBaseChange φ) {σ : Framing x S.right}
    (hs₀ : ∀ q, B.proj (s₀ q) = q) (hS : IsFramed s₀ σ) : ∃ σ' : Framing (fun i ↦ ρ.hom (x i)) S'.right, IsFramed (mapSec β s₀) σ' ∧
      framingEquiv wρ S'.right σ' = σ.map φ.right := by
  obtain ⟨σ', hσ'⟩ := (framingEquiv wρ S'.right).surjective (σ.map φ.right)
  refine ⟨σ', ⟨BoundedPrismCat.isOrientable_of_hom ((toPrism w B).map φ) hS.isOrientable, (isRelative_framingEquiv hr w w' wρ β hs₀).mp ?_, fun Y τ hτ ↦ ?_⟩, hσ'⟩
  · rw [hσ']
    exact hS.isRelative.map φ
  have h2 (f : S' ⟶ Y) : framingEquiv wρ Y.right (σ'.map f.right) = σ.map (φ ≫ (changeBase hr w' wρ β).map f).right :=
    (framingEquiv_map σ' f.right).trans ((congrArg (fun κ : Framing x ((restrict wρ).obj S'.right) ↦ κ.map ((restrict wρ).map f.right)) hσ').trans
      (σ.map_comp φ.right ((restrict wρ).map f.right)).symm)
  have h1 (f : S' ⟶ Y) : σ'.map f.right = τ ↔ σ.map (φ ≫ (changeBase hr w' wρ β).map f).right = framingEquiv wρ Y.right τ :=
    (framingEquiv wρ Y.right).apply_eq_iff_eq.symm.trans (iff_of_eq (congrArg (· = framingEquiv wρ Y.right τ) (h2 f)))
  obtain ⟨g, hg, hg'⟩ := hS.existsUnique ((changeBase hr w' wρ β).obj Y) _ ((isRelative_framingEquiv hr w w' wρ β hs₀).mpr hτ)
  obtain ⟨f, hf, hf'⟩ := hφ.existsUnique Y g
  exact ⟨f, (h1 f).mpr ((congrArg (fun k ↦ σ.map (CommaMorphism.right k)) hf).trans hg), fun f' h ↦ hf' f' (hg' _ ((h1 f').mp h))⟩

end Framing

/-! ### Self-coproducts -/

/-- **The self-coproducts of the base change are the base changes of the self-coproducts** (`proofs.md`, 10.10 (a)). -/
theorem IsBaseChange.exists_coproductNerve {φ : S ⟶ (changeBase hr w' wρ β).obj S'} (hφ : IsBaseChange φ) (T : CoproductNerve S)
    (hT : ∀ n, isFlat p (baseHom (T.obj n))) :
    ∃ (T' : CoproductNerve S') (ψ : ∀ n, T.obj n ⟶ (changeBase hr w' wρ β).obj (T'.obj n)), (∀ n, IsBaseChange (ψ n)) ∧
      ∀ n i, φ ≫ (changeBase hr w' wρ β).map (T'.ι n i) = T.ι n i ≫ ψ n := by
  choose C ψ hψ using fun n ↦ exists_isBaseChange hr w' wρ β (T.obj n) (hT n)
  choose ι hι using fun n i ↦ (hφ.existsUnique (C n) (T.ι n i ≫ ψ n)).exists
  refine ⟨⟨C, ι, fun _ _ _ ↦ trivial, fun {n Z} a _ ↦ ?_⟩, ψ, hψ, hι⟩
  have h1 (b : C n ⟶ Z) (i) : ι n i ≫ b = a i ↔ T.ι n i ≫ ψ n ≫ (changeBase hr w' wρ β).map b = φ ≫ (changeBase hr w' wρ β).map (a i) := by
    rw [← reassoc_of% hι n i, ← Functor.map_comp]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (hφ.existsUnique Z _).unique h rfl⟩
  obtain ⟨b, hb, hb'⟩ := T.existsUnique (fun i ↦ φ ≫ (changeBase hr w' wρ β).map (a i)) fun _ _ ↦ trivial
  obtain ⟨c, hc, hc'⟩ := (hψ n).existsUnique Z b
  exact ⟨c, fun i ↦ (h1 c i).mpr ((congrArg (T.ι n i ≫ ·) hc).trans (hb i)), fun c' h ↦ hc' c' (hb' _ fun i ↦ (h1 c' i).mp (h i))⟩

/-- The maps `ψ n` of the base change commute with the maps of the nerves. -/
theorem comp_changeBase_map {φ : S ⟶ (changeBase hr w' wρ β).obj S'} {T : CoproductNerve S} {T' : CoproductNerve S'}
    {ψ : ∀ n, T.obj n ⟶ (changeBase hr w' wρ β).obj (T'.obj n)}
    (hψ : ∀ n i, φ ≫ (changeBase hr w' wρ β).map (T'.ι n i) = T.ι n i ≫ ψ n) {m n : ℕ} (τ : Fin (m + 1) → Fin (n + 1)) :
    T.map τ ≫ ψ n = ψ m ≫ (changeBase hr w' wρ β).map (T'.map τ) :=
  T.hom_ext (fun _ _ ↦ trivial) fun i ↦ by rw [T.ι_map_assoc, ← hψ, ← reassoc_of% hψ, ← Functor.map_comp, T'.ι_map]

/-- The self-coproducts of an object that is flat over `B` are flat over `B`, if the maps to them are covers. -/
theorem isFlat_baseHom_of_hom {X Y : RelativeLogPrism w B} (f : X ⟶ Y) (hf : prismCover (toPrism w B) f)
    (hX : isFlat p (baseHom X)) : isFlat p (baseHom Y) := by
  rw [← baseHom_comp f]
  exact (isFlat p).comp_mem _ _ hX (BoundedPrismCat.isCover_le_isFlat _ hf)

/-- **The rings of the base change** modulo `((p) + I) ^ m` are the tensor products (`proofs.md`, 10.10 (a)). -/
theorem IsBaseChange.isPushout_level {φ : S ⟶ (changeBase hr w' wρ β).obj S'} (hφ : IsBaseChange φ) (hS : isFlat p (baseHom S))
    (m : ℕ) : IsPushout (((adicIdeal p).level m).map (baseHom S)) (((adicIdeal p).level m).map (Hom.base β).right)
      (((adicIdeal p).level m).map ((toPrism w B).map φ)) (((adicIdeal p).level m).map (baseHom S')) :=
  (BoundedPrismCat.of_isPushout hφ hS).2.2 m

end RelativeLogPrism

end TauCeti
