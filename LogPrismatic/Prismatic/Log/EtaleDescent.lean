/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.FiberDescent
public import LogPrismatic.Prismatic.Log.LogPrismRestrict
public import LogPrismatic.Prismatic.Log.LogPrismSite

/-!
# Étale descent for crystals on the log prismatic site

Let `R ⟶ R'` be an étale cover of `p`-complete rings, `𝓛` a log structure on `Spf R` and `𝓛'` its restriction to `Spf R'`. Crystals on
`𝒞(R, 𝓛)` are the same as crystals on `𝒞(R', 𝓛')` with a descent datum (`proofs.md`, 9.9).

In this file a crystal on `𝒞(R', 𝓛')` is a crystal on the pairs of a log prism `X` over `(R, 𝓛)` and a map `r : R' ⟶ A / I` of `R`-algebras. This is
the same by `LogPrismOver.isEquivalence_toElements`. A descent datum consists of isomorphisms between the values at `(X, r)` and `(X, r')`. The
pairs `(r, r')` are the maps `R'' ⟶ A / I` of `R`-algebras, where `R''` is the completed tensor product of `R'` with itself
(`LogPrismOver.isEquivalence_toPairs`), and similarly for the triples in the cocycle condition. So a descent datum is an isomorphism between the
two restrictions to `𝒞(R'', 𝓛'')`, with a cocycle condition over `R'''`.

## Main definitions

* `TauCeti.LogPrismOver.toPairs`, `TauCeti.LogPrismOver.toTriples`: the functors from the log prisms over `R''` and `R'''`.

## Main results

* `TauCeti.LogPrismOver.exists_etaleCover`: every log prism has a cover by log prisms over the rings of a given étale cover of `Spf R`.
* `TauCeti.LogPrismOver.isEquivalence_crystalToDatum`, `TauCeti.LogPrismOver.isEquivalence_vectorBundleToDatum`,
  `TauCeti.LogPrismOver.isEquivalence_fCrystalToDatum`: **étale descent**.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure EtaleGeometry.HomOver

open PrismsOver (spfMap spfMap_comp)

open SpfCat (structureRing ofPrism ofRing)

variable {p : ℕ} [Fact p.Prime] {R : CompleteRing.{u} p}

namespace LogPrismOver

variable {𝓛 : PrelogStructure (structureRing p) (SpfCat.ring R)}

/-- Families of base changes. The property `P` makes the equality of the objects invisible. -/
theorem exists_baseChange_family (X : LogPrismOver 𝓛) {ι : Type} (S : ι → PrismsOver p R.ring) (g : ∀ i, X.base ⟶ S i)
    (P : ∀ S : ι → PrismsOver p R.ring, (∀ i, X.base ⟶ S i) → Prop) (h : P S g) :
    ∃ (Y : ι → LogPrismOver 𝓛) (f : ∀ i, X ⟶ Y i), P (fun i ↦ (Y i).base) fun i ↦ Hom.base (f i) := by
  choose Y f e he using fun i ↦ X.exists_baseChange (g i)
  obtain rfl : (fun i ↦ (Y i).base) = S := funext e
  obtain rfl : (fun i ↦ Hom.base (f i)) = g := funext fun i ↦ (Category.comp_id _).symm.trans (he i)
  exact ⟨Y, f, h⟩

/-- **Every log prism has an étale cover by log prisms that lie over the rings of a given étale cover of `Spf R`.** -/
theorem exists_etaleCover (X : LogPrismOver 𝓛) {ι : Type} [Finite ι] {B : ι → EtaleRing R}
    (hB : (covers (SpfCat.ring R)).IsCovering fun i ↦ fromSelf (X := SpfCat.ring R) (B i)) :
    ∃ (Y : ι → LogPrismOver 𝓛) (f : ∀ i, X ⟶ Y i), (∀ i, isEtale p ((toPrism 𝓛).map (f i))) ∧
      isCover p (BoundedPrismCat.lift fun i ↦ (toPrism 𝓛).map (f i)) ∧ ∀ i, Nonempty (Lift (B i).obj.hom (Y i)) := by
  obtain ⟨C, f', h, hf', H⟩ := exists_isCovering_over (g := spfMap X.base) hB (selfMap (spfMap X.base)) (ofBase_selfMap _)
  let C' (i : ι) : EtalePrism X.base.right := C i
  let f₁ (i : ι) : EtalePrism.self X.base.right ⟶ C' i := f' i
  have h1 (i : ι) : (EtalePrism.toPrism X.base.right).map (f₁ i) = (C' i).str := (Category.id_comp _).symm.trans (Under.w (f₁ i).hom)
  have h2 : isCover p (BoundedPrismCat.lift fun i ↦ (C' i).str) := by
    have h3 : isCover p (BoundedPrismCat.lift fun i ↦ (EtalePrism.toPrism X.base.right).map (f₁ i)) := hf'
    rwa [show (fun i ↦ (EtalePrism.toPrism X.base.right).map (f₁ i)) = fun i ↦ (C' i).str from funext h1] at h3
  let S (i : ι) : PrismsOver p R.ring := StructuredArrow.mk (X.base.hom ≫ (quotientRing p).map (C' i).str)
  let g (i : ι) : X.base ⟶ S i := StructuredArrow.homMk (C' i).str rfl
  obtain ⟨Y, f, h4, h5, h6⟩ := X.exists_baseChange_family S g (fun S g ↦ (∀ i, isEtale p (g i).right) ∧
    isCover p (BoundedPrismCat.lift fun i ↦ (g i).right) ∧ ∀ i, ∃ r : (B i).obj.right.ring ⟶ (quotientRing p).obj (S i).right,
      (CompleteRing.toRing p).map (B i).obj.hom ≫ r = (S i).hom)
    ⟨fun i ↦ (C' i).property, h2, fun i ↦ ⟨h i, (H i).2⟩⟩
  exact ⟨Y, f, h4, h5, fun i ↦ ⟨⟨(h6 i).choose, (h6 i).choose_spec⟩⟩⟩

/-! ### Descent -/

variable {R' : CompleteRing.{u} p} (f : R ⟶ R')

/-- **Étale covers** `Spf R' ⟶ Spf R`: étale maps that are covering families with one member. -/
def _root_.TauCeti.CompleteRing.IsEtaleCover : Prop :=
  ∃ hf : CompleteRing.isEtale p f, (covers (SpfCat.ring R)).IsCovering fun _ : Unit ↦ fromSelf (X := SpfCat.ring R) (⟨Under.mk f, hf⟩ : EtaleRing R)

variable {f}

theorem exists_prismCover_lift (hf : CompleteRing.IsEtaleCover f) (X : LogPrismOver 𝓛) :
    ∃ (C : LogPrismOver 𝓛) (g : X ⟶ C), prismCover (toPrism 𝓛) g ∧ Nonempty ((lifts f 𝓛).obj C) := by
  obtain ⟨hf, hc⟩ := hf
  obtain ⟨Y, g, -, h, h'⟩ := X.exists_etaleCover hc
  refine ⟨Y (), g (), ?_, h' ()⟩
  have h1 : IsIso (proj (fun i ↦ (toPrism 𝓛).obj (Y i)) ()) := ⟨BoundedPrismCat.lift fun _ ↦ 𝟙 _,
    (isLimitPi _).hom_ext fun ⟨_⟩ ↦ by
      refine (Category.assoc _ _ _).trans ((congrArg _ (lift_proj _ _ _)).trans ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm, lift_proj _ _ _⟩
  have h2 : (toPrism 𝓛).map (g ()) = BoundedPrismCat.lift (fun i ↦ (toPrism 𝓛).map (g i)) ≫ proj _ () := (lift_proj _ (fun i ↦ (toPrism 𝓛).map (g i)) ()).symm
  change isCover p ((toPrism 𝓛).map (g ()))
  rw [h2]
  exact (isCover p).comp_mem _ _ h ((isCover p).of_isIso _)

variable (𝓛) (hf : CompleteRing.IsEtaleCover f)
include hf

/-- **Étale descent for crystals of modules** over the rings `A / ((p) + I) ^ n` (`proofs.md`, 9.9). -/
theorem isEquivalence_crystalToDatum (n : ℕ) :
    (Fiber.crystalToDatum (lifts f 𝓛) (𝒪 := ((adicIdeal p).restrict (toPrism 𝓛)).level n)).IsEquivalence :=
  Fiber.isEquivalence_crystalToDatum _ (exists_prismCover_lift hf) ((isAdicCoverClass_prismCover (toPrism 𝓛)).level n)

/-- **Étale descent for vector bundles** (`proofs.md`, 9.9). -/
theorem isEquivalence_vectorBundleToDatum : (Fiber.vectorBundleToDatum (lifts f 𝓛) (𝒪 := toPrism 𝓛 ⋙ ring p)).IsEquivalence :=
  Fiber.isEquivalence_vectorBundleToDatum _ (exists_prismCover_lift hf) (isAdicCoverClass_prismCover (toPrism 𝓛))

/-- **Étale descent for F-crystals** (`proofs.md`, 9.9). -/
theorem isEquivalence_fCrystalToDatum : (Fiber.fCrystalToDatum (lifts f 𝓛) (Functor.whiskerLeft (toPrism 𝓛) (frobenius p))
    (Functor.whiskerLeft (toPrism 𝓛) (toAwayRing p))).IsEquivalence :=
  Fiber.isEquivalence_fCrystalToDatum _ (exists_prismCover_lift hf) _ _ (isAdicCoverClass_prismCover (toPrism 𝓛)) (isAway_whiskerLeft _)
    fun X ↦ toAwayRing_injective p ((toPrism 𝓛).obj X)

/-! ### Pairs and triples -/

omit hf

section

variable {𝓛} {R'' : CompleteRing.{u} p} {q₀ q₁ : R' ⟶ R''}

/-- Two maps `R' ⟶ R''` that agree on `R` give two maps out of `R'` for every map out of `R''`. -/
def pairMap (w : f ≫ q₀ = f ≫ q₁) : lifts (f ≫ q₀) 𝓛 ⟶ Fiber.pairs (lifts f 𝓛) where
  app X := TypeCat.ofHom fun r ↦ (⟨(CompleteRing.toRing p).map q₀ ≫ r.hom, (Category.assoc _ _ _).symm.trans r.w⟩,
    ⟨(CompleteRing.toRing p).map q₁ ≫ r.hom, (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k ↦ (CompleteRing.toRing p).map k ≫ r.hom) w).symm.trans r.w)⟩)
  naturality X Y g := by
    refine ConcreteCategory.hom_ext _ _ fun r ↦ ?_
    exact Prod.ext (Lift.ext (Category.assoc _ _ _).symm) (Lift.ext (Category.assoc _ _ _).symm)

/-- If `R''` is the completed tensor product of `R'` with itself, then the maps out of `R''` are the pairs of maps out of `R'`. -/
theorem bijective_pairMap (sq : IsPushout ((ofRing p).map f) ((ofRing p).map f) ((ofRing p).map q₀) ((ofRing p).map q₁)) (w : f ≫ q₀ = f ≫ q₁)
    (X : LogPrismOver 𝓛) : Function.Bijective ((pairMap (𝓛 := 𝓛) w).app X) := by
  constructor
  · intro r s h
    have h1 := congrArg (fun z ↦ Lift.hom z.1) h
    have h2 := congrArg (fun z ↦ Lift.hom z.2) h
    exact Lift.ext (sq.hom_ext (W := SpfCat.quot X.base.right) (k := r.hom) (l := s.hom) h1 h2)
  · rintro ⟨r, s⟩
    let t := sq.desc (W := SpfCat.quot X.base.right) r.hom s.hom (r.w.trans s.w.symm)
    have h1 : (ofRing p).map q₀ ≫ t = SpfCat.homMk r.hom := sq.inl_desc _ _ _
    have h2 : (ofRing p).map q₁ ≫ t = SpfCat.homMk s.hom := sq.inr_desc _ _ _
    exact ⟨⟨t, (Category.assoc _ _ _).trans ((congrArg _ h1).trans r.w)⟩, Prod.ext (Lift.ext h1) (Lift.ext h2)⟩

theorem pairMap_proj_zero (w : f ≫ q₀ = f ≫ q₁) : pairMap (𝓛 := 𝓛) w ≫ Fiber.proj _ 0 = liftMap rfl := rfl

theorem pairMap_proj_one (w : f ≫ q₀ = f ≫ q₁) : pairMap (𝓛 := 𝓛) w ≫ Fiber.proj _ 1 = liftMap w.symm := rfl

/-- **Log prisms over `R''` are log prisms over `R` with two maps from `R'`.** -/
noncomputable def toPairs {𝓛'' : PrelogStructure (structureRing p) (SpfCat.ring R'')} {h'' : HomOver ((ofRing p).map (f ≫ q₀)) 𝓛.monoid 𝓛''.monoid}
    (H'' : IsInverseImage h'') (w : f ≫ q₀ = f ≫ q₁) : LogPrismOver 𝓛'' ⥤ (Fiber.pairs (lifts f 𝓛)).Elements :=
  toElements H'' ⋙ (pairMap w).mapElements

theorem isEquivalence_toPairs {𝓛'' : PrelogStructure (structureRing p) (SpfCat.ring R'')}
    {h'' : HomOver ((ofRing p).map (f ≫ q₀)) 𝓛.monoid 𝓛''.monoid} (H'' : IsInverseImage h'')
    (sq : IsPushout ((ofRing p).map f) ((ofRing p).map f) ((ofRing p).map q₀) ((ofRing p).map q₁)) (w : f ≫ q₀ = f ≫ q₁) :
    (toPairs H'' w).IsEquivalence :=
  have := isEquivalence_toElements H''
  have := Fiber.isEquivalence_mapElements (pairMap (𝓛 := 𝓛) w) (bijective_pairMap sq w)
  Functor.isEquivalence_trans _ _

variable {R₃ : CompleteRing.{u} p} {e₀₁ e₁₂ : R'' ⟶ R₃}

/-- The maps `e₀₁, e₁₂ : R'' ⟶ R'''` give three maps `R' ⟶ R'''`, and so three maps out of `R'` for every map out of `R'''`. -/
def tripleMap (w : f ≫ q₀ = f ≫ q₁) (w' : q₁ ≫ e₀₁ = q₀ ≫ e₁₂) : lifts (f ≫ q₀ ≫ e₀₁) 𝓛 ⟶ Fiber.triples (lifts f 𝓛) where
  app X := TypeCat.ofHom fun r ↦ ((liftMap rfl).app X r, (liftMap (q := q₁ ≫ e₀₁) (by rw [← Category.assoc, ← w, Category.assoc])).app X r,
    (liftMap (q := q₁ ≫ e₁₂) (by rw [← Category.assoc, ← w, Category.assoc, ← w', ← Category.assoc, ← w, Category.assoc])).app X r)
  naturality X Y g := by
    refine ConcreteCategory.hom_ext _ _ fun r ↦ ?_
    exact Prod.ext (Lift.ext (Category.assoc _ _ _).symm) (Prod.ext (Lift.ext (Category.assoc _ _ _).symm) (Lift.ext (Category.assoc _ _ _).symm))

/-- If moreover `R'''` is the completed tensor product of `R''` with itself over `R'`, then the maps out of `R'''` are the triples of maps out of
`R'`. -/
theorem bijective_tripleMap (sq : IsPushout ((ofRing p).map f) ((ofRing p).map f) ((ofRing p).map q₀) ((ofRing p).map q₁)) (w : f ≫ q₀ = f ≫ q₁)
    (sq' : IsPushout ((ofRing p).map q₁) ((ofRing p).map q₀) ((ofRing p).map e₀₁) ((ofRing p).map e₁₂)) (w' : q₁ ≫ e₀₁ = q₀ ≫ e₁₂)
    (X : LogPrismOver 𝓛) : Function.Bijective ((tripleMap (𝓛 := 𝓛) w w').app X) := by
  constructor
  · intro r s h
    have h0 := congrArg (fun z ↦ Lift.hom z.1) h
    have h1 := congrArg (fun z ↦ Lift.hom z.2.1) h
    have h2 := congrArg (fun z ↦ Lift.hom z.2.2) h
    let r' : SpfCat.ring R₃ ⟶ SpfCat.quot X.base.right := SpfCat.homMk r.hom
    let s' : SpfCat.ring R₃ ⟶ SpfCat.quot X.base.right := SpfCat.homMk s.hom
    have h3 : (ofRing p).map e₀₁ ≫ r' = (ofRing p).map e₀₁ ≫ s' := sq.hom_ext h0 h1
    have h1' : (ofRing p).map q₁ ≫ (ofRing p).map e₀₁ ≫ r' = (ofRing p).map q₁ ≫ (ofRing p).map e₀₁ ≫ s' := h1
    have h4 : (ofRing p).map e₁₂ ≫ r' = (ofRing p).map e₁₂ ≫ s' := sq.hom_ext ((sq'.w_assoc r').symm.trans (h1'.trans (sq'.w_assoc s'))) h2
    exact Lift.ext (sq'.hom_ext (k := r') (l := s') h3 h4)
  · rintro ⟨r₀, r₁, r₂⟩
    obtain ⟨a, ha⟩ := (bijective_pairMap sq w X).2 (r₀, r₁)
    obtain ⟨b, hb⟩ := (bijective_pairMap sq w X).2 (r₁, r₂)
    have h1 := congrArg (fun z ↦ Lift.hom z.1) ha
    have h2 := congrArg (fun z ↦ Lift.hom z.2) ha
    have h3 := congrArg (fun z ↦ Lift.hom z.1) hb
    have h4 := congrArg (fun z ↦ Lift.hom z.2) hb
    let t := sq'.desc (W := SpfCat.quot X.base.right) a.hom b.hom (h2.trans h3.symm)
    have h5 : (ofRing p).map e₀₁ ≫ t = SpfCat.homMk a.hom := sq'.inl_desc _ _ _
    have h6 : (ofRing p).map e₁₂ ≫ t = SpfCat.homMk b.hom := sq'.inr_desc _ _ _
    have h7 : (ofRing p).map q₀ ≫ (ofRing p).map e₀₁ ≫ t = SpfCat.homMk r₀.hom := (congrArg _ h5).trans h1
    have h8 : (ofRing p).map q₁ ≫ (ofRing p).map e₀₁ ≫ t = SpfCat.homMk r₁.hom := (congrArg _ h5).trans h2
    have h9 : (ofRing p).map q₁ ≫ (ofRing p).map e₁₂ ≫ t = SpfCat.homMk r₂.hom := (congrArg _ h6).trans h4
    exact ⟨⟨t, (congrArg ((ofRing p).map f ≫ ·) h7).trans r₀.w⟩, Prod.ext (Lift.ext h7) (Prod.ext (Lift.ext h8) (Lift.ext h9))⟩

/-- **Log prisms over `R'''` are log prisms over `R` with three maps from `R'`.** -/
noncomputable def toTriples {𝓛₃ : PrelogStructure (structureRing p) (SpfCat.ring R₃)}
    {h₃ : HomOver ((ofRing p).map (f ≫ q₀ ≫ e₀₁)) 𝓛.monoid 𝓛₃.monoid} (H₃ : IsInverseImage h₃) (w : f ≫ q₀ = f ≫ q₁) (w' : q₁ ≫ e₀₁ = q₀ ≫ e₁₂) :
    LogPrismOver 𝓛₃ ⥤ (Fiber.triples (lifts f 𝓛)).Elements := toElements H₃ ⋙ (tripleMap w w').mapElements

theorem isEquivalence_toTriples {𝓛₃ : PrelogStructure (structureRing p) (SpfCat.ring R₃)}
    {h₃ : HomOver ((ofRing p).map (f ≫ q₀ ≫ e₀₁)) 𝓛.monoid 𝓛₃.monoid} (H₃ : IsInverseImage h₃)
    (sq : IsPushout ((ofRing p).map f) ((ofRing p).map f) ((ofRing p).map q₀) ((ofRing p).map q₁)) (w : f ≫ q₀ = f ≫ q₁)
    (sq' : IsPushout ((ofRing p).map q₁) ((ofRing p).map q₀) ((ofRing p).map e₀₁) ((ofRing p).map e₁₂)) (w' : q₁ ≫ e₀₁ = q₀ ≫ e₁₂) :
    (toTriples H₃ w w').IsEquivalence :=
  have := isEquivalence_toElements H₃
  have := Fiber.isEquivalence_mapElements (tripleMap (𝓛 := 𝓛) w w') (bijective_tripleMap sq w sq' w')
  Functor.isEquivalence_trans _ _

end

/-- Completed tensor products with étale algebras exist. -/
theorem _root_.TauCeti.CompleteRing.exists_isPushout {f : R ⟶ R'} (hf : CompleteRing.isEtale p f) {S : CompleteRing.{u} p} (g : R ⟶ S) :
    ∃ (T : CompleteRing.{u} p) (h : R' ⟶ T) (i : S ⟶ T), IsPushout ((ofRing p).map f) ((ofRing p).map g) ((ofRing p).map h) ((ofRing p).map i) ∧
      CompleteRing.isEtale p i := by
  obtain ⟨D, h, i, sq, hi, -⟩ := EtaleGeometry.exists_isPushout (f := (ofRing p).map f) hf ((ofRing p).map g)
  obtain T | T := D
  · exact ⟨T, h, i, sq, hi⟩
  · exact hi.elim

end LogPrismOver

end TauCeti
