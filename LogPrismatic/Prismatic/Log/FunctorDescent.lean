/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Family
public import LogPrismatic.Crystal.FamilyDescent
public import LogPrismatic.Prismatic.Etale.CoverOver
public import LogPrismatic.Prismatic.Log.FunctorSite

/-!
# Étale descent for crystals over a functor

Let `𝓛` be a log structure on a functor `X` and let `u i : Y i ⟶ X` be an étale locally surjective family, for example an open cover of a `p`-adic formal
scheme. Crystals over `(X, 𝓛)` are families of crystals over the `(Y i, 𝓛|Y i)` with a descent datum (`proofs.md`, 11.6, 11.7 and 11.10 (c)). Nothing is
assumed about the fibre products `Y i ×_X Y j`.

The functor to sets for the descent is `F Z = Σ i, {lifts of the point of Z to Y i}`. Modules on the elements of `F` are families of modules on the
log prisms over the `Y i`, and modules on the elements of `F × F` are families of modules on the log prisms over the `Y i ×_X Y j`.

## Main definitions

* `LogPrismOverFunctor.familyLifts 𝓛 u`: the functor `F`.
* `LogPrismOverFunctor.toFamily 𝓛 u i`: the functor from log prisms over `Y i` to the elements of `F`.
* `LogPrismOverFunctor.toFamilyPairs 𝓛 u i j`, `LogPrismOverFunctor.toFamilyTriples 𝓛 u i j k`: the same for `F × F` and `F × F × F`.

## Main results

* `LogPrismOverFunctor.isFamilyCovered`: every log prism has a cover by a product of log prisms over the `Y i`.
* `LogPrismOverFunctor.isEquivalence_crystalToDatum`, `LogPrismOverFunctor.isEquivalence_vectorBundleToDatum`,
  `LogPrismOverFunctor.isEquivalence_fCrystalToDatum`: **étale descent**.
* `LogPrismOverFunctor.isEquivalence_crystal_toFamily`, and the same for vector bundles and F-crystals: the objects in a descent datum are families
  of crystals on the log prisms over the `Y i`.
* `LogPrismOverFunctor.bijective_restrict_toFamilyPairs`, `LogPrismOverFunctor.bijective_restrict_toFamilyTriples`: homomorphisms of modules on the
  pairs and the triples are families of homomorphisms on the log prisms over `Y i ×_X Y j` and `Y i ×_X Y j ×_X Y k`.
* `LogPrismOverFunctor.bijective_restrict_toFamilyPairsModel`, `LogPrismOverFunctor.bijective_restrict_toFamilyTriplesModel`: the same for other functors with the
  points of the fibre products.
* `LogPrismOverFunctor.isEquivalence_crystal_of_isDisjointUnion`, and the same for vector bundles and F-crystals: on a disjoint union, crystals are
  families of crystals.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure FormalFunctor

open SpfCat (structureRing ofPrism ofRing completeRing)

variable {p : ℕ} [Fact p.Prime] {X : FormalFunctor.{u} p}

namespace LogPrismOverFunctor

variable (𝓛 : LogFamily (structureRing p) X.onSpf) {κ : Type u} {Y : κ → FormalFunctor.{u} p} (u : ∀ i, Y i ⟶ X)

/-- **The functor for descent along a family**: `Z ↦ Σ i, {lifts of the point of Z to Y i}`. -/
noncomputable abbrev familyLifts : LogPrismOverFunctor 𝓛 ⥤ Type u := Fiber.sigma fun i ↦ lifts 𝓛 (u i)

variable {𝓛}

/-- Base change along a map of points. The property `P` makes the equality of the objects invisible. -/
theorem exists_baseChange_of (Z : LogPrismOverFunctor 𝓛) {S : X.onPrism.Elements} (g : Z.base ⟶ S)
    (P : ∀ S : X.onPrism.Elements, (Z.base ⟶ S) → Prop) (h : P S g) : ∃ (Y : LogPrismOverFunctor 𝓛) (f : Z ⟶ Y), P Y.base (Hom.base f) := by
  obtain ⟨Y, f, rfl, he⟩ := Z.exists_baseChange g
  obtain rfl : Hom.base f = g := (Category.comp_id _).symm.trans he
  exact ⟨Y, f, h⟩

/-- The form of `exists_baseChange_of` for families. -/
theorem exists_baseChange_family {ι : Type} (Z : LogPrismOverFunctor 𝓛) {S : ι → X.onPrism.Elements} (g : ∀ i, Z.base ⟶ S i)
    (P : ∀ S : ι → X.onPrism.Elements, (∀ i, Z.base ⟶ S i) → Prop) (h : P S g) :
    ∃ (Y : ι → LogPrismOverFunctor 𝓛) (f : ∀ i, Z ⟶ Y i), P (fun i ↦ (Y i).base) fun i ↦ Hom.base (f i) := by
  choose Y f e he using fun i ↦ Z.exists_baseChange (g i)
  obtain rfl : (fun i ↦ (Y i).base) = S := funext e
  obtain rfl : (fun i ↦ Hom.base (f i)) = g := funext fun i ↦ (Category.comp_id _).symm.trans (he i)
  exact ⟨Y, f, h⟩

variable {u}

/-- **Every log prism has a cover by a finite product of log prisms over the `Y i`** (`proofs.md`, 11.6). -/
theorem isFamilyCovered (hu : IsEtaleLocallySurjective u) :
    IsFamilyCovered (toPrism 𝓛 ⋙ ring p) (prismCover (toPrism 𝓛)) (Fiber.isInhabited (familyLifts 𝓛 u)) := fun Z ↦ by
  let R : CompleteRing.{u} p := (completeRing p).obj ((ofPrism p).obj Z.base.obj)
  let t : X.obj R := Z.base.val
  let ρ : SpfCat.ring R ⟶ (ofPrism p).obj Z.base.obj := SpfCat.homMk (𝟙 _)
  obtain ⟨ι, _, S, f, hf, hs⟩ := hu R t
  choose i s hs using hs
  obtain ⟨hf, hc⟩ := CompleteRing.isEtaleCovering_iff.mp hf
  obtain ⟨B, c, -, hc', r⟩ := exists_etaleCover_over ρ hc
  choose r hr using r
  -- the points of the `Y i` with values in the members of the cover
  have hs' (j : ι) : (onPrismMap (u (i j))).app (B j) ((Y (i j)).onSpf.map (r j) (s j)) = X.onPrism.map (c j) Z.base.val := by
    refine (NatTrans.naturality_apply (onSpfMap (u (i j))) (r j) _).trans ((congrArg (X.onSpf.map (r j)) (hs j)).trans ?_)
    have h1 : X.onSpf.map ((ofRing p).map (f j) ≫ r j) (spfPoint t) = X.onSpf.map (ρ ≫ (ofPrism p).map (c j)) (spfPoint t) :=
      congrArg (fun k : SpfCat.ring R ⟶ (ofPrism p).obj (B j) ↦ X.onSpf.map k (spfPoint t)) (hr j)
    refine (X.onSpf.map_comp_apply ((ofRing p).map (f j)) (r j) t).symm.trans (h1.trans ?_)
    exact (X.onSpf.map_comp_apply ρ _ t).trans (congrArg _ (X.map_id_apply R t))
  -- the base change of `Z` to the product of the members
  let l : Z.base.obj ⟶ BoundedPrismCat.pi B := BoundedPrismCat.lift c
  obtain ⟨C, a, ha, q, hq, hq'⟩ := Z.exists_baseChange_of (S := X.onPrism.elementsMk _ (X.onPrism.map l Z.base.val)) ⟨l, rfl⟩
    (fun S g ↦ isCover p g.hom ∧ ∃ q : ∀ j, S.obj ⟶ B j, IsDisjointCover q ∧ ∀ j, X.onPrism.map (q j) S.val = X.onPrism.map (c j) Z.base.val)
    ⟨hc', proj B, isDisjointCover_proj B, fun j ↦ (X.onPrism.map_comp_apply _ _ _).symm.trans
      (congrArg (fun k ↦ X.onPrism.map k Z.base.val) (lift_proj B c j))⟩
  obtain ⟨D, b, hb, hb'⟩ := C.exists_baseChange_family (S := fun j ↦ X.onPrism.elementsMk (B j) (X.onPrism.map (c j) Z.base.val))
    (fun j ↦ ⟨q j, hq' j⟩) (fun S g ↦ IsDisjointCover (fun j ↦ (g j).hom) ∧ ∀ j, ∃ y, (onPrismMap (u (i j))).app (S j).obj y = (S j).val)
    ⟨hq, fun j ↦ ⟨_, hs' j⟩⟩
  exact ⟨C, a, ha, ι, inferInstance, D, b, fun j ↦ ⟨⟨i j, (hb' j).choose, (hb' j).choose_spec⟩⟩, isProductFamily_of_isDisjointCover (toPrism 𝓛) hb⟩

section Descent

variable (𝓛) (hu : IsEtaleLocallySurjective u)
include hu

/-- **Étale descent for crystals of modules** over the rings `A / ((p) + I) ^ n` (`proofs.md`, 11.6). -/
theorem isEquivalence_crystalToDatum (n : ℕ) :
    (Fiber.crystalToDatum (familyLifts 𝓛 u) (𝒪 := ((adicIdeal p).restrict (toPrism 𝓛)).level n)).IsEquivalence :=
  Fiber.isEquivalence_crystalToDatum_of_isFamilyCovered _ ((isFamilyCovered hu).level _ n) ((isAdicCoverClass_prismCover (toPrism 𝓛)).level n)

/-- **Étale descent for vector bundles** (`proofs.md`, 11.6). -/
theorem isEquivalence_vectorBundleToDatum : (Fiber.vectorBundleToDatum (familyLifts 𝓛 u) (𝒪 := toPrism 𝓛 ⋙ ring p)).IsEquivalence :=
  Fiber.isEquivalence_vectorBundleToDatum_of_isFamilyCovered _ (isFamilyCovered hu) (isAdicCoverClass_prismCover (toPrism 𝓛))

/-- **Étale descent for F-crystals** (`proofs.md`, 11.6). -/
theorem isEquivalence_fCrystalToDatum : (Fiber.fCrystalToDatum (familyLifts 𝓛 u) (Functor.whiskerLeft (toPrism 𝓛) (frobenius p))
    (Functor.whiskerLeft (toPrism 𝓛) (toAwayRing p))).IsEquivalence :=
  Fiber.isEquivalence_fCrystalToDatum_of_isFamilyCovered _ (isFamilyCovered hu) _ _ (isAdicCoverClass_prismCover (toPrism 𝓛)) (isAway_whiskerLeft _)
    fun Z ↦ toAwayRing_injective p ((toPrism 𝓛).obj Z)

end Descent

/-! ### The data for descent, as families -/

section Family

variable (𝓛 u)

/-- The fibre product of two members of the family, with its map to `X`. -/
abbrev fiberMap (i j : κ) : fiberProd (u i) (u j) ⟶ X := fiberFst (u i) (u j) ≫ u i

/-- The fibre product of three members of the family, with its map to `X`. -/
abbrev fiberMap₃ (i j k : κ) : fiberProd (fiberMap u i j) (u k) ⟶ X := fiberFst (fiberMap u i j) (u k) ≫ fiberMap u i j

/-- A lift of the point to `Y i ×_X Y j` is a pair of lifts. -/
def pairMap : (Fiber.sigma fun z : κ × κ ↦ lifts 𝓛 (fiberMap u z.1 z.2)) ⟶ Fiber.pairs (familyLifts 𝓛 u) where
  app _ := TypeCat.ofHom fun z ↦ (⟨z.1.1, ⟨z.2.1.1.1, z.2.2⟩⟩, ⟨z.1.2, ⟨z.2.1.1.2, z.2.1.2.symm.trans z.2.2⟩⟩)
  naturality _ _ _ := rfl

theorem bijective_pairMap (Z : LogPrismOverFunctor 𝓛) : Function.Bijective ((pairMap 𝓛 u).app Z) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i, j⟩, ⟨⟨⟨a, b⟩, hab⟩, ha⟩⟩ ⟨⟨i', j'⟩, ⟨⟨⟨a', b'⟩, hab'⟩, ha'⟩⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj h1
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj h2
    obtain rfl : a = a' := congrArg Subtype.val (eq_of_heq h1)
    obtain rfl : b = b' := congrArg Subtype.val (eq_of_heq h2)
    rfl
  · rintro ⟨⟨i, a, ha⟩, ⟨j, b, hb⟩⟩
    exact ⟨⟨(i, j), ⟨⟨(a, b), ha.trans hb.symm⟩, ha⟩⟩, rfl⟩

/-- A lift of the point to `Y i ×_X Y j ×_X Y k` is a triple of lifts. -/
def tripleMap : (Fiber.sigma fun z : κ × κ × κ ↦ lifts 𝓛 (fiberMap₃ u z.1 z.2.1 z.2.2)) ⟶ Fiber.triples (familyLifts 𝓛 u) where
  app _ := TypeCat.ofHom fun z ↦ (⟨z.1.1, ⟨z.2.1.1.1.1.1, z.2.2⟩⟩, ⟨z.1.2.1, ⟨z.2.1.1.1.1.2, z.2.1.1.1.2.symm.trans z.2.2⟩⟩,
    ⟨z.1.2.2, ⟨z.2.1.1.2, z.2.1.2.symm.trans z.2.2⟩⟩)
  naturality _ _ _ := rfl

theorem bijective_tripleMap (Z : LogPrismOverFunctor 𝓛) : Function.Bijective ((tripleMap 𝓛 u).app Z) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i, j, k⟩, ⟨⟨⟨⟨⟨a, b⟩, hab⟩, c⟩, hc⟩, ha⟩⟩ ⟨⟨i', j', k'⟩, ⟨⟨⟨⟨⟨a', b'⟩, hab'⟩, c'⟩, hc'⟩, ha'⟩⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj h1
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj h2
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj h3
    obtain rfl : a = a' := congrArg Subtype.val (eq_of_heq h1)
    obtain rfl : b = b' := congrArg Subtype.val (eq_of_heq h2)
    obtain rfl : c = c' := congrArg Subtype.val (eq_of_heq h3)
    rfl
  · rintro ⟨⟨i, a, ha⟩, ⟨j, b, hb⟩, ⟨k, c, hc⟩⟩
    exact ⟨⟨(i, j, k), ⟨⟨(⟨(a, b), ha.trans hb.symm⟩, c), ha.trans hc.symm⟩, ha⟩⟩, rfl⟩

/-- The functor from log prisms over `Y i` to the elements of `familyLifts 𝓛 u`. -/
noncomputable abbrev toFamily (i : κ) : LogPrismOverFunctor (𝓛.pullback (onSpfMap (u i))) ⥤ (familyLifts 𝓛 u).Elements :=
  Fiber.member (fun i ↦ toElements 𝓛 (u i)) (𝟙 (familyLifts 𝓛 u)) i

/-- The functor from log prisms over `Y i ×_X Y j` to the pairs of elements of `familyLifts 𝓛 u`. -/
noncomputable abbrev toFamilyPairs (z : κ × κ) :
    LogPrismOverFunctor (𝓛.pullback (onSpfMap (fiberMap u z.1 z.2))) ⥤ (Fiber.pairs (familyLifts 𝓛 u)).Elements :=
  Fiber.member (fun z : κ × κ ↦ toElements 𝓛 (fiberMap u z.1 z.2)) (pairMap 𝓛 u) z

/-- The functor from log prisms over `Y i ×_X Y j ×_X Y k` to the triples of elements of `familyLifts 𝓛 u`. -/
noncomputable abbrev toFamilyTriples (z : κ × κ × κ) :
    LogPrismOverFunctor (𝓛.pullback (onSpfMap (fiberMap₃ u z.1 z.2.1 z.2.2))) ⥤ (Fiber.triples (familyLifts 𝓛 u)).Elements :=
  Fiber.member (fun z : κ × κ × κ ↦ toElements 𝓛 (fiberMap₃ u z.1 z.2.1 z.2.2)) (tripleMap 𝓛 u) z

variable {𝒪 L : LogPrismOverFunctor 𝓛 ⥤ CommRingCat.{u}}

/-- **The crystals in a descent datum are families of crystals** on the log prisms over the `Y i` (`proofs.md`, 11.10 (c)). -/
theorem isEquivalence_crystal_toFamily :
    (Functor.pi' fun i ↦ Crystal.restrict (𝒪 := Functor.Elements.π (familyLifts 𝓛 u) ⋙ 𝒪) (toFamily 𝓛 u i)).IsEquivalence :=
  Fiber.isEquivalence_crystal_member _ _ fun _ ↦ Function.bijective_id

/-- The same for vector bundles. -/
theorem isEquivalence_vectorBundle_toFamily :
    (Functor.pi' fun i ↦ VectorBundle.restrict (𝒪 := Functor.Elements.π (familyLifts 𝓛 u) ⋙ 𝒪) (toFamily 𝓛 u i)).IsEquivalence :=
  Fiber.isEquivalence_vectorBundle_member _ _ fun _ ↦ Function.bijective_id

/-- The same for F-crystals. -/
theorem isEquivalence_fCrystal_toFamily (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L) :
    (Functor.pi' fun i ↦ FCrystal.restrict (φ := Functor.whiskerLeft (Functor.Elements.π (familyLifts 𝓛 u)) φ)
      (α := Functor.whiskerLeft (Functor.Elements.π (familyLifts 𝓛 u)) α) (toFamily 𝓛 u i)).IsEquivalence :=
  Fiber.isEquivalence_fCrystal_member _ _ (fun _ ↦ Function.bijective_id) φ α

/-- **The homomorphisms in a descent datum are families of homomorphisms** on the log prisms over the `Y i ×_X Y j`. -/
theorem bijective_restrict_toFamilyPairs (N M : OModule (Functor.Elements.π (Fiber.pairs (familyLifts 𝓛 u)) ⋙ 𝒪)) :
    Function.Bijective fun (f : N ⟶ M) z ↦ (OModule.restrict (𝒪 := Functor.Elements.π (Fiber.pairs (familyLifts 𝓛 u)) ⋙ 𝒪) (toFamilyPairs 𝓛 u z)).map f :=
  Fiber.bijective_restrict_member _ _ (bijective_pairMap 𝓛 u) N M

/-- The cocycle condition in a descent datum can be checked on the log prisms over the `Y i ×_X Y j ×_X Y k`. -/
theorem bijective_restrict_toFamilyTriples (N M : OModule (Functor.Elements.π (Fiber.triples (familyLifts 𝓛 u)) ⋙ 𝒪)) :
    Function.Bijective fun (f : N ⟶ M) z ↦
      (OModule.restrict (𝒪 := Functor.Elements.π (Fiber.triples (familyLifts 𝓛 u)) ⋙ 𝒪) (toFamilyTriples 𝓛 u z)).map f :=
  Fiber.bijective_restrict_member _ _ (bijective_tripleMap 𝓛 u) N M

/-! The fibre products may be replaced by functors `P z` with the same points, for example by those of the intersections of open subsets. -/

section Model

variable {ζ : Type u} {P G : ζ → FormalFunctor.{u} p} (g : ∀ z, G z ⟶ X) (a : ∀ z, P z ⟶ G z)

/-- The map on lifts for a family of maps of functors over `X`. -/
def familyMap : (Fiber.sigma fun z ↦ lifts 𝓛 (a z ≫ g z)) ⟶ Fiber.sigma fun z ↦ lifts 𝓛 (g z) where
  app _ := TypeCat.ofHom fun z ↦ ⟨z.1, ⟨(onPrismMap (a z.1)).app _ z.2.1, z.2.2⟩⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦
    congrArg (fun w ↦ (⟨z.1, w⟩ : Σ z, (lifts 𝓛 (g z)).obj _)) (Subtype.ext (NatTrans.naturality_apply (onPrismMap (a z.1)) (Hom.base f).hom z.2.1))

variable {H : LogPrismOverFunctor 𝓛 ⥤ Type u} (η : (Fiber.sigma fun z ↦ lifts 𝓛 (g z)) ⟶ H)

/-- The functor from log prisms over `P z` to the elements of `H`, if a family of lifts to the `G z` gives an element of `H`. -/
noncomputable abbrev toModel (z : ζ) : LogPrismOverFunctor (𝓛.pullback (onSpfMap (a z ≫ g z))) ⥤ H.Elements :=
  Fiber.member (F := fun z ↦ lifts 𝓛 (a z ≫ g z)) (fun z ↦ toElements 𝓛 (a z ≫ g z)) (familyMap 𝓛 g a ≫ η) z

variable {a} (ha : ∀ z T, Function.Bijective ((a z).app T))
include ha

theorem bijective_familyMap (Z : LogPrismOverFunctor 𝓛) : Function.Bijective ((familyMap 𝓛 g a).app Z) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, x, hx⟩ ⟨z', y, hy⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    obtain rfl : x = y := (ha z _).1 (congrArg Subtype.val (eq_of_heq h))
    rfl
  · rintro ⟨z, y, hy⟩
    obtain ⟨x, rfl⟩ := (ha z _).2 y
    exact ⟨⟨z, x, hy⟩, rfl⟩

theorem bijective_restrict_toModel (hη : ∀ Z, Function.Bijective (η.app Z)) (N M : OModule (Functor.Elements.π H ⋙ 𝒪)) :
    Function.Bijective fun (f : N ⟶ M) z ↦ (OModule.restrict (𝒪 := Functor.Elements.π H ⋙ 𝒪) (toModel 𝓛 g a η z)).map f :=
  have h (Z : LogPrismOverFunctor 𝓛) : Function.Bijective ((familyMap 𝓛 g a ≫ η).app Z) :=
    Function.Bijective.comp (g := η.app Z) (f := (familyMap 𝓛 g a).app Z) (hη Z) (bijective_familyMap 𝓛 g ha Z)
  Fiber.bijective_restrict_member (fun z ↦ toElements 𝓛 (a z ≫ g z)) (familyMap 𝓛 g a ≫ η) h N M

end Model

/-- **The homomorphisms in a descent datum**, for functors `P i j` with the points of `Y i ×_X Y j`. -/
theorem bijective_restrict_toFamilyPairsModel {P : κ × κ → FormalFunctor.{u} p} {a : ∀ z, P z ⟶ fiberProd (u z.1) (u z.2)}
    (ha : ∀ z T, Function.Bijective ((a z).app T)) (N M : OModule (Functor.Elements.π (Fiber.pairs (familyLifts 𝓛 u)) ⋙ 𝒪)) :
    Function.Bijective fun (f : N ⟶ M) z ↦ (OModule.restrict (𝒪 := Functor.Elements.π (Fiber.pairs (familyLifts 𝓛 u)) ⋙ 𝒪)
      (toModel 𝓛 (fun z : κ × κ ↦ fiberMap u z.1 z.2) a (pairMap 𝓛 u) z)).map f :=
  bijective_restrict_toModel 𝓛 (fun z : κ × κ ↦ fiberMap u z.1 z.2) (pairMap 𝓛 u) ha (bijective_pairMap 𝓛 u) N M

/-- The cocycle condition in a descent datum, for functors `Q i j k` with the points of `Y i ×_X Y j ×_X Y k`. -/
theorem bijective_restrict_toFamilyTriplesModel {Q : κ × κ × κ → FormalFunctor.{u} p} {b : ∀ z, Q z ⟶ fiberProd (fiberMap u z.1 z.2.1) (u z.2.2)}
    (hb : ∀ z T, Function.Bijective ((b z).app T)) (N M : OModule (Functor.Elements.π (Fiber.triples (familyLifts 𝓛 u)) ⋙ 𝒪)) :
    Function.Bijective fun (f : N ⟶ M) z ↦ (OModule.restrict (𝒪 := Functor.Elements.π (Fiber.triples (familyLifts 𝓛 u)) ⋙ 𝒪)
      (toModel 𝓛 (fun z : κ × κ × κ ↦ fiberMap₃ u z.1 z.2.1 z.2.2) b (tripleMap 𝓛 u) z)).map f :=
  bijective_restrict_toModel 𝓛 (fun z : κ × κ × κ ↦ fiberMap₃ u z.1 z.2.1 z.2.2) (tripleMap 𝓛 u) hb (bijective_tripleMap 𝓛 u) N M

end Family

/-! ### Disjoint unions -/

section DisjointUnion

/-- At most one member of a disjoint union has a lift of the point, except for the zero prism. -/
theorem isDisjoint_familyLifts (hu : IsDisjointUnion u) : Fiber.IsDisjoint (toPrism 𝓛 ⋙ ring p) (familyLifts 𝓛 u) := fun Z ↦ by
  by_cases h : Nontrivial ((quotientRing p).obj Z.base.obj)
  · refine .inl ⟨fun ⟨i, a, ha⟩ ⟨j, b, hb⟩ ↦ ?_⟩
    have h1 := hu.eq (T := (completeRing p).obj ((ofPrism p).obj Z.base.obj)) h a b (ha.trans hb.symm)
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj h1
    obtain rfl : a = b := eq_of_heq h1
    rfl
  · have h1 : Subsingleton (Z.base.obj.obj ⧸ Z.base.obj.prism.ideal) := not_nontrivial_iff_subsingleton.mp h
    have h2 := Ideal.Quotient.subsingleton_iff.mp h1
    have h3 : IsUnit (0 : Z.base.obj.obj) := Ideal.isUnit_of_sub_one_mem_jacobson 0
      (Z.base.obj.prism.ideal_le_jacobson ((Ideal.eq_top_iff_one _).mp h2 |> fun h ↦ by simpa using h))
    exact .inr (subsingleton_of_zero_eq_one (isUnit_zero_iff.mp h3))

variable (𝓛) (hu : IsDisjointUnion u)
include hu

/-- **Crystals on a disjoint union are families of crystals** (`proofs.md`, 11.7). -/
theorem isEquivalence_crystal_of_isDisjointUnion (n : ℕ) :
    (Functor.pi' fun i ↦ Crystal.restrict (𝒪 := ((adicIdeal p).restrict (toPrism 𝓛)).level n) (restrict 𝓛 (u i))).IsEquivalence :=
  @Functor.isEquivalence_trans _ _ _ _ _ _ (Crystal.restrict (𝒪 := ((adicIdeal p).restrict (toPrism 𝓛)).level n) (Functor.Elements.π _)) _
    (Fiber.isEquivalence_restrict_π ((isDisjoint_familyLifts hu).level _ n)
      ((isFamilyCovered hu.isEtaleLocallySurjective).level _ n) ((isAdicCoverClass_prismCover (toPrism 𝓛)).level n))
    (isEquivalence_crystal_toFamily 𝓛 u)

/-- **Vector bundles on a disjoint union are families of vector bundles** (`proofs.md`, 11.7). -/
theorem isEquivalence_vectorBundle_of_isDisjointUnion :
    (Functor.pi' fun i ↦ VectorBundle.restrict (𝒪 := toPrism 𝓛 ⋙ ring p) (restrict 𝓛 (u i))).IsEquivalence :=
  @Functor.isEquivalence_trans _ _ _ _ _ _ (VectorBundle.restrict (𝒪 := toPrism 𝓛 ⋙ ring p) (Functor.Elements.π _)) _
    (Fiber.isEquivalence_vectorBundle_restrict_π (isDisjoint_familyLifts hu) (isFamilyCovered hu.isEtaleLocallySurjective)
      (isAdicCoverClass_prismCover (toPrism 𝓛)))
    (isEquivalence_vectorBundle_toFamily 𝓛 u)

/-- **F-crystals on a disjoint union are families of F-crystals** (`proofs.md`, 11.7). -/
theorem isEquivalence_fCrystal_of_isDisjointUnion :
    (Functor.pi' fun i ↦ FCrystal.restrict (φ := Functor.whiskerLeft (toPrism 𝓛) (frobenius p))
      (α := Functor.whiskerLeft (toPrism 𝓛) (toAwayRing p)) (restrict 𝓛 (u i))).IsEquivalence := by
  have h1 := Fiber.isEquivalence_fCrystal_restrict_π (isDisjoint_familyLifts hu) (isFamilyCovered hu.isEtaleLocallySurjective)
    (Functor.whiskerLeft (toPrism 𝓛) (frobenius p)) (Functor.whiskerLeft (toPrism 𝓛) (toAwayRing p))
      (isAdicCoverClass_prismCover (toPrism 𝓛)) (isAway_whiskerLeft _) fun Z ↦ toAwayRing_injective p ((toPrism 𝓛).obj Z)
  have h2 := isEquivalence_fCrystal_toFamily 𝓛 u (Functor.whiskerLeft (toPrism 𝓛) (frobenius p)) (Functor.whiskerLeft (toPrism 𝓛) (toAwayRing p))
  exact FCrystal.isEquivalence_pi_of_comp _ _ _ (toFamily 𝓛 u) (fun i ↦ rfl) h1 h2

end DisjointUnion

end LogPrismOverFunctor

end TauCeti
