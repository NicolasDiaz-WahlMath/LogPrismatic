/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.FamilyDescent

/-!
# Families of crystals, and disjoint unions

Let `F i` be functors from `𝒟` to sets. Modules on the category of elements of `X ↦ Σ i, F i X` are the same as families of modules on the
categories of elements of the `F i`. So the descent data in `LogPrismatic.Crystal.FamilyDescent` for this functor are families of crystals with
isomorphisms on the "intersections" `F i × F j` (`proofs.md`, 11.10 (c)).

If the `F i` are disjoint, so that there is at most one pair `(i, x)` with `x ∈ F i X`, except when the ring of `X` is zero, then there is no
condition on the intersections, and crystals on `𝒟` are families of crystals on the categories of elements of the `F i` (`proofs.md`, 11.7).

## Main definitions

* `Fiber.sigma F`: the functor `X ↦ Σ i, F i X`.
* `Fiber.sigmaRestrict`: the family of restrictions of a module.

## Main results

* `Fiber.isEquivalence_sigmaRestrict`, `Fiber.isCrystal_iff_sigma`, `Fiber.isVectorBundle_iff_sigma`: modules on the elements of `sigma F` are
  families of modules.
* `Fiber.isEquivalence_restrict_π`, and the same for vector bundles and F-crystals: the case of disjoint `F i`.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2. No prisms occur.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w t

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 L : 𝒟 ⥤ CommRingCat.{u}} {K : MorphismProperty 𝒟}

namespace Fiber

/-! ### Families -/

section Sigma

variable {κ : Type t} (F : κ → 𝒟 ⥤ Type t)

/-- The functor `X ↦ Σ i, F i X`. -/
def sigma : 𝒟 ⥤ Type t where
  obj X := Σ i, (F i).obj X
  map f := TypeCat.ofHom fun z ↦ ⟨z.1, (F z.1).map f z.2⟩
  map_id X := ConcreteCategory.hom_ext _ _ fun z ↦ congrArg (fun w : (F z.1).obj X ↦ (⟨z.1, w⟩ : Σ i, (F i).obj X)) ((F z.1).map_id_apply _ z.2)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun z ↦ congrArg (fun w ↦ (⟨z.1, w⟩ : Σ i, (F i).obj _)) ((F z.1).map_comp_apply f g z.2)

/-- The inclusion of `F i`. -/
def sigmaι (i : κ) : F i ⟶ sigma F where
  app X := TypeCat.ofHom fun x ↦ ⟨i, x⟩

/-- The restrictions of a module on the elements of `sigma F` to the elements of the `F i`. -/
def sigmaRestrict : OModule (Functor.Elements.π (sigma F) ⋙ 𝒪) ⥤ ∀ i, OModule (Functor.Elements.π (F i) ⋙ 𝒪) :=
  Functor.pi' fun i ↦ OModule.restrict (𝒪 := Functor.Elements.π (sigma F) ⋙ 𝒪) (sigmaι F i).mapElements

variable {F}

/-- The elements of `sigma F` given by the elements of `F i`. -/
abbrev sigmaMk (i : κ) {X : 𝒟} (x : (F i).obj X) : (sigma F).Elements := (sigma F).elementsMk X ⟨i, x⟩

section

variable (M : ∀ i, OModule (Functor.Elements.π (F i) ⋙ 𝒪))

/-- The transition maps of the module on the elements of `sigma F` that is given by a family of modules. -/
def sigmaMap {X Y : 𝒟} (f : X ⟶ Y) {x : (sigma F).obj X} {y : (sigma F).obj Y} (h : (sigma F).map f x = y) :
    (M x.1).obj ((F x.1).elementsMk X x.2) →ₛₗ[(𝒪.map f).hom] (M y.1).obj ((F y.1).elementsMk Y y.2) :=
  h ▸ (M x.1).map (X := (F x.1).elementsMk X x.2) (Y := (F x.1).elementsMk Y ((F x.1).map f x.2)) ⟨f, rfl⟩

theorem sigmaMap_eq {X Y : 𝒟} (f : X ⟶ Y) {i : κ} {x : (F i).obj X} {y : (F i).obj Y} (h : (F i).map f x = y)
    (h' : (sigma F).map f ⟨i, x⟩ = ⟨i, y⟩) (m : (M i).obj ((F i).elementsMk X x)) :
    sigmaMap M f h' m = (M i).map (X := (F i).elementsMk X x) (Y := (F i).elementsMk Y y) ⟨f, h⟩ m := by
  subst h
  rfl

/-- The module on the elements of `sigma F` that is given by a family of modules. -/
def ofFamily : OModule (Functor.Elements.π (sigma F) ⋙ 𝒪) where
  obj z := (M z.val.1).obj ((F z.val.1).elementsMk z.obj z.val.2)
  addCommGroup z := (M z.val.1).addCommGroup ((F z.val.1).elementsMk z.obj z.val.2)
  module z := (M z.val.1).module ((F z.val.1).elementsMk z.obj z.val.2)
  map a := sigmaMap M a.hom a.map_val
  map_id z m := (sigmaMap_eq M (𝟙 z.obj) ((F z.val.1).map_id_apply _ _) _ m).trans ((M z.val.1).map_id _ m)
  map_comp {x y z} a b m := by
    obtain @⟨X, i, x⟩ := x
    obtain @⟨Y, y⟩ := y
    obtain @⟨Z, z⟩ := z
    obtain ⟨a, ha⟩ := a
    change X ⟶ Y at a
    change (sigma F).map a ⟨i, x⟩ = y at ha
    subst ha
    obtain ⟨b, hb⟩ := b
    change Y ⟶ Z at b
    change (sigma F).map b ⟨i, (F i).map a x⟩ = z at hb
    subst hb
    exact (sigmaMap_eq M (a ≫ b) ((F i).map_comp_apply a b x) _ m).trans
      ((M i).map_comp (X := (F i).elementsMk X x) (Y := (F i).elementsMk Y ((F i).map a x))
        (Z := (F i).elementsMk Z ((F i).map b ((F i).map a x))) ⟨a, rfl⟩ ⟨b, rfl⟩ m)

end

/-- **Modules on the elements of `X ↦ Σ i, F i X` are families of modules** on the elements of the `F i`. -/
theorem isEquivalence_sigmaRestrict : (sigmaRestrict (𝒪 := 𝒪) F).IsEquivalence where
  faithful := ⟨fun {N M f g} h ↦ OModule.hom_ext fun z n ↦
    congrArg (fun k ↦ OModule.Hom.app (k z.val.1) ((F z.val.1).elementsMk z.obj z.val.2) n) h⟩
  full := ⟨fun {N M} f ↦ ⟨⟨fun z ↦ (f z.val.1).app ((F z.val.1).elementsMk z.obj z.val.2), fun {x y} a n ↦ by
    obtain @⟨X, i, x⟩ := x
    obtain @⟨Y, y⟩ := y
    obtain ⟨a, ha⟩ := a
    change X ⟶ Y at a
    change (sigma F).map a ⟨i, x⟩ = y at ha
    subst ha
    exact (f i).naturality (X := (F i).elementsMk X x) (Y := (F i).elementsMk Y ((F i).map a x)) ⟨a, rfl⟩ n⟩, rfl⟩⟩
  essSurj := ⟨fun M ↦ ⟨ofFamily M, ⟨Pi.isoMk fun i ↦ OModule.isoOfBijective (M := (sigmaRestrict F).obj (ofFamily M) i) (N := M i)
    ⟨fun z ↦ (LinearMap.id : (M i).obj z →ₗ[(Functor.Elements.π (F i) ⋙ 𝒪).obj z] (M i).obj z), fun a n ↦ sigmaMap_eq M a.hom a.map_val _ n⟩
      fun _ ↦ Function.bijective_id⟩⟩⟩

theorem isCrystal_iff_sigma {N : OModule (Functor.Elements.π (sigma F) ⋙ 𝒪)} :
    N.IsCrystal _ ↔ ∀ i, ((sigmaRestrict F).obj N i).IsCrystal _ := by
  refine ⟨fun h i ↦ h.restrict _, fun h x y a ↦ ?_⟩
  obtain @⟨X, i, x⟩ := x
  obtain @⟨Y, y⟩ := y
  obtain ⟨a, ha⟩ := a
  change X ⟶ Y at a
  change (sigma F).map a ⟨i, x⟩ = y at ha
  subst ha
  exact h i (X := (F i).elementsMk X x) (Y := (F i).elementsMk Y ((F i).map a x)) ⟨a, rfl⟩

theorem isVectorBundle_iff_sigma {N : OModule (Functor.Elements.π (sigma F) ⋙ 𝒪)} :
    N.IsVectorBundle ↔ ∀ i, ((sigmaRestrict F).obj N i).IsVectorBundle :=
  ⟨fun h _ ↦ h.restrict _, fun h ↦ ⟨isCrystal_iff_sigma.mpr fun i ↦ (h i).isCrystal,
    fun z ↦ (h z.val.1).finite ((F z.val.1).elementsMk z.obj z.val.2), fun z ↦ (h z.val.1).projective ((F z.val.1).elementsMk z.obj z.val.2)⟩⟩

end Sigma

/-! ### Disjoint unions -/

section Disjoint

variable {F : 𝒟 ⥤ Type t}

variable (𝒪 F) in
/-- The set `F X` has at most one element, except when the ring `𝒪 X` is zero. -/
def IsDisjoint : Prop := ∀ X : 𝒟, Subsingleton (F.obj X) ∨ Subsingleton (𝒪.obj X)

theorem IsDisjoint.of_hom (hF : IsDisjoint 𝒪 F) (α : 𝒪 ⟶ L) : IsDisjoint L F := fun X ↦ (hF X).imp_right fun h ↦
  @RingHom.codomain_trivial _ _ _ _ (α.app X).hom h

theorem IsDisjoint.level (hF : IsDisjoint 𝒪 F) (J : IdealOn 𝒪) (n : ℕ) : IsDisjoint (J.level n) F := fun X ↦ (hF X).imp_right fun h ↦
  @RingHom.codomain_trivial _ _ _ _ (J.quot X (.op n)) h

theorem IsDisjoint.eq_or_subsingleton (hF : IsDisjoint 𝒪 F) (M : OModule (Functor.Elements.π F ⋙ 𝒪)) {X : 𝒟} (x y : F.obj X) :
    x = y ∨ Subsingleton (M.obj (F.elementsMk X y)) :=
  (hF X).imp (fun h ↦ h.elim x y) fun h ↦ @Module.subsingleton (𝒪.obj X) _ _ h _ _

theorem bijective_restrict_toInhabited (hF : IsDisjoint 𝒪 F) {N M : OModule ((isInhabited F).ι ⋙ 𝒪)} :
    Function.Bijective ((OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).map : (N ⟶ M) → _) := by
  refine (Function.bijective_iff_existsUnique _).mpr fun g ↦ existsUnique_hom g fun X x y n ↦ ?_
  obtain rfl | _ := hF.eq_or_subsingleton ((OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).obj M) x y
  · rfl
  · exact Subsingleton.elim (α := ((OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).obj M).obj (F.elementsMk X y)) _ _

section

variable (M : OModule (Functor.Elements.π F ⋙ 𝒪))

open Classical in
/-- The identity of `M (X, x)` if `x = y`, and zero otherwise. -/
noncomputable def compare {X : 𝒟} (x y : F.obj X) : M.obj (F.elementsMk X x) →ₗ[𝒪.obj X] M.obj (F.elementsMk X y) :=
  if h : x = y then h ▸ LinearMap.id else 0

theorem compare_self {X : 𝒟} (x : F.obj X) (m : M.obj (F.elementsMk X x)) : compare M x x m = m := by
  rw [compare, dite_eq_left rfl]
  rfl

variable {M}

theorem bijective_compare (hF : IsDisjoint 𝒪 F) {X : 𝒟} (x y : F.obj X) : Function.Bijective (compare M x y) := by
  obtain rfl | h := hF.eq_or_subsingleton M x y
  · exact (funext (compare_self M x) : ⇑(compare M x x) = id) ▸ Function.bijective_id
  · obtain rfl | h' := hF.eq_or_subsingleton M y x
    · exact (funext (compare_self M _) : ⇑(compare M _ _) = id) ▸ Function.bijective_id
    · exact ⟨fun _ _ _ ↦ h'.elim _ _, fun z ↦ ⟨0, h.elim _ _⟩⟩

theorem compare_compare (hF : IsDisjoint 𝒪 F) {X : 𝒟} (x y z : F.obj X) (m : M.obj (F.elementsMk X x)) :
    compare M y z (compare M x y m) = compare M x z m := by
  obtain rfl | h := hF.eq_or_subsingleton M y z
  · rw [compare_self]
  · exact h.elim _ _

theorem compare_map (hF : IsDisjoint 𝒪 F) {X Y : 𝒟} (a : X ⟶ Y) {x y : F.obj X} {x' y' : F.obj Y} (hx : F.map a x = x') (hy : F.map a y = y')
    (m : M.obj (F.elementsMk X x)) : compare M x' y' (M.map (Y := F.elementsMk Y x') ⟨a, hx⟩ m) =
      M.map (X := F.elementsMk X y) (Y := F.elementsMk Y y') ⟨a, hy⟩ (compare M x y m) := by
  subst hx hy
  obtain h | h := hF X
  · obtain rfl := h.elim x y
    rw [compare_self, compare_self]
  · have h1 : Subsingleton (𝒪.obj Y) := (𝒪.map a).hom.codomain_trivial
    exact (@Module.subsingleton (𝒪.obj Y) (M.obj (F.elementsMk Y (F.map a y))) _ h1 _ _).elim _ _

/-- The descent datum of a module, for disjoint sets. -/
noncomputable def disjointDatum (hF : IsDisjoint 𝒪 F) {Q : ObjectProperty (OModule (Functor.Elements.π F ⋙ 𝒪))} (hM : Q M) :
    DescentContext.Datum (context F 𝒪 Q) where
  obj := ⟨M, hM⟩
  iso := OModule.isoOfBijective (M := (OModule.restrict (𝒪 := Functor.Elements.π F ⋙ 𝒪) (proj F 0).mapElements).obj M)
    (N := (OModule.restrict (𝒪 := Functor.Elements.π F ⋙ 𝒪) (proj F 1).mapElements).obj M)
    ⟨fun z ↦ compare M z.val.1 z.val.2, fun a m ↦ compare_map hF a.hom (congrArg Prod.fst a.map_val) (congrArg Prod.snd a.map_val) m⟩
    fun z ↦ bijective_compare hF z.val.1 z.val.2
  cocycle := OModule.hom_ext fun z m ↦ compare_compare hF z.val.1 z.val.2.1 z.val.2.2 m

end

theorem exists_restrict_toInhabited_iso (hF : IsDisjoint 𝒪 F) {M : OModule (Functor.Elements.π F ⋙ 𝒪)} :
    ∃ N : OModule ((isInhabited F).ι ⋙ 𝒪), Nonempty ((OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).obj N ≅ M) :=
  ⟨_, ⟨descendIso (disjointDatum (Q := ⊤) (M := M) hF trivial)⟩⟩

theorem isEquivalence_restrict_toInhabited (hF : IsDisjoint 𝒪 F) :
    (Crystal.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).IsEquivalence where
  faithful := ⟨fun h ↦ ObjectProperty.hom_ext _ ((bijective_restrict_toInhabited hF).1 (congrArg (fun k ↦ k.hom) h))⟩
  full := ⟨fun f ↦ by
    obtain ⟨g, hg⟩ := (bijective_restrict_toInhabited hF).2 f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
  essSurj := ⟨fun M ↦ by
    obtain ⟨N, ⟨e⟩⟩ := exists_restrict_toInhabited_iso hF (M := M.obj)
    exact ⟨⟨N, isCrystal_restrict_iff.mp (M.property.of_iso e.symm)⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

theorem isEquivalence_vectorBundle_restrict_toInhabited (hF : IsDisjoint 𝒪 F) :
    (VectorBundle.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).IsEquivalence where
  faithful := ⟨fun h ↦ ObjectProperty.hom_ext _ ((bijective_restrict_toInhabited hF).1 (congrArg (fun k ↦ k.hom) h))⟩
  full := ⟨fun f ↦ by
    obtain ⟨g, hg⟩ := (bijective_restrict_toInhabited hF).2 f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
  essSurj := ⟨fun M ↦ by
    obtain ⟨N, ⟨e⟩⟩ := exists_restrict_toInhabited_iso hF (M := M.obj)
    exact ⟨⟨N, isVectorBundle_restrict_iff.mp (M.property.of_iso e.symm)⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

theorem isEquivalence_fCrystal_restrict_toInhabited (hF : IsDisjoint 𝒪 F) (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L) :
    (FCrystal.restrict (φ := Functor.whiskerLeft (isInhabited F).ι φ) (α := Functor.whiskerLeft (isInhabited F).ι α)
      (toInhabited F)).IsEquivalence := by
  have hb {N M : OModule ((isInhabited F).ι ⋙ L)} := bijective_restrict_toInhabited (N := N) (M := M) (hF.of_hom α)
  refine Inserter.isEquivalence_lift _ _ _ _ (P := OModule.IsVectorBundle) (P' := OModule.IsVectorBundle) (fun _ ↦ Iff.rfl)
    (fun _ ↦ Iff.rfl) (fun _ h ↦ OModule.IsFCrystal.restrict _ _ (toInhabited F) h) (fun _ _ _ _ ↦ bijective_restrict_toInhabited hF)
    (fun _ _ _ _ ↦ hb) (fun _ _ k hk ↦ isIso_of_restrict k hk) fun M hM ↦ ?_
  obtain ⟨N, e⟩ := exists_restrict_toInhabited_iso hF (M := M)
  exact ⟨N, isVectorBundle_restrict_iff.mp (hM.of_iso e.some.symm), e⟩

variable (hF : IsDisjoint 𝒪 F) (hK : IsFamilyCovered 𝒪 K (isInhabited F))
include hF hK

/-- **Crystals on a disjoint union** (`proofs.md`, 11.7). -/
theorem isEquivalence_restrict_π (HK : IsCoverClass 𝒪 K) : (Crystal.restrict (𝒪 := 𝒪) (Functor.Elements.π F)).IsEquivalence :=
  @Functor.isEquivalence_trans _ _ _ _ _ _ (Crystal.restrict (𝒪 := 𝒪) (isInhabited F).ι) _
    (Crystal.isEquivalence_restrict_of_isFamilyCovered (fun f h ↦ h.of_hom f) hK HK) (isEquivalence_restrict_toInhabited hF)

/-- **Vector bundles on a disjoint union** (`proofs.md`, 11.7). -/
theorem isEquivalence_vectorBundle_restrict_π {J : IdealOn 𝒪} [J.IsComplete] (HK : IsAdicCoverClass J K) :
    (VectorBundle.restrict (𝒪 := 𝒪) (Functor.Elements.π F)).IsEquivalence :=
  @Functor.isEquivalence_trans _ _ _ _ _ _ (VectorBundle.restrict (𝒪 := 𝒪) (isInhabited F).ι) _
    (VectorBundle.isEquivalence_restrict_of_isFamilyCovered (fun f h ↦ h.of_hom f) hK HK) (isEquivalence_vectorBundle_restrict_toInhabited hF)

/-- **F-crystals on a disjoint union** (`proofs.md`, 11.7). -/
theorem isEquivalence_fCrystal_restrict_π (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L) {J I : IdealOn 𝒪} [J.IsComplete]
    (HK : IsAdicCoverClass J K) (hα : I.IsAway α) (hI : ∀ X, Function.Injective (α.app X).hom) :
    (FCrystal.restrict (φ := φ) (α := α) (Functor.Elements.π F)).IsEquivalence :=
  @Functor.isEquivalence_trans _ _ _ _ _ _ (FCrystal.restrict (φ := φ) (α := α) (isInhabited F).ι) _
    (FCrystal.isEquivalence_restrict_of_isFamilyCovered (fun f h ↦ h.of_hom f) hK HK φ α hα hI)
    (isEquivalence_fCrystal_restrict_toInhabited hF φ α)

end Disjoint

end Fiber

end TauCeti
