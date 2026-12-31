/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Datum
public import LogPrismatic.Crystal.FCrystal
public import Mathlib.CategoryTheory.Elements

/-!
# Descent of crystals along a functor to sets

Let `F` be a functor from `𝒟` to sets, and `F.Elements` the category of the pairs `(X, x)` with `x ∈ F X`. A *descent datum* on a crystal
`M` on `F.Elements` consists of isomorphisms `M (X, x) ≅ M (X, y)` for `x, y ∈ F X` that are compatible with all maps and satisfy the cocycle
condition. If every object `X` of `𝒟` has a cover `X ⟶ C` with `F C` not empty, then crystals on `𝒟` are the same as crystals on `F.Elements`
with a descent datum. The same holds for vector bundles and for F-crystals (`proofs.md`, 9.1).

If `F X` is the set of maps from an object `S` to `X`, this is the description of crystals by modules with descent data. If `F X` is the set
of lifts to a cover of the base, it is descent along this cover.

## Main definitions

* `Fiber.pairs`, `Fiber.triples`: the functors `F × F` and `F × F × F`, and their projections `Fiber.proj`, `Fiber.vertex`, `Fiber.edge`.
* `Fiber.context`: modules on `F.Elements` with descent datum.
* `Fiber.toDatum`: the descent datum of a module on `𝒟`.

## Main results

* `Fiber.isEquivalence_crystalToDatum`, `Fiber.isEquivalence_vectorBundleToDatum`, `Fiber.isEquivalence_fCrystalToDatum`.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §§7.1, 7.2. No prisms occur.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w t

variable {𝒟 : Type w} [Category.{v} 𝒟]

namespace Fiber

variable (F : 𝒟 ⥤ Type t)

/-- The functor `X ↦ F X × F X`. -/
@[simps]
def pairs : 𝒟 ⥤ Type t where
  obj X := F.obj X × F.obj X
  map f := TypeCat.ofHom fun z ↦ (F.map f z.1, F.map f z.2)

/-- The functor `X ↦ F X × F X × F X`. -/
@[simps]
def triples : 𝒟 ⥤ Type t where
  obj X := F.obj X × F.obj X × F.obj X
  map f := TypeCat.ofHom fun z ↦ (F.map f z.1, F.map f z.2.1, F.map f z.2.2)

/-- The projections `F × F ⟶ F`. -/
def proj : Fin 2 → (pairs F ⟶ F)
  | 0 => { app := fun _ ↦ TypeCat.ofHom Prod.fst }
  | 1 => { app := fun _ ↦ TypeCat.ofHom Prod.snd }

/-- The projections `F × F × F ⟶ F`. -/
def vertex : Fin 3 → (triples F ⟶ F)
  | 0 => { app := fun _ ↦ TypeCat.ofHom fun z ↦ z.1 }
  | 1 => { app := fun _ ↦ TypeCat.ofHom fun z ↦ z.2.1 }
  | 2 => { app := fun _ ↦ TypeCat.ofHom fun z ↦ z.2.2 }

/-- The projections `F × F × F ⟶ F × F`. -/
def edge (i j : Fin 3) : triples F ⟶ pairs F where
  app X := TypeCat.ofHom fun z ↦ ((vertex F i).app X z, (vertex F j).app X z)
  naturality X Y f := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    have h1 := NatTrans.naturality_apply (vertex F i) f z
    have h2 := NatTrans.naturality_apply (vertex F j) f z
    exact Prod.ext h1 h2

/-- A natural isomorphism, given by its bijectivity, induces an equivalence of the categories of elements. -/
theorem isEquivalence_mapElements {G G' : 𝒟 ⥤ Type t} (η : G ⟶ G') (h : ∀ X, Function.Bijective (η.app X)) : η.mapElements.IsEquivalence where
  faithful := ⟨fun {x y _ _} e ↦ by
    have h1 := congrArg (fun k : η.mapElements.obj x ⟶ η.mapElements.obj y ↦ k.hom) e
    exact Functor.Elements.hom_ext h1⟩
  full := ⟨fun {x y} f ↦ ⟨⟨f.hom, (h _).1 ((NatTrans.naturality_apply η f.hom x.val).trans f.map_val)⟩, Functor.Elements.hom_ext rfl⟩⟩
  essSurj := ⟨fun y ↦ by
    obtain ⟨x, hx⟩ := (h y.obj).2 y.val
    exact ⟨G.elementsMk y.obj x, ⟨⟨⟨𝟙 _, (G'.map_id_apply _ _).trans hx⟩, ⟨𝟙 _, (G'.map_id_apply _ _).trans hx.symm⟩,
      Functor.Elements.hom_ext (Category.comp_id _), Functor.Elements.hom_ext (Category.comp_id _)⟩⟩⟩⟩

/-- The objects `X` such that `F X` is not empty. -/
def isInhabited : ObjectProperty 𝒟 := fun X ↦ Nonempty (F.obj X)

variable {F}

theorem isInhabited.of_hom {X Y : 𝒟} (f : X ⟶ Y) (h : isInhabited F X) : isInhabited F Y := h.map (F.map f)

variable (F)

/-- The functor `(X, x) ↦ X` to the objects such that `F X` is not empty. -/
def toInhabited : F.Elements ⥤ (isInhabited F).FullSubcategory :=
  ObjectProperty.lift _ (Functor.Elements.π F) fun x ↦ ⟨x.val⟩

variable {F} {𝒪 : 𝒟 ⥤ CommRingCat.{u}}

/-- A map of `𝒟`, as a map from `(X, x)` to `(Y, f x)`. -/
abbrev homMap {X Y : 𝒟} (f : X ⟶ Y) (x : F.obj X) : F.elementsMk X x ⟶ F.elementsMk Y (F.map f x) := ⟨f, rfl⟩

variable (F 𝒪) in
/-- The data for descent of modules along `F`, for the modules with a property `Q`. -/
def context (Q : ObjectProperty (OModule (Functor.Elements.π F ⋙ 𝒪))) :
    DescentContext Q.FullSubcategory (OModule (Functor.Elements.π (pairs F) ⋙ 𝒪)) (OModule (Functor.Elements.π (triples F) ⋙ 𝒪)) where
  p ν := Q.ι ⋙ OModule.restrict (𝒪 := Functor.Elements.π F ⋙ 𝒪) (proj F ν).mapElements
  w i := Q.ι ⋙ OModule.restrict (𝒪 := Functor.Elements.π F ⋙ 𝒪) (vertex F i).mapElements
  res {i j} _ {_ _} g := (OModule.restrict (𝒪 := Functor.Elements.π (pairs F) ⋙ 𝒪) (edge F i j).mapElements).map g
  res_naturality := by intros; rfl

instance (M : OModule (Functor.Elements.π F ⋙ 𝒪)) (X : 𝒟) (x : F.obj X) : Module (𝒪.obj X) (M.obj (F.elementsMk X x)) :=
  M.module (F.elementsMk X x)

/-- The descent datum on the restriction to `F.Elements` of a module on the objects such that `F X` is not empty: the identity. -/
def toDatumObj {Q : ObjectProperty (OModule (Functor.Elements.π F ⋙ 𝒪))} (N : OModule ((isInhabited F).ι ⋙ 𝒪))
    (hN : Q ((OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).obj N)) : DescentContext.Datum (context F 𝒪 Q) where
  obj := ⟨(OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).obj N, hN⟩
  iso :=
    { hom := ⟨fun x ↦ OModule.Hom.app (𝟙 N) ⟨x.obj, ⟨x.val.1⟩⟩, fun _ _ ↦ rfl⟩
      inv := ⟨fun x ↦ OModule.Hom.app (𝟙 N) ⟨x.obj, ⟨x.val.1⟩⟩, fun _ _ ↦ rfl⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  cocycle := rfl

/-- **Morphisms descend.** -/
theorem existsUnique_hom {N M : OModule ((isInhabited F).ι ⋙ 𝒪)}
    (g : (OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).obj N ⟶
      (OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).obj M)
    (hg : ∀ (X : 𝒟) (x y : F.obj X) (n : N.obj ⟨X, ⟨x⟩⟩), g.app (F.elementsMk X x) n = g.app (F.elementsMk X y) n) :
    ∃! f : N ⟶ M, (OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).map f = g := by
  refine ⟨⟨fun X ↦ g.app (F.elementsMk X.obj X.property.some), fun {X Y} a n ↦ ?_⟩, OModule.hom_ext fun x n ↦ hg _ _ _ n, fun f hf ↦ ?_⟩
  · have h1 := hg Y.obj Y.property.some (F.map a.hom X.property.some) (N.map a n)
    exact h1.trans (g.naturality (homMap a.hom X.property.some) n)
  · exact OModule.hom_ext fun X n ↦ congrArg (fun k ↦ OModule.Hom.app k (F.elementsMk X.obj X.property.some) n) hf

section

variable {Q : ObjectProperty (OModule (Functor.Elements.π F ⋙ 𝒪))} (D : DescentContext.Datum (context F 𝒪 Q))

/-- The isomorphisms `M (X, x) → M (X, y)` of a descent datum. -/
def glue {X : 𝒟} (x y : F.obj X) : D.obj.obj.obj (F.elementsMk X x) →ₗ[𝒪.obj X] D.obj.obj.obj (F.elementsMk X y) :=
  D.iso.hom.app ((pairs F).elementsMk X (x, y))

theorem glue_glue {X : 𝒟} (x y z : F.obj X) (m : D.obj.obj.obj (F.elementsMk X x)) : glue D y z (glue D x y m) = glue D x z m :=
  LinearMap.congr_fun (congrFun (congrArg OModule.Hom.app D.cocycle) ((triples F).elementsMk X (x, y, z))) m

theorem bijective_glue {X : 𝒟} (x y : F.obj X) : Function.Bijective (glue D x y) :=
  OModule.bijective_app D.iso ((pairs F).elementsMk X (x, y))

theorem glue_self {X : 𝒟} (x : F.obj X) (m : D.obj.obj.obj (F.elementsMk X x)) : glue D x x m = m :=
  (bijective_glue D x x).1 (glue_glue D x x x m)

theorem glue_map {X Y : 𝒟} (f : X ⟶ Y) (x y : F.obj X) (m : D.obj.obj.obj (F.elementsMk X x)) :
    glue D (F.map f x) (F.map f y) (D.obj.obj.map (homMap f x) m) = D.obj.obj.map (homMap f y) (glue D x y m) :=
  D.iso.hom.naturality (X := (pairs F).elementsMk X (x, y)) (Y := (pairs F).elementsMk Y (F.map f x, F.map f y)) ⟨f, rfl⟩ m

/-- `glue_map` for an arbitrary map of `F.Elements`. -/
theorem glue_map' {X Y : 𝒟} (f : X ⟶ Y) {x y : F.obj X} {x' y' : F.obj Y} (hx : F.map f x = x') (hy : F.map f y = y')
    (m : D.obj.obj.obj (F.elementsMk X x)) : glue D x' y' (D.obj.obj.map (Y := F.elementsMk Y x') ⟨f, hx⟩ m) =
      D.obj.obj.map (Y := F.elementsMk Y y') ⟨f, hy⟩ (glue D x y m) := by
  subst hx hy
  exact glue_map D f x y m

/-- The module on `𝒟` with a given descent datum. For every `X` it uses one element of `F X`. -/
noncomputable def descend : OModule ((isInhabited F).ι ⋙ 𝒪) where
  obj X := D.obj.obj.obj (F.elementsMk X.obj X.property.some)
  addCommGroup X := D.obj.obj.addCommGroup (F.elementsMk X.obj X.property.some)
  module X := D.obj.obj.module (F.elementsMk X.obj X.property.some)
  map {X Y} a := (glue D (F.map a.hom X.property.some) Y.property.some).comp (D.obj.obj.map (homMap a.hom X.property.some))
  map_id X m := by
    have key {x : F.obj X.obj} (h : F.map (𝟙 X.obj) X.property.some = x) :
        glue D x X.property.some (D.obj.obj.map (Y := F.elementsMk X.obj x) ⟨𝟙 X.obj, h⟩ m) = m := by
      obtain rfl : X.property.some = x := (F.map_id_apply _ _).symm.trans h
      exact (congrArg _ (D.obj.obj.map_id (F.elementsMk X.obj X.property.some) m)).trans (glue_self D _ m)
    exact key rfl
  map_comp {X Y Z} a b m := by
    have key {x : F.obj Z.obj} (h : F.map (a.hom ≫ b.hom) X.property.some = x) :
        glue D _ Z.property.some (D.obj.obj.map (homMap (a.hom ≫ b.hom) X.property.some) m) =
          glue D x Z.property.some (D.obj.obj.map (Y := F.elementsMk Z.obj x) ⟨a.hom ≫ b.hom, h⟩ m) := by
      subst h
      rfl
    refine (key (F.map_comp_apply a.hom b.hom X.property.some)).trans ?_
    have h1 := D.obj.obj.map_comp (homMap a.hom X.property.some) (homMap b.hom (F.map a.hom X.property.some)) m
    have h2 := glue_map D b.hom (F.map a.hom X.property.some) Y.property.some (D.obj.obj.map (homMap a.hom X.property.some) m)
    exact ((congrArg _ h1).trans (glue_glue D _ _ _ _).symm).trans (congrArg _ h2)

/-- The module `descend D` has the given descent datum. -/
noncomputable def descendIso : (OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).obj (descend D) ≅ D.obj.obj :=
  OModule.isoOfBijective ⟨fun x ↦ glue D (Nonempty.some ⟨x.val⟩) x.val, fun {x y} a m ↦ by
    refine (glue_glue D _ _ _ _).trans ?_
    exact glue_map' D a.hom rfl a.map_val m⟩ fun x ↦ bijective_glue D _ _

theorem glue_descendIso {X : 𝒟} (x y : F.obj X) (m : (descend D).obj ⟨X, ⟨x⟩⟩) :
    glue D x y ((descendIso D).hom.app (F.elementsMk X x) m) = (descendIso D).hom.app (F.elementsMk X y) m := glue_glue D _ _ _ _

end

theorem isCrystal_restrict_iff {N : OModule ((isInhabited F).ι ⋙ 𝒪)} :
    OModule.IsCrystal _ ((OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).obj N) ↔ OModule.IsCrystal _ N :=
  ⟨fun h X _ a ↦ h (homMap a.hom X.property.some), fun h ↦ h.restrict _⟩

theorem isVectorBundle_restrict_iff {N : OModule ((isInhabited F).ι ⋙ 𝒪)} :
    ((OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).obj N).IsVectorBundle ↔ N.IsVectorBundle :=
  ⟨fun h ↦ ⟨isCrystal_restrict_iff.mp h.isCrystal, fun X ↦ h.finite (F.elementsMk X.obj X.property.some),
    fun X ↦ h.projective (F.elementsMk X.obj X.property.some)⟩, fun h ↦ h.restrict _⟩

instance {𝒟' : Type*} [Category* 𝒟'] (𝒪 : 𝒟' ⥤ CommRingCat.{u}) :
    ObjectProperty.IsClosedUnderIsomorphisms (OModule.IsVectorBundle (𝒪 := 𝒪)) := ⟨fun e h ↦ h.of_iso e⟩

section

variable {P : ObjectProperty (OModule ((isInhabited F).ι ⋙ 𝒪))} {Q : ObjectProperty (OModule (Functor.Elements.π F ⋙ 𝒪))}
  (h : ∀ N, Q ((OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).obj N) ↔ P N)

/-- The descent datum of a module, as a functor. -/
def toDatum : P.FullSubcategory ⥤ DescentContext.Datum (context F 𝒪 Q) where
  obj N := toDatumObj N.obj ((h N.obj).mpr N.property)
  map f := ⟨ObjectProperty.homMk ((OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).map f.hom), rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Modules on the objects such that `F X` is not empty are modules on `F.Elements` with a descent datum.** No covers are needed. -/
theorem isEquivalence_toDatum [Q.IsClosedUnderIsomorphisms] : (toDatum h).IsEquivalence where
  faithful := ⟨fun {N M f g} e ↦ ObjectProperty.hom_ext _ (OModule.hom_ext fun X n ↦
    congrArg (fun k ↦ OModule.Hom.app k.hom.hom (F.elementsMk X.obj X.property.some) n) e)⟩
  full := ⟨fun {N M} g ↦ by
    obtain ⟨f, hf, -⟩ := existsUnique_hom g.hom.hom fun X x y n ↦
      (LinearMap.congr_fun (congrFun (congrArg OModule.Hom.app g.comm) ((pairs F).elementsMk X (x, y))) n)
    exact ⟨ObjectProperty.homMk f, DescentContext.Datum.hom_ext (ObjectProperty.hom_ext _ hf)⟩⟩
  essSurj := ⟨fun D ↦ by
    exact ⟨⟨descend D, (h _).mp (Q.prop_of_iso (descendIso D).symm D.obj.property)⟩, ⟨DescentContext.Datum.isoMk
      (ObjectProperty.isoMk _ (descendIso D)) (OModule.hom_ext fun x n ↦ glue_descendIso D _ _ n)⟩⟩⟩

end

/-! ### F-crystals -/

section

variable {L : 𝒟 ⥤ CommRingCat.{u}} (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L)

variable (F) in
/-- F-crystals on `F.Elements`. -/
abbrev FCrys := FCrystal (Functor.whiskerLeft (Functor.Elements.π F) φ) (Functor.whiskerLeft (Functor.Elements.π F) α)

/-- Restriction of F-crystals along the functor of the categories of elements given by a natural map. -/
abbrev restrictFCrys {F F' : 𝒟 ⥤ Type t} (g : F ⟶ F') : FCrys F' φ α ⥤ FCrys F φ α :=
  FCrystal.restrict (φ := Functor.whiskerLeft (Functor.Elements.π F') φ) (α := Functor.whiskerLeft (Functor.Elements.π F') α) g.mapElements

variable (F) in
/-- The data for descent of F-crystals along `F`. -/
def fContext : DescentContext (FCrys F φ α) (FCrys (pairs F) φ α) (FCrys (triples F) φ α) where
  p ν := restrictFCrys φ α (proj F ν)
  w i := restrictFCrys φ α (vertex F i)
  res {i j} _ {_ _} g := ObjectProperty.homMk ⟨((restrictFCrys φ α (edge F i j)).map g).hom.hom, ((restrictFCrys φ α (edge F i j)).map g).hom.comm⟩
  res_naturality := by intros; rfl

/-- The underlying vector bundle with descent datum. -/
def toVectorBundleDatum (D : DescentContext.Datum (fContext F φ α)) : DescentContext.Datum (context F 𝒪 OModule.IsVectorBundle) where
  obj := ⟨D.obj.obj.obj, D.obj.property.1⟩
  iso := (ObjectProperty.ι _ ⋙ Inserter.proj _ _).mapIso D.iso
  cocycle := by
    have h := D.cocycle
    exact congrArg (fun k ↦ k.hom.hom) h

/-- The descent datum of an F-crystal on the objects such that `F X` is not empty. -/
def toFDatum : FCrystal (Functor.whiskerLeft (isInhabited F).ι φ) (Functor.whiskerLeft (isInhabited F).ι α) ⥤
    DescentContext.Datum (fContext F φ α) where
  obj N :=
    { obj := (FCrystal.restrict (φ := Functor.whiskerLeft (isInhabited F).ι φ) (α := Functor.whiskerLeft (isInhabited F).ι α)
        (toInhabited F)).obj N
      iso := ObjectProperty.isoMk _ (Inserter.mkIso (toDatumObj (Q := OModule.IsVectorBundle) (F := F) (𝒪 := 𝒪) N.obj.obj (N.property.1.restrict (toInhabited F))).iso
        (Inserter.Hom.comm (𝟙 ((restrictFCrys φ α (proj F 0)).obj ((FCrystal.restrict
          (φ := Functor.whiskerLeft (isInhabited F).ι φ) (α := Functor.whiskerLeft (isInhabited F).ι α) (toInhabited F)).obj N)).obj)))
      cocycle := rfl }
  map f := ⟨(FCrystal.restrict (φ := Functor.whiskerLeft (isInhabited F).ι φ) (α := Functor.whiskerLeft (isInhabited F).ι α)
        (toInhabited F)).map f, rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem injective_restrict_toInhabited {N M : OModule ((isInhabited F).ι ⋙ L)} :
    Function.Injective ((OModule.restrict (𝒪 := (isInhabited F).ι ⋙ L) (toInhabited F)).map : (N ⟶ M) → _) := fun _ _ h ↦
  OModule.hom_ext fun X n ↦ LinearMap.congr_fun (congrFun (congrArg OModule.Hom.app h) (F.elementsMk X.obj X.property.some)) n

theorem isIso_of_restrict {N M : OModule ((isInhabited F).ι ⋙ L)} (f : N ⟶ M)
    (h : IsIso ((OModule.restrict (𝒪 := (isInhabited F).ι ⋙ L) (toInhabited F)).map f)) : IsIso f :=
  (OModule.isoOfBijective f fun X ↦ OModule.bijective_app
    (asIso ((OModule.restrict (𝒪 := (isInhabited F).ι ⋙ L) (toInhabited F)).map f)) (F.elementsMk X.obj X.property.some)).isIso_hom

theorem conj_eq_conj {A B : Type*} [Category* A] [Category* B] {G H : A ⥤ B} {N D₀ D₁ : A} (e₀ : N ≅ D₀) (e₁ : N ≅ D₁) (ε : D₀ ⟶ D₁)
    (h : e₀.hom ≫ ε = e₁.hom) (Φ₀ : G.obj D₀ ⟶ H.obj D₀) (Φ₁ : G.obj D₁ ⟶ H.obj D₁) (hε : G.map ε ≫ Φ₁ = Φ₀ ≫ H.map ε) :
    G.map e₀.hom ≫ Φ₀ ≫ H.map e₀.inv = G.map e₁.hom ≫ Φ₁ ≫ H.map e₁.inv := by
  have h' : ε ≫ e₁.inv = e₀.inv := by rw [← cancel_epi e₀.hom, reassoc_of% h, e₁.hom_inv_id, e₀.hom_inv_id]
  rw [← h, G.map_comp, Category.assoc, reassoc_of% hε, ← H.map_comp, h']

theorem isIso_conj {A B : Type*} [Category* A] [Category* B] {G H : A ⥤ B} {N D : A} (e : N ≅ D) (Φ : G.obj D ⟶ H.obj D) [IsIso Φ] :
    IsIso (G.map e.hom ≫ Φ ≫ H.map e.inv) := inferInstance

theorem conj_comp {A B : Type*} [Category* A] [Category* B] {G H : A ⥤ B} {N D : A} (e : N ≅ D) (Φ : G.obj D ⟶ H.obj D) :
    G.map e.hom ≫ Φ = (G.map e.hom ≫ Φ ≫ H.map e.inv) ≫ H.map e.hom := by
  rw [Category.assoc, Category.assoc, ← H.map_comp, e.inv_hom_id, H.map_id, Category.comp_id]

/-- **F-crystals on the objects such that `F X` is not empty are F-crystals on `F.Elements` with a descent datum.** -/
theorem isEquivalence_toFDatum : (toFDatum (F := F) φ α).IsEquivalence where
  faithful := ⟨fun {N M f g} e ↦ ObjectProperty.hom_ext _ (Inserter.hom_ext (injective_restrict_toInhabited
    (congrArg (fun k ↦ k.hom.hom.hom) e)))⟩
  full := ⟨fun {N M} g ↦ by
    obtain ⟨f, hf, -⟩ := existsUnique_hom g.hom.hom.hom fun X x y n ↦
      (LinearMap.congr_fun (congrFun (congrArg OModule.Hom.app (congrArg (fun k ↦ k.hom.hom) g.comm)) ((pairs F).elementsMk X (x, y))) n)
    refine ⟨ObjectProperty.homMk ⟨f, injective_restrict_toInhabited ?_⟩, DescentContext.Datum.hom_ext (ObjectProperty.hom_ext _ (Inserter.hom_ext hf))⟩
    have h := g.hom.hom.comm
    rw [← hf] at h
    exact h⟩
  essSurj := ⟨fun D ↦ by
    let D' := toVectorBundleDatum φ α D
    let N := descend D'
    have hN : N.IsVectorBundle := isVectorBundle_restrict_iff.mp (D'.obj.property.of_iso (descendIso D').symm)
    let N' : OModule (Functor.Elements.π F ⋙ 𝒪) := (OModule.restrict (𝒪 := (isInhabited F).ι ⋙ 𝒪) (toInhabited F)).obj N
    let e : N' ≅ D.obj.obj.obj := descendIso D'
    let β := Functor.whiskerLeft (isInhabited F).ι φ ≫ Functor.whiskerLeft (isInhabited F).ι α
    let α' := Functor.whiskerLeft (isInhabited F).ι α
    let β₀ := Functor.whiskerLeft (Functor.Elements.π F) φ ≫ Functor.whiskerLeft (Functor.Elements.π F) α
    let α₀ := Functor.whiskerLeft (Functor.Elements.π F) α
    let β₁ := Functor.whiskerLeft (Functor.Elements.π (pairs F)) φ ≫ Functor.whiskerLeft (Functor.Elements.π (pairs F)) α
    let α₁ := Functor.whiskerLeft (Functor.Elements.π (pairs F)) α
    let Φ := (OModule.baseChange β₀).map e.hom ≫ D.obj.obj.hom ≫ (OModule.baseChange α₀).map e.inv
    let e' (ν : Fin 2) := (OModule.restrict (𝒪 := Functor.Elements.π F ⋙ 𝒪) (proj F ν).mapElements).mapIso e
    have h1 := conj_eq_conj (G := OModule.baseChange β₁) (H := OModule.baseChange α₁) (e' 0) (e' 1) D'.iso.hom
      (OModule.hom_ext fun x n ↦ glue_descendIso D' _ _ n) ((restrictFCrys φ α (proj F 0)).obj D.obj).obj.hom
      ((restrictFCrys φ α (proj F 1)).obj D.obj).obj.hom D.iso.hom.hom.comm
    obtain ⟨h, hh, -⟩ := existsUnique_hom (N := (OModule.baseChange β).obj N) (M := (OModule.baseChange α').obj N) Φ fun X x y n ↦
      (LinearMap.congr_fun (congrFun (congrArg OModule.Hom.app h1) ((pairs F).elementsMk X (x, y))) n)
    have h2 : IsIso D.obj.obj.hom := D.obj.property.2
    have h4 : IsIso Φ := isIso_conj e _
    have h3 : IsIso h := isIso_of_restrict h (hh ▸ h4)
    refine ⟨⟨⟨h⟩, hN, h3⟩, ⟨DescentContext.Datum.isoMk (ObjectProperty.isoMk _ (Inserter.mkIso e ?_)) ?_⟩⟩
    · have h5 := conj_comp (G := OModule.baseChange β₀) (H := OModule.baseChange α₀) e D.obj.obj.hom
      change _ = Φ ≫ _ at h5
      rw [← hh] at h5
      exact h5
    · exact ObjectProperty.hom_ext _ (Inserter.hom_ext (OModule.hom_ext fun x n ↦ glue_descendIso D' _ _ n))⟩

end

/-! ### Descent along covers -/

section

variable (F) {K : MorphismProperty 𝒟} (hK : ∀ X : 𝒟, ∃ (C : 𝒟) (f : X ⟶ C), K f ∧ Nonempty (F.obj C))

/-- The restriction of a crystal to `F.Elements`, with its descent datum. -/
def crystalToDatum : Crystal 𝒪 ⥤ DescentContext.Datum (context F 𝒪 (OModule.IsCrystal _)) :=
  Crystal.restrict (isInhabited F).ι ⋙ toDatum (F := F) (𝒪 := 𝒪) fun _ ↦ isCrystal_restrict_iff

/-- The restriction of a vector bundle to `F.Elements`, with its descent datum. -/
def vectorBundleToDatum : VectorBundle 𝒪 ⥤ DescentContext.Datum (context F 𝒪 OModule.IsVectorBundle) :=
  VectorBundle.restrict (isInhabited F).ι ⋙ toDatum (F := F) (𝒪 := 𝒪) fun _ ↦ isVectorBundle_restrict_iff

/-- The restriction of an F-crystal to `F.Elements`, with its descent datum. -/
def fCrystalToDatum {L : 𝒟 ⥤ CommRingCat.{u}} (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L) : FCrystal φ α ⥤ DescentContext.Datum (fContext F φ α) :=
  FCrystal.restrict (isInhabited F).ι ⋙ toFDatum φ α

include hK

/-- **Descent of crystals along `F`** (`proofs.md`, 9.1), for faithfully flat covers. -/
theorem isEquivalence_crystalToDatum (HK : IsCoverClass 𝒪 K) : (crystalToDatum F (𝒪 := 𝒪)).IsEquivalence :=
  have := Crystal.isEquivalence_restrict (𝒪 := 𝒪) (P := isInhabited F) HK (fun f h ↦ h.of_hom f) hK
  have := isEquivalence_toDatum (F := F) (𝒪 := 𝒪) (P := OModule.IsCrystal _)
    (Q := OModule.IsCrystal (Functor.Elements.π F ⋙ 𝒪)) fun _ ↦ isCrystal_restrict_iff
  Functor.isEquivalence_trans _ _

/-- **Descent of vector bundles along `F`** (`proofs.md`, 9.1), for complete rings and covers modulo the powers of the ideals. -/
theorem isEquivalence_vectorBundleToDatum {J : IdealOn 𝒪} [J.IsComplete] (HK : IsAdicCoverClass J K) :
    (vectorBundleToDatum F (𝒪 := 𝒪)).IsEquivalence :=
  have := VectorBundle.isEquivalence_restrict (P := isInhabited F) (𝒪 := 𝒪) (fun f h ↦ h.of_hom f) hK HK
  have := isEquivalence_toDatum (F := F) (𝒪 := 𝒪) (P := OModule.IsVectorBundle)
    (Q := OModule.IsVectorBundle (𝒪 := Functor.Elements.π F ⋙ 𝒪)) fun _ ↦ isVectorBundle_restrict_iff
  Functor.isEquivalence_trans _ _

/-- **Descent of F-crystals along `F`** (`proofs.md`, 9.1). -/
theorem isEquivalence_fCrystalToDatum {L : 𝒟 ⥤ CommRingCat.{u}} (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L) {J I : IdealOn 𝒪} [J.IsComplete]
    (HK : IsAdicCoverClass J K) (hα : I.IsAway α) (hI : ∀ X, Function.Injective (α.app X).hom) :
    (fCrystalToDatum F φ α).IsEquivalence :=
  have := FCrystal.isEquivalence_restrict (φ := φ) (P := isInhabited F) HK (fun f h ↦ h.of_hom f) hK hα hI
  have := isEquivalence_toFDatum (F := F) φ α
  Functor.isEquivalence_trans _ _

end

end Fiber

end TauCeti
