/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.LogStructure
public import LogPrismatic.Flat.AdicGluing
public import LogPrismatic.Prismatic.Etale.Reduction
public import LogPrismatic.Prismatic.Etale.StructureSheaf
import TauCeti.RingTheory.AdicCompletion.Nilpotent

/-!
# The étale sites of `Spf R` and `Spf (A / I)`

A log prism over a complete ring `R` with a log structure consists of a bounded prism `(A, I)`, a ring map `R → A / I`, a log structure `M`
on `Spf A`, and an identification of the inverse image of the log structure on `Spf R` with the restriction of `M` to `Spf (A / I)`
(`proofs.md`, 9.6). So we need one category that contains `Spf R` and `Spf (A / I)`, with étale sites.

The étale site of `Spf (A / I)` is that of the bounded prism `(A, I)`, with the structure sheaf `(B, J) ↦ B / J` (`proofs.md`, 9.2 (d)). To
have this by definition, the objects of our category are of two kinds: complete rings, and bounded prisms `(A, I)`, which stand for
`Spf (A / I)`. The maps from a ring `R` to a prism `(A, I)` are the ring maps `R → A / I`, the maps between prisms are the maps of prisms,
and there are no maps from a prism to a ring.

## Main definitions

* `EtaleRing R`: the category `E(R)` of the étale complete `R`-algebras.
* `SpfCat p`: the category of complete rings and bounded prisms, with its étale sites.
* `SpfCat.structureRing p`: the structure sheaf, `R ↦ R` and `(A, I) ↦ A / I`.

## Main results

* The instance `EtaleGeometry (SpfCat p)`.
* The instance `IsEtaleSheaf (structureRing p)`: the structure sheaf is a sheaf.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.0a and §8.20. The étale site of a formal scheme would replace `EtaleRing`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

variable {p : ℕ}

/-- **The category `E(R)`** of the étale complete `R`-algebras (`proofs.md`, 9.2). -/
abbrev EtaleRing (R : CompleteRing.{u} p) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (C := Under R) fun S ↦ CompleteRing.isEtale p S.hom

variable [Fact p.Prime]

variable (p) in
/-- Complete rings `R` and bounded prisms `(A, I)`. The latter stand for the formal schemes `Spf (A / I)`. -/
inductive SpfCat : Type (u + 1)
  /-- The object `Spf R`. -/
  | ring (R : CompleteRing.{u} p) : SpfCat
  /-- The object `Spf (A / I)`. -/
  | quot (X : BoundedPrismCat.{u} p) : SpfCat

namespace SpfCat

open BoundedPrismCat

/-- Maps: ring maps `R → S` and `R → A / I`, and maps of prisms. -/
def Hom : SpfCat.{u} p → SpfCat.{u} p → Type u
  | ring R, ring S => R ⟶ S
  | ring R, quot X => R.ring ⟶ (quotientRing p).obj X
  | quot X, quot Y => X ⟶ Y
  | quot _, ring _ => PEmpty

/-- The identity. -/
def Hom.id : ∀ X : SpfCat.{u} p, Hom X X
  | ring R => 𝟙 R
  | quot X => 𝟙 X

/-- The composition. -/
def Hom.comp : ∀ {X Y Z : SpfCat.{u} p}, Hom X Y → Hom Y Z → Hom X Z
  | ring _, ring _, ring _ => fun f g ↦ CategoryStruct.comp (obj := CompleteRing.{u} p) f g
  | ring _, ring _, quot _ => fun f g ↦ CategoryStruct.comp (obj := CommRingCat.{u}) f g
  | ring _, quot _, quot _ => fun f g ↦ CategoryStruct.comp (obj := CommRingCat.{u}) f ((quotientRing p).map g)
  | quot _, quot _, quot _ => fun f g ↦ CategoryStruct.comp (obj := BoundedPrismCat.{u} p) f g
  | _, quot _, ring _ => fun _ g ↦ g.elim
  | quot _, ring _, _ => fun f _ ↦ f.elim

instance : Category.{u} (SpfCat.{u} p) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp {X Y} f := by
    obtain R | X := X <;> obtain S | Y := Y
    · exact Category.id_comp (obj := CompleteRing.{u} p) f
    · exact Category.id_comp (obj := CommRingCat.{u}) f
    · exact f.elim
    · exact Category.id_comp (obj := BoundedPrismCat.{u} p) f
  comp_id {X Y} f := by
    obtain R | X := X <;> obtain S | Y := Y
    · exact Category.comp_id (obj := CompleteRing.{u} p) f
    · exact (congrArg (CategoryStruct.comp (obj := CommRingCat.{u}) f) ((quotientRing p).map_id Y)).trans
        (Category.comp_id (obj := CommRingCat.{u}) f)
    · exact f.elim
    · exact Category.comp_id (obj := BoundedPrismCat.{u} p) f
  assoc {W X Y Z} f g h := by
    obtain R | W := W <;> obtain S | X := X <;> obtain T | Y := Y <;> obtain V | Z := Z
    all_goals try first | exact f.elim | exact g.elim | exact h.elim
    · exact Category.assoc (obj := CompleteRing.{u} p) f g h
    · exact Category.assoc (obj := CommRingCat.{u}) f g h
    · exact Category.assoc (obj := CommRingCat.{u}) f g ((quotientRing p).map h)
    · exact (Category.assoc (obj := CommRingCat.{u}) f ((quotientRing p).map g) ((quotientRing p).map h)).trans
        (congrArg (CategoryStruct.comp (obj := CommRingCat.{u}) f) ((quotientRing p).map_comp g h).symm)
    · exact Category.assoc (obj := BoundedPrismCat.{u} p) f g h

variable (p) in
/-- The inclusion of the category of complete rings. -/
def ofRing : CompleteRing.{u} p ⥤ SpfCat.{u} p where
  obj := ring
  map f := f

variable (p) in
/-- The functor `(A, I) ↦ Spf (A / I)`. -/
def ofPrism : BoundedPrismCat.{u} p ⥤ SpfCat.{u} p where
  obj := quot
  map f := f

/-- The map `Spf (A / I) → Spf R` of a ring map `R → A / I`. -/
def homMk {R : CompleteRing.{u} p} {X : BoundedPrismCat.{u} p} (ρ : R.ring ⟶ (quotientRing p).obj X) : ring R ⟶ quot X := ρ

variable (p) in
/-- **The structure sheaf**: the functor `R ↦ R`, `(A, I) ↦ A / I`. -/
def structureRing : SpfCat.{u} p ⥤ CommRingCat.{u} where
  obj
    | ring R => R.ring
    | quot X => (quotientRing p).obj X
  map {X Y} := match X, Y with
    | ring _, ring _ => fun f ↦ (CompleteRing.toRing p).map f
    | ring _, quot _ => fun f ↦ f
    | quot _, quot _ => fun f ↦ (quotientRing p).map f
    | quot _, ring _ => fun f ↦ f.elim
  map_id
    | ring _ => rfl
    | quot X => (quotientRing p).map_id X
  map_comp {X Y Z} f g := by
    obtain R | X := X <;> obtain S | Y := Y <;> obtain T | Z := Z
    all_goals first | exact f.elim | exact g.elim | rfl | exact (quotientRing p).map_comp f g

/-- `A / I` is `p`-complete for every bounded prism `(A, I)` (`proofs.md`, 9.2 (d)). -/
instance isAdicComplete_quotientRing (X : BoundedPrismCat.{u} p) :
    IsAdicComplete (Ideal.span {(p : (quotientRing p).obj X)}) ((quotientRing p).obj X) := by
  have h := X.isBounded_prism.isAdicComplete_quotient_ideal_pow 1
  rw [pow_one] at h
  have h1 := (IsAdicComplete.map_algebraMap_iff (Ideal.span {(p : X.obj)}) (S := X.obj ⧸ X.prism.ideal) (X.obj ⧸ X.prism.ideal)).mpr h
  rwa [CompleteRing.map_span_natCast] at h1

instance : ∀ X : SpfCat.{u} p, IsAdicComplete (Ideal.span {(p : (structureRing p).obj X)}) ((structureRing p).obj X)
  | ring R => R.isAdicComplete
  | quot X => isAdicComplete_quotientRing X

theorem lift_aux {R : CompleteRing.{u} p} {X : BoundedPrismCat.{u} p} (ρ : R.ring →+* (quotientRing p).obj X) :
    ∀ x ∈ Ideal.span {(p : R.ring)}, ((quotientToReduction X).comp ρ) x = 0 := fun x hx ↦ by
  have h : ρ x ∈ Ideal.span {(p : (quotientRing p).obj X)} := CompleteRing.map_span_natCast ρ p ▸ Ideal.mem_map_of_mem ρ hx
  rwa [← ker_quotientToReduction] at h

variable (p) in
/-- The functor `X ↦ 𝒪(X) / p`, in the form `R ↦ R / p`, `(A, I) ↦ A / ((p) + I)`. -/
def red : SpfCat.{u} p ⥤ CommRingCat.{u} where
  obj
    | ring R => (CompleteRing.reductionRing p).obj R
    | quot X => (reductionRing p).obj X
  map {X Y} := match X, Y with
    | ring _, ring _ => fun f ↦ (CompleteRing.reductionRing p).map f
    | ring _, quot Y => fun f ↦ CommRingCat.ofHom (Ideal.Quotient.lift _ ((quotientToReduction Y).comp f.hom) (lift_aux _))
    | quot _, quot _ => fun f ↦ (reductionRing p).map f
    | quot _, ring _ => fun f ↦ f.elim
  map_id
    | ring R => (CompleteRing.reductionRing p).map_id R
    | quot X => (reductionRing p).map_id X
  map_comp {X Y Z} f g := by
    obtain R | X := X <;> obtain S | Y := Y <;> obtain T | Z := Z
    all_goals try first | exact f.elim | exact g.elim
    · exact (CompleteRing.reductionRing p).map_comp f g
    · exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext rfl)
    · exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ quotientToReduction_map g _))
    · exact (reductionRing p).map_comp f g

/-- The quotient map `𝒪(X) → 𝒪(X) / p`. -/
def mkRed : ∀ X : SpfCat.{u} p, (structureRing p).obj X →+* (red p).obj X
  | ring R => Ideal.Quotient.mk (Ideal.span {(p : R.ring)})
  | quot X => quotientToReduction X

theorem mkRed_surjective : ∀ X : SpfCat.{u} p, Function.Surjective (mkRed X)
  | ring R => Ideal.Quotient.mk_surjective (I := Ideal.span {(p : R.ring)})
  | quot X => quotientToReduction_surjective X

theorem ker_mkRed : ∀ X : SpfCat.{u} p, RingHom.ker (mkRed X) = Ideal.span {(p : (structureRing p).obj X)}
  | ring R => Ideal.mk_ker (I := Ideal.span {(p : R.ring)})
  | quot X => ker_quotientToReduction X

theorem mkRed_map : ∀ {X Y : SpfCat.{u} p} (f : X ⟶ Y) (x : (structureRing p).obj X),
    mkRed Y (((structureRing p).map f).hom x) = ((red p).map f).hom (mkRed X x)
  | ring _, ring _, _, _ => rfl
  | ring _, quot _, _, _ => rfl
  | quot _, quot _, f, x => quotientToReduction_map f x
  | quot _, ring _, f, _ => f.elim

/-! ### Étale maps -/

variable (p) in
/-- The étale maps: étale maps of complete rings, and étale maps of prisms. -/
def isEt : MorphismProperty (SpfCat.{u} p) := fun X Y ↦ match X, Y with
  | ring _, ring _ => fun f ↦ CompleteRing.isEtale p f
  | quot _, quot _ => fun f ↦ isEtale p f
  | ring _, quot _ => fun _ ↦ False
  | quot _, ring _ => fun _ ↦ False

/-- The categories `E(R)` and `E(A, I)`. -/
def Et : SpfCat.{u} p → Type (u + 1)
  | ring R => EtaleRing R
  | quot X => EtalePrism X

instance : ∀ X : SpfCat.{u} p, Category.{u} (Et X)
  | ring R => inferInstanceAs (Category (EtaleRing R))
  | quot X => inferInstanceAs (Category (EtalePrism X))

/-- The functors to `SpfCat`. -/
def incl : ∀ X : SpfCat.{u} p, Et X ⥤ SpfCat.{u} p
  | ring R => ObjectProperty.ι _ ⋙ Under.forget R ⋙ ofRing p
  | quot X => EtalePrism.toPrism X ⋙ ofPrism p

/-- The structure maps. -/
def ofBase : ∀ {X : SpfCat.{u} p} (B : Et X), X ⟶ (incl X).obj B
  | ring _, B => B.obj.hom
  | quot _, B => B.obj.hom

theorem ofBase_map : ∀ {X : SpfCat.{u} p} {B C : Et X} (f : B ⟶ C), ofBase B ≫ (incl X).map f = ofBase C
  | ring _, _, _, f => Under.w f.hom
  | quot _, _, _, f => Under.w f.hom

/-- Maps in `Et X`. -/
def homMkEt : ∀ {X : SpfCat.{u} p} {B C : Et X} (k : (incl X).obj B ⟶ (incl X).obj C) (_ : ofBase B ≫ k = ofBase C), B ⟶ C
  | ring _, _, _, k, w => ObjectProperty.homMk (Under.homMk k w)
  | quot _, _, _, k, w => ObjectProperty.homMk (Under.homMk k w)

theorem hom_ext : ∀ {X : SpfCat.{u} p} {B C : Et X} {f g : B ⟶ C} (_ : (incl X).map f = (incl X).map g), f = g
  | ring _, _, _, _, _, h => ObjectProperty.hom_ext _ (Under.UnderMorphism.ext h)
  | quot _, _, _, _, _, h => EtalePrism.hom_ext h

/-- The object `X` of `Et X`. -/
def self : ∀ X : SpfCat.{u} p, Et X
  | ring R => ⟨Under.mk (𝟙 R), CompleteRing.isEtale_of_isIso (𝟙 R)⟩
  | quot X => EtalePrism.self X

/-- The identity of `X`. -/
def retr : ∀ X : SpfCat.{u} p, (incl X).obj (self X) ⟶ X
  | ring R => 𝟙 R
  | quot X => 𝟙 X

/-- Covering families. -/
def IsCovering : ∀ {X : SpfCat.{u} p} {ι : Type} [Finite ι] {B : Et X} {C : ι → Et X}, (∀ i, B ⟶ C i) → Prop
  | ring R, _, _, B, _ => fun f ↦ ∀ J : Ideal ((red p).obj ((incl (ring R)).obj B)), (∀ i, J.map ((red p).map ((incl (ring R)).map (f i))).hom = ⊤) → J = ⊤
  | quot X, _, _, _, _ => fun f ↦ isCover p (lift fun i ↦ (EtalePrism.toPrism X).map (f i))

theorem isEt_comp : ∀ {X Y Z : SpfCat.{u} p} {f : X ⟶ Y} {g : Y ⟶ Z}, isEt p f → isEt p g → isEt p (f ≫ g)
  | ring _, ring _, ring _, _, _, hf, hg => CompleteRing.isEtale_comp hf hg
  | quot _, quot _, quot _, _, _, hf, hg => (isEtale p).comp_mem _ _ hf hg
  | ring _, quot _, _, _, _, hf, _ => hf.elim
  | quot _, ring _, _, _, _, hf, _ => hf.elim
  | ring _, ring _, quot _, _, _, _, hg => hg.elim
  | quot _, quot _, ring _, _, _, _, hg => hg.elim

theorem isEt_of_postcomp : ∀ {X Y Z : SpfCat.{u} p} {f : X ⟶ Y} {g : Y ⟶ Z}, isEt p f → isEt p (f ≫ g) → isEt p g
  | ring _, ring _, ring _, _, _, hf, hg => CompleteRing.isEtale_of_postcomp hf hg
  | quot _, quot _, quot _, _, _, hf, hg => isEtale_of_postcomp hf hg
  | ring _, quot _, _, _, _, hf, _ => hf.elim
  | quot _, ring _, _, _, _, hf, _ => hf.elim
  | ring _, ring _, quot _, _, _, _, hg => hg.elim
  | quot _, quot _, ring _, _, _, _, hg => hg.elim

theorem isEt_of_isIso : ∀ {X Y : SpfCat.{u} p} (f : X ⟶ Y) [IsIso f], isEt p f
  | ring _, ring _, f, h => by
    obtain ⟨g, h1, h2⟩ := h
    have : IsIso (C := CompleteRing.{u} p) f := ⟨g, h1, h2⟩
    exact CompleteRing.isEtale_of_isIso f
  | quot _, quot _, f, h => by
    obtain ⟨g, h1, h2⟩ := h
    have : IsIso (C := BoundedPrismCat.{u} p) f := ⟨g, h1, h2⟩
    exact isEtale_of_isIso f
  | ring _, quot _, _, h => h.out.choose.elim
  | quot _, ring _, f, _ => f.elim

theorem existsUnique_lift : ∀ {Y Z T : SpfCat.{u} p} {f : Y ⟶ Z} (_ : isEt p f) (t : Y ⟶ T) (g₀ : (red p).obj Z ⟶ (red p).obj T)
    (_ : (red p).map f ≫ g₀ = (red p).map t), ∃! g : Z ⟶ T, f ≫ g = t ∧ (red p).map g = g₀
  | ring R, ring S, ring T, f, hf, t, g₀, h => by
    obtain ⟨g, ⟨h1, h2⟩, h3⟩ := CompleteRing.existsUnique_lift hf (mkRed_surjective (ring T)) (ker_mkRed (ring T)) t.hom g₀.hom fun x ↦
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) (Ideal.Quotient.mk _ x)
    exact ⟨CommRingCat.ofHom g, ⟨CommRingCat.hom_ext h1, CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext h2))⟩, fun k ⟨hk, hk'⟩ ↦
      CommRingCat.hom_ext (h3 k.hom ⟨congrArg CommRingCat.Hom.hom hk, fun y ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom hk') (Ideal.Quotient.mk _ y)⟩)⟩
  | ring R, ring S, quot T, f, hf, t, g₀, h => by
    obtain ⟨g, ⟨h1, h2⟩, h3⟩ := CompleteRing.existsUnique_lift hf (mkRed_surjective (quot T)) (ker_mkRed (quot T)) t.hom g₀.hom fun x ↦
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) (Ideal.Quotient.mk _ x)
    exact ⟨CommRingCat.ofHom g, ⟨CommRingCat.hom_ext h1, CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext h2))⟩, fun k ⟨hk, hk'⟩ ↦
      CommRingCat.hom_ext (h3 k.hom ⟨congrArg CommRingCat.Hom.hom hk, fun y ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom hk') (Ideal.Quotient.mk _ y)⟩)⟩
  | quot _, quot _, quot _, _, hf, t, g₀, h => EtaleGeometry.existsUnique_lift (𝒜 := BoundedPrismCat.{u} p) hf t g₀ h
  | ring _, quot _, _, _, hf, _, _, _ => hf.elim
  | quot _, ring _, _, _, hf, _, _, _ => hf.elim
  | quot _, quot _, ring _, _, _, t, _, _ => t.elim

theorem exists_isEt : ∀ (X : SpfCat.{u} p) {E : CommRingCat.{u}} (a : (red p).obj X ⟶ E) (_ : a.hom.Etale),
    ∃ (Y : SpfCat.{u} p) (f : X ⟶ Y), isEt p f ∧ ∃ e : (red p).obj Y ≅ E, (red p).map f ≫ e.hom = a
  | ring R, E, a, ha => by
    let : Algebra (R.ring ⧸ Ideal.span {(p : R.ring)}) E := RingHom.toAlgebra (show (R.ring ⧸ Ideal.span {(p : R.ring)}) →+* E from a.hom)
    have : Algebra.Etale (R.ring ⧸ Ideal.span {(p : R.ring)}) E := ha
    obtain ⟨S, f, hf, e, he⟩ := CompleteRing.exists_isEtale R E
    exact ⟨ring S, f, hf, e.toCommRingCatIso, CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext he))⟩
  | quot X, _, a, ha => by
    obtain ⟨Y, f, hf, e⟩ := EtaleGeometry.exists_isEt (𝒜 := BoundedPrismCat.{u} p) X a ha
    exact ⟨quot Y, f, hf, e⟩

end SpfCat

/-- **The étale sites of `Spf R` and `Spf (A / I)`** (`proofs.md`, 9.2). -/
instance : EtaleGeometry (SpfCat.{u} p) where
  red := SpfCat.red p
  isEt := SpfCat.isEt p
  Et := SpfCat.Et
  incl := SpfCat.incl
  ofBase := SpfCat.ofBase
  ofBase_map := SpfCat.ofBase_map
  homMk := SpfCat.homMkEt
  map_homMk {X} _ _ _ _ := by cases X <;> rfl
  hom_ext := SpfCat.hom_ext
  self := SpfCat.self
  retr := SpfCat.retr
  ofBase_retr
    | .ring R => Category.comp_id (𝟙 R)
    | .quot X => Category.comp_id (𝟙 X)
  retr_ofBase
    | .ring R => Category.comp_id (𝟙 R)
    | .quot X => Category.comp_id (𝟙 X)
  isEt_ofBase {X} B := match X, B with
    | .ring _, B => B.property
    | .quot _, B => B.property
  exists_over {X Y} f hf := match X, Y, f, hf with
    | .ring _, .ring _, f, hf => ⟨⟨Under.mk f, hf⟩, Iso.refl _, Category.comp_id f⟩
    | .quot _, .quot _, f, hf => ⟨.mk f hf, Iso.refl _, Category.comp_id f⟩
    | .ring _, .quot _, _, hf => hf.elim
    | .quot _, .ring _, _, hf => hf.elim
  isEt_of_isIso := SpfCat.isEt_of_isIso
  isEt_comp := SpfCat.isEt_comp
  isEt_of_postcomp := SpfCat.isEt_of_postcomp
  isEt_red {X Y} f hf := match X, Y, f, hf with
    | .ring _, .ring _, _, hf => CompleteRing.etale_reductionRing_map hf
    | .quot _, .quot _, _, hf => BoundedPrismCat.etale_reductionRing_map hf
    | .ring _, .quot _, _, hf => hf.elim
    | .quot _, .ring _, _, hf => hf.elim
  existsUnique_lift := SpfCat.existsUnique_lift
  exists_isEt := SpfCat.exists_isEt
  IsCovering := SpfCat.IsCovering
  isCovering_iff {X} _ _ _ _ f := match X with
    | .ring _ => Iff.rfl
    | .quot _ => EtalePrism.isCover_lift_iff_reductionRing f

namespace SpfCat

open EtaleGeometry BoundedPrismCat

/-- **The structure sheaf on `E(R)` is a sheaf** (`proofs.md`, 9.2 (b)). -/
theorem hasUniqueGluing_ring (R : CompleteRing.{u} p) :
    (covers (ring R)).HasUniqueGluing (EtaleGeometry.incl (ring R) ⋙ structureRing p ⋙ forget CommRingCat) := fun {ι _ B C} f hf s hs ↦ by
  let B' : CompleteRing.{u} p := (show EtaleRing R from B).obj.right
  let C' (i : ι) : CompleteRing.{u} p := (show EtaleRing R from C i).obj.right
  let f' (i : ι) : B' ⟶ C' i := (EtaleGeometry.incl (ring R)).map (f i)
  have hf' (i : ι) : CompleteRing.isEtale p (f' i) := isEt_map (f i)
  have H (i : ι) := (CompleteRing.isEtale_iff (f' i)).mp (hf' i)
  refine existsUnique_glue (A := B'.ring) (J := Ideal.span {(p : B'.ring)}) (B := fun i ↦ (C' i).ring) (f := fun i ↦ (f' i).hom)
    (K := fun i ↦ Ideal.span {(p : (C' i).ring)}) (fun i ↦ CompleteRing.map_span_natCast _ p)
    (fun i n h ↦ (RingHom.Etale.iff_flat_and_formallyUnramified.mp ((H i).2 n h)).1) (fun I hI h ↦ ?_) s fun i j T _ a b hab ⟨n, hn⟩ ↦ ?_
  · have h1 : I.map (Ideal.Quotient.mk (Ideal.span {(p : B'.ring)})) = ⊤ := (EtaleGeometry.isCovering_iff f).mp hf _ fun i ↦ by
      refine (Ideal.map_map (Ideal.Quotient.mk (Ideal.span {(p : B'.ring)})) _).trans
        ((Ideal.map_map (f' i).hom (Ideal.Quotient.mk (Ideal.span {(p : (C' i).ring)}))).symm.trans ?_)
      exact (congrArg (Ideal.map _) (h i)).trans (Ideal.map_top _)
    exact (Ideal.comap_map_mk hI).symm.trans ((congrArg (Ideal.comap _) h1).trans Ideal.comap_top)
  · have hT : IsAdicComplete (Ideal.span {(p : T)}) T := isAdicComplete_of_pow_smul_eq_bot (k := n) (by
      rw [smul_eq_mul, Ideal.mul_top, ← CompleteRing.map_span_natCast a p, ← Ideal.map_pow, hn])
    let T' : CompleteRing.{u} p := ⟨.of T, hT⟩
    let a' : (EtaleGeometry.incl (ring R)).obj (C i) ⟶ ring T' := CommRingCat.ofHom a
    let b' : (EtaleGeometry.incl (ring R)).obj (C j) ⟶ ring T' := CommRingCat.ofHom b
    obtain ⟨D, a₁, a₂, d, w, h₁, h₂⟩ := exists_common (f i) (f j) a' b' (CommRingCat.hom_ext hab)
    have h3 := congrArg (((structureRing p).map d).hom) (hs i j a₁ a₂ w)
    refine Eq.trans ?_ (h3.trans ?_)
    · exact RingHom.congr_fun (congrArg (fun k ↦ ((structureRing p).map k).hom) h₁.symm) (s i)
    · exact RingHom.congr_fun (congrArg (fun k ↦ ((structureRing p).map k).hom) h₂) (s j)

instance : IsEtaleSheaf (structureRing.{u} p) := ⟨fun
  | ring R => hasUniqueGluing_ring R
  | quot X => IsEtaleSheaf.hasUniqueGluing (𝒪 := quotientRing p) X⟩

end SpfCat

end TauCeti
