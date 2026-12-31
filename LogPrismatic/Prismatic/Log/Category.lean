/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.DeltaRing.Log.Logification
public import TauCeti.RingTheory.Prismatic.Category
public import TauCeti.RingTheory.Prismatic.Log.PrelogPrism
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The category of prelog prisms

Prelog prisms `(A, I, M)` form a category. The associated log ring gives a left adjoint of the inclusion of those for which
`(A, M)` is a log ring. The forgetful functor to prisms has a left and a right adjoint, both fully faithful, and prisms with
the trivial log structure `Aˣ` are a full subcategory. So the theory with trivial log structures is the theory without log
structures. This is `proofs.md`, 2.1 and 2.2.

An object for which `(A, M)` is a log ring is not yet a log prism in the sense of Koshikawa, *Logarithmic prismatic
cohomology I*, Definition 3.3, which has a sheaf of monoids.

## Main definitions

* `TauCeti.PrelogPrism.logify`: the prelog prism on the associated log ring.
* `TauCeti.PrelogPrismCat p`: the category of prelog prisms.
* `TauCeti.PrelogPrismCat.isLog`: the property that `(A, M)` is a log ring.
* `TauCeti.PrelogPrismCat.logification`: the associated log ring, as a functor.
* `TauCeti.PrelogPrismCat.forget`: the prism of a prelog prism.
* `TauCeti.PrelogPrismCat.free`, `TauCeti.PrelogPrismCat.cofree`: the prism with the monoids `{1}` and `R(A)`.
* `TauCeti.PrelogPrismCat.triv`: the prism with the trivial log structure `Aˣ`.

## Main results

* `TauCeti.PrelogPrismCat.isIso_iff_bijective`: isomorphisms are the maps that are bijective on rings and monoids.
* `TauCeti.PrelogPrismCat.logificationAdjunction`, `TauCeti.PrelogPrismCat.freeAdjunction`,
  `TauCeti.PrelogPrismCat.cofreeAdjunction`, `TauCeti.PrelogPrismCat.trivAdjunction`.
* `TauCeti.PrelogPrismCat.freeCompLogification`: the log ring associated with `{1}` is `Aˣ`.

## Tau Ceti

Roadmap PrismaticCohomologyPartIV, §8.8. The category is modelled on `TauCeti.PrismCat`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

namespace PrelogPrism

variable {A B M N : Type*} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B] [CommMonoid M] [CommMonoid N]
  {α : M →* A} {β : N →* B}

/-- **The prelog prism on the associated log ring.** The prism does not change. -/
noncomputable def logify (P : PrelogPrism p α) : PrelogPrism p (Logification.toRing α) :=
  ⟨P.toDeltaLogStructure.logification, P.toPrism⟩

@[simp] theorem toDeltaLogStructure_logify (P : PrelogPrism p α) :
    P.logify.toDeltaLogStructure = P.toDeltaLogStructure.logification := rfl
@[simp] theorem toPrism_logify (P : PrelogPrism p α) : P.logify.toPrism = P.toPrism := rfl

/-- The map from a prelog prism to the one on its associated log ring. -/
noncomputable def toLogify (P : PrelogPrism p α) : Hom P P.logify where
  toHom := P.toDeltaLogStructure.toLogification
  map_ideal_le := by
    rw [DeltaLogStructure.toLogification_ringHom, Ideal.map_id]
    exact le_rfl

@[simp] theorem toLogify_ringHom (P : PrelogPrism p α) : P.toLogify.ringHom = .id A :=
  P.toDeltaLogStructure.toLogification_ringHom
@[simp] theorem toLogify_monoidHom (P : PrelogPrism p α) : P.toLogify.monoidHom = Logification.of α :=
  P.toDeltaLogStructure.toLogification_monoidHom

/-- A map to a prelog prism on a log ring extends to the associated log ring. -/
noncomputable def Hom.liftLogify {P : PrelogPrism p α} {Q : PrelogPrism p β} (hβ : IsLogRing β) (f : Hom P Q) :
    Hom P.logify Q where
  toHom := f.toHom.liftLogification hβ
  map_ideal_le := f.map_ideal_le

@[simp] theorem Hom.liftLogify_ringHom {P : PrelogPrism p α} {Q : PrelogPrism p β} (hβ : IsLogRing β) (f : Hom P Q) :
    (f.liftLogify hβ).ringHom = f.ringHom := rfl

theorem Hom.liftLogify_comp_toLogify {P : PrelogPrism p α} {Q : PrelogPrism p β} (hβ : IsLogRing β) (f : Hom P Q) :
    (f.liftLogify hβ).comp P.toLogify = f := by
  have h := DeltaLogStructure.Hom.liftLogification_comp_toLogification hβ f.toHom
  refine Hom.ext ?_ ?_
  · rw [comp_ringHom]
    exact (DeltaLogStructure.Hom.comp_ringHom _ _).symm.trans (congrArg _ h)
  · rw [comp_monoidHom]
    exact (DeltaLogStructure.Hom.comp_monoidHom _ _).symm.trans (congrArg _ h)

/-- Maps from the associated log ring to a log ring are equal if they agree on the prelog prism. -/
theorem Hom.ext_of_isLogRing {P : PrelogPrism p α} {Q : PrelogPrism p β} (hβ : IsLogRing β) {f g : Hom P.logify Q}
    (h : f.comp P.toLogify = g.comp P.toLogify) : f = g := by
  have h1 : f.ringHom = g.ringHom := by simpa using congrArg (fun k ↦ k.ringHom) h
  have h2 : f.monoidHom.comp (Logification.of α) = g.monoidHom.comp (Logification.of α) := by
    simpa using congrArg (fun k ↦ k.monoidHom) h
  exact Hom.ext h1 (Logification.hom_ext_of_isLogRing hβ (f := (f.ringHom : A →* B)) (MonoidHom.ext f.apply_monoidHom)
    (h1 ▸ MonoidHom.ext g.apply_monoidHom) h2)

/-- The prelog prism `(A, I, R(A))`, see `TauCeti.LogPair`. -/
def cofree (P : Prism p A) : PrelogPrism p (LogPair.proj p A) := ⟨LogPair.deltaLogStructure, P⟩

@[simp] theorem toPrism_cofree (P : Prism p A) : (cofree P).toPrism = P := rfl

/-- A map of prisms extends to a map to `(B, J, R(B))`. -/
def Hom.toCofree {P : PrelogPrism p α} {Q : Prism p B} (f : Prism.Hom P.toPrism Q) : Hom P (cofree Q) where
  ringHom := f.toRingHom
  monoidHom := (LogPair.map f.toRingHom f.map_delta).comp P.toLogPair
  map_delta := f.map_delta
  apply_monoidHom _ := rfl
  deltaLog_monoidHom _ := rfl
  map_ideal_le := f.map_ideal_le

/-- The prelog prism `(A, I, {1})`. -/
def free (P : Prism p A) : PrelogPrism p (1 : PUnit.{u + 1} →* A) := ⟨default, P⟩

@[simp] theorem toPrism_free (P : Prism p A) : (free P).toPrism = P := rfl

/-- A map of prisms extends to a map from `(A, I, {1})`. -/
def Hom.ofFree {P : Prism p A} {Q : PrelogPrism p β} (f : Prism.Hom P Q.toPrism) : Hom (free.{u} P) Q where
  ringHom := f.toRingHom
  monoidHom := 1
  map_delta := f.map_delta
  apply_monoidHom _ := by simp
  deltaLog_monoidHom m := by
    have h : (free.{u} P).deltaLog m = 0 := (congrArg _ (Subsingleton.elim m 1)).trans (free P).deltaLog_one
    rw [h, one_apply, Q.deltaLog_one, map_zero]
  map_ideal_le := f.map_ideal_le

end PrelogPrism

/-- **The category of prelog prisms** over the prime `p`. -/
structure PrelogPrismCat (p : ℕ) [Fact p.Prime] where
  /-- The ring. -/
  carrier : Type u
  /-- The monoid. -/
  monoid : Type u
  [commRing : CommRing carrier]
  [deltaRing : DeltaRing p carrier]
  [commMonoid : CommMonoid monoid]
  /-- The structure map. -/
  str : monoid →* carrier
  /-- The structure of a prelog prism. -/
  prelogPrism : PrelogPrism p str

namespace PrelogPrismCat

attribute [instance] commRing deltaRing commMonoid

/-- The object given by a prelog prism. -/
abbrev of {A M : Type u} [CommRing A] [DeltaRing p A] [CommMonoid M] {α : M →* A} (P : PrelogPrism p α) :
    PrelogPrismCat.{u} p := ⟨A, M, α, P⟩

instance : Category (PrelogPrismCat.{u} p) where
  Hom X Y := PrelogPrism.Hom X.prelogPrism Y.prelogPrism
  id X := PrelogPrism.Hom.id X.prelogPrism
  comp f g := g.comp f
  id_comp := PrelogPrism.Hom.comp_id
  comp_id := PrelogPrism.Hom.id_comp
  assoc f g h := (PrelogPrism.Hom.comp_assoc h g f).symm

variable {X Y Z : PrelogPrismCat.{u} p}

/-- The map of rings. -/
abbrev ringHom (f : X ⟶ Y) : X.carrier →+* Y.carrier := PrelogPrism.Hom.toHom f |>.ringHom

/-- The map of monoids. -/
abbrev monoidHom (f : X ⟶ Y) : X.monoid →* Y.monoid := PrelogPrism.Hom.toHom f |>.monoidHom

@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : ringHom f = ringHom g) (h' : monoidHom f = monoidHom g) : f = g :=
  PrelogPrism.Hom.ext h h'

@[simp] theorem id_ringHom (X : PrelogPrismCat.{u} p) : ringHom (𝟙 X) = .id _ := PrelogPrism.Hom.id_ringHom _
@[simp] theorem id_monoidHom (X : PrelogPrismCat.{u} p) : monoidHom (𝟙 X) = .id _ := PrelogPrism.Hom.id_monoidHom _
@[simp] theorem comp_ringHom (f : X ⟶ Y) (g : Y ⟶ Z) : ringHom (f ≫ g) = (ringHom g).comp (ringHom f) :=
  PrelogPrism.Hom.comp_ringHom g f
@[simp] theorem comp_monoidHom (f : X ⟶ Y) (g : Y ⟶ Z) : monoidHom (f ≫ g) = (monoidHom g).comp (monoidHom f) :=
  PrelogPrism.Hom.comp_monoidHom g f

theorem str_comp_monoidHom (f : X ⟶ Y) : Y.str.comp (monoidHom f) = (ringHom f : X.carrier →* Y.carrier).comp X.str :=
  MonoidHom.ext (PrelogPrism.Hom.toHom f).apply_monoidHom

/-! ### The forgetful functor and its adjoints -/

/-- The prism of a prelog prism. -/
def forget : PrelogPrismCat.{u} p ⥤ PrismCat.{u} p where
  obj X := .of X.prelogPrism.toPrism
  map f := PrelogPrism.Hom.toPrismHom f
  map_id _ := PrelogPrism.Hom.toPrismHom_id _
  map_comp f g := PrelogPrism.Hom.toPrismHom_comp g f

@[simp]
theorem forget_map_toRingHom (f : X ⟶ Y) : Prism.Hom.toRingHom (forget.map f) = ringHom f :=
  PrelogPrism.Hom.toPrismHom_toRingHom _

/-- A map of prisms, as a map from `(A, I, {1})`. -/
def homOfFree {X : PrismCat.{u} p} (f : X ⟶ forget.obj Y) : of (PrelogPrism.free.{u} X.prism) ⟶ Y :=
  PrelogPrism.Hom.ofFree f

/-- A map of prisms, as a map to `(B, J, R(B))`. -/
def homToCofree {Y : PrismCat.{u} p} (f : forget.obj X ⟶ Y) : X ⟶ of (PrelogPrism.cofree Y.prism) :=
  PrelogPrism.Hom.toCofree f

@[simp] theorem ringHom_homOfFree {X : PrismCat.{u} p} (f : X ⟶ forget.obj Y) :
    ringHom (homOfFree f) = Prism.Hom.toRingHom f := rfl
@[simp] theorem ringHom_homToCofree {Y : PrismCat.{u} p} (f : forget.obj X ⟶ Y) :
    ringHom (homToCofree f) = Prism.Hom.toRingHom f := rfl

/-- Maps from `(A, I, {1})` are equal if the maps of rings are. -/
theorem hom_ext_of_free {X : PrismCat.{u} p} {f g : of (PrelogPrism.free.{u} X.prism) ⟶ Y} (h : ringHom f = ringHom g) :
    f = g :=
  hom_ext h (MonoidHom.ext fun m ↦ by rw [show m = 1 from Subsingleton.elim (α := PUnit) m 1, map_one, map_one])

/-- Maps to `(B, J, R(B))` are equal if the maps of rings are. -/
theorem hom_ext_of_cofree {Y : PrismCat.{u} p} {f g : X ⟶ of (PrelogPrism.cofree Y.prism)} (h : ringHom f = ringHom g) :
    f = g := by
  refine hom_ext h (MonoidHom.ext fun m ↦ LogPair.ext ?_ ?_)
  · exact ((PrelogPrism.Hom.toHom f).apply_monoidHom m).trans
      ((DFunLike.congr_fun h _).trans ((PrelogPrism.Hom.toHom g).apply_monoidHom m).symm)
  · exact ((PrelogPrism.Hom.toHom f).deltaLog_monoidHom m).trans
      ((DFunLike.congr_fun h _).trans ((PrelogPrism.Hom.toHom g).deltaLog_monoidHom m).symm)

/-- The functor `(A, I) ↦ (A, I, {1})`. -/
def free : PrismCat.{u} p ⥤ PrelogPrismCat.{u} p where
  obj X := of (PrelogPrism.free.{u} X.prism)
  map {_ Y} f := homOfFree (Y := of (PrelogPrism.free.{u} Y.prism)) f
  map_id X := hom_ext_of_free (by rw [id_ringHom]; exact PrismCat.id_toRingHom X)
  map_comp f g := hom_ext_of_free (by rw [comp_ringHom]; exact PrismCat.comp_toRingHom f g)

/-- The functor `(A, I) ↦ (A, I, R(A))`. -/
def cofree : PrismCat.{u} p ⥤ PrelogPrismCat.{u} p where
  obj X := of (PrelogPrism.cofree X.prism)
  map {X _} f := homToCofree (X := of (PrelogPrism.cofree X.prism)) f
  map_id X := hom_ext_of_cofree (by rw [id_ringHom]; exact PrismCat.id_toRingHom X)
  map_comp f g := hom_ext_of_cofree (by rw [comp_ringHom]; exact PrismCat.comp_toRingHom f g)

/-- **`(A, I) ↦ (A, I, {1})` is left adjoint to the forgetful functor** (`proofs.md`, 2.2 (a)). -/
def freeAdjunction : free (p := p) ⊣ forget :=
  .mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := forget.map f
          invFun f := homOfFree f
          left_inv f := hom_ext_of_free (forget_map_toRingHom f)
          right_inv f := PrismCat.hom_ext (forget_map_toRingHom _) }
      homEquiv_naturality_left_symm f g := hom_ext_of_free (by
        rw [comp_ringHom]
        exact PrismCat.comp_toRingHom f g)
      homEquiv_naturality_right f g := forget.map_comp f g }

/-- **`(A, I) ↦ (A, I, R(A))` is right adjoint to the forgetful functor** (`proofs.md`, 2.2 (a)). -/
def cofreeAdjunction : forget (p := p) ⊣ cofree :=
  .mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := homToCofree f
          invFun f := forget.map f
          left_inv f := PrismCat.hom_ext (forget_map_toRingHom _)
          right_inv f := hom_ext_of_cofree (forget_map_toRingHom f) }
      homEquiv_naturality_left_symm f g := forget.map_comp f g
      homEquiv_naturality_right f g := hom_ext_of_cofree (by
        rw [comp_ringHom]
        exact PrismCat.comp_toRingHom f g) }

/-- Maps `(A, I, {1}) → (B, J, {1})` are maps of prisms. -/
def freeFullyFaithful : (free (p := p)).FullyFaithful where
  preimage f := forget.map f
  map_preimage f := hom_ext_of_free (forget_map_toRingHom f)
  preimage_map _ := PrismCat.hom_ext (forget_map_toRingHom _)

/-- Maps `(A, I, R(A)) → (B, J, R(B))` are maps of prisms. -/
def cofreeFullyFaithful : (cofree (p := p)).FullyFaithful where
  preimage f := forget.map f
  map_preimage f := hom_ext_of_cofree (forget_map_toRingHom f)
  preimage_map _ := PrismCat.hom_ext (forget_map_toRingHom _)

/-! ### Isomorphisms -/

/-- **A map of prelog prisms is an isomorphism if and only if it is bijective on rings and monoids** (`proofs.md`,
2.1 (a)). -/
theorem isIso_iff_bijective (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective (ringHom f) ∧ Function.Bijective (monoidHom f) := by
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [← forget_map_toRingHom]
    exact (PrismCat.isIso_iff_bijective (forget.map f)).mp inferInstance
  · refine MonoidHom.bijective_of_comp_eq_id (g := monoidHom (inv f)) ?_ ?_
    · rw [← comp_monoidHom, IsIso.hom_inv_id, id_monoidHom]
    · rw [← comp_monoidHom, IsIso.inv_hom_id, id_monoidHom]
  · have h1' : Function.Bijective (Prism.Hom.toRingHom (forget.map f)) := by rwa [forget_map_toRingHom]
    let e := PrismCat.invOfBijective (forget.map f) h1'
    let e' : Y.carrier →+* X.carrier := e.toRingHom
    have he (b : Y.carrier) : ringHom f (e' b) = b := by
      have h := congrArg Prism.Hom.toRingHom (PrismCat.invOfBijective_comp (forget.map f) h1')
      rw [PrismCat.comp_toRingHom, PrismCat.id_toRingHom, forget_map_toRingHom] at h
      exact DFunLike.congr_fun h b
    let h := MulEquiv.ofBijective (monoidHom f) h2
    have hh (n : Y.monoid) : monoidHom f (h.symm n) = n := h.apply_symm_apply n
    let g : Y ⟶ X :=
      { ringHom := e'
        monoidHom := h.symm.toMonoidHom
        map_delta := e.map_delta
        apply_monoidHom := fun n ↦ h1.1 <| ((PrelogPrism.Hom.toHom f).apply_monoidHom _).symm.trans <|
          (congrArg Y.str (hh n)).trans (he _).symm
        deltaLog_monoidHom := fun n ↦ h1.1 <| ((PrelogPrism.Hom.toHom f).deltaLog_monoidHom _).symm.trans <|
          (congrArg Y.prelogPrism.deltaLog (hh n)).trans (he _).symm
        map_ideal_le := e.map_ideal_le }
    refine ⟨g, hom_ext ?_ ?_, hom_ext ?_ ?_⟩
    · rw [comp_ringHom, id_ringHom]
      exact RingHom.ext fun a ↦ h1.1 (he _)
    · rw [comp_monoidHom, id_monoidHom]
      exact MonoidHom.ext fun m ↦ h2.1 (hh _)
    · rw [comp_ringHom, id_ringHom]
      exact RingHom.ext he
    · rw [comp_monoidHom, id_monoidHom]
      exact MonoidHom.ext hh

/-! ### Log rings -/

variable (p) in
/-- The property of a prelog prism that its prelog ring is a log ring. -/
def isLog : ObjectProperty (PrelogPrismCat.{u} p) := fun X ↦ IsLogRing X.str

/-- The map from a prelog prism to the one on its associated log ring. -/
noncomputable def toLogify (X : PrelogPrismCat.{u} p) : X ⟶ of X.prelogPrism.logify := X.prelogPrism.toLogify

/-- The extension of a map to a log ring. -/
noncomputable def liftLogify (hY : IsLogRing Y.str) (f : X ⟶ Y) : of X.prelogPrism.logify ⟶ Y :=
  PrelogPrism.Hom.liftLogify hY f

@[reassoc (attr := simp)]
theorem toLogify_liftLogify (hY : IsLogRing Y.str) (f : X ⟶ Y) : toLogify X ≫ liftLogify hY f = f :=
  PrelogPrism.Hom.liftLogify_comp_toLogify hY f

theorem hom_ext_of_logify (hY : IsLogRing Y.str) {f g : of X.prelogPrism.logify ⟶ Y}
    (h : toLogify X ≫ f = toLogify X ≫ g) : f = g := PrelogPrism.Hom.ext_of_isLogRing hY h

/-- **The associated log ring, as a functor.** -/
noncomputable def logification : PrelogPrismCat.{u} p ⥤ (isLog p).FullSubcategory where
  obj X := ⟨of X.prelogPrism.logify, Logification.isLogRing_toRing _⟩
  map {_ Y} f := ObjectProperty.homMk (liftLogify (Logification.isLogRing_toRing _) (f ≫ toLogify Y))
  map_id X := ObjectProperty.hom_ext _ <| hom_ext_of_logify (Logification.isLogRing_toRing _) <|
    (toLogify_liftLogify _ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  map_comp {X Y Z} f g := ObjectProperty.hom_ext _ <| hom_ext_of_logify (Logification.isLogRing_toRing _) <| by
    refine (toLogify_liftLogify _ _).trans ?_
    refine Eq.trans ?_ (toLogify_liftLogify_assoc _ _ _).symm
    rw [Category.assoc, Category.assoc]
    exact congrArg (f ≫ ·) (toLogify_liftLogify (Logification.isLogRing_toRing Z.str) (g ≫ toLogify Z)).symm

/-- **The associated log ring is left adjoint to the inclusion of the log rings** (`proofs.md`, 2.1 (b)). -/
noncomputable def logificationAdjunction : logification (p := p) ⊣ (isLog p).ι :=
  .mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := toLogify X ≫ f.hom
          invFun f := ObjectProperty.homMk (liftLogify Y.property f)
          left_inv f := ObjectProperty.hom_ext _ (hom_ext_of_logify Y.property (toLogify_liftLogify _ _))
          right_inv f := toLogify_liftLogify _ _ }
      homEquiv_naturality_left_symm {X' X Y} f g := ObjectProperty.hom_ext _ <| hom_ext_of_logify Y.property <| by
        refine (toLogify_liftLogify _ _).trans ?_
        refine Eq.trans ?_ (toLogify_liftLogify_assoc _ _ _).symm
        exact (congrArg (f ≫ ·) (toLogify_liftLogify Y.property g).symm).trans
          (Category.assoc f (toLogify X) (liftLogify Y.property g)).symm
      homEquiv_naturality_right f g := (Category.assoc (toLogify _) f.hom g.hom).symm }

/-- The prism `X` with the trivial log structure `Aˣ`. -/
def trivObj (X : PrismCat.{u} p) : PrelogPrismCat.{u} p :=
  of (α := Units.coeHom X.carrier) ⟨.units p X.carrier, X.prism⟩

/-- The object is the one given by Tau Ceti's `TauCeti.PrelogPrism.units`. -/
theorem trivObj_eq (X : PrismCat.{u} p) : trivObj X = of (PrelogPrism.units X.prism) := by
  have h : (⟨.units p X.carrier, X.prism⟩ : PrelogPrism p (Units.coeHom X.carrier)) = PrelogPrism.units X.prism :=
    PrelogPrism.ext (by rw [PrelogPrism.toDeltaLogStructure_units]) (by rw [PrelogPrism.toPrism_units])
  rw [trivObj, h]

theorem isLog_trivObj (X : PrismCat.{u} p) : isLog p (trivObj X) := isLogRing_units

omit [Fact p.Prime] in
theorem deltaLog_units_map {A B : Type*} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B] (g : A →+* B)
    (hg : ∀ a, g (DeltaRing.delta p a) = DeltaRing.delta p (g a)) (u : Aˣ) :
    (DeltaLogStructure.units p B).deltaLog (Units.map g u) = g ((DeltaLogStructure.units p A).deltaLog u) := by
  simp [← map_inv, hg]

/-- A map of prisms, as a map from the trivial log structure to a log ring. -/
noncomputable def homOfUnits {X : PrismCat.{u} p} (hY : IsLogRing Y.str) (f : X ⟶ forget.obj Y) :
    trivObj X ⟶ Y :=
  letI g : X.carrier →+* Y.carrier := Prism.Hom.toRingHom f
  { ringHom := g
    monoidHom := hY.unitsHom.comp (Units.map g)
    map_delta := f.map_delta
    apply_monoidHom := fun _ ↦ hY.apply_unitsHom _
    deltaLog_monoidHom := fun u ↦ (Y.prelogPrism.deltaLog_eq_deltaLog_units (hY.apply_unitsHom _)).trans
      ((deltaLog_units_map g f.map_delta u))
    map_ideal_le := f.map_ideal_le }

@[simp] theorem ringHom_homOfUnits {X : PrismCat.{u} p} (hY : IsLogRing Y.str) (f : X ⟶ forget.obj Y) :
    ringHom (homOfUnits hY f) = Prism.Hom.toRingHom f := rfl

/-- A map from a trivial log structure to a log ring is determined by the map of rings. -/
theorem hom_ext_of_units {X : PrismCat.{u} p} (hY : IsLogRing Y.str) {f g : trivObj X ⟶ Y}
    (h : ringHom f = ringHom g) : f = g :=
  hom_ext h (hY.hom_ext_of_isUnit (by rw [str_comp_monoidHom, str_comp_monoidHom, h]) fun u ↦ by
    have h1 := DFunLike.congr_fun (str_comp_monoidHom f) u
    exact h1 ▸ (u.isUnit.map (ringHom f)))

/-- **Prisms with the trivial log structure**, as a functor `(A, I) ↦ (A, I, Aˣ)`. -/
noncomputable def triv : PrismCat.{u} p ⥤ (isLog p).FullSubcategory where
  obj X := ⟨trivObj X, isLog_trivObj X⟩
  map {_ Y} f := ObjectProperty.homMk (homOfUnits (Y := trivObj Y) (isLog_trivObj Y) f)
  map_id X := ObjectProperty.hom_ext _ <| hom_ext_of_units (isLog_trivObj X) <| by
    rw [ObjectProperty.FullSubcategory.id_hom, id_ringHom]
    exact PrismCat.id_toRingHom X
  map_comp {_ _ Z} f g := ObjectProperty.hom_ext _ <| hom_ext_of_units (isLog_trivObj Z) <| by
    rw [ObjectProperty.FullSubcategory.comp_hom, comp_ringHom]
    exact PrismCat.comp_toRingHom f g

/-- **Maps from a trivial log structure see only the prism**: `triv` is left adjoint to the forgetful functor on log rings
(`proofs.md`, 2.2 (b)). -/
noncomputable def trivAdjunction : triv (p := p) ⊣ (isLog p).ι ⋙ forget :=
  .mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := forget.map f.hom
          invFun f := ObjectProperty.homMk (homOfUnits Y.property f)
          left_inv f := ObjectProperty.hom_ext _ (hom_ext_of_units Y.property (forget_map_toRingHom f.hom))
          right_inv f := PrismCat.hom_ext (forget_map_toRingHom _) }
      homEquiv_naturality_left_symm {X' X Y} f g := ObjectProperty.hom_ext _ <| hom_ext_of_units Y.property <| by
        rw [ObjectProperty.FullSubcategory.comp_hom, comp_ringHom]
        exact PrismCat.comp_toRingHom f g
      homEquiv_naturality_right f g := forget.map_comp f.hom g.hom }

/-- **Prisms with trivial log structures are a full subcategory.** -/
noncomputable def trivFullyFaithful : (triv (p := p)).FullyFaithful where
  preimage f := forget.map f.hom
  map_preimage {_ Y} f := ObjectProperty.hom_ext _ (hom_ext_of_units (triv.obj Y).property (forget_map_toRingHom f.hom))
  preimage_map _ := PrismCat.hom_ext (forget_map_toRingHom _)

/-- The log ring associated with the monoid `{1}` is the trivial log structure. -/
noncomputable def freeCompLogification : free ⋙ logification (p := p) ≅ triv :=
  (freeAdjunction.comp logificationAdjunction).leftAdjointUniq trivAdjunction

end PrelogPrismCat

end TauCeti
