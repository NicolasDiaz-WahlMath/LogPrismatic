/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Category.CoveringFamilies
public import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.Algebra.Category.MonCat.Limits
import Mathlib.Algebra.Category.MonCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Associated sheaves of monoids

Let `T` be the covering families of a category `𝒞`. We regard functors from `𝒞` to commutative monoids as presheaves on `𝒞ᵒᵖ`. A map
`F ⟶ G` to a sheaf is the associated sheaf of `F` if it is locally bijective, in terms of finite covering families (`proofs.md`,
8.2 (b)).

## Main definitions

* `IsMonoidSheaf T F`: the sheaf condition for a functor to commutative monoids.
* `IsLocallyBijective T η`: the conditions (L1) and (L2).

## Main results

* `exists_isLocallyBijective`: every functor to commutative monoids has an associated sheaf, if `𝒞` is essentially small.
* `IsLocallyBijective.bijective`: a locally bijective map between sheaves is bijective.

## Tau Ceti

General theory of sites. The existence is taken from Mathlib.
-/

@[expose] public section

universe u w

open CategoryTheory Limits Opposite

namespace TauCeti

variable {𝒞 : Type w} [Category.{u} 𝒞] (T : CoveringFamilies 𝒞)

/-- A functor from `𝒞` to commutative monoids is a sheaf on `𝒞ᵒᵖ`. -/
def IsMonoidSheaf (F : 𝒞 ⥤ CommMonCat.{u}) : Prop := T.HasUniqueGluing (F ⋙ forget CommMonCat)

section

variable {T} {F G H : 𝒞 ⥤ CommMonCat.{u}} {ι : Type} [Finite ι] {X : 𝒞} {Y : ι → 𝒞} {f : ∀ i, X ⟶ Y i}

theorem map_comp_apply (F : 𝒞 ⥤ CommMonCat.{u}) {X Y Z : 𝒞} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
    (F.map (f ≫ g)).hom x = (F.map g).hom ((F.map f).hom x) := by
  rw [F.map_comp]; rfl

theorem map_id_apply (F : 𝒞 ⥤ CommMonCat.{u}) (X : 𝒞) (x : F.obj X) : (F.map (𝟙 X)).hom x = x := by
  rw [F.map_id]; rfl

theorem app_map_apply (η : F ⟶ G) {X Y : 𝒞} (f : X ⟶ Y) (x : F.obj X) :
    (η.app Y).hom ((F.map f).hom x) = (G.map f).hom ((η.app X).hom x) :=
  DFunLike.congr_fun (congrArg CommMonCat.Hom.hom (η.naturality f)) x

/-- Sections of a sheaf can be glued along a finite covering family. -/
theorem IsMonoidSheaf.existsUnique (hF : IsMonoidSheaf T F) (hf : T.IsCovering f) (s : ∀ i, F.obj (Y i))
    (hs : ∀ (i j) {Z : 𝒞} (a : Y i ⟶ Z) (b : Y j ⟶ Z), f i ≫ a = f j ≫ b → (F.map a).hom (s i) = (F.map b).hom (s j)) :
    ∃! x : F.obj X, ∀ i, (F.map (f i)).hom x = s i :=
  hF f hf s hs

/-- Sections of a sheaf that agree on a covering family are equal. -/
theorem IsMonoidSheaf.ext (hF : IsMonoidSheaf T F) (hf : T.IsCovering f) {x y : F.obj X}
    (h : ∀ i, (F.map (f i)).hom x = (F.map (f i)).hom y) : x = y :=
  (hF.existsUnique hf (fun i ↦ (F.map (f i)).hom y) fun i j Z a b e ↦ by rw [← map_comp_apply, e, map_comp_apply]).unique h fun _ ↦ rfl

/-- A section of a sheaf is invertible if it is so on a covering family. -/
theorem IsMonoidSheaf.isUnit (hF : IsMonoidSheaf T F) (hf : T.IsCovering f) {x : F.obj X}
    (h : ∀ i, IsUnit ((F.map (f i)).hom x)) : IsUnit x := by
  choose y hy using fun i ↦ (h i).exists_right_inv
  obtain ⟨z, hz, -⟩ := hF.existsUnique hf y fun i j Z a b e ↦ by
    have h1 := congrArg (F.map a).hom (hy i)
    have h2 := congrArg (F.map b).hom (hy j)
    rw [map_mul, map_one, ← map_comp_apply] at h1 h2
    rw [← e] at h2
    exact (IsUnit.of_mul_eq_one _ h1).mul_left_cancel (h1.trans h2.symm)
  exact .of_mul_eq_one z (hF.ext hf fun i ↦ by rw [map_mul, hz, hy, map_one])

/-- **Divisibility in a sheaf of cancellative monoids is local.** -/
theorem IsMonoidSheaf.dvd (hF : IsMonoidSheaf T F) (hc : ∀ Z, IsCancelMul (F.obj Z)) (hf : T.IsCovering f) {x y : F.obj X}
    (h : ∀ i, (F.map (f i)).hom y ∣ (F.map (f i)).hom x) : y ∣ x := by
  choose s hs using h
  obtain ⟨z, hz, -⟩ := hF.existsUnique hf s fun i j Z a b e ↦ by
    have := hc Z
    have h1 {k : ι} (c : Y k ⟶ Z) : (F.map (f k ≫ c)).hom x = (F.map (f k ≫ c)).hom y * (F.map c).hom (s k) := by
      rw [map_comp_apply, map_comp_apply, hs, map_mul]
    exact mul_left_cancel (a := (F.map (f i ≫ a)).hom y) ((h1 a).symm.trans (by rw [e]; exact h1 b))
  exact ⟨z, hF.ext hf fun i ↦ by rw [map_mul, hz, hs]⟩

end

/-- **Locally bijective maps** `F ⟶ G` (`proofs.md`, 8.2 (b)). If `G` is a sheaf, this means that it is the sheaf associated with `F`. -/
structure IsLocallyBijective {F G : 𝒞 ⥤ CommMonCat.{u}} (η : F ⟶ G) : Prop where
  /-- The condition (L1). -/
  exists_map_eq {X : 𝒞} {x y : F.obj X} : (η.app X).hom x = (η.app X).hom y → ∃ (ι : Type) (_ : Finite ι) (Y : ι → 𝒞)
    (f : ∀ i, X ⟶ Y i), T.IsCovering f ∧ ∀ i, (F.map (f i)).hom x = (F.map (f i)).hom y
  /-- The condition (L2). -/
  exists_app_eq {X : 𝒞} (s : G.obj X) : ∃ (ι : Type) (_ : Finite ι) (Y : ι → 𝒞) (f : ∀ i, X ⟶ Y i),
    T.IsCovering f ∧ ∀ i, ∃ x : F.obj (Y i), (η.app (Y i)).hom x = (G.map (f i)).hom s

variable {T} {F G : 𝒞 ⥤ CommMonCat.{u}} {η : F ⟶ G}

/-- A map that is bijective on a covering family of every object is locally bijective. -/
theorem IsLocallyBijective.of_exists_isCover (h : ∀ X : 𝒞, ∃ (ι : Type) (_ : Finite ι) (Y : ι → 𝒞) (f : ∀ i, X ⟶ Y i),
    T.IsCovering f ∧ ∀ i, Function.Bijective (η.app (Y i)).hom) : IsLocallyBijective T η where
  exists_map_eq {X x y} e := by
    obtain ⟨ι, hι, Y, f, hf, H⟩ := h X
    exact ⟨ι, hι, Y, f, hf, fun i ↦ (H i).1 (by rw [app_map_apply, app_map_apply, e])⟩
  exists_app_eq {X} s := by
    obtain ⟨ι, hι, Y, f, hf, H⟩ := h X
    exact ⟨ι, hι, Y, f, hf, fun i ↦ (H i).2 _⟩

theorem IsLocallyBijective.of_bijective (h : ∀ X, Function.Bijective (η.app X).hom) : IsLocallyBijective T η :=
  .of_exists_isCover fun X ↦ ⟨Unit, inferInstance, _, _, T.isCovering_id X, fun _ ↦ h X⟩

section

variable {H : 𝒞 ⥤ CommMonCat.{u}} {ζ : G ⟶ H}

theorem IsLocallyBijective.comp (h : IsLocallyBijective T η) (h' : IsLocallyBijective T ζ) : IsLocallyBijective T (η ≫ ζ) where
  exists_map_eq {X x y} e := by
    obtain ⟨ι, _, Y, f, hf, h1⟩ := h'.exists_map_eq e
    choose κ hκ Z g hg h2 using fun i ↦ h.exists_map_eq (x := (F.map (f i)).hom x) (y := (F.map (f i)).hom y)
      (by rw [app_map_apply, app_map_apply]; exact h1 i)
    refine ⟨Σ i, κ i, inferInstance, _, _, T.isCovering_sigma hf hg, fun a ↦ ?_⟩
    rw [map_comp_apply, map_comp_apply, h2]
  exists_app_eq {X} s := by
    obtain ⟨ι, _, Y, f, hf, h1⟩ := h'.exists_app_eq s
    choose t ht using h1
    choose κ hκ Z g hg h2 using fun i ↦ h.exists_app_eq (t i)
    refine ⟨Σ i, κ i, inferInstance, _, _, T.isCovering_sigma hf hg, fun a ↦ ?_⟩
    obtain ⟨x, hx⟩ := h2 a.1 a.2
    refine ⟨x, ?_⟩
    rw [map_comp_apply, ← ht, ← app_map_apply, ← hx]
    rfl

theorem IsLocallyBijective.of_comp (h : IsLocallyBijective T η) (h' : IsLocallyBijective T (η ≫ ζ)) : IsLocallyBijective T ζ where
  exists_map_eq {X x y} e := by
    obtain ⟨ι, _, Y, f, hf, h1⟩ := h.exists_app_eq x
    choose x' hx using h1
    choose κ hκ Z g hg h2 using fun i ↦ h.exists_app_eq ((G.map (f i)).hom y)
    choose y' hy using h2
    choose τ hτ W k hk h3 using fun a : Σ i, κ i ↦ h'.exists_map_eq (x := (F.map (g a.1 a.2)).hom (x' a.1)) (y := y' a.1 a.2) (by
      change (ζ.app _).hom ((η.app _).hom _) = (ζ.app _).hom ((η.app _).hom _)
      rw [app_map_apply, hx, hy, app_map_apply, app_map_apply, app_map_apply, app_map_apply, e])
    refine ⟨Σ a : Σ i, κ i, τ a, inferInstance, _, _, T.isCovering_sigma (T.isCovering_sigma hf hg) hk, fun a ↦ ?_⟩
    have h4 := congrArg (η.app _).hom (h3 a.1 a.2)
    rw [app_map_apply, app_map_apply, app_map_apply, hx, hy] at h4
    rw [map_comp_apply, map_comp_apply, map_comp_apply, map_comp_apply, h4]
  exists_app_eq {X} s := by
    obtain ⟨ι, hι, Y, f, hf, h1⟩ := h'.exists_app_eq s
    exact ⟨ι, hι, Y, f, hf, fun i ↦ (h1 i).elim fun x hx ↦ ⟨(η.app _).hom x, hx⟩⟩

end

theorem IsLocallyBijective.injective (h : IsLocallyBijective T η) (hF : IsMonoidSheaf T F) (X : 𝒞) :
    Function.Injective (η.app X).hom := fun x y e ↦ by
  obtain ⟨ι, _, Y, f, hf, H⟩ := h.exists_map_eq e
  exact hF.ext hf H

/-- A locally bijective map of sheaves is bijective. -/
theorem IsLocallyBijective.bijective (h : IsLocallyBijective T η) (hF : IsMonoidSheaf T F) (hG : IsMonoidSheaf T G) (X : 𝒞) :
    Function.Bijective (η.app X).hom := by
  refine ⟨h.injective hF X, fun s ↦ ?_⟩
  obtain ⟨ι, _, Y, f, hf, H⟩ := h.exists_app_eq s
  choose x hx using H
  obtain ⟨y, hy, -⟩ := hF.existsUnique hf x fun i j Z a b e ↦ h.injective hF Z (by
    rw [app_map_apply, app_map_apply, hx, hx, ← map_comp_apply, ← map_comp_apply, e])
  exact ⟨y, hG.ext hf fun i ↦ by rw [← app_map_apply, hy, hx]⟩

/-- Equality in a sheaf can be tested where a given section of `G` comes from `F`. -/
theorem IsLocallyBijective.ext_of_section (h : IsLocallyBijective T η) {H : 𝒞 ⥤ CommMonCat.{u}} (hH : IsMonoidSheaf T H) {X : 𝒞} (s : G.obj X)
    {x y : H.obj X} (e : ∀ {Y : 𝒞} (f : X ⟶ Y) (z : F.obj Y), (η.app Y).hom z = (G.map f).hom s → (H.map f).hom x = (H.map f).hom y) :
    x = y := by
  obtain ⟨ι, _, Y, f, hf, hs⟩ := h.exists_app_eq s
  exact hH.ext hf fun i ↦ (hs i).elim (e (f i))

/-- Equality in a sheaf can be tested where given sections of `F` with the same image in `G` are equal. -/
theorem IsLocallyBijective.ext_of_app_eq (h : IsLocallyBijective T η) {H : 𝒞 ⥤ CommMonCat.{u}} (hH : IsMonoidSheaf T H) {X : 𝒞}
    {s t : F.obj X} (hst : (η.app X).hom s = (η.app X).hom t) {x y : H.obj X}
    (e : ∀ {Y : 𝒞} (f : X ⟶ Y), (F.map f).hom s = (F.map f).hom t → (H.map f).hom x = (H.map f).hom y) : x = y := by
  obtain ⟨ι, _, Y, f, hf, hs⟩ := h.exists_map_eq hst
  exact hH.ext hf fun i ↦ e (f i) (hs i)

/-- The sheaf associated with a presheaf of integral monoids consists of integral monoids. -/
theorem IsLocallyBijective.isCancelMul (h : IsLocallyBijective T η) (hG : IsMonoidSheaf T G) (hF : ∀ X, IsCancelMul (F.obj X)) (X : 𝒞) :
    IsCancelMul (G.obj X) := by
  have h1 : IsLeftCancelMul (G.obj X) := ⟨fun a b c (e : a * b = a * c) ↦ by
    refine h.ext_of_section hG a fun {Y₁} f₁ a₁ ha ↦ h.ext_of_section hG ((G.map f₁).hom b) fun {Y₂} f₂ b₁ hb ↦ ?_
    refine h.ext_of_section hG ((G.map f₂).hom ((G.map f₁).hom c)) fun {Y₃} f₃ c₁ hc ↦ ?_
    have h2 : (η.app Y₃).hom ((F.map (f₂ ≫ f₃)).hom a₁ * (F.map f₃).hom b₁) = (η.app Y₃).hom ((F.map (f₂ ≫ f₃)).hom a₁ * c₁) := by
      rw [map_mul, map_mul, app_map_apply, app_map_apply, ha, hb, hc]
      simp only [← map_comp_apply, Category.assoc, ← map_mul, e]
    rw [← hb, ← hc, ← app_map_apply]
    refine h.ext_of_app_eq hG h2 fun f h3 ↦ ?_
    rw [map_mul, map_mul] at h3
    have := hF
    rw [← app_map_apply, ← app_map_apply, mul_left_cancel h3]⟩
  exact { h1 with mul_right_cancel := fun a b c e ↦ mul_left_cancel (a := a) (by simpa only [mul_comm] using e) }

/-- **Existence of the associated sheaf** (`proofs.md`, 8.2 (b)). -/
theorem exists_isLocallyBijective [EssentiallySmall.{u} 𝒞] (F : 𝒞 ⥤ CommMonCat.{u}) :
    ∃ (G : 𝒞 ⥤ CommMonCat.{u}) (η : F ⟶ G), IsMonoidSheaf T G ∧ IsLocallyBijective T η := by
  let J := T.topology
  let J' := (equivSmallModel.{u} 𝒞ᵒᵖ).inverse.inducedTopology J
  have hcolim {K : Type u} [SmallCategory K] [IsFiltered K] : HasColimitsOfShape K CommMonCat.{u} :=
    ⟨fun F ↦ ⟨_, CommMonCat.FilteredColimits.colimitCoconeIsColimit F⟩⟩
  have : ∀ X, HasColimitsOfShape (J'.Cover X)ᵒᵖ CommMonCat.{u} := fun X ↦ hcolim
  have : HasSheafify J' CommMonCat.{u} := inferInstance
  have : J'.WEqualsLocallyBijective CommMonCat.{u} := inferInstance
  have : HasSheafify J CommMonCat.{u} := hasSheafifyEssentiallySmallSite J CommMonCat.{u}
  have : J.WEqualsLocallyBijective CommMonCat.{u} := GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall J
  have : J.HasSheafCompose (forget CommMonCat.{u}) := hasSheafComposeEssentiallySmallSite.{u} J _ _ _
  let P : 𝒞ᵒᵖᵒᵖ ⥤ CommMonCat.{u} := unopUnop 𝒞 ⋙ F
  let S := (presheafToSheaf J CommMonCat.{u}).obj P
  let t : P ⟶ S.obj := toSheafify J P
  have h1 : Presheaf.IsLocallyInjective J t := inferInstance
  have h2 : Presheaf.IsLocallySurjective J t := inferInstance
  refine ⟨opOp 𝒞 ⋙ S.obj, Functor.whiskerLeft (opOp 𝒞) t, ?_, ⟨fun {X x y} e ↦ ?_, fun {X} s ↦ ?_⟩⟩
  · have h3 : Presieve.IsSheaf J (S.obj ⋙ forget CommMonCat) := (isSheaf_iff_isSheaf_of_type J _).mp
      (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget CommMonCat.{u}) S.obj S.property)
    have h4 : T.HasUniqueGluing (opOp 𝒞 ⋙ S.obj ⋙ forget CommMonCat) := CoveringFamilies.hasUniqueGluing_of_isSheaf h3
    exact fun {_ _ _ _} f hf s hs ↦ h4 f hf s hs
  · obtain ⟨ι, _, Y, f, hf, hc⟩ := T.mem_topology_iff.mp (Presheaf.equalizerSieve_mem J t (X := op (op X)) x y e)
    exact ⟨ι, inferInstance, Y, f, hc, hf⟩
  · obtain ⟨ι, _, Y, f, hf, hc⟩ := T.mem_topology_iff.mp (Presheaf.imageSieve_mem J t (U := op (op X)) s)
    exact ⟨ι, inferInstance, Y, f, hc, hf⟩

end TauCeti
