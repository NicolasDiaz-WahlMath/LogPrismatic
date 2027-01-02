/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Sites.CechProperties
public import LogPrismatic.Pullback.BaseChange
import LogPrismatic.Pullback.Flat

/-!
# Čech complexes of modules, and flat base change

Let `F` be a functor to abelian groups on which a commutative ring `A` acts by endomorphisms. Then `A` acts on the values of `F`, on the Čech
complexes and on their cohomology. If `A → A'` is flat, and the terms of a Čech complex over `A'` are the base changes of those of a Čech complex
over `A`, then the same holds for the cohomology. Nothing in this file is about prisms. This is the general part of `proofs.md`, 10.10 (b).

## Main definitions

* `TauCeti.ScalarAction A F`: an action of `A` on `F`.
* `TauCeti.ScalarAction.Obj`, `TauCeti.ScalarAction.Homology`: the values of `F` and the cohomology of a Čech complex, as modules over `A`.
* `TauCeti.ScalarAction.classMap`: the class of a cocycle.

## Main results

* `TauCeti.IsBaseChangeMap.ker`, `TauCeti.IsBaseChangeMap.coker`: base change of kernels, along flat maps, and of cokernels.
* `TauCeti.ScalarAction.exists_isBaseChangeMap_homology`: **flat base change for Čech complexes**.

## Mathlib

Mathlib has homology in the category of modules over a ring and flat base change for complexes in it. The maps here are semilinear and the
complexes consist of abelian groups, as sheaf cohomology does in Mathlib. A theory of sheaf cohomology with values in modules should replace the
definitions of this file.

## Tau Ceti

Roadmap PrismaticCohomology, §1.8.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe v v' w w' t t' u

/-! ### Kernels and cokernels -/

section LinearAlgebra

variable {A A' : Type*} [CommRing A] [CommRing A'] {φ : A →+* A'} {L M N : Type*} [AddCommGroup L] [Module A L] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] {L' M' N' : Type*} [AddCommGroup L'] [Module A' L'] [AddCommGroup M'] [Module A' M'] [AddCommGroup N'] [Module A' N']
  {a : L →ₗ[A] M} {b : M →ₗ[A] N} {a' : L' →ₗ[A'] M'} {b' : M' →ₗ[A'] N'} {l : L →ₛₗ[φ] L'} {m : M →ₛₗ[φ] M'} {n : N →ₛₗ[φ] N'}

private theorem lift_map (h : ∀ x, m (a x) = a' (l x)) (x : Pullback φ L) :
    Pullback.lift m (Pullback.map φ a x) = a' (Pullback.lift l x) :=
  LinearMap.congr_fun (f := Pullback.lift m ∘ₗ Pullback.map φ a) (g := a' ∘ₗ Pullback.lift l) (Pullback.hom_ext fun x ↦ by simp [h]) x

/-- **Flat base change of kernels.** -/
theorem IsBaseChangeMap.ker (hφ : φ.Flat) (ha : Function.Injective a) (ha' : Function.Injective a') (h : Function.Exact a b)
    (h' : Function.Exact a' b') (hm : IsBaseChangeMap φ m) (hn : IsBaseChangeMap φ n) (hl : ∀ x, m (a x) = a' (l x))
    (hb : ∀ x, n (b x) = b' (m x)) : IsBaseChangeMap φ l := by
  have : Module.Flat A (Along φ) := hφ
  constructor
  · refine .of_comp (f := a') ?_
    have h1 : a' ∘ Pullback.lift l = Pullback.lift m ∘ Pullback.map φ a := funext fun x ↦ (lift_map hl x).symm
    rw [h1]
    exact hm.1.comp (Pullback.map_injective φ ha)
  · intro y
    obtain ⟨z, hz⟩ := hm.2 (a' y)
    have h1 : Pullback.map φ b z = 0 := hn.1 (by rw [lift_map hb, hz, map_zero]; exact (h' _).mpr ⟨y, rfl⟩)
    obtain ⟨x, rfl⟩ := (Pullback.map_exact φ h z).mp h1
    exact ⟨x, ha' ((lift_map hl x).symm.trans hz)⟩

/-- **Base change of cokernels.** -/
theorem IsBaseChangeMap.coker (hb₀ : Function.Surjective b) (hb₀' : Function.Surjective b') (h : ∀ x, b (a x) = 0)
    (h' : ∀ y, b' y = 0 → ∃ x, a' x = y) (hl : IsBaseChangeMap φ l) (hm : IsBaseChangeMap φ m) (ha : ∀ x, m (a x) = a' (l x))
    (hb : ∀ x, n (b x) = b' (m x)) : IsBaseChangeMap φ n := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨z, rfl⟩ := Pullback.map_surjective φ hb₀ x
    rw [lift_map hb] at hx
    obtain ⟨y, hy⟩ := h' _ hx
    obtain ⟨y, rfl⟩ := hl.2 y
    obtain rfl : Pullback.map φ a y = z := hm.1 ((lift_map ha y).trans hy)
    have h1 : b ∘ₗ a = 0 := LinearMap.ext h
    rw [← LinearMap.comp_apply, ← Pullback.map_comp, h1, Pullback.map_zero, LinearMap.zero_apply]
  · intro y
    obtain ⟨z, rfl⟩ := hb₀' y
    obtain ⟨x, rfl⟩ := hm.2 z
    exact ⟨Pullback.map φ b x, lift_map hb x⟩

/-- Base change maps are kept by isomorphisms. -/
theorem IsBaseChangeMap.conj (hl : IsBaseChangeMap φ l) (e : L ≃ₗ[A] M) (e' : L' ≃ₗ[A'] M') (h : ∀ x, m (e x) = e' (l x)) :
    IsBaseChangeMap φ m :=
  .coker (a := (0 : L →ₗ[A] L)) (a' := (0 : L' →ₗ[A'] L')) (b := e.toLinearMap) (b' := e'.toLinearMap) e.surjective e'.surjective
    (fun _ ↦ map_zero e) (fun _ hy ↦ ⟨0, (e'.map_eq_zero_iff.mp hy).symm⟩) hl hl (fun _ ↦ map_zero l) h

end LinearAlgebra

/-! ### Actions of a ring on a functor -/

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒟' : Type w'} [Category.{v'} 𝒟'] {A A' : Type*} [CommRing A] [CommRing A']

/-- The differential is compatible with maps from a nerve to the image of a nerve under a functor. -/
theorem CechNerve.map_d_comp {S : 𝒟} {r : ∀ ⦃Z : 𝒟⦄, (S ⟶ Z) → (S ⟶ Z) → Prop} (T : CechNerve S r) {S' : 𝒟'}
    {r' : ∀ ⦃Z : 𝒟'⦄, (S' ⟶ Z) → (S' ⟶ Z) → Prop} (T' : CechNerve S' r') (G : 𝒟' ⥤ 𝒟) (F : 𝒟 ⥤ AddCommGrpCat.{t})
    {h : ∀ n, T.obj n ⟶ G.obj (T'.obj n)} (hδ : ∀ {n} (i : Fin (n + 2)), T.δ i ≫ h (n + 1) = h n ≫ G.map (T'.δ i)) {n : ℕ}
    (x : F.obj (T.obj n)) : F.map (h (n + 1)) (T.d F n x) = T'.d (G ⋙ F) n (F.map (h n) x) := by
  rw [CechNerve.d_apply, CechNerve.d_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, ← ConcreteCategory.comp_apply, ← F.map_comp, hδ, F.map_comp]
  rfl

variable (A) in
/-- **An action of the ring `A`** on a functor to abelian groups. -/
structure ScalarAction (F : 𝒟 ⥤ AddCommGrpCat.{t}) where
  /-- The multiplication by an element. -/
  hom : A → (F ⟶ F)
  hom_one : hom 1 = 𝟙 F
  hom_mul (a b : A) : hom (a * b) = hom b ≫ hom a
  hom_add (a b : A) : hom (a + b) = hom a + hom b

namespace ScalarAction

variable {F : 𝒟 ⥤ AddCommGrpCat.{t}} (ρ : ScalarAction A F)

theorem hom_zero : ρ.hom 0 = 0 := by simpa using ρ.hom_add 0 0

/-- The value of `F` at an object, as a module over `A`. -/
@[nolint unusedArguments]
def Obj (_ρ : ScalarAction A F) (X : 𝒟) : Type t := F.obj X

instance (X : 𝒟) : AddCommGroup (ρ.Obj X) := inferInstanceAs (AddCommGroup (F.obj X))

instance (X : 𝒟) : Module A (ρ.Obj X) where
  smul a x := (ρ.hom a).app X x
  one_smul x := congrArg (fun φ : F ⟶ F ↦ φ.app X x) ρ.hom_one
  mul_smul a b x := congrArg (fun φ : F ⟶ F ↦ φ.app X x) (ρ.hom_mul a b)
  smul_zero a := map_zero ((ρ.hom a).app X).hom
  smul_add a := map_add ((ρ.hom a).app X).hom
  add_smul a b x := congrArg (fun φ : F ⟶ F ↦ φ.app X x) (ρ.hom_add a b)
  zero_smul x := congrArg (fun φ : F ⟶ F ↦ φ.app X x) ρ.hom_zero

variable {S : 𝒟} {r : ∀ ⦃Z : 𝒟⦄, (S ⟶ Z) → (S ⟶ Z) → Prop} (T : CechNerve S r)

/-- The differential of the Čech complex, as a linear map. -/
noncomputable def d (n : ℕ) : ρ.Obj (T.obj n) →ₗ[A] ρ.Obj (T.obj (n + 1)) where
  toFun := T.d F n
  map_add' := map_add (T.d F n)
  map_smul' a x := T.d_naturality (ρ.hom a) x

/-- The cohomology of the Čech complex, as a module over `A`. -/
@[nolint unusedArguments]
def Homology (_ρ : ScalarAction A F) (T : CechNerve S r) (n : ℕ) : Type t := (T.complex F).homology n

noncomputable instance (n : ℕ) : AddCommGroup (ρ.Homology T n) := inferInstanceAs (AddCommGroup ((T.complex F).homology n))

/-- The endomorphism of the cohomology that is given by an element. -/
theorem homologyMap_homologyMk (a : A) (n : ℕ) (x : (ρ.d T n).ker) :
    CechNerve.homologyMap T (ρ.hom a) n (T.homologyMk F n x) = T.homologyMk F n (a • x : (ρ.d T n).ker) :=
  CechNerve.homologyMap_homologyMk T (ρ.hom a) _

noncomputable instance (n : ℕ) : Module A (ρ.Homology T n) :=
  letI : SMul A (ρ.Homology T n) := ⟨fun a ↦ CechNerve.homologyMap T (ρ.hom a) n⟩
  Function.Surjective.module (M := (ρ.d T n).ker) A (T.homologyMk F n) (T.homologyMk_surjective F n) fun a x ↦
    (ρ.homologyMap_homologyMk T a n x).symm

theorem smul_homology_def (n : ℕ) (a : A) (x : ρ.Homology T n) : a • x = CechNerve.homologyMap T (ρ.hom a) n x := rfl

/-- **The class of a cocycle**, as a linear map. -/
noncomputable def classMap (n : ℕ) : (ρ.d T n).ker →ₗ[A] ρ.Homology T n where
  toFun := T.homologyMk F n
  map_add' := map_add (T.homologyMk F n)
  map_smul' a x := (ρ.homologyMap_homologyMk T a n x).symm

theorem classMap_surjective (n : ℕ) : Function.Surjective (ρ.classMap T n) := T.homologyMk_surjective F n

theorem classMap_eq_zero_iff {n : ℕ} (x : (ρ.d T (n + 1)).ker) : ρ.classMap T (n + 1) x = 0 ↔ ∃ y, ρ.d T n y = x.1 :=
  T.homologyMk_eq_zero_iff F x

theorem classMap_zero_eq_zero_iff (x : (ρ.d T 0).ker) : ρ.classMap T 0 x = 0 ↔ x = 0 := T.homologyMk_zero_eq_zero_iff F x

/-! ### Flat base change -/

variable {F' : 𝒟' ⥤ AddCommGrpCat.{t'}} (ρ' : ScalarAction A' F') {S' : 𝒟'} {r' : ∀ ⦃Z : 𝒟'⦄, (S' ⟶ Z) → (S' ⟶ Z) → Prop} (T' : CechNerve S' r')
  {φ : A →+* A'} {m : ∀ n, ρ.Obj (T.obj n) →ₛₗ[φ] ρ'.Obj (T'.obj n)}

/-- The map on cocycles of a map of complexes. -/
def mapKer (hd : ∀ n x, m (n + 1) (ρ.d T n x) = ρ'.d T' n (m n x)) (n : ℕ) : (ρ.d T n).ker →ₛₗ[φ] (ρ'.d T' n).ker where
  toFun x := ⟨m n x, (hd n x).symm.trans ((congrArg (m (n + 1)) x.2).trans (map_zero _))⟩
  map_add' _ _ := Subtype.ext (map_add (m n) _ _)
  map_smul' _ _ := Subtype.ext (map_smulₛₗ (m n) _ _)

/-- **Flat base change for Čech complexes** (`proofs.md`, 10.10 (b)). Let the terms of the complex of `T'` be the base changes of those of the
complex of `T` along a flat map `A → A'`. Then the cohomology is the base change too. -/
theorem exists_isBaseChangeMap_homology (hφ : φ.Flat) (hm : ∀ n, IsBaseChangeMap φ (m n))
    (hd : ∀ n x, m (n + 1) (ρ.d T n x) = ρ'.d T' n (m n x)) (n : ℕ) :
    ∃ l : ρ.Homology T n →ₛₗ[φ] ρ'.Homology T' n, IsBaseChangeMap φ l ∧ ∀ x, l (ρ.classMap T n x) = ρ'.classMap T' n (mapKer ρ T ρ' T' hd n x) := by
  have h1 (n : ℕ) : IsBaseChangeMap φ (mapKer ρ T ρ' T' hd n) := .ker (a := (ρ.d T n).ker.subtype) (a' := (ρ'.d T' n).ker.subtype) hφ
    Subtype.val_injective Subtype.val_injective (LinearMap.exact_subtype_ker_map _) (LinearMap.exact_subtype_ker_map _) (hm n) (hm (n + 1))
    (fun _ ↦ rfl) (hd n)
  have h2 (x) (hx : ρ.classMap T n x = 0) : ρ'.classMap T' n (mapKer ρ T ρ' T' hd n x) = 0 := by
    cases n with
    | zero =>
      obtain rfl := (ρ.classMap_zero_eq_zero_iff T x).mp hx
      rw [map_zero, map_zero]
    | succ n =>
      obtain ⟨y, hy⟩ := (ρ.classMap_eq_zero_iff T x).mp hx
      exact (ρ'.classMap_eq_zero_iff T' _).mpr ⟨m n y, (hd n y).symm.trans (congrArg (m (n + 1)) hy)⟩
  have h3 (x y) (h : ρ.classMap T n x = ρ.classMap T n y) : ρ'.classMap T' n (mapKer ρ T ρ' T' hd n x) = ρ'.classMap T' n (mapKer ρ T ρ' T' hd n y) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact h2 _ (by rw [map_sub, h, sub_self])
  let s := Function.surjInv (ρ.classMap_surjective T n)
  have hs (x) : ρ.classMap T n (s x) = x := Function.surjInv_eq _ x
  let l : ρ.Homology T n →ₛₗ[φ] ρ'.Homology T' n :=
    { toFun := fun x ↦ ρ'.classMap T' n (mapKer ρ T ρ' T' hd n (s x))
      map_add' := fun x y ↦ by
        rw [← map_add, ← map_add]
        exact h3 _ _ (by rw [map_add, hs, hs, hs])
      map_smul' := fun a x ↦ by
        rw [← map_smul, ← map_smulₛₗ]
        exact h3 _ _ (by rw [map_smul, hs, hs]) }
  have hl (x) : l (ρ.classMap T n x) = ρ'.classMap T' n (mapKer ρ T ρ' T' hd n x) := h3 _ _ (hs _)
  refine ⟨l, ?_, hl⟩
  cases n with
  | zero =>
    refine .coker (a := (0 : (ρ.d T 0).ker →ₗ[A] _)) (a' := (0 : (ρ'.d T' 0).ker →ₗ[A'] _)) (b := ρ.classMap T 0) (b' := ρ'.classMap T' 0)
      (ρ.classMap_surjective T 0) (ρ'.classMap_surjective T' 0) (fun _ ↦ map_zero _) (fun y hy ↦ ⟨0, ?_⟩) (h1 0) (h1 0) (fun _ ↦ map_zero _) hl
    exact ((ρ'.classMap_zero_eq_zero_iff T' y).mp hy).symm
  | succ n =>
    have h4 (x) : ρ.d T (n + 1) (ρ.d T n x) = 0 := T.d_d F x
    have h4' (x) : ρ'.d T' (n + 1) (ρ'.d T' n x) = 0 := T'.d_d F' x
    refine .coker (a := (ρ.d T n).codRestrict _ h4) (a' := (ρ'.d T' n).codRestrict _ h4') (b := ρ.classMap T (n + 1)) (b' := ρ'.classMap T' (n + 1))
      (ρ.classMap_surjective T _) (ρ'.classMap_surjective T' _) (fun x ↦ (ρ.classMap_eq_zero_iff T _).mpr ⟨x, rfl⟩) (fun y hy ↦ ?_) (hm n) (h1 (n + 1))
      (fun x ↦ Subtype.ext (hd n x)) hl
    obtain ⟨x, hx⟩ := (ρ'.classMap_eq_zero_iff T' y).mp hy
    exact ⟨x, Subtype.ext hx⟩

end ScalarAction

end TauCeti
