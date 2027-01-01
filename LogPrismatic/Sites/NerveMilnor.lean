/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Sites.CechNerve
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Čech complexes of a limit

Let `F` be the limit of functors `G 0 ← G 1 ← …` to abelian groups, with surjective maps. Then the cohomology of the Čech complex of `F` is related
to that of the `G m` by the exact sequence `0 → lim¹ Hⁿ⁻¹(G m) → Hⁿ(F) → lim Hⁿ(G m) → 0`. This is the general part of `proofs.md`, 10.7 (b).

## Main definitions

* `CechNerve.complexFunctor T`: the Čech complex, as a functor in the coefficients.
* `CechNerve.homologyMap T φ n`: the map on cohomology.
* `SequentialLimit F G`: the functor `F` is the limit of the `G m`, with surjective maps.

## Main results

* `SequentialLimit.exists_homologyMap_eq`: `Hⁿ(F) → lim Hⁿ(G m)` is surjective.
* `SequentialLimit.exists_connecting`: its kernel is the cokernel of `1 - t` on `∏ Hⁿ⁻¹(G m)`, which is `lim¹`.

## Tau Ceti

Tau Ceti has the sequence for limits of complexes of modules (`Algebra/Category/ModuleCat/Tower`). It can replace the proof in this file.
-/

@[expose] public section

open CategoryTheory Limits

namespace TauCeti

universe t v w

variable {𝒟 : Type w} [Category.{v} 𝒟] {S : 𝒟} {r : ∀ ⦃Z : 𝒟⦄, (S ⟶ Z) → (S ⟶ Z) → Prop} (T : CechNerve S r)

namespace CechNerve

/-- The Čech complex, as a functor in the coefficients. -/
noncomputable def complexFunctor : (𝒟 ⥤ AddCommGrpCat.{t}) ⥤ CochainComplex AddCommGrpCat.{t} ℕ :=
  (CosimplicialObject.whiskering _ _).flip.obj T.cosimplicial ⋙ AlgebraicTopology.alternatingCofaceMapComplex _

theorem complexFunctor_obj (F : 𝒟 ⥤ AddCommGrpCat.{t}) : T.complexFunctor.obj F = T.complex F := rfl

theorem complexFunctor_map_f {F F' : 𝒟 ⥤ AddCommGrpCat.{t}} (φ : F ⟶ F') (n : ℕ) : (T.complexFunctor.map φ).f n = φ.app (T.obj n) := rfl

/-- The map on the cohomology of the Čech complexes. -/
noncomputable def homologyMap {F F' : 𝒟 ⥤ AddCommGrpCat.{t}} (φ : F ⟶ F') (n : ℕ) : (T.complex F).homology n →+ (T.complex F').homology n :=
  (HomologicalComplex.homologyMap (T.complexFunctor.map φ) n).hom

theorem map_mem_ker {F F' : 𝒟 ⥤ AddCommGrpCat.{t}} (φ : F ⟶ F') {n : ℕ} (x : (T.d F n).ker) : φ.app _ x.1 ∈ (T.d F' n).ker := by
  rw [AddMonoidHom.mem_ker, d_naturality, AddMonoidHom.mem_ker.mp x.2, map_zero]

theorem homologyMap_homologyMk {F F' : 𝒟 ⥤ AddCommGrpCat.{t}} (φ : F ⟶ F') {n : ℕ} (x : (T.d F n).ker) :
    T.homologyMap φ n (T.homologyMk F n x) = T.homologyMk F' n ⟨φ.app _ x.1, T.map_mem_ker φ x⟩ := by
  have h1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (T.complexFunctor.map φ) n)
    ((T.complex F).liftCycles (AddCommGrpCat.ofHom (T.d F n).ker.subtype) (n + 1) ((ComplexShape.up _).next_eq' rfl) (by
      rw [complex_d]; ext x; exact x.2) x)
  refine h1.trans (congrArg ((T.complex F').homologyπ n) ?_)
  refine (AddCommGrpCat.mono_iff_injective ((T.complex F').iCycles n)).mp inferInstance ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom ((T.complex F').liftCycles_i _ _ _ _) _).symm
  refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (T.complexFunctor.map φ) n) _).trans ?_
  have h2 : (T.complex F).iCycles n ((T.complex F).liftCycles (AddCommGrpCat.ofHom (T.d F n).ker.subtype) (n + 1) ((ComplexShape.up _).next_eq' rfl) (by
      rw [complex_d]; ext x; exact x.2) x) = x.1 :=
    ConcreteCategory.congr_hom ((T.complex F).liftCycles_i (AddCommGrpCat.ofHom (T.d F n).ker.subtype) (n + 1) ((ComplexShape.up _).next_eq' rfl) _) x
  exact congrArg (φ.app (T.obj n)) h2

end CechNerve

/-- The product of a sequence of functors to abelian groups. -/
def piFunctor (G : ℕ → 𝒟 ⥤ AddCommGrpCat.{t}) : 𝒟 ⥤ AddCommGrpCat.{t} where
  obj X := .of (∀ m, (G m).obj X)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.pi fun m ↦ ((G m).map f).hom.comp (Pi.evalAddMonoidHom _ m))
  map_id X := by ext x m; exact ConcreteCategory.congr_hom ((G m).map_id X) (x m)
  map_comp f g := by ext x m; exact ConcreteCategory.congr_hom ((G m).map_comp f g) (x m)

/-- The projections of the product. -/
def piFunctorProj (G : ℕ → 𝒟 ⥤ AddCommGrpCat.{t}) (m : ℕ) : piFunctor G ⟶ G m where
  app X := AddCommGrpCat.ofHom (Pi.evalAddMonoidHom _ m)

/-- **The functor `F` is the limit** of the functors `G m`, with surjective maps. -/
structure SequentialLimit (F : 𝒟 ⥤ AddCommGrpCat.{t}) (G : ℕ → 𝒟 ⥤ AddCommGrpCat.{t}) where
  /-- The transition maps. -/
  t (m : ℕ) : G (m + 1) ⟶ G m
  /-- The maps from the limit. -/
  φ (m : ℕ) : F ⟶ G m
  w (m : ℕ) : φ (m + 1) ≫ t m = φ m
  surjective (m : ℕ) (X : 𝒟) : Function.Surjective ((t m).app X)
  existsUnique (X : 𝒟) (y : ∀ m, (G m).obj X) (hy : ∀ m, (t m).app X (y (m + 1)) = y m) : ∃! x, ∀ m, (φ m).app X x = y m

namespace SequentialLimit

variable {F : 𝒟 ⥤ AddCommGrpCat.{t}} {G : ℕ → 𝒟 ⥤ AddCommGrpCat.{t}} (L : SequentialLimit F G)

theorem t_φ (m : ℕ) {X : 𝒟} (x : F.obj X) : (L.t m).app X ((L.φ (m + 1)).app X x) = (L.φ m).app X x :=
  ConcreteCategory.congr_hom (congrArg (fun k ↦ k.app X) (L.w m)) x

/-- The map `F ⟶ ∏ G m`. -/
def ι : F ⟶ piFunctor G where
  app X := AddCommGrpCat.ofHom (AddMonoidHom.pi fun m ↦ ((L.φ m).app X).hom)
  naturality X Y f := by ext x; exact funext fun m ↦ ConcreteCategory.congr_hom ((L.φ m).naturality f) x

/-- The map `1 - t` on `∏ G m`. -/
def shift : piFunctor G ⟶ piFunctor G where
  app X := AddCommGrpCat.ofHom (AddMonoidHom.pi fun m ↦ Pi.evalAddMonoidHom (fun m ↦ (G m).obj X) m -
    ((L.t m).app X).hom.comp (Pi.evalAddMonoidHom (fun m ↦ (G m).obj X) (m + 1)))
  naturality X Y f := by
    ext x
    refine funext fun m ↦ ?_
    have h := ConcreteCategory.congr_hom ((L.t m).naturality f) (x (m + 1))
    change (G m).map f (x m) - (L.t m).app Y ((G (m + 1)).map f (x (m + 1))) = (G m).map f (x m - (L.t m).app X (x (m + 1)))
    rw [map_sub]
    exact congrArg (_ - ·) h

theorem ι_app (X : 𝒟) (x : F.obj X) (m : ℕ) : L.ι.app X x m = (L.φ m).app X x := rfl

theorem shift_app (X : 𝒟) (y : ∀ m, (G m).obj X) (m : ℕ) : L.shift.app X y m = y m - (L.t m).app X (y (m + 1)) := rfl

theorem shift_surjective (X : 𝒟) (y : ∀ m, (G m).obj X) : ∃ z : ∀ m, (G m).obj X, ∀ m, z m - (L.t m).app X (z (m + 1)) = y m := by
  choose s hs using fun m ↦ L.surjective m X
  refine ⟨fun m ↦ Nat.rec (motive := fun m ↦ (G m).obj X) 0 (fun m z ↦ s m (z - y m)) m, fun m ↦ ?_⟩
  rw [hs]
  exact sub_sub_cancel _ _

/-- The exact sequence `0 ⟶ C(F) ⟶ C(∏ G m) ⟶ C(∏ G m) ⟶ 0`. -/
noncomputable def shortComplex : ShortComplex (CochainComplex AddCommGrpCat.{t} ℕ) :=
  .mk (T.complexFunctor.map L.ι) (T.complexFunctor.map L.shift) (by
    rw [← Functor.map_comp]
    have h : L.ι ≫ L.shift = 0 := by
      ext X x
      exact funext fun m ↦ sub_eq_zero.mpr (L.t_φ m x).symm
    rw [h]
    ext n x
    rfl)

theorem shortExact : (L.shortComplex T).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have h1 : ((L.shortComplex T).map (HomologicalComplex.eval _ _ n)).Exact := (ShortComplex.ab_exact_iff _).mpr fun y hy ↦ by
    have hy' (m : ℕ) : (L.t m).app (T.obj n) (y (m + 1)) = y m := (sub_eq_zero.mp (congrFun hy m)).symm
    obtain ⟨x, hx, -⟩ := L.existsUnique (T.obj n) y hy'
    exact ⟨x, funext hx⟩
  have h2 : Mono ((L.shortComplex T).map (HomologicalComplex.eval _ _ n)).f := (AddCommGrpCat.mono_iff_injective _).mpr fun x x' h ↦
    (L.existsUnique (T.obj n) (fun m ↦ (L.φ m).app _ x) fun m ↦ L.t_φ m x).unique (fun _ ↦ rfl) fun m ↦ (congrFun h m).symm
  have h3 : Epi ((L.shortComplex T).map (HomologicalComplex.eval _ _ n)).g := (AddCommGrpCat.epi_iff_surjective _).mpr fun y ↦
    let ⟨z, hz⟩ := L.shift_surjective (T.obj n) y
    ⟨z, funext hz⟩
  exact ⟨h1⟩

/-- The map from the cohomology of a product to the product of the cohomology groups. -/
noncomputable def homologyPi (G : ℕ → 𝒟 ⥤ AddCommGrpCat.{t}) (n : ℕ) :
    (T.complex (piFunctor G)).homology n →+ ∀ m, (T.complex (G m)).homology n :=
  AddMonoidHom.pi fun m ↦ T.homologyMap (piFunctorProj G m) n

theorem homologyPi_homologyMk (G : ℕ → 𝒟 ⥤ AddCommGrpCat.{t}) {n : ℕ} (x : (T.d (piFunctor G) n).ker) (m : ℕ) :
    homologyPi T G n (T.homologyMk _ n x) m = T.homologyMk (G m) n ⟨x.1 m, T.map_mem_ker (piFunctorProj G m) x⟩ :=
  T.homologyMap_homologyMk (piFunctorProj G m) x

theorem d_piFunctor (G : ℕ → 𝒟 ⥤ AddCommGrpCat.{t}) {n : ℕ} (x : ∀ m, (G m).obj (T.obj n)) (m : ℕ) :
    T.d (piFunctor G) n x m = T.d (G m) n (x m) := (T.d_naturality (piFunctorProj G m) (x : (piFunctor G).obj (T.obj n))).symm

theorem homologyPi_bijective (G : ℕ → 𝒟 ⥤ AddCommGrpCat.{t}) (n : ℕ) : Function.Bijective (homologyPi T G n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := T.homologyMk_surjective _ n x
    have h1 (m : ℕ) := (homologyPi_homologyMk T G x m).symm.trans (congrFun hx m)
    cases n with
    | zero =>
      refine (T.homologyMk_zero_eq_zero_iff _ x).mpr (Subtype.ext (funext fun m ↦ ?_))
      exact congrArg Subtype.val ((T.homologyMk_zero_eq_zero_iff _ _).mp (h1 m))
    | succ n =>
      choose y hy using fun m ↦ (T.homologyMk_eq_zero_iff _ _).mp (h1 m)
      exact (T.homologyMk_eq_zero_iff _ x).mpr ⟨y, funext fun m ↦ (d_piFunctor T G y m).trans (hy m)⟩
  · choose x hx using fun m ↦ T.homologyMk_surjective (G m) n (y m)
    have h1 : T.d (piFunctor G) n (fun m ↦ (x m).1) = 0 := funext fun m ↦ (d_piFunctor T G _ m).trans (x m).2
    exact ⟨T.homologyMk _ n ⟨_, h1⟩, funext fun m ↦ (homologyPi_homologyMk T G _ m).trans (hx m)⟩

theorem homologyPi_ι {n : ℕ} (x : (T.complex F).homology n) (m : ℕ) :
    homologyPi T G n (T.homologyMap L.ι n x) m = T.homologyMap (L.φ m) n x := by
  obtain ⟨x, rfl⟩ := T.homologyMk_surjective _ n x
  rw [T.homologyMap_homologyMk, homologyPi_homologyMk, T.homologyMap_homologyMk]
  rfl

theorem homologyPi_shift {n : ℕ} (x : (T.complex (piFunctor G)).homology n) (m : ℕ) : homologyPi T G n (T.homologyMap L.shift n x) m =
    homologyPi T G n x m - T.homologyMap (L.t m) n (homologyPi T G n x (m + 1)) := by
  obtain ⟨x, rfl⟩ := T.homologyMk_surjective _ n x
  rw [T.homologyMap_homologyMk, homologyPi_homologyMk, homologyPi_homologyMk, homologyPi_homologyMk, T.homologyMap_homologyMk, ← map_sub]
  rfl

/-- **Compatible classes come from the limit**: `Hⁿ(F) → lim Hⁿ(G m)` is surjective. -/
theorem exists_homologyMap_eq {n : ℕ} (y : ∀ m, (T.complex (G m)).homology n) (hy : ∀ m, T.homologyMap (L.t m) n (y (m + 1)) = y m) :
    ∃ x, ∀ m, T.homologyMap (L.φ m) n x = y m := by
  obtain ⟨y, rfl⟩ := (homologyPi_bijective T G n).2 y
  have h1 : T.homologyMap L.shift n y = 0 := (homologyPi_bijective T G n).1 (funext fun m ↦ by
    rw [L.homologyPi_shift, hy, sub_self, map_zero]; rfl)
  obtain ⟨x, hx⟩ := (ShortComplex.ab_exact_iff _).mp ((L.shortExact T).homology_exact₂ n) y h1
  refine ⟨x, fun m ↦ (L.homologyPi_ι T x m).symm.trans ?_⟩
  exact congrArg (fun z ↦ homologyPi T G n z m) hx

/-- **The kernel of `Hⁿ⁺¹(F) → lim Hⁿ⁺¹(G m)`** is the cokernel of `1 - t` on `∏ Hⁿ(G m)`, that is, `lim¹ Hⁿ(G m)`. -/
theorem exists_connecting (n : ℕ) : ∃ δ : (∀ m, (T.complex (G m)).homology n) →+ (T.complex F).homology (n + 1),
    (∀ y, δ y = 0 ↔ ∃ z : ∀ m, (T.complex (G m)).homology n, ∀ m, z m - T.homologyMap (L.t m) n (z (m + 1)) = y m) ∧
      ∀ x, (∃ y, δ y = x) ↔ ∀ m, T.homologyMap (L.φ m) (n + 1) x = 0 := by
  let e := AddEquiv.ofBijective _ (homologyPi_bijective T G n)
  let δ₀ := ((L.shortExact T).δ n (n + 1) rfl).hom
  have h3 := (ShortComplex.ab_exact_iff _).mp ((L.shortExact T).homology_exact₃ n (n + 1) rfl)
  have h3' (z) : δ₀ (T.homologyMap L.shift n z) = 0 := ConcreteCategory.congr_hom ((L.shortExact T).comp_δ n (n + 1) rfl) z
  have h1 := (ShortComplex.ab_exact_iff _).mp ((L.shortExact T).homology_exact₁ n (n + 1) rfl)
  have h1' (z) : T.homologyMap L.ι (n + 1) (δ₀ z) = 0 := ConcreteCategory.congr_hom ((L.shortExact T).δ_comp n (n + 1) rfl) z
  refine ⟨δ₀.comp e.symm.toAddMonoidHom, fun y ↦ ⟨fun hy ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩, fun x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
  · obtain ⟨z, hz⟩ := h3 _ hy
    refine ⟨e z, fun m ↦ (L.homologyPi_shift T z m).symm.trans ?_⟩
    exact (congrArg (fun z ↦ homologyPi T G n z m) hz).trans (congrFun (e.apply_symm_apply y) m)
  · obtain ⟨z, rfl⟩ := e.surjective z
    have h : e.symm y = T.homologyMap L.shift n z := e.injective ((e.apply_symm_apply y).trans
      (funext fun m ↦ (hz m).symm.trans (L.homologyPi_shift T z m).symm))
    exact (congrArg δ₀ h).trans (h3' z)
  · rintro ⟨y, rfl⟩ m
    exact (L.homologyPi_ι T _ m).symm.trans ((congrArg (fun z ↦ homologyPi T G (n + 1) z m) (h1' _)).trans (congrFun (map_zero _) m))
  · obtain ⟨y, hy⟩ := h1 x ((homologyPi_bijective T G (n + 1)).1 ((funext fun m ↦ (L.homologyPi_ι T x m).trans (hx m)).trans (map_zero _).symm))
    exact ⟨e y, (congrArg δ₀ (e.symm_apply_apply y)).trans hy⟩

/-- In degree `0` the cohomology of the limit is the limit of the cohomology groups. -/
theorem homologyMap_zero_injective {x : (T.complex F).homology 0} (hx : ∀ m, T.homologyMap (L.φ m) 0 x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := T.homologyMk_surjective _ 0 x
  refine (T.homologyMk_zero_eq_zero_iff _ x).mpr (Subtype.ext ?_)
  have h1 (m : ℕ) : (L.φ m).app _ x.1 = 0 :=
    congrArg Subtype.val ((T.homologyMk_zero_eq_zero_iff _ _).mp ((T.homologyMap_homologyMk (L.φ m) x).symm.trans (hx m)))
  exact (L.existsUnique (T.obj 0) 0 fun m ↦ map_zero _).unique h1 fun m ↦ map_zero _

end SequentialLimit

end TauCeti
