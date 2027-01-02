/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Sites.CoveringObject
public import LogPrismatic.Sites.NerveMilnor

/-!
# First properties of cohomology given by Čech complexes

Let `S` be a covering object of a site whose self-coproducts have no cohomology with values in `G`. This file contains the general part of
`proofs.md`, 10.6 (d) and 10.7.

## Main definitions

* `CoproductNerve.ofIsInitial`: the self-coproducts of an initial object.
* `CoproductNerve.mapFunctor`: the image of the self-coproducts under a functor that preserves them.

## Main results

* `CoproductNerve.d_zero_eq_zero_iff`: the cocycles in degree `0` are the elements with the same image under all maps.
* `CoproductNerve.d_one_eq_zero`, `CoproductNerve.not_exists_d_zero_eq`: cocycles in degree `1` given by pairs of maps.
* `SectionsIso.cohomologyZeroEquiv`: the cohomology in degree `0`.
* `SectionsIso.initialEquiv`, `SectionsIso.subsingleton_H_of_isInitial`: the cohomology if there is an initial object.
* `CoproductNerve.mapFunctorHomologyEquiv`: the Čech complexes of `F` and of `E ⋙ F`.
* `SectionsIso.exists_map_eq`, `SectionsIso.exists_connecting`: the cohomology of a limit.

## Tau Ceti

Roadmap PrismaticCohomology, §1.8.
-/

@[expose] public section

open CategoryTheory Limits Opposite Abelian

namespace TauCeti

universe t v w v' w'

variable {𝒟 : Type w} [Category.{v} 𝒟] {J : GrothendieckTopology 𝒟ᵒᵖ}

namespace CoproductNerve

/-- The cocycles in degree `0`. -/
theorem d_zero_eq_zero_iff {S : 𝒟} (T : CoproductNerve S) {F : 𝒟 ⥤ AddCommGrpCat.{t}} (x : F.obj (T.obj 0)) :
    CechNerve.d T F 0 x = 0 ↔ ∀ {Z : 𝒟} (a b : T.obj 0 ⟶ Z), F.map a x = F.map b x := by
  rw [CechNerve.d_zero_apply, sub_eq_zero]
  refine ⟨fun h Z a b ↦ ?_, fun h ↦ h _ _⟩
  let c : T.obj 1 ⟶ Z := T.desc ![T.ι 0 0 ≫ b, T.ι 0 0 ≫ a] fun _ _ ↦ trivial
  have h0 : CechNerve.δ T 0 ≫ c = a := T.hom_ext (fun _ _ ↦ trivial) fun i ↦ by
    obtain rfl := Fin.fin_one_eq_zero i
    rw [CechNerve.ι_δ_assoc]; exact T.ι_desc _ _ 1
  have h1 : CechNerve.δ T 1 ≫ c = b := T.hom_ext (fun _ _ ↦ trivial) fun i ↦ by
    obtain rfl := Fin.fin_one_eq_zero i
    rw [CechNerve.ι_δ_assoc]; exact T.ι_desc _ _ 0
  rw [← h0, ← h1, F.map_comp, F.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h]

section Pair

variable {S : 𝒟} (T : CoproductNerve S) {F : 𝒟 ⥤ AddCommGrpCat.{t}} (c : ∀ {Z : 𝒟}, (S ⟶ Z) → (S ⟶ Z) → F.obj Z)
  (hc : ∀ {Z Z' : 𝒟} (f : Z ⟶ Z') (a b : S ⟶ Z), F.map f (c a b) = c (a ≫ f) (b ≫ f))

include hc in
/-- **Cocycles in degree `1`**: a function on pairs of maps out of `S` that is natural and additive. -/
theorem d_one_eq_zero (hc' : ∀ {Z : 𝒟} (a₀ a₁ a₂ : S ⟶ Z), c a₀ a₁ + c a₁ a₂ = c a₀ a₂) : CechNerve.d T F 1 (c (T.ι 1 0) (T.ι 1 1)) = 0 := by
  have h (i : Fin 3) : F.map (CechNerve.δ T i) (c (T.ι 1 0) (T.ι 1 1)) = c (T.ι 2 (i.succAbove 0)) (T.ι 2 (i.succAbove 1)) :=
    (hc _ _ _).trans (congrArg₂ c (T.ι_δ i 0) (T.ι_δ i 1))
  refine (CechNerve.d_apply T F _).trans ?_
  rw [Fin.sum_univ_three, h, h, h]
  change (-1 : ℤ) ^ 0 • c (T.ι 2 1) (T.ι 2 2) + (-1 : ℤ) ^ 1 • c (T.ι 2 0) (T.ι 2 2) + (-1 : ℤ) ^ 2 • c (T.ι 2 0) (T.ι 2 1) = 0
  rw [← hc' (T.ι 2 0) (T.ι 2 1) (T.ι 2 2)]
  simp

include hc in
/-- Such a cocycle is not a coboundary if its value is not zero on two maps that induce the same map on `F`. -/
theorem not_exists_d_zero_eq {Z : 𝒟} {a b : S ⟶ Z} (h : F.map a = F.map b) (h0 : c a b ≠ 0) :
    ¬∃ y, CechNerve.d T F 0 y = c (T.ι 1 0) (T.ι 1 1) := by
  rintro ⟨y, hy⟩
  let r : T.obj 0 ⟶ S := T.desc (fun _ ↦ 𝟙 S) fun _ _ ↦ trivial
  let l : T.obj 1 ⟶ Z := T.desc ![a, b] fun _ _ ↦ trivial
  have hl (i : Fin 2) : T.ι 1 i ≫ l = ![a, b] i := T.ι_desc _ _ i
  have hr : T.ι 0 0 ≫ r = 𝟙 S := T.ι_desc _ _ 0
  have h1 : CechNerve.δ T 0 ≫ l = r ≫ b := T.hom_ext (fun _ _ ↦ trivial) fun i ↦ by
    obtain rfl := Fin.fin_one_eq_zero i
    rw [CechNerve.ι_δ_assoc, reassoc_of% hr]; exact hl 1
  have h2 : CechNerve.δ T 1 ≫ l = r ≫ a := T.hom_ext (fun _ _ ↦ trivial) fun i ↦ by
    obtain rfl := Fin.fin_one_eq_zero i
    rw [CechNerve.ι_δ_assoc, reassoc_of% hr]; exact hl 0
  refine h0 ?_
  have h3 : F.map l (c (T.ι 1 0) (T.ι 1 1)) = c a b := (hc _ _ _).trans (congrArg₂ c (hl 0) (hl 1))
  rw [← h3, ← hy, CechNerve.d_zero_apply, map_sub, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp, ← F.map_comp,
    h1, h2, F.map_comp, F.map_comp, h, sub_self]

end Pair

/-- The self-coproducts of an initial object. -/
def ofIsInitial {X₀ : 𝒟} (h₀ : IsInitial X₀) : CoproductNerve X₀ where
  obj _ := X₀
  ι _ _ := 𝟙 X₀
  rel _ _ _ := trivial
  existsUnique _ _ := ⟨h₀.to _, fun _ ↦ h₀.hom_ext _ _, fun _ _ ↦ h₀.hom_ext _ _⟩

variable {X₀ : 𝒟} (h₀ : IsInitial X₀) (F : 𝒟 ⥤ AddCommGrpCat.{t})

theorem ofIsInitial_d (n : ℕ) (x : F.obj X₀) : CechNerve.d (ofIsInitial h₀) F n x = if Even n then (0 : F.obj X₀) else x := by
  have h (i : Fin (n + 2)) : F.map (CechNerve.δ (ofIsInitial h₀) i) x = x :=
    (congrArg (fun k : X₀ ⟶ X₀ ↦ F.map k x) (h₀.hom_ext _ (𝟙 X₀))).trans (ConcreteCategory.congr_hom (F.map_id X₀) x)
  have h1 : ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • x = if Even n then 0 else x := by
    rw [← Finset.sum_smul, Fin.sum_neg_one_pow]
    by_cases hn : Even n
    · rw [ite_eq_left (by simpa [Nat.even_add] using hn), ite_eq_left hn, zero_smul]
    · rw [ite_eq_right (by simpa [Nat.even_add] using hn), ite_eq_right hn, one_smul]
  exact (CechNerve.d_apply (ofIsInitial h₀) F x).trans ((Finset.sum_congr rfl fun i _ ↦ congrArg (_ • ·) (h i)).trans h1)

/-- The Čech complex of an initial object is exact in positive degrees. -/
theorem ofIsInitial_exact (n : ℕ) (x : F.obj X₀) (hx : CechNerve.d (ofIsInitial h₀) F (n + 1) x = 0) :
    ∃ y, CechNerve.d (ofIsInitial h₀) F n y = x := by
  rw [ofIsInitial_d] at hx
  by_cases hn : Even n
  · rw [ite_eq_right (by simpa [Nat.even_add_one] using hn)] at hx
    exact ⟨0, (map_zero _).trans hx.symm⟩
  · exact ⟨x, (ofIsInitial_d h₀ F n x).trans (ite_eq_right hn)⟩

section MapFunctor

variable {𝒞 : Type w'} [Category.{v'} 𝒞] (E : 𝒟 ⥤ 𝒞) {S : 𝒟} (T : CoproductNerve S)
  (hT : ∀ (n : ℕ) (Z : 𝒞) (a : Fin (n + 1) → (E.obj S ⟶ Z)), ∃! b : E.obj (T.obj n) ⟶ Z, ∀ i, E.map (T.ι n i) ≫ b = a i)

/-- The image of the self-coproducts under a functor that preserves them. -/
def mapFunctor : CoproductNerve (E.obj S) where
  obj n := E.obj (T.obj n)
  ι n i := E.map (T.ι n i)
  rel _ _ _ := trivial
  existsUnique a _ := hT _ _ a

/-- The Čech complexes of `F` and of `E ⋙ F`. -/
noncomputable def mapFunctorIso (F : 𝒞 ⥤ AddCommGrpCat.{t}) : CechNerve.complex T (E ⋙ F) ≅ CechNerve.complex (T.mapFunctor E hT) F :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).mapIso (Functor.isoWhiskerRight (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {m n} θ ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (T.mapFunctor E hT).hom_ext (fun _ _ ↦ trivial) fun i ↦ ?_
    refine Eq.trans ?_ ((T.mapFunctor E hT).ι_map _ i).symm
    exact (E.map_comp _ _).symm.trans (congrArg E.map (T.ι_map _ i)) :
      CechNerve.cosimplicial T ⋙ E ≅ CechNerve.cosimplicial (T.mapFunctor E hT)) F)

/-- **The Čech complexes of `F` and of `E ⋙ F`** have the same cohomology. -/
noncomputable def mapFunctorHomologyEquiv (F : 𝒞 ⥤ AddCommGrpCat.{t}) (n : ℕ) :
    (CechNerve.complex T (E ⋙ F)).homology n ≃+ (CechNerve.complex (T.mapFunctor E hT) F).homology n :=
  (HomologicalComplex.homologyMapIso (T.mapFunctorIso E hT F) n).addCommGroupIsoToAddEquiv

/-- Equivalences preserve self-coproducts. -/
theorem existsUnique_of_isEquivalence [E.IsEquivalence] (n : ℕ) (Z : 𝒞) (a : Fin (n + 1) → (E.obj S ⟶ Z)) :
    ∃! b : E.obj (T.obj n) ⟶ Z, ∀ i, E.map (T.ι n i) ≫ b = a i := by
  let e := E.objObjPreimageIso Z
  obtain ⟨b, hb, hu⟩ := T.existsUnique (fun i ↦ E.preimage (a i ≫ e.inv)) fun _ _ ↦ trivial
  refine ⟨E.map b ≫ e.hom, fun i ↦ ?_, fun b' hb' ↦ ?_⟩
  · rw [← Category.assoc, ← E.map_comp, hb, E.map_preimage, Category.assoc, e.inv_hom_id, Category.comp_id]
  · rw [← Iso.comp_inv_eq, ← E.map_preimage (b' ≫ e.inv)]
    refine congrArg E.map (hu _ fun i ↦ E.map_injective ?_)
    rw [E.map_comp, E.map_preimage, E.map_preimage, ← Category.assoc, hb']

end MapFunctor

end CoproductNerve

/-- An initial object is a covering object. -/
theorem isCoveringObject_of_isInitial {X₀ : 𝒟} (h₀ : IsInitial X₀) : IsCoveringObject J X₀ := fun _ ↦
  ⟨⊤, J.top_mem _, fun Y _ _ ↦ ⟨h₀.to Y⟩⟩

namespace SectionsIso

variable {F : 𝒟 ⥤ AddCommGrpCat.{t}} {G : Sheaf J AddCommGrpCat.{max w v}} (M : SectionsIso F G)

section

variable {S : 𝒟} (T : CoproductNerve S) (hS : IsCoveringObject J S)
  (hG : ∀ a b, Subsingleton (Ext.{max w v} ((CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).obj (op (T.obj a))) G (b + 1)))

/-- **The cohomology in degree `0`** consists of the sections over `S` that have the same image under all maps; see
`CoproductNerve.d_zero_eq_zero_iff`. -/
noncomputable def cohomologyZeroEquiv : (CechNerve.d T F 0).ker ≃+ Sheaf.H.{max w v} G 0 :=
  AddEquiv.ofBijective (M.cohomologyClass T hS 0) ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦
    (T.homologyMk_zero_eq_zero_iff F x).mp ((M.cohomologyClass_eq_zero_iff T hS hG 0 x).mpr hx), M.cohomologyClass_surjective T hS hG 0⟩

end

section Initial

variable {X₀ : 𝒟} (h₀ : IsInitial X₀)
  (hG : ∀ b, Subsingleton (Ext.{max w v} ((CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).obj (op X₀)) G (b + 1)))

/-- **The cohomology in degree `0` of a site with an initial object** is the value there (`proofs.md`, 10.7 (a)). -/
noncomputable def initialEquiv : F.obj X₀ ≃+ Sheaf.H.{max w v} G 0 :=
  AddEquiv.trans (N := (CechNerve.d (CoproductNerve.ofIsInitial h₀) F 0).ker)
    { toFun := fun x ↦ ⟨x, (CoproductNerve.ofIsInitial_d h₀ F 0 x).trans (ite_eq_left Even.zero)⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
    (M.cohomologyZeroEquiv (CoproductNerve.ofIsInitial h₀) (isCoveringObject_of_isInitial h₀) fun _ ↦ hG)

include M h₀ hG in
/-- **A site with an initial object has no cohomology in positive degrees** (`proofs.md`, 10.7 (a)). -/
theorem subsingleton_H_of_isInitial (n : ℕ) : Subsingleton (Sheaf.H.{max w v} G (n + 1)) := by
  let T := CoproductNerve.ofIsInitial h₀
  let e := M.cohomologyEquiv T (isCoveringObject_of_isInitial h₀) (fun _ ↦ hG) (n + 1)
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := CechNerve.homologyMk_surjective T F (n + 1) y
  rw [(CechNerve.homologyMk_eq_zero_iff T F y).mpr (CoproductNerve.ofIsInitial_exact h₀ F n y.1 y.2), map_zero]

end Initial

section Limit

variable {S : 𝒟} (T : CoproductNerve S) (hS : IsCoveringObject J S)
  (hG : ∀ a b, Subsingleton (Ext.{max w v} ((CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).obj (op (T.obj a))) G (b + 1)))

/-- The isomorphism with the cohomology of the Čech complex is natural in the sheaf. -/
theorem cohomologyEquiv_naturality {F' : 𝒟 ⥤ AddCommGrpCat.{t}} {G' : Sheaf J AddCommGrpCat.{max w v}} (M' : SectionsIso F' G')
    (hG' : ∀ a b, Subsingleton (Ext.{max w v} ((CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).obj (op (T.obj a))) G' (b + 1)))
    (φ : F ⟶ F') (ψ : G ⟶ G') (h : ∀ X x, ψ.hom.app (op (op X)) (M.equiv X x) = M'.equiv X (φ.app X x)) {n : ℕ}
    (x : (CechNerve.complex T F).homology n) :
    Sheaf.H.map ψ n (M.cohomologyEquiv T hS hG n x) = M'.cohomologyEquiv T hS hG' n (CechNerve.homologyMap T φ n x) := by
  obtain ⟨x, rfl⟩ := CechNerve.homologyMk_surjective T F n x
  rw [M.cohomologyEquiv_homologyMk, CechNerve.homologyMap_homologyMk, M'.cohomologyEquiv_homologyMk]
  exact M.cohomologyClass_naturality T hS M' φ ψ h x

variable {F' : ℕ → 𝒟 ⥤ AddCommGrpCat.{t}} (L : SequentialLimit F F') {G' : ℕ → Sheaf J AddCommGrpCat.{max w v}} (M' : ∀ m, SectionsIso (F' m) (G' m))
  (hG' : ∀ m a b, Subsingleton (Ext.{max w v} ((CategoryTheory.uliftFreeYonedaSheafFunctor.{w} J).obj (op (T.obj a))) (G' m) (b + 1)))
  (ψ : ∀ m, G ⟶ G' m) (hψ : ∀ m X x, (ψ m).hom.app (op (op X)) (M.equiv X x) = (M' m).equiv X ((L.φ m).app X x))
  (τ : ∀ m, G' (m + 1) ⟶ G' m) (hτ : ∀ m X x, (τ m).hom.app (op (op X)) ((M' (m + 1)).equiv X x) = (M' m).equiv X ((L.t m).app X x))

include T hS hG M M' hG' hψ hτ

/-- **Compatible cohomology classes come from the limit.** -/
theorem exists_map_eq {n : ℕ} (y : ∀ m, Sheaf.H.{max w v} (G' m) n) (hy : ∀ m, Sheaf.H.map (τ m) n (y (m + 1)) = y m) :
    ∃ x : Sheaf.H.{max w v} G n, ∀ m, Sheaf.H.map (ψ m) n x = y m := by
  choose z hz using fun m ↦ ((M' m).cohomologyEquiv T hS (hG' m) n).surjective (y m)
  obtain ⟨x, hx⟩ := L.exists_homologyMap_eq T z fun m ↦ ((M' m).cohomologyEquiv T hS (hG' m) n).injective (by
    rw [← (M' (m + 1)).cohomologyEquiv_naturality T hS (hG' (m + 1)) (M' m) (hG' m) (L.t m) (τ m) (hτ m), hz, hz, hy])
  exact ⟨M.cohomologyEquiv T hS hG n x, fun m ↦ by rw [M.cohomologyEquiv_naturality T hS hG (M' m) (hG' m) (L.φ m) (ψ m) (hψ m), hx, hz]⟩

/-- **The kernel of `Hⁿ⁺¹(G) → lim Hⁿ⁺¹(G' m)`** is the cokernel of `1 - t` on `∏ Hⁿ(G' m)`, that is, `lim¹ Hⁿ(G' m)` (`proofs.md`, 10.7 (b)). -/
theorem exists_connecting (n : ℕ) : ∃ δ : (∀ m, Sheaf.H.{max w v} (G' m) n) →+ Sheaf.H.{max w v} G (n + 1),
    (∀ y, δ y = 0 ↔ ∃ z : ∀ m, Sheaf.H.{max w v} (G' m) n, ∀ m, z m - Sheaf.H.map (τ m) n (z (m + 1)) = y m) ∧
      ∀ x, (∃ y, δ y = x) ↔ ∀ m, Sheaf.H.map (ψ m) (n + 1) x = 0 := by
  obtain ⟨δ, h1, h2⟩ := L.exists_connecting T n
  let e := M.cohomologyEquiv T hS hG (n + 1)
  let e' (m : ℕ) := (M' m).cohomologyEquiv T hS (hG' m) n
  let E := AddEquiv.piCongrRight e'
  refine ⟨e.toAddMonoidHom.comp (δ.comp E.symm.toAddMonoidHom), fun y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := E.surjective y
    have h3 : e.toAddMonoidHom.comp (δ.comp E.symm.toAddMonoidHom) (E y) = e (δ y) := congrArg (fun z ↦ e (δ z)) (E.symm_apply_apply y)
    rw [h3, map_eq_zero_iff e e.injective, h1]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨E z, fun m ↦ ?_⟩
      change e' m (z m) - Sheaf.H.map (τ m) n (e' (m + 1) (z (m + 1))) = e' m (y m)
      rw [← hz, map_sub, (M' (m + 1)).cohomologyEquiv_naturality T hS (hG' (m + 1)) (M' m) (hG' m) (L.t m) (τ m) (hτ m)]
    · rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := E.surjective z
      refine ⟨z, fun m ↦ (e' m).injective ?_⟩
      refine Eq.trans ?_ (hz m)
      change _ = e' m (z m) - Sheaf.H.map (τ m) n (e' (m + 1) (z (m + 1)))
      rw [map_sub, (M' (m + 1)).cohomologyEquiv_naturality T hS (hG' (m + 1)) (M' m) (hG' m) (L.t m) (τ m) (hτ m)]
  · obtain ⟨x, rfl⟩ := e.surjective x
    have h3 (m : ℕ) : Sheaf.H.map (ψ m) (n + 1) (e x) = 0 ↔ CechNerve.homologyMap T (L.φ m) (n + 1) x = 0 := by
      rw [M.cohomologyEquiv_naturality T hS hG (M' m) (hG' m) (L.φ m) (ψ m) (hψ m)]
      exact map_eq_zero_iff _ ((M' m).cohomologyEquiv T hS (hG' m) (n + 1)).injective
    simp only [h3, ← h2]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨E.symm y, e.injective hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨E y, congrArg (fun z ↦ e (δ z)) (E.symm_apply_apply y)⟩

end Limit

end SectionsIso

end TauCeti
