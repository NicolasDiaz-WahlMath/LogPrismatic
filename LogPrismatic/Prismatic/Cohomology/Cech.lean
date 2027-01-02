/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Cohomology.Acyclic
public import LogPrismatic.Prismatic.CechObject
public import LogPrismatic.Sites.CechProperties

/-!
# Prismatic cohomology and Čech complexes

Let `U : 𝒞 ⥤ BoundedPrismCat p`, with the flat topology on `𝒞ᵒᵖ`, and let `S` be a Čech object. The cohomology of a sheaf that is acyclic for
covers, such as a crystal in vector bundles, is the cohomology of the complex `F S → F (S ⊔ S) → F (S ⊔ S ⊔ S) → …`. This is `proofs.md`, 10.6
and 10.7, for every category `𝒞`. If `𝒞` is the category of bounded prisms over `R`, the left-hand side is prismatic cohomology, and if it
consists of log prisms, it is log prismatic cohomology.

## Main definitions

* `IsCechObject.coproductNerve`: the self-coproducts of a Čech object.

## Main results

* `IsCechObject.isCoveringObject`: a Čech object is a covering object of the site.
* `IsCechObject.cohomologyEquiv`: **the Čech theorem**.
* `IsCechObject.cohomologyEquiv_naturality`: it is natural in the sheaf.
* `IsCechObject.cohomologyEquivOfFunctor`, `IsCechObject.cohomologyEquivOfIsEquivalence`: two sites with the same Čech complex.
* `IsCoverAcyclic.initialEquiv`, `IsCoverAcyclic.subsingleton_H_of_isInitial`: categories with an initial object.
* `IsCechObject.exists_map_eq`, `IsCechObject.exists_connecting`: the cohomology of a limit.

## Tau Ceti

Roadmap PrismaticCohomology, §1.8, and Part IV, §8.20.
-/

@[expose] public section

open CategoryTheory Limits Opposite Abelian

namespace TauCeti

universe u v v'

open BoundedPrismCat

variable {p : ℕ} [Fact p.Prime] {𝒞 : Type (u + 1)} [Category.{v} 𝒞] {U : 𝒞 ⥤ BoundedPrismCat.{u} p}

namespace IsCechObject

variable {S : 𝒞} (hS : IsCechObject U S)

/-- The self-coproducts of a Čech object. -/
noncomputable def coproductNerve : CoproductNerve S where
  obj n := (hS.exists_selfCoproduct n).choose
  ι n := (hS.exists_selfCoproduct n).choose_spec.choose
  rel _ _ _ := trivial
  existsUnique {n Z} a _ := (hS.exists_selfCoproduct n).choose_spec.choose_spec.2 Z a

/-- The maps to the self-coproducts are covers. -/
theorem prismCover_ι (n : ℕ) (i : Fin (n + 1)) : prismCover U (hS.coproductNerve.ι n i) :=
  (hS.exists_selfCoproduct n).choose_spec.choose_spec.1 i

variable [HasFlatPushouts U] [HasFiniteProducts 𝒞] [PreservesFiniteProducts U] [HasEpiProjections U]
  (hU : ∀ Y : 𝒞, ∃ (C : 𝒞) (f : Y ⟶ C), prismCover U f ∧ (U.obj C).prism.IsOrientable)

include hS hU in
/-- **A Čech object is a covering object** of the site. -/
theorem isCoveringObject : IsCoveringObject (flatTopology U) S :=
  .of_exists fun X ↦ let ⟨C, f, hf, ⟨g⟩⟩ := hS.exists_isCover_hom hU X; ⟨C, f, (isCoverTopology_prismCover U).generate_mem hf, ⟨g⟩⟩

variable (T : CoproductNerve S) {F : 𝒞 ⥤ AddCommGrpCat.{u}} (hF : IsCoverAcyclic U F)

/-- **Čech theorem** (`proofs.md`, 10.6): the cohomology of the site is that of the complex `F S → F (S ⊔ S) → …`, for every choice `T` of the
self-coproducts of the Čech object `S`. -/
noncomputable def cohomologyEquiv (n : ℕ) : (CechNerve.complex T F).homology n ≃+ Sheaf.H.{max (u + 1) v} hF.toSheaf n :=
  hF.sectionsIso.cohomologyEquiv T (hS.isCoveringObject hU) (fun a b ↦ hF.subsingleton_ext_toSheaf (T.obj a) b) n

/-- The cohomology in degree `0` consists of the elements of `F S` with the same image under all maps; see `CoproductNerve.d_zero_eq_zero_iff`. -/
noncomputable def cohomologyZeroEquiv : (CechNerve.d T F 0).ker ≃+ Sheaf.H.{max (u + 1) v} hF.toSheaf 0 :=
  hF.sectionsIso.cohomologyZeroEquiv T (hS.isCoveringObject hU) fun a b ↦ hF.subsingleton_ext_toSheaf (T.obj a) b

/-- **The Čech theorem is natural in the sheaf** (`proofs.md`, 10.7 (c)). For the Frobenius of the structure sheaf this says that it acts on
the complex term by term. -/
theorem cohomologyEquiv_naturality {F' : 𝒞 ⥤ AddCommGrpCat.{u}} (hF' : IsCoverAcyclic U F') (φ : F ⟶ F') {n : ℕ}
    (x : (CechNerve.complex T F).homology n) : Sheaf.H.map (hF.toSheafMap hF' φ) n (hS.cohomologyEquiv hU T hF n x) =
      hS.cohomologyEquiv hU T hF' n (CechNerve.homologyMap T φ n x) :=
  hF.sectionsIso.cohomologyEquiv_naturality T (hS.isCoveringObject hU) _ hF'.sectionsIso _ φ _ (fun _ _ ↦ rfl) x

section Limit

variable {G : ℕ → 𝒞 ⥤ AddCommGrpCat.{u}} (hG : ∀ m, IsCoverAcyclic U (G m)) (L : SequentialLimit F G)
include hS hU

/-- **Compatible cohomology classes come from the limit** (`proofs.md`, 10.7 (b)). -/
theorem exists_map_eq {n : ℕ} (y : ∀ m, Sheaf.H.{max (u + 1) v} (hG m).toSheaf n)
    (hy : ∀ m, Sheaf.H.map ((hG (m + 1)).toSheafMap (hG m) (L.t m)) n (y (m + 1)) = y m) :
    ∃ x : Sheaf.H.{max (u + 1) v} hF.toSheaf n, ∀ m, Sheaf.H.map (hF.toSheafMap (hG m) (L.φ m)) n x = y m :=
  hF.sectionsIso.exists_map_eq hS.coproductNerve (hS.isCoveringObject hU) (fun _ b ↦ hF.subsingleton_ext_toSheaf _ b) L
    (fun m ↦ (hG m).sectionsIso) (fun m _ b ↦ (hG m).subsingleton_ext_toSheaf _ b) (fun m ↦ hF.toSheafMap (hG m) (L.φ m)) (fun _ _ _ ↦ rfl)
    (fun m ↦ (hG (m + 1)).toSheafMap (hG m) (L.t m)) (fun _ _ _ ↦ rfl) y hy

/-- **The kernel of `Hⁿ⁺¹(F) → lim Hⁿ⁺¹(G m)`** is the cokernel of `1 - t` on `∏ Hⁿ(G m)`, that is, `lim¹ Hⁿ(G m)` (`proofs.md`, 10.7 (b)). -/
theorem exists_connecting (n : ℕ) : ∃ δ : (∀ m, Sheaf.H.{max (u + 1) v} (hG m).toSheaf n) →+ Sheaf.H.{max (u + 1) v} hF.toSheaf (n + 1),
    (∀ y, δ y = 0 ↔ ∃ z : ∀ m, Sheaf.H.{max (u + 1) v} (hG m).toSheaf n,
      ∀ m, z m - Sheaf.H.map ((hG (m + 1)).toSheafMap (hG m) (L.t m)) n (z (m + 1)) = y m) ∧
      ∀ x, (∃ y, δ y = x) ↔ ∀ m, Sheaf.H.map (hF.toSheafMap (hG m) (L.φ m)) (n + 1) x = 0 :=
  hF.sectionsIso.exists_connecting hS.coproductNerve (hS.isCoveringObject hU) (fun _ b ↦ hF.subsingleton_ext_toSheaf _ b) L
    (fun m ↦ (hG m).sectionsIso) (fun m _ b ↦ (hG m).subsingleton_ext_toSheaf _ b) (fun m ↦ hF.toSheafMap (hG m) (L.φ m)) (fun _ _ _ ↦ rfl)
    (fun m ↦ (hG (m + 1)).toSheafMap (hG m) (L.t m)) (fun _ _ _ ↦ rfl) n

end Limit

section Functor

variable {𝒟 : Type (u + 1)} [Category.{v'} 𝒟] (E : 𝒟 ⥤ 𝒞) {V : 𝒟 ⥤ BoundedPrismCat.{u} p} [HasFlatPushouts V] [HasFiniteProducts 𝒟]
  [PreservesFiniteProducts V] [HasEpiProjections V] (hV : ∀ Y : 𝒟, ∃ (C : 𝒟) (f : Y ⟶ C), prismCover V f ∧ (V.obj C).prism.IsOrientable)
  {S' : 𝒟} (hS' : IsCechObject V S') (hES : IsCechObject U (E.obj S')) (hEF : IsCoverAcyclic V (E ⋙ F))

/-- **Two sites with the same Čech complex** have the same cohomology (`proofs.md`, 10.6 (d)). -/
noncomputable def cohomologyEquivOfFunctor (T : CoproductNerve S')
    (hT : ∀ (n : ℕ) (Z : 𝒞) (a : Fin (n + 1) → (E.obj S' ⟶ Z)), ∃! b : E.obj (T.obj n) ⟶ Z, ∀ i, E.map (T.ι n i) ≫ b = a i) (n : ℕ) :
    Sheaf.H.{max (u + 1) v'} hEF.toSheaf n ≃+ Sheaf.H.{max (u + 1) v} hF.toSheaf n :=
  (hS'.cohomologyEquiv hV T hEF n).symm.trans ((T.mapFunctorHomologyEquiv E hT F n).trans (hES.cohomologyEquiv hU (T.mapFunctor E hT) hF n))

/-- **Equivalent sites have the same cohomology**, if there is a Čech object. This applies to two charts of the same log structure. -/
noncomputable def cohomologyEquivOfIsEquivalence [E.IsEquivalence] (n : ℕ) :
    Sheaf.H.{max (u + 1) v'} hEF.toSheaf n ≃+ Sheaf.H.{max (u + 1) v} hF.toSheaf n :=
  cohomologyEquivOfFunctor hU hF E hV hS' hES hEF hS'.coproductNerve (hS'.coproductNerve.existsUnique_of_isEquivalence E) n

end Functor

end IsCechObject

namespace IsCoverAcyclic

variable [HasFlatPushouts U] [HasFiniteProducts 𝒞] [PreservesFiniteProducts U] [HasEpiProjections U] {F : 𝒞 ⥤ AddCommGrpCat.{u}}
  (hF : IsCoverAcyclic U F) {X₀ : 𝒞} (h₀ : IsInitial X₀)

/-- **The cohomology in degree `0` of a site with an initial object** is the value there (`proofs.md`, 10.7 (a)). -/
noncomputable def initialEquiv : F.obj X₀ ≃+ Sheaf.H.{max (u + 1) v} hF.toSheaf 0 :=
  hF.sectionsIso.initialEquiv h₀ (hF.subsingleton_ext_toSheaf X₀)

include h₀ in
/-- **A site with an initial object has no cohomology in positive degrees** (`proofs.md`, 10.7 (a)). -/
theorem subsingleton_H_of_isInitial (n : ℕ) : Subsingleton (Sheaf.H.{max (u + 1) v} hF.toSheaf (n + 1)) :=
  hF.sectionsIso.subsingleton_H_of_isInitial h₀ (hF.subsingleton_ext_toSheaf X₀) n

end IsCoverAcyclic

end TauCeti
