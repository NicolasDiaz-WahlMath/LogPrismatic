/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
public import Mathlib.RingTheory.PicardGroup
import TauCeti.Algebra.Homology.Linear

/-!
# A criterion for the vanishing of `Tor`

Let `K` be an ideal of `A` and `Q` a module whose identity is a finite sum of maps `b • ψ` with `b ∈ K` and `ψ : Q → Q`. If
`K` kills `N`, then `Tor_n(Q, N) = 0` for all `n`. This is step 1 in the proof of `proofs.md`, 5.1.

## Main results

* `TauCeti.isZero_Tor_of_one_mem_smul`: the criterion.
* `TauCeti.one_mem_smul_of_bijective`: it applies if multiplication by an element of `K` is bijective on `Q`.
* `TauCeti.one_mem_smul_of_invertible`: it applies if `K` is invertible, `K Q = Q` and no nonzero element of `Q` is killed by
  `K`.

## Tau Ceti

Roadmap DerivedModuleAlgebra, §1.11, which plans the general theorem. When it is available, this file is no longer needed.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped TensorProduct

namespace TauCeti

variable {A : Type u} [CommRing A] {K : Ideal A} {Q : Type u} [AddCommGroup Q] [Module A Q]

private theorem Tor_map_smul_app {N : ModuleCat.{u} A} {b : A} (hb : ∀ x : N, b • x = 0) (ψ : Q →ₗ[A] Q) (n : ℕ) :
    ((Tor (ModuleCat.{u} A) n).map (ModuleCat.ofHom (b • ψ))).app N = 0 := by
  let P := projectiveResolution N
  let F := (tensoringLeft (ModuleCat.{u} A)).obj (ModuleCat.of A Q)
  have h0 : b • 𝟙 N = 0 := by ext x; exact hb x
  have h1 : (F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map (b • 𝟙 P.complex) = 0 := by
    have h := P.isoLeftDerivedObj_inv_naturality (b • 𝟙 N) P (b • 𝟙 P.complex) (by simp) F n
    have h' := P.isoLeftDerivedObj_inv_naturality (b • 𝟙 N) P 0 (by simp [h0]) F n
    have h3 := (cancel_mono (P.isoLeftDerivedObj F n).inv).mp (h.symm.trans h')
    rw [h3, Functor.comp_map, Functor.map_zero, Functor.map_zero]
  have h2 : (NatTrans.mapHomologicalComplex ((tensoringLeft _).map (ModuleCat.ofHom (b • ψ))) (ComplexShape.down ℕ)).app
      P.complex = (F.mapHomologicalComplex _).map (b • 𝟙 P.complex) ≫
        (NatTrans.mapHomologicalComplex ((tensoringLeft _).map (ModuleCat.ofHom ψ)) _).app P.complex := by
    ext i : 2
    refine TensorProduct.ext' fun q x ↦ ?_
    change (b • ψ q) ⊗ₜ[A] x = ψ q ⊗ₜ[A] (b • x)
    rw [TensorProduct.smul_tmul]
  rw [Tor_map, ProjectiveResolution.leftDerived_app_eq _ P, h2, Functor.map_comp]
  erw [h1]
  simp only [zero_comp, comp_zero]
  rfl

private theorem Tor_map_add_app (N : ModuleCat.{u} A) (ψ χ : Q →ₗ[A] Q) (n : ℕ) :
    ((Tor (ModuleCat.{u} A) n).map (ModuleCat.ofHom (ψ + χ))).app N =
      ((Tor (ModuleCat.{u} A) n).map (ModuleCat.ofHom ψ)).app N +
        ((Tor (ModuleCat.{u} A) n).map (ModuleCat.ofHom χ)).app N := by
  let P := projectiveResolution N
  have h : (NatTrans.mapHomologicalComplex ((tensoringLeft _).map (ModuleCat.ofHom (ψ + χ))) (ComplexShape.down ℕ)).app
      P.complex = (NatTrans.mapHomologicalComplex ((tensoringLeft _).map (ModuleCat.ofHom ψ)) _).app P.complex +
        (NatTrans.mapHomologicalComplex ((tensoringLeft _).map (ModuleCat.ofHom χ)) _).app P.complex := by
    ext i : 2
    exact TensorProduct.ext' fun q x ↦ TensorProduct.add_tmul _ _ _
  simp only [Tor_map, ProjectiveResolution.leftDerived_app_eq _ P, h, Functor.map_add, Preadditive.comp_add,
    Preadditive.add_comp]
  rfl

/-- **A criterion for the vanishing of `Tor`.** If the identity of `Q` is a finite sum of maps `b • ψ` with `b ∈ K`, and
`K` kills `N`, then `Tor_n(Q, N) = 0` for all `n`. -/
theorem isZero_Tor_of_one_mem_smul (h : (1 : Module.End A Q) ∈ K • (⊤ : Submodule A (Module.End A Q)))
    {N : ModuleCat.{u} A} (hN : Module.IsTorsionBySet A N K) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj (ModuleCat.of A Q)).obj N) := by
  have h1 : ∀ e ∈ K • (⊤ : Submodule A (Module.End A Q)),
      ((Tor (ModuleCat.{u} A) n).map (ModuleCat.ofHom e)).app N = 0 := fun e he ↦ by
    induction he using Submodule.smul_induction_on' with
    | smul b hb ψ _ => exact Tor_map_smul_app (fun x ↦ @hN x ⟨b, hb⟩) ψ n
    | add ψ _ χ _ hψ hχ => rw [Tor_map_add_app, hψ, hχ, add_zero]
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  rw [← h1 1 h]
  exact (congrArg (fun α ↦ α.app N) ((Tor (ModuleCat.{u} A) n).map_id (ModuleCat.of A Q))).symm

/-- The criterion applies if multiplication by some `x ∈ K` is bijective on `Q`. -/
theorem one_mem_smul_of_bijective {x : A} (hx : x ∈ K) (h : Function.Bijective fun q : Q ↦ x • q) :
    (1 : Module.End A Q) ∈ K • (⊤ : Submodule A (Module.End A Q)) := by
  let e := LinearEquiv.ofBijective (x • LinearMap.id : Q →ₗ[A] Q) h
  have h1 : (1 : Module.End A Q) = x • (e.symm : Q →ₗ[A] Q) :=
    LinearMap.ext fun q ↦ (e.apply_symm_apply q).symm
  rw [h1]
  exact Submodule.smul_mem_smul hx trivial

/-- The criterion applies if `K` is invertible, `K Q = Q` and no nonzero element of `Q` is killed by `K`. -/
theorem one_mem_smul_of_invertible [Module.Invertible A K] (h1 : K • (⊤ : Submodule A Q) = ⊤)
    (h2 : ∀ q : Q, (∀ a ∈ K, a • q = 0) → q = 0) :
    (1 : Module.End A Q) ∈ K • (⊤ : Submodule A (Module.End A Q)) := by
  have huniq {r s : Q} (h : ∀ b ∈ K, b • r = b • s) : r = s :=
    sub_eq_zero.mp (h2 _ fun b hb ↦ by rw [smul_sub, h b hb, sub_self])
  -- For `φ : K → A` and `q ∈ Q` there is exactly one `r` with `b r = φ(b) q` for all `b ∈ K`.
  have hex (φ : Module.Dual A K) (q : Q) : ∃ r : Q, ∀ b : K, (b : A) • r = φ b • q := by
    have hq : q ∈ K • (⊤ : Submodule A Q) := by rw [h1]; trivial
    induction hq using Submodule.smul_induction_on' with
    | smul a ha q _ =>
      refine ⟨φ ⟨a, ha⟩ • q, fun b ↦ ?_⟩
      have h3 : (b : A) • (⟨a, ha⟩ : K) = a • b := Subtype.ext (mul_comm _ _)
      rw [smul_smul, smul_smul, ← smul_eq_mul, ← map_smul, h3, map_smul, smul_eq_mul, mul_comm]
    | add q _ q' _ hq hq' =>
      obtain ⟨r, hr⟩ := hq
      obtain ⟨r', hr'⟩ := hq'
      exact ⟨r + r', fun b ↦ by rw [smul_add, hr, hr', smul_add]⟩
  choose ψ hψ using hex
  let Ψ (φ : Module.Dual A K) : Q →ₗ[A] Q :=
    { toFun := ψ φ
      map_add' q q' := huniq fun b hb ↦ by
        rw [smul_add, hψ φ _ ⟨b, hb⟩, hψ φ _ ⟨b, hb⟩, hψ φ _ ⟨b, hb⟩, smul_add]
      map_smul' a q := huniq fun b hb ↦ by
        rw [RingHom.id_apply, smul_comm b a, hψ φ _ ⟨b, hb⟩, hψ φ _ ⟨b, hb⟩, smul_comm] }
  have h3 (s : Module.Dual A K ⊗[A] K) :
      contractLeft A K s • (1 : Module.End A Q) ∈ K • (⊤ : Submodule A (Module.End A Q)) := by
    induction s with
    | tmul φ b =>
      have h4 : contractLeft A K (φ ⊗ₜ b) • (1 : Module.End A Q) = (b : A) • Ψ φ :=
        LinearMap.ext fun q ↦ (hψ φ q b).symm
      rw [h4]
      exact Submodule.smul_mem_smul b.2 trivial
    | add s t hs ht => rw [map_add, add_smul]; exact add_mem hs ht
  obtain ⟨s, hs⟩ := (Module.Invertible.bijective (R := A) (M := K)).2 1
  simpa [hs] using h3 s

end TauCeti
