/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.DeltaRing.EtaleLift
public import Mathlib.RingTheory.RingHom.Etale
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Etale.Deformation.Completion

/-!
# `δ`-structures on complete algebras with étale reductions

Let `A → D` be a ring map with ideals `J ⊆ A` and `K ⊆ D` such that `J D ⊆ K` and `A / J ^ n → D / K ^ n` is étale for all `n`. We
call it adically étale here. Maps from `D` to a ring `T` that is complete for an ideal `L` are determined by their reductions `D → T / L`
and by their restrictions to `A`. If `D` is `K`-adically complete, `p ∈ K` and `A` is a `δ`-ring, then `D` has a `δ`-structure such that
`A → D` is a `δ`-map, and maps out of `D` are `δ`-maps if their restrictions to `A` are (`proofs.md`, 8.1).

## Main definitions

* `IsAdicallyEtale f J K`: the condition.

## Main results

* `IsAdicallyEtale.exists_lift`, `IsAdicallyEtale.hom_ext`: maps out of `D`.
* `IsAdicallyEtale.isDeltaMap`: compatibility with `δ`.
* `IsAdicallyEtale.exists_deltaRing`: the `δ`-structure on `D`.
* `exists_isAdicallyEtale`: complete lifts of étale `A / J`-algebras.

## Tau Ceti

[PrismaticCohomologyPartI], §0.28. Tau Ceti has completions of étale lifts and the maps out of them (`EtaleDeformation`), but not their
`δ`-structures.
-/

public section

open TauCeti.DeltaRing TruncatedWittVector

namespace TauCeti

/-- A ring map `f : A → D` with `J D ⊆ K` such that `A / J ^ n → D / K ^ n` is étale for all `n`. -/
@[expose] def IsAdicallyEtale {A D : Type*} [CommRing A] [CommRing D] (f : A →+* D) (J : Ideal A) (K : Ideal D) : Prop :=
  J ≤ K.comap f ∧ ∀ (n : ℕ) (h : J ^ n ≤ (K ^ n).comap f), (Ideal.quotientMap (K ^ n) f h).Etale

/-- The ring `T` is complete for the filtration by the ideals `N n`, which defines the topology of the kernel of `π : T → Q`. -/
structure IsCompleteKernelFiltration {T Q : Type*} [CommRing T] [CommRing Q] (π : T →+* Q) (N : ℕ → Ideal T) : Prop where
  surjective : Function.Surjective π
  antitone : Antitone N
  le_ker (n : ℕ) : N n ≤ RingHom.ker π
  exists_pow_le (n : ℕ) : ∃ m, RingHom.ker π ^ m ≤ N n
  eq_zero (x : T) : (∀ n, x ∈ N n) → x = 0
  exists_limit (s : ℕ → T) : (∀ n, s (n + 1) - s n ∈ N n) → ∃ x, ∀ n, x - s n ∈ N n

namespace IsAdicallyEtale

section Lift

variable {A D : Type*} [CommRing A] [CommRing D] {f : A →+* D} {J : Ideal A} {K : Ideal D} (hf : IsAdicallyEtale f J K)
include hf

theorem pow_le_comap (n : ℕ) : J ^ n ≤ (K ^ n).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hf.1) n

section Nilpotent

variable {W Q : Type*} [CommRing W] [CommRing Q] {π : W →+* Q} {m : ℕ}

/-- Two lifts along a surjection with nilpotent kernel are equal. -/
theorem hom_ext_of_pow_eq_bot (hm : RingHom.ker π ^ m = ⊥) {g g' : D →+* W} (h : g.comp f = g'.comp f)
    (h' : π.comp g = π.comp g') (hK : ∀ x ∈ K, π (g x) = 0) : g = g' := by
  have hg {k : D →+* W} (hk : ∀ x ∈ K, π (k x) = 0) : ∀ x ∈ K ^ m, k x = 0 := fun x hx ↦ by
    have h1 : K ^ m ≤ (RingHom.ker π ^ m).comap k :=
      (Ideal.pow_right_mono (show K ≤ (RingHom.ker π).comap k from hk) m).trans (Ideal.le_comap_pow _ _)
    simpa [hm] using h1 hx
  have hg₁ := hg hK
  have hg₂ := hg fun x hx ↦ (RingHom.congr_fun h' x).symm.trans (hK x hx)
  have hE := hf.2 m (hf.pow_le_comap m)
  have hφ : ∀ a ∈ J ^ m, g (f a) = 0 := fun a ha ↦ hg₁ _ (hf.pow_le_comap m ha)
  let := (Ideal.quotientMap (K ^ m) f (hf.pow_le_comap m)).toAlgebra
  have : Algebra.Etale (A ⧸ J ^ m) (D ⧸ K ^ m) := hE
  let := (Ideal.Quotient.lift (J ^ m) (g.comp f) hφ).toAlgebra
  let k₁ : D ⧸ K ^ m →ₐ[A ⧸ J ^ m] W := { Ideal.Quotient.lift (K ^ m) g hg₁ with
    commutes' := fun a ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a; rfl }
  let k₂ : D ⧸ K ^ m →ₐ[A ⧸ J ^ m] W := { Ideal.Quotient.lift (K ^ m) g' hg₂ with
    commutes' := fun a ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a; exact (RingHom.congr_fun h a).symm }
  have h1 : k₁ = k₂ := Algebra.FormallyUnramified.ext' π ⟨m, hm⟩ _ _ fun x ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x; exact RingHom.congr_fun h' x
  exact RingHom.ext fun x ↦ DFunLike.congr_fun h1 (Ideal.Quotient.mk _ x)

/-- Lifts along a surjection with nilpotent kernel exist. -/
theorem exists_lift_of_pow_eq_bot (hm : RingHom.ker π ^ m = ⊥) (hπ : Function.Surjective π) (φ : A →+* W) (g₀ : D →+* Q)
    (h : g₀.comp f = π.comp φ) (hK : ∀ x ∈ K, g₀ x = 0) : ∃ g : D →+* W, g.comp f = φ ∧ π.comp g = g₀ := by
  replace hm : RingHom.ker π ^ (m + 1) = ⊥ := by rw [pow_succ, hm, Ideal.bot_mul]
  have hφ : ∀ a ∈ J ^ (m + 1), φ a = 0 := fun a ha ↦ by
    have h1 : J ≤ (RingHom.ker π).comap φ := fun a ha ↦ (RingHom.congr_fun h a).symm.trans (hK _ (hf.1 ha))
    have h2 := (Ideal.pow_right_mono h1 (m + 1)).trans (Ideal.le_comap_pow _ _) ha
    simpa [hm] using h2
  have hg₀ : ∀ x ∈ K ^ (m + 1), g₀ x = 0 := fun x hx ↦ hK x (Ideal.pow_le_self (by simp) hx)
  let := (Ideal.quotientMap (K ^ (m + 1)) f (hf.pow_le_comap (m + 1))).toAlgebra
  have : Algebra.Etale (A ⧸ J ^ (m + 1)) (D ⧸ K ^ (m + 1)) := hf.2 (m + 1) (hf.pow_le_comap (m + 1))
  let := (Ideal.Quotient.lift (J ^ (m + 1)) φ hφ).toAlgebra
  let := (π.comp (Ideal.Quotient.lift (J ^ (m + 1)) φ hφ)).toAlgebra
  let π' : W →ₐ[A ⧸ J ^ (m + 1)] Q := { π with commutes' := fun _ ↦ rfl }
  let k : D ⧸ K ^ (m + 1) →ₐ[A ⧸ J ^ (m + 1)] Q := { Ideal.Quotient.lift (K ^ (m + 1)) g₀ hg₀ with
    commutes' := fun a ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a; exact RingHom.congr_fun h a }
  let l := Algebra.FormallySmooth.liftOfSurjective k π' hπ ⟨m + 1, hm⟩
  refine ⟨l.toRingHom.comp (Ideal.Quotient.mk _), RingHom.ext fun a ↦ l.commutes (Ideal.Quotient.mk _ a), RingHom.ext fun x ↦
    Algebra.FormallySmooth.liftOfSurjective_apply k π' hπ ⟨m + 1, hm⟩ (Ideal.Quotient.mk _ x)⟩

end Nilpotent

variable {T Q : Type*} [CommRing T] [CommRing Q] {π : T →+* Q} {N : ℕ → Ideal T} (H : IsCompleteKernelFiltration π N)
include H

/-- Two lifts to a complete ring are equal. -/
theorem hom_ext {g g' : D →+* T}
    (h : g.comp f = g'.comp f) (h' : π.comp g = π.comp g') (hK : ∀ x ∈ K, π (g x) = 0) : g = g' := by
  refine RingHom.ext fun x ↦ sub_eq_zero.mp (H.eq_zero _ fun n ↦ ?_)
  obtain ⟨m, hm⟩ := H.exists_pow_le n
  have h1 := hf.hom_ext_of_pow_eq_bot (π := Ideal.Quotient.lift (N n) π (H.le_ker n)) (m := m)
    (g := (Ideal.Quotient.mk (N n)).comp g) (g' := (Ideal.Quotient.mk (N n)).comp g') ?_
    (by rw [RingHom.comp_assoc, h, RingHom.comp_assoc]) (RingHom.ext fun x ↦ RingHom.congr_fun h' x) hK
  · exact Ideal.Quotient.eq.mp (RingHom.congr_fun h1 x)
  · rw [Ideal.ker_quotient_lift, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hm

/-- Lifts to a complete ring exist. -/
theorem exists_lift (φ : A →+* T) (g₀ : D →+* Q) (h : g₀.comp f = π.comp φ) (hK : ∀ x ∈ K, g₀ x = 0) :
    ∃ g : D →+* T, g.comp f = φ ∧ π.comp g = g₀ := by
  let ρ (n : ℕ) : T ⧸ N n →+* Q := Ideal.Quotient.lift (N n) π (H.le_ker n)
  have hρ (n : ℕ) : ∃ m, RingHom.ker (ρ n) ^ m = ⊥ := by
    obtain ⟨m, hm⟩ := H.exists_pow_le n
    refine ⟨m, ?_⟩
    rw [Ideal.ker_quotient_lift, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hm
  have h1 (n : ℕ) : ∃ g : D →+* T ⧸ N n, g.comp f = (Ideal.Quotient.mk (N n)).comp φ ∧ (ρ n).comp g = g₀ := by
    obtain ⟨m, hm⟩ := hρ n
    exact hf.exists_lift_of_pow_eq_bot hm (Ideal.Quotient.lift_surjective_of_surjective _ _ H.surjective) _ _
      (h.trans (RingHom.ext fun _ ↦ rfl)) hK
  choose g hgf hgπ using h1
  have hcomp (n : ℕ) : (Ideal.Quotient.factor (H.antitone n.le_succ)).comp (g (n + 1)) = g n := by
    obtain ⟨m, hm⟩ := hρ n
    have e : (ρ n).comp ((Ideal.Quotient.factor (H.antitone n.le_succ)).comp (g (n + 1))) = g₀ := by
      rw [← hgπ (n + 1), ← RingHom.comp_assoc]
      congr 1
      exact Ideal.Quotient.ringHom_ext rfl
    refine hf.hom_ext_of_pow_eq_bot hm ?_ (e.trans (hgπ n).symm) fun x hx ↦ (RingHom.congr_fun e x).trans (hK x hx)
    rw [RingHom.comp_assoc, hgf, hgf, ← RingHom.comp_assoc]
    rfl
  have h2 (x : D) : ∃ t, ∀ n, Ideal.Quotient.mk (N n) t = g n x := by
    choose s hs using fun n ↦ Ideal.Quotient.mk_surjective (g n x)
    obtain ⟨t, ht⟩ := H.exists_limit s fun n ↦ by
      refine Ideal.Quotient.eq.mp ?_
      rw [hs, ← hcomp n, RingHom.comp_apply, ← hs (n + 1)]
      rfl
    exact ⟨t, fun n ↦ (Ideal.Quotient.eq.mpr (ht n)).trans (hs n)⟩
  choose l hl using h2
  have hl' {x y : T} (h : ∀ n, Ideal.Quotient.mk (N n) x = Ideal.Quotient.mk (N n) y) : x = y :=
    sub_eq_zero.mp (H.eq_zero _ fun n ↦ Ideal.Quotient.eq.mp (h n))
  let l' : D →+* T :=
    { toFun := l
      map_one' := hl' fun n ↦ by rw [hl, map_one, map_one]
      map_mul' := fun x y ↦ hl' fun n ↦ by rw [map_mul, hl, hl, hl, map_mul]
      map_zero' := hl' fun n ↦ by rw [hl, map_zero, map_zero]
      map_add' := fun x y ↦ hl' fun n ↦ by rw [map_add, hl, hl, hl, map_add] }
  refine ⟨l', RingHom.ext fun a ↦ hl' fun n ↦ (hl _ n).trans (RingHom.congr_fun (hgf n) a), RingHom.ext fun x ↦ ?_⟩
  rw [← hgπ 0]
  exact congrArg (ρ 0) (hl x 0)

end Lift

end IsAdicallyEtale

/-! ### Complete rings and their Witt vectors of length two -/

section Complete

variable {T : Type*} [CommRing T] {L : Ideal T} [IsAdicComplete L T]

/-- A ring that is complete for an ideal `L` is complete for the filtration by the powers of `L`. -/
theorem isCompleteKernelFiltration_pow : IsCompleteKernelFiltration (Ideal.Quotient.mk L) fun n ↦ L ^ (n + 1) where
  surjective := Ideal.Quotient.mk_surjective
  antitone _ _ h := Ideal.pow_le_pow_right (by omega)
  le_ker n := (Ideal.pow_le_self n.succ_ne_zero).trans (Ideal.mk_ker (I := L)).ge
  exists_pow_le n := ⟨n + 1, by rw [Ideal.mk_ker]⟩
  eq_zero x hx := IsHausdorff.haus (I := L) inferInstance x fun n ↦ by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]; exact Ideal.pow_le_pow_right n.le_succ (hx n)
  exists_limit s hs := by
    obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := L) (M := T) (fun n ↦ s n) (AdicCompletion.isAdicCauchy_iff L T _ |>.mpr fun n ↦ by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub]
      exact neg_mem (Ideal.pow_le_pow_right n.le_succ (hs n)))
    refine ⟨x, fun n ↦ ?_⟩
    have h1 := SModEq.sub_mem.mp (hx (n + 1))
    rw [smul_eq_mul, Ideal.mul_top] at h1
    have h2 : x - s n = (s (n + 1) - s n) - (s (n + 1) - x) := by ring
    rw [h2]
    exact sub_mem (hs n) h1

variable {p : ℕ} [Fact p.Prime]

/-- Two Witt vectors have the same image modulo an ideal if and only if this holds for their coordinates. -/
theorem sub_mem_ker_map_iff {I : Ideal T} {x y : TruncatedWittVector p 2 T} :
    x - y ∈ RingHom.ker (map (p := p) 2 (Ideal.Quotient.mk I)) ↔ ∀ i, x.coeff i - y.coeff i ∈ I := by
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, TruncatedWittVector.ext_iff]
  simp [Ideal.Quotient.eq]

/-- If `T` is complete for an ideal `L` that contains `p`, the Witt vectors of length two are complete. -/
theorem isCompleteKernelFiltration_truncatedWittVector (hp : (p : T) ∈ L) :
    IsCompleteKernelFiltration ((Ideal.Quotient.mk L).comp (constantCoeff (p := p) (n := 2)))
      fun n ↦ RingHom.ker (map (p := p) 2 (Ideal.Quotient.mk (L ^ (n + 1)))) where
  surjective := Ideal.Quotient.mk_surjective.comp fun x ↦
    ⟨TruncatedWittVector.mk p fun _ ↦ x, by simp [constantCoeff_apply]⟩
  antitone m n h x hx := by
    rw [← sub_zero x, sub_mem_ker_map_iff] at hx ⊢
    exact fun i ↦ isCompleteKernelFiltration_pow.antitone h (hx i)
  le_ker n x hx := by
    rw [← sub_zero x, sub_mem_ker_map_iff] at hx
    have := isCompleteKernelFiltration_pow.le_ker n (hx 0)
    simpa [constantCoeff_apply, Ideal.Quotient.eq_zero_iff_mem] using this
  exists_pow_le n := ⟨n + 2, by
    have := comap_constantCoeff_pow_succ_le hp (n + 1)
    rwa [← RingHom.comap_ker, Ideal.mk_ker]⟩
  eq_zero x hx := by
    ext i
    refine (isCompleteKernelFiltration_pow (L := L).eq_zero _ fun n ↦ ?_).trans (coeff_zero ..).symm
    have h := hx n
    rw [← sub_zero x, sub_mem_ker_map_iff] at h
    simpa using h i
  exists_limit s hs := by
    simp only [sub_mem_ker_map_iff] at hs ⊢
    choose x hx using fun i ↦ (isCompleteKernelFiltration_pow (L := L)).exists_limit (fun n ↦ (s n).coeff i) fun n ↦ hs n i
    exact ⟨TruncatedWittVector.mk p x, fun n i ↦ by simpa using hx i n⟩

end Complete

namespace IsAdicallyEtale

variable {p : ℕ} [Fact p.Prime] {A D : Type*} [CommRing A] [CommRing D] [DeltaRing p A] {f : A →+* D} {J : Ideal A} {K : Ideal D}
  (hf : IsAdicallyEtale f J K)
include hf

/-- **Compatibility with `δ`** (`proofs.md`, 8.1 (b)): a map out of `D` is a `δ`-map if its restriction to `A` is. -/
theorem isDeltaMap [DeltaRing p D] (hδ : IsDeltaMap p f) {T : Type*} [CommRing T] [DeltaRing p T] {L : Ideal T} [IsAdicComplete L T]
    (hp : (p : T) ∈ L) {g : D →+* T} (hg : IsDeltaMap p (g.comp f)) (hK : K ≤ L.comap g) : IsDeltaMap p g := by
  rw [isDeltaMap_iff_wittSection_comp]
  refine hf.hom_ext (isCompleteKernelFiltration_truncatedWittVector hp) ?_ ?_ fun x hx ↦ ?_
  · rw [RingHom.comp_assoc, (isDeltaMap_iff_wittSection_comp _).mp hg, RingHom.comp_assoc, (isDeltaMap_iff_wittSection_comp _).mp hδ,
      ← RingHom.comp_assoc]
    congr 1
    ext x i
    simp
  · ext x
    simp [constantCoeff_apply]
  · simpa [constantCoeff_apply, Ideal.Quotient.eq_zero_iff_mem] using hK hx

/-- **The `δ`-structure on `D`** (`proofs.md`, 8.1 (c)). -/
theorem exists_deltaRing [IsAdicComplete K D] (hp : (p : D) ∈ K) : ∃ _ : DeltaRing p D, IsDeltaMap p f := by
  obtain ⟨w, hw, hw'⟩ := hf.exists_lift (isCompleteKernelFiltration_truncatedWittVector hp) ((map 2 f).comp (wittSection p A))
    (Ideal.Quotient.mk K) (by ext a; simp [constantCoeff_apply]) fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have h : (constantCoeff (p := p)).comp w = RingHom.id D := by
    refine hf.hom_ext isCompleteKernelFiltration_pow ?_ hw' fun x hx ↦ ?_
    · rw [RingHom.comp_assoc, hw]
      ext a
      simp [constantCoeff_apply]
    · exact (RingHom.congr_fun hw' x).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  let := ofWittSection w h
  refine ⟨this, ?_⟩
  rw [isDeltaMap_iff_wittSection_comp, wittSection_ofWittSection, hw]

end IsAdicallyEtale

/-! ### Existence -/

universe u

/-- The reductions of an étale algebra are étale. -/
theorem etale_quotientMap {A L : Type*} [CommRing A] [CommRing L] [Algebra A L] [Algebra.Etale A L] (I : Ideal A) :
    (Ideal.quotientMap (I.map (algebraMap A L)) (algebraMap A L) Ideal.le_comap_map).Etale := by
  have : Algebra.Etale (A ⧸ I) (L ⧸ I.map (algebraMap A L)) :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor L I).symm
  exact (RingHom.etale_algebraMap (R := A ⧸ I) (S := L ⧸ I.map (algebraMap A L))).mpr this

/-- **Complete lifts of étale algebras** (`proofs.md`, 8.1 (c)), as rings. -/
theorem exists_isAdicallyEtale {A : Type u} [CommRing A] {J : Ideal A} (hJ : J.FG) (E : Type u) [CommRing E] [Algebra (A ⧸ J) E]
    [Algebra.Etale (A ⧸ J) E] : ∃ (D : Type u) (_ : CommRing D) (f : A →+* D), IsAdicComplete (J.map f) D ∧
      IsAdicallyEtale f J (J.map f) ∧ ∃ e : D ⧸ J.map f ≃+* E, ∀ a, e (Ideal.Quotient.mk _ (f a)) = algebraMap (A ⧸ J) E (Ideal.Quotient.mk _ a) := by
  obtain ⟨L⟩ := EtaleDeformation.nonempty J E
  let K := J.map (algebraMap A L.carrier)
  have hK : K.FG := hJ.map _
  let q := algebraMap L.carrier L.completion
  have hq : (algebraMap A L.completion) = q.comp (algebraMap A L.carrier) := IsScalarTower.algebraMap_eq _ _ _
  have hKn (n : ℕ) : J.map (algebraMap A L.completion) ^ n = (K ^ n).map q := by
    rw [hq, ← Ideal.map_map, ← Ideal.map_pow]
  refine ⟨L.completion, inferInstance, algebraMap A L.completion, L.isAdicComplete_completion hJ, ⟨Ideal.le_comap_map, fun n h ↦ ?_⟩, ?_⟩
  · have key : ∀ (I : Ideal L.completion) (_ : I = (K ^ n).map q) (h : J ^ n ≤ I.comap (algebraMap A L.completion)),
        (Ideal.quotientMap I (algebraMap A L.completion) h).Etale := by
      rintro _ rfl h
      let e := AdicCompletion.quotientMapPowAlgEquiv hK n
      have h1 : ∀ (I : Ideal L.carrier) (_ : I = (J ^ n).map (algebraMap A L.carrier)) (h : J ^ n ≤ I.comap (algebraMap A L.carrier)),
          (Ideal.quotientMap I (algebraMap A L.carrier) h).Etale := by
        rintro _ rfl h; exact etale_quotientMap (J ^ n)
      have h2 := h1 (K ^ n) (Ideal.map_pow _ _ _).symm (by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow])
      have h3 : Ideal.quotientMap ((K ^ n).map q) (algebraMap A L.completion) h =
          e.symm.toRingEquiv.toRingHom.comp (Ideal.quotientMap (K ^ n) (algebraMap A L.carrier) (by
            rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow])) := by
        refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ e.injective ?_)
        refine Eq.trans ?_ (e.apply_symm_apply _).symm
        refine (AdicCompletion.quotientMapPowAlgEquiv_mk hK n _).trans ?_
        exact AdicCompletion.evalₐ_of K n (algebraMap A L.carrier a)
      rw [h3]
      exact RingHom.Etale.stableUnderComposition _ _ h2 (.of_bijective e.symm.bijective)
    exact key _ (hKn n) h
  · let e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor L.completion J).trans (L.completionMarking hJ)
    exact ⟨e.toRingEquiv, fun a ↦ e.commutes (Ideal.Quotient.mk J a)⟩

end TauCeti
