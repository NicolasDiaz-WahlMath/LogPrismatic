/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.Framing
public import LogPrismatic.DeltaRing.EtaleLift
public import LogPrismatic.Flat.Dense

/-!
# Framed log prisms from étale algebras

Let `k` be a perfect ring of characteristic `p`, `Λ = W(k)[P][X_j]`, and `E` an étale `Λ`-algebra. If the ring `A` of a log prism over
the chart `P → R` is a completion of `E`, with `δ = 0` on `P` and on the `X_j`, and `R = A / I`, then the log prism is framed by the
images of `P` and of the `X_j`. This is `proofs.md`, 7.8. It covers the Breuil–Kisin prisms, the framed charts, the `q`-de Rham prism
and the point `(W(k), (p))`.

## Main results

* `TauCeti.ChartedLogPrism.isFramed_of_etale`: the theorem.

## Tau Ceti

BreuilKisinModules, Layer 4, for the Breuil–Kisin log prism.
-/

public section

universe u

open CategoryTheory

namespace TauCeti.ChartedLogPrism

open EtaleLift

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R}
  {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] {N' : Type*} {x : N' → R} {X : ChartedLogPrism p θ}
  {E : Type*} [CommRing E] [Algebra (MvPolynomial N' (MonoidAlgebra (WittVector p k) P)) E]

/-- **Completions of étale algebras are framed** (`proofs.md`, 7.8). Here `A` is the ring of `X`, the map `l : E → A` identifies `A`
with the completion of `E` for the topology given by the powers of `𝔞`, and `𝔞 A` is contained in `(p) + I`. -/
theorem isFramed_of_etale [Algebra.FormallyEtale (MvPolynomial N' (MonoidAlgebra (WittVector p k) P)) E] (σ : Framing x X)
    (hX : X.IsOrientable) (hR : Function.Bijective X.base.structureMap) (l : E →+* X.base.ring)
    (hP : ∀ q : P, l (monomial p k N' E q) = X.str (σ.sec q)) (hN : ∀ j : N', l (var p k P E j) = σ.coord j)
    (𝔞 : Ideal E) (h𝔞 : 𝔞.map l ≤ X.base.right.prism.adicIdeal) (hl : IsAdicDense l 𝔞) : IsFramed σ := by
  refine (isFramed_iff σ).2 ⟨hX, fun Y τ ↦ ?_⟩
  -- The target, its two topologies and the map `ρ : A → T / I`.
  set J := Y.base.right.prism.adicIdeal with hJ
  have hJc : IsAdicComplete J Y.base.ring := Y.base.right.isBounded_prism.isAdicComplete
  have hpJ : (p : Y.base.ring) ∈ J := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hIJ : Y.base.ideal ≤ J := le_sup_right
  have hpI : IsHausdorff (Ideal.span {(p : Y.base.ring ⧸ Y.base.ideal)}) (Y.base.ring ⧸ Y.base.ideal) := by
    have h := Y.base.right.isBounded_prism.isAdicComplete_quotient_ideal_pow 1
    rw [pow_one] at h
    have h1 := (IsHausdorff.map_algebraMap_iff (S := Y.base.ring ⧸ Y.base.ideal)).2 h.toIsHausdorff
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h1
  let e := RingEquiv.ofBijective _ hR
  let ρ : X.base.ring →+* Y.base.ring ⧸ Y.base.ideal := (Y.base.structureMap.comp e.symm.toRingHom).comp (Ideal.Quotient.mk X.base.ideal)
  have hρ {a : X.base.ring} {r : R} (h : Ideal.Quotient.mk X.base.ideal a = X.base.structureMap r) : ρ a = Y.base.structureMap r :=
    congrArg Y.base.structureMap ((RingEquiv.symm_apply_eq e).2 h)
  have hρI {a : X.base.ring} (h : a ∈ X.base.ideal) : ρ a = 0 := by
    rw [hρ (r := 0) ((Ideal.Quotient.eq_zero_iff_mem.2 h).trans (map_zero _).symm), map_zero]
  have hρP (q : P) : ρ (X.str (σ.sec q)) = Ideal.Quotient.mk _ (Y.str (τ.sec q)) := (hρ (σ.mk_str q)).trans (τ.mk_str q).symm
  have hρN (j : N') : ρ (σ.coord j) = Ideal.Quotient.mk _ (τ.coord j) := (hρ (σ.mk_coord j)).trans (τ.mk_coord j).symm
  let π : Y.base.ring ⧸ Y.base.ideal →+* Y.base.ring ⧸ J := Ideal.Quotient.factor hIJ
  have hπ (t : Y.base.ring) : π (Ideal.Quotient.mk _ t) = Ideal.Quotient.mk J t := Ideal.Quotient.factor_mk ..
  have hpA : (p : X.base.ring) ∈ X.base.right.prism.adicIdeal := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hρJ {a : X.base.ring} (h : a ∈ X.base.right.prism.adicIdeal) : π (ρ a) = 0 := by
    have h1 : X.base.right.prism.adicIdeal ≤ RingHom.ker (π.comp ρ) := by
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) fun a ha ↦ ?_
      · rw [RingHom.mem_ker, map_natCast, ← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem.2 hpJ]
      · rw [RingHom.mem_ker, RingHom.comp_apply, hρI ha, map_zero]
    exact h1 h
  have hmem {t : Y.base.ring} (h : t ∈ J) : Ideal.Quotient.mk Y.base.ideal t ∈ Ideal.span {(p : Y.base.ring ⧸ Y.base.ideal)} := by
    have h1 : J ≤ (Ideal.span {(p : Y.base.ring ⧸ Y.base.ideal)}).comap (Ideal.Quotient.mk _) := by
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) fun a ha ↦ ?_
      · rw [Ideal.mem_comap, map_natCast]
        exact Ideal.mem_span_singleton_self _
      · rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
        exact zero_mem _
    exact h1 h
  -- The map on `E`.
  obtain ⟨g₁, h1, h2, h3⟩ := exists_lift (k := k) (P := P) (N := N') (E := E) hpJ ((π.comp ρ).comp l) (Y.str.comp τ.sec)
    (fun q ↦ by rw [RingHom.comp_apply, RingHom.comp_apply, hP, hρP, hπ]; rfl) τ.coord
    (fun j ↦ by rw [RingHom.comp_apply, RingHom.comp_apply, hN, hρN, hπ])
  have h4 : (Ideal.Quotient.mk Y.base.ideal).comp g₁ = ρ.comp l := by
    refine EtaleLift.hom_ext (k := k) (P := P) (N := N') (K := Ideal.span {(p : Y.base.ring ⧸ Y.base.ideal)}) (Ideal.mem_span_singleton_self _)
      (fun y ↦ (Ideal.Quotient.eq ..).2 ?_) (fun q ↦ ?_) fun j ↦ ?_
    · obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (ρ (l y))
      rw [RingHom.comp_apply, RingHom.comp_apply, ← ht, ← map_sub]
      refine hmem ((Ideal.Quotient.eq ..).1 ((h1 y).trans ?_))
      rw [RingHom.comp_apply, RingHom.comp_apply, ← ht, hπ]
    · exact (congrArg _ (h2 q)).trans ((hρP q).symm.trans (congrArg ρ (hP q).symm))
    · exact (congrArg _ (h3 j)).trans ((hρN j).symm.trans (congrArg ρ (hN j).symm))
  -- The extension to `A`.
  obtain ⟨g, hg⟩ := exists_comp_eq_of_dense (K' := J) l hl.exists_sub_mem hl.comap_map_le g₁ fun y hy ↦
    Ideal.mem_comap.2 <| Ideal.Quotient.eq_zero_iff_mem.1 ((h1 y).trans (hρJ (h𝔞 (Ideal.mem_map_of_mem l hy))))
  have h5 : (Ideal.Quotient.mk Y.base.ideal).comp g = ρ := by
    refine ringHom_ext_of_dense (K' := Ideal.span {(p : Y.base.ring ⧸ Y.base.ideal)}) l hl.exists_sub_mem (by rw [RingHom.comp_assoc, hg, h4]) ?_
    rw [RingHom.comp_assoc, hg, Ideal.map_le_iff_le_comap]
    exact fun y hy ↦ hmem (Ideal.Quotient.eq_zero_iff_mem.1 ((h1 y).trans (hρJ (h𝔞 (Ideal.mem_map_of_mem l hy)))))
  have h6 (y : E) : g (l y) = g₁ y := RingHom.congr_fun hg y
  have h7 : X.base.right.prism.adicIdeal ≤ J.comap g := fun a ha ↦
    Ideal.mem_comap.2 <| Ideal.Quotient.eq_zero_iff_mem.1 ((hπ _).symm.trans ((congrArg π (RingHom.congr_fun h5 a)).trans (hρJ ha)))
  have hgP (q : P) : g (X.str (σ.sec q)) = Y.str (τ.sec q) := (congrArg g (hP q).symm).trans ((h6 _).trans (h2 q))
  have hgN (j : N') : g (σ.coord j) = τ.coord j := (congrArg g (hN j).symm).trans ((h6 _).trans (h3 j))
  -- It is a map of `δ`-rings.
  have h8 : DeltaRing.IsDeltaMap p g := by
    refine ⟨fun a ↦ (IsHausdorff.eq_iff_smodEq (I := J)).2 fun n ↦ ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    obtain ⟨y, hy⟩ := hl.exists_sub_mem (n + 1) a
    have h9 : a - l y ∈ X.base.right.prism.adicIdeal ^ (n + 1) := by
      rw [Ideal.map_pow] at hy
      exact Ideal.pow_right_mono h𝔞 _ hy
    have h10 {m : ℕ} {b : X.base.ring} (hb : b ∈ X.base.right.prism.adicIdeal ^ m) : g b ∈ J ^ m :=
      (Ideal.pow_right_mono h7 m).trans (Ideal.le_comap_pow g m) hb
    have h11 := h10 (DeltaRing.delta_sub_delta_mem_pow hpA h9)
    have h12 : DeltaRing.delta p (g a) - DeltaRing.delta p (g (l y)) ∈ J ^ n :=
      DeltaRing.delta_sub_delta_mem_pow hpJ (by rw [← map_sub]; exact h10 h9)
    have h13 : g (DeltaRing.delta p (l y)) = DeltaRing.delta p (g (l y)) :=
      map_delta (k := k) (P := P) (N := N') hpJ l g (fun q ↦ by rw [hP, σ.delta_str]) (fun j ↦ by rw [hN, σ.delta_coord])
        (fun q ↦ by rw [hP, hgP, τ.delta_str]) (fun j ↦ by rw [hN, hgN, τ.delta_coord]) y
    rw [map_sub, h13] at h11
    simpa using sub_mem h11 h12
  have h9 : X.base.ideal.map g ≤ Y.base.ideal := Ideal.map_le_iff_le_comap.2 fun a ha ↦
    Ideal.mem_comap.2 <| Ideal.Quotient.eq_zero_iff_mem.1 ((RingHom.congr_fun h5 a).trans (hρI ha))
  refine ⟨PrismsOver.homMk ⟨g, h8, h9⟩ fun r ↦ ?_, ⟨hgP, hgN⟩, fun f ⟨hf, hf'⟩ ↦ PrismsOver.hom_ext ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (X.base.structureMap r)
    rw [← ha, Ideal.quotientMap_mk]
    exact (RingHom.congr_fun h5 a).trans (hρ ha)
  · have hfρ (a : X.base.ring) : Ideal.Quotient.mk Y.base.ideal (PrismsOver.ringHom f a) = ρ a := by
      obtain ⟨r, hr⟩ := hR.2 (Ideal.Quotient.mk _ a)
      rw [hρ hr.symm, ← PrismsOver.quotientMap_structureMap f, hr, Ideal.quotientMap_mk]
    refine ringHom_ext_of_dense (K' := J) l hl.exists_sub_mem ?_ ?_
    · refine EtaleLift.hom_ext (k := k) (P := P) (N := N') hpJ (fun y ↦ ?_) (fun q ↦ ?_) fun j ↦ ?_
      · rw [← hπ, ← hπ]
        exact congrArg π ((hfρ _).trans (RingHom.congr_fun h5 _).symm)
      · exact (congrArg _ (hP q)).trans ((hf q).trans ((hgP q).symm.trans (congrArg g (hP q).symm)))
      · exact (congrArg _ (hN j)).trans ((hf' j).trans ((hgN j).symm.trans (congrArg g (hN j).symm)))
    · refine Ideal.map_le_iff_le_comap.2 fun y hy ↦ Ideal.mem_comap.2 <| Ideal.Quotient.eq_zero_iff_mem.1 ?_
      rw [← hπ, RingHom.comp_apply, hfρ]
      exact hρJ (h𝔞 (Ideal.mem_map_of_mem l hy))

end TauCeti.ChartedLogPrism
