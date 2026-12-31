/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.BoundedCategory
public import TauCeti.RingTheory.Prismatic.Orientation
import TauCeti.RingTheory.DeltaRing.Localization
import TauCeti.Algebra.Group.Submonoid.Iterate
import Mathlib.RingTheory.Localization.Ideal

/-!
# Covers by prisms with a principal ideal

Every bounded prism has a cover whose ideal is principal (`proofs.md`, 7.4; Bhatt and Scholze, *Prisms and prismatic cohomology*,
3.1 and 3.7(4)).

## Main results

* `TauCeti.BoundedPrismCat.exists_away`: the localization of a bounded prism at an element.
* `TauCeti.BoundedPrismCat.exists_isCover_isOrientable`: the cover.
* `TauCeti.BoundedPrismCat.isOrientable_of_hom`: a prism over a prism with a principal ideal has a principal ideal.

## Tau Ceti

Roadmap PrismaticCohomology, §1.1.
-/

public section

universe u

open CategoryTheory

namespace TauCeti

/-- If `I` is an invertible ideal, then the elements `f` with `f I ⊆ (x) ⊆ I` for some `x` generate the unit ideal. -/
theorem span_eq_top_of_invertible {A : Type*} [CommRing A] (I : Ideal A) [hI : Module.Invertible A I] :
    Ideal.span {f : A | ∃ x ∈ I, ∀ y ∈ I, f * y ∈ Ideal.span {x}} = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  obtain ⟨t, ht⟩ := hI.bijective.2 1
  rw [← ht]
  clear ht
  induction t with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul l x =>
    refine Ideal.subset_span ⟨x, x.2, fun y hy ↦ Ideal.mem_span_singleton'.mpr ⟨l ⟨y, hy⟩, ?_⟩⟩
    have h : (x : A) • (⟨y, hy⟩ : I) = y • x := Subtype.ext (mul_comm _ _)
    have h1 := congrArg l h
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    rw [contractLeft_apply, mul_comm (l x), ← h1, mul_comm]

namespace Prism

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B]

/-- The image of an orientation under a map of prisms. -/
@[expose, simps] def Orientation.map {P : Prism p A} {Q : Prism p B} (d : P.Orientation) (f : Hom P Q) : Q.Orientation where
  gen := f.toRingHom d.gen
  ideal_eq := by rw [← f.map_ideal_eq, d.ideal_eq, Ideal.map_span, Set.image_singleton]

end Prism

namespace BoundedPrismCat

variable {p : ℕ} [Fact p.Prime]

theorem isOrientable_of_hom {X Y : BoundedPrismCat.{u} p} (f : X ⟶ Y) (h : X.prism.IsOrientable) : Y.prism.IsOrientable := by
  obtain ⟨d⟩ := h.nonempty_orientation
  exact (d.map (toHom f)).isOrientable

/-- **Localization of a bounded prism** at an element `f`. The result is flat, `f` becomes a unit, and an ideal that contains
`(p) + I` and generates the unit ideal contains a power of `f`. -/
theorem exists_away (X : BoundedPrismCat.{u} p) (f : X.obj) : ∃ (Y : BoundedPrismCat.{u} p) (g : X ⟶ Y), isFlat p g ∧
    IsUnit ((toHom g).toRingHom f) ∧ ∀ J : Ideal X.obj, X.prism.adicIdeal ≤ J → J.map (toHom g).toRingHom = ⊤ → f ∈ J.radical := by
  let A := X.obj
  let S : Submonoid A := (Submonoid.powers f).iterateClosure (DeltaRing.frobenius p A)
  let E := Localization S
  have hS : ∀ s : S, IsUnit (algebraMap A E (DeltaRing.frobenius p A s)) :=
    DeltaRing.isUnit_algebraMap_frobenius_of_forall_mem fun _ ↦ Submonoid.apply_mem_iterateClosure _ _
  let _ : DeltaRing p E := DeltaRing.localization hS
  have hE : DeltaRing.IsDeltaMap p (algebraMap A E) := DeltaRing.isDeltaMap_algebraMap_localization hS
  have : Module.Flat A E := IsLocalization.flat E S
  obtain ⟨C, _, _, Q, hQ, i, q, hi, -, hqi, hQn, -⟩ := Prism.exists_completion X.isBounded_prism hE fun n ↦
    (flat_quotientMap_iff rfl _).mpr inferInstance
  let Y : BoundedPrismCat.{u} p := of Q hQ
  let g : X ⟶ Y := homMk i
  refine ⟨Y, g, hi, ?_, fun J hJ h ↦ ?_⟩
  · have h : (toHom g).toRingHom f = q (algebraMap A E f) := (RingHom.congr_fun hqi f).symm
    rw [h]
    exact (IsLocalization.map_units E (⟨f, Submonoid.le_iterateClosure _ _ (Submonoid.mem_powers f)⟩ : S)).map q
  · let φ : E →+* C ⧸ Q.adicIdeal ^ 1 := (Ideal.Quotient.mk _).comp q
    have hφ : Function.Surjective φ := fun c ↦ by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨e, he⟩ := (hQn 1).2 c
      exact ⟨e, (Ideal.Quotient.eq.mpr he).symm⟩
    have hker : RingHom.ker φ ≤ J.map (algebraMap A E) := by
      rw [← RingHom.comap_ker, Ideal.mk_ker, (hQn 1).1, pow_one]
      exact Ideal.map_mono hJ
    have h1 : (J.map (algebraMap A E)).map φ = ⊤ := by
      rw [← Ideal.map_map, Ideal.map_map (algebraMap A E), hqi]
      exact (congrArg (Ideal.map _) h).trans (Ideal.map_top _)
    have h2 : J.map (algebraMap A E) = ⊤ := by
      rw [← sup_eq_left.mpr hker, RingHom.ker_eq_comap_bot, ← Ideal.comap_map_of_surjective φ hφ, h1, Ideal.comap_top]
    have h3 : ¬ Disjoint (S : Set A) J := fun h ↦ (IsLocalization.map_algebraMap_ne_top_iff_disjoint S E J).mpr h h2
    obtain ⟨s, hs, hsJ⟩ := Set.not_disjoint_iff.mp h3
    have hp : (p : A) ∈ J := hJ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    have h4 : S ≤ (Submonoid.powers (Ideal.Quotient.mk J f)).comap (Ideal.Quotient.mk J) := by
      refine (Submonoid.iterateClosure_le_iff _ _).mpr fun n x hx ↦ ?_
      obtain ⟨k, rfl⟩ := hx
      have h5 (y : A) : Ideal.Quotient.mk J ((DeltaRing.frobenius p A)^[n] y) = Ideal.Quotient.mk J y ^ p ^ n := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', DeltaRing.frobenius_apply, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hp, zero_mul,
            add_zero, map_pow, ih, ← pow_mul, ← pow_succ]
      exact ⟨k * p ^ n, by simp only [h5, map_pow, pow_mul]⟩
    obtain ⟨n, hn⟩ := h4 hs
    refine ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_pow]
    exact hn.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hsJ)

/-- The ideal of a finite product is principal if the ideals of the factors are. -/
theorem isOrientable_pi {ι : Type} [Finite ι] {Y : ι → BoundedPrismCat.{u} p} (h : ∀ i, (Y i).prism.IsOrientable) : (pi Y).prism.IsOrientable := by
  let d (i : ι) := (h i).nonempty_orientation.some
  refine (Prism.isOrientable_iff _).mpr ⟨⟨fun i ↦ (d i).gen, le_antisymm (fun y hy ↦ ?_) ?_⟩⟩
  · choose c hc using fun i ↦ Ideal.mem_span_singleton'.mp ((d i).ideal_eq.le (hy i))
    exact Ideal.mem_span_singleton'.mpr ⟨c, funext hc⟩
  · exact (Ideal.span_singleton_le_iff_mem _).mpr fun i ↦ (d i).gen_mem

/-- **Every bounded prism has a cover with a principal ideal** (`proofs.md`, 7.4). -/
theorem exists_isCover_isOrientable (X : BoundedPrismCat.{u} p) :
    ∃ (Y : BoundedPrismCat.{u} p) (f : X ⟶ Y), isCover p f ∧ Y.prism.IsOrientable := by
  obtain ⟨s, hs, hs'⟩ := (Ideal.span_eq_top_iff_finite _).mp (span_eq_top_of_invertible X.prism.ideal)
  let e := s.equivFin.symm
  choose Y g hg hu hJ using fun i ↦ exists_away X (e i : X.obj)
  choose x hx hxs using fun i ↦ hs (e i).2
  refine ⟨pi Y, lift g, (isCover_lift_iff g).mpr ⟨hg, fun J h1 h2 ↦ ?_⟩, ?_⟩
  · have h3 : J.radical = ⊤ := by
      rw [← top_le_iff, ← hs', Ideal.span_le]
      intro y hy
      have := hJ (e.symm ⟨y, hy⟩) J h1 (h2 _)
      rwa [Equiv.apply_symm_apply] at this
    exact Ideal.radical_eq_top.mp h3
  · refine isOrientable_pi fun i ↦ (Prism.Orientation.mk ((toHom (g i)).toRingHom (x i)) ?_).isOrientable
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ((toHom (g i)).map_mem (hx i)))
    rw [← (toHom (g i)).map_ideal_eq, Ideal.map_le_iff_le_comap]
    intro y hy
    have h2 := Ideal.mem_map_of_mem (toHom (g i)).toRingHom (hxs i y hy)
    rw [Ideal.map_span, Set.image_singleton, map_mul] at h2
    exact (Ideal.unit_mul_mem_iff_mem _ (hu i)).mp h2

end BoundedPrismCat

end TauCeti
