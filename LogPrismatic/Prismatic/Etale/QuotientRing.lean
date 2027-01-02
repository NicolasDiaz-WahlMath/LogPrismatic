/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Etale.Points
import TauCeti.RingTheory.RingHom.Quotient

/-!
# Étale maps of prisms and their quotients

If `(A, I) → (B, I B)` is an étale map of bounded prisms, then `A / I → B / I B` is an étale map of `p`-complete rings (`proofs.md`, 9.2 (d)).

## Main results

* `RingHom.Etale.of_surjective`: étale maps and quotients, in terms of surjective maps.
* `TauCeti.BoundedPrismCat.isEtale_quotient`.
* `TauCeti.SpfCat.redIso`: the two descriptions of `𝒪(X) / p`.
* `TauCeti.SpfCat.isIso_of_isPushout`: the quotient of an étale base change.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.0a.
-/

public section

universe u

open CategoryTheory

/-- Let `g : C → D` be the base change of an étale map `f : A → B` along a surjective map `A → C`. Then `g` is étale. -/
theorem RingHom.Etale.of_surjective {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D] {f : A →+* B} {g : C →+* D} {q : A →+* C}
    {q' : B →+* D} (hf : f.Etale) (hq : Function.Surjective q) (hq' : Function.Surjective q') (h : g.comp q = q'.comp f)
    (hk : RingHom.ker q' = (RingHom.ker q).map f) : g.Etale := by
  have h1 : RingHom.ker q ≤ (RingHom.ker q').comap f := Ideal.map_le_iff_le_comap.mp hk.ge
  have h2 : (Ideal.quotientMap (RingHom.ker q') f h1).Etale := RingHom.Etale.isStableUnderBaseChange.quotientMap_of_eq_map f hk h1 hf
  let e := RingHom.quotientKerEquivOfSurjective hq
  let e' := RingHom.quotientKerEquivOfSurjective hq'
  have h3 : g = (e'.toRingHom.comp (Ideal.quotientMap (RingHom.ker q') f h1)).comp e.symm.toRingHom := by
    refine RingHom.ext fun c ↦ ?_
    obtain ⟨a, rfl⟩ := hq c
    have h4 : e.symm (q a) = Ideal.Quotient.mk _ a := e.symm_apply_eq.mpr rfl
    refine (RingHom.congr_fun h a).trans ?_
    change _ = e' (Ideal.quotientMap (RingHom.ker q') f h1 (e.symm (q a)))
    rw [h4]
    rfl
  rw [h3]
  exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective e.symm.bijective)
    (RingHom.Etale.stableUnderComposition _ _ h2 (.of_bijective e'.bijective))

namespace TauCeti

open BoundedPrismCat

open SpfCat (ofPrism ofRing completeRing)

variable {p : ℕ} [Fact p.Prime] {X Y : BoundedPrismCat.{u} p}

/-- **The quotient `A / I → B / I B` of an étale map of prisms is étale.** -/
theorem BoundedPrismCat.isEtale_quotient {f : X ⟶ Y} (hf : isEtale p f) : CompleteRing.isEtale p ((completeRing p).map ((ofPrism p).map f)) := fun n ↦ by
  let π (X : BoundedPrismCat.{u} p) : X.obj →+* (X.obj ⧸ X.prism.ideal) ⧸ Ideal.span {(p : X.obj ⧸ X.prism.ideal)} ^ n :=
    (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk _)
  have hπ (X : BoundedPrismCat.{u} p) : Function.Surjective (π X) := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hk (X : BoundedPrismCat.{u} p) : RingHom.ker (π X) = X.prism.ideal ⊔ Ideal.span {(p : X.obj) ^ n} := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, Ideal.span_singleton_pow, ← map_natCast (Ideal.Quotient.mk X.prism.ideal), ← map_pow,
      ← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_comm]
  have hJ (X : BoundedPrismCat.{u} p) : X.prism.adicIdeal ^ n ≤ RingHom.ker (π X) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ n
    rw [Prism.adicIdeal, Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq, Ideal.map_span, Set.image_singleton, map_natCast]
  let q (X : BoundedPrismCat.{u} p) : X.obj ⧸ X.prism.adicIdeal ^ n →+* (X.obj ⧸ X.prism.ideal) ⧸ Ideal.span {(p : X.obj ⧸ X.prism.ideal)} ^ n :=
    Ideal.Quotient.lift _ (π X) fun x hx ↦ hJ X hx
  have hq (X : BoundedPrismCat.{u} p) : RingHom.ker (q X) = (RingHom.ker (π X)).map (Ideal.Quotient.mk (X.prism.adicIdeal ^ n)) :=
    Ideal.ker_quotient_lift _ _
  refine (hf n).of_surjective (q := q X) (q' := q Y) (Ideal.Quotient.lift_surjective_of_surjective _ _ (hπ X))
    (Ideal.Quotient.lift_surjective_of_surjective _ _ (hπ Y)) (Ideal.Quotient.ringHom_ext rfl) ?_
  have hf' : (RingHom.ker (π X)).map (toHom f).toRingHom = RingHom.ker (π Y) := by
    rw [hk, hk, Ideal.map_sup, (toHom f).map_ideal_eq, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  refine (hq Y).trans (.trans ?_ (congrArg (Ideal.map _) (hq X)).symm)
  rw [← hf', Ideal.map_map]
  exact (Ideal.map_map (I := RingHom.ker (π X)) (Ideal.Quotient.mk (X.prism.adicIdeal ^ n)) (((adicIdeal p).level n).map f).hom).symm

/-- The ring `𝒪(X) / p` for a bounded prism `X = (A, I)` is `A / ((p) + I)`. -/
theorem SpfCat.bijective_lift_quotientToReduction (X : BoundedPrismCat.{u} p) :
    Function.Bijective (Ideal.Quotient.lift (Ideal.span {(p : (quotientRing p).obj X)}) (quotientToReduction X) fun _ hx ↦
      RingHom.mem_ker.mp ((ker_quotientToReduction X).ge hx)) :=
  ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ((Ideal.ker_quotient_lift _ _).trans (by rw [ker_quotientToReduction, Ideal.map_quotient_self])),
    Ideal.Quotient.lift_surjective_of_surjective _ _ (quotientToReduction_surjective X)⟩

variable (p) in
/-- The reduction of `𝒪(X)` in terms of complete rings. -/
noncomputable def SpfCat.redIso : completeRing p ⋙ CompleteRing.reductionRing p ≅ SpfCat.red.{u} p :=
  NatIso.ofComponents (fun
    | ring _ => Iso.refl _
    | quot X => (RingEquiv.ofBijective _ (bijective_lift_quotientToReduction X)).toCommRingCatIso) fun {X Y} f ↦ by
    obtain R | X := X <;> obtain S | Y := Y
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext rfl)
    · exact f.elim
    · exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ quotientToReduction_map f x))

/-- **Base change of a ring along an étale map to a prism.** Let `R ⟶ R'` be étale and `(A, I)` a prism with `R ≅ A / I`. If `(B, I B)` is the
pushout, then `R' ≅ B / I B`. -/
theorem SpfCat.isIso_of_isPushout {R R' : CompleteRing.{u} p} {f : R ⟶ R'} (hf : CompleteRing.isEtale p f) {ρ : SpfCat.ring R ⟶ (ofPrism p).obj X}
    {ρ' : SpfCat.ring R' ⟶ (ofPrism p).obj Y} {g : X ⟶ Y} (sq : IsPushout ((ofRing p).map f) ρ ρ' ((ofPrism p).map g))
    (h : IsIso ((completeRing p).map ρ)) : IsIso ((completeRing p).map ρ') := by
  obtain ⟨hg, sr⟩ := EtaleGeometry.isEt_of_isPushout sq hf
  have h1 : CompleteRing.isEtale p ((completeRing p).map ρ') := by
    refine CompleteRing.isEtale_of_postcomp hf ?_
    have h2 : f ≫ (completeRing p).map ρ' = (completeRing p).map ρ ≫ (completeRing p).map ((ofPrism p).map g) := congrArg (completeRing p).map sq.w
    have h3 := CompleteRing.isEtale_comp (CompleteRing.isEtale_of_isIso ((completeRing p).map ρ)) (BoundedPrismCat.isEtale_quotient hg)
    exact h2.symm ▸ h3
  have h4 : IsIso ((SpfCat.red p).map ρ) := (NatIso.isIso_map_iff (redIso p) ρ).mp (inferInstanceAs (IsIso ((CompleteRing.reductionRing p).map _)))
  have h5 : IsIso ((SpfCat.red p).map ρ') := sr.isIso_inl_of_isIso h4
  have h6 : IsIso ((CompleteRing.reductionRing p).map ((completeRing p).map ρ')) := (NatIso.isIso_map_iff (redIso p) ρ').mpr h5
  have h7 : IsIso (EtaleGeometry.red.map ((ofRing p).map ((completeRing p).map ρ'))) := h6
  have h8 : IsIso ((ofRing p).map ((completeRing p).map ρ')) := EtaleGeometry.isIso_of_isEt (f := (ofRing p).map ((completeRing p).map ρ')) h1
  exact inferInstanceAs (IsIso ((completeRing p).map ((ofRing p).map ((completeRing p).map ρ'))))

end TauCeti
