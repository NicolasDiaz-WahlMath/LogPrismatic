/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Etale.DeltaLog

/-!
# Charts modulo `I` and their lifts

Let `L` be an integral log structure on the étale site of a bounded prism `(A, I)`, and let `M → P` be the monoid of all lifts of a
homomorphism `P → A / I` (a torsor under `1 + I`). Suppose that `M` maps to the global sections of `L`. We show that `L` is the log
structure associated with `M` if and only if its restriction to `A / I` is the log structure associated with `P`. This is the main step in
the comparison of log prisms with sheaves and log prisms over a chart (`proofs.md`, 8.8).

## Main results

* `EtaleGeometry.PrelogStructure.IsChart.lift`: a chart of the restriction gives a chart of `L`.
* `EtaleGeometry.PrelogStructure.IsChart.reduction`: a chart of `L` gives a chart of the restriction.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.20.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat

open EtalePrism (toPrism isFlat_map)

variable {p : ℕ} [Fact p.Prime]

namespace EtaleGeometry

namespace PrelogStructure

section

variable {𝒪 : BoundedPrismCat.{u} p ⥤ CommRingCat.{u}} {X : BoundedPrismCat.{u} p} {P : Type u} [CommMonoid P] {φ : P →* 𝒪.obj X}
  {L : PrelogStructure 𝒪 X} (hL : L.IsLogStructure) {ψ : P →* L.monoid.obj (self X)} (h : ∀ x, L.str (self X) (ψ x) = toSelf X (φ x))

theorem constHom_unit (B : EtalePrism X) (r : (𝒪.obj ((toPrism X).obj B))ˣ) :
    ((constHom hL ψ h).app B).hom (Logification.unit ((const φ).str B) r) = (hL.isLogRing B).unitsHom r :=
  (hL.isLogRing B).eq_unitsHom ((str_constHom hL ψ h B _).trans (Logification.toRing_unit r))

end

variable {X : BoundedPrismCat.{u} p} {M P : Type u} [CommMonoid M] [CommMonoid P] {α : M →* X.obj} {φ : P →* X.obj ⧸ X.prism.ideal}
  {π : M →* P} (hM : IsLiftChart X.prism.ideal α φ π)

/-- The prelog structure of `M`. -/
abbrev constRing (α : M →* X.obj) : PrelogStructure (ring p) X := const (𝒪 := ring p) α

/-- The prelog structure of `P` modulo `I`. -/
abbrev constQuotient (φ : P →* X.obj ⧸ X.prism.ideal) : PrelogStructure (quotientRing p) X := const (𝒪 := quotientRing p) φ

include hM in
theorem constQuotient_str (B : EtalePrism X) (m : M) :
    (constQuotient φ).str B (π m) = Ideal.Quotient.mk ((toPrism X).obj B).prism.ideal ((constRing α).ringStr B m) :=
  congrArg (Ideal.quotientMap _ (toHom B.str).toRingHom (ideal_le_comap B.str)) (hM.apply_eq m)

/-- The map from `M(B)^a` to `P(B)^a`. -/
noncomputable def constReduceApp (B : EtalePrism X) : Logification ((constRing α).ringStr B) →* Logification ((constQuotient φ).str B) :=
  Logification.map (Ideal.Quotient.mk ((toPrism X).obj B).prism.ideal).toMonoidHom π (MonoidHom.ext (constQuotient_str hM B))

/-- The map from the associated log rings of `M → B` to those of `P → B / I B`. -/
noncomputable def constReduce : (constRing α).logify.monoid ⟶ (constQuotient φ).logify.monoid where
  app B := CommMonCat.ofHom (constReduceApp hM B)
  naturality B C f := by
    refine CommMonCat.hom_ext (Logification.hom_ext_of_isLogRing (α := (constRing α).ringStr B) ((constQuotient φ).isLogRing_logify C)
      (f := (Ideal.Quotient.mk ((toPrism X).obj C).prism.ideal).toMonoidHom.comp (toHom ((toPrism X).map f)).toRingHom.toMonoidHom)
      (g := (constReduceApp hM C).comp ((constRing α).logify.monoid.map f).hom)
      (g' := ((constQuotient φ).logify.monoid.map f).hom.comp (constReduceApp hM B))
      (MonoidHom.ext fun x ↦ ?_) (MonoidHom.ext fun x ↦ ?_) (MonoidHom.ext fun x ↦ ?_))
    · exact (Logification.toRing_map ..).trans (congrArg (Ideal.Quotient.mk _) ((constRing α).logify.str_map f x))
    · exact ((constQuotient φ).logify.str_map f _).trans (congrArg _ (Logification.toRing_map ..))
    · refine (congrArg (constReduceApp hM C) (Logification.map_of ..)).trans ((Logification.map_of ..).trans ?_)
      exact ((congrArg ((constQuotient φ).logify.monoid.map f).hom (Logification.map_of ..)).trans (Logification.map_of ..)).symm

theorem constReduce_of (B : EtalePrism X) (m : M) : ((constReduce hM).app B).hom (Logification.of ((constRing α).ringStr B) m) =
    Logification.of ((constQuotient φ).str B) (π m) := Logification.map_of ..

theorem str_constReduce (B : EtalePrism X) (x : (constRing α).logify.monoid.obj B) :
    (constQuotient φ).logify.str B (((constReduce hM).app B).hom x) = Ideal.Quotient.mk _ ((constRing α).logify.ringStr B x) :=
  Logification.toRing_map ..

/-- `M(B)^a → P(B)^a` is surjective, with prescribed units. -/
theorem constReduce_surjective (B : EtalePrism X) : Function.Surjective ((constReduce hM).app B).hom := fun x ↦ by
  obtain ⟨q, r, rfl⟩ := Logification.exists_eq x
  obtain ⟨m, rfl⟩ := hM.surjective q
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := ((toPrism X).obj B).prism.ideal) r.val
  have hu : IsUnit b := isUnit_of_isUnit_mk ((toPrism X).obj B).prism.ideal_le_jacobson (hb ▸ r.isUnit)
  refine ⟨(Logification.of ((constRing α).ringStr B) m * Logification.unit ((constRing α).ringStr B) hu.unit :),
    (map_mul (constReduceApp hM B) _ _).trans ?_⟩
  refine congrArg₂ _ (constReduce_of hM B m) (((constQuotient φ).isLogRing_logify B).eq_of_apply_eq ?_ ?_)
  · refine (str_constReduce hM B _).trans ((congrArg _ (Logification.toRing_unit hu.unit)).trans ?_)
    exact hb.trans (Logification.toRing_unit r).symm
  · refine (str_constReduce hM B _).trans ((congrArg _ (Logification.toRing_unit hu.unit)).trans hb) ▸ r.isUnit

variable {L : PrelogStructure (ring p) X} (hL : L.IsLogStructure) (hc : ∀ B, IsCancelMul (L.monoid.obj B))
  {ψ : M →* L.monoid.obj (self X)} (hψ : ∀ m, L.ringStr (self X) (ψ m) = toSelf (𝒪 := ring p) X (α m)) {σ : P →* L.reduction.monoid.obj (self X)}
  (hσ : ∀ q, L.reduction.str (self X) (σ q) = toSelf (𝒪 := quotientRing p) X (φ q)) (hψσ : ∀ m, L.toReduction (self X) (ψ m) = σ (π m))

include hψσ in
/-- The two maps from `M(B)^a` to `L(B) / (1 + I B)` agree. -/
theorem toReduction_constHom (B : EtalePrism X) (x : (constRing α).logify.monoid.obj B) :
    L.toReduction B (((constHom hL ψ hψ).app B).hom x) =
      ((constHom (hL.reduction hc) σ hσ).app B).hom (((constReduce hM).app B).hom x) := by
  refine DFunLike.congr_fun (Logification.hom_ext_of_isLogRing ((hL.reduction hc).isLogRing B) (α := (constRing α).ringStr B)
    (f := (Ideal.Quotient.mk ((toPrism X).obj B).prism.ideal).toMonoidHom)
    (g := (L.toReduction B).comp ((constHom hL ψ hψ).app B).hom)
    (g' := ((constHom (hL.reduction hc) σ hσ).app B).hom.comp ((constReduce hM).app B).hom)
      (MonoidHom.ext fun x ↦ ?_) (MonoidHom.ext fun x ↦ ?_) (MonoidHom.ext fun m ↦ ?_)) x
  · exact congrArg (Ideal.Quotient.mk _) (str_constHom hL ψ hψ B x)
  · exact (str_constHom (hL.reduction hc) σ hσ B _).trans (str_constReduce hM B x)
  · refine (congrArg (L.toReduction B) (constHom_of hL ψ hψ B m)).trans ?_
    refine Eq.trans ?_ (congrArg _ (constReduce_of hM B m)).symm
    exact (congrArg (L.reduction.monoid.map (fromSelf B)).hom (hψσ m)).trans (constHom_of (hL.reduction hc) σ hσ B (π m)).symm

/-- An element of `M(B)^a` is determined by its images in `P(B)^a` and in `L(B)`. -/
theorem eq_of_constReduce_eq (hc : ∀ B, IsCancelMul (L.monoid.obj B)) (B : EtalePrism X) {x y : (constRing α).logify.monoid.obj B}
    (h : ((constReduce hM).app B).hom x = ((constReduce hM).app B).hom y)
    (h' : ((constHom hL ψ hψ).app B).hom x = ((constHom hL ψ hψ).app B).hom y) : x = y := by
  have := hc B
  let I := ((toPrism X).obj B).prism.ideal
  have hI : I ≤ Ring.jacobson _ := ((toPrism X).obj B).prism.ideal_le_jacobson
  let β : M →* ((toPrism X).obj B).obj := (constRing α).ringStr B
  let θ : P →* ((toPrism X).obj B).obj ⧸ I := (constQuotient φ).str B
  let ψ' : M →* L.monoid.obj B := (L.monoid.map (fromSelf B)).hom.comp ψ
  let j := (hL.isLogRing_ringStr B).unitsHom
  obtain ⟨m, u, rfl⟩ := Logification.exists_eq (α := β) x
  obtain ⟨n, v, rfl⟩ := Logification.exists_eq (α := β) y
  have e₁ (m : M) (u : (((toPrism X).obj B).obj)ˣ) :
      ((constHom hL ψ hψ).app B).hom (Logification.of β m * Logification.unit β u) = ψ' m * j u :=
    (map_mul ((constHom hL ψ hψ).app B).hom _ _).trans (congrArg₂ _ (constHom_of hL ψ hψ B m) (constHom_unit hL hψ B u))
  have e₂ (m : M) (u : (((toPrism X).obj B).obj)ˣ) :
      ((constReduce hM).app B).hom (Logification.of β m * Logification.unit β u) = Logification.of θ (π m) *
        Logification.unit θ (Units.map (Ideal.Quotient.mk I).toMonoidHom u) :=
    (map_mul (constReduceApp hM B) _ _).trans (congrArg₂ _ (Logification.map_of ..) (Logification.map_unit ..))
  have hβ (k : M) : L.ringStr B (ψ' k) = β k := (L.ringStr_map (fromSelf B) (ψ k)).trans ((congrArg _ (hψ k)).trans (map_fromSelf_toSelf (𝒪 := ring p) B (α k)))
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩, h1, -⟩ := Logification.of_mul_unit_eq_iff.mp ((e₂ m u).symm.trans (h.trans (e₂ n v)))
  obtain ⟨S, rfl⟩ := hM.surjective s
  obtain ⟨T, rfl⟩ := hM.surjective t
  obtain ⟨k, ⟨hk, hk'⟩, -⟩ := hM.existsUnique_mul (m := m * S) (m' := n * T) (by rw [map_mul, map_mul]; exact h1)
  have hβu {r : M} (hr : IsUnit (θ (π r))) : IsUnit (β r) := isUnit_of_isUnit_mk hI (constQuotient_str hM B r ▸ hr)
  have hS : IsUnit (β (k * S)) := hβu (by rw [map_mul, hk, one_mul]; exact mem_unitPart.mp hs)
  have hT : IsUnit (β T) := hβu (mem_unitPart.mp ht)
  have h2 : m * (k * S) = n * T := by rw [hk', mul_left_comm]
  refine Logification.of_mul_unit_eq_iff.mpr ⟨⟨_, mem_unitPart.mpr hS⟩, ⟨_, mem_unitPart.mpr hT⟩, h2, Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul, coe_unitPartHom, coe_unitPartHom]
  have h3 : ψ' m * j u = ψ' n * j v := (e₁ m u).symm.trans (h'.trans (e₁ n v))
  have h4 : ψ' m * (j u * ψ' T) = ψ' m * (j v * ψ' (k * S)) := by
    rw [← mul_assoc, h3, mul_right_comm, ← map_mul, ← h2, map_mul, mul_right_comm, mul_assoc]
  have h5 := congrArg (L.ringStr B) (mul_left_cancel h4)
  rwa [map_mul, map_mul, hβ, hβ, (hL.isLogRing_ringStr B).apply_unitsHom, (hL.isLogRing_ringStr B).apply_unitsHom] at h5

include hM hψσ in
/-- **A chart of the restriction to `A / I` gives a chart of `L`** (`proofs.md`, step 1 of 8.8): the lifts of the chart. -/
theorem IsChart.lift (H : IsChart (hL.reduction hc) σ hσ) : IsChart hL ψ hψ where
  exists_map_eq {B x y} hxy := by
    obtain ⟨ι, _, C, f, hf, h⟩ := H.exists_map_eq (x := ((constReduce hM).app B).hom x) (y := ((constReduce hM).app B).hom y) (by
      rw [← toReduction_constHom hM hL hc hψ hσ hψσ, ← toReduction_constHom hM hL hc hψ hσ hψσ, hxy])
    refine ⟨ι, ‹_›, C, f, hf, fun i ↦ eq_of_constReduce_eq hM hL hψ hc (C i) ?_ ?_⟩
    · rw [app_map_apply, app_map_apply, h i]
    · rw [app_map_apply, app_map_apply, hxy]
  exists_app_eq {B} s := by
    obtain ⟨ι, _, C, f, hf, h⟩ := H.exists_app_eq (L.toReduction B s)
    refine ⟨ι, ‹_›, C, f, hf, fun i ↦ ?_⟩
    obtain ⟨x, hx⟩ := h i
    obtain ⟨y, rfl⟩ := constReduce_surjective hM (C i) x
    obtain ⟨v, hv, h1⟩ := hL.exists_eq_mul ((toReduction_constHom hM hL hc hψ hσ hψσ (C i) y).trans hx)
    let w := (IsLogStructure.isUnit_of_sub_one_mem hv).unit
    let z : (constRing α).logify.monoid.obj (C i) := Logification.unit ((constRing α).ringStr (C i)) w
    refine ⟨z * y, (map_mul _ _ _).trans (Eq.trans ?_ h1.symm)⟩
    refine congrArg (· * _) ((constHom_unit hL hψ (C i) w).trans ((hL.isLogRing_ringStr (C i)).eq_unitsHom (u := w) rfl).symm)

include hM hψσ in
/-- **A chart of `L` by lifts gives a chart of the restriction** to `A / I` (`proofs.md`, step 1 of 8.8). -/
theorem IsChart.reduction (H : IsChart hL ψ hψ) : IsChart (hL.reduction hc) σ hσ where
  exists_map_eq {B x y} hxy := by
    obtain ⟨x, rfl⟩ := constReduce_surjective hM B x
    obtain ⟨y, rfl⟩ := constReduce_surjective hM B y
    rw [← toReduction_constHom hM hL hc hψ hσ hψσ, ← toReduction_constHom hM hL hc hψ hσ hψσ] at hxy
    obtain ⟨v, hv, h1⟩ := hL.exists_eq_mul hxy
    let w := (IsLogStructure.isUnit_of_sub_one_mem hv).unit
    let z : (constRing α).logify.monoid.obj B := Logification.unit ((constRing α).ringStr B) w
    have hz : ((constHom hL ψ hψ).app B).hom z = v :=
      (constHom_unit hL hψ B w).trans ((hL.isLogRing_ringStr B).eq_unitsHom (u := w) rfl).symm
    have hz' : ((constReduce hM).app B).hom z = 1 := by
      refine (Logification.map_unit ..).trans ((congrArg _ (Units.ext ?_)).trans (map_one _))
      exact (Ideal.Quotient.eq.mpr hv).trans (map_one _)
    obtain ⟨ι, _, C, f, hf, h⟩ := H.exists_map_eq (x := y) (y := z * x) (by rw [h1, map_mul, hz])
    refine ⟨ι, ‹_›, C, f, hf, fun i ↦ ?_⟩
    exact (congrArg _ (by rw [map_mul, hz', one_mul])).trans ((app_map_apply (constReduce hM) (f i) (z * x)).symm.trans
      ((congrArg _ (h i).symm).trans (app_map_apply (constReduce hM) (f i) y)))
  exists_app_eq {B} s := by
    obtain ⟨s, rfl⟩ := L.toReduction_surjective B s
    obtain ⟨ι, _, C, f, hf, h⟩ := H.exists_app_eq s
    refine ⟨ι, ‹_›, C, f, hf, fun i ↦ ?_⟩
    obtain ⟨x, hx⟩ := h i
    exact ⟨((constReduce hM).app (C i)).hom x, (toReduction_constHom hM hL hc hψ hσ hψσ (C i) x).symm.trans (congrArg (L.toReduction (C i)) hx)⟩

/-- A map `M → L(A)` to the global sections induces a homomorphism from `P` to the global sections of the restriction. -/
theorem exists_chart (ψ : M →* L.monoid.obj (self X)) (hψ : ∀ m, L.ringStr (self X) (ψ m) = toSelf (𝒪 := ring p) X (α m)) (hM : IsLiftChart X.prism.ideal α φ π) :
    ∃ σ : P →* L.reduction.monoid.obj (self X), (∀ m, L.toReduction (self X) (ψ m) = σ (π m)) ∧
      ∀ q, L.reduction.str (self X) (σ q) = toSelf (𝒪 := quotientRing p) X (φ q) := by
  have h1 {m m' : M} (h : π m = π m') : L.toReduction (self X) (ψ m) = L.toReduction (self X) (ψ m') := by
    obtain ⟨k, ⟨hk, rfl⟩, -⟩ := hM.existsUnique_mul h
    rw [map_mul ψ]
    exact (IsLogStructure.toReduction_mul (L := L) (B := self X) (by rw [hψ]; exact (toSelf_eq (𝒪 := ring p) X (α k)).symm ▸ hM.sub_one_mem hk) _).symm
  let s := Function.surjInv hM.surjective
  have hs (q : P) : π (s q) = q := Function.surjInv_eq hM.surjective q
  let σ : P →* L.reduction.monoid.obj (self X) := {
    toFun q := L.toReduction (self X) (ψ (s q))
    map_one' := (h1 (m' := 1) (by rw [hs, map_one])).trans (by rw [map_one, map_one])
    map_mul' q q' := (h1 (m' := s q * s q') (by rw [hs, map_mul, hs, hs])).trans (by rw [map_mul, map_mul]) }
  refine ⟨σ, fun m ↦ h1 (hs (π m)).symm, fun q ↦ ?_⟩
  refine Eq.trans ?_ (toSelf_eq (𝒪 := quotientRing p) X (φ q)).symm
  exact (congrArg (Ideal.Quotient.mk _) ((hψ (s q)).trans (toSelf_eq (𝒪 := ring p) X _))).trans ((hM.apply_eq (s q)).symm.trans (congrArg φ (hs q)))

/-- The `δ_log`-structure on the constant prelog structure of a `δ_log`-ring. -/
def constDeltaLog (D : DeltaLogStructure p α) : (constRing α).DeltaLog where
  val B := .ofLogPair ((mapLogPair B.str).comp D.toLogPair) rfl
  val_map f x := by
    have h1 := mapLogPair_comp (EtalePrism.str _) ((toPrism X).map f) (D.toLogPair x)
    rw [EtalePrism.str_map] at h1
    exact congrArg LogPair.snd h1

theorem constDeltaLog_apply (D : DeltaLogStructure p α) (B : EtalePrism X) (m : M) :
    ((constDeltaLog D).val B).deltaLog m = (toHom B.str).toRingHom (D.deltaLog m) := rfl

end PrelogStructure

end EtaleGeometry

end TauCeti
