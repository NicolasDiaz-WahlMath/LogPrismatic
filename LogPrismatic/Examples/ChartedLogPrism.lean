/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.ChangeOfChart
public import LogPrismatic.Prismatic.Log.ChartedSite
public import LogPrismatic.Prismatic.Log.Split
public import LogPrismatic.Prismatic.Log.UnitChart
public import LogPrismatic.Prismatic.OverFp
public import LogPrismatic.Prismatic.Sheaves
public import TauCeti.RingTheory.Prismatic.Log.BreuilKisin
public import TauCeti.RingTheory.Prismatic.QDeRham

/-!
# Tests for log prisms over a chart

These are the tests of `proofs.md`, 6.12. Each of them would fail if a definition had a condition too much or too little.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

open DeltaRing Logification

variable {p : ℕ} [Fact p.Prime]

/-! ### 1. The trivial chart and unit charts -/

/-- The prism `(ℤ_p, (p))` with the monoid `1 + pℤ_p` is an initial object of the log prisms over `𝔽_p` with the trivial chart. -/
example : Nonempty (Limits.IsInitial ((ChartedLogPrism.trivialChartEquivalence (p := p) (R := .of (ZMod p))).inverse.obj PrismsOver.padicInt)) :=
  ⟨PrismsOver.isInitialPadicInt.isInitialObj (ChartedLogPrism.trivialChartEquivalence (p := p) (R := .of (ZMod p))).inverse⟩

/-- For a chart by units there is, up to isomorphism, only one log prism on every prism over `R`. -/
example {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R} (hθ : ∀ q, IsUnit (θ q)) {X Y : ChartedLogPrism p θ}
    (e : X.base ≅ Y.base) : Nonempty (X ≅ Y) :=
  have := ChartedLogPrism.isEquivalence_toPrismsOver (p := p) hθ
  ⟨(ChartedLogPrism.toPrismsOver p θ).preimageIso e⟩

/-- A functor to a category with one map is opfibered in groupoids only if all maps are isomorphisms. -/
example {𝒞 : Type*} [Category* 𝒞] (U : 𝒞 ⥤ Discrete PUnit) [IsOpfiberedInGroupoids U] {X Y : 𝒞} (f : X ⟶ Y) : IsIso f :=
  (IsOpfiberedInGroupoids.isIso_iff U f).mpr inferInstance

/-- The theorems on the prismatic site apply to log prisms over every chart: prismatic crystals in vector bundles are sheaves. -/
example {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R} (F : PrismaticVectorBundle (ChartedLogPrism.toPrism p θ)) :
    Presieve.IsSheaf (flatTopology (ChartedLogPrism.toPrism p θ)) F.obj.presheaf := F.isSheaf_flatTopology _

/-! ### 2. The zero chart over `𝔽_p`: `δ_log` is extra data -/

section ZeroChart

/-- The only element of `pℤ_p` that has a `δ_log` is `0`. -/
theorem eq_zero_of_pow_mul_eq_delta {t d : ℤ_[p]} (ht : ¬IsUnit t) (h : t ^ p * d = delta p t) : t = 0 := by
  have h1 := frobenius_apply (p := p) t
  rw [frobenius_padicInt, RingHom.id_apply, ← h] at h1
  have h2 : t * (1 - t ^ (p - 1) * (1 + p * d)) = 0 := by
    have h3 : t ^ p = t * t ^ (p - 1) := (mul_pow_sub_one (Fact.out : p.Prime).ne_zero t).symm
    linear_combination h1 + (1 + p * d) * h3
  refine (mul_eq_zero.mp h2).resolve_right fun h3 ↦ ht (isUnit_of_dvd_one ?_)
  exact (dvd_pow_self t (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)).trans
    (Dvd.intro (1 + p * d) (by linear_combination -h3))

/-- The only element of `1 + pℤ_p` with `δ v = 0` is `1`. -/
theorem eq_one_of_delta_eq_zero {v : ℤ_[p]} (hv : v - 1 ∈ Ideal.span {(p : ℤ_[p])}) (h : delta p v = 0) : v = 1 := by
  have h1 := frobenius_apply (p := p) v
  rw [frobenius_padicInt, RingHom.id_apply, h, mul_zero, add_zero] at h1
  have hv1 : PadicInt.toZMod v = 1 := by
    rw [← sub_eq_zero, ← map_one (PadicInt.toZMod (p := p)), ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    exact hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact zero_ne_one ((map_zero _).symm.trans hv1)
  have h2 : v ^ (p - 1) = 1 := mul_left_cancel₀ hv0 (by rw [mul_pow_sub_one (Fact.out : p.Prime).ne_zero, ← h1, mul_one])
  have h3 := geom_sum_mul v (p - 1)
  rw [h2, sub_self] at h3
  refine sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left fun h4 ↦ ?_)
  have h5 := congrArg PadicInt.toZMod h4
  simp [hv1, (Fact.out : p.Prime).one_le] at h5

/-- The condition on `δ_log` for a map over the identity from an object to itself, in `ℤ_p`. -/
theorem delta_eq_zero_of_eq {d : ℤ_[p]} {v : ℤ_[p]ˣ}
    (h : d = d + (DeltaLogStructure.units p ℤ_[p]).deltaLog v + p * d * (DeltaLogStructure.units p ℤ_[p]).deltaLog v) :
    delta p (v : ℤ_[p]) = 0 := by
  have h1 : (1 + p * d) * (DeltaLogStructure.units p ℤ_[p]).deltaLog v = 0 := by linear_combination -h
  have h2 : 1 + p * d ≠ 0 := fun h2 ↦ PadicInt.prime_p.not_isUnit (isUnit_of_dvd_one (Dvd.intro (-d) (by linear_combination -h2)))
  have h3 := (DeltaLogStructure.units p ℤ_[p]).pow_mul_deltaLog v
  rw [(mul_eq_zero.mp h1).resolve_left h2, mul_zero] at h3
  exact h3.symm

variable {X : CoordLogPrism p (R := .of (ZMod p)) (fun _ : PUnit ↦ (0 : ZMod p))} (hX : X.base = PrismsOver.padicInt)
include hX

/-- For the log prisms over `(ℤ_p, (p))` with the chart `ℕ → 𝔽_p`, `1 ↦ 0`, the lift is always `0`. -/
example (j) : X.t j = 0 := by
  obtain ⟨S, t, d, h1, h2⟩ := X
  obtain rfl : S = PrismsOver.padicInt := hX
  refine eq_zero_of_pow_mul_eq_delta (fun h ↦ ?_) (h2 j)
  have h3 : t j ∈ PrismsOver.padicInt.ideal := Ideal.Quotient.eq_zero_iff_mem.mp ((h1 j).trans (map_zero _))
  have h3 : (t j : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} := Prism.padicInt_ideal.le h3
  exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_unit (Ideal.mem_span_singleton.mp h3) h)

/-- They have no automorphism except the identity. All `v` in `1 + pℤ_p` satisfy the condition `0 = 0 * v` on the lift, so this
would fail if maps did not respect `δ_log`. -/
example (f : X ⟶ X) : f = 𝟙 X := by
  obtain ⟨S, t, d, h1, h2⟩ := X
  obtain rfl : S = PrismsOver.padicInt := hX
  have hb : (CoordLogPrism.homEquiv f).1.1 = 𝟙 _ := PrismsOver.isInitialPadicInt.hom_ext _ _
  refine CoordLogPrism.hom_ext hb fun j ↦ Subtype.ext (Units.ext ?_)
  have h3 := ((CoordLogPrism.homEquiv f).2 j).2
  rw [hb] at h3
  have h4 := mem_oneAddUnits.mp ((CoordLogPrism.homEquiv f).1.2 j).2
  exact eq_one_of_delta_eq_zero (Prism.padicInt_ideal.le h4)
    (delta_eq_zero_of_eq (d := d j) (v := ((CoordLogPrism.homEquiv f).1.2 j).1)
      ((RingHom.congr_fun (PrismsOver.ringHom_id (PrismsOver.padicInt (p := p))) (d j)).symm.trans h3))

end ZeroChart

/-! ### 5 and 8. Conditions on lifts of a chart -/

section LiftChart

variable {A P : Type*} [CommRing A] [CommMonoid P] {I : Ideal A} {u : oneAddUnits I}

/-- The condition on the kernel is needed: a lift of the chart alone does not contain the units `1 + I`, so it is not the monoid of all
lifts. -/
example (hu : u ≠ 1) (α : P →* A) : ¬IsLiftChart I α ((Ideal.Quotient.mk I : A →* A ⧸ I).comp α) (.id P) := fun h ↦
  hu (Subtype.ext (Units.ext ((h.apply_unitHom u).symm.trans
    ((congrArg α (h.proj_unitHom u : MonoidHom.id P _ = 1)).trans (map_one α)))))

/-- The chart `{0} ∪ Aˣ → A`, which is not integral. -/
noncomputable def zeroUnitsChart (A : Type*) [CommRing A] : WithZero Aˣ →* A := (WithZero.lift' (Units.coeHom A) : WithZero Aˣ →*₀ A)

/-- Integrality is needed for the associated log ring: for the chart `{0} ∪ Aˣ`, the group `1 + I` does not act freely on the monoid of the
associated log ring of `P × (1 + I)`, because the units of the chart fix `0`. -/
example (hu : u ≠ 1) (θ : WithZero Aˣ →* A ⧸ I) (w) :
    let α := (zeroUnitsChart A).coprod ((Units.coeHom A).comp (oneAddUnits I).subtype)
    ¬IsLiftChart I (toRing α) (toRing θ) (map (Ideal.Quotient.mk I : A →* A ⧸ I) (.fst _ _) w) := by
  intro α h
  have h1 : IsUnit (α (((u : Aˣ) : WithZero Aˣ), 1)) := by
    simp [α, zeroUnitsChart]
  have h2 : of α (((u : Aˣ) : WithZero Aˣ), 1) = unit α u := by
    refine (of_eq_unit ⟨_, mem_unitPart.mpr h1⟩).trans (congrArg _ (Units.ext ((coe_unitPartHom α _).trans ?_)))
    simp [α, zeroUnitsChart]
  have h3 : unit α u * of α (0, 1) = of α (0, 1) := by
    rw [← h2, ← map_mul]
    exact congrArg _ (Prod.ext (mul_zero _) (one_mul _))
  have h4 : map (Ideal.Quotient.mk I : A →* A ⧸ I) (.fst _ _) w (unit α u) = 1 := by
    rw [map_unit, ← map_one (unit _)]
    exact congrArg _ (Units.ext (mk_oneAddUnits u))
  have h5 := (h.existsUnique_mul rfl).unique ⟨map_one _, (one_mul (of α (0, 1))).symm⟩ ⟨h4, h3.symm⟩
  refine hu (Subtype.ext (Units.ext ?_))
  simpa using (congrArg (toRing α) h5).symm

/-- The reduction of the trivial log ring `Aˣ → A` is `Aˣ` modulo `1 + I`. -/
example (u v : Aˣ) : Reduction.mk I (Units.coeHom A) u = Reduction.mk I (Units.coeHom A) v ↔ v * u⁻¹ ∈ oneAddUnits I := by
  refine Reduction.mk_eq_iff.trans ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ?_, fun h ↦ ⟨v * u⁻¹, 1, mem_oneAddUnits.mp h, by simp, by simp⟩⟩
  have h1 : v * u⁻¹ = b⁻¹ * a := by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h, mul_inv_cancel_right]
  exact h1 ▸ mul_mem (inv_mem (mem_oneAddUnits.mpr hb)) (mem_oneAddUnits.mpr ha)

end LiftChart

/-! ### 3 and 4. The functor to prisms is not faithful -/

section NotFaithful

/-- The log prism with `t = 0` and `δ_log = 0` over a prism `S` over `R`, for the chart `ℕ → R`, `1 ↦ 0`. -/
noncomputable def zeroCoordLogPrism {R : CommRingCat.{u}} (S : PrismsOver p R) : CoordLogPrism p (fun _ : PUnit.{u + 1} ↦ (0 : R)) where
  base := S
  t _ := 0
  d _ := 0
  mk_t _ := (map_zero _).trans (map_zero _).symm
  pow_mul_d _ := by simp

omit [Fact p.Prime] in
theorem zero_eq_of_deltaLog {A : Type*} [CommRing A] [DeltaRing p A] {v : Aˣ} (h : delta p (v : A) = 0) :
    0 = 0 + (DeltaLogStructure.units p A).deltaLog v + p * 0 * (DeltaLogStructure.units p A).deltaLog v := by
  rw [(v.isUnit.pow p).mul_right_eq_zero.mp (((DeltaLogStructure.units p A).pow_mul_deltaLog v).trans h)]
  simp

/-- An element `v` of `1 + I` with `δ v = 0` gives an automorphism over the identity of the prism. -/
noncomputable def zeroCoordHom {R : CommRingCat.{u}} (S : PrismsOver p R) {v : oneAddUnits S.ideal}
    (h : delta p ((v : S.ringˣ) : S.ring) = 0) : zeroCoordLogPrism S ⟶ zeroCoordLogPrism S :=
  CoordLogPrism.homEquiv.symm ⟨(𝟙 S, fun _ ↦ v), fun _ ↦ ⟨(map_zero (PrismsOver.ringHom (𝟙 S))).trans (zero_mul _).symm,
    (map_zero (PrismsOver.ringHom (𝟙 S))).trans (zero_eq_of_deltaLog h)⟩⟩

theorem homEquiv_zeroCoordHom {R : CommRingCat.{u}} (S : PrismsOver p R) {v : oneAddUnits S.ideal}
    (h : delta p ((v : S.ringˣ) : S.ring) = 0) :
    (CoordLogPrism.homEquiv (zeroCoordHom S h)).1 = ((𝟙 S, fun _ ↦ v) : (S ⟶ S) × (PUnit.{u + 1} → oneAddUnits S.ideal)) :=
  congrArg Subtype.val (Equiv.apply_symm_apply (CoordLogPrism.homEquiv (X := zeroCoordLogPrism S) (Y := zeroCoordLogPrism S)) _)

/-- If there is a `v ≠ 1` in `1 + I` with `δ v = 0`, the functor to prisms is not faithful. -/
theorem not_faithful_toPrismsOver {R : CommRingCat.{u}} (S : PrismsOver p R) {v : oneAddUnits S.ideal} (hv : v ≠ 1)
    (h : delta p ((v : S.ringˣ) : S.ring) = 0) :
    ¬(ChartedLogPrism.toPrismsOver p (coordChart (fun _ : PUnit.{u + 1} ↦ (0 : R)) : _ →* R)).Faithful := by
  intro hF
  have h2 := homEquiv_zeroCoordHom S h
  have h3 : (CoordLogPrism.functor p _).map (zeroCoordHom S h) = (CoordLogPrism.functor p _).map (𝟙 (zeroCoordLogPrism S)) :=
    hF.map_injective (congrArg Prod.fst h2)
  have h4 : zeroCoordHom S h = 𝟙 _ := (CoordLogPrism.functor p _).map_injective h3
  have h5 : (CoordLogPrism.homEquiv (zeroCoordHom S h)).1.2 ⟨⟩ = 1 := by rw [h4]; rfl
  exact hv ((congrFun (congrArg Prod.snd h2) ⟨⟩).symm.trans h5)

open scoped PowerSeries

variable (p) in
/-- The `q`-de Rham prism, as a prism over its reduction `ℤ_p[ζ_p]`. -/
noncomputable def qDeRhamOver : letI := DeltaRing.qDeRham p; PrismsOver p (.of (ℤ_[p]⟦X⟧ ⧸ (Prism.qDeRham p).ideal)) :=
  letI := DeltaRing.qDeRham p
  .mk (Prism.qDeRham p) Prism.isBounded_qDeRham (.id _)

/-- **The functor to prisms is not faithful.** So the topology on log prisms cannot assume it. The automorphism is
`q ^ p = 1 + (q - 1) [p]_q`. -/
theorem not_faithful_toPrismsOver_qDeRham : letI := DeltaRing.qDeRham p
    ¬(ChartedLogPrism.toPrismsOver p (coordChart (fun _ : PUnit ↦ (0 : (CommRingCat.of (ℤ_[p]⟦X⟧ ⧸ (Prism.qDeRham p).ideal)))) : _ →* _)).Faithful := by
  let := DeltaRing.qDeRham p
  have hδ : delta p ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ p) = 0 := delta_pow_eq_zero delta_one_add_X_qDeRham p
  have hq : IsUnit (1 + PowerSeries.X : ℤ_[p]⟦X⟧) := by simp [PowerSeries.isUnit_iff_constantCoeff]
  have h1 : (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ p - 1 = PowerSeries.X * QCrys.qInteger (1 + PowerSeries.X : ℤ_[p]⟦X⟧) p := by
    rw [← QCrys.qInteger_mul_sub_one]
    ring
  let v : (ℤ_[p]⟦X⟧)ˣ := hq.unit ^ p
  have hv : (v : ℤ_[p]⟦X⟧) = (1 + PowerSeries.X) ^ p := rfl
  have hv' : v ∈ oneAddUnits (qDeRhamOver p).ideal := mem_oneAddUnits.mpr
    (Prism.qDeRham_ideal.ge (Ideal.mem_span_singleton'.mpr ⟨PowerSeries.X, h1.symm⟩))
  refine not_faithful_toPrismsOver (qDeRhamOver p) (v := ⟨v, hv'⟩) (fun h ↦ ?_)
    hδ
  have h2 : v = 1 := congrArg Subtype.val h
  rw [← hv, h2, Units.val_one, sub_self] at h1
  exact PowerSeries.X_ne_zero ((isRegular_qInteger_one_add_X (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).right
    (h1.symm.trans (zero_mul _).symm))

/-- **Strictness is needed for the independence of the chart**: restriction along the map from the trivial chart to the chart `ℕ → R`,
`1 ↦ 0`, forgets the log structure. If the functor to prisms is not faithful, it is not an equivalence. -/
theorem not_isEquivalence_restrict {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R}
    (h : ¬(ChartedLogPrism.toPrismsOver p θ).Faithful) (w : θ.comp (1 : PUnit.{u + 1} →* P) = ((𝟙 R : R ⟶ R).hom : R →* R).comp 1) :
    ¬(ChartedLogPrism.restrict (p := p) w).IsEquivalence := fun h1 ↦ h (by
  have h2 := ChartedLogPrism.isEquivalence_toPrismsOver (p := p) (θ := (1 : PUnit.{u + 1} →* R)) fun _ ↦ isUnit_one
  have h3 : (ChartedLogPrism.toPrismsOver p θ ⋙ PrismsOver.restrict p (𝟙 R)).Faithful :=
    inferInstanceAs (ChartedLogPrism.restrict w ⋙ ChartedLogPrism.toPrismsOver p (1 : PUnit.{u + 1} →* R)).Faithful
  exact .of_comp _ (PrismsOver.restrict p (𝟙 R)))

end NotFaithful

/-! ### 7. The Breuil–Kisin prism -/

section BreuilKisin

open scoped PowerSeries

variable {k : Type u} [Field k] [CharP k p] [PerfectRing k p] {E : Polynomial (WittVector p k)}
  (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree)

/-- The Breuil–Kisin prism with the lift `u` of the uniformizer is a log prism over the chart `ℕ → 𝒪_K`. -/
noncomputable def breuilKisinCoord : CoordLogPrism p (R := .of ((WittVector p k)⟦X⟧ ⧸ (Prism.breuilKisin hE hE₀).ideal))
    fun _ : PUnit.{u + 1} ↦ Ideal.Quotient.mk _ PowerSeries.X where
  base := .mk (Prism.breuilKisin hE hE₀) (Prism.isBounded_breuilKisin hE hE₀) (.id _)
  t _ := PowerSeries.X
  d _ := 0
  mk_t _ := rfl
  pow_mul_d _ := (mul_zero _).trans delta_X_powerSeries_wittVector.symm

end BreuilKisin

end TauCeti
