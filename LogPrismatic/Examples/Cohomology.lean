/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Cohomology.Log
public import LogPrismatic.Prismatic.Log.InitialFrame
public import LogPrismatic.Prismatic.OverFp

/-!
# Tests for cohomology

These are tests of `proofs.md`, 10.11. Each of them would fail if a definition had a condition too much or too little.

* A projection `A × A → A` is flat, but it is not a cover, and its augmented Čech complex is not exact.
* Over `𝔽_p` without log structure there is an initial object. So `H⁰ = ℤ_p` and `Hⁿ = 0` for `n > 0`.
* **Over the log point the cohomology in degree `1` is not zero.** Let `u` and `u'` be images of the generator of `ℕ` under two sections with
  `δ_log = 0`. Then `u' = u * v` with `v = 1 + p * z`, and the class of `z` modulo `p` is a cocycle that is not a coboundary. It is
  `dlog` of the generator, divided by `p`. So the log structure changes the cohomology.
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace TauCeti

open BoundedPrismCat ChartedLogPrism OModule

variable {p : ℕ} [Fact p.Prime]

/-! ### Flat maps are not enough -/

/-- The augmented Čech complex of the projection `A × A → A` is not exact, although the projection is flat. -/
example (X : BoundedPrismCat.{u} p) [Nontrivial X.obj] (T : PushoutNerve (proj (fun _ : Bool ↦ X) true)) :
    ¬T.IsResolution (unit (𝟭 _ ⋙ ring p)).toAb := fun h ↦ by
  let x : ∀ _ : Bool, X.obj := fun b ↦ if b then 0 else 1
  have h0 {Y Z : BoundedPrismCat p} (g : Y ⟶ Z) : (toHom g).toRingHom 0 = 0 := map_zero _
  obtain ⟨y, -, hu⟩ := h.isSheafForMap (0 : X.obj) fun _ _ _ ↦ (h0 _).trans (h0 _).symm
  have h1 : x = (0 : ∀ _ : Bool, X.obj) := (hu x rfl).trans (hu _ (h0 (proj (fun _ : Bool ↦ X) true))).symm
  exact one_ne_zero (congrFun h1 false)

/-! ### An initial object -/

/-- **Prismatic cohomology of `𝔽_p`** in degree `0`. -/
noncomputable example : ℤ_[p] ≃+ Sheaf.H.{1} (PrismaticVectorBundle.isCoverAcyclic (U := PrismsOver.toPrism p (.of (ZMod p)))
    ⟨unit _, isVectorBundle_unit⟩).toSheaf 0 :=
  (PrismaticVectorBundle.isCoverAcyclic (U := PrismsOver.toPrism p (.of (ZMod p)))
    ⟨unit _, isVectorBundle_unit⟩).initialEquiv PrismsOver.isInitialPadicInt

/-- **Prismatic cohomology of `𝔽_p`** in positive degrees, for every crystal in vector bundles. -/
example (E : PrismaticVectorBundle (PrismsOver.toPrism p (.of (ZMod p)))) (n : ℕ) : Subsingleton (Sheaf.H.{1} E.isCoverAcyclic.toSheaf (n + 1)) :=
  E.isCoverAcyclic.subsingleton_H_of_isInitial PrismsOver.isInitialPadicInt n

/-! ### The log point -/

namespace LogPoint

/-- The chart `ℕ → 𝔽_p` with `1 ↦ 0`. -/
noncomputable abbrev chart (p : ℕ) [Fact p.Prime] : Multiplicative (PUnit.{1} →₀ ℕ) →* ZMod p := coordChart fun _ ↦ 0

/-- The log prisms over the log point. -/
abbrev Site (p : ℕ) [Fact p.Prime] := ChartedLogPrism p (R := .of (ZMod p)) (chart p)

/-- The functor `X ↦ A_X / I_X`. -/
noncomputable abbrev coeff (p : ℕ) [Fact p.Prime] : Site p ⥤ AddCommGrpCat.{0} :=
  ((unit (toPrism p (R := .of (ZMod p)) (chart p) ⋙ ring p)).quotientBy (((prismIdeal p).restrict _).pow 1)).toAb

variable {X Y : Site p}

/-- The class of an element in `A_X / I_X`. -/
noncomputable def cl (X : Site p) (z : X.base.ring) : (coeff p).obj X := Submodule.Quotient.mk z

theorem coeff_map (f : X ⟶ Y) (z : X.base.ring) : (coeff p).map f (cl X z) = cl Y (PrismsOver.ringHom (Hom.base f) z) := rfl

theorem cl_eq_iff {z z' : X.base.ring} : cl X z = cl X z' ↔ z - z' ∈ X.base.ideal := by
  refine (Submodule.Quotient.eq _).trans ?_
  have h : (X.base.ideal ^ 1 • ⊤ : Ideal X.base.ring) = X.base.ideal := by rw [pow_one, smul_eq_mul, Ideal.mul_top]
  exact iff_of_eq (congrArg (z - z' ∈ ·) h)

theorem ideal_eq (X : Site p) : X.base.ideal = Ideal.span {(p : X.base.ring)} := (Prism.isCrystalline_iff _).mp (PrismsOver.isCrystalline X.base)

theorem isRegular_natCast (X : Site p) : IsRegular (p : X.base.ring) := (PrismsOver.isCrystalline X.base).isRegular_natCast

/-- A unit `v ∈ 1 + (p)` is of the form `1 + p * z`. -/
theorem exists_eq (v : oneAddUnits X.base.ideal) : ∃ z : X.base.ring, ((v : X.base.ringˣ) : X.base.ring) = 1 + p * z := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp ((ideal_eq X).le (mem_oneAddUnits.mp v.2))
  exact ⟨z, by rw [← hz]; ring⟩

/-- The class of `(v - 1) / p`. -/
noncomputable def dlog (v : oneAddUnits X.base.ideal) : (coeff p).obj X := cl X (exists_eq v).choose

theorem dlog_eq {v : oneAddUnits X.base.ideal} {z : X.base.ring} (h : ((v : X.base.ringˣ) : X.base.ring) = 1 + p * z) : dlog v = cl X z :=
  congrArg (cl X) ((isRegular_natCast X).left (add_left_cancel ((exists_eq v).choose_spec.symm.trans h)))

theorem dlog_mul (v w : oneAddUnits X.base.ideal) : dlog (v * w) = dlog v + dlog w := by
  obtain ⟨y, hy⟩ := exists_eq v
  obtain ⟨z, hz⟩ := exists_eq w
  rw [dlog_eq hy, dlog_eq hz, dlog_eq (z := y + z + (p : X.base.ring) * (y * z)) (by
    change ((v : X.base.ringˣ) : X.base.ring) * ((w : X.base.ringˣ) : X.base.ring) = _
    rw [hy, hz]; ring)]
  refine cl_eq_iff.mpr ?_
  exact (congrArg (· ∈ X.base.ideal) (add_sub_cancel_left (y + z) _)).mpr (Ideal.mul_mem_right _ _ (PrismsOver.natCast_mem_ideal X.base))

theorem coeff_map_dlog (f : X ⟶ Y) (v : oneAddUnits X.base.ideal) :
    (coeff p).map f (dlog v) = dlog (oneAddUnitsMap _ (PrismsOver.ideal_le_comap (Hom.base f)) v) := by
  obtain ⟨z, hz⟩ := exists_eq v
  rw [dlog_eq hz, coeff_map]
  refine (dlog_eq ?_).symm
  rw [coe_oneAddUnitsMap, hz, map_add, map_one, map_mul, map_natCast]

/-- The coordinates: there are none. -/
abbrev Coord : PEmpty.{1} → (CommRingCat.of (ZMod p)) := fun j ↦ j.elim

/-- The generator of `ℕ`. -/
noncomputable abbrev gen : Multiplicative (PUnit.{1} →₀ ℕ) := coord ⟨⟩

/-- The homomorphism `ℕ → 1 + I` by which two framings differ. -/
noncomputable def diff (σ τ : Framing (Coord (p := p)) X) : Multiplicative (PUnit.{1} →₀ ℕ) →* oneAddUnits X.base.ideal :=
  (existsUnique_twist σ.proj_sec τ.proj_sec).choose

theorem twist_diff (σ τ : Framing (Coord (p := p)) X) : twist σ.sec (diff σ τ) = τ.sec := (existsUnique_twist σ.proj_sec τ.proj_sec).choose_spec.1

theorem diff_eq {σ τ : Framing (Coord (p := p)) X} {v} (h : twist σ.sec v = τ.sec) : diff σ τ = v :=
  (existsUnique_twist σ.proj_sec τ.proj_sec).unique (twist_diff σ τ) h

theorem diff_mul (σ τ ρ : Framing (Coord (p := p)) X) : diff σ ρ = diff σ τ * diff τ ρ := diff_eq (MonoidHom.ext fun q ↦ by
  have h1 := DFunLike.congr_fun (twist_diff σ τ) q
  have h2 := DFunLike.congr_fun (twist_diff τ ρ) q
  rw [twist_apply] at h1 h2 ⊢
  rw [← h2, ← h1, mul_apply, map_mul, mul_comm (X.isLiftChart.unitHom _), mul_assoc])

theorem diff_map (f : X ⟶ Y) (σ τ : Framing (Coord (p := p)) X) :
    diff (σ.map f) (τ.map f) = (oneAddUnitsMap _ (PrismsOver.ideal_le_comap (Hom.base f))).comp (diff σ τ) := diff_eq (by
  rw [Framing.map_sec, Framing.map_sec, ← monoidHom_twist, twist_diff])

variable {S : Site p} (σ : Framing (Coord (p := p)) S)

/-- The difference of two maps out of a log prism with a framing. -/
noncomputable def cocycle {Z : Site p} (a b : S ⟶ Z) : (coeff p).obj Z := dlog (diff (σ.map a) (σ.map b) gen)

theorem map_cocycle {Z Z' : Site p} (f : Z ⟶ Z') (a b : S ⟶ Z) : (coeff p).map f (cocycle σ a b) = cocycle σ (a ≫ f) (b ≫ f) := by
  rw [cocycle, cocycle, coeff_map_dlog, σ.map_comp, σ.map_comp, diff_map]
  rfl

theorem cocycle_add {Z : Site p} (a₀ a₁ a₂ : S ⟶ Z) : cocycle σ a₀ a₁ + cocycle σ a₁ a₂ = cocycle σ a₀ a₂ := by
  rw [cocycle, cocycle, cocycle, diff_mul (σ.map a₀) (σ.map a₁) (σ.map a₂), mul_apply, dlog_mul]

/-- A log prism in which the generator of `ℕ` is sent to `0`, with two framings that are different modulo `p`. -/
theorem exists_framings : ∃ (C : Site p) (τ ρ : Framing (Coord (p := p)) C), C.str (τ.sec gen) = 0 ∧ C.str (ρ.sec gen) = 0 ∧
    dlog (diff τ ρ gen) ≠ 0 := by
  let S₀ := PrismsOver.padicInt (p := p)
  have : Nontrivial S₀.right.obj := inferInstanceAs (Nontrivial ℤ_[p])
  have h0 : ∀ q, DeltaRing.delta p ((coordChart fun _ : PUnit.{1} ↦ (0 : S₀.ring)) q) = 0 := delta_coordChart fun _ ↦ DeltaRing.delta_zero
  let Y : Site p := .split S₀ (coordChart fun _ ↦ 0)
    (fun q ↦ DFunLike.congr_fun (f := (Ideal.Quotient.mk S₀.ideal : S₀.ring →* _).comp (coordChart fun _ ↦ 0))
      (g := S₀.chart (chart p)) (coordChart_hom_ext fun j ↦ by simp) q) (.ofDeltaEqZero h0)
  let τ : Framing (Coord (p := p)) Y :=
    { sec := .inl _ _
      coord := fun j ↦ j.elim
      proj_sec := fun _ ↦ rfl
      deltaLog_sec := fun q ↦ (DeltaLogStructure.deltaLog_coprodUnits_inl _ _ q).trans (DeltaLogStructure.deltaLog_ofDeltaEqZero _ q)
      mk_coord := fun j ↦ j.elim
      delta_coord := fun j ↦ j.elim }
  have hτ : Y.str (τ.sec gen) = 0 := (mul_one (M := S₀.ring) _).trans (coordChart_coord _ _)
  have hY : Y.IsOrientable := Prism.isCrystalline_padicInt.isOrientable
  obtain ⟨C, f, ρ, v, -, U, hv, -⟩ := exists_universalFraming_of_section (.coord PUnit.{1}) Y hY τ.proj_sec τ.mk_coord
  have h1 : C.str ((τ.map f).sec gen) = 0 := (Hom.str_monoidHom f _).trans ((congrArg (PrismsOver.ringHom (Hom.base f)) hτ).trans (map_zero _))
  refine ⟨C, τ.map f, ρ, h1, ?_, ?_⟩
  · rw [hv, twist_apply, map_mul]
    exact (congrArg (_ * ·) h1).trans (mul_zero _)
  · rw [diff_eq (σ := τ.map f) hv.symm]
    obtain ⟨z, hz⟩ := exists_eq (v gen)
    rw [dlog_eq hz]
    intro h2
    let d : Y.base.right.prism.Orientation := ⟨(p : ℤ_[p]), (Prism.isCrystalline_iff _).mp Prism.isCrystalline_padicInt⟩
    have : Nontrivial Y.base.right.obj := inferInstanceAs (Nontrivial ℤ_[p])
    refine U.notMem_adicIdeal d (j := .inl ⟨⟩) (z := z) ?_ (Ideal.mem_sup_right ?_)
    · refine Eq.trans ?_ (hz.trans (congrArg₂ (· + · * z) (map_one _).symm (map_natCast _ p).symm))
      exact congrArg (fun w : oneAddUnits C.base.ideal ↦ ((w : C.base.ringˣ) : C.base.ring)) ((congrArg (v _ / ·) (map_one v)).trans (div_one _))
    · exact (congrArg (· ∈ C.base.ideal) (sub_zero z)).mp (cl_eq_iff.mp (h2.trans (map_zero (Submodule.mkQ _)).symm))

/-- **The cohomology of `X ↦ A_X / I_X` over the log point is not zero in degree `1`.** -/
theorem nontrivial_H_one : Nontrivial (Sheaf.H.{1} (PrismaticVectorBundle.isCoverAcyclic_quotient_prismIdeal
    (U := toPrism p (R := .of (ZMod p)) (chart p)) ⟨unit _, isVectorBundle_unit⟩ 1).toSheaf 1) := by
  obtain ⟨S, σ, f, hS, U⟩ := exists_isFramed_of_isInitial (p := p) PrismsOver.isInitialPadicInt Prism.isCrystalline_padicInt.isOrientable
    (fun _ : PUnit.{1} ↦ (0 : ZMod p)) (Coord (p := p)) 0 (by rintro (_ | ⟨⟨⟩⟩); exact (map_zero _).trans (map_zero _).symm)
  let T := (hS.isCechObject (.coord PUnit.{1})).coproductNerve
  obtain ⟨C, τ, ρ, hτ, hρ, h⟩ := exists_framings (p := p)
  obtain ⟨a, ha⟩ := (hS.bijective C).2 τ
  obtain ⟨b, hb⟩ := (hS.bijective C).2 ρ
  have hab : Hom.base a = Hom.base b := by
    refine StructuredArrow.hom_ext _ _ (U.hom_ext ?_ ?_)
    · exact congrArg CommaMorphism.right (PrismsOver.isInitialPadicInt.hom_ext (f ≫ Hom.base a) (f ≫ Hom.base b))
    · rintro (⟨⟨⟩⟩ | j)
      · have h1 := (Hom.str_monoidHom a (σ.sec gen)).symm.trans ((congrArg (fun s : Framing _ C ↦ C.str (s.sec gen)) ha).trans hτ)
        have h2 := (Hom.str_monoidHom b (σ.sec gen)).symm.trans ((congrArg (fun s : Framing _ C ↦ C.str (s.sec gen)) hb).trans hρ)
        exact h1.trans h2.symm
      · exact j.elim
  have hF : (coeff p).map a = (coeff p).map b := by
    ext x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (coeff_map a x).trans ((congrArg (fun k ↦ cl C (PrismsOver.ringHom k x)) hab).trans (coeff_map b x).symm)
  have hc : cocycle σ a b ≠ 0 := by
    have h1 : σ.map a = τ := ha
    have h2 : σ.map b = ρ := hb
    rwa [cocycle, h1, h2]
  let x : (CechNerve.d T (coeff p) 1).ker := ⟨_, T.d_one_eq_zero (cocycle σ) (map_cocycle σ) (cocycle_add σ)⟩
  have hx : CechNerve.homologyMk T (coeff p) 1 x ≠ 0 := fun h ↦
    T.not_exists_d_zero_eq (cocycle σ) (map_cocycle σ) hF hc ((CechNerve.homologyMk_eq_zero_iff T (coeff p) x).mp h)
  let e := hS.cohomologyEquiv (.coord PUnit.{1}) T (PrismaticVectorBundle.isCoverAcyclic_quotient_prismIdeal
    (U := toPrism p (R := .of (ZMod p)) (chart p)) ⟨unit _, isVectorBundle_unit⟩ 1) 1
  exact ⟨⟨e (CechNerve.homologyMk T (coeff p) 1 x), 0, fun h ↦ hx ((map_eq_zero_iff e e.injective).mp h)⟩⟩

/-- Without log structure the cohomology of the same functor is zero in degree `1`. -/
example : Subsingleton (Sheaf.H.{1} (PrismaticVectorBundle.isCoverAcyclic_quotient_prismIdeal
    (U := PrismsOver.toPrism p (.of (ZMod p))) ⟨unit _, isVectorBundle_unit⟩ 1).toSheaf 1) :=
  IsCoverAcyclic.subsingleton_H_of_isInitial _ PrismsOver.isInitialPadicInt 0

end LogPoint

end TauCeti
