/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.Chart
public import LogPrismatic.Prismatic.Log.ChartedBaseChange

/-!
# Split log prisms over a chart, and charts by coordinates

Let `(A, I)` be a prism over `R`, `α₀ : P → A` a homomorphism that lifts the chart `P → R → A / I`, and `δ_log` a `δ_log`-structure
on it. Then `P × (1 + I)` is a log prism over the chart. The objects of this form are the ones for which `M → P` has a section. If
`P = ℕ ^ J`, every object has this form. So a log prism over a chart by coordinates `x j` of `R` is a prism over `R` with lifts `t j`
of the `x j` and elements `d j` such that `t j ^ p * d j = δ (t j)` (`proofs.md`, 6.8).

## Main definitions

* `TauCeti.ChartedLogPrism.split`: the log prism `P × (1 + I)`.
* `TauCeti.ChartedLogPrism.splitHomEquiv`: maps out of it.
* `TauCeti.CoordLogPrism p x`: the category of the data `(A, I, t, d)`.

## Main results

* `TauCeti.ChartedLogPrism.exists_iso_split_iff`: an object is split if and only if `M → P` has a section.
* `TauCeti.CoordLogPrism.equivalence`: the category of the data `(A, I, t, d)` is equivalent to the category of log prisms over the
  chart `ℕ ^ J → R`.
* `TauCeti.pow_mul_eq_delta_iff`, `TauCeti.mul_pow_eq_iff`: if `p` is regular, the conditions for `d` are conditions for
  `w = 1 + p * d`.
* `TauCeti.CoordLogPrism.homEquiv`: its maps are pairs `(g, v)` with `g (t j) = t' j * v j` and the condition for `d`.

## Tau Ceti

There is no exact counterpart on the roadmaps. The nearest item is PrismaticCohomologyPartIV, §8.9.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R}

namespace ChartedLogPrism

/-- Maps of log prisms over a chart in terms of the homomorphisms `m ↦ (α m, δ_log m)` to the log rings of pairs. -/
def homOfLogPair {X Y : ChartedLogPrism p θ} (g : X.base ⟶ Y.base) (h : X.monoid →* Y.monoid) (h₁ : ∀ m, Y.proj (h m) = X.proj m)
    (h₂ : Y.deltaLogStructure.toLogPair.comp h =
      (LogPair.map (PrismsOver.ringHom g) (PrismsOver.map_delta g)).comp X.deltaLogStructure.toLogPair) : X ⟶ Y where
  base := g
  monoidHom := h
  str_monoidHom m := congrArg LogPair.fst (DFunLike.congr_fun h₂ m)
  deltaLog_monoidHom m := congrArg LogPair.snd (DFunLike.congr_fun h₂ m)
  proj_monoidHom := h₁

section Split

variable (S : PrismsOver p R) (α₀ : P →* S.ring) (hα : ∀ q, Ideal.Quotient.mk S.ideal (α₀ q) = S.chart θ q) (D : DeltaLogStructure p α₀)

/-- **The split log prism** `P × (1 + I)` of a lift `α₀` of the chart with a `δ_log`-structure (`proofs.md`, 6.8 (a)). -/
noncomputable def split : ChartedLogPrism p θ where
  base := S
  monoid := P × oneAddUnits S.ideal
  str := α₀.coprod ((Units.coeHom S.ring).comp (oneAddUnits S.ideal).subtype)
  deltaLogStructure := D.coprodUnits (oneAddUnits S.ideal).subtype
  proj := .fst _ _
  isLiftChart := .of_unitHom (hI := S.ideal_le_jacobson)
    (fun ⟨q, u⟩ ↦ by
      change _ = Ideal.Quotient.mk _ (α₀ q * ((u : S.ringˣ) : S.ring))
      rw [map_mul, hα, mk_oneAddUnits, mul_one]
      rfl)
    (fun q ↦ ⟨(q, 1), rfl⟩) (.inr _ _) (fun _ ↦ rfl) (fun u ↦ by
      change α₀ 1 * ((u : S.ringˣ) : S.ring) = _
      rw [map_one, one_mul]) (fun ⟨_, u⟩ h ↦ ⟨u, Prod.ext h rfl⟩)
    (fun ⟨q, u⟩ ⟨q', u'⟩ h ↦ ⟨u' * u⁻¹, Prod.ext (by simpa using h.symm) (by simp)⟩)
    (fun u ⟨q, u'⟩ h ↦ by simpa using congrArg Prod.snd h)

variable {S α₀ D}

theorem unitHom_split (u : oneAddUnits S.ideal) : (split S α₀ hα D).isLiftChart.unitHom u = (1, u) :=
  ((split S α₀ hα D).isLiftChart.eq_unitHom (k := (1, u)) rfl (by
    change α₀ 1 * ((u : S.ringˣ) : S.ring) = _
    rw [map_one, one_mul])).symm

/-- **Maps out of a split log prism** (`proofs.md`, 6.8 (b)): a map of prisms `g` over `R` and a homomorphism `s : P → M'` that is a
section of `M' → P` and compatible with `P → A` and `δ_log`. -/
noncomputable def splitHomEquiv (Y : ChartedLogPrism p θ) : (split S α₀ hα D ⟶ Y) ≃
    {x : (S ⟶ Y.base) × (P →* Y.monoid) // (∀ q, Y.proj (x.2 q) = q) ∧ Y.deltaLogStructure.toLogPair.comp x.2 =
      (LogPair.map (PrismsOver.ringHom x.1) (PrismsOver.map_delta x.1)).comp D.toLogPair} where
  toFun f := ⟨(Hom.base f, (Hom.monoidHom f).comp (.inl _ _)), fun q ↦ Hom.proj_monoidHom f (q, 1), MonoidHom.ext fun q ↦ by
    refine LogPair.ext ((Hom.str_monoidHom f (q, 1)).trans ?_) ((Hom.deltaLog_monoidHom f (q, 1)).trans ?_)
    · change _ = PrismsOver.ringHom (Hom.base f) (α₀ q)
      refine congrArg _ ?_
      change α₀ q * ((1 : S.ringˣ) : S.ring) = _
      rw [Units.val_one, mul_one]
    · exact congrArg _ (D.deltaLog_coprodUnits_inl _ _)⟩
  invFun x := homOfLogPair (X := split S α₀ hα D) x.1.1
    (x.1.2.coprod (Y.isLiftChart.unitHom.comp (oneAddUnitsMap _ (PrismsOver.ideal_le_comap x.1.1))))
    (fun ⟨q, u⟩ ↦ by
      change Y.proj (x.1.2 q * Y.isLiftChart.unitHom _) = q
      rw [map_mul, x.2.1, IsLiftChart.proj_unitHom, mul_one])
    (by
      refine MonoidHom.ext fun ⟨q, u⟩ ↦ ?_
      change Y.deltaLogStructure.toLogPair (x.1.2 q * Y.isLiftChart.unitHom (oneAddUnitsMap _ (PrismsOver.ideal_le_comap x.1.1) u)) =
        LogPair.map (PrismsOver.ringHom x.1.1) (PrismsOver.map_delta x.1.1)
          (D.toLogPair q * DeltaLogStructure.unitsPair p S.ring (u : S.ringˣ))
      rw [map_mul, map_mul]
      have h1 : Y.str (Y.isLiftChart.unitHom (oneAddUnitsMap _ (PrismsOver.ideal_le_comap x.1.1) u)) =
          PrismsOver.ringHom x.1.1 (u : S.ringˣ) := Y.isLiftChart.apply_unitHom _
      exact congrArg₂ _ (DFunLike.congr_fun x.2.2 q) (LogPair.isLogRing_proj.eq_of_apply_eq h1
        ((congrArg IsUnit h1).mpr ((u : S.ringˣ).isUnit.map _))))
  left_inv f := by
    refine hom_ext rfl (MonoidHom.ext fun ⟨q, u⟩ ↦ ?_)
    have h1 := (split S α₀ hα D).isLiftChart.hom_unitHom Y.isLiftChart (PrismsOver.ideal_le_comap (Hom.base f)) (Hom.str_monoidHom f)
      (Hom.proj_monoidHom f) u
    rw [unitHom_split] at h1
    exact (congrArg (Hom.monoidHom f (q, 1) * ·) h1.symm).trans ((map_mul (Hom.monoidHom f) (q, 1) (1, u)).symm.trans
      (congrArg (Hom.monoidHom f) (Prod.ext (mul_one q) (one_mul u))))
  right_inv x := Subtype.ext (Prod.ext rfl (MonoidHom.ext fun q ↦
    (congrArg (x.1.2 q * ·) (map_one (Y.isLiftChart.unitHom.comp (oneAddUnitsMap _ (PrismsOver.ideal_le_comap x.1.1))))).trans
      (mul_one _)))

theorem base_splitHomEquiv_symm (Y : ChartedLogPrism p θ) (x) : Hom.base ((splitHomEquiv (S := S) hα (D := D) Y).symm x) = x.1.1 := rfl

theorem monoidHom_splitHomEquiv_symm (Y : ChartedLogPrism p θ) (x) (q : P) :
    Hom.monoidHom ((splitHomEquiv (S := S) hα (D := D) Y).symm x) (q, 1) = x.1.2 q :=
  DFunLike.congr_fun (congrArg (fun x ↦ x.1.2) ((splitHomEquiv (S := S) hα (D := D) Y).apply_symm_apply x)) q

/-- A section of `M → P` gives an isomorphism of a split log prism with `X`. -/
theorem exists_iso_of_section (X : ChartedLogPrism p θ) {s : P →* X.monoid} (hs : ∀ q, X.proj (s q) = q) {α₀ : P →* X.base.ring}
    (hα : ∀ q, Ideal.Quotient.mk X.base.ideal (α₀ q) = X.base.chart θ q) {D : DeltaLogStructure p α₀}
    (h : X.deltaLogStructure.toLogPair.comp s = D.toLogPair) :
    ∃ e : split X.base α₀ hα D ≅ X, Hom.base e.hom = 𝟙 X.base ∧ ∀ q, Hom.monoidHom e.hom (q, 1) = s q := by
  let f := (splitHomEquiv (S := X.base) hα (D := D) X).symm ⟨(𝟙 X.base, s), hs, h.trans (MonoidHom.ext fun q ↦
    LogPair.ext (RingHom.congr_fun (PrismsOver.ringHom_id X.base) _).symm (RingHom.congr_fun (PrismsOver.ringHom_id X.base) _).symm)⟩
  have h : IsIso f := (isIso_iff f).mpr (inferInstanceAs (IsIso (𝟙 X.base)))
  exact ⟨asIso f, rfl, monoidHom_splitHomEquiv_symm hα X _⟩

/-- **An object is split if and only if `M → P` has a section** (`proofs.md`, 6.8 (a)). -/
theorem exists_iso_split_iff (X : ChartedLogPrism p θ) : (∃ (S : PrismsOver p R) (α₀ : P →* S.ring) (hα : _)
    (D : DeltaLogStructure p α₀), Nonempty (split (θ := θ) S α₀ hα D ≅ X)) ↔ ∃ s : P →* X.monoid, ∀ q, X.proj (s q) = q := by
  refine ⟨fun ⟨S, α₀, hα, D, ⟨e⟩⟩ ↦ ⟨(Hom.monoidHom e.hom).comp (.inl _ _), fun q ↦ Hom.proj_monoidHom e.hom (q, 1)⟩,
    fun ⟨s, hs⟩ ↦ ?_⟩
  have hα (q : P) : Ideal.Quotient.mk X.base.ideal (X.str.comp s q) = X.base.chart θ q :=
    (X.isLiftChart.apply_eq (s q)).symm.trans (congrArg (X.base.chart θ) (hs q))
  obtain ⟨e, -⟩ := X.exists_iso_of_section hs hα (D := .ofLogPair (X.deltaLogStructure.toLogPair.comp s) rfl) rfl
  exact ⟨_, _, _, _, ⟨e⟩⟩

end Split

end ChartedLogPrism

/-! ### Charts by coordinates -/

section Correction

variable {A : Type*} [CommRing A] [DeltaRing p A]

/-- If `p` is regular, `δ_log t = d` is a condition for `w = 1 + p * d` (`proofs.md`, 6.8 (d)). -/
theorem pow_mul_eq_delta_iff (hp : IsRegular (p : A)) {t d : A} :
    t ^ p * d = DeltaRing.delta p t ↔ DeltaRing.frobenius p A t = t ^ p * (1 + p * d) := by
  rw [DeltaRing.frobenius_apply, ← hp.left.eq_iff]
  constructor <;> intro h <;> linear_combination -h

/-- If `p` is regular, the condition on `d` for a map of log prisms is a condition for `w = 1 + p * d` (`proofs.md`, 6.8 (d)). -/
theorem mul_pow_eq_iff (hp : IsRegular (p : A)) {d d' : A} (v : Aˣ) :
    d = d' + (DeltaLogStructure.units p A).deltaLog v + p * d' * (DeltaLogStructure.units p A).deltaLog v ↔
      (1 + p * d) * (v : A) ^ p = (1 + p * d') * DeltaRing.frobenius p A v := by
  have h1 : DeltaRing.frobenius p A v = (v : A) ^ p * (1 + p * (DeltaLogStructure.units p A).deltaLog v) :=
    (pow_mul_eq_delta_iff hp).mp ((DeltaLogStructure.units p A).pow_mul_deltaLog v)
  rw [← hp.left.eq_iff, h1, ← (v.isUnit.pow p).mul_left_inj]
  constructor <;> intro h <;> linear_combination h

end Correction

section Coordinates

variable {J : Type u} (p)

/-- A **log prism with coordinates**: a bounded prism `(A, I)` over `R` with lifts `t j` of the elements `x j` of `R`, and elements
`d j` with `t j ^ p * d j = δ (t j)`. If `A` has no `p`-torsion, `d j` is determined by `w j = 1 + p * d j`, which satisfies
`φ (t j) = t j ^ p * w j`. -/
structure CoordLogPrism (x : J → R) where
  /-- The prism over `R`. -/
  base : PrismsOver p R
  /-- The lifts of the coordinates. -/
  t : J → base.ring
  /-- The values of `δ_log`. -/
  d : J → base.ring
  mk_t (j : J) : Ideal.Quotient.mk base.ideal (t j) = base.structureMap (x j)
  pow_mul_d (j : J) : t j ^ p * d j = DeltaRing.delta p (t j)

namespace CoordLogPrism

variable {p} {x : J → R}

/-- The homomorphism `ℕ ^ J → R(A)` with `e j ↦ (t j, d j)`. -/
noncomputable def pair (X : CoordLogPrism p x) : Multiplicative (J →₀ ℕ) →* LogPair p X.base.ring :=
  coordChart fun j ↦ ⟨X.t j, X.d j, X.pow_mul_d j⟩

@[simp] theorem pair_coord (X : CoordLogPrism p x) (j : J) : X.pair (coord j) = ⟨X.t j, X.d j, X.pow_mul_d j⟩ := coordChart_coord _ j

theorem mk_pair (X : CoordLogPrism p x) (q : Multiplicative (J →₀ ℕ)) :
    Ideal.Quotient.mk X.base.ideal ((LogPair.proj p X.base.ring).comp X.pair q) = X.base.chart (coordChart x) q :=
  DFunLike.congr_fun (f := (Ideal.Quotient.mk X.base.ideal : X.base.ring →* X.base.ring ⧸ X.base.ideal).comp
    ((LogPair.proj p X.base.ring).comp X.pair)) (g := X.base.chart (coordChart x))
    (coordChart_hom_ext fun j ↦ by simp [pair, X.mk_t]) q

/-- The log prism over the chart `ℕ ^ J → R` of a log prism with coordinates. -/
noncomputable def toCharted (X : CoordLogPrism p x) : ChartedLogPrism p (coordChart x : _ →* R) :=
  .split X.base ((LogPair.proj p X.base.ring).comp X.pair) X.mk_pair (.ofLogPair X.pair rfl)

/-- Maps of log prisms with coordinates are the maps of the log prisms over the chart. They are described in `homEquiv`. -/
noncomputable instance : Category (CoordLogPrism p x) := inferInstanceAs (Category (InducedCategory _ toCharted))

variable (p x) in
/-- The functor to log prisms over the chart `ℕ ^ J → R`. -/
noncomputable def functor : CoordLogPrism p x ⥤ ChartedLogPrism p (coordChart x : _ →* R) := inducedFunctor _

/-- **Every log prism over a chart by coordinates is given by coordinates** (`proofs.md`, 6.8 (c)), with the same prism over `R`. -/
theorem exists_iso (X : ChartedLogPrism p (coordChart x : _ →* R)) : ∃ Y : CoordLogPrism p x, Y.base = X.base ∧ Nonempty (Y.toCharted ≅ X) := by
  choose m hm using fun j ↦ X.isLiftChart.surjective (coord j)
  have hs (q) : X.proj (coordChart m q) = q := DFunLike.congr_fun (f := X.proj.comp (coordChart m)) (g := .id _)
    (coordChart_hom_ext fun j ↦ by simp [hm]) q
  let Y : CoordLogPrism p x :=
    { base := X.base
      t := fun j ↦ X.str (m j)
      d := fun j ↦ X.deltaLogStructure.deltaLog (m j)
      mk_t := fun j ↦ (X.isLiftChart.apply_eq (m j)).symm.trans (by simp [hm])
      pow_mul_d := fun j ↦ X.deltaLogStructure.pow_mul_deltaLog (m j) }
  obtain ⟨e, -⟩ := X.exists_iso_of_section hs Y.mk_pair (D := .ofLogPair Y.pair rfl)
    (coordChart_hom_ext (f := X.deltaLogStructure.toLogPair.comp (coordChart m)) (g := Y.pair) fun j ↦
      (congrArg X.deltaLogStructure.toLogPair (coordChart_coord m j)).trans (Y.pair_coord j).symm)
  exact ⟨Y, rfl, ⟨e⟩⟩

instance isEquivalence_functor : (functor p x).IsEquivalence where
  faithful := inferInstanceAs (inducedFunctor _).Faithful
  full := inferInstanceAs (inducedFunctor _).Full
  essSurj := ⟨fun X ↦ let ⟨Y, _, e⟩ := exists_iso X; ⟨Y, e⟩⟩

variable (p x) in
/-- The equivalence of log prisms with coordinates and log prisms over the chart `ℕ ^ J → R`. -/
noncomputable def equivalence : CoordLogPrism p x ≌ ChartedLogPrism p (coordChart x : _ →* R) := (functor p x).asEquivalence

variable {X Y Z : CoordLogPrism p x}

/-- **Maps of log prisms with coordinates** (`proofs.md`, 6.8 (c)): a map `g` of prisms over `R` and elements `v j` of `1 + I'` with
`g (t j) = t' j * v j` and `g (d j) = d' j + e j + p * d' j * e j`, where `e j = δ_log (v j)` is `δ (v j) * v j ^ (-p)`. -/
noncomputable def homEquiv : (X ⟶ Y) ≃ {f : (X.base ⟶ Y.base) × (J → oneAddUnits Y.base.ideal) // ∀ j,
    PrismsOver.ringHom f.1 (X.t j) = Y.t j * (f.2 j : Y.base.ringˣ) ∧
      PrismsOver.ringHom f.1 (X.d j) = Y.d j + (DeltaLogStructure.units p Y.base.ring).deltaLog (f.2 j) +
        p * Y.d j * (DeltaLogStructure.units p Y.base.ring).deltaLog (f.2 j)} :=
  (InducedCategory.homEquiv.trans (ChartedLogPrism.splitHomEquiv X.mk_pair Y.toCharted)).trans
    { toFun := fun f ↦ ⟨(f.1.1, fun j ↦ (f.1.2 (coord j)).2), fun j ↦ by
        have h1 : f.1.2 (coord j) = (coord j, (f.1.2 (coord j)).2) := Prod.ext (f.2.1 _) rfl
        have h2 : Y.pair (coord j) * DeltaLogStructure.unitsPair p Y.base.ring ((f.1.2 (coord j)).2 : Y.base.ringˣ) =
            LogPair.map (PrismsOver.ringHom f.1.1) (PrismsOver.map_delta f.1.1) (X.pair (coord j)) :=
          (congrArg Y.toCharted.deltaLogStructure.toLogPair h1).symm.trans (DFunLike.congr_fun f.2.2 (coord j))
        rw [pair_coord, pair_coord] at h2
        exact ⟨(congrArg LogPair.fst h2).symm, (congrArg LogPair.snd h2).symm⟩⟩
      invFun := fun f ↦ ⟨(f.1.1, (MonoidHom.id _).prod (coordChart f.1.2)), fun _ ↦ rfl, coordChart_hom_ext fun j ↦ by
        have h2 : Y.pair (coord j) * DeltaLogStructure.unitsPair p Y.base.ring (coordChart f.1.2 (coord j) : Y.base.ringˣ) =
            LogPair.map (PrismsOver.ringHom f.1.1) (PrismsOver.map_delta f.1.1) (X.pair (coord j)) := by
          rw [pair_coord, pair_coord, coordChart_coord]
          exact LogPair.ext (f.2 j).1.symm (f.2 j).2.symm
        exact h2⟩
      left_inv := fun f ↦ Subtype.ext (Prod.ext rfl (coordChart_hom_ext fun j ↦ Prod.ext (f.2.1 _).symm (coordChart_coord _ j)))
      right_inv := fun f ↦ Subtype.ext (Prod.ext rfl (funext fun j ↦ coordChart_coord _ j)) }

theorem hom_ext {f g : X ⟶ Y} (h : (homEquiv f).1.1 = (homEquiv g).1.1) (h' : ∀ j, (homEquiv f).1.2 j = (homEquiv g).1.2 j) : f = g :=
  homEquiv.injective (Subtype.ext (Prod.ext h (funext h')))

theorem homEquiv_id_base : (homEquiv (𝟙 X)).1.1 = 𝟙 X.base := rfl

theorem homEquiv_id (j : J) : (homEquiv (𝟙 X)).1.2 j = 1 := rfl

theorem homEquiv_comp_base (f : X ⟶ Y) (g : Y ⟶ Z) : (homEquiv (f ≫ g)).1.1 = (homEquiv f).1.1 ≫ (homEquiv g).1.1 := rfl

/-- The composite of `(g, v)` and `(g', v')` is `(g' ∘ g, v' * g' v)` (`proofs.md`, 6.8 (b)). -/
theorem homEquiv_comp (f : X ⟶ Y) (g : Y ⟶ Z) (j : J) : (homEquiv (f ≫ g)).1.2 j = (homEquiv g).1.2 j *
    oneAddUnitsMap _ (PrismsOver.ideal_le_comap (homEquiv g).1.1) ((homEquiv f).1.2 j) := by
  let F : Multiplicative (J →₀ ℕ) × oneAddUnits X.base.ideal →* Multiplicative (J →₀ ℕ) × oneAddUnits Y.base.ideal :=
    ChartedLogPrism.Hom.monoidHom f.hom
  let G : Multiplicative (J →₀ ℕ) × oneAddUnits Y.base.ideal →* Multiplicative (J →₀ ℕ) × oneAddUnits Z.base.ideal :=
    ChartedLogPrism.Hom.monoidHom g.hom
  let v := (homEquiv f).1.2 j
  have h1 : F (coord j, 1) = (coord j, 1) * (1, v) :=
    Prod.ext ((ChartedLogPrism.Hom.proj_monoidHom f.hom (coord j, 1)).trans (mul_one _).symm) (one_mul v).symm
  have h2 : G (1, v) = (1, oneAddUnitsMap _ (PrismsOver.ideal_le_comap (homEquiv g).1.1) v) := by
    have h3 := Y.toCharted.isLiftChart.hom_unitHom Z.toCharted.isLiftChart (PrismsOver.ideal_le_comap (homEquiv g).1.1)
      (ChartedLogPrism.Hom.str_monoidHom g.hom) (ChartedLogPrism.Hom.proj_monoidHom g.hom) v
    exact (congrArg G (ChartedLogPrism.unitHom_split _ v).symm).trans (h3.trans (ChartedLogPrism.unitHom_split _ _))
  change (G (F (coord j, 1))).2 = _
  rw [h1, map_mul, h2]
  rfl

/-- A map is an isomorphism if and only if its map of prisms over `R` is one. -/
theorem isIso_iff (f : X ⟶ Y) : IsIso f ↔ IsIso (homEquiv f).1.1 :=
  (isIso_iff_of_reflects_iso f (functor p x)).symm.trans (ChartedLogPrism.isIso_iff _)

end CoordLogPrism

end Coordinates

end TauCeti
