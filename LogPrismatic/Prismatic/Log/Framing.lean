/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.Split
public import LogPrismatic.DeltaRing.Log.RankOne

/-!
# Framings of log prisms over a chart

Let `P → R` be a chart and `(x j)` a family of elements of `R`, the coordinates without log structure. A framing of a log prism
`(A, I, M)` over the chart consists of a section `P → M` with `δ_log = 0` and of lifts `t j` of the `x j` to `A` with `δ(t j) = 0`. A
framed log prism is one with a universal framing. This is `proofs.md`, 7.5.

## Main definitions

* `TauCeti.ChartedLogPrism.Framing x Y`: the framings of `Y`, and `Framing.map`.
* `TauCeti.ChartedLogPrism.IsFramed σ`: the framing `σ` is universal, and the ideal of the prism is principal.
* `TauCeti.ChartedLogPrism.twist`: the change of a section by a homomorphism `P → 1 + I`.
* `TauCeti.ChartedLogPrism.rankOneCoeff`: the coefficients `c j` of the equation `δ(v j) = c j * (v j) ^ p`.

## Main results

* `TauCeti.ChartedLogPrism.existsUnique_twist`: two sections differ by a homomorphism `P → 1 + I`.
* `TauCeti.ChartedLogPrism.deltaLog_twist_eq_zero_iff`: when a changed section has `δ_log = 0`.
* `TauCeti.ChartedLogPrism.isFramed_iff`: framed log prisms in terms of maps of prisms over `R`.

## Tau Ceti

There is no exact counterpart on the roadmaps. The nearest item is PrismaticCohomologyPartIV, §8.9.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti.ChartedLogPrism

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R}

/-- The ideal of the prism of `X` is principal. -/
abbrev IsOrientable (X : ChartedLogPrism p θ) : Prop := X.base.right.prism.IsOrientable

theorem natCast_mem_jacobson (X : ChartedLogPrism p θ) : (p : X.base.ring) ∈ Ring.jacobson X.base.ring :=
  X.base.right.prism.natCast_mem_jacobson

/-! ### Sections -/

section Twist

variable {X Y : ChartedLogPrism p θ}

/-- The section `q ↦ v q * s q`, for a homomorphism `v : P → 1 + I`. -/
noncomputable def twist (s : P →* X.monoid) (v : P →* oneAddUnits X.base.ideal) : P →* X.monoid := X.isLiftChart.unitHom.comp v * s

theorem twist_apply (s : P →* X.monoid) (v : P →* oneAddUnits X.base.ideal) (q : P) :
    twist s v q = X.isLiftChart.unitHom (v q) * s q := rfl

theorem proj_twist {s : P →* X.monoid} (hs : ∀ q, X.proj (s q) = q) (v : P →* oneAddUnits X.base.ideal) (q : P) :
    X.proj (twist s v q) = q := by rw [twist_apply, map_mul, IsLiftChart.proj_unitHom, one_mul, hs]

/-- **Two sections differ by a homomorphism** `P → 1 + I` (`proofs.md`, 7.5(a)). -/
theorem existsUnique_twist {s s' : P →* X.monoid} (hs : ∀ q, X.proj (s q) = q) (hs' : ∀ q, X.proj (s' q) = q) :
    ∃! v : P →* oneAddUnits X.base.ideal, twist s v = s' := by
  choose v hv using fun q ↦ X.isLiftChart.exists_unitHom_mul X.base.ideal_le_jacobson ((hs q).trans (hs' q).symm)
  refine ⟨⟨⟨v, ?_⟩, fun q q' ↦ ?_⟩, MonoidHom.ext fun q ↦ (hv q).symm, fun w hw ↦ MonoidHom.ext fun q ↦ ?_⟩
  · exact X.isLiftChart.unitHom_mul_injective (m := s 1) (by rw [← hv, map_one, map_one, map_one, one_mul])
  · refine X.isLiftChart.unitHom_mul_injective (m := s (q * q')) ?_
    change X.isLiftChart.unitHom (v (q * q')) * _ = X.isLiftChart.unitHom (v q * v q') * _
    rw [← hv, map_mul, map_mul, map_mul, hv q, hv q', mul_mul_mul_comm]
  · exact X.isLiftChart.unitHom_mul_injective (m := s q) ((DFunLike.congr_fun hw q).trans (hv q))

theorem monoidHom_twist (f : X ⟶ Y) (s : P →* X.monoid) (v : P →* oneAddUnits X.base.ideal) :
    (Hom.monoidHom f).comp (twist s v) =
      twist ((Hom.monoidHom f).comp s) ((oneAddUnitsMap _ (PrismsOver.ideal_le_comap (Hom.base f))).comp v) := by
  refine MonoidHom.ext fun q ↦ ?_
  change Hom.monoidHom f (_ * _) = _ * _
  rw [map_mul]
  exact congrArg (· * _) (X.isLiftChart.hom_unitHom Y.isLiftChart (PrismsOver.ideal_le_comap (Hom.base f))
    (Hom.str_monoidHom f) (Hom.proj_monoidHom f) (v q))

variable {N : Type*} (b : GroupBasis P N)

/-- The coefficients `c j` of the equation `δ(v j) = c j * (v j) ^ p` for the homomorphisms `v` that change `s` to a section with
`δ_log = 0`. -/
noncomputable def rankOneCoeff (s : P →* X.monoid) (j : N) : X.base.ring :=
  (b.value ((X.deltaLogStructure.toStar X.natCast_mem_jacobson).comp s) j)⁻¹.val

/-- **Sections with `δ_log = 0`**, for changes of a section `s` by homomorphisms `P → Q → 1 + I`. The values of `δ_log` on `s` have to come
from a homomorphism `c` on `Q`. For `Q = P` this is no condition, and for a quotient `Q` of `P` by `P₀` it says that `s` has `δ_log = 0` on
`P₀`. -/
theorem deltaLog_twist_comp_eq_zero_iff {Q : Type u} [CommMonoid Q] (b : GroupBasis Q N) {π : P →* Q}
    (hπ : ∀ {G : Type u} [CommGroup G] {w w' : Q →* G}, w.comp π = w'.comp π → w = w') (s : P →* X.monoid)
    {c : Q →* StarGroup X.base.ring X.natCast_mem_jacobson} (hc : c.comp π = (X.deltaLogStructure.toStar X.natCast_mem_jacobson).comp s)
    (v : Q →* oneAddUnits X.base.ideal) :
    (∀ q, X.deltaLogStructure.deltaLog (twist s (v.comp π) q) = 0) ↔
      ∀ j, DeltaRing.delta p ((b.value v j : oneAddUnits X.base.ideal) : X.base.ringˣ).val =
        (b.value c j)⁻¹.val * ((b.value v j : oneAddUnits X.base.ideal) : X.base.ringˣ).val ^ p := by
  let D := X.deltaLogStructure.toStar X.natCast_mem_jacobson
  let L : oneAddUnits X.base.ideal →* StarGroup X.base.ring X.natCast_mem_jacobson :=
    ((DeltaLogStructure.units p X.base.ring).toStar _).comp (oneAddUnits X.base.ideal).subtype
  have hL (u : oneAddUnits X.base.ideal) : D (X.isLiftChart.unitHom u) = L u :=
    StarGroup.ext (X.deltaLogStructure.deltaLog_eq_deltaLog_units (X.isLiftChart.apply_unitHom u))
  have h1 : (∀ q, X.deltaLogStructure.deltaLog (twist s (v.comp π) q) = 0) ↔ L.comp v * c = 1 := by
    have h3 (q : P) : D (twist s (v.comp π) q) = (L.comp v * c) (π q) := by
      change D (_ * _) = L (v (π q)) * c (π q)
      rw [map_mul]
      exact congrArg₂ _ (hL _) (DFunLike.congr_fun hc q).symm
    refine ⟨fun h ↦ hπ (MonoidHom.ext fun q ↦ (h3 q).symm.trans (StarGroup.ext (h q))), fun h q ↦ ?_⟩
    exact congrArg StarGroup.val ((h3 q).trans (DFunLike.congr_fun h (π q)))
  rw [h1]
  have h2 (j : N) : b.value (L.comp v * c) j = b.value (1 : Q →* _) j ↔
      DeltaRing.delta p ((b.value v j : oneAddUnits X.base.ideal) : X.base.ringˣ).val =
        (b.value c j)⁻¹.val * ((b.value v j : oneAddUnits X.base.ideal) : X.base.ringˣ).val ^ p := by
    rw [b.value_mul, b.value_one, b.value_comp, mul_eq_one_iff_eq_inv, StarGroup.ext_iff]
    change (DeltaLogStructure.units p X.base.ring).deltaLog _ = _ ↔ _
    rw [← ((((b.value v j : oneAddUnits X.base.ideal) : X.base.ringˣ).isUnit).pow p).mul_right_inj, mul_comm (b.value c j)⁻¹.val]
    exact Eq.congr_left ((DeltaLogStructure.units p X.base.ring).pow_mul_deltaLog ((b.value v j : oneAddUnits X.base.ideal) : X.base.ringˣ))
  exact ⟨fun h j ↦ (h2 j).mp (by rw [h]), fun h ↦ b.hom_ext fun j ↦ (h2 j).mpr (h j)⟩

/-- **Sections with `δ_log = 0`** (`proofs.md`, 7.5(b)). -/
theorem deltaLog_twist_eq_zero_iff (s : P →* X.monoid) (v : P →* oneAddUnits X.base.ideal) :
    (∀ q, X.deltaLogStructure.deltaLog (twist s v q) = 0) ↔ ∀ j, DeltaRing.delta p ((b.value v j : oneAddUnits X.base.ideal) : X.base.ringˣ).val =
      rankOneCoeff b s j * ((b.value v j : oneAddUnits X.base.ideal) : X.base.ringˣ).val ^ p :=
  deltaLog_twist_comp_eq_zero_iff b (π := .id P) (fun h ↦ h) s rfl v

/-- The homomorphism `P → (A, ∗)` given by `δ_log` of a section, for the image of the section. -/
theorem toStar_comp_monoidHom (f : X ⟶ Y) (s : P →* X.monoid) :
    (Y.deltaLogStructure.toStar Y.natCast_mem_jacobson).comp ((Hom.monoidHom f).comp s) =
      (StarGroup.map (PrismsOver.ringHom (Hom.base f))).comp ((X.deltaLogStructure.toStar X.natCast_mem_jacobson).comp s) :=
  MonoidHom.ext fun _ ↦ StarGroup.ext (Hom.deltaLog_monoidHom f _)

theorem rankOneCoeff_comp (f : X ⟶ Y) (s : P →* X.monoid) (j : N) :
    rankOneCoeff b ((Hom.monoidHom f).comp s) j = PrismsOver.ringHom (Hom.base f) (rankOneCoeff b s j) := by
  rw [rankOneCoeff, toStar_comp_monoidHom f, b.value_comp, ← map_inv]
  rfl

end Twist

/-- **Maps out of a log prism with a section** `s : P → M`: a map of prisms over `R` and a section of the target, compatible with the
structure maps and with `δ_log`. -/
theorem existsUnique_hom_of_section {X Y : ChartedLogPrism p θ} {s : P →* X.monoid} (hs : ∀ q, X.proj (s q) = q) (g : X.base ⟶ Y.base)
    {s' : P →* Y.monoid} (hs' : ∀ q, Y.proj (s' q) = q) (h : ∀ q, Y.str (s' q) = PrismsOver.ringHom g (X.str (s q)))
    (h' : ∀ q, Y.deltaLogStructure.deltaLog (s' q) = PrismsOver.ringHom g (X.deltaLogStructure.deltaLog (s q))) :
    ∃! f : X ⟶ Y, Hom.base f = g ∧ (Hom.monoidHom f).comp s = s' := by
  refine existsUnique_of_exists_of_unique ?_ fun f f' ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ hom_ext (h1.trans h3.symm) (MonoidHom.ext fun m ↦ ?_)
  · have hα (q : P) : Ideal.Quotient.mk X.base.ideal (X.str.comp s q) = X.base.chart θ q :=
      (X.isLiftChart.apply_eq (s q)).symm.trans (congrArg (X.base.chart θ) (hs q))
    obtain ⟨e, he, he'⟩ := X.exists_iso_of_section hs hα (D := .ofLogPair (X.deltaLogStructure.toLogPair.comp s) rfl) rfl
    let f := (splitHomEquiv hα (D := .ofLogPair (X.deltaLogStructure.toLogPair.comp s) rfl) Y).symm
      ⟨(g, s'), hs', MonoidHom.ext fun q ↦ LogPair.ext (h q) (h' q)⟩
    refine ⟨e.inv ≫ f, ?_, MonoidHom.ext fun q ↦ ?_⟩
    · have h1 : Hom.base e.inv = 𝟙 X.base := by
        have h2 : Hom.base e.hom ≫ Hom.base e.inv = 𝟙 _ := congrArg Hom.base e.hom_inv_id
        rw [he] at h2
        exact (Category.id_comp _).symm.trans h2
      change Hom.base e.inv ≫ Hom.base f = g
      rw [h1]
      exact Category.id_comp _
    · change Hom.monoidHom f (Hom.monoidHom e.inv (s q)) = s' q
      have h1 : Hom.monoidHom e.inv (Hom.monoidHom e.hom (q, 1)) = (q, 1) :=
        DFunLike.congr_fun (congrArg Hom.monoidHom e.hom_inv_id) _
      rw [← he', h1]
      exact monoidHom_splitHomEquiv_symm hα Y _ q
  · obtain ⟨u, hu⟩ := X.isLiftChart.exists_unitHom_mul X.base.ideal_le_jacobson (hs (X.proj m))
    have h5 (k : X ⟶ Y) (hk : Hom.base k = g) : Hom.monoidHom k (X.isLiftChart.unitHom u) =
        Y.isLiftChart.unitHom (oneAddUnitsMap _ (PrismsOver.ideal_le_comap g) u) := by
      subst hk
      exact X.isLiftChart.hom_unitHom Y.isLiftChart _ (Hom.str_monoidHom k) (Hom.proj_monoidHom k) u
    rw [hu, map_mul, map_mul, h5 f h1, h5 f' h3]
    exact congrArg _ (DFunLike.congr_fun (h2.trans h4.symm) _)

/-! ### Framings -/

variable {N' : Type*}

/-- **A framing** of a log prism over a chart, for the coordinates `x j` without log structure (`proofs.md`, 7.5). -/
@[ext]
structure Framing (x : N' → R) (Y : ChartedLogPrism p θ) where
  /-- The section `P → M`. -/
  sec : P →* Y.monoid
  /-- The lifts of the coordinates `x j`. -/
  coord : N' → Y.base.ring
  proj_sec (q : P) : Y.proj (sec q) = q
  deltaLog_sec (q : P) : Y.deltaLogStructure.deltaLog (sec q) = 0
  mk_coord (j : N') : Ideal.Quotient.mk Y.base.ideal (coord j) = Y.base.structureMap (x j)
  delta_coord (j : N') : DeltaRing.delta p (coord j) = 0

variable {x : N' → R} {X Y Z : ChartedLogPrism p θ}

namespace Framing

theorem mk_str (σ : Framing x X) (q : P) : Ideal.Quotient.mk X.base.ideal (X.str (σ.sec q)) = X.base.structureMap (θ q) := by
  rw [← X.isLiftChart.apply_eq, σ.proj_sec]
  rfl

theorem delta_str (σ : Framing x X) (q : P) : DeltaRing.delta p (X.str (σ.sec q)) = 0 := by
  rw [← X.deltaLogStructure.pow_mul_deltaLog, σ.deltaLog_sec, mul_zero]

/-- The image of a framing under a map. -/
@[simps]
def map (σ : Framing x X) (f : X ⟶ Y) : Framing x Y where
  sec := (Hom.monoidHom f).comp σ.sec
  coord j := PrismsOver.ringHom (Hom.base f) (σ.coord j)
  proj_sec q := (Hom.proj_monoidHom f _).trans (σ.proj_sec q)
  deltaLog_sec q := (Hom.deltaLog_monoidHom f _).trans (by rw [σ.deltaLog_sec, map_zero])
  mk_coord j := by
    rw [← PrismsOver.quotientMap_structureMap (Hom.base f), ← σ.mk_coord]
    rfl
  delta_coord j := by rw [← PrismsOver.map_delta, σ.delta_coord, map_zero]

theorem map_id (σ : Framing x X) : σ.map (𝟙 X) = σ :=
  Framing.ext rfl (funext fun _ ↦ RingHom.congr_fun (PrismsOver.ringHom_id _) _)

theorem map_comp (σ : Framing x X) (f : X ⟶ Y) (g : Y ⟶ Z) : σ.map (f ≫ g) = (σ.map f).map g :=
  Framing.ext rfl (funext fun _ ↦ RingHom.congr_fun (PrismsOver.ringHom_comp (Hom.base f) (Hom.base g)) _)

end Framing

/-- **Framed log prisms**: the framing `σ` is universal, and the ideal of the prism is principal (`proofs.md`, 7.5). -/
structure IsFramed (σ : Framing x X) : Prop where
  isOrientable : X.IsOrientable
  bijective (Y : ChartedLogPrism p θ) : Function.Bijective fun f : X ⟶ Y ↦ σ.map f

/-- **Framed log prisms in terms of maps of prisms** over `R` (`proofs.md`, 7.5(c)). -/
theorem isFramed_iff (σ : Framing x X) : IsFramed σ ↔ X.IsOrientable ∧ ∀ (Y : ChartedLogPrism p θ) (τ : Framing x Y),
    ∃! g : X.base ⟶ Y.base, (∀ q, PrismsOver.ringHom g (X.str (σ.sec q)) = Y.str (τ.sec q)) ∧
      ∀ j, PrismsOver.ringHom g (σ.coord j) = τ.coord j := by
  have key {Y : ChartedLogPrism p θ} (τ : Framing x Y) (g : X.base ⟶ Y.base)
      (hg : ∀ q, PrismsOver.ringHom g (X.str (σ.sec q)) = Y.str (τ.sec q)) :=
    existsUnique_hom_of_section σ.proj_sec g τ.proj_sec (fun q ↦ (hg q).symm) fun q ↦ by rw [τ.deltaLog_sec, σ.deltaLog_sec, map_zero]
  refine ⟨fun H ↦ ⟨H.isOrientable, fun Y τ ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun Y ↦ ⟨fun f f' hf ↦ ?_, fun τ ↦ ?_⟩⟩⟩
  · obtain ⟨f, rfl⟩ := (H.bijective Y).2 τ
    refine ⟨Hom.base f, ⟨fun q ↦ (Hom.str_monoidHom f _).symm, fun _ ↦ rfl⟩, fun g ⟨h1, h2⟩ ↦ ?_⟩
    obtain ⟨f', ⟨h3, h4⟩, -⟩ := key (σ.map f) g h1
    rw [← h3, (H.bijective Y).1 (a₁ := f') (a₂ := f) (Framing.ext h4 (funext fun j ↦ by rw [← h2, ← h3]; rfl))]
  · have h3 : Hom.base f = Hom.base f' := (h2 Y (σ.map f')).unique
      ⟨fun q ↦ (Hom.str_monoidHom f _).symm.trans (congrArg Y.str (DFunLike.congr_fun (congrArg Framing.sec hf) q)),
        fun j ↦ congrFun (congrArg Framing.coord hf) j⟩ ⟨fun q ↦ (Hom.str_monoidHom f' _).symm, fun _ ↦ rfl⟩
    exact (key (σ.map f') (Hom.base f') fun q ↦ (Hom.str_monoidHom f' _).symm).unique ⟨h3, congrArg Framing.sec hf⟩ ⟨rfl, rfl⟩
  · obtain ⟨g, ⟨h3, h4⟩, -⟩ := h2 Y τ
    obtain ⟨f, ⟨h5, h6⟩, -⟩ := key τ g h3
    exact ⟨f, Framing.ext h6 (funext fun j ↦ by rw [← h4, ← h5]; rfl)⟩

end TauCeti.ChartedLogPrism
