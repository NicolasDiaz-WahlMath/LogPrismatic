/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.RelativeGroupBasis
public import LogPrismatic.Prismatic.Log.RelativeSite

/-!
# Relative framings

Let `(R₀, P₀) → (R, P)` be a map of charts such that `P₀^gp → P^gp` is injective with a free cokernel, and let `B` be a log prism over
`(R₀, P₀)` with a section `s₀ : P₀ → M_B` such that `δ_log = 0` on its image. A framing of a log prism over `(R, P)` with a map from `B` is
*relative* if its section extends the image of `s₀`. We show that universal relative framings have the properties of universal framings in
the absolute case, so that they are Čech objects and compute cohomology (`proofs.md`, 10.9).

## Main definitions

* `TauCeti.RelativeLogPrism.baseSec s₀ X`: the image of `s₀` in the monoid of `X`.
* `TauCeti.RelativeLogPrism.IsRelative s₀ σ`: the framing `σ` of `X` is relative.
* `TauCeti.RelativeLogPrism.IsFramed s₀ σ`: the relative framing `σ` is universal.

## Main results

* `TauCeti.RelativeLogPrism.exists_universalFraming`: the universal cover with a relative framing.
* `TauCeti.RelativeLogPrism.IsFramed.isCechObject`, `TauCeti.RelativeLogPrism.IsFramed.cohomologyEquiv`: **the cohomology of the relative site**.
* `TauCeti.RelativeLogPrism.exists_isFramed`: a framed log prism over `(R, P)` is a relative framed log prism over a framed `B`.

## Tau Ceti

Roadmap PrismaticCohomology, Part IV, §§8.18 to 8.20.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti.RelativeLogPrism

open ChartedLogPrism (Framing twist twist_apply Hom framingBase twistPoly framingFamily)

variable {p : ℕ} [Fact p.Prime] {R₀ R : CommRingCat.{u}} {P₀ P : Type u} [CommMonoid P₀] [CommMonoid P] {θ₀ : P₀ →* R₀} {θ : P →* R}
  {r : R₀ ⟶ R} {j : P₀ →* P} {w : θ.comp j = (r.hom : R₀ →* R).comp θ₀} {B : ChartedLogPrism p θ₀} (s₀ : P₀ →* B.monoid) {N N' : Type u}
  {x : N' → R}

/-- The image of a section `s₀ : P₀ → M_B` in the monoid of an object. -/
def baseSec (X : RelativeLogPrism w B) : P₀ →* X.right.monoid :=
  ((MonoidHom.fst _ _).comp (IsLiftChart.fiberProduct X.right.proj j).subtype).comp ((Hom.monoidHom X.hom).comp s₀)

variable {s₀}

theorem proj_baseSec (hs₀ : ∀ q, B.proj (s₀ q) = q) (X : RelativeLogPrism w B) (q : P₀) : X.right.proj (baseSec s₀ X q) = j q :=
  (Hom.monoidHom X.hom (s₀ q)).2.trans (congrArg j ((Hom.proj_monoidHom X.hom (s₀ q)).trans (hs₀ q)))

theorem deltaLog_baseSec (hs₀ : ∀ q, B.deltaLogStructure.deltaLog (s₀ q) = 0) (X : RelativeLogPrism w B) (q : P₀) :
    X.right.deltaLogStructure.deltaLog (baseSec s₀ X q) = 0 :=
  (Hom.deltaLog_monoidHom X.hom (s₀ q)).trans ((congrArg _ (hs₀ q)).trans (map_zero _))

theorem monoidHom_comp_baseSec {X Y : RelativeLogPrism w B} (f : X ⟶ Y) : (Hom.monoidHom f.right).comp (baseSec s₀ X) = baseSec s₀ Y :=
  MonoidHom.ext fun q ↦ congrArg (fun k : B ⟶ (ChartedLogPrism.restrict w).obj Y.right ↦ (Hom.monoidHom k (s₀ q)).1.1) (StructuredArrow.w f)

variable (s₀) in
/-- **Relative framings** (`proofs.md`, 10.9): the section extends the image of `s₀`. -/
def IsRelative {X : RelativeLogPrism w B} (σ : Framing x X.right) : Prop := σ.sec.comp j = baseSec s₀ X

theorem IsRelative.map {X Y : RelativeLogPrism w B} {σ : Framing x X.right} (hσ : IsRelative s₀ σ) (f : X ⟶ Y) :
    IsRelative s₀ (σ.map f.right) := by
  rw [IsRelative, Framing.map_sec, MonoidHom.comp_assoc, hσ, monoidHom_comp_baseSec]

variable (s₀) in
/-- **Relative framed log prisms**: the relative framing `σ` is universal, and the ideal of the prism is principal (`proofs.md`, 10.9). -/
structure IsFramed {X : RelativeLogPrism w B} (σ : Framing x X.right) : Prop where
  isOrientable : X.right.IsOrientable
  isRelative : IsRelative s₀ σ
  existsUnique (Y : RelativeLogPrism w B) (τ : Framing x Y.right) (hτ : IsRelative s₀ τ) : ∃! f : X ⟶ Y, σ.map f.right = τ

section Universal

variable (b : RelativeGroupBasis j N) (hs₀ : ∀ q, B.proj (s₀ q) = q)

/-- **The universal cover with a relative framing**, for a given section `s` that extends the image of `s₀` and lifts `a j` of the
coordinates (`proofs.md`, 10.9 (a)). The prism of `C` is obtained by adjoining units `v j` for the relative basis and elements `t j`. -/
theorem exists_universalFraming_of_section (Y : RelativeLogPrism w B) (hY : Y.right.IsOrientable) {s : P →* Y.right.monoid}
    (hs : ∀ q, Y.right.proj (s q) = q) (hs' : s.comp j = baseSec s₀ Y)
    {c : Multiplicative (N →₀ ℤ) →* StarGroup Y.right.base.ring Y.right.natCast_mem_jacobson}
    (hc : c.comp b.proj = (Y.right.deltaLogStructure.toStar Y.right.natCast_mem_jacobson).comp s) {a : N' → Y.right.base.ring}
    (ha : ∀ i, Ideal.Quotient.mk Y.right.base.ideal (a i) = Y.right.base.structureMap (x i)) :
    ∃ (C : RelativeLogPrism w B) (f : Y ⟶ C) (σ : Framing x C.right) (v : Multiplicative (N →₀ ℤ) →* oneAddUnits C.right.base.ideal),
      prismCover (toPrism w B) f ∧
      BoundedPrismCat.IsUniversalSolution (framingBase a) (twistPoly (.free N) c) ((toPrism w B).map f) (framingFamily (.free N) v σ.coord) ∧
      σ.sec = twist ((Hom.monoidHom f.right).comp s) (v.comp b.proj) ∧ IsRelative s₀ σ ∧
      ∀ (Z : RelativeLogPrism w B) (k : Y ⟶ Z) (τ : Framing x Z.right), IsRelative s₀ τ → ∃! l : C ⟶ Z, f ≫ l = k ∧ σ.map l.right = τ := by
  obtain ⟨C₀, f₀, σ, v, h1, h2, h3, h4⟩ := ChartedLogPrism.exists_universalFraming_of_comp (.free N) b.hom_ext Y.right hY hs hc ha
  let C : RelativeLogPrism w B := StructuredArrow.mk (Y.hom ≫ (ChartedLogPrism.restrict w).map f₀)
  let f : Y ⟶ C := StructuredArrow.homMk f₀ rfl
  refine ⟨C, f, σ, v, h1, h2, h3, ?_, fun Z k τ hτ ↦ ?_⟩
  · rw [IsRelative, ← monoidHom_comp_baseSec f, ← hs']
    refine MonoidHom.ext fun q ↦ ?_
    have h5 : b.proj (j q) = 1 := DFunLike.congr_fun b.proj_comp q
    have h6 := DFunLike.congr_fun h3 (j q)
    rw [twist_apply, MonoidHom.comp_apply, h5, map_one, map_one, one_mul] at h6
    exact h6
  have hk (q : P) : Z.right.proj ((Hom.monoidHom k.right).comp s q) = q := (Hom.proj_monoidHom k.right _).trans (hs q)
  obtain ⟨v', hv', -⟩ := ChartedLogPrism.existsUnique_twist hk τ.proj_sec
  have h5 : v'.comp j = 1 := MonoidHom.ext fun q ↦ by
    refine Z.right.isLiftChart.unitHom_mul_injective (m := Hom.monoidHom k.right (s (j q))) ?_
    change twist ((Hom.monoidHom k.right).comp s) v' (j q) = Z.right.isLiftChart.unitHom 1 * _
    rw [hv', map_one, one_mul]
    refine (DFunLike.congr_fun hτ q).trans ?_
    rw [← monoidHom_comp_baseSec k, ← hs']
    rfl
  obtain ⟨v'', rfl⟩ := b.exists_comp_proj h5
  obtain ⟨l₀, ⟨h6, h7⟩, h8⟩ := h4 Z.right k.right τ v'' hv'
  refine ⟨StructuredArrow.homMk l₀ ?_, ⟨StructuredArrow.ext _ _ h6, h7⟩, fun l ⟨h9, h10⟩ ↦
    StructuredArrow.ext _ _ (h8 l.right ⟨congrArg CommaMorphism.right h9, h10⟩)⟩
  rw [← StructuredArrow.w k, ← h6, Functor.map_comp]
  exact Category.assoc _ _ _

variable (hs₀' : ∀ q, B.deltaLogStructure.deltaLog (s₀ q) = 0) [IsCancelMul P]

include b hs₀ hs₀' in
/-- **The universal cover with a relative framing** (`proofs.md`, 10.9 (a)). -/
theorem exists_universalFraming (x : N' → R) (Y : RelativeLogPrism w B) (hY : Y.right.IsOrientable) :
    ∃ (C : RelativeLogPrism w B) (f : Y ⟶ C) (σ : Framing x C.right), prismCover (toPrism w B) f ∧ IsRelative s₀ σ ∧
      ∀ (Z : RelativeLogPrism w B) (k : Y ⟶ Z) (τ : Framing x Z.right), IsRelative s₀ τ → ∃! l : C ⟶ Z, f ≫ l = k ∧ σ.map l.right = τ := by
  obtain ⟨s, hs, hs'⟩ := Y.right.isLiftChart.exists_section_extending Y.right.base.ideal_le_jacobson b (proj_baseSec hs₀ Y)
  choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (Y.right.base.structureMap (x i))
  obtain ⟨c, hc⟩ := b.exists_comp_proj (v := (Y.right.deltaLogStructure.toStar Y.right.natCast_mem_jacobson).comp s) (by
    rw [MonoidHom.comp_assoc, hs']
    exact MonoidHom.ext fun q ↦ StarGroup.ext (deltaLog_baseSec hs₀' Y q))
  obtain ⟨C, f, σ, -, h1, -, -, h2, h3⟩ := exists_universalFraming_of_section b Y hY hs hs' hc ha
  exact ⟨C, f, σ, h1, h2, h3⟩

end Universal

namespace IsFramed

variable {S : RelativeLogPrism w B} {σ : Framing x S.right} (hS : IsFramed s₀ σ)
include hS

theorem map_injective {Y : RelativeLogPrism w B} {f g : S ⟶ Y} (h : σ.map f.right = σ.map g.right) : f = g :=
  (hS.existsUnique Y _ (hS.isRelative.map g)).unique h rfl

/-- The universal property of a cover with a relative framing, in terms of maps from `S`. -/
theorem existsUnique_desc_of_framing {Y C : RelativeLogPrism w B} {f : Y ⟶ C} {g : S ⟶ C}
    (H : ∀ (Z : RelativeLogPrism w B) (k : Y ⟶ Z) (τ : Framing x Z.right), IsRelative s₀ τ →
      ∃! l : C ⟶ Z, f ≫ l = k ∧ (σ.map g.right).map l.right = τ) (Z : RelativeLogPrism w B) (k : Y ⟶ Z) (k' : S ⟶ Z) :
    ∃! l : C ⟶ Z, f ≫ l = k ∧ g ≫ l = k' := by
  have h (l : C ⟶ Z) : (f ≫ l = k ∧ (σ.map g.right).map l.right = σ.map k'.right) ↔ (f ≫ l = k ∧ g ≫ l = k') := by
    rw [← σ.map_comp]
    exact and_congr_right' ⟨fun h ↦ hS.map_injective h, fun h ↦ congrArg (fun k : S ⟶ Z ↦ σ.map k.right) h⟩
  exact (existsUnique_congr h).mp (H Z k _ (hS.isRelative.map k'))

variable (b : RelativeGroupBasis j N) (hs₀ : ∀ q, B.proj (s₀ q) = q)
include b hs₀

omit hs₀ in
/-- **The coproduct of a relative framed log prism with an object that has a relative framing** (`proofs.md`, 10.9 (a)). Its prism is obtained
by adjoining units `v j ≡ 1` with `δ(v j) = 0` for the relative basis, and elements `t j` congruent to the given ones with `δ(t j) = 0`. -/
theorem exists_coproduct_of_framing {Y : RelativeLogPrism w B} (hY : Y.right.IsOrientable) {τ : Framing x Y.right} (hτ : IsRelative s₀ τ) :
    ∃ (C : RelativeLogPrism w B) (f : Y ⟶ C) (g : S ⟶ C) (v : Multiplicative (N →₀ ℤ) →* oneAddUnits C.right.base.ideal),
      prismCover (toPrism w B) f ∧
      BoundedPrismCat.IsUniversalSolution (framingBase τ.coord) 0 ((toPrism w B).map f) (framingFamily (.free N) v (σ.map g.right).coord) ∧
      (σ.map g.right).sec = twist (τ.map f.right).sec (v.comp b.proj) ∧
      ∀ (Z : RelativeLogPrism w B) (k : Y ⟶ Z) (k' : S ⟶ Z), ∃! l : C ⟶ Z, f ≫ l = k ∧ g ≫ l = k' := by
  obtain ⟨C, f, ρ, v, h1, h2, h3, h4, h5⟩ := exists_universalFraming_of_section b Y hY τ.proj_sec hτ (c := 1)
    (MonoidHom.ext fun q ↦ (StarGroup.ext (τ.deltaLog_sec q)).symm) τ.mk_coord
  obtain ⟨g, rfl, -⟩ := hS.existsUnique C ρ h4
  exact ⟨C, f, g, v, h1, by rwa [ChartedLogPrism.twistPoly_one] at h2, h3, hS.existsUnique_desc_of_framing h5⟩

variable (hs₀' : ∀ q, B.deltaLogStructure.deltaLog (s₀ q) = 0) [IsCancelMul P]
include hs₀'

/-- **Relative framed log prisms are Čech objects** (`proofs.md`, 10.9 (a)). -/
theorem isCechObject : IsCechObject (toPrism w B) S where
  isOrientable := hS.isOrientable
  exists_coproduct Y hY := by
    obtain ⟨C, f, ρ, h1, h2, h3⟩ := exists_universalFraming b hs₀ hs₀' x Y hY
    obtain ⟨g, rfl, -⟩ := hS.existsUnique C ρ h2
    exact ⟨C, f, g, h1, hS.existsUnique_desc_of_framing h3⟩

/-- **The cohomology of the relative site** is that of the Čech complex of a relative framed log prism (`proofs.md`, 10.9 (a)). -/
noncomputable def cohomologyEquiv (T : CoproductNerve S) {F : RelativeLogPrism w B ⥤ AddCommGrpCat.{u}} (hF : IsCoverAcyclic (toPrism w B) F)
    (n : ℕ) : (CechNerve.complex T F).homology n ≃+ Sheaf.H.{u + 1} hF.toSheaf n :=
  (hS.isCechObject b hs₀ hs₀').cohomologyEquiv (exists_isCover_isOrientable w B) T hF n

end IsFramed

/-! ### Framed log prisms over a framed base -/

/-- The framing of the restriction to `(R₀, P₀)` that is given by a framing. -/
def restrictFraming {X : ChartedLogPrism p θ} (σ : Framing x X) : Framing (PEmpty.elim : PEmpty.{u + 1} → R₀) ((ChartedLogPrism.restrict w).obj X) where
  sec := ((σ.sec.comp j).prod (.id P₀)).codRestrict _ fun q ↦ σ.proj_sec (j q)
  coord := PEmpty.elim
  proj_sec _ := rfl
  deltaLog_sec q := σ.deltaLog_sec (j q)
  mk_coord i := i.elim
  delta_coord i := i.elim

/-- **A framed log prism over `(R, P)` is a relative framed log prism over `B`**, if `B` is framed (`proofs.md`, 10.9 (b)). -/
theorem exists_isFramed {β : Framing (PEmpty.elim : PEmpty.{u + 1} → R₀) B} (hB : ChartedLogPrism.IsFramed β) {S : ChartedLogPrism p θ}
    {σ : Framing x S} (hS : ChartedLogPrism.IsFramed σ) :
    ∃ g : B ⟶ (ChartedLogPrism.restrict w).obj S, IsFramed β.sec (X := StructuredArrow.mk g) σ := by
  obtain ⟨g, hg⟩ := (hB.bijective _).2 (restrictFraming σ)
  have hg' (q : P₀) : Hom.monoidHom g (β.sec q) = (restrictFraming (w := w) σ).sec q := DFunLike.congr_fun (congrArg Framing.sec hg) q
  refine ⟨g, hS.isOrientable, MonoidHom.ext fun q ↦ (congrArg (fun m ↦ m.1.1) (hg' q)).symm, fun Y τ hτ ↦ ?_⟩
  obtain ⟨f, hf⟩ := (hS.bijective Y.right).2 τ
  refine ⟨StructuredArrow.homMk f ((hB.bijective _).1 (Framing.ext (MonoidHom.ext fun q ↦ Subtype.ext (Prod.ext ?_ ?_)) (funext fun i ↦ i.elim))),
    hf, fun f' hf' ↦ StructuredArrow.ext _ _ ((hS.bijective Y.right).1 (hf'.trans hf.symm))⟩
  · change Hom.monoidHom f (Hom.monoidHom g (β.sec q)).1.1 = baseSec β.sec Y q
    rw [hg', ← hτ, ← hf]
    rfl
  · change (Hom.monoidHom g (β.sec q)).1.2 = (Hom.monoidHom Y.hom (β.sec q)).1.2
    rw [hg']
    exact ((Hom.proj_monoidHom Y.hom (β.sec q)).trans (β.proj_sec q)).symm

end TauCeti.RelativeLogPrism
