/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.Framing
public import LogPrismatic.Prismatic.Log.ChartedSite
public import LogPrismatic.Prismatic.Adjoin.Basic
import LogPrismatic.Prismatic.Orientable

/-!
# Covers with a framing

Let `P → R` be a chart such that `P` is integral and its group completion is free, and `(x j)` a family of elements of `R`. Every log
prism over the chart whose ideal is principal has a universal cover with a framing. It is obtained by adjoining units `v j ≡ 1` and
lifts `t j` of the `x j` with prescribed `δ`. This is `proofs.md`, 7.6 (a) to (c).

## Main results

* `TauCeti.ChartedLogPrism.exists_universalFraming`: the universal cover, with a description of its prism.
* `TauCeti.ChartedLogPrism.exists_isCover_framing`: every log prism over the chart has a cover with a framing.
* `TauCeti.ChartedLogPrism.IsFramed.exists_isCover_hom`: a framed log prism maps to a cover of every object.
* `TauCeti.ChartedLogPrism.IsFramed.exists_coproduct`: the coproduct with a framed log prism.

## Tau Ceti

Roadmap PrismaticCohomologyPartIV, §§8.9 to 8.20.
-/

@[expose] public section

universe u

open CategoryTheory Polynomial

namespace TauCeti.ChartedLogPrism

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R} {N N' : Type u} (b : GroupBasis P N)

/-- The elements to which the adjoined elements are congruent: `1` for the units `v j`, and the lifts `a j` for the `t j`. -/
def framingBase {Y : ChartedLogPrism p θ} (a : N' → Y.base.ring) : N ⊕ N' → Y.base.ring := Sum.elim (fun _ ↦ 1) a

/-- The polynomials that prescribe `δ` for changes of a section by homomorphisms `P → Q → 1 + I`, see `deltaLog_twist_comp_eq_zero_iff`. -/
noncomputable def twistPoly {Q : Type u} [CommMonoid Q] (b : GroupBasis Q N) {Y : ChartedLogPrism p θ}
    (c : Q →* StarGroup Y.base.ring Y.natCast_mem_jacobson) : N ⊕ N' → Y.base.ring[X] :=
  Sum.elim (fun j ↦ C (b.value c j)⁻¹.val * X ^ p) fun _ ↦ 0

theorem twistPoly_one {Q : Type u} [CommMonoid Q] (b : GroupBasis Q N) {Y : ChartedLogPrism p θ} :
    twistPoly (N' := N') b (Y := Y) 1 = 0 := by
  funext j
  rcases j with j | j
  · change C (b.value (1 : Q →* StarGroup Y.base.ring Y.natCast_mem_jacobson) j)⁻¹.val * _ = 0
    rw [b.value_one, inv_one, StarGroup.val_one, C_0, zero_mul]
  · rfl

/-- The polynomials that prescribe `δ`: `δ(v j) = c j * (v j) ^ p` and `δ(t j) = 0`. -/
noncomputable def framingPoly {Y : ChartedLogPrism p θ} (s : P →* Y.monoid) : N ⊕ N' → Y.base.ring[X] :=
  Sum.elim (fun j ↦ C (rankOneCoeff b s j) * X ^ p) fun _ ↦ 0

/-- For a section with `δ_log = 0` all prescribed values of `δ` are `0`. -/
theorem framingPoly_eq_zero {Y : ChartedLogPrism p θ} {s : P →* Y.monoid} (hs : ∀ q, Y.deltaLogStructure.deltaLog (s q) = 0) :
    framingPoly (N' := N') b s = 0 := by
  have h : (Y.deltaLogStructure.toStar Y.natCast_mem_jacobson).comp s = 1 := MonoidHom.ext fun q ↦ StarGroup.ext (hs q)
  exact (congrArg (twistPoly b) h).trans (twistPoly_one b)

variable {x : N' → R}

/-- The family that belongs to a homomorphism `P → 1 + I` and to lifts of the coordinates `x j`. -/
def framingFamily {Q : Type u} [CommMonoid Q] (b : GroupBasis Q N) {Z : ChartedLogPrism p θ} (v : Q →* oneAddUnits Z.base.ideal) (t : N' → Z.base.ring) : N ⊕ N' → Z.base.ring :=
  Sum.elim (fun j ↦ ((b.value v j : oneAddUnits Z.base.ideal) : Z.base.ringˣ).val) t

section Quotient

variable {Q : Type u} [CommMonoid Q] (b : GroupBasis Q N) {π : P →* Q}
  (hπ : ∀ {G : Type u} [CommGroup G] {w w' : Q →* G}, w.comp π = w'.comp π → w = w')
include hπ

/-- Framings over `Y` in terms of the prescribed values of `δ`, for changes of a section by homomorphisms `P → Q → 1 + I`. -/
theorem isSolution_framingFamily_comp_iff {Y Z : ChartedLogPrism p θ} (k : Y ⟶ Z) (s : P →* Y.monoid)
    {c : Q →* StarGroup Y.base.ring Y.natCast_mem_jacobson} (hc : c.comp π = (Y.deltaLogStructure.toStar Y.natCast_mem_jacobson).comp s)
    {a : N' → Y.base.ring} (ha : ∀ j, Ideal.Quotient.mk Y.base.ideal (a j) = Y.base.structureMap (x j)) (v : Q →* oneAddUnits Z.base.ideal)
    (t : N' → Z.base.ring) :
    BoundedPrismCat.IsSolution (framingBase a) (twistPoly b c) ((toPrism p θ).map k) (framingFamily b v t) ↔
      (∀ q, Z.deltaLogStructure.deltaLog (twist ((Hom.monoidHom k).comp s) (v.comp π) q) = 0) ∧
      (∀ j, Ideal.Quotient.mk Z.base.ideal (t j) = Z.base.structureMap (x j)) ∧ ∀ j, DeltaRing.delta p (t j) = 0 := by
  have h1 (j : N') : Z.base.structureMap (x j) = Ideal.Quotient.mk Z.base.ideal (PrismsOver.ringHom (Hom.base k) (a j)) := by
    rw [← PrismsOver.quotientMap_structureMap (Hom.base k), ← ha]
    rfl
  have he (g : Y.base.ring →+* Z.base.ring) (c : Y.base.ring) (z : Z.base.ring) : (C c * X ^ p).eval₂ g z = g c * z ^ p := by simp
  let c' : Q →* StarGroup Z.base.ring Z.natCast_mem_jacobson := (StarGroup.map (PrismsOver.ringHom (Hom.base k))).comp c
  have hc' : c'.comp π = (Z.deltaLogStructure.toStar Z.natCast_mem_jacobson).comp ((Hom.monoidHom k).comp s) := by
    rw [toStar_comp_monoidHom, ← hc]
    rfl
  have hv (j : N) : (b.value c' j)⁻¹.val = PrismsOver.ringHom (Hom.base k) (b.value c j)⁻¹.val := by
    rw [b.value_comp, ← map_inv]
    rfl
  rw [deltaLog_twist_comp_eq_zero_iff b hπ _ hc']
  refine ⟨fun H ↦ ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨h2, h3, h4⟩ ↦ ⟨?_, ?_⟩⟩
  · refine (H.delta_eq (.inl j)).trans ?_
    rw [hv]
    exact he _ _ _
  · rw [h1]
    exact Ideal.Quotient.eq.mpr (H.sub_mem (.inr j))
  · exact (H.delta_eq (.inr j)).trans (eval₂_zero _ _)
  · rintro (j | j)
    · change _ - PrismsOver.ringHom (Hom.base k) 1 ∈ _
      rw [map_one]
      exact mem_oneAddUnits.mp (b.value v j).2
    · exact Ideal.Quotient.eq.mp ((h3 j).trans (h1 j))
  · rintro (j | j)
    · refine (h2 j).trans ?_
      rw [hv]
      exact (he _ _ _).symm
    · exact (h4 j).trans (eval₂_zero _ _).symm

/-- **The universal cover with a framing that differs from a section `s` by a homomorphism `P → Q → 1 + I`.** The ideal of the prism of `Y` is
principal, and the `a j` are lifts of the `x j`. The prism of `C` is obtained from the one of `Y` by adjoining units `v j` for the basis of `Q`
and elements `t j`. -/
theorem exists_universalFraming_of_comp (Y : ChartedLogPrism p θ) (hY : Y.IsOrientable) {s : P →* Y.monoid}
    (hs : ∀ q, Y.proj (s q) = q) {c : Q →* StarGroup Y.base.ring Y.natCast_mem_jacobson}
    (hc : c.comp π = (Y.deltaLogStructure.toStar Y.natCast_mem_jacobson).comp s) {a : N' → Y.base.ring}
    (ha : ∀ j, Ideal.Quotient.mk Y.base.ideal (a j) = Y.base.structureMap (x j)) :
    ∃ (C : ChartedLogPrism p θ) (f : Y ⟶ C) (σ : Framing x C) (v : Q →* oneAddUnits C.base.ideal), prismCover (toPrism p θ) f ∧
      BoundedPrismCat.IsUniversalSolution (framingBase a) (twistPoly b c) ((toPrism p θ).map f) (framingFamily b v σ.coord) ∧
      σ.sec = twist ((Hom.monoidHom f).comp s) (v.comp π) ∧
      ∀ (Z : ChartedLogPrism p θ) (k : Y ⟶ Z) (τ : Framing x Z) (w : Q →* oneAddUnits Z.base.ideal),
        twist ((Hom.monoidHom k).comp s) (w.comp π) = τ.sec → ∃! l : C ⟶ Z, f ≫ l = k ∧ σ.map l = τ := by
  obtain ⟨d⟩ := hY.nonempty_orientation
  obtain ⟨A, g, t, -, U, hg, -⟩ := BoundedPrismCat.exists_isUniversalSolution d (framingBase (N := N) a) (twistPoly b c)
  let S : PrismsOver p R := StructuredArrow.mk (Y.base.hom ≫ (BoundedPrismCat.quotientRing p).map g)
  let g' : Y.base ⟶ S := StructuredArrow.homMk g rfl
  let C := Y.pushforward g'
  let f : Y ⟶ C := Y.toPushforward g'
  have hu (j : N) : t (.inl j) - 1 ∈ C.base.ideal := by
    have := U.sub_mem (.inl j)
    change _ - (BoundedPrismCat.toHom g).toRingHom 1 ∈ _ at this
    rwa [map_one] at this
  obtain ⟨v, hv⟩ := b.exists_hom fun j ↦ (⟨(Ideal.isUnit_of_sub_one_mem_jacobson _ (C.base.ideal_le_jacobson (hu j))).unit,
    mem_oneAddUnits.mpr (hu j)⟩ : oneAddUnits C.base.ideal)
  have ht : t = framingFamily b v fun j ↦ t (.inr j) := by
    funext j
    rcases j with j | j
    · exact (congrArg (fun u : oneAddUnits C.base.ideal ↦ (u : C.base.ringˣ).val) (hv j)).symm
    · rfl
  rw [ht] at U
  have hσ := (isSolution_framingFamily_comp_iff b hπ f s hc ha v _).mp U.toIsSolution
  let σ : Framing x C := ⟨twist ((Hom.monoidHom f).comp s) (v.comp π), fun j ↦ t (.inr j),
    proj_twist (fun q ↦ (Hom.proj_monoidHom f _).trans (hs q)) (v.comp π), hσ.1, hσ.2.1, hσ.2.2⟩
  refine ⟨C, f, σ, v, hg, U, rfl, fun Z k τ w hw ↦ ?_⟩
  have hks (q : P) : Z.proj ((Hom.monoidHom k).comp s q) = q := (Hom.proj_monoidHom k _).trans (hs q)
  have hwu (w' : Q →* oneAddUnits Z.base.ideal) (h : twist ((Hom.monoidHom k).comp s) (w'.comp π) = τ.sec) : w' = w :=
    hπ ((existsUnique_twist hks τ.proj_sec).unique h hw)
  have hτ : BoundedPrismCat.IsSolution (framingBase a) (twistPoly b c) ((toPrism p θ).map k) (framingFamily b w τ.coord) :=
    (isSolution_framingFamily_comp_iff b hπ k s hc ha w _).mpr ⟨fun q ↦ by rw [hw]; exact τ.deltaLog_sec q, τ.mk_coord, τ.delta_coord⟩
  -- the values of a map at the units `v j`
  have hval (l : C ⟶ Z) : twist ((Hom.monoidHom k).comp s) (((oneAddUnitsMap _ (PrismsOver.ideal_le_comap (Hom.base l))).comp v).comp π) =
      τ.sec ↔ ∀ j, PrismsOver.ringHom (Hom.base l) (framingFamily b v σ.coord (.inl j)) = framingFamily b w τ.coord (.inl j) := by
    have h1 (j : N) : PrismsOver.ringHom (Hom.base l) (framingFamily b v σ.coord (.inl j)) = ((b.value
        ((oneAddUnitsMap _ (PrismsOver.ideal_le_comap (Hom.base l))).comp v) j : oneAddUnits Z.base.ideal) : Z.base.ringˣ).val := by
      rw [b.value_comp]
      rfl
    refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
    · rw [h1, hwu _ h]
      rfl
    · rw [← hw]
      exact congrArg (fun u : Q →* _ ↦ twist _ (u.comp π)) (b.hom_ext fun j ↦ Subtype.ext (Units.ext ((h1 j).symm.trans (h j))))
  obtain ⟨m, ⟨hm, hm'⟩, hmu⟩ := U.existsUnique _ _ _ hτ
  let m' : C.base ⟶ Z.base := StructuredArrow.homMk m (by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (Y.base.hom ≫ ·) ((BoundedPrismCat.quotientRing p).map_comp g m).symm).trans ?_
    exact (congrArg (fun k ↦ Y.base.hom ≫ (BoundedPrismCat.quotientRing p).map k) hm).trans (StructuredArrow.w (Hom.base k)))
  obtain ⟨l, ⟨hl, hl'⟩, hlu⟩ := existsUnique_desc f k m' (StructuredArrow.ext _ _ hm)
  have hsec (l : C ⟶ Z) (h : f ≫ l = k) : (σ.map l).sec =
      twist ((Hom.monoidHom k).comp s) (((oneAddUnitsMap _ (PrismsOver.ideal_le_comap (Hom.base l))).comp v).comp π) := by
    subst h
    exact monoidHom_twist l _ (v.comp π)
  refine ⟨l, ⟨hl', Framing.ext ?_ (funext fun j ↦ ?_)⟩, fun l' ⟨h1, h2⟩ ↦ hlu l' ⟨StructuredArrow.ext _ _ (hmu _ ⟨?_, ?_⟩), h1⟩⟩
  · rw [hsec l hl', hval, hl]
    exact fun j ↦ hm' (.inl j)
  · change PrismsOver.ringHom (Hom.base l) _ = _
    rw [hl]
    exact hm' (.inr j)
  · exact congrArg (fun k ↦ (Hom.base k).right) h1
  · rintro (j | j)
    · refine (hval l').mp ?_ j
      rw [← hsec l' h1, h2]
    · exact congrFun (congrArg Framing.coord h2) j

end Quotient

/-- Framings over `Y` in terms of the prescribed values of `δ`. -/
theorem isSolution_framingFamily_iff {Y Z : ChartedLogPrism p θ} (k : Y ⟶ Z) (s : P →* Y.monoid) {a : N' → Y.base.ring}
    (ha : ∀ j, Ideal.Quotient.mk Y.base.ideal (a j) = Y.base.structureMap (x j)) (v : P →* oneAddUnits Z.base.ideal)
    (t : N' → Z.base.ring) :
    BoundedPrismCat.IsSolution (framingBase a) (framingPoly b s) ((toPrism p θ).map k) (framingFamily b v t) ↔
      (∀ q, Z.deltaLogStructure.deltaLog (twist ((Hom.monoidHom k).comp s) v q) = 0) ∧
      (∀ j, Ideal.Quotient.mk Z.base.ideal (t j) = Z.base.structureMap (x j)) ∧ ∀ j, DeltaRing.delta p (t j) = 0 :=
  isSolution_framingFamily_comp_iff b (π := .id P) (fun h ↦ h) k s rfl ha v t

/-- **The universal cover with a framing** (`proofs.md`, 7.6(a)). Let the ideal of the prism of `Y` be principal, `s` a section of its
monoid, and `a j` lifts of the `x j`. The prism of `C` is obtained from the one of `Y` by adjoining units `v j` and elements `t j`. -/
theorem exists_universalFraming_of_section (Y : ChartedLogPrism p θ) (hY : Y.IsOrientable) {s : P →* Y.monoid}
    (hs : ∀ q, Y.proj (s q) = q) {a : N' → Y.base.ring}
    (ha : ∀ j, Ideal.Quotient.mk Y.base.ideal (a j) = Y.base.structureMap (x j)) :
    ∃ (C : ChartedLogPrism p θ) (f : Y ⟶ C) (σ : Framing x C) (v : P →* oneAddUnits C.base.ideal), prismCover (toPrism p θ) f ∧
      BoundedPrismCat.IsUniversalSolution (framingBase a) (framingPoly b s) ((toPrism p θ).map f) (framingFamily b v σ.coord) ∧
      σ.sec = twist ((Hom.monoidHom f).comp s) v ∧
      ∀ (Z : ChartedLogPrism p θ) (k : Y ⟶ Z) (τ : Framing x Z), ∃! l : C ⟶ Z, f ≫ l = k ∧ σ.map l = τ := by
  obtain ⟨C, f, σ, v, h1, h2, h3, h4⟩ := exists_universalFraming_of_comp b (π := .id P) (fun h ↦ h) Y hY hs
    (c := (Y.deltaLogStructure.toStar Y.natCast_mem_jacobson).comp s) rfl ha
  refine ⟨C, f, σ, v, h1, h2, h3, fun Z k τ ↦ ?_⟩
  obtain ⟨w, hw, -⟩ := existsUnique_twist (s := (Hom.monoidHom k).comp s) (fun q ↦ (Hom.proj_monoidHom k _).trans (hs q)) τ.proj_sec
  exact h4 Z k τ w hw

variable [IsCancelMul P]

include b in
/-- **The universal cover with a framing** (`proofs.md`, 7.6(a)). -/
theorem exists_universalFraming (x : N' → R) (Y : ChartedLogPrism p θ) (hY : Y.IsOrientable) :
    ∃ (C : ChartedLogPrism p θ) (f : Y ⟶ C) (σ : Framing x C), prismCover (toPrism p θ) f ∧
      ∀ (Z : ChartedLogPrism p θ) (k : Y ⟶ Z) (τ : Framing x Z), ∃! l : C ⟶ Z, f ≫ l = k ∧ σ.map l = τ := by
  obtain ⟨s, hs⟩ := Y.isLiftChart.exists_section Y.base.ideal_le_jacobson b
  choose a ha using fun j ↦ Ideal.Quotient.mk_surjective (Y.base.structureMap (x j))
  obtain ⟨C, f, σ, -, h1, -, -, h2⟩ := exists_universalFraming_of_section b Y hY hs ha
  exact ⟨C, f, σ, h1, h2⟩

omit b [IsCancelMul P] in
/-- Every log prism over a chart has a cover whose prism has a principal ideal. -/
theorem exists_isCover_isOrientable (Y : ChartedLogPrism p θ) :
    ∃ (C : ChartedLogPrism p θ) (f : Y ⟶ C), prismCover (toPrism p θ) f ∧ C.IsOrientable := by
  obtain ⟨A, g, hg, hA⟩ := BoundedPrismCat.exists_isCover_isOrientable Y.base.right
  let S : PrismsOver p R := StructuredArrow.mk (Y.base.hom ≫ (BoundedPrismCat.quotientRing p).map g)
  let g' : Y.base ⟶ S := StructuredArrow.homMk g rfl
  exact ⟨Y.pushforward g', Y.toPushforward g', hg, hA⟩

include b in
/-- **Every log prism over the chart has a cover with a framing** (`proofs.md`, 7.6(b)). -/
theorem exists_isCover_framing (x : N' → R) (Y : ChartedLogPrism p θ) :
    ∃ (C : ChartedLogPrism p θ) (f : Y ⟶ C), prismCover (toPrism p θ) f ∧ Nonempty (Framing x C) := by
  obtain ⟨Y', g, hg, hY'⟩ := Y.exists_isCover_isOrientable
  obtain ⟨C, f, σ, hf, -⟩ := exists_universalFraming b x Y' hY'
  exact ⟨C, g ≫ f, (prismCover (toPrism p θ)).comp_mem g f hg hf, ⟨σ⟩⟩

namespace IsFramed

variable {S : ChartedLogPrism p θ} {σ : Framing x S} (hS : IsFramed σ)
include b hS

/-- **A framed log prism maps to a cover of every object** (`proofs.md`, 7.6(c)). -/
theorem exists_isCover_hom (Y : ChartedLogPrism p θ) :
    ∃ (C : ChartedLogPrism p θ) (f : Y ⟶ C), prismCover (toPrism p θ) f ∧ isUnder S C := by
  obtain ⟨C, f, hf, ⟨τ⟩⟩ := exists_isCover_framing b x Y
  exact ⟨C, f, hf, ⟨((hS.bijective C).2 τ).choose⟩⟩

/-- **The coproduct with a framed log prism** (`proofs.md`, 7.6(c)). It covers the other object. -/
theorem exists_coproduct (Y : ChartedLogPrism p θ) (hY : Y.IsOrientable) :
    ∃ (C : ChartedLogPrism p θ) (f : Y ⟶ C) (g : S ⟶ C), prismCover (toPrism p θ) f ∧
      ∀ (Z : ChartedLogPrism p θ) (k : Y ⟶ Z) (k' : S ⟶ Z), ∃! l : C ⟶ Z, f ≫ l = k ∧ g ≫ l = k' := by
  obtain ⟨C, f, τ, hf, H⟩ := exists_universalFraming b x Y hY
  obtain ⟨g, rfl⟩ := (hS.bijective C).2 τ
  refine ⟨C, f, g, hf, fun Z k k' ↦ ?_⟩
  have h (l : C ⟶ Z) : (f ≫ l = k ∧ (σ.map g).map l = σ.map k') ↔ (f ≫ l = k ∧ g ≫ l = k') := by
    rw [← σ.map_comp]
    exact and_congr_right' (hS.bijective Z).1.eq_iff
  exact (existsUnique_congr h).mp (H Z k (σ.map k'))

omit [IsCancelMul P] in
/-- **The coproduct of a framed log prism with a log prism that has a framing** (`proofs.md`, 7.6(d)). Its prism is obtained by adjoining
units `v j ≡ 1` with `δ(v j) = 0` and elements `t j` congruent to the given ones with `δ(t j) = 0`. -/
theorem exists_coproduct_of_framing {Y : ChartedLogPrism p θ} (hY : Y.IsOrientable) (τ : Framing x Y) :
    ∃ (C : ChartedLogPrism p θ) (f : Y ⟶ C) (g : S ⟶ C) (v : P →* oneAddUnits C.base.ideal), prismCover (toPrism p θ) f ∧
      BoundedPrismCat.IsUniversalSolution (framingBase τ.coord) 0 ((toPrism p θ).map f) (framingFamily b v (σ.map g).coord) ∧
      (σ.map g).sec = twist (τ.map f).sec v ∧
      ∀ (Z : ChartedLogPrism p θ) (k : Y ⟶ Z) (k' : S ⟶ Z), ∃! l : C ⟶ Z, f ≫ l = k ∧ g ≫ l = k' := by
  obtain ⟨C, f, ρ, v, hf, hU, hv, H⟩ := exists_universalFraming_of_section b Y hY τ.proj_sec τ.mk_coord
  obtain ⟨g, rfl⟩ := (hS.bijective C).2 ρ
  refine ⟨C, f, g, v, hf, ?_, hv, fun Z k k' ↦ ?_⟩
  · rwa [framingPoly_eq_zero b τ.deltaLog_sec] at hU
  have h (l : C ⟶ Z) : (f ≫ l = k ∧ (σ.map g).map l = σ.map k') ↔ (f ≫ l = k ∧ g ≫ l = k') := by
    rw [← σ.map_comp]
    exact and_congr_right' (hS.bijective Z).1.eq_iff
  exact (existsUnique_congr h).mp (H Z k (σ.map k'))

end IsFramed

end TauCeti.ChartedLogPrism
