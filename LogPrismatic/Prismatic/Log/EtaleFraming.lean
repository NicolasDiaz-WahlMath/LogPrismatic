/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.Framing
public import LogPrismatic.Prismatic.Log.LogPrismOver
import LogPrismatic.Prismatic.Orientable

/-!
# Étale extensions of framed log prisms

Let `f : R ⟶ R'` be an étale map of `p`-complete rings and `X` a framed log prism over a chart `θ : P → R`, with the prism `(A, I)`. There is
exactly one prism `(B, I B)` that is étale over `(A, I)` such that `B / I B` is the completed tensor product of `A / I` and `R'` over `R`. With the
images of the framing of `X` it is a framed log prism over the chart `P → R → R'` (`proofs.md`, 7.9, item 2).

## Main definitions

* `TauCeti.ChartedLogPrism.ofLift`: the split log prism with `δ_log = 0` given by a lift `α : P → A` of the chart with `δ (α q) = 0`.
* `TauCeti.ChartedLogPrism.ofLiftFraming`: its framing for elements `t j` of `A`.

## Main results

* `TauCeti.ChartedLogPrism.IsFramed.isFramed_extension`: a universal extension of the prism of a framed log prism gives a framed log prism.
* `TauCeti.PrismsOver.exists_etaleExtension`: étale extensions of prisms over `R`, with their universal property.

## Tau Ceti

BreuilKisinModules, Layer 4.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

namespace ChartedLogPrism

section OfLift

variable {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R} (S : PrismsOver p R) (α : P →* S.ring)
  (hα : ∀ q, Ideal.Quotient.mk S.ideal (α q) = S.structureMap (θ q)) (hδ : ∀ q, DeltaRing.delta p (α q) = 0)

/-- **The split log prism with `δ_log = 0`** of a lift `α` of the chart with `δ (α q) = 0`. -/
noncomputable def ofLift : ChartedLogPrism p θ := .split S α hα (.ofDeltaEqZero hδ)

/-- The framing of `ofLift` given by `P` and by lifts `t j` of the elements `x j`. -/
noncomputable def ofLiftFraming {N' : Type*} {x : N' → R} (t : N' → S.ring) (ht : ∀ j, Ideal.Quotient.mk S.ideal (t j) = S.structureMap (x j))
    (ht' : ∀ j, DeltaRing.delta p (t j) = 0) : Framing x (ofLift S α hα hδ) where
  sec := .inl _ _
  coord := t
  proj_sec _ := rfl
  deltaLog_sec q := (DeltaLogStructure.deltaLog_coprodUnits_inl (.ofDeltaEqZero hδ) _ q).trans (DeltaLogStructure.deltaLog_ofDeltaEqZero hδ q)
  mk_coord := ht
  delta_coord := ht'

theorem str_ofLiftFraming {N' : Type*} {x : N' → R} {t : N' → S.ring} (ht : ∀ j, Ideal.Quotient.mk S.ideal (t j) = S.structureMap (x j))
    (ht' : ∀ j, DeltaRing.delta p (t j) = 0) (q : P) : (ofLift S α hα hδ).str ((ofLiftFraming S α hα hδ t ht ht').sec q) = α q := by
  change α q * ((1 : S.ringˣ) : S.ring) = α q
  rw [Units.val_one, mul_one]

end OfLift

end ChartedLogPrism

section Extension

variable {R R' : CommRingCat.{u}} {ρ : R ⟶ R'}

/-- **Universal extensions** of a prism `T` over `R` to a prism `S` over `R'`: maps of prisms over `R'` out of `S` are maps over `R` out of `T`. -/
def PrismsOver.IsUniversalExtension {T : PrismsOver p R} {S : PrismsOver p R'} (a : T ⟶ (PrismsOver.restrict p ρ).obj S) : Prop :=
  ∀ (Z : PrismsOver p R') (k : T ⟶ (PrismsOver.restrict p ρ).obj Z), ∃! l : S ⟶ Z, a ≫ (PrismsOver.restrict p ρ).map l = k

/-- The ring map of an extension of a prism over `R` to a prism over `R'`. -/
abbrev PrismsOver.extensionHom {T : PrismsOver p R} {S : PrismsOver p R'} (a : T ⟶ (PrismsOver.restrict p ρ).obj S) : T.ring →+* S.ring :=
  PrismsOver.ringHom a

namespace ChartedLogPrism

variable {P : Type u} [CommMonoid P] {θ : P →* R} {N' : Type*} {x : N' → R} {X : ChartedLogPrism p θ} (σ : Framing x X)
  {S : PrismsOver p R'} (a : X.base ⟶ (PrismsOver.restrict p ρ).obj S)

/-- The images of the elements of `X` given by a framing, in an extension of its prism. -/
def extensionStr : P →* S.ring := (PrismsOver.extensionHom a : X.base.ring →* S.ring).comp (X.str.comp σ.sec)

theorem mk_extensionStr (q : P) : Ideal.Quotient.mk S.ideal (extensionStr σ a q) = S.structureMap ((ρ.hom : R →* R').comp θ q) :=
  (congrArg (Ideal.quotientMap _ _ (PrismsOver.ideal_le_comap a)) (σ.mk_str q)).trans (PrismsOver.quotientMap_structureMap a (θ q))

theorem delta_extensionStr (q : P) : DeltaRing.delta p (extensionStr σ a q) = 0 :=
  (PrismsOver.map_delta a _).symm.trans ((congrArg _ (σ.delta_str q)).trans (map_zero _))

theorem mk_extensionCoord (j : N') : Ideal.Quotient.mk S.ideal (PrismsOver.extensionHom a (σ.coord j)) = S.structureMap (ρ.hom (x j)) :=
  (congrArg (Ideal.quotientMap _ _ (PrismsOver.ideal_le_comap a)) (σ.mk_coord j)).trans (PrismsOver.quotientMap_structureMap a (x j))

theorem delta_extensionCoord (j : N') : DeltaRing.delta p (PrismsOver.extensionHom a (σ.coord j)) = 0 :=
  (PrismsOver.map_delta a _).symm.trans ((congrArg _ (σ.delta_coord j)).trans (map_zero _))

/-- **The extension of a framed log prism** to a prism over `R'`. -/
noncomputable def extension : ChartedLogPrism p ((ρ.hom : R →* R').comp θ) := ofLift S (extensionStr σ a) (mk_extensionStr σ a) (delta_extensionStr σ a)

/-- The images of the elements of a framing are a framing of the extension. -/
noncomputable def extensionFraming : Framing (fun j ↦ ρ.hom (x j)) (extension σ a) :=
  ofLiftFraming S _ _ _ (fun j ↦ PrismsOver.extensionHom a (σ.coord j)) (mk_extensionCoord σ a) (delta_extensionCoord σ a)

theorem str_extensionFraming (q : P) : (extension σ a).str ((extensionFraming σ a).sec q) = PrismsOver.extensionHom a (X.str (σ.sec q)) :=
  str_ofLiftFraming S _ _ _ (mk_extensionCoord σ a) (delta_extensionCoord σ a) q

/-- **Universal extensions of framed log prisms are framed.** -/
theorem IsFramed.isFramed_extension {σ : Framing x X} {a : X.base ⟶ (PrismsOver.restrict p ρ).obj S} (hσ : IsFramed σ)
    (ha : PrismsOver.IsUniversalExtension a) : IsFramed (extensionFraming σ a) := by
  refine (isFramed_iff _).mpr ⟨BoundedPrismCat.isOrientable_of_hom a.right hσ.isOrientable, fun Y τ ↦ ?_⟩
  let T : PrismsOver p R := (PrismsOver.restrict p ρ).obj Y.base
  let τ' : Framing x (ofLift (θ := θ) T (Y.str.comp τ.sec) (fun q ↦ τ.mk_str q) fun q ↦ τ.delta_str q) :=
    ofLiftFraming T _ _ _ τ.coord τ.mk_coord τ.delta_coord
  obtain ⟨g, ⟨h1, h2⟩, h3⟩ := ((isFramed_iff σ).mp hσ).2 _ τ'
  obtain ⟨l, hl, hl'⟩ := ha Y.base g
  have key (l : S ⟶ Y.base) (r : X.base.ring) :
      PrismsOver.ringHom l (PrismsOver.extensionHom a r) = PrismsOver.ringHom (a ≫ (PrismsOver.restrict p ρ).map l) r :=
    (RingHom.congr_fun (PrismsOver.ringHom_comp a ((PrismsOver.restrict p ρ).map l)) r).symm
  have h4 (q : P) : PrismsOver.ringHom g (X.str (σ.sec q)) = Y.str (τ.sec q) := (h1 q).trans (str_ofLiftFraming T _ _ _ _ _ q)
  refine ⟨l, ⟨fun q ↦ ?_, fun j ↦ ?_⟩, fun m ⟨h5, h6⟩ ↦ hl' m (h3 _ ⟨fun q ↦ ?_, fun j ↦ ?_⟩)⟩
  · rw [str_extensionFraming]
    exact (key l _).trans ((congrArg (fun g ↦ PrismsOver.ringHom g (X.str (σ.sec q))) hl).trans (h4 q))
  · exact (key l _).trans ((congrArg (fun g ↦ PrismsOver.ringHom g (σ.coord j)) hl).trans (h2 j))
  · refine (key m _).symm.trans (.trans ?_ (str_ofLiftFraming T _ _ _ _ _ q).symm)
    rw [← str_extensionFraming]
    exact h5 q
  · exact (key m _).symm.trans (h6 j)

end ChartedLogPrism

end Extension

/-! ### Étale extensions -/

section Etale

open SpfCat (ofRing ofPrism)

open PrismsOver (spfMap spfMap_comp)

variable {R R' : CompleteRing.{u} p} {f : R ⟶ R'}

/-- **Étale extensions of prisms**: if `R ⟶ R'` is étale, every prism over `R` has a universal extension to `R'`. It is étale. -/
theorem PrismsOver.exists_etaleExtension (hf : CompleteRing.isEtale p f) (T : PrismsOver p R.ring) :
    ∃ (S : PrismsOver p R'.ring) (a : T ⟶ (PrismsOver.restrict p ((CompleteRing.toRing p).map f)).obj S),
      BoundedPrismCat.isEtale p a.right ∧ PrismsOver.IsUniversalExtension a ∧
        IsPushout ((ofRing p).map f) (spfMap T) (spfMap S) ((ofPrism p).map a.right) := by
  obtain ⟨D, r, i, sq, hi, -⟩ := EtaleGeometry.exists_isPushout (f := (ofRing p).map f) hf (spfMap T)
  obtain B | B := D
  · exact i.elim
  let S : PrismsOver p R'.ring := StructuredArrow.mk (Y := B) r
  let a : T ⟶ (PrismsOver.restrict p ((CompleteRing.toRing p).map f)).obj S := StructuredArrow.homMk i sq.w.symm
  refine ⟨S, a, hi, fun Z k ↦ ?_, sq⟩
  have h1 : (ofRing p).map f ≫ spfMap Z = spfMap T ≫ (ofPrism p).map k.right := (spfMap_comp k).symm
  let b : B ⟶ Z.right := sq.desc (spfMap Z) ((ofPrism p).map k.right) h1
  have hb : (show T.right ⟶ B from i) ≫ b = k.right := sq.inr_desc _ _ h1
  have hb' : r ≫ (ofPrism p).map b = spfMap Z := sq.inl_desc _ _ h1
  refine ⟨StructuredArrow.homMk b hb', StructuredArrow.hom_ext _ _ hb, fun l hl ↦ StructuredArrow.hom_ext _ _ ?_⟩
  have h2 : r ≫ (ofPrism p).map l.right = spfMap Z := spfMap_comp l
  have h3 : (show T.right ⟶ B from i) ≫ l.right = k.right := congrArg CommaMorphism.right hl
  exact sq.hom_ext (k := (ofPrism p).map l.right) (l := (ofPrism p).map b) (h2.trans hb'.symm) (h3.trans hb.symm)

end Etale

end TauCeti
