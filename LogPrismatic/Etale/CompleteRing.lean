/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Adic
public import LogPrismatic.DeltaRing.EtaleCompletion

/-!
# Étale maps of `p`-complete rings

We define the category of the `p`-adically complete and separated rings, and its étale maps `R → S`: those for which `S / p ^ n` is étale
over `R / p ^ n` for all `n` (`proofs.md`, 9.2). They are the étale maps `Spf S → Spf R` of affine formal schemes.

## Main definitions

* `CompleteRing p`: the category of `p`-complete rings.
* `CompleteRing.isEtale p`: étale maps.

## Main results

* `CompleteRing.isEtale_iff`: étale maps are the adically étale maps for the ideals `(p)`.
* `CompleteRing.existsUnique_lift`: maps out of étale algebras.
* `CompleteRing.exists_isEtale`: every étale `R / p`-algebra is the reduction of an étale `R`-algebra.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.0a. When Tau Ceti has the étale site of a formal scheme, this category can be compared with it.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

/-- The étale property only depends on the ideals, not on how they are written. -/
theorem _root_.RingHom.Etale.quotientMap_of_eq {A B : Type u} [CommRing A] [CommRing B] {f : A →+* B} {I I' : Ideal A} {J J' : Ideal B}
    (hI : I = I') (hJ : J = J') {h : I ≤ J.comap f} (h' : I' ≤ J'.comap f) (H : (Ideal.quotientMap J f h).Etale) :
    (Ideal.quotientMap J' f h').Etale := by
  subst hI hJ; exact H

/-- **`p`-complete rings**: rings that are complete and separated for the `p`-adic topology. -/
structure CompleteRing (p : ℕ) where
  /-- The underlying ring. -/
  ring : CommRingCat.{u}
  isAdicComplete : IsAdicComplete (Ideal.span {(p : ring)}) ring

namespace CompleteRing

variable {p : ℕ}

/-- Maps of complete rings are ring maps. They are automatically continuous. -/
instance : Category.{u} (CompleteRing.{u} p) where
  Hom R S := R.ring ⟶ S.ring
  id R := 𝟙 R.ring
  comp f g := CategoryStruct.comp (obj := CommRingCat.{u}) f g
  id_comp f := Category.id_comp (obj := CommRingCat.{u}) f
  comp_id f := Category.comp_id (obj := CommRingCat.{u}) f
  assoc f g h := Category.assoc (obj := CommRingCat.{u}) f g h

attribute [instance] isAdicComplete

variable (p) in
/-- The functor to rings. -/
def toRing : CompleteRing.{u} p ⥤ CommRingCat.{u} where
  obj := ring
  map f := f

/-- The complete ring given by a ring. -/
abbrev of (R : Type u) [CommRing R] [h : IsAdicComplete (Ideal.span {(p : R)}) R] : CompleteRing.{u} p := ⟨.of R, h⟩

theorem map_span_natCast {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (p : ℕ) :
    (Ideal.span {(p : A)}).map f = Ideal.span {(p : B)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

variable (p) in
/-- The ideals `(p)`. -/
def pIdeal : IdealOn (toRing.{u} p) where
  ideal R := Ideal.span {(p : R.ring)}
  map_ideal {R S} f := map_span_natCast (show R.ring →+* S.ring from ((toRing p).map f).hom) p

variable (p) in
/-- **Étale maps** of complete rings: maps with étale reductions modulo the powers of `p`. -/
def isEtale : MorphismProperty (CompleteRing.{u} p) := fun _ _ f ↦ ∀ n, (((pIdeal p).level n).map f).hom.Etale

variable {R S T : CompleteRing.{u} p}

theorem isEtale_iff (f : R ⟶ S) : isEtale p f ↔ IsAdicallyEtale ((toRing p).map f).hom (Ideal.span {(p : R.ring)}) (Ideal.span {(p : S.ring)}) :=
  ⟨fun h ↦ ⟨Ideal.map_le_iff_le_comap.mp ((pIdeal p).map_ideal f).le, fun n _ ↦ h n⟩, fun h n ↦ h.2 n ((pIdeal p).pow_le_comap f le_rfl)⟩

theorem isEtale_of_isIso (f : R ⟶ S) [IsIso f] : isEtale p f := fun n ↦
  .of_bijective (ConcreteCategory.bijective_of_isIso (((pIdeal p).level n).map f))

/-- A bijective map of complete rings is an isomorphism. -/
theorem isIso_of_bijective (f : R ⟶ S) (h : Function.Bijective ((toRing p).map f).hom) : IsIso f := by
  let e := (RingEquiv.ofBijective _ h).toCommRingCatIso
  exact ⟨(show S ⟶ R from e.inv), e.hom_inv_id, e.inv_hom_id⟩

theorem bijective_of_isIso (f : R ⟶ S) [IsIso f] : Function.Bijective ((toRing p).map f).hom :=
  ConcreteCategory.bijective_of_isIso ((toRing p).map f)

theorem isEtale_comp {f : R ⟶ S} {g : S ⟶ T} (hf : isEtale p f) (hg : isEtale p g) : isEtale p (f ≫ g) := fun n ↦ by
  rw [Functor.map_comp, CommRingCat.hom_comp]
  exact RingHom.Etale.stableUnderComposition _ _ (hf n) (hg n)

/-- If `f` and `f ≫ g` are étale, then so is `g`. -/
theorem isEtale_of_postcomp {f : R ⟶ S} {g : S ⟶ T} (hf : isEtale p f) (hfg : isEtale p (f ≫ g)) : isEtale p g := fun n ↦ by
  have h1 := hf n
  have h2 := hfg n
  rw [Functor.map_comp, CommRingCat.hom_comp] at h2
  algebraize [(((pIdeal p).level n).map f).hom, (((pIdeal p).level n).map g).hom,
    (((pIdeal p).level n).map g).hom.comp (((pIdeal p).level n).map f).hom]
  exact Algebra.Etale.of_restrictScalars (((pIdeal p).level n).obj R) (((pIdeal p).level n).obj S) (((pIdeal p).level n).obj T)

variable (p) in
/-- The functor `R ↦ R / p`. -/
def reductionRing : CompleteRing.{u} p ⥤ CommRingCat.{u} where
  obj R := .of (R.ring ⧸ Ideal.span {(p : R.ring)})
  map f := CommRingCat.ofHom (Ideal.quotientMap _ ((toRing p).map f).hom (Ideal.map_le_iff_le_comap.mp ((pIdeal p).map_ideal f).le))
  map_id _ := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext rfl)
  map_comp _ _ := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext rfl)

theorem etale_reductionRing_map {f : R ⟶ S} (hf : isEtale p f) : ((reductionRing p).map f).hom.Etale :=
  RingHom.Etale.quotientMap_of_eq (pow_one (Ideal.span {(p : R.ring)})) (pow_one (Ideal.span {(p : S.ring)}))
    (Ideal.map_le_iff_le_comap.mp ((pIdeal p).map_ideal f).le) (((isEtale_iff f).mp hf).2 1 ((pIdeal p).pow_le_comap f le_rfl))

/-- **Étale algebras lift** (`proofs.md`, 9.2 (a)): every étale `R / p`-algebra is the reduction of an étale `R`-algebra. -/
theorem exists_isEtale (R : CompleteRing.{u} p) (E : Type u) [CommRing E] [Algebra (R.ring ⧸ Ideal.span {(p : R.ring)}) E]
    [Algebra.Etale (R.ring ⧸ Ideal.span {(p : R.ring)}) E] : ∃ (S : CompleteRing.{u} p) (f : R ⟶ S), isEtale p f ∧
      ∃ e : S.ring ⧸ Ideal.span {(p : S.ring)} ≃+* E, ∀ x, e (Ideal.Quotient.mk _ (((toRing p).map f).hom x)) =
        algebraMap (R.ring ⧸ Ideal.span {(p : R.ring)}) E (Ideal.Quotient.mk _ x) := by
  obtain ⟨D, _, f, hD, hf, e, he⟩ := exists_isAdicallyEtale (Submodule.fg_span_singleton (p : R.ring)) E
  have h : (Ideal.span {(p : R.ring)}).map f = Ideal.span {(p : D)} := map_span_natCast f p
  let S : CompleteRing.{u} p := ⟨.of D, h ▸ hD⟩
  refine ⟨S, CommRingCat.ofHom f, (isEtale_iff (R := R) (S := S) (CommRingCat.ofHom f)).mpr ?_, (Ideal.quotEquivOfEq h).symm.trans e, fun x ↦ ?_⟩
  · have h1 : IsAdicallyEtale f (Ideal.span {(p : R.ring)}) (Ideal.span {(p : D)}) := h ▸ hf
    exact h1
  · exact he x

/-- **Maps out of étale algebras** (`proofs.md`, 9.2 (a)): they are determined by their restrictions and by their reductions modulo `p`. -/
theorem existsUnique_lift {f : R ⟶ S} (hf : isEtale p f) {T Q : Type*} [CommRing T] [CommRing Q] [IsAdicComplete (Ideal.span {(p : T)}) T]
    {π : T →+* Q} (hπ : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {(p : T)}) (t : R.ring →+* T)
    (g₀ : S.ring ⧸ Ideal.span {(p : S.ring)} →+* Q) (h : ∀ x, g₀ (Ideal.Quotient.mk _ (((toRing p).map f).hom x)) = π (t x)) :
    ∃! g : S.ring →+* T, g.comp ((toRing p).map f).hom = t ∧ ∀ y, π (g y) = g₀ (Ideal.Quotient.mk _ y) := by
  have hf' := (isEtale_iff f).mp hf
  let L : Ideal T := Ideal.span {(p : T)}
  have H₀ : IsCompleteKernelFiltration (Ideal.Quotient.mk L) fun n ↦ L ^ (n + 1) := isCompleteKernelFiltration_pow
  have H : IsCompleteKernelFiltration π fun n ↦ L ^ (n + 1) :=
    { surjective := hπ
      antitone := H₀.antitone
      le_ker := fun n ↦ hker ▸ Ideal.pow_le_self n.succ_ne_zero
      exists_pow_le := fun n ↦ ⟨n + 1, by rw [hker]⟩
      eq_zero := H₀.eq_zero
      exists_limit := H₀.exists_limit }
  have hK : ∀ y ∈ Ideal.span {(p : S.ring)}, (g₀.comp (Ideal.Quotient.mk (Ideal.span {(p : S.ring)}))) y = 0 := fun y hy ↦
    (congrArg g₀ (Ideal.Quotient.eq_zero_iff_mem.mpr hy)).trans (map_zero g₀)
  obtain ⟨g, hg, hg'⟩ := hf'.exists_lift H t (g₀.comp (Ideal.Quotient.mk (Ideal.span {(p : S.ring)}))) (RingHom.ext h) hK
  refine ⟨g, ⟨hg, fun y ↦ RingHom.congr_fun hg' y⟩, fun k ⟨h1, h2⟩ ↦ hf'.hom_ext H (h1.trans hg.symm) (RingHom.ext fun y ↦
    (h2 y).trans (RingHom.congr_fun hg' y).symm) fun y hy ↦ (h2 y).trans (hK y hy)⟩

end CompleteRing

end TauCeti
