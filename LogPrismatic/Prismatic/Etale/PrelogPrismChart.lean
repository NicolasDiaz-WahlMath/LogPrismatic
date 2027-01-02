/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.ChangeOfChart
public import LogPrismatic.Etale.LocallyCharted
public import LogPrismatic.Prismatic.Etale.DeltaLog

/-!
# Log structures that come from a prelog prism

Let `L` be an integral log structure with `δ_log` on the étale site of a bounded prism `(A, I)`. It comes from a prelog prism `(A, I, P)` if it is the log
structure associated with `P → A`, with the operation `δ_log` that extends the one of `P`. Here `P` need not be integral. In the literature a log prism
has to be of this kind. We show that `L` comes from a prelog prism if and only if it has a chart by an integral monoid: the image of `P` in `L(A)` is
still a chart, and `δ_log` restricts to every chart (`proofs.md`, 11.14).

## Main definitions

* `EtaleGeometry.PrelogStructure.IsFromPrelogPrism`.

## Main results

* `EtaleGeometry.PrelogStructure.isFromPrelogPrism_iff`.
* `EtaleGeometry.PrelogStructure.hasIntegralChart_of_isChart`: a chart of an integral log structure can be replaced by an integral one.

## Tau Ceti

[PrismaticCohomologyPartIV], §8.4 and §8.5.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037, 3.3.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

namespace EtaleGeometry

namespace PrelogStructure

section Integral

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {𝒪 : 𝒜 ⥤ CommRingCat.{u}} {X : 𝒜} {L : PrelogStructure 𝒪 X}

/-- A surjective homomorphism of monoids gives surjective homomorphisms of the associated log rings. -/
theorem constMap_surjective {P Q : Type u} [CommMonoid P] [CommMonoid Q] {φ : P →* 𝒪.obj X} {φ' : Q →* 𝒪.obj X} {f : P →* Q} (hf : φ'.comp f = φ)
    (hs : Function.Surjective f) (B : Et X) : Function.Surjective ((constMap hf).app B).hom := fun y ↦ by
  obtain ⟨q, r, rfl⟩ := Logification.exists_eq y
  obtain ⟨m, rfl⟩ := hs q
  refine ⟨(Logification.of ((const φ).str B) m * Logification.unit ((const φ).str B) r :), ?_⟩
  refine (map_mul ((constMap hf).app B).hom _ _).trans (congrArg₂ _ (Logification.map_of ..) ?_)
  exact (Logification.map_unit ..).trans (congrArg _ (Units.ext rfl))

/-- **The image of a chart is a chart.** So an integral log structure with a chart has a chart by an integral monoid. -/
theorem hasIntegralChart_of_isChart (hc : ∀ B, IsCancelMul (L.monoid.obj B)) {P : Type u} [CommMonoid P] {φ : P →* 𝒪.obj X} {hL : L.IsLogStructure}
    {ψ : P →* L.monoid.obj (self X)} {h : ∀ x, L.str (self X) (ψ x) = toSelf X (φ x)} (H : IsChart hL ψ h) : L.HasIntegralChart := by
  let Q : Submonoid (L.monoid.obj (self X)) := MonoidHom.mrange ψ
  have : IsCancelMul Q := Function.Injective.isCancelMul Q.subtype Subtype.val_injective (map_mul _)
  let f : P →* Q := ψ.mrangeRestrict
  have hf : Function.Surjective f := ψ.mrangeRestrict_surjective
  let φ' : Q →* 𝒪.obj X := ((𝒪.map (retr X)).hom.toMonoidHom.comp (L.str (self X))).comp Q.subtype
  have hφ' (x : Q) : L.str (self X) (Q.subtype x) = toSelf X (φ' x) := by
    have h1 := ring_map_comp (𝒪 := 𝒪) (retr X) (ofBase (self X)) (L.str (self X) x)
    rw [retr_ofBase, 𝒪.map_id] at h1
    exact h1
  have hf' : φ'.comp f = φ := MonoidHom.ext fun x ↦ toSelf_injective X ((hφ' (f x)).symm.trans (h x))
  have hcomp (B : Et X) (x : (const φ).logify.monoid.obj B) :
      ((constHom hL Q.subtype hφ').app B).hom (((constMap hf').app B).hom x) = ((constHom hL ψ h).app B).hom x :=
    congrArg (fun η : (const φ).logify.monoid ⟶ L.monoid ↦ (η.app B).hom x) (constMap_constHom hf' hL hφ' h)
  refine ⟨Q, _, this, φ', hL, Q.subtype, hφ', fun {B x y} hxy ↦ ?_, fun {B} s ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := constMap_surjective hf' hf B x
    obtain ⟨y, rfl⟩ := constMap_surjective hf' hf B y
    rw [hcomp, hcomp] at hxy
    obtain ⟨ι, hι, C, g, hg, H'⟩ := H.exists_map_eq hxy
    exact ⟨ι, hι, C, g, hg, fun i ↦ (app_map_apply (constMap hf') (g i) x).symm.trans ((congrArg _ (H' i)).trans
      (app_map_apply (constMap hf') (g i) y))⟩
  · obtain ⟨ι, hι, C, g, hg, H'⟩ := H.exists_app_eq s
    refine ⟨ι, hι, C, g, hg, fun i ↦ ?_⟩
    obtain ⟨x, hx⟩ := H' i
    exact ⟨_, (hcomp _ x).trans hx⟩

end Integral

variable {p : ℕ} [Fact p.Prime] {X : BoundedPrismCat.{u} p} {L : PrelogStructure (BoundedPrismCat.ring p) X}

/-- **The log structure with `δ_log` comes from a prelog prism** `(A, I, P)`: it is associated with `P → A`, and its operation `δ_log` extends the one
of `P`. -/
def IsFromPrelogPrism (D : L.DeltaLog) : Prop := ∃ (P : Type u) (_ : CommMonoid P) (φ : P →* X.obj) (E : DeltaLogStructure p φ)
  (hL : L.IsLogStructure) (ψ : P →* L.monoid.obj (self X)) (h : ∀ x, L.str (self X) (ψ x) = toSelf (𝒪 := BoundedPrismCat.ring p) X (φ x)),
    IsChart (𝒪 := BoundedPrismCat.ring p) (φ := φ) hL ψ h ∧
      ∀ x, (D.val (self X)).deltaLog (ψ x) = (BoundedPrismCat.toHom (EtalePrism.str (self X))).toRingHom (E.deltaLog x)

/-- **Integral log structures with `δ_log` come from a prelog prism if and only if they have a chart by an integral monoid** (`proofs.md`, 11.14). -/
theorem isFromPrelogPrism_iff (hc : ∀ B, IsCancelMul (L.monoid.obj B)) (D : L.DeltaLog) : IsFromPrelogPrism D ↔ L.HasIntegralChart := by
  refine ⟨fun ⟨P, _, φ, E, hL, ψ, h, H, _⟩ ↦ hasIntegralChart_of_isChart hc H, fun ⟨P, _, _, φ, hL, ψ, h, H⟩ ↦ ?_⟩
  let t : P →* LogPair p X.obj := ((mapLogPair (retr (𝒜 := BoundedPrismCat.{u} p) X)).comp (D.val (self X)).toLogPair).comp ψ
  have ht (x : P) : mapLogPair (EtalePrism.str (self X)) (t x) = (D.val (self X)).toLogPair (ψ x) := by
    have h1 := mapLogPair_comp (retr (𝒜 := BoundedPrismCat.{u} p) X) (ofBase (self X)) ((D.val (self X)).toLogPair (ψ x))
    rw [retr_ofBase, mapLogPair_id] at h1
    exact h1.symm
  have ht' : (LogPair.proj p X.obj).comp t = φ := MonoidHom.ext fun x ↦ toSelf_injective (𝒪 := BoundedPrismCat.ring p) X
    ((congrArg LogPair.fst (ht x)).trans (h x))
  exact ⟨P, _, φ, .ofLogPair t ht', hL, ψ, h, H, fun x ↦ (congrArg LogPair.snd (ht x)).symm⟩

end PrelogStructure

end EtaleGeometry

end TauCeti
