/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.Functor
public import LogPrismatic.Etale.Restriction
public import LogPrismatic.Prismatic.Etale.Spf
public import LogPrismatic.Prismatic.Site

/-!
# Étale covers of `Spf R` and étale covers of prisms

Let `(A, I)` be a bounded prism with a map `R → A / I` and let `R ⟶ S i` be an étale covering. Then there are étale maps `(A, I) ⟶ (B i, I B i)` that
form a covering family, with maps `S i → B i / I B i` over `R` (`proofs.md`, 9.9 and 11.6).

## Main results

* `CompleteRing.isEtaleCovering_iff`: the definition of étale coverings in `Etale/Functor.lean` agrees with that by étale sites.
* `CompleteRing.exists_isPushout`: completed tensor products with étale algebras exist.
* `CompleteRing.IsEtaleCovering.isAffineEtaleCover`: étale coverings of `R` are affine étale covers of the functor `Spf R`.
* `BoundedPrismCat.exists_etaleCover_over`, `BoundedPrismCat.exists_isPushout_over`.

## Tau Ceti

Roadmap PrismaticCohomology, §6.1.
-/

public section

universe u

open CategoryTheory

namespace TauCeti

open BoundedPrismCat EtaleGeometry

open SpfCat (ofPrism ofRing)

variable {p : ℕ} [Fact p.Prime] {R : CompleteRing.{u} p} {ι : Type} [Finite ι]

/-- Étale coverings in terms of the étale site of `Spf R`. -/
theorem CompleteRing.isEtaleCovering_iff {S : ι → CompleteRing.{u} p} {f : ∀ i, R ⟶ S i} : CompleteRing.IsEtaleCovering f ↔
    ∃ hf : ∀ i, CompleteRing.isEtale p (f i),
      (covers (SpfCat.ring R)).IsCovering fun i ↦ fromSelf (X := SpfCat.ring R) (⟨Under.mk (f i), hf i⟩ : EtaleRing R) := by
  have h (hf : ∀ i, CompleteRing.isEtale p (f i)) (i : ι) :
      (ofRing p).map (𝟙 R) ≫ (incl (SpfCat.ring R)).map (fromSelf (X := SpfCat.ring R) (⟨Under.mk (f i), hf i⟩ : EtaleRing R)) = (ofRing p).map (f i) :=
    ofBase_map (X := SpfCat.ring R) (fromSelf (X := SpfCat.ring R) (⟨Under.mk (f i), hf i⟩ : EtaleRing R))
  constructor
  · intro ⟨hf, hc⟩
    exact ⟨hf, isCovering_fromSelf (𝒜 := SpfCat.{u} p) (X := SpfCat.ring R) (Y := fun i ↦ SpfCat.ring (S i)) (a := f) hc (fun i ↦ Iso.refl _) fun i ↦ Category.comp_id _⟩
  · intro ⟨hf, hc⟩
    refine ⟨hf, fun J hJ ↦ (EtaleGeometry.isCovering_iff _).mp hc J fun i ↦ ?_⟩
    have h1 : (incl (SpfCat.ring R)).map (fromSelf (X := SpfCat.ring R) (⟨Under.mk (f i), hf i⟩ : EtaleRing R)) = (ofRing p).map (f i) :=
      (Category.id_comp _).symm.trans (h hf i)
    rw [h1]
    exact hJ i

/-- **Étale maps have pushouts** that are étale, along all maps of complete rings. -/
theorem CompleteRing.exists_isPushout {S : CompleteRing.{u} p} {f : R ⟶ S} (hf : CompleteRing.isEtale p f) {T : CompleteRing.{u} p} (g : R ⟶ T) :
    ∃ (T' : CompleteRing.{u} p) (h : S ⟶ T') (i : T ⟶ T'),
      IsPushout ((ofRing p).map f) ((ofRing p).map g) ((ofRing p).map h) ((ofRing p).map i) ∧ CompleteRing.isEtale p i := by
  obtain ⟨D, h, i, sq, hi, -⟩ := EtaleGeometry.exists_isPushout (f := (ofRing p).map f) hf ((ofRing p).map g)
  obtain T' | T' := D
  · exact ⟨T', h, i, sq, hi⟩
  · exact hi.elim

private theorem map_eq_top_of_comp {A B C : CommRingCat.{u}} {a : A ⟶ B} {b : B ⟶ C} {c : A ⟶ C} (h : a ≫ b = c) {J : Ideal A} (hJ : J.map a.hom = ⊤) :
    J.map c.hom = ⊤ := by
  rw [← h, CommRingCat.hom_comp, ← Ideal.map_map, hJ, Ideal.map_top]

/-- **Étale coverings of `R` are affine étale covers of `Spf R`**: the fibre products are completed tensor products. -/
theorem CompleteRing.IsEtaleCovering.isAffineEtaleCover {S : ι → CompleteRing.{u} p} {f : ∀ i, R ⟶ S i} (hf : CompleteRing.IsEtaleCovering f) :
    FormalFunctor.IsAffineEtaleCover (X := FormalFunctor.spf R) f := fun T (g : R ⟶ T) ↦ by
  obtain ⟨hf, hc⟩ := CompleteRing.isEtaleCovering_iff.mp hf
  choose T' r c sq h1 using fun i ↦ CompleteRing.exists_isPushout (hf i) g
  refine ⟨T', c, r, ⟨h1, fun J hJ ↦ ?_⟩, fun i ↦ (sq i).w.symm, fun i W k s w ↦ ?_⟩
  · obtain ⟨C, f', h, hf', H⟩ := exists_isCovering_over (g := (ofRing p).map g) hc (selfMap ((ofRing p).map g)) (ofBase_selfMap _)
    refine (EtaleGeometry.isCovering_iff _).mp hf' J fun i ↦ ?_
    have w : (ofRing p).map (f i) ≫ h i = (ofRing p).map g ≫ (incl (SpfCat.ring T)).map (f' i) := (H i).2.trans
      (congrArg ((ofRing p).map g ≫ ·) ((ofBase_map (X := SpfCat.ring T) (f' i)).symm.trans (Category.id_comp _)))
    let l : SpfCat.ring (T' i) ⟶ (incl (SpfCat.ring T)).obj (C i) := (sq i).desc (h i) ((incl (SpfCat.ring T)).map (f' i)) w
    have hl : (ofRing p).map (c i) ≫ l = (incl (SpfCat.ring T)).map (f' i) := (sq i).inr_desc _ _ w
    exact map_eq_top_of_comp (((EtaleGeometry.red (𝒜 := SpfCat.{u} p)).map_comp _ _).symm.trans (congrArg _ hl)) (hJ i)
  · let a : SpfCat.ring (T' i) ⟶ SpfCat.ring W := (sq i).desc ((ofRing p).map s) ((ofRing p).map k) w.symm
    have h2 : (ofRing p).map (r i) ≫ a = (ofRing p).map s := (sq i).inl_desc _ _ w.symm
    have h3 : (ofRing p).map (c i) ≫ a = (ofRing p).map k := (sq i).inr_desc _ _ w.symm
    exact ⟨a, ⟨h3, h2⟩, fun m ⟨h4, h5⟩ ↦ (sq i).hom_ext (k := (ofRing p).map m) (l := a) (h5.trans h2.symm) (h4.trans h3.symm)⟩

namespace BoundedPrismCat

/-- **Étale covers of `Spf R` induce étale covers of the prisms over `R`.** -/
theorem exists_etaleCover_over {A : BoundedPrismCat.{u} p} (ρ : SpfCat.ring R ⟶ (ofPrism p).obj A) {B : ι → EtaleRing R}
    (hB : (covers (SpfCat.ring R)).IsCovering fun i ↦ fromSelf (X := SpfCat.ring R) (B i)) :
    ∃ (C : ι → BoundedPrismCat.{u} p) (c : ∀ i, A ⟶ C i), (∀ i, isEtale p (c i)) ∧ isCover p (BoundedPrismCat.lift c) ∧
      ∀ i, ∃ r : SpfCat.ring (B i).obj.right ⟶ (ofPrism p).obj (C i), (ofRing p).map (B i).obj.hom ≫ r = ρ ≫ (ofPrism p).map (c i) := by
  obtain ⟨C, f', h, hf', H⟩ := exists_isCovering_over (g := ρ) hB (selfMap ρ) (ofBase_selfMap _)
  let C' (i : ι) : EtalePrism A := C i
  let f₁ (i : ι) : EtalePrism.self A ⟶ C' i := f' i
  have h1 (i : ι) : (EtalePrism.toPrism A).map (f₁ i) = (C' i).str := (Category.id_comp _).symm.trans (Under.w (f₁ i).hom)
  have h2 : isCover p (BoundedPrismCat.lift fun i ↦ (C' i).str) := by
    have h3 : isCover p (BoundedPrismCat.lift fun i ↦ (EtalePrism.toPrism A).map (f₁ i)) := hf'
    rwa [show (fun i ↦ (EtalePrism.toPrism A).map (f₁ i)) = fun i ↦ (C' i).str from funext h1] at h3
  exact ⟨fun i ↦ (EtalePrism.toPrism A).obj (C' i), fun i ↦ (C' i).str, fun i ↦ (C' i).property, h2, fun i ↦ ⟨h i, (H i).2⟩⟩

/-- **The base change of an étale cover of `Spf R` to a prism over `R`**: the members are pushouts. -/
theorem exists_isPushout_over {A : BoundedPrismCat.{u} p} (ρ : SpfCat.ring R ⟶ (ofPrism p).obj A) {S : ι → CompleteRing.{u} p} {f : ∀ i, R ⟶ S i}
    (hf : CompleteRing.IsEtaleCovering f) :
    ∃ (C : ι → BoundedPrismCat.{u} p) (c : ∀ i, A ⟶ C i) (r : ∀ i, SpfCat.ring (S i) ⟶ (ofPrism p).obj (C i)),
      (∀ i, isEtale p (c i)) ∧ isCover p (BoundedPrismCat.lift c) ∧ ∀ i, IsPushout ((ofRing p).map (f i)) ρ (r i) ((ofPrism p).map (c i)) := by
  obtain ⟨hf, hc⟩ := CompleteRing.isEtaleCovering_iff.mp hf
  have h (i : ι) : ∃ (C : BoundedPrismCat.{u} p) (c : A ⟶ C) (r : SpfCat.ring (S i) ⟶ (ofPrism p).obj C),
      isEtale p c ∧ IsPushout ((ofRing p).map (f i)) ρ r ((ofPrism p).map c) := by
    obtain ⟨D, r, c, sq, h1, -⟩ := EtaleGeometry.exists_isPushout (f := (ofRing p).map (f i)) (hf i) ρ
    obtain T | T := D
    · exact c.elim
    · exact ⟨T, c, r, h1, sq⟩
  choose C c r h1 sq using h
  refine ⟨C, c, r, h1, ?_, sq⟩
  obtain ⟨C', c', -, hc', hr⟩ := exists_etaleCover_over ρ hc
  refine (isCover_lift_iff _).mpr ⟨fun i ↦ isEtale_le_isFlat _ (h1 i), fun J hJ h ↦ ((isCover_lift_iff _).mp hc').2 J hJ fun i ↦ ?_⟩
  obtain ⟨r', hr'⟩ := hr i
  let l : C i ⟶ C' i := (sq i).desc r' ((ofPrism p).map (c' i)) hr'
  have hl : c i ≫ l = c' i := (sq i).inr_desc r' ((ofPrism p).map (c' i)) hr'
  rw [← hl, toRingHom_comp, ← Ideal.map_map, h i, Ideal.map_top]

end BoundedPrismCat

end TauCeti
