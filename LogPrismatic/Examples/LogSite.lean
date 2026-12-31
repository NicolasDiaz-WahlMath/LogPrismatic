/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.DisjointCover
public import LogPrismatic.Etale.LocallyCharted
public import LogPrismatic.Prismatic.CechObject
public import LogPrismatic.Prismatic.Log.LogPrismChart
public import LogPrismatic.Prismatic.OverFp
public import LogPrismatic.Examples.Site

/-!
# Tests for the general log site

These are tests 5 and 6 of `proofs.md`, 9.13, and small tests for the definitions of `proofs.md`, section 9. Test 1 is in
`LogPrismatic.Examples.Monodromy`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti

open BoundedPrismCat EtaleGeometry EtaleGeometry.PrelogStructure

variable {p : ℕ} [Fact p.Prime]

/-! ### Strict homomorphisms -/

section Strict

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {𝒪 : 𝒜 ⥤ CommRingCat.{u}} [IsEtaleSheaf 𝒪] {X X' : 𝒜} {g : X ⟶ X'}
  {L : PrelogStructure 𝒪 X} {L' : PrelogStructure 𝒪 X'} {h : HomOver g L.monoid L'.monoid}

/-- There is a homomorphism from a trivial log structure to every log structure. -/
theorem IsTrivial.exists_isOver (hL : L.IsLogStructure) (h1 : L.IsTrivial) (hL' : L'.IsLogStructure) :
    ∃ h : HomOver g L.monoid L'.monoid, IsOver g h := by
  obtain ⟨h, ⟨hh, -⟩, -⟩ := (hL.isChart_one h1).isAssociated.existsUnique_of_const (g := g) hL' 1 fun _ ↦
    (map_one _).trans ((congrArg _ (map_one (𝒪.map g).hom)).trans (map_one _)).symm
  exact ⟨h, hh⟩

/-- **Test 5 of `proofs.md`, 9.13**: the inverse image of a trivial log structure is trivial. By the previous theorem there are
homomorphisms to all other log structures. So in the definition of `LogPrismOver` the condition that the homomorphism is strict cannot be left out. -/
theorem IsTrivial.of_isInverseImage (hL : L.IsLogStructure) (h1 : L.IsTrivial) (H : IsInverseImage h) : L'.IsTrivial := by
  have hc := ((hL.isChart_one h1).isInverseImage_iff H.isLogStructure H.isOver
    (str_sections_comp (fun _ ↦ (map_one _).trans (map_one _).symm) H.isOver)).mp H
  refine hc.isAssociated.isUnit fun B (x : PUnit) ↦ ?_
  have hx : IsUnit x := isUnit_one
  exact hx.map ((const ((𝒪.map g).hom.toMonoidHom.comp (1 : PUnit.{u + 1} →* 𝒪.obj X))).str B)

end Strict

/-! ### Disjoint covers -/

section Disjoint

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {X : 𝒜}

/-- `X` is the disjoint union of one copy of `X`. -/
example : IsDisjointCover fun _ : Unit ↦ 𝟙 X where
  isEt _ := isEt_of_isIso _
  isCovering J h := by simpa [Ideal.map_id] using h ()
  epi _ := inferInstance
  disjoint h := (h rfl).elim

/-- `X` is not the disjoint union of two copies of `X`, unless it is empty. So the condition `disjoint` cannot be left out. -/
example (h : IsDisjointCover fun _ : Bool ↦ 𝟙 X) : Subsingleton (red.obj X) := h.disjoint Bool.false_ne_true (𝟙 X) (𝟙 X) rfl

end Disjoint

/-! ### Čech objects -/

section Cech

variable {𝒞 : Type*} [Category* 𝒞] (U : 𝒞 ⥤ BoundedPrismCat.{u} p) {S : 𝒞}

/-- An initial object with a principal ideal is a Čech object. -/
theorem IsCechObject.of_isInitial (hS : IsInitial S) (h : (U.obj S).prism.IsOrientable) : IsCechObject U S where
  isOrientable := h
  exists_coproduct Y _ := ⟨Y, 𝟙 Y, hS.to Y, (prismCover U).id_mem Y, fun _ k _ ↦ ⟨k, ⟨Category.id_comp k, hS.hom_ext _ _⟩,
    fun _ hl ↦ (Category.id_comp _).symm.trans hl.1⟩⟩

/-- For example `(ℤ_p, (p))` in `𝒫(𝔽_p)`. -/
example : IsCechObject (PrismsOver.toPrism p (.of (ZMod p))) PrismsOver.padicInt :=
  .of_isInitial _ PrismsOver.isInitialPadicInt (PrismsOver.isCrystalline _).isOrientable

/-- An object with the zero ring is not a Čech object, unless all objects have the zero ring. So the condition that the maps `Y ⟶ C` are covers
cannot be left out: the zero prism over `R` has all coproducts. -/
example (hS : IsCechObject U S) [Subsingleton (U.obj S).obj] (Y : 𝒞) (hY : (U.obj Y).prism.IsOrientable) : Subsingleton (U.obj Y).obj := by
  obtain ⟨C, f, g, hf, -⟩ := hS.exists_coproduct Y hY
  have h1 : Subsingleton (U.obj C).obj := (toHom (U.map g)).toRingHom.codomain_trivial
  have hf' : isCover p (U.map f) := hf
  exact subsingleton_of_adicIdeal_eq_top (((isCover_iff _).mp hf').2 _ le_rfl (Subsingleton.elim _ _))

end Cech

/-! ### The zero ring -/

section Zero

variable {R : CompleteRing.{u} p} [Subsingleton R.ring] {𝓛 : PrelogStructure (SpfCat.structureRing p) (SpfCat.ring R)}

/-- **Test 6 of `proofs.md`, 9.13**: all objects over the zero ring have the zero ring. -/
example (X : LogPrismOver 𝓛) : Subsingleton X.base.right.obj := PrismsOver.subsingleton_right X.base

include R in
/-- All log structures over the zero ring are trivial. -/
theorem isTrivial_of_subsingleton (h𝓛 : 𝓛.IsLogStructure) : 𝓛.IsTrivial := fun B x ↦ by
  have : Subsingleton ((SpfCat.structureRing p).obj (SpfCat.ring R)) := ‹Subsingleton R.ring›
  have h1 : Subsingleton ((SpfCat.structureRing p).obj ((incl _).obj B)) := ((SpfCat.structureRing p).map (ofBase B)).hom.codomain_trivial
  exact (h𝓛.isLogRing B).isUnit_of_apply (isUnit_of_subsingleton _)

/-- So the log structure gives no more objects than the prisms over the zero ring. -/
example (h𝓛 : 𝓛.IsLogStructure) : (LogPrismOver.toPrismsOver 𝓛).IsEquivalence :=
  LogPrismOver.isEquivalence_toPrismsOver h𝓛 (isTrivial_of_subsingleton h𝓛)

end Zero

end TauCeti
