/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.LogStructure

/-!
# The trivial log structure

The units of the structure sheaf form the trivial log structure `𝒪ˣ`. A log structure is trivial if all its sections are units. Then the
trivial monoid is a chart (`proofs.md`, 9.7 (b)).

## Main definitions

* `EtaleGeometry.PrelogStructure.unitLog 𝒪 X`: the trivial log structure.
* `EtaleGeometry.PrelogStructure.IsTrivial L`: all sections of `L` are units.

## Main results

* `EtaleGeometry.PrelogStructure.isLogStructure_unitLog`
* `EtaleGeometry.PrelogStructure.IsLogStructure.isChart_one`: the trivial monoid is a chart of a trivial log structure.

## Tau Ceti

Roadmap CrystallineCohomology, CR.5:log-algebra.1.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti

namespace EtaleGeometry

variable {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [EtaleGeometry 𝒜] {𝒪 : 𝒜 ⥤ CommRingCat.{u}} {X : 𝒜}

namespace PrelogStructure

variable (𝒪 X) in
/-- **The trivial log structure**: the units of the structure sheaf. -/
def unitLog : PrelogStructure 𝒪 X where
  monoid := {
    obj B := .of (𝒪.obj ((incl X).obj B))ˣ
    map f := CommMonCat.ofHom (Units.map (𝒪.map ((incl X).map f)).hom.toMonoidHom)
    map_id B := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ Units.ext (map_id_apply (ringMonoid 𝒪 X) B x.val))
    map_comp f f' := CommMonCat.hom_ext (MonoidHom.ext fun x ↦ Units.ext (map_comp_apply (ringMonoid 𝒪 X) f f' x.val)) }
  str _ := Units.coeHom _
  str_map _ _ := rfl

theorem isLogStructure_unitLog [IsEtaleSheaf 𝒪] : (unitLog 𝒪 X).IsLogStructure where
  isMonoidSheaf {ι _ B C} f hf (s : ∀ i, (𝒪.obj ((incl X).obj (C i)))ˣ) hs := by
    have hs' (i j : ι) {Z : Et X} (a : C i ⟶ Z) (b : C j ⟶ Z) (e : f i ≫ a = f j ≫ b) :
        (𝒪.map ((incl X).map a)).hom (s i).val = (𝒪.map ((incl X).map b)).hom (s j).val := congrArg Units.val (hs i j a b e)
    obtain ⟨a, ha, hau⟩ := (isMonoidSheaf_ringMonoid (X := X) 𝒪) f hf (fun i ↦ (s i).val) hs'
    have h1 : IsUnit (M := (ringMonoid 𝒪 X).obj B) a := IsMonoidSheaf.isUnit (isMonoidSheaf_ringMonoid (X := X) 𝒪) hf fun i ↦
      (congrArg (IsUnit (M := (ringMonoid 𝒪 X).obj (C i))) (ha i)).mpr (s i).isUnit
    exact ⟨h1.unit, fun i ↦ Units.ext (ha i), fun y hy ↦ Units.ext (hau _ fun i ↦ congrArg Units.val (hy i))⟩
  isLogRing _ := isLogRing_units

/-- A prelog structure is trivial if all its sections are units. -/
def IsTrivial (L : PrelogStructure 𝒪 X) : Prop := ∀ (B : Et X) (x : L.monoid.obj B), IsUnit x

theorem isTrivial_unitLog : (unitLog 𝒪 X).IsTrivial := fun B x ↦ Group.isUnit (α := (𝒪.obj ((incl X).obj B))ˣ) x

/-- **The trivial monoid is a chart of a trivial log structure** (`proofs.md`, 9.7 (b)). -/
theorem IsLogStructure.isChart_one {L : PrelogStructure 𝒪 X} (hL : L.IsLogStructure) (h : L.IsTrivial) :
    IsChart (φ := (1 : PUnit.{u + 1} →* 𝒪.obj X)) hL 1 fun _ ↦ (map_one _).trans (map_one _).symm := by
  refine .of_bijective fun B ↦ ⟨fun x y e ↦ ?_, fun x ↦ ?_⟩
  · have h1 (x : Logification ((const (1 : PUnit.{u + 1} →* 𝒪.obj X)).str B)) : IsUnit (Logification.toRing _ x) := by
      obtain ⟨m, v, rfl⟩ := Logification.exists_eq x
      have h2 : (const (1 : PUnit.{u + 1} →* 𝒪.obj X)).str B m = 1 := map_one _
      rw [map_mul, Logification.toRing_of, Logification.toRing_unit, h2, one_mul]
      exact v.isUnit
    refine ((const (1 : PUnit.{u + 1} →* 𝒪.obj X)).isLogRing_logify B).eq_of_apply_eq ?_ (h1 x)
    exact (str_constHom hL _ _ B x).symm.trans ((congrArg (L.str B) e).trans (str_constHom hL _ _ B y))
  · have h1 : IsUnit (L.str B x) := (h B x).map (L.str B)
    have h2 := (str_constHom hL (φ := (1 : PUnit.{u + 1} →* 𝒪.obj X)) 1 (fun _ ↦ (map_one _).trans (map_one _).symm) B
      (Logification.unit _ h1.unit)).trans (Logification.toRing_unit _)
    exact ⟨Logification.unit _ h1.unit, (hL.isLogRing B).eq_of_apply_eq h2 (h2 ▸ h1.unit.isUnit)⟩

end PrelogStructure

end EtaleGeometry

end TauCeti
