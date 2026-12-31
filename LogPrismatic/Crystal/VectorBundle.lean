/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Reduction
public import LogPrismatic.Crystal.Sheaf
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Descent for vector bundles

Let `𝒪` be a functor from `𝒟` to commutative rings, complete for ideals `J X`, and let `K` be a class of covers modulo the powers of `J`.
Vector bundles satisfy the sheaf condition for the covers in `K`, and are determined by their values on the objects with a property `P`,
if every object has a cover with this property (`proofs.md`, 5.9). The rings `𝒪 X` themselves need not satisfy descent for modules: the
map `𝒪 X → 𝒪 Y` of a cover is faithfully flat only modulo the powers of `J`.

## Main results

* `OModule.existsUnique_extend`: maps into a sheaf extend uniquely from the objects with property `P`.
* `VectorBundle.isEquivalence_restrict_of_isCoverClass`: the equivalence for vector bundles if the covers are faithfully flat.
* `OModule.Reductions.isSheaf`, `OModule.IsVectorBundle.isSheaf`: the sheaf condition.
* `VectorBundle.isEquivalence_restrict`: the equivalence for complete rings.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2.
-/

@[expose] public section

open CategoryTheory Opposite

namespace TauCeti

universe u v w

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 : 𝒟 ⥤ CommRingCat.{u}} {K : MorphismProperty 𝒟} {P : ObjectProperty 𝒟}

namespace OModule

/-- **Maps into a sheaf extend uniquely** from the objects with property `P`, if every object has a cover with this property. -/
theorem existsUnique_extend {N M : OModule 𝒪} (hM : M.IsSheaf K)
    (hpo : ∀ {X Y X' : 𝒟} (f : X ⟶ Y) (g : X ⟶ X'), K f → ∃ (B : 𝒟) (h : Y ⟶ B) (i : X' ⟶ B), f ≫ h = g ≫ i ∧ K i)
    (hP : ∀ {X Y : 𝒟}, (X ⟶ Y) → P X → P Y) (hK : ∀ X : 𝒟, ∃ (C : 𝒟) (f : X ⟶ C), K f ∧ P C)
    (φ : (restrict P.ι).obj N ⟶ (restrict P.ι).obj M) :
    ∃! ψ : N ⟶ M, ∀ (X : 𝒟) (hX : P X) (x : N.obj X), ψ.app X x = φ.app ⟨X, hX⟩ x := by
  have inj {X Y : 𝒟} {f : X ⟶ Y} (hf : K f) {x y : M.obj X} (h : M.map f x = M.map f y) : x = y :=
    (hM f hf (M.map f y) fun a b e ↦ by rw [← M.map_comp, ← M.map_comp, e]).unique h rfl
  let φ' {X : 𝒟} (hX : P X) : N.obj X →ₗ[𝒪.obj X] M.obj X := φ.app ⟨X, hX⟩
  have nat {X Y : 𝒟} (hX : P X) (hY : P Y) (a : X ⟶ Y) (x : N.obj X) : φ' hY (N.map a x) = M.map a (φ' hX x) :=
    φ.naturality (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (ObjectProperty.homMk a) x
  -- the value on `x` is characterized by its images at all objects with property `P`
  have key (X : 𝒟) (x : N.obj X) : ∃ y : M.obj X, ∀ {Z : 𝒟} (hZ : P Z) (g : X ⟶ Z), M.map g y = φ' hZ (N.map g x) := by
    obtain ⟨C, f, hf, hC⟩ := hK X
    obtain ⟨y, hy, -⟩ := hM f hf (φ' hC (N.map f x)) fun {Z} a b h ↦ by
      rw [← nat hC (hP a hC), ← nat hC (hP a hC), ← N.map_comp, ← N.map_comp, h]
    refine ⟨y, fun {Z} hZ g ↦ ?_⟩
    obtain ⟨B, h, i, e, hi⟩ := hpo f g hf
    have hB := hP h hC
    refine inj hi ?_
    rw [← M.map_comp, ← e, M.map_comp, hy, ← nat hC hB, ← nat hZ hB, ← N.map_comp, ← N.map_comp, e]
  have hext {X : 𝒟} {y y' : M.obj X} (h : ∀ {Z : 𝒟} (_ : P Z) (g : X ⟶ Z), M.map g y = M.map g y') : y = y' := by
    obtain ⟨C, f, hf, hC⟩ := hK X
    exact inj hf (h hC f)
  choose m hm using key
  refine ⟨⟨fun X ↦ { toFun := m X, map_add' := fun x y ↦ hext fun hZ g ↦ ?_, map_smul' := fun a x ↦ hext fun hZ g ↦ ?_ },
    fun {X Y} a x ↦ hext fun hZ g ↦ ?_⟩, fun X hX x ↦ ?_, fun ψ hψ ↦ hom_ext fun X x ↦ hext fun hZ g ↦ ?_⟩
  · rw [map_add, hm X _ hZ, hm X _ hZ, hm X _ hZ, map_add, map_add]
  · rw [RingHom.id_apply, map_smulₛₗ, hm X _ hZ, hm X _ hZ, map_smulₛₗ, map_smul]
  · change M.map g (m Y (N.map a x)) = M.map g (M.map a (m X x))
    rw [hm Y _ hZ, ← M.map_comp, hm X _ hZ, N.map_comp]
  · refine hext fun hZ g ↦ ?_
    change M.map g (m X x) = M.map g (φ' hX x)
    rw [hm X x hZ, nat hX hZ]
  · refine (ψ.naturality g x).symm.trans ((hψ _ hZ _).trans ?_)
    exact (hm X x hZ g).symm

/-- A crystal is a vector bundle if every object has a faithfully flat map to an object where the value is finite projective. -/
theorem IsCrystal.isVectorBundle {F : OModule 𝒪} (hF : IsCrystal 𝒪 F) (h : ∀ X : 𝒟, ∃ (Y : 𝒟) (f : X ⟶ Y),
    (𝒪.map f).hom.FaithfullyFlat ∧ Module.Finite (𝒪.obj Y) (F.obj Y) ∧ Module.Projective (𝒪.obj Y) (F.obj Y)) : F.IsVectorBundle := by
  have key (X : 𝒟) : Module.Finite (𝒪.obj X) (F.obj X) ∧ Module.Projective (𝒪.obj X) (F.obj X) := by
    obtain ⟨Y, f, hf, h1, h2⟩ := h X
    have : Module.FaithfullyFlat (𝒪.obj X) (Along (𝒪.map f).hom) := hf
    have h3 : Module.Finite (𝒪.obj Y) (Pullback (𝒪.map f).hom (F.obj X)) := .equiv (hF f).equiv.symm
    have h4 : Module.Projective (𝒪.obj Y) (Pullback (𝒪.map f).hom (F.obj X)) := .of_equiv (hF f).equiv.symm
    have h5 : Module.FinitePresentation (𝒪.obj Y) (Pullback (𝒪.map f).hom (F.obj X)) := Module.finitePresentation_of_projective _ _
    have h6 : Module.FinitePresentation (𝒪.obj X) (F.obj X) := Pullback.finitePresentation_of_faithfullyFlat (𝒪.map f).hom
    have h7 : Module.Flat (𝒪.obj Y) (Pullback (𝒪.map f).hom (F.obj X)) := inferInstance
    have h7 : Module.Flat (Along (𝒪.map f).hom) (TensorProduct (𝒪.obj X) (Along (𝒪.map f).hom) (F.obj X)) := h7
    have h8 : Module.Flat (𝒪.obj X) (F.obj X) := Module.Flat.of_flat_tensorProduct _ _ (Along (𝒪.map f).hom)
    exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩
  exact ⟨hF, fun X ↦ (key X).1, fun X ↦ (key X).2⟩

section Adic

variable {J : IdealOn 𝒪} (HK : IsAdicCoverClass J K)

include HK in
/-- **The sheaf condition for complete modules** (`proofs.md`, 5.5 (c) and 5.9): if the reductions of `F` form a crystal, and the values of
`F` are complete, then `F` satisfies the sheaf condition for the covers in `K`. -/
theorem Reductions.isSheaf {F : OModule 𝒪} {G : OModule J.truncate} (R : Reductions J F G) (hG : IsCrystal J.truncate G)
    [∀ X, IsAdicComplete (J.ideal X) (F.obj X)] : F.IsSheaf K := fun {X Y} f hf y hy ↦ by
  have h1 {Z Z' : 𝒟} (a : Z ⟶ Z') (n : ℕᵒᵖ) (x : F.obj Z) := R.map_ρ (p := (Z, n)) (p' := (Z', n)) ⟨a, 𝟙 n⟩ x
  have h2 (n : ℕᵒᵖ) : ∃! x : G.obj (X, n), G.map (X := (X, n)) (Y := (Y, n)) ⟨f, 𝟙 n⟩ x = R.ρ Y n y :=
    (hG.restrict (Prod.sectL 𝒟 n)).isSheaf (HK.level n.unop) f hf (R.ρ Y n y) fun {Z} a b e ↦
      (h1 a n y).trans ((congrArg _ (hy a b e)).trans (h1 b n y).symm)
  choose x hx hu using h2
  obtain ⟨z, hz, hz'⟩ := (R.value X).existsUnique x fun {n m} e ↦ by
    refine hu m _ ?_
    refine Eq.trans ?_ (((R.value Y).map_ρ e y))
    refine Eq.trans ?_ (congrArg (G.map (X := (Y, n)) (Y := (Y, m)) ⟨𝟙 Y, e⟩) (hx n))
    refine (G.map_comp (X := (X, n)) (Y := (X, m)) (Z := (Y, m)) ⟨𝟙 X, e⟩ ⟨f, 𝟙 m⟩ _).symm.trans
      (Eq.trans ?_ (G.map_comp (X := (X, n)) (Y := (Y, n)) (Z := (Y, m)) ⟨f, 𝟙 n⟩ ⟨𝟙 Y, e⟩ _))
    exact congrArg (fun k ↦ G.map k (x n)) (Prod.ext ((Category.id_comp f).trans (Category.comp_id f).symm) (Subsingleton.elim _ _))
  refine ⟨z, (R.value Y).ext fun n ↦ ?_, fun z' h' ↦ hz' z' fun n ↦ hu n _ ?_⟩
  · refine (h1 f n z).symm.trans ((congrArg _ (hz n)).trans (hx n))
  · refine (h1 f n z').trans (congrArg _ h')

include HK in
/-- **Vector bundles over complete rings are sheaves** (`proofs.md`, 5.9). -/
theorem IsVectorBundle.isSheaf [J.IsComplete] {F : OModule 𝒪} (hF : F.IsVectorBundle) : F.IsSheaf K :=
  have (X : 𝒟) : IsAdicComplete (J.ideal X) (F.obj X) := VectorBundle.isAdicComplete_obj J ⟨F, hF⟩ X
  (reductions J F).isSheaf HK ((hF.isCrystal.restrict _).baseChange J.toTruncate)

end Adic

end OModule

/-- The ideals `J X`, restricted along a functor. -/
def IdealOn.restrict {𝒟' : Type*} [Category* 𝒟'] (J : IdealOn 𝒪) (G : 𝒟' ⥤ 𝒟) : IdealOn (G ⋙ 𝒪) where
  ideal X := J.ideal (G.obj X)
  map_ideal f := J.map_ideal (G.map f)

instance {𝒟' : Type*} [Category* 𝒟'] (J : IdealOn 𝒪) (G : 𝒟' ⥤ 𝒟) [J.IsComplete] : (J.restrict G).IsComplete :=
  ⟨fun X ↦ IdealOn.IsComplete.isAdicComplete (J := J) (G.obj X)⟩

namespace VectorBundle

variable (hP : ∀ {X Y : 𝒟}, (X ⟶ Y) → P X → P Y) (hK : ∀ X : 𝒟, ∃ (C : 𝒟) (f : X ⟶ C), K f ∧ P C)

include hP hK in
/-- **Descent for vector bundles** along faithfully flat covers (`proofs.md`, 5.7 (b)). -/
theorem isEquivalence_restrict_of_isCoverClass (HK : IsCoverClass 𝒪 K) : (restrict (𝒪 := 𝒪) P.ι).IsEquivalence := by
  have h1 := Crystal.isEquivalence_restrict (P := P) HK hP hK
  exact
    { faithful := ⟨fun {F G f g} h ↦ ObjectProperty.hom_ext _ (congrArg (fun k ↦ k.hom)
        ((Crystal.restrict (𝒪 := 𝒪) P.ι).map_injective (X := toCrystal.obj F) (Y := toCrystal.obj G)
          (a₁ := ObjectProperty.homMk f.hom) (a₂ := ObjectProperty.homMk g.hom)
          (ObjectProperty.hom_ext _ (congrArg (fun k ↦ k.hom) h))))⟩
      full := ⟨fun {F G} f ↦ by
        obtain ⟨g, hg⟩ := (Crystal.restrict (𝒪 := 𝒪) P.ι).map_surjective (X := toCrystal.obj F) (Y := toCrystal.obj G)
          (ObjectProperty.homMk f.hom)
        exact ⟨ObjectProperty.homMk g.hom, ObjectProperty.hom_ext _ (congrArg (fun k ↦ k.hom) hg)⟩⟩
      essSurj := ⟨fun F ↦ by
        let e := (Crystal.restrict (𝒪 := 𝒪) P.ι).objObjPreimageIso (toCrystal.obj F)
        let e' : (OModule.restrict P.ι).obj ((Crystal.restrict (𝒪 := 𝒪) P.ι).objPreimage (toCrystal.obj F)).obj ≅ F.obj :=
          (ObjectProperty.ι _).mapIso e
        have h2 := F.property.of_iso e'.symm
        refine ⟨⟨_, OModule.IsCrystal.isVectorBundle (ObjectProperty.FullSubcategory.property _) fun X ↦ ?_⟩,
          ⟨ObjectProperty.isoMk _ e'⟩⟩
        obtain ⟨C, f, hf, hC⟩ := hK X
        exact ⟨C, f, HK.faithfullyFlat f hf, h2.finite ⟨C, hC⟩, h2.projective ⟨C, hC⟩⟩⟩ }

variable {J : IdealOn 𝒪} (HK : IsAdicCoverClass J K)

include HK hP hK in
/-- **Descent for vector bundles over complete rings** (`proofs.md`, 5.9): vector bundles on `𝒟` are the same as vector bundles on the
objects with property `P`, if every object has a cover with this property. -/
theorem isEquivalence_restrict [J.IsComplete] : (restrict (𝒪 := 𝒪) P.ι).IsEquivalence := by
  have hext {F G : VectorBundle 𝒪} := OModule.existsUnique_extend (N := F.obj) (G.property.isSheaf HK) (fun f g hf ↦ by
    obtain ⟨B, h, i, sq, hi, -⟩ := HK.exists_isPushout f g hf
    exact ⟨B, h, i, sq.w, hi⟩) hP hK
  refine { faithful := ⟨fun {F G f g} h ↦ ?_⟩, full := ⟨fun {F G} f ↦ ?_⟩, essSurj := ⟨fun F ↦ ?_⟩ }
  · exact ObjectProperty.hom_ext _ ((hext ((restrict (𝒪 := 𝒪) P.ι).map g).hom).unique
      (fun X hX x ↦ congrArg (fun k ↦ k.hom.app ⟨X, hX⟩ x) h) fun _ _ _ ↦ rfl)
  · obtain ⟨g, hg, -⟩ := hext f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ (OModule.hom_ext fun X x ↦ hg X.obj X.property x)⟩
  -- the reductions of `F` come from vector bundles on `𝒟`
  let J' := J.restrict P.ι
  let P' : ObjectProperty (𝒟 × ℕᵒᵖ) := fun p ↦ P p.1
  let E : P'.FullSubcategory ⥤ P.FullSubcategory × ℕᵒᵖ :=
    { obj := fun p ↦ (⟨p.obj.1, p.property⟩, p.obj.2), map := fun f ↦ (ObjectProperty.homMk f.hom.1, f.hom.2) }
  let E' : P.FullSubcategory × ℕᵒᵖ ⥤ P'.FullSubcategory :=
    { obj := fun p ↦ ⟨(p.1.obj, p.2), p.1.property⟩, map := fun f ↦ ObjectProperty.homMk (f.1.hom, f.2) }
  let G := (truncate J').obj F
  let G' : VectorBundle (P'.ι ⋙ J.truncate) := (restrict E).obj G
  have h1 := isEquivalence_restrict_of_isCoverClass (P := P') (fun f h ↦ hP f.1 h) (fun p ↦ by
    obtain ⟨C, f, hf, hC⟩ := hK p.1
    exact ⟨(C, p.2), ⟨f, 𝟙 _⟩, ⟨hf, rfl⟩, hC⟩) HK.truncate
  let H := (restrict (𝒪 := J.truncate) P'.ι).objPreimage G'
  let e : (restrict (𝒪 := J.truncate) P'.ι).obj H ≅ G' := (restrict (𝒪 := J.truncate) P'.ι).objObjPreimageIso G'
  have h2 := isEquivalence_truncate J
  have h3 := isEquivalence_truncate J'
  let F' := (truncate J).objPreimage H
  let e₁ : (truncate J).obj F' ≅ H := (truncate J).objObjPreimageIso H
  let e₂ : (truncate J').obj ((restrict (𝒪 := 𝒪) P.ι).obj F') ≅ (truncate J').obj F :=
    (restrict (𝒪 := P'.ι ⋙ J.truncate) E').mapIso ((restrict (𝒪 := J.truncate) P'.ι).mapIso e₁ ≪≫ e)
  exact ⟨F', ⟨(truncate J').preimageIso e₂⟩⟩

end VectorBundle

end TauCeti
