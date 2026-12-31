/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Extension
public import LogPrismatic.Pullback.Edge
public import Mathlib.CategoryTheory.Sites.IsSheafFor

/-!
# Crystals are the quasi-coherent sheaves

Let `𝒪` be a functor from `𝒟` to commutative rings, with a class `K` of covers as in `Crystal/Extension.lean`. We regard `𝒟ᵒᵖ` as a
site. Every crystal is a sheaf, and the crystals are exactly the quasi-coherent sheaves of `𝒪`-modules, that is, the
sheaves which locally have a presentation by free modules. This contains `proofs.md`, 5.7 (c).

## Main definitions

* `OModule.IsSheaf K`: the sheaf condition for the covers in `K`.
* `OModule.presheaf`: the underlying presheaf of sets on `𝒟ᵒᵖ`.
* `OModule.Presentation`: a presentation `𝒪^(I) → 𝒪^(L) → M → 0` on the objects under `Y`, exact as a sequence of sheaves.
* `OModule.IsQuasicoherent K`: every object has a cover on which there is a presentation.

## Main results

* `OModule.IsCrystal.isSheaf`: crystals are sheaves.
* `OModule.isCrystal_iff`: a module over `𝒪` is a crystal if and only if it is a quasi-coherent sheaf.

## Mathlib

Mathlib has `SheafOfModules.IsQuasicoherent`, for noncommutative rings and with sheafified free modules. The definition here spells out
what exactness in the category of sheaves means for elements.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 : 𝒟 ⥤ CommRingCat.{u}} {K : MorphismProperty 𝒟}

namespace OModule

/-- The sheaf condition for one map `f`. -/
def IsSheafFor (M : OModule 𝒪) {X Y : 𝒟} (f : X ⟶ Y) : Prop :=
  ∀ y : M.obj Y, (∀ {Z : 𝒟} (a b : Y ⟶ Z), f ≫ a = f ≫ b → M.map a y = M.map b y) → ∃! x, M.map f x = y

variable (K) in
/-- The sheaf condition for the covers in `K`. -/
def IsSheaf (M : OModule 𝒪) : Prop := ∀ {X Y : 𝒟} (f : X ⟶ Y), K f → M.IsSheafFor f

/-- The underlying presheaf of sets on `𝒟ᵒᵖ`. -/
def presheaf (M : OModule 𝒪) : 𝒟ᵒᵖᵒᵖ ⥤ Type u where
  obj X := M.obj X.unop.unop
  map a := ↾(M.map a.unop.unop)
  map_id X := by ext x; exact M.map_id _ x
  map_comp a b := by ext x; exact M.map_comp _ _ x

/-- The sheaf condition is the one in Mathlib. -/
theorem isSheafFor_iff (M : OModule 𝒪) {X Y : 𝒟} (f : X ⟶ Y) :
    M.IsSheafFor f ↔ Presieve.IsSheafFor M.presheaf (Presieve.singleton f.op) := by
  rw [Presieve.isSheafFor_singleton]
  refine forall_congr' fun y ↦ imp_congr ⟨fun h Z a b e ↦ h a.unop b.unop (congrArg Quiver.Hom.unop e),
    fun h Z a b e ↦ h a.op b.op (congrArg Quiver.Hom.op e)⟩ Iff.rfl

/-! ### Presentations -/

/-- A *presentation* `𝒪^(I) → 𝒪^(L) → M → 0` on the objects under `Y`: generators `s` and relations `t` over `Y`, such that locally every
section is a combination of the generators, and every relation between the generators is a combination of the given
relations. -/
structure Presentation (K : MorphismProperty 𝒟) (M : OModule 𝒪) (Y : 𝒟) where
  /-- The index set of the relations. -/
  I : Type u
  /-- The index set of the generators. -/
  L : Type u
  /-- The generators. -/
  s : L → M.obj Y
  /-- The relations. -/
  t : I → L →₀ 𝒪.obj Y
  relation : ∀ i, Finsupp.linearCombination (𝒪.obj Y) s (t i) = 0
  exists_mem_span : ∀ {Z : 𝒟} (g : Y ⟶ Z) (m : M.obj Z), ∃ (Z' : 𝒟) (h : Z ⟶ Z'), K h ∧
    M.map h m ∈ Submodule.span (𝒪.obj Z') (Set.range fun l ↦ M.map (g ≫ h) (s l))
  exists_mem_relations : ∀ {Z : 𝒟} (g : Y ⟶ Z) (c : L →₀ 𝒪.obj Z),
    Finsupp.linearCombination (𝒪.obj Z) (fun l ↦ M.map g (s l)) c = 0 → ∃ (Z' : 𝒟) (h : Z ⟶ Z'), K h ∧
      c.mapRange (𝒪.map h).hom (map_zero _) ∈
        Submodule.span (𝒪.obj Z') (Set.range fun i ↦ (t i).mapRange (𝒪.map (g ≫ h)).hom (map_zero _))

variable (K) in
/-- A module over `𝒪` is *quasi-coherent* if every object `X` has a cover `X ⟶ Y` with a presentation on the objects under `Y`. -/
def IsQuasicoherent (M : OModule 𝒪) : Prop :=
  ∀ X : 𝒟, ∃ (Y : 𝒟) (f : X ⟶ Y), K f ∧ Nonempty (Presentation K M Y)

section Local

variable (HK : IsCoverClass 𝒪 K) {M : OModule 𝒪} {Y : 𝒟}

/-- The module over `𝒪 Y` with the generators and relations of a presentation. -/
abbrev Presentation.module (p : Presentation K M Y) : Type u :=
  (p.L →₀ 𝒪.obj Y) ⧸ Submodule.span (𝒪.obj Y) (Set.range p.t)

/-- The map from the module with the generators and relations of a presentation. -/
noncomputable def Presentation.toObj (p : Presentation K M Y) : p.module →ₗ[𝒪.obj Y] M.obj Y :=
  Submodule.liftQ _ (Finsupp.linearCombination (𝒪.obj Y) p.s) (Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact p.relation i))

/-- The map from the base change of that module. -/
noncomputable def Presentation.toObjOver (p : Presentation K M Y) {Z : 𝒟} (g : Y ⟶ Z) :
    Pullback (𝒪.map g).hom p.module →ₗ[𝒪.obj Z] M.obj Z :=
  Pullback.lift ((M.map g).comp p.toObj)

theorem Presentation.toObjOver_trans (p : Presentation K M Y) {Z Z' : 𝒟} (g : Y ⟶ Z) (h : Z ⟶ Z')
    (x : Pullback (𝒪.map g).hom p.module) :
    p.toObjOver (g ≫ h) (Pullback.trans _ (hom_comp g h) x) = M.map h (p.toObjOver g x) :=
  Pullback.lift_trans (M := p.module) (hom_comp g h) (l := (M.map g).comp p.toObj)
    (l' := (M.map (g ≫ h)).comp p.toObj) (n := M.map h) (fun _ ↦ (M.map_comp g h _).symm) x

/-- The base change of the module, in terms of generators. -/
noncomputable def Presentation.gen (p : Presentation K M Y) {Z : 𝒟} (g : Y ⟶ Z) :
    (p.L →₀ 𝒪.obj Z) →ₗ[𝒪.obj Z] Pullback (𝒪.map g).hom p.module :=
  Finsupp.linearCombination _ fun l ↦ Pullback.mk (𝒪.map g).hom _
    (Submodule.mkQ _ (Finsupp.single l 1))

theorem Presentation.gen_mapRange (p : Presentation K M Y) {Z : 𝒟} (g : Y ⟶ Z) (c : p.L →₀ 𝒪.obj Y) :
    p.gen g (c.mapRange (𝒪.map g).hom (map_zero _)) = Pullback.mk (𝒪.map g).hom _ (Submodule.Quotient.mk c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapRange_add (map_add _), map_add, hx, hy, Submodule.Quotient.mk_add, map_add]
  | single l a =>
    rw [Finsupp.mapRange_single, gen, Finsupp.linearCombination_single, ← Pullback.mk_smul, ← map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

theorem Presentation.gen_surjective (p : Presentation K M Y) {Z : 𝒟} (g : Y ⟶ Z) : Function.Surjective (p.gen g) := by
  intro x
  induction x using Pullback.induction with
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩
  | smul_mk r m =>
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact ⟨r • c.mapRange (𝒪.map g).hom (map_zero _), by rw [map_smul, p.gen_mapRange]⟩

theorem Presentation.toObjOver_gen (p : Presentation K M Y) {Z : 𝒟} (g : Y ⟶ Z) (c : p.L →₀ 𝒪.obj Z) :
    p.toObjOver g (p.gen g c) = Finsupp.linearCombination (𝒪.obj Z) (fun l ↦ M.map g (p.s l)) c := by
  refine LinearMap.congr_fun (f := p.toObjOver g ∘ₗ p.gen g) (Finsupp.lhom_ext fun l a ↦ ?_) c
  rw [LinearMap.comp_apply, gen, Finsupp.linearCombination_single, map_smul, toObjOver, Pullback.lift_mk]
  simp [toObj]

theorem Presentation.trans_gen (p : Presentation K M Y) {Z Z' : 𝒟} (g : Y ⟶ Z) (h : Z ⟶ Z') (c : p.L →₀ 𝒪.obj Z) :
    Pullback.trans _ (hom_comp g h) (p.gen g c) = p.gen (g ≫ h) (c.mapRange (𝒪.map h).hom (map_zero _)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapRange_add (map_add _), map_add, map_add, map_add, hx, hy]
  | single l a =>
    rw [Finsupp.mapRange_single, gen, gen, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smulₛₗ,
      Pullback.trans_mk]

include HK in
theorem Presentation.toObjOver_injective (p : Presentation K M Y) {Z : 𝒟} (g : Y ⟶ Z) :
    Function.Injective (p.toObjOver g) := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
  obtain ⟨c, rfl⟩ := p.gen_surjective g x
  rw [p.toObjOver_gen] at hx
  obtain ⟨Z', h, hh, hc⟩ := p.exists_mem_relations g c hx
  refine (Pullback.isBaseChangeMap_trans (hom_comp g h)).injective (HK.faithfullyFlat h hh) ?_
  rw [map_zero, p.trans_gen]
  have h1 : Submodule.span (𝒪.obj Z') (Set.range fun i ↦ (p.t i).mapRange (𝒪.map (g ≫ h)).hom (map_zero _)) ≤
      (p.gen (g ≫ h)).ker := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    change p.gen (g ≫ h) _ = 0
    have h2 : p.t i ∈ Submodule.span (𝒪.obj Y) (Set.range p.t) := Submodule.subset_span ⟨i, rfl⟩
    rw [p.gen_mapRange, (Submodule.Quotient.mk_eq_zero _).mpr h2, map_zero])
  exact h1 hc

include HK in
theorem Presentation.toObjOver_surjective (p : Presentation K M Y) (hM : M.IsSheaf K) {Z : 𝒟} (g : Y ⟶ Z) :
    Function.Surjective (p.toObjOver g) := fun m ↦ by
  obtain ⟨Z', h, hh, hm⟩ := p.exists_mem_span g m
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hm
  have hw : p.toObjOver (g ≫ h) (p.gen (g ≫ h) c) = M.map h m := by
    rw [p.toObjOver_gen, ← hc]
    rfl
  obtain ⟨B, i₁, i₀, sq, -, sq'⟩ := HK.exists_isPushout h h hh
  -- the two images of the local solution over the pushout agree
  let n : ∀ (i : Z' ⟶ B) (_ : h ≫ i = h ≫ i₀), Pullback (𝒪.map (g ≫ h)).hom p.module →ₛₗ[(𝒪.map i).hom]
      Pullback (𝒪.map (g ≫ h ≫ i₀)).hom p.module := fun i hi ↦
    Pullback.trans _ ((hom_comp (g ≫ h) i).trans (by rw [Category.assoc, hi]))
  have hn : ∀ i hi x, p.toObjOver (g ≫ h ≫ i₀) (n i hi x) = M.map i (p.toObjOver (g ≫ h) x) := fun i hi x ↦
    Pullback.lift_trans _ (n := M.map i) (fun _ ↦ by
      change M.map i (M.map _ _) = M.map _ _
      rw [← M.map_comp, Category.assoc, hi]) x
  have hi := sq.w
  obtain ⟨w, hw'⟩ := IsBaseChangeMap.exists_of_eq (HK.faithfullyFlat h hh) (hom_comp_eq (𝒪 := 𝒪) hi.symm)
    (Pullback.isBaseChangeMap_trans (M := p.module) (hom_comp g h)) (n₀ := n i₀ rfl) (n₁ := n i₁ hi)
    (IsBaseChangeMap.of_isPushout sq' _ (Pullback.isBaseChangeMap_trans _))
    (fun x ↦ p.toObjOver_injective HK _ (by
      rw [hn i₀ rfl, hn i₁ hi, p.toObjOver_trans, ← M.map_comp, ← M.map_comp, hi]))
    (y := p.gen (g ≫ h) c) (p.toObjOver_injective HK _ (by
      rw [hn i₀ rfl, hn i₁ hi, hw, ← M.map_comp, ← M.map_comp, hi]))
  refine ⟨w, (hM h hh (M.map h m) fun a b e ↦ by rw [← M.map_comp, ← M.map_comp, e]).unique ?_ rfl⟩
  rw [← p.toObjOver_trans, hw', hw]

include HK in
/-- A sheaf with a presentation over `Y` satisfies base change for the objects under `Y`. -/
theorem Presentation.isBaseChangeMap (p : Presentation K M Y) (hM : M.IsSheaf K) {Z Z' : 𝒟} (g : Y ⟶ Z) (h : Z ⟶ Z') :
    IsBaseChangeMap (𝒪.map h).hom (M.map h) := by
  have h1 : ∀ {Z : 𝒟} (g : Y ⟶ Z), IsBaseChangeMap (𝒪.map g).hom ((M.map g).comp p.toObj) := fun g ↦
    ⟨p.toObjOver_injective HK g, p.toObjOver_surjective HK hM g⟩
  exact ((h1 g).trans_iff (hom_comp g h) (l' := M.map h) (l'' := (M.map (g ≫ h)).comp p.toObj)
    fun _ ↦ M.map_comp g h _).mp (h1 _)

end Local

/-! ### Crystals and quasi-coherent sheaves -/

section Main

variable (HK : IsCoverClass 𝒪 K) {M : OModule 𝒪}

include HK in
/-- **Crystals are sheaves.** -/
theorem IsCrystal.isSheaf (hM : IsCrystal 𝒪 M) : M.IsSheaf K := fun {X Y} f hf y hy ↦ by
  let F : Crystal ((⊤ : ObjectProperty 𝒟).ι ⋙ 𝒪) := (Crystal.restrict _).obj ⟨M, hM⟩
  exact Crystal.existsUnique_of_isBaseChangeMap (P := ⊤) HK (fun _ _ ↦ trivial) F hf (hC := trivial) (hM f)
    (fun _ a b h m ↦ ((M.map_comp f a m).symm.trans (by rw [h])).trans (M.map_comp f b m)) (y := y)
    fun _ a b h ↦ hy a b h

/-- A crystal has a presentation over every object: generators and relations of its value. -/
theorem IsCrystal.nonempty_presentation [K.ContainsIdentities] (hM : IsCrystal 𝒪 M) (Y : 𝒟) :
    Nonempty (Presentation K M Y) := by
  refine ⟨⟨{t : M.obj Y →₀ 𝒪.obj Y // Finsupp.linearCombination (𝒪.obj Y) id t = 0}, M.obj Y, id, Subtype.val, fun i ↦ i.2,
    fun {Z} g m ↦ ⟨Z, 𝟙 Z, K.id_mem Z, ?_⟩, fun {Z} g c hc ↦ ⟨Z, 𝟙 Z, K.id_mem Z, ?_⟩⟩⟩
  · rw [M.map_id, Category.comp_id]
    induction m using (hM g).induction with
    | smul b m => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    | add x y hx hy => exact add_mem hx hy
  · have h0 : c.mapRange (𝒪.map (𝟙 Z)).hom (map_zero _) = c := by ext; simp
    rw [h0, Category.comp_id]
    set S := Submodule.span (𝒪.obj Z) (Set.range fun i : {t : M.obj Y →₀ 𝒪.obj Y //
      Finsupp.linearCombination (𝒪.obj Y) id t = 0} ↦ i.1.mapRange (𝒪.map g).hom (map_zero _))
    have hS : ∀ t : M.obj Y →₀ 𝒪.obj Y, Finsupp.linearCombination (𝒪.obj Y) id t = 0 →
        S.mkQ (t.mapRange (𝒪.map g).hom (map_zero _)) = 0 := fun t ht ↦
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩)
    -- the classes of the generators are additive and semilinear
    let r : M.obj Y →ₛₗ[(𝒪.map g).hom] (M.obj Y →₀ 𝒪.obj Z) ⧸ S :=
      { toFun := fun m ↦ S.mkQ (Finsupp.single m 1)
        map_add' := fun m m' ↦ by
          have := hS (Finsupp.single (m + m') 1 - (Finsupp.single m 1 + Finsupp.single m' 1)) (by simp)
          rwa [Finsupp.mapRange_sub (map_sub _), Finsupp.mapRange_add (map_add _), Finsupp.mapRange_single,
            Finsupp.mapRange_single, Finsupp.mapRange_single, map_one, map_sub, map_add, sub_eq_zero] at this
        map_smul' := fun a m ↦ by
          have := hS (Finsupp.single (a • m) 1 - Finsupp.single m a) (by simp)
          rwa [Finsupp.mapRange_sub (map_sub _), Finsupp.mapRange_single, Finsupp.mapRange_single, map_one, map_sub,
            sub_eq_zero, ← mul_one ((𝒪.map g).hom a), ← smul_eq_mul, ← Finsupp.smul_single, map_smul] at this }
    obtain ⟨k, hk⟩ := (hM g).exists_lift (g := RingHom.id _) (RingHom.id_comp _) r
    have h1 : ∀ c, k (Finsupp.linearCombination (𝒪.obj Z) (fun m ↦ M.map g (id m)) c) = S.mkQ c := fun c ↦ by
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
      | single m a =>
        rw [Finsupp.linearCombination_single, map_smul]
        refine (congrArg (a • ·) (hk m)).trans ?_
        change a • S.mkQ _ = _
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 := h1 c
    rw [hc, map_zero] at h2
    exact (Submodule.Quotient.mk_eq_zero _).mp h2.symm

theorem IsCrystal.isQuasicoherent [K.ContainsIdentities] (hM : IsCrystal 𝒪 M) : M.IsQuasicoherent K :=
  fun X ↦ ⟨X, 𝟙 X, K.id_mem X, hM.nonempty_presentation X⟩

include HK in
/-- **Quasi-coherent sheaves are crystals.** -/
theorem IsQuasicoherent.isCrystal (hM : M.IsSheaf K) (hM' : M.IsQuasicoherent K) : IsCrystal 𝒪 M := by
  -- descent along a cover of `X` by an object under an object with a presentation
  have key : ∀ {Y X C : 𝒟} (_ : Presentation K M Y) (_ : Y ⟶ C) (f : X ⟶ C), K f →
      IsBaseChangeMap (𝒪.map f).hom (M.map f) := fun {Y X C} p k f hf ↦ by
    let P : ObjectProperty 𝒟 := fun Z ↦ Nonempty (Y ⟶ Z)
    let F : Crystal (P.ι ⋙ 𝒪) := ⟨(OModule.restrict P.ι).obj M, fun Z Z' a ↦ by
      obtain ⟨g⟩ := Z.property
      exact p.isBaseChangeMap HK hM g a.hom⟩
    have hP : ∀ {Z Z' : 𝒟}, (Z ⟶ Z') → P Z → P Z' := fun a ⟨g⟩ ↦ ⟨g ≫ a⟩
    obtain ⟨B, hB, i₀, i₁, hi, sq, H⟩ := Crystal.exists_isBaseChangeMap_equalizer HK hP F hf ⟨k⟩
    let l : M.obj X →ₗ[𝒪.obj X] equalizer (hom_comp_eq (𝒪 := 𝒪) hi) (M.map i₀) (M.map i₁) :=
      { toFun := fun m ↦ ⟨Restrict.of _ (M.map f m), by
          change M.map i₀ (M.map f m) = M.map i₁ (M.map f m)
          rw [← M.map_comp, ← M.map_comp, hi]⟩
        map_add' := fun x y ↦ Subtype.ext (by simp)
        map_smul' := fun a x ↦ Subtype.ext (by simp only [map_smulₛₗ]; rfl) }
    have h1 : ∀ y : equalizer (hom_comp_eq (𝒪 := 𝒪) hi) (M.map i₀) (M.map i₁), ∃! m, l m = y := fun ⟨y, hy⟩ ↦ by
      obtain ⟨m, hm, hu⟩ := hM f hf ((Restrict.of _).symm y) fun {Z} a b h ↦ by
        have e1 := sq.inr_desc b a h.symm
        have e2 := sq.inl_desc b a h.symm
        have e3 : M.map i₀ ((Restrict.of _).symm y) = M.map i₁ ((Restrict.of _).symm y) := hy
        rw [← e1, M.map_comp, e3, ← M.map_comp, e2]
      exact ⟨m, Subtype.ext hm, fun m' hm' ↦ hu m' (congrArg Subtype.val hm')⟩
    have h2 : IsBaseChangeMap (RingHom.id _) l := (IsBaseChangeMap.iff_bijective Function.bijective_id).mpr
      (Function.bijective_iff_existsUnique _ |>.mpr h1)
    exact (h2.trans_iff (RingHom.comp_id _) (l' := equalizerι _ _ _) (l'' := M.map f) fun _ ↦ rfl).mpr H
  intro X X' a
  obtain ⟨Y, f, hf, ⟨p⟩⟩ := hM' X
  obtain ⟨Y', c, t, sq, ht, -⟩ := HK.exists_isPushout f a hf
  have h1 := key p (𝟙 Y) f hf
  have h2 := (h1.trans_iff (hom_comp f c) (l' := M.map c) (l'' := M.map (f ≫ c)) fun _ ↦ M.map_comp f c _).mpr
    (p.isBaseChangeMap HK hM (𝟙 Y) c)
  refine IsBaseChangeMap.of_faithfullyFlat (hom_comp a t) (l' := M.map t) (l'' := M.map (a ≫ t))
    (fun _ ↦ M.map_comp a t _) (HK.faithfullyFlat t ht) (key p c t ht) ?_
  rwa [← sq.w]

include HK in
/-- **Crystals are the quasi-coherent sheaves** (compare `proofs.md`, 5.7 (c)). -/
theorem isCrystal_iff [K.ContainsIdentities] : IsCrystal 𝒪 M ↔ M.IsSheaf K ∧ M.IsQuasicoherent K :=
  ⟨fun h ↦ ⟨h.isSheaf HK, h.isQuasicoherent⟩, fun h ↦ h.2.isCrystal HK h.1⟩

end Main


end OModule

end TauCeti
