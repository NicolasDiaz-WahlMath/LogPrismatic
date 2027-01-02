/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Extending crystals along covers

Let `𝒪` be a functor from `𝒟` to commutative rings, and `K` a class of maps of `𝒟`, the covers. We assume that covers
have pushouts, that these are covers and are preserved by `𝒪`, and that `𝒪` maps covers to faithfully flat maps.
Let `P` be a property of objects such that every object `X` has a cover `X ⟶ C` with `P C`, and such that `P` passes from
`X` to `Y` if there is a map `X ⟶ Y`. Then crystals on the objects with property `P` are the same as crystals on `𝒟`. This is the
main step of `proofs.md`, 5.7 (b).

The value of the extended crystal at `X` is found by faithfully flat descent along a cover `X ⟶ C`. To see that it
does not depend on the cover, and to get the transition maps, we describe it by its maps to the values at all
objects under `X` with property `P`: this is the structure `Extension`.

## Main definitions

* `IsCoverClass 𝒪 K`: the conditions on the covers.
* `Crystal.Extension`: the value at `X` of an extension of a crystal on the objects with property `P`.

## Main results

* `Crystal.existsUnique_of_isBaseChangeMap`: the sheaf condition for a crystal and a cover.
* `Crystal.isEquivalence_restrict`: the equivalence.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w

variable {𝒟 : Type w} [Category.{v} 𝒟] (𝒪 : 𝒟 ⥤ CommRingCat.{u})

/-- A class of maps along which modules over `𝒪` satisfy descent: they are faithfully flat, and have pushouts, which are
again in the class and are preserved by `𝒪`. -/
structure IsCoverClass (K : MorphismProperty 𝒟) : Prop where
  faithfullyFlat : ∀ {X Y : 𝒟} (f : X ⟶ Y), K f → (𝒪.map f).hom.FaithfullyFlat
  exists_isPushout : ∀ {X Y X' : 𝒟} (f : X ⟶ Y) (g : X ⟶ X'), K f → ∃ (B : 𝒟) (h : Y ⟶ B) (i : X' ⟶ B),
    IsPushout f g h i ∧ K i ∧ IsPushout (𝒪.map f) (𝒪.map g) (𝒪.map h) (𝒪.map i)

variable {𝒪} {K : MorphismProperty 𝒟} (HK : IsCoverClass 𝒪 K) {P : ObjectProperty 𝒟}

namespace Crystal

/-! ### Crystals on the objects with a given property -/

section On

variable (F : Crystal (P.ι ⋙ 𝒪))

/-- The value at an object with property `P`. -/
abbrev on {X : 𝒟} (hX : P X) : Type u := F.obj.obj ⟨X, hX⟩

instance {X : 𝒟} (hX : P X) : Module (𝒪.obj X) (F.on hX) := F.obj.module ⟨X, hX⟩

/-- The transition map. -/
def tr {X Y : 𝒟} (hX : P X) (hY : P Y) (a : X ⟶ Y) : F.on hX →ₛₗ[(𝒪.map a).hom] F.on hY :=
  F.obj.map (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (ObjectProperty.homMk a)

@[simp]
theorem tr_id {X : 𝒟} (hX : P X) (x : F.on hX) : F.tr hX hX (𝟙 X) x = x := F.obj.map_id ⟨X, hX⟩ x

theorem tr_comp {X Y Z : 𝒟} (hX : P X) (hY : P Y) (hZ : P Z) (a : X ⟶ Y) (b : Y ⟶ Z) (x : F.on hX) :
    F.tr hX hZ (a ≫ b) x = F.tr hY hZ b (F.tr hX hY a x) :=
  F.obj.map_comp (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (Z := ⟨Z, hZ⟩) (ObjectProperty.homMk a) (ObjectProperty.homMk b) x

theorem isBaseChangeMap_tr {X Y : 𝒟} (hX : P X) (hY : P Y) (a : X ⟶ Y) :
    IsBaseChangeMap (𝒪.map a).hom (F.tr hX hY a) :=
  F.property (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (ObjectProperty.homMk a)

end On

variable (hP : ∀ {X Y : 𝒟}, (X ⟶ Y) → P X → P Y) (F G : Crystal (P.ι ⋙ 𝒪))

include HK hP in
/-- **Effective descent** along a cover `f : X ⟶ C` for a crystal on the objects with property `P`. -/
theorem exists_isBaseChangeMap_equalizer {X C : 𝒟} {f : X ⟶ C} (hf : K f) (hC : P C) :
    ∃ (B : 𝒟) (hB : P B) (i₀ i₁ : C ⟶ B) (hi : f ≫ i₀ = f ≫ i₁), IsPushout f f i₁ i₀ ∧
      IsBaseChangeMap (𝒪.map f).hom
        (equalizerι (hom_comp_eq (𝒪 := 𝒪) hi) (F.tr hC hB i₀) (F.tr hC hB i₁)) := by
  obtain ⟨B, i₁, i₀, sq, -, sq'⟩ := HK.exists_isPushout f f hf
  have hB := hP i₀ hC
  obtain ⟨B₂, r, j, sq₂, -, sq₂'⟩ := HK.exists_isPushout f (f ≫ i₀) hf
  have hB₂ := hP j hB
  have w := sq.w
  have w₂ := sq₂.w
  let u₀ : B ⟶ B₂ := sq.desc r (i₀ ≫ j) (by rw [w₂, Category.assoc])
  let u₁ : B ⟶ B₂ := sq.desc r (i₁ ≫ j) (by rw [w₂, ← w, Category.assoc])
  let D : B ⟶ C := sq.desc (𝟙 C) (𝟙 C) rfl
  have e₀ : i₁ ≫ u₀ = r := sq.inl_desc ..
  have e₁ : i₁ ≫ u₁ = r := sq.inl_desc ..
  have hu : ∀ (u' : B ⟶ B₂), i₁ ≫ u' = r → ∀ (b : 𝒪.obj C) (x : F.on hB),
      F.tr hB hB₂ u' ((𝒪.map i₁).hom b • x) = (𝒪.map r).hom b • F.tr hB hB₂ u' x := fun u' e b x ↦ by
    rw [map_smulₛₗ, ← RingHom.comp_apply, hom_comp, e]
  refine ⟨B, hB, i₀, i₁, w.symm, sq, isBaseChangeMap_equalizer (j := (𝒪.map j).hom) (k := (𝒪.map r).hom)
    (HK.faithfullyFlat f hf).flat _
    (IsBaseChangeMap.of_isPushout sq' _ (F.isBaseChangeMap_tr hC hB i₀)) (J := F.tr hB hB₂ j)
    (by rw [hom_comp, hom_comp, hom_comp, w₂])
    (IsBaseChangeMap.of_isPushout (g := (𝒪.map i₀).hom.comp (𝒪.map f).hom) (by rw [hom_comp]; exact sq₂') _
      (F.isBaseChangeMap_tr hB hB₂ j))
    (F.tr hB hB₂ u₀).toAddMonoidHom (F.tr hB hB₂ u₁).toAddMonoidHom (hu u₀ e₀) (hu u₁ e₁)
    (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) (F.tr hB hC D) fun y ↦ ?_⟩
  · change F.tr _ _ _ (F.tr _ _ _ _) = F.tr _ _ _ (F.tr _ _ _ _)
    rw [← F.tr_comp, ← F.tr_comp, sq.inr_desc]
  · change F.tr _ _ _ (F.tr _ _ _ _) = F.tr _ _ _ (F.tr _ _ _ _)
    rw [← F.tr_comp, ← F.tr_comp, sq.inr_desc]
  · change F.tr _ _ _ (F.tr _ _ _ _) = F.tr _ _ _ (F.tr _ _ _ _)
    rw [← F.tr_comp, ← F.tr_comp, e₀, e₁]
  · rw [← F.tr_comp, sq.inl_desc, F.tr_id]

include HK hP in
/-- The sheaf condition for a cover `f : X ⟶ C` and a module `M` over `𝒪 X` with base change `F C`. -/
theorem existsUnique_of_isBaseChangeMap {X C : 𝒟} {f : X ⟶ C} (hf : K f) (hC : P C) {M : Type u}
    [AddCommGroup M] [Module (𝒪.obj X) M] {l : M →ₛₗ[(𝒪.map f).hom] F.on hC}
    (hl : IsBaseChangeMap (𝒪.map f).hom l)
    (h : ∀ {Z : 𝒟} (hZ : P Z) (a b : C ⟶ Z), f ≫ a = f ≫ b → ∀ m, F.tr hC hZ a (l m) = F.tr hC hZ b (l m))
    {y : F.on hC} (hy : ∀ {Z : 𝒟} (hZ : P Z) (a b : C ⟶ Z), f ≫ a = f ≫ b → F.tr hC hZ a y = F.tr hC hZ b y) :
    ∃! m, l m = y := by
  obtain ⟨B, hB, i₀, i₁, hi, -, H⟩ := exists_isBaseChangeMap_equalizer HK hP F hf hC
  exact IsBaseChangeMap.exists_unique_of_equalizer (HK.faithfullyFlat f hf) H hl (h hB _ _ hi) (hy hB _ _ hi)

/-- The value at `X` of an extension of `F`: a module over `𝒪 X` whose base change to every object under `X` with property `P` is
the value of `F`. -/
structure Extension (X : 𝒟) where
  /-- The module. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module (𝒪.obj X) carrier]
  /-- The maps to the values of `F`. -/
  ρ : ∀ {Z : 𝒟} (hZ : P Z) (g : X ⟶ Z), carrier →ₛₗ[(𝒪.map g).hom] F.on hZ
  ρ_comp : ∀ {Z Z' : 𝒟} (hZ : P Z) (hZ' : P Z') (g : X ⟶ Z) (e : Z ⟶ Z') (x : carrier),
    ρ hZ' (g ≫ e) x = F.tr hZ hZ' e (ρ hZ g x)
  isBaseChangeMap : ∀ {Z : 𝒟} (hZ : P Z) (g : X ⟶ Z), IsBaseChangeMap (𝒪.map g).hom (ρ hZ g)

namespace Extension

attribute [instance] addCommGroup module

variable {F G}

/-- The elements of an extension at `X` are the compatible families of elements of the values of `F`. -/
def IsDetermined {X : 𝒟} (e : F.Extension X) : Prop := ∀ y : ∀ {Z : 𝒟} (hZ : P Z), (X ⟶ Z) → F.on hZ,
  (∀ {Z Z' : 𝒟} (hZ : P Z) (hZ' : P Z') (g : X ⟶ Z) (a : Z ⟶ Z'), y hZ' (g ≫ a) = F.tr hZ hZ' a (y hZ g)) →
    ∃! x, ∀ {Z : 𝒟} (hZ : P Z) (g : X ⟶ Z), e.ρ hZ g x = y hZ g

theorem IsDetermined.ext {X : 𝒟} {e : F.Extension X} (he : e.IsDetermined) {x y : e.carrier}
    (h : ∀ {Z : 𝒟} (hZ : P Z) (g : X ⟶ Z), e.ρ hZ g x = e.ρ hZ g y) : x = y :=
  (he (fun hZ g ↦ e.ρ hZ g y) fun hZ hZ' g a ↦ e.ρ_comp hZ hZ' g a y).unique h fun _ _ ↦ rfl

include HK in
theorem ρ_injective {X C : 𝒟} (e : F.Extension X) {f : X ⟶ C} (hf : K f) (hC : P C) :
    Function.Injective (e.ρ hC f) := (e.isBaseChangeMap hC f).injective (HK.faithfullyFlat f hf)

variable (hK : ∀ X : 𝒟, ∃ (C : 𝒟) (f : X ⟶ C), K f ∧ P C)

include HK hK in
theorem ext {X : 𝒟} (e : F.Extension X) {x y : e.carrier}
    (h : ∀ {Z : 𝒟} (hZ : P Z) (g : X ⟶ Z), e.ρ hZ g x = e.ρ hZ g y) : x = y := by
  obtain ⟨C, f, hf, hC⟩ := hK X
  exact e.ρ_injective HK hf hC (h hC f)

include HK hP hK in
/-- An element of the extension is the same as a compatible family of elements of the values of `F`. -/
theorem exists_glue {X : 𝒟} (e : F.Extension X) (y : ∀ {Z : 𝒟} (hZ : P Z), (X ⟶ Z) → F.on hZ)
    (hy : ∀ {Z Z' : 𝒟} (hZ : P Z) (hZ' : P Z') (g : X ⟶ Z) (a : Z ⟶ Z'), y hZ' (g ≫ a) = F.tr hZ hZ' a (y hZ g)) :
    ∃ x, ∀ {Z : 𝒟} (hZ : P Z) (g : X ⟶ Z), e.ρ hZ g x = y hZ g := by
  obtain ⟨C, f, hf, hC⟩ := hK X
  obtain ⟨x, hx, -⟩ := existsUnique_of_isBaseChangeMap HK hP F hf hC (e.isBaseChangeMap hC f)
    (fun hZ a b h m ↦ by rw [← e.ρ_comp, ← e.ρ_comp, h]) (y := y hC f) fun hZ a b h ↦ by rw [← hy, ← hy, h]
  refine ⟨x, fun {Z} hZ g ↦ ?_⟩
  obtain ⟨Q, c, t, sq, ht, -⟩ := HK.exists_isPushout f g hf
  have hQ := hP t hZ
  apply (F.isBaseChangeMap_tr hZ hQ t).injective (HK.faithfullyFlat t ht)
  rw [← e.ρ_comp, ← hy, ← sq.w, e.ρ_comp hC hQ, hx, hy hC hQ]

include HK hP hK in
theorem isDetermined {X : 𝒟} (e : F.Extension X) : e.IsDetermined := fun y hy ↦ by
  obtain ⟨x, hx⟩ := e.exists_glue HK hP hK y hy
  exact ⟨x, hx, fun x' hx' ↦ e.ext HK hK fun hZ g ↦ (hx' hZ g).trans (hx hZ g).symm⟩

end Extension

include HK hP in
/-- **Existence of the extension** at `X`. -/
theorem nonempty_extension {X C : 𝒟} {f : X ⟶ C} (hf : K f) (hC : P C) : Nonempty (F.Extension X) := by
  obtain ⟨B, hB, i₀, i₁, hi, sq, H⟩ := exists_isBaseChangeMap_equalizer HK hP F hf hC
  let M := equalizer (hom_comp_eq (𝒪 := 𝒪) hi) (F.tr hC hB i₀) (F.tr hC hB i₁)
  let l : M →ₛₗ[(𝒪.map f).hom] F.on hC := equalizerι _ _ _
  have hl : ∀ {Z : 𝒟} (hZ : P Z) (a b : C ⟶ Z), f ≫ a = f ≫ b → ∀ m, F.tr hC hZ a (l m) = F.tr hC hZ b (l m) :=
    fun {Z} hZ a b h m ↦ by
      have h1 : F.tr hC hB i₀ (l m) = F.tr hC hB i₁ (l m) := m.2
      rw [← sq.inr_desc b a h.symm, F.tr_comp hC hB hZ, h1, ← F.tr_comp, sq.inl_desc]
  -- the value at `g : X ⟶ Z` is characterized on the objects under `C` and `Z`
  have key : ∀ {Z : 𝒟} (hZ : P Z) (g : X ⟶ Z) (m : M), ∃! z : F.on hZ, ∀ {T : 𝒟} (hT : P T) (e : Z ⟶ T)
      (c : C ⟶ T), f ≫ c = g ≫ e → F.tr hZ hT e z = F.tr hC hT c (l m) := fun {Z} hZ g m ↦ by
    obtain ⟨Q, c₀, t, sqQ, ht, -⟩ := HK.exists_isPushout f g hf
    have hQ := hP t hZ
    have htr := F.isBaseChangeMap_tr hZ hQ t
    obtain ⟨z, hz, hu⟩ := existsUnique_of_isBaseChangeMap HK hP F ht hQ htr
      (fun hZ' a b h m ↦ by rw [← F.tr_comp, ← F.tr_comp, h]) (y := F.tr hC hQ c₀ (l m)) fun hZ' a b h ↦ by
        rw [← F.tr_comp, ← F.tr_comp]
        refine hl hZ' _ _ ?_ m
        rw [reassoc_of% sqQ.w, reassoc_of% sqQ.w, h]
    refine ⟨z, fun {T} hT e c h ↦ ?_, fun z' hz' ↦ hu z' (hz' hQ t c₀ sqQ.w)⟩
    rw [← sqQ.inr_desc c e h, F.tr_comp hZ hQ hT, hz, ← F.tr_comp, sqQ.inl_desc]
  choose ρ hρ hu using @key
  let ρ' : ∀ {Z : 𝒟} (hZ : P Z) (g : X ⟶ Z), M →ₛₗ[(𝒪.map g).hom] F.on hZ := fun hZ g ↦
    { toFun := ρ hZ g
      map_add' := fun x y ↦ ((hu hZ g _ _) fun hT e c h ↦ by
        rw [map_add, map_add, map_add, hρ hZ g x hT e c h, hρ hZ g y hT e c h]).symm
      map_smul' := fun a x ↦ ((hu hZ g _ _) fun hT e c h ↦ by
        rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, hρ hZ g x hT e c h, ← RingHom.comp_apply, ← RingHom.comp_apply,
          hom_comp_eq h]).symm }
  have hρ' : ∀ {Z T : 𝒟} (hZ : P Z) (hT : P T) (g : X ⟶ Z) (m : M) (e : Z ⟶ T) (c : C ⟶ T), f ≫ c = g ≫ e →
      F.tr hZ hT e (ρ' hZ g m) = F.tr hC hT c (l m) := fun hZ hT g m e c h ↦ hρ hZ g m hT e c h
  refine ⟨⟨M, ρ', fun hZ hZ' g e x ↦ ((hu hZ' _ _ _) fun hT e' c h ↦ ?_).symm, fun {Z} hZ g ↦ ?_⟩⟩
  · rw [← F.tr_comp, hρ' hZ hT g x _ c (by rw [h, Category.assoc])]
  · obtain ⟨Q, c₀, t, sqQ, ht, -⟩ := HK.exists_isPushout f g hf
    have hQ := hP t hZ
    let k : M →ₛₗ[(𝒪.map (g ≫ t)).hom] F.on hQ :=
      { toFun := fun m ↦ F.tr hZ hQ t (ρ' hZ g m)
        map_add' := fun x y ↦ by rw [map_add, map_add]
        map_smul' := fun a x ↦ by rw [map_smulₛₗ, map_smulₛₗ, ← RingHom.comp_apply, hom_comp] }
    refine IsBaseChangeMap.of_faithfullyFlat (hom_comp g t) (l' := F.tr hZ hQ t) (l'' := k) (fun _ ↦ rfl)
      (HK.faithfullyFlat t ht) (F.isBaseChangeMap_tr hZ hQ t) ?_
    exact (H.trans_iff (by rw [hom_comp, sqQ.w]) (l' := F.tr hC hQ c₀) (l'' := k)
      fun m ↦ hρ' hZ hQ g m t c₀ sqQ.w).mpr (F.isBaseChangeMap_tr hC hQ c₀)

/-! ### The equivalence -/

/-- The value of a crystal on `𝒟`, as an extension of its restriction. -/
def extensionOf (F : Crystal 𝒪) (X : 𝒟) : ((restrict P.ι).obj F).Extension X where
  carrier := F.obj.obj X
  ρ _ g := F.obj.map g
  ρ_comp _ _ g e x := F.obj.map_comp g e x
  isBaseChangeMap _ g := F.property g

/-- **Extensions at all objects form a crystal**, if their elements are the compatible families of elements of the values of `F`. -/
theorem exists_restrict_iso_of_extension (e : ∀ X, F.Extension X) (he : ∀ X, (e X).IsDetermined)
    (hm : ∀ {X Y : 𝒟} (a : X ⟶ Y) (m : (e X).carrier →ₛₗ[(𝒪.map a).hom] (e Y).carrier),
      (∀ x {Z : 𝒟} (hZ : P Z) (g : Y ⟶ Z), (e Y).ρ hZ g (m x) = (e X).ρ hZ (a ≫ g) x) → IsBaseChangeMap (𝒪.map a).hom m) :
    ∃ F' : Crystal 𝒪, Nonempty ((restrict P.ι).obj F' ≅ F) := by
  have ext {X : 𝒟} {x y : (e X).carrier} (h : ∀ {Z : 𝒟} (hZ : P Z) (g : X ⟶ Z), (e X).ρ hZ g x = (e X).ρ hZ g y) : x = y :=
    (he X).ext h
  have key : ∀ {X Y : 𝒟} (a : X ⟶ Y) (x : (e X).carrier), ∃ y : (e Y).carrier, ∀ {Z : 𝒟} (hZ : P Z) (g : Y ⟶ Z),
      (e Y).ρ hZ g y = (e X).ρ hZ (a ≫ g) x := fun {X Y} a x ↦
    (he Y (fun hZ g ↦ (e X).ρ hZ (a ≫ g) x) fun hZ hZ' g b ↦ by
      rw [← (e X).ρ_comp, Category.assoc]).exists
  choose m hm' using @key
  let M {X Y : 𝒟} (a : X ⟶ Y) : (e X).carrier →ₛₗ[(𝒪.map a).hom] (e Y).carrier :=
    { toFun := m a
      map_add' := fun x y ↦ ext fun hZ g ↦ by rw [map_add, hm', hm', hm', map_add]
      map_smul' := fun r x ↦ ext fun hZ g ↦ by
        rw [map_smulₛₗ, hm', hm', map_smulₛₗ, ← RingHom.comp_apply, hom_comp] }
  let F' : OModule 𝒪 :=
    { obj := fun X ↦ (e X).carrier
      map := M
      map_id := fun X x ↦ ext fun hZ g ↦ (hm' _ _ hZ g).trans (by rw [Category.id_comp])
      map_comp := fun {X Y Z} a b x ↦ ext fun hZ g ↦ (hm' _ _ hZ g).trans
        (((hm' b (m a x) hZ g).trans (hm' a x hZ _)).trans (by rw [Category.assoc])).symm }
  have hF' : OModule.IsCrystal 𝒪 F' := fun X Y a ↦ hm a (M a) (hm' a)
  refine ⟨⟨F', hF'⟩, ⟨ObjectProperty.isoMk _ (OModule.isoOfBijective (M := (OModule.restrict P.ι).obj F') (N := F.obj)
    ⟨fun X ↦ ?_, ?_⟩ ?_)⟩⟩
  · exact
      { toFun := fun x ↦ (e X.obj).ρ X.property (𝟙 _) x
        map_add' := fun x y ↦ map_add _ x y
        map_smul' := fun a x ↦ (map_smulₛₗ ((e X.obj).ρ X.property (𝟙 _)) a x).trans
          (congrArg (· • (e X.obj).ρ X.property (𝟙 _) x) (hom_id X.obj a)) }
  · intro X Y a x
    have h1 : 𝟙 X.obj ≫ a.hom = a.hom ≫ 𝟙 Y.obj := by rw [Category.comp_id, Category.id_comp]
    refine (hm' a.hom x Y.property (𝟙 _)).trans (Eq.trans ?_ ((e X.obj).ρ_comp X.property Y.property (𝟙 _) a.hom x))
    rw [h1]
  · intro X
    have h1 : Function.Bijective ((e X.obj).ρ X.property (𝟙 _)) := (IsBaseChangeMap.iff_bijective
      ⟨fun a b h ↦ by rwa [hom_id, hom_id] at h, fun a ↦ ⟨a, hom_id _ a⟩⟩).mp ((e X.obj).isBaseChangeMap _ _)
    exact h1

variable (hK : ∀ X : 𝒟, ∃ (C : 𝒟) (f : X ⟶ C), K f ∧ P C)

include HK hP hK in
/-- Extensions at all objects exist, and form a crystal. -/
theorem exists_restrict_iso : ∃ F' : Crystal 𝒪, Nonempty ((restrict P.ι).obj F' ≅ F) := by
  have h0 : ∀ X, Nonempty (F.Extension X) := fun X ↦ by
    obtain ⟨C, f, hf, hC⟩ := hK X
    exact nonempty_extension HK hP F hf hC
  refine exists_restrict_iso_of_extension F (fun X ↦ (h0 X).some) (fun X ↦ Extension.isDetermined HK hP hK _) fun {X Y} a m hm ↦ ?_
  obtain ⟨C, f, hf, hC⟩ := hK Y
  exact IsBaseChangeMap.of_faithfullyFlat (hom_comp a f) (l' := (h0 Y).some.ρ hC f) (l'' := (h0 X).some.ρ hC (a ≫ f))
    (fun x ↦ (hm x hC f).symm) (HK.faithfullyFlat f hf) ((h0 Y).some.isBaseChangeMap hC f) ((h0 X).some.isBaseChangeMap hC _)

variable (P) in
include HK hP hK in
/-- **Crystals on `𝒟` are the same as crystals on the objects with property `P`**, if every object has a cover with that property. -/
theorem isEquivalence_restrict : (restrict (𝒪 := 𝒪) P.ι).IsEquivalence where
  faithful := ⟨fun {F G f g} h ↦ ObjectProperty.hom_ext _ (OModule.hom_ext fun X x ↦
    (extensionOf (P := P) G X).ext HK hK fun {Z} hZ a ↦ by
      have h1 : f.hom.app Z (F.obj.map a x) = g.hom.app Z (F.obj.map a x) :=
        congrArg (fun k ↦ k.hom.app ⟨Z, hZ⟩ (F.obj.map a x)) h
      rw [f.hom.naturality, g.hom.naturality] at h1
      exact h1)⟩
  full := ⟨fun {F G} f ↦ by
    have key : ∀ (X : 𝒟) (x : F.obj.obj X), ∃ y : G.obj.obj X, ∀ {Z : 𝒟} (hZ : P Z) (g : X ⟶ Z),
        G.obj.map g y = f.hom.app ⟨Z, hZ⟩ (F.obj.map g x) := fun X x ↦
      (extensionOf (P := P) G X).exists_glue HK hP hK (fun {Z} hZ g ↦ f.hom.app ⟨Z, hZ⟩ (F.obj.map g x))
        fun {Z Z'} hZ hZ' g a ↦ by
          rw [F.obj.map_comp]
          exact f.hom.naturality (X := ⟨Z, hZ⟩) (Y := ⟨Z', hZ'⟩) (ObjectProperty.homMk a) (F.obj.map g x)
    choose m hm using key
    have hext : ∀ {X : 𝒟} {x y : G.obj.obj X}, (∀ {Z : 𝒟} (_ : P Z) (g : X ⟶ Z), G.obj.map g x = G.obj.map g y) →
        x = y := fun {X x y} h ↦ (extensionOf (P := P) G X).ext HK hK h
    refine ⟨ObjectProperty.homMk ⟨fun X ↦ { toFun := m X, map_add' := ?_, map_smul' := ?_ }, ?_⟩, ?_⟩
    · intro x y
      refine hext fun {Z} hZ g ↦ ?_
      rw [map_add, hm X _ hZ, hm X _ hZ, hm X _ hZ, map_add]
      exact map_add (f.hom.app ⟨Z, hZ⟩) _ _
    · intro a x
      refine hext fun {Z} hZ g ↦ ?_
      rw [RingHom.id_apply, map_smulₛₗ, hm X _ hZ, hm X _ hZ, map_smulₛₗ]
      exact map_smul (f.hom.app ⟨Z, hZ⟩) ((𝒪.map g).hom a) (F.obj.map g x)
    · intro X Y a x
      refine hext fun {Z} hZ g ↦ ?_
      change G.obj.map g (m Y (F.obj.map a x)) = G.obj.map g (G.obj.map a (m X x))
      rw [hm Y _ hZ, ← G.obj.map_comp, hm X _ hZ, F.obj.map_comp]
    · refine ObjectProperty.hom_ext _ (OModule.hom_ext fun X x ↦ ?_)
      have h1 := hm X.obj x X.property (𝟙 _)
      rw [G.obj.map_id] at h1
      exact h1.trans (congrArg (f.hom.app X) (F.obj.map_id X.obj x))⟩
  essSurj := ⟨fun F ↦ exists_restrict_iso HK hP F hK⟩

end Crystal

end TauCeti
