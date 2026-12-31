/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Cech
public import LogPrismatic.Crystal.FCrystal
import LogPrismatic.Crystal.Inserter

/-!
# Restriction of crystals along a functor that keeps self-coproducts

Let `G : 𝒟' ⥤ 𝒟` be a functor and `S` an object of `𝒟'`. Assume that `S` and `G S` have covers and self-coproducts as in the Čech
description of crystals, and that `G` keeps the self-coproducts of `S`. Then crystals on `𝒟` and on `𝒟'` are modules over the same ring
with descent data over the same rings, so restriction along `G` is an equivalence. This also holds for crystals in vector bundles and for
F-crystals. The category `𝒟'` can be much smaller than `𝒟`. The main case is the full subcategory of the transversal prisms. This is the
general part of `proofs.md`, 7.10.

## Main results

* `SelfCoproducts.IsPreservedBy`: the image of the self-coproducts under `G` has the universal property in `𝒟`.
* `SelfCoproducts.exists_isPreservedBy`: self-coproducts from binary coproducts, for a fully faithful functor `G`.
* `Crystal.isEquivalence_restrict_of_isPreservedBy`, and the same for `VectorBundle` and `FCrystal`.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.5.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v v' w w'

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒟' : Type w'} [Category.{v'} 𝒟']

/-- A functor `G` on the objects that receive a map from `S`. -/
def isUnder.map (G : 𝒟' ⥤ 𝒟) (S : 𝒟') : (isUnder S).FullSubcategory ⥤ (isUnder (G.obj S)).FullSubcategory :=
  ObjectProperty.lift _ ((isUnder S).ι ⋙ G) fun X ↦ Nonempty.map (fun f ↦ G.map f) X.property

namespace SelfCoproducts

variable {S : 𝒟'} (T : SelfCoproducts S) (G : 𝒟' ⥤ 𝒟)

/-- The images of the self-coproducts of `S` under `G` have the universal property of the self-coproducts of `G S`. -/
structure IsPreservedBy : Prop where
  existsUnique : ∀ {X : 𝒟} (f f' : G.obj S ⟶ X), ∃! g : G.obj T.S₁ ⟶ X, G.map (T.p 0) ≫ g = f ∧ G.map (T.p 1) ≫ g = f'
  exists_desc : ∀ {X : 𝒟} (f : Fin 3 → (G.obj S ⟶ X)), ∃ g : G.obj T.S₂ ⟶ X, ∀ i, G.map (T.c i) ≫ g = f i

variable {T G}

/-- The image of the self-coproducts under `G`. -/
@[simps]
def IsPreservedBy.map (h : T.IsPreservedBy G) : SelfCoproducts (G.obj S) where
  S₁ := G.obj T.S₁
  S₂ := G.obj T.S₂
  p ν := G.map (T.p ν)
  c i := G.map (T.c i)
  δ hij := G.map (T.δ hij)
  zero_δ hij := by rw [← G.map_comp, T.zero_δ]
  one_δ hij := by rw [← G.map_comp, T.one_δ]
  existsUnique := h.existsUnique
  exists_desc := h.exists_desc

namespace IsPreservedBy

variable (h : T.IsPreservedBy G) {𝒪 : 𝒟 ⥤ CommRingCat.{u}} (hS' : ∀ X : 𝒟', Nonempty (S ⟶ X)) (hS : ∀ X : 𝒟, Nonempty (G.obj S ⟶ X))

theorem map_desc {X : 𝒟'} (f f' : S ⟶ X) : G.map (T.desc f f') = h.map.desc (G.map f) (G.map f') :=
  h.map.eq_desc ((G.map_comp _ _).symm.trans (congrArg G.map (T.zero_desc f f')))
    ((G.map_comp _ _).symm.trans (congrArg G.map (T.one_desc f f')))

variable {hS' hS} in
/-- If `F` realizes a descent datum, so does its restriction. -/
def restrictRealization {D : DescentContext.Datum (T.ring (G ⋙ 𝒪)).context} {F : OModule 𝒪} (r : (h.map.points 𝒪 hS).Realization D F) :
    (T.points (G ⋙ 𝒪) hS').Realization D ((OModule.restrict G).obj F) where
  l f := r.l (G.map f)
  map_l g f m := (r.map_l (G.map g) (G.map f) m).trans (congrArg (fun k ↦ r.l k m) (G.map_comp f g).symm)
  isBaseChangeMap f := r.isBaseChangeMap (G.map f)
  lift_glue f f' x := by
    refine Eq.trans (congrArg _ ?_) (r.lift_glue (G.map f) (G.map f') x)
    have key {A A₁ B : Type u} [CommRing A] [CommRing A₁] [CommRing B] {M : Type u} [AddCommGroup M] [Module A M] {a a' : A →+* A₁} {g g' : A →+* B}
        {e e' : A₁ →+* B} (he : e = e') (h₀ : e.comp a = g) (h₁ : e.comp a' = g') (h₀' : e'.comp a = g) (h₁' : e'.comp a' = g')
        (ε : Pullback a M →ₗ[A₁] Pullback a' M) : Pullback.res h₀ h₁ ε = Pullback.res h₀' h₁' ε := by
      subst he; rfl
    exact LinearMap.congr_fun (key (congrArg (fun k ↦ (𝒪.map k).hom) (h.map_desc f f')) _ _ _ _ _) x

/-- The crystal of a descent datum on `𝒟` restricts to the one on `𝒟'`. -/
noncomputable def toCrystalRestrictIso :
    (h.map.points 𝒪 hS).toCrystal ⋙ Crystal.restrict G ≅ (T.points (G ⋙ 𝒪) hS').toCrystal :=
  let r D := h.restrictRealization (hS' := hS') ((h.map.points 𝒪 hS).realization D)
  let c D : Crystal (G ⋙ 𝒪) := (Crystal.restrict G).obj ((h.map.points 𝒪 hS).toCrystal.obj D)
  have H D := (T.points (G ⋙ 𝒪) hS').exists_iso (F := c D) (r D)
  (NatIso.ofComponents (fun D ↦ (H D).choose) fun {D D'} f ↦ ObjectProperty.hom_ext _
    ((CosimplicialRing.Points.existsUnique_hom ((T.points (G ⋙ 𝒪) hS').realization D) (r D') f).unique
      (fun g x ↦ (congrArg _ ((T.points (G ⋙ 𝒪) hS').toCrystal_map_app f g x)).trans ((H D').choose_spec g _))
      fun {X} (g : S ⟶ X) x ↦ (congrArg (((Crystal.restrict G).map ((h.map.points 𝒪 hS).toCrystal.map f)).hom.app X) ((H D).choose_spec g x)).trans
        ((h.map.points 𝒪 hS).toCrystal_map_app f (G.map g) x))).symm

include h hS' hS

theorem isEquivalence_restrict : (Crystal.restrict (𝒪 := 𝒪) G).IsEquivalence := by
  have h1 := h.map.isEquivalence_toCrystal (𝒪 := 𝒪) hS
  have h2 := T.isEquivalence_toCrystal (𝒪 := G ⋙ 𝒪) hS'
  have h3 : ((h.map.points 𝒪 hS).toCrystal ⋙ Crystal.restrict G).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (h.toCrystalRestrictIso hS' hS).symm h2
  exact Functor.isEquivalence_of_comp_left (h.map.points 𝒪 hS).toCrystal _

theorem bijective_restrict {F F' : OModule 𝒪} (hF : F.IsCrystal 𝒪) (hF' : F'.IsCrystal 𝒪) :
    Function.Bijective ((OModule.restrict G).map : (F ⟶ F') → _) := by
  have := h.isEquivalence_restrict (𝒪 := 𝒪) hS' hS
  let C : Crystal 𝒪 := ⟨F, hF⟩
  let C' : Crystal 𝒪 := ⟨F', hF'⟩
  refine ⟨fun f g hfg ↦ ?_, fun f ↦ ?_⟩
  · have h1 : (Crystal.restrict G).map (ObjectProperty.homMk f : C ⟶ C') = (Crystal.restrict G).map (ObjectProperty.homMk g : C ⟶ C') :=
      ObjectProperty.hom_ext _ hfg
    exact congrArg (fun k ↦ k.hom) ((Crystal.restrict G).map_injective h1)
  · obtain ⟨g, hg⟩ := (Crystal.restrict G).map_surjective (ObjectProperty.homMk f : (Crystal.restrict G).obj C ⟶ (Crystal.restrict G).obj C')
    exact ⟨g.hom, congrArg (fun k ↦ k.hom) hg⟩

theorem exists_isVectorBundle {F : OModule (G ⋙ 𝒪)} (hF : F.IsVectorBundle) :
    ∃ F' : OModule 𝒪, F'.IsVectorBundle ∧ Nonempty ((OModule.restrict G).obj F' ≅ F) := by
  obtain ⟨D, hD, ⟨e⟩⟩ := T.exists_vectorBundleDatum hS' hF
  let H := h.map.points 𝒪 hS
  exact ⟨(H.toCrystal.obj D).obj, (H.realization D).isVectorBundle (H.toCrystal.obj D).property hD,
    ⟨(ObjectProperty.ι _).mapIso ((h.toCrystalRestrictIso hS' hS).app D ≪≫ e)⟩⟩

theorem isEquivalence_restrict_vectorBundle : (VectorBundle.restrict (𝒪 := 𝒪) G).IsEquivalence where
  faithful := ⟨fun {F F'} _ _ hf ↦ ObjectProperty.hom_ext _
    ((h.bijective_restrict hS' hS F.property.isCrystal F'.property.isCrystal).1 (congrArg (fun k ↦ k.hom) hf))⟩
  full := ⟨fun {F F'} f ↦ by
    obtain ⟨g, hg⟩ := (h.bijective_restrict hS' hS F.property.isCrystal F'.property.isCrystal).2 f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
  essSurj := ⟨fun F ↦ by
    obtain ⟨F', hF', ⟨e⟩⟩ := h.exists_isVectorBundle hS' hS F.property
    exact ⟨⟨F', hF'⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

theorem isEquivalence_restrict_fCrystal {L : 𝒟 ⥤ CommRingCat.{u}} (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L) :
    (FCrystal.restrict (φ := φ) (α := α) G).IsEquivalence := by
  have hc {F : OModule 𝒪} (β : 𝒪 ⟶ L) (hF : F.IsVectorBundle) : ((OModule.baseChange β).obj F).IsCrystal L := (hF.baseChange β).isCrystal
  have hb {F F' : OModule L} := h.bijective_restrict (F := F) (F' := F') hS' hS
  refine Inserter.isEquivalence_lift _ _ _ _ (P := OModule.IsVectorBundle) (P' := OModule.IsVectorBundle) (fun _ ↦ Iff.rfl)
    (fun _ ↦ Iff.rfl) (fun _ hF ↦ OModule.IsFCrystal.restrict φ α G hF) (fun F F' hF hF' ↦ h.bijective_restrict hS' hS hF.isCrystal hF'.isCrystal)
    (fun F F' hF hF' ↦ hb (hc _ hF) (hc _ hF')) (fun F hF k hk ↦ ?_) fun F hF ↦ h.exists_isVectorBundle hS' hS hF
  obtain ⟨g, hg⟩ := (hb (hc α hF) (hc (φ ≫ α) hF)).2 (inv ((OModule.restrict G).map k))
  exact ⟨g, (hb (hc _ hF) (hc _ hF)).1 (by rw [Functor.map_comp, hg, IsIso.hom_inv_id]; rfl),
    (hb (hc _ hF) (hc _ hF)).1 (by rw [Functor.map_comp, hg, IsIso.inv_hom_id]; rfl)⟩

end IsPreservedBy

/-- The self-coproducts of `S` from a coproduct `S₁` of `S` with itself and a coproduct `S₂` of `S₁` with `S`. The functor `G` is fully
faithful, and the images of `S₁` and `S₂` have the universal property in `𝒟`. Then `G` keeps the self-coproducts. -/
theorem exists_isPreservedBy (G : 𝒟' ⥤ 𝒟) [G.Full] [G.Faithful] {S S₁ S₂ : 𝒟'} {i i' : S ⟶ S₁} {j : S₁ ⟶ S₂} {j' : S ⟶ S₂}
    (h₁ : ∀ (Z : 𝒟) (k k' : G.obj S ⟶ Z), ∃! l : G.obj S₁ ⟶ Z, G.map i ≫ l = k ∧ G.map i' ≫ l = k')
    (h₂ : ∀ (Z : 𝒟) (k : G.obj S₁ ⟶ Z) (k' : G.obj S ⟶ Z), ∃! l : G.obj S₂ ⟶ Z, G.map j ≫ l = k ∧ G.map j' ≫ l = k') :
    ∃ T : SelfCoproducts (isUnder.self S), T.IsPreservedBy (isUnder.map G S) ∧ T.S₁.obj = S₁ ∧ T.S₂.obj = S₂ := by
  have h₃ (Z : 𝒟') (k k' : S ⟶ Z) : ∃! l : S₁ ⟶ Z, i ≫ l = k ∧ i' ≫ l = k' := by
    obtain ⟨l, ⟨h, h'⟩, hl⟩ := h₁ (G.obj Z) (G.map k) (G.map k')
    obtain ⟨l, rfl⟩ := G.map_surjective l
    refine ⟨l, ⟨G.map_injective ((G.map_comp _ _).trans h), G.map_injective ((G.map_comp _ _).trans h')⟩, fun l' ⟨m, m'⟩ ↦ ?_⟩
    exact G.map_injective (hl _ ⟨(G.map_comp _ _).symm.trans (congrArg G.map m), (G.map_comp _ _).symm.trans (congrArg G.map m')⟩)
  choose d hd hd' using h₃
  let c : Fin 3 → (S ⟶ S₂) := ![i ≫ j, i' ≫ j, j']
  -- three maps out of `G S` give a map out of `G S₂`
  have h₄ (X : 𝒟) (f : Fin 3 → (G.obj S ⟶ X)) : ∃ g : G.obj S₂ ⟶ X, ∀ a, G.map (c a) ≫ g = f a := by
    obtain ⟨m, ⟨hm, hm'⟩, -⟩ := h₁ X (f 0) (f 1)
    obtain ⟨g, ⟨h, h'⟩, -⟩ := h₂ X m (f 2)
    refine ⟨g, fun a ↦ ?_⟩
    fin_cases a
    · exact (congrArg (· ≫ g) (G.map_comp i j)).trans ((Category.assoc _ _ _).trans ((congrArg (G.map i ≫ ·) h).trans hm))
    · exact (congrArg (· ≫ g) (G.map_comp i' j)).trans ((Category.assoc _ _ _).trans ((congrArg (G.map i' ≫ ·) h).trans hm'))
    · exact h'
  let X₁ : (isUnder S).FullSubcategory := ⟨S₁, ⟨i⟩⟩
  let X₂ : (isUnder S).FullSubcategory := ⟨S₂, ⟨j'⟩⟩
  let T : SelfCoproducts (isUnder.self S) :=
    { S₁ := X₁
      S₂ := X₂
      p := ![ObjectProperty.homMk i, ObjectProperty.homMk i']
      c := fun k ↦ ObjectProperty.homMk (c k)
      δ := fun {a b} _ ↦ ObjectProperty.homMk (d S₂ (c a) (c b))
      zero_δ := fun {a b} _ ↦ ObjectProperty.hom_ext _ (hd S₂ (c a) (c b)).1
      one_δ := fun {a b} _ ↦ ObjectProperty.hom_ext _ (hd S₂ (c a) (c b)).2
      existsUnique := fun {X} f f' ↦ ⟨ObjectProperty.homMk (d X.obj f.hom f'.hom), ⟨ObjectProperty.hom_ext _ (hd _ _ _).1,
        ObjectProperty.hom_ext _ (hd _ _ _).2⟩, fun g ⟨h, h'⟩ ↦ ObjectProperty.hom_ext _
          (hd' _ _ _ g.hom ⟨congrArg (·.hom) h, congrArg (·.hom) h'⟩)⟩
      exists_desc := fun {X} f ↦ by
        obtain ⟨g, hg⟩ := h₄ (G.obj X.obj) fun a ↦ G.map (f a).hom
        obtain ⟨g, rfl⟩ := G.map_surjective g
        exact ⟨ObjectProperty.homMk g, fun a ↦ ObjectProperty.hom_ext _ (G.map_injective ((G.map_comp _ _).trans (hg a)))⟩ }
  refine ⟨T, ⟨fun {X} f f' ↦ ?_, fun {X} f ↦ ?_⟩, rfl, rfl⟩
  · obtain ⟨g, ⟨h, h'⟩, hg⟩ := h₁ X.obj f.hom f'.hom
    exact ⟨ObjectProperty.homMk g, ⟨ObjectProperty.hom_ext _ h, ObjectProperty.hom_ext _ h'⟩, fun g' ⟨m, m'⟩ ↦
      ObjectProperty.hom_ext _ (hg _ ⟨congrArg (·.hom) m, congrArg (·.hom) m'⟩)⟩
  · obtain ⟨g, hg⟩ := h₄ X.obj fun a ↦ (f a).hom
    exact ⟨ObjectProperty.homMk g, fun a ↦ ObjectProperty.hom_ext _ (hg a)⟩

end SelfCoproducts

/-! ### The general case -/

section General

variable {G : 𝒟' ⥤ 𝒟} {S : 𝒟'} {T : SelfCoproducts (isUnder.self S)} (h : T.IsPreservedBy (isUnder.map G S)) {𝒪 L : 𝒟 ⥤ CommRingCat.{u}}
  {K : MorphismProperty 𝒟} {K' : MorphismProperty 𝒟'} (hK : ∀ X : 𝒟, ∃ (C : 𝒟) (f : X ⟶ C), K f ∧ isUnder (G.obj S) C)
  (hK' : ∀ X : 𝒟', ∃ (C : 𝒟') (f : X ⟶ C), K' f ∧ isUnder S C)

include h hK hK'

/-- **Restriction of crystals of modules** along a functor that keeps self-coproducts is an equivalence. -/
theorem Crystal.isEquivalence_restrict_of_isPreservedBy (HK : IsCoverClass 𝒪 K) (HK' : IsCoverClass (G ⋙ 𝒪) K') :
    (Crystal.restrict (𝒪 := 𝒪) G).IsEquivalence := by
  have h1 := Crystal.isEquivalence_restrict (𝒪 := 𝒪) (P := isUnder (G.obj S)) HK (fun f h ↦ h.of_hom f) hK
  have h2 := Crystal.isEquivalence_restrict (𝒪 := G ⋙ 𝒪) (P := isUnder S) HK' (fun f h ↦ h.of_hom f) hK'
  have h3 := h.isEquivalence_restrict (𝒪 := (isUnder (G.obj S)).ι ⋙ 𝒪) isUnder.nonempty_hom isUnder.nonempty_hom
  have h4 : (Crystal.restrict (𝒪 := 𝒪) G ⋙ Crystal.restrict (𝒪 := G ⋙ 𝒪) (isUnder S).ι).IsEquivalence :=
    inferInstanceAs (Crystal.restrict (𝒪 := 𝒪) (isUnder (G.obj S)).ι ⋙ Crystal.restrict (isUnder.map G S)).IsEquivalence
  exact Functor.isEquivalence_of_comp_right _ (Crystal.restrict (𝒪 := G ⋙ 𝒪) (isUnder S).ι)

variable {J : IdealOn 𝒪} [J.IsComplete] {J' : IdealOn (G ⋙ 𝒪)} [J'.IsComplete] (HK : IsAdicCoverClass J K) (HK' : IsAdicCoverClass J' K')
include HK HK'

/-- **Restriction of crystals in vector bundles** along a functor that keeps self-coproducts is an equivalence. -/
theorem VectorBundle.isEquivalence_restrict_of_isPreservedBy : (VectorBundle.restrict (𝒪 := 𝒪) G).IsEquivalence := by
  have h1 := VectorBundle.isEquivalence_restrict (𝒪 := 𝒪) (P := isUnder (G.obj S)) (fun f h ↦ h.of_hom f) hK HK
  have h2 := VectorBundle.isEquivalence_restrict (𝒪 := G ⋙ 𝒪) (P := isUnder S) (fun f h ↦ h.of_hom f) hK' HK'
  have h3 := h.isEquivalence_restrict_vectorBundle (𝒪 := (isUnder (G.obj S)).ι ⋙ 𝒪) isUnder.nonempty_hom isUnder.nonempty_hom
  have h4 : (VectorBundle.restrict (𝒪 := 𝒪) G ⋙ VectorBundle.restrict (𝒪 := G ⋙ 𝒪) (isUnder S).ι).IsEquivalence :=
    inferInstanceAs (VectorBundle.restrict (𝒪 := 𝒪) (isUnder (G.obj S)).ι ⋙ VectorBundle.restrict (isUnder.map G S)).IsEquivalence
  exact Functor.isEquivalence_of_comp_right _ (VectorBundle.restrict (𝒪 := G ⋙ 𝒪) (isUnder S).ι)

/-- **Restriction of F-crystals** along a functor that keeps self-coproducts is an equivalence. -/
theorem FCrystal.isEquivalence_restrict_of_isPreservedBy {φ : 𝒪 ⟶ 𝒪} {α : 𝒪 ⟶ L} {I : IdealOn 𝒪} (hα : I.IsAway α)
    {I' : IdealOn (G ⋙ 𝒪)} (hα' : I'.IsAway (Functor.whiskerLeft G α)) (hI : ∀ X, Function.Injective (α.app X).hom) :
    (FCrystal.restrict (φ := φ) (α := α) G).IsEquivalence := by
  have h1 := FCrystal.isEquivalence_restrict (φ := φ) (α := α) (P := isUnder (G.obj S)) HK (fun f h ↦ h.of_hom f) hK hα hI
  have h2 := FCrystal.isEquivalence_restrict (φ := Functor.whiskerLeft G φ) (α := Functor.whiskerLeft G α) (P := isUnder S) HK'
    (fun f h ↦ h.of_hom f) hK' hα' fun X ↦ hI (G.obj X)
  have h3 := h.isEquivalence_restrict_fCrystal isUnder.nonempty_hom isUnder.nonempty_hom (Functor.whiskerLeft (isUnder (G.obj S)).ι φ)
    (Functor.whiskerLeft (isUnder (G.obj S)).ι α)
  let e : FCrystal.restrict (φ := φ) (α := α) (isUnder (G.obj S)).ι ⋙ FCrystal.restrict (isUnder.map G S) ≅
      FCrystal.restrict (φ := φ) (α := α) G ⋙ FCrystal.restrict (φ := Functor.whiskerLeft G φ) (α := Functor.whiskerLeft G α) (isUnder S).ι :=
    Iso.refl _
  have h4 := @Functor.isEquivalence_of_iso _ _ _ _ _ _ e (Functor.isEquivalence_trans _ _)
  exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ _
    (FCrystal.restrict (φ := Functor.whiskerLeft G φ) (α := Functor.whiskerLeft G α) (isUnder S).ι) h2 h4

end General

end TauCeti
