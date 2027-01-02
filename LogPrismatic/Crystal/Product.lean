/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Away
public import LogPrismatic.Crystal.Determined
public import LogPrismatic.Crystal.Equivalence
public import LogPrismatic.Crystal.Extension
public import LogPrismatic.Crystal.FCrystal
public import LogPrismatic.Pullback.Product

/-!
# Crystals on finite products

Let `𝒪` be a functor from `𝒟` to commutative rings and `P` a property of objects such that every object `X` is a finite product of objects `C i`
with property `P`, in the following sense: the ring of `X` is the product of the rings of the `C i`, and this remains true after every map
`X ⟶ Y`. Then crystals on the objects with property `P` are the same as crystals on `𝒟`: the value at `X` is the product of the values at the
`C i`. The same holds for vector bundles and for F-crystals (`proofs.md`, 11.7).

So crystals do not see whether an object is connected. This gives descent along covering families with several members.

## Main definitions

* `IsProductCovered 𝒪 P`: every object is a product of objects with property `P`, as far as `𝒪` can see.

## Main results

* `OModule.IsCrystal.isDetermined`: crystals are determined by their values on the objects with property `P`.
* `Crystal.isEquivalence_restrict_of_isProductCovered`, and the same for `VectorBundle` and `FCrystal`.
* `IsProductCovered.of_isAway`: the condition for `𝒪` implies the condition for `X ↦ 𝒪 X [1/I X]`.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2. No prisms occur.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 L : 𝒟 ⥤ CommRingCat.{u}} {P : ObjectProperty 𝒟}

/-- The maps `q i : X ⟶ C i` present the ring of `X` as a product, and this remains true after every map `X ⟶ Y`. -/
def IsProductFamily (𝒪 : 𝒟 ⥤ CommRingCat.{u}) {ι : Type} {X : 𝒟} {C : ι → 𝒟} (q : ∀ i, X ⟶ C i) : Prop :=
  ∀ {Y : 𝒟} (g : X ⟶ Y), ∃ (D : ι → 𝒟) (h : ∀ i, C i ⟶ D i) (r : ∀ i, Y ⟶ D i), (∀ i, IsPushout (q i) g (h i) (r i)) ∧
    Function.Bijective fun (x : 𝒪.obj Y) i ↦ (𝒪.map (r i)).hom x

/-- Every object `X` is a finite product of objects with property `P`, as far as the rings `𝒪 X` can see. -/
def IsProductCovered (𝒪 : 𝒟 ⥤ CommRingCat.{u}) (P : ObjectProperty 𝒟) : Prop :=
  ∀ X : 𝒟, ∃ (ι : Type) (_ : Finite ι) (C : ι → 𝒟) (q : ∀ i, X ⟶ C i), (∀ i, P (C i)) ∧ IsProductFamily 𝒪 q

theorem IsProductFamily.bijective {ι : Type} {X : 𝒟} {C : ι → 𝒟} {q : ∀ i, X ⟶ C i} (H : IsProductFamily 𝒪 q) :
    Function.Bijective fun (x : 𝒪.obj X) i ↦ (𝒪.map (q i)).hom x := by
  obtain ⟨D, h, r, sq, hb⟩ := H (𝟙 X)
  have h1 (i : ι) : IsIso (h i) := (sq i).isIso_inl_of_isIso
  have h2 : (fun (x : 𝒪.obj X) i ↦ (𝒪.map (r i)).hom x) = (fun x i ↦ (𝒪.map (h i)).hom (x i)) ∘ fun x i ↦ (𝒪.map (q i)).hom x :=
    funext fun x ↦ funext fun i ↦ by
      have h3 : q i ≫ h i = r i := (sq i).w.trans (Category.id_comp _)
      rw [← h3, 𝒪.map_comp]; rfl
  rw [h2] at hb
  refine (Function.Bijective.of_comp_iff' ?_ _).mp hb
  exact Function.Bijective.piMap fun i ↦ ConcreteCategory.bijective_of_isIso (𝒪.map (h i))

/-- The ideals of a product are the products of the ideals of the factors: the condition for `𝒪` implies the condition for `𝒪 / J ^ n`. -/
theorem IsProductFamily.level {ι : Type} [Finite ι] {X : 𝒟} {C : ι → 𝒟} {q : ∀ i, X ⟶ C i} (H : IsProductFamily 𝒪 q) (J : IdealOn 𝒪) (n : ℕ) :
    IsProductFamily (J.level n) q := fun {Y} g ↦ by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨D, h, r, sq, hb⟩ := H g
  refine ⟨D, h, r, sq, (injective_iff_map_eq_zero (RingHom.pi fun i ↦ ((J.level n).map (r i)).hom)).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ z : 𝒪.obj Y, Ideal.Quotient.mk (J.ideal Y ^ n) z = x := Ideal.Quotient.mk_surjective x
    obtain ⟨e, h1, -, h3⟩ := exists_idempotents (b := fun i ↦ (𝒪.map (r i)).hom) hb
    have h4 (i : ι) : (𝒪.map (r i)).hom x ∈ (J.ideal Y ^ n).map (𝒪.map (r i)).hom := by
      rw [J.map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx i)
    choose y hy hy' using fun i ↦ (Ideal.mem_map_iff_of_surjective _ (surjective_of_bijective_pi (b := fun i ↦ (𝒪.map (r i)).hom) hb i)).mp (h4 i)
    have h5 (i : ι) : e i * x = e i * y i := hb.1 (funext fun j ↦ by
      change (𝒪.map (r j)).hom _ = (𝒪.map (r j)).hom _
      rw [map_mul, map_mul]
      obtain rfl | hij := eq_or_ne j i
      · rw [hy']
      · rw [h3 j i hij, zero_mul, zero_mul])
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    rw [← one_mul x, ← h1, Finset.sum_mul]
    exact sum_mem fun i _ ↦ h5 i ▸ Ideal.mul_mem_left _ _ (hy i)
  · choose y' hy using fun i ↦ Ideal.Quotient.mk_surjective (y i)
    obtain ⟨x, hx⟩ := hb.2 y'
    exact ⟨Ideal.Quotient.mk _ x, funext fun i ↦ (congrArg (Ideal.Quotient.mk _) (congrFun hx i)).trans (hy i)⟩

theorem IsProductCovered.level (H : IsProductCovered 𝒪 P) (J : IdealOn 𝒪) (n : ℕ) : IsProductCovered (J.level n) P := fun X ↦ by
  obtain ⟨ι, _, C, q, hC, hq⟩ := H X
  exact ⟨ι, inferInstance, C, q, hC, hq.level J n⟩

/-- **The condition for `𝒪` implies the condition for `X ↦ 𝒪 X [1/I X]`.** -/
theorem IsProductFamily.of_isAway {ι : Type} [Finite ι] {X : 𝒟} {C : ι → 𝒟} {q : ∀ i, X ⟶ C i} (H : IsProductFamily 𝒪 q) {I : IdealOn 𝒪}
    {α : 𝒪 ⟶ L} (hα : I.IsAway α) (hI : ∀ X, Function.Injective (α.app X).hom) : IsProductFamily L q := fun {Y} g ↦ by
  have := Fintype.ofFinite ι
  obtain ⟨D, h, r, sq, hb⟩ := H g
  have nat (i : ι) (a : 𝒪.obj Y) : (L.map (r i)).hom ((α.app Y).hom a) = (α.app (D i)).hom ((𝒪.map (r i)).hom a) :=
    RingHom.congr_fun (naturality_hom α (r i)) a
  refine ⟨D, h, r, sq, (injective_iff_map_eq_zero (RingHom.pi fun i ↦ (L.map (r i)).hom)).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (hα Y).exists_eq x
    refine (hα Y).eq_zero (n := n) fun b hb' ↦ ?_
    obtain ⟨a, ha⟩ := hn b hb'
    have h1 : a = 0 := hb.1 (funext fun i ↦ hI (D i) (by
      change (α.app (D i)).hom ((𝒪.map (r i)).hom a) = (α.app (D i)).hom ((𝒪.map (r i)).hom 0)
      have h2 : (L.map (r i)).hom x = 0 := congrFun hx i
      rw [← nat, ha, map_mul, h2, mul_zero, map_zero, map_zero]))
    rw [smul_eq_mul, ← ha, h1, map_zero]
  · choose n hn using fun i ↦ (hα (D i)).exists_eq (y i)
    have key (b : 𝒪.obj Y) (hb' : b ∈ I.ideal Y ^ ∑ i, n i) :
        ∃ a : 𝒪.obj Y, ∀ i, (α.app (D i)).hom ((𝒪.map (r i)).hom a) = (α.app (D i)).hom ((𝒪.map (r i)).hom b) * y i := by
      choose a ha using fun i ↦ hn i ((𝒪.map (r i)).hom b) (Ideal.pow_le_pow_right (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
        (I.map_pow (r i) _ ▸ Ideal.mem_map_of_mem _ hb'))
      obtain ⟨a', ha'⟩ := hb.2 a
      exact ⟨a', fun i ↦ (congrArg _ (congrFun ha' i)).trans (ha i)⟩
    choose a ha using key
    obtain ⟨k, b, t, hb', h1⟩ := exists_sum_eq_one (hα Y).map_eq_top (∑ i, n i)
    refine ⟨∑ j, t j * (α.app Y).hom (a (b j) (hb' j)), funext fun i ↦ ?_⟩
    change (L.map (r i)).hom _ = y i
    rw [map_sum, ← one_mul (y i), ← map_one (L.map (r i)).hom, ← h1, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_mul, nat, nat, ha, mul_assoc]

theorem IsProductCovered.of_isAway (H : IsProductCovered 𝒪 P) {I : IdealOn 𝒪} {α : 𝒪 ⟶ L} (hα : I.IsAway α)
    (hI : ∀ X, Function.Injective (α.app X).hom) : IsProductCovered L P := fun X ↦ by
  obtain ⟨ι, _, C, q, hC, hq⟩ := H X
  exact ⟨ι, inferInstance, C, q, hC, hq.of_isAway hα hI⟩

variable (hP : ∀ {X Y : 𝒟}, (X ⟶ Y) → P X → P Y) (H : IsProductCovered 𝒪 P)

include hP H in
/-- **Crystals are determined by their values on the objects with property `P`.** -/
theorem OModule.IsCrystal.isDetermined {M : OModule 𝒪} (hM : IsCrystal 𝒪 M) : M.IsDetermined P := fun X y hy ↦ by
  obtain ⟨ι, _, C, q, hC, hq⟩ := H X
  have h1 := IsBaseChangeMap.bijective_pi hq.bijective fun i ↦ hM (q i)
  obtain ⟨x, hx⟩ := h1.2 fun i ↦ y (hC i) (q i)
  have hx' (i : ι) : M.map (q i) x = y (hC i) (q i) := congrFun hx i
  refine ⟨x, fun {Z} hZ g ↦ ?_, fun x' h ↦ h1.1 (funext fun i ↦ (h (hC i) (q i)).trans (hx' i).symm)⟩
  obtain ⟨D, h, r, sq, hb⟩ := hq g
  refine (IsBaseChangeMap.bijective_pi hb fun i ↦ hM (r i)).1 (funext fun i ↦ ?_)
  have hD := hP (r i) hZ
  change M.map (r i) (M.map g x) = M.map (r i) (y hZ g)
  rw [← M.map_comp, ← (sq i).w, M.map_comp, hx', ← hy (hC i) hD, (sq i).w, hy hZ hD]

namespace Crystal

section Extension

variable (F : Crystal (P.ι ⋙ 𝒪)) {ι : Type} [Finite ι] {X : 𝒟} {C : ι → 𝒟} {q : ∀ i, X ⟶ C i} (hC : ∀ i, P (C i)) (hq : IsProductFamily 𝒪 q)

include hP hC hq in
/-- **The value of a crystal at a product** is the product of its values. -/
theorem nonempty_extension_of_isProductFamily : Nonempty (F.Extension X) := by
  let b (i : ι) : 𝒪.obj X →+* 𝒪.obj (C i) := (𝒪.map (q i)).hom
  let M := PiAlong b fun i ↦ F.on (hC i)
  let l (i : ι) : M →ₛₗ[b i] F.on (hC i) := PiAlong.proj b _ i
  have hl (i : ι) : IsBaseChangeMap (b i) (l i) := isBaseChangeMap_of_bijective_pi hq.bijective (PiAlong.bijective_proj b _) i
  have key : ∀ {Z : 𝒟} (hZ : P Z) (g : X ⟶ Z) (m : M), ∃! z : F.on hZ, ∀ (i : ι) {T : 𝒟} (hT : P T) (e : Z ⟶ T)
      (c : C i ⟶ T), q i ≫ c = g ≫ e → F.tr hZ hT e z = F.tr (hC i) hT c (l i m) := fun {Z} hZ g m ↦ by
    obtain ⟨D, h, r, sq, hb⟩ := hq g
    have hD (i : ι) := hP (r i) hZ
    have h1 := IsBaseChangeMap.bijective_pi hb fun i ↦ F.isBaseChangeMap_tr hZ (hD i) (r i)
    obtain ⟨z, hz⟩ := h1.2 fun i ↦ F.tr (hC i) (hD i) (h i) (l i m)
    have hz' (i : ι) : F.tr hZ (hD i) (r i) z = F.tr (hC i) (hD i) (h i) (l i m) := congrFun hz i
    refine ⟨z, fun i {T} hT e c w ↦ ?_, fun z' h' ↦ h1.1 (funext fun i ↦ (h' i (hD i) (r i) (h i) (sq i).w).trans (hz' i).symm)⟩
    rw [← (sq i).inr_desc c e w, F.tr_comp hZ (hD i) hT, hz', ← F.tr_comp, (sq i).inl_desc]
  choose ρ hρ hu using @key
  let ρ' : ∀ {Z : 𝒟} (hZ : P Z) (g : X ⟶ Z), M →ₛₗ[(𝒪.map g).hom] F.on hZ := fun hZ g ↦
    { toFun := ρ hZ g
      map_add' := fun x y ↦ ((hu hZ g _ _) fun i {T} hT e c h ↦ by
        rw [map_add, map_add, map_add, hρ hZ g x i hT e c h, hρ hZ g y i hT e c h]).symm
      map_smul' := fun a x ↦ ((hu hZ g _ _) fun i {T} hT e c h ↦ by
        rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, hρ hZ g x i hT e c h, ← RingHom.comp_apply, ← RingHom.comp_apply,
          hom_comp_eq h]).symm }
  have hρ' : ∀ {Z T : 𝒟} (hZ : P Z) (hT : P T) (g : X ⟶ Z) (m : M) (i : ι) (e : Z ⟶ T) (c : C i ⟶ T), q i ≫ c = g ≫ e →
      F.tr hZ hT e (ρ' hZ g m) = F.tr (hC i) hT c (l i m) := fun hZ hT g m i e c h ↦ hρ hZ g m i hT e c h
  refine ⟨⟨M, ρ', fun hZ hZ' g e x ↦ ((hu hZ' _ _ _) fun i {T} hT e' c h ↦ ?_).symm, fun {Z} hZ g ↦ ?_⟩⟩
  · rw [← F.tr_comp, hρ' hZ hT g x i _ c (by rw [h, Category.assoc])]
  · obtain ⟨D, h, r, sq, hb⟩ := hq g
    have hD (i : ι) := hP (r i) hZ
    let n (i : ι) : M →ₛₗ[(𝒪.map (q i ≫ h i)).hom] F.on (hD i) :=
      { toFun := fun m ↦ F.tr (hC i) (hD i) (h i) (l i m)
        map_add' := fun x y ↦ by rw [map_add, map_add]
        map_smul' := fun a x ↦ by rw [map_smulₛₗ, map_smulₛₗ, ← RingHom.comp_apply, hom_comp] }
    refine IsBaseChangeMap.of_pi hb (fun i ↦ F.isBaseChangeMap_tr hZ (hD i) (r i)) (c := fun i ↦ (𝒪.map (q i ≫ h i)).hom)
      (fun i ↦ by rw [hom_comp, (sq i).w]) (n := n) (fun i ↦ ?_) fun i x ↦ (hρ' hZ (hD i) g x i (r i) (h i) (sq i).w).symm
    exact ((hl i).trans_iff (hom_comp (q i) (h i)) (l'' := n i) fun _ ↦ rfl).mpr (F.isBaseChangeMap_tr (hC i) (hD i) (h i))

end Extension

variable (P) in
include hP H in
/-- **Crystals on `𝒟` are the same as crystals on the objects with property `P`**, if every object is a finite product of such objects. -/
theorem isEquivalence_restrict_of_isProductCovered : (restrict (𝒪 := 𝒪) P.ι).IsEquivalence where
  faithful := ⟨fun {F G f g} h ↦ ObjectProperty.hom_ext _ ((G.property.isDetermined hP H).bijective_restrict.1 (congrArg (fun k ↦ k.hom) h))⟩
  full := ⟨fun {F G} f ↦ by
    obtain ⟨g, hg⟩ := (G.property.isDetermined hP H).bijective_restrict.2 f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
  essSurj := ⟨fun F ↦ by
    have h0 (X : 𝒟) : Nonempty (F.Extension X) := by
      obtain ⟨ι, _, C, q, hC, hq⟩ := H X
      exact nonempty_extension_of_isProductFamily hP F hC hq
    refine exists_restrict_iso_of_extension F (fun X ↦ (h0 X).some) (fun X y hy ↦ ?_) fun {X Y} a m hm ↦ ?_
    · generalize (h0 X).some = e
      obtain ⟨ι, _, C, q, hC, hq⟩ := H X
      have h1 := IsBaseChangeMap.bijective_pi hq.bijective fun i ↦ e.isBaseChangeMap (hC i) (q i)
      obtain ⟨x, hx⟩ := h1.2 fun i ↦ y (hC i) (q i)
      have hx' (i : ι) : e.ρ (hC i) (q i) x = y (hC i) (q i) := congrFun hx i
      refine ⟨x, fun {Z} hZ g ↦ ?_, fun x' h ↦ h1.1 (funext fun i ↦ (h (hC i) (q i)).trans (hx' i).symm)⟩
      obtain ⟨D, h, r, sq, hb⟩ := hq g
      have hD (i : ι) := hP (r i) hZ
      refine (IsBaseChangeMap.bijective_pi hb fun i ↦ F.isBaseChangeMap_tr hZ (hD i) (r i)).1 (funext fun i ↦ ?_)
      change F.tr hZ (hD i) (r i) (e.ρ hZ g x) = F.tr hZ (hD i) (r i) (y hZ g)
      rw [← e.ρ_comp, ← (sq i).w, e.ρ_comp (hC i), hx', ← hy (hC i) (hD i), (sq i).w, hy hZ (hD i)]
    · obtain ⟨ι, _, C, q, hC, hq⟩ := H Y
      exact IsBaseChangeMap.of_pi hq.bijective (fun i ↦ (h0 Y).some.isBaseChangeMap (hC i) (q i)) (c := fun i ↦ (𝒪.map (a ≫ q i)).hom)
        (fun i ↦ hom_comp a (q i)) (n := fun i ↦ (h0 X).some.ρ (hC i) (a ≫ q i)) (fun i ↦ (h0 X).some.isBaseChangeMap (hC i) _)
        fun i x ↦ (hm x (hC i) (q i)).symm⟩

end Crystal

include H in
/-- A crystal is a vector bundle if its values at the objects with property `P` are finite projective. -/
theorem OModule.IsCrystal.isVectorBundle_of_isProductCovered {F : OModule 𝒪} (hF : IsCrystal 𝒪 F)
    (h : ((OModule.restrict P.ι).obj F).IsVectorBundle) : F.IsVectorBundle := by
  have key (X : 𝒟) : Module.Finite (𝒪.obj X) (F.obj X) ∧ Module.Projective (𝒪.obj X) (F.obj X) := by
    obtain ⟨ι, _, C, q, hC, hq⟩ := H X
    have h1 (i : ι) : Module.Finite (𝒪.obj (C i)) (F.obj (C i)) := h.finite ⟨C i, hC i⟩
    have h2 (i : ι) : Module.Projective (𝒪.obj (C i)) (F.obj (C i)) := h.projective ⟨C i, hC i⟩
    exact finite_projective_of_pi hq.bijective fun i ↦ hF (q i)
  exact ⟨hF, fun X ↦ (key X).1, fun X ↦ (key X).2⟩

variable (P) in
include hP H in
/-- **Vector bundles on `𝒟` are the same as vector bundles on the objects with property `P`**, if every object is a finite product of such
objects. -/
theorem VectorBundle.isEquivalence_restrict_of_isProductCovered : (VectorBundle.restrict (𝒪 := 𝒪) P.ι).IsEquivalence where
  faithful := ⟨fun {F G f g} h ↦ ObjectProperty.hom_ext _
    ((G.property.isCrystal.isDetermined hP H).bijective_restrict.1 (congrArg (fun k ↦ k.hom) h))⟩
  full := ⟨fun {F G} f ↦ by
    obtain ⟨g, hg⟩ := (G.property.isCrystal.isDetermined hP H).bijective_restrict.2 f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
  essSurj := ⟨fun F ↦ by
    have := Crystal.isEquivalence_restrict_of_isProductCovered P hP H
    let F₀ : Crystal (P.ι ⋙ 𝒪) := ⟨F.obj, F.property.isCrystal⟩
    let F' := (Crystal.restrict (𝒪 := 𝒪) P.ι).objPreimage F₀
    let e : (OModule.restrict P.ι).obj F'.obj ≅ F.obj := (ObjectProperty.ι _).mapIso ((Crystal.restrict (𝒪 := 𝒪) P.ι).objObjPreimageIso F₀)
    exact ⟨⟨F'.obj, F'.property.isVectorBundle_of_isProductCovered H (F.property.of_iso e.symm)⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

variable (P) in
include hP H in
/-- **F-crystals on `𝒟` are the same as F-crystals on the objects with property `P`**, if every object is a finite product of such objects. -/
theorem FCrystal.isEquivalence_restrict_of_isProductCovered (HL : IsProductCovered L P) (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L) :
    (FCrystal.restrict (φ := φ) (α := α) P.ι).IsEquivalence := by
  have hb {N M : OModule L} (hM : M.IsCrystal L) : Function.Bijective ((OModule.restrict P.ι).map : (N ⟶ M) → _) :=
    (hM.isDetermined hP HL).bijective_restrict
  have := VectorBundle.isEquivalence_restrict_of_isProductCovered P hP H
  refine Inserter.isEquivalence_lift _ _ _ _ (P := OModule.IsVectorBundle) (P' := OModule.IsVectorBundle) (fun _ ↦ Iff.rfl)
    (fun _ ↦ Iff.rfl) (fun _ hF ↦ OModule.IsFCrystal.restrict φ α P.ι hF) (fun F F' _ hF' ↦ (hF'.isCrystal.isDetermined hP H).bijective_restrict)
    (fun F F' _ hF' ↦ hb (hF'.isCrystal.baseChange α)) (fun F hF k hk ↦ ?_) fun F hF ↦ ?_
  · obtain ⟨g, hg⟩ := (hb (hF.isCrystal.baseChange (φ ≫ α))).2 (inv ((OModule.restrict P.ι).map k))
    exact ⟨g, (hb (hF.isCrystal.baseChange (φ ≫ α))).1 (by rw [Functor.map_comp, hg, IsIso.hom_inv_id]; rfl),
      (hb (hF.isCrystal.baseChange α)).1 (by rw [Functor.map_comp, hg, IsIso.inv_hom_id]; rfl)⟩
  · let F' := (VectorBundle.restrict (𝒪 := 𝒪) P.ι).objPreimage ⟨F, hF⟩
    exact ⟨F'.obj, F'.property, ⟨(ObjectProperty.ι _).mapIso ((VectorBundle.restrict (𝒪 := 𝒪) P.ι).objObjPreimageIso ⟨F, hF⟩)⟩⟩

end TauCeti
