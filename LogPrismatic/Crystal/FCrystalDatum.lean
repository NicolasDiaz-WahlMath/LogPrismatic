/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Cech
public import LogPrismatic.Crystal.FCrystal
public import LogPrismatic.Pullback.Twist

/-!
# The Čech description of F-crystals

Let `S` be an object of `𝒟` such that every object `X` has a cover `X ⟶ C` with a map `S ⟶ C`. Then an F-crystal on `𝒟` is the same as a finite
projective module `M` over `𝒪 S` with a descent datum `ε` over the self-coproducts of `S` and an isomorphism `Φ : L ⊗_φ M ≅ L ⊗ M` that is
compatible with `ε` (`proofs.md`, 5.11).

## Main definitions

* `CosimplicialRing.Hom`, `CosimplicialRing.Hom.baseChange`: change of coefficients for modules with descent datum.
* `SelfCoproducts.ringHom`: the map of cosimplicial rings given by a natural map `𝒪 ⟶ L`.
* `SelfCoproducts.FCrystalDatum T φ α`: the triples `(M, ε, Φ)`.

## Main results

* `SelfCoproducts.baseChangeIso`: the crystal of a descent datum commutes with change of coefficients.
* `SelfCoproducts.isEquivalence_toFCrystal`, `FCrystal.equivalenceFCrystalDatum`: the Čech description.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.5.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

universe u v w

namespace CosimplicialRing

variable {A A₁ A₂ A' A₁' A₂' : Type u} [CommRing A] [CommRing A₁] [CommRing A₂] [CommRing A'] [CommRing A₁'] [CommRing A₂']

/-- A map of cosimplicial rings, in degrees `≤ 2`. -/
structure Hom (R : CosimplicialRing A A₁ A₂) (R' : CosimplicialRing A' A₁' A₂') where
  /-- The map in degree `0`. -/
  b : A →+* A'
  /-- The map in degree `1`. -/
  b₁ : A₁ →+* A₁'
  /-- The map in degree `2`. -/
  b₂ : A₂ →+* A₂'
  comm₁ : ∀ ν, b₁.comp (R.a ν) = (R'.a ν).comp b
  comm₂ : ∀ i, b₂.comp (R.c i) = (R'.c i).comp b
  commδ : ∀ {i j : Fin 3} (hij : i < j), b₂.comp (R.δ hij) = (R'.δ hij).comp b₁

variable {R : CosimplicialRing A A₁ A₂} {R' : CosimplicialRing A' A₁' A₂'} (β : R.Hom R')

/-- The descent datum on `A' ⊗ M`. -/
def Hom.baseChangeObj (D : DescentContext.Datum R.context) : DescentContext.Datum R'.context where
  obj := .of _ (Pullback β.b D.obj)
  iso :=
    { hom := ModuleCat.ofHom (Pullback.twist (β.comm₁ 0) (β.comm₁ 1) (ε D))
      inv := ModuleCat.ofHom (Pullback.twist (β.comm₁ 1) (β.comm₁ 0) (ε' D))
      hom_inv_id := ModuleCat.hom_ext (by
        change Pullback.twist (β.comm₁ 1) (β.comm₁ 0) (ε' D) ∘ₗ Pullback.twist (β.comm₁ 0) (β.comm₁ 1) (ε D) = LinearMap.id
        rw [← Pullback.twist_comp, ε'_comp_ε, Pullback.twist_id])
      inv_hom_id := ModuleCat.hom_ext (by
        change Pullback.twist (β.comm₁ 0) (β.comm₁ 1) (ε D) ∘ₗ Pullback.twist (β.comm₁ 1) (β.comm₁ 0) (ε' D) = LinearMap.id
        rw [← Pullback.twist_comp, ε_comp_ε', Pullback.twist_id]) }
  cocycle := ModuleCat.hom_ext (by
    have h {i j : Fin 3} (hij : i < j) := Pullback.res_twist (β.comm₁ 0) (β.comm₁ 1) (R.δ_zero hij) (R.δ_one hij) (R'.δ_zero hij)
      (R'.δ_one hij) (β.comm₂ i) (β.comm₂ j) (β.commδ hij) (ε D)
    refine Eq.trans (congrArg₂ (fun k l ↦ k ∘ₗ l) (h _) (h _)) (Eq.trans ?_ (h _).symm)
    exact (Pullback.twist_comp _ (β.comm₂ 1) _ _ _).symm.trans (congrArg (Pullback.twist _ _) (ε_cocycle D)))

theorem Hom.ε_baseChangeObj (D : DescentContext.Datum R.context) :
    ε (β.baseChangeObj D) = Pullback.twist (β.comm₁ 0) (β.comm₁ 1) (ε D) := rfl

/-- **Change of coefficients** for modules with descent datum. -/
def Hom.baseChange : DescentContext.Datum R.context ⥤ DescentContext.Datum R'.context where
  obj := β.baseChangeObj
  map f := ⟨ModuleCat.ofHom (Pullback.map β.b f.hom.hom), ModuleCat.hom_ext
    (Pullback.twist_naturality (β.comm₁ 0) (β.comm₁ 1) (LinearMap.ext (ε_comm f)))⟩
  map_id _ := DescentContext.Datum.hom_ext (ModuleCat.hom_ext (Pullback.map_id β.b))
  map_comp _ _ := DescentContext.Datum.hom_ext (ModuleCat.hom_ext (Pullback.map_comp β.b _ _))

end CosimplicialRing

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 𝒪' L : 𝒟 ⥤ CommRingCat.{u}}

namespace SelfCoproducts

variable {S : 𝒟} (T : SelfCoproducts S) (β : 𝒪 ⟶ 𝒪') (hS : ∀ X : 𝒟, Nonempty (S ⟶ X))

/-- The map of cosimplicial rings given by a natural map. -/
def ringHom : (T.ring 𝒪).Hom (T.ring 𝒪') where
  b := (β.app S).hom
  b₁ := (β.app T.S₁).hom
  b₂ := (β.app T.S₂).hom
  comm₁ _ := (naturality_hom β _).symm
  comm₂ _ := (naturality_hom β _).symm
  commδ _ := (naturality_hom β _).symm

variable {T hS}

section

variable {F : OModule 𝒪} {M : Type u} [AddCommGroup M] [Module (𝒪.obj S) M] {X : 𝒟} {f : S ⟶ X} (l : M →ₛₗ[(𝒪.map f).hom] F.obj X)

/-- The map `m ↦ 1 ⊗ l m`. -/
def baseChangeLAux : M →ₛₗ[(𝒪'.map f).hom.comp (β.app S).hom] ((OModule.baseChange β).obj F).obj X where
  toFun m := F.toBaseChange β X (l m)
  map_add' x y := by rw [map_add, map_add]; rfl
  map_smul' a x := by
    rw [map_smulₛₗ, map_smulₛₗ, naturality_hom]
    rfl

/-- The map `𝒪' S ⊗ M → 𝒪' X ⊗ F X` induced by a semilinear map `M → F X`. -/
def baseChangeL : Pullback (β.app S).hom M →ₛₗ[(𝒪'.map f).hom] ((OModule.baseChange β).obj F).obj X :=
  Pullback.liftₛₗ (baseChangeLAux β l)

theorem baseChangeL_mk (m : M) : baseChangeL β l (Pullback.mk _ _ m) = F.toBaseChange β X (l m) := Pullback.liftₛₗ_mk _ _

theorem isBaseChangeMap_baseChangeL {l : M →ₛₗ[(𝒪.map f).hom] F.obj X} (h : IsBaseChangeMap (𝒪.map f).hom l) :
    IsBaseChangeMap (𝒪'.map f).hom (baseChangeL β l) :=
  (isBaseChangeMap_mk.trans_iff rfl (l' := baseChangeL β l) (l'' := baseChangeLAux β l) fun m ↦ (baseChangeL_mk β l m).symm).mp
    ((h.trans_iff (naturality_hom β f).symm (l' := F.toBaseChange β X) (l'' := baseChangeLAux β l) fun _ ↦ rfl).mpr
      (F.isBaseChangeMap_toBaseChange β X))

theorem lift_baseChangeL (y : Pullback (𝒪.map f).hom M) : Pullback.lift (baseChangeL β l)
    ((Pullback.compEquiv M (β.app S).hom (𝒪'.map f).hom).symm (Pullback.trans M (naturality_hom β f).symm y)) =
      F.toBaseChange β X (Pullback.lift l y) := by
  induction y using Pullback.induction with
  | smul_mk a m =>
    rw [map_smulₛₗ, Pullback.trans_mk, map_smul, map_smul, Pullback.compEquiv_symm_mk, Pullback.lift_mk, baseChangeL_mk, map_smul,
      Pullback.lift_mk, map_smulₛₗ]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy, map_add, map_add]
    rfl

theorem lift_baseChangeL_comp_twist {f' : S ⟶ X} {l : M →ₛₗ[(𝒪.map f).hom] F.obj X} {l' : M →ₛₗ[(𝒪.map f').hom] F.obj X}
    {g : Pullback (𝒪.map f).hom M →ₗ[𝒪.obj X] Pullback (𝒪.map f').hom M} (hg : ∀ y, Pullback.lift l' (g y) = Pullback.lift l y) :
    Pullback.lift (baseChangeL β l') ∘ₗ Pullback.twist (naturality_hom β f).symm (naturality_hom β f').symm g =
      Pullback.lift (baseChangeL β l) := Pullback.hom_ext₂ fun m ↦ by
  rw [LinearMap.comp_apply, Pullback.twist_mk_mk, lift_baseChangeL, Pullback.lift_mk, baseChangeL_mk, hg, Pullback.lift_mk]

end

/-- The change of coefficients of a crystal realizes the change of coefficients of the descent datum. -/
def realizationBaseChange {D : DescentContext.Datum (T.ring 𝒪).context} {F : OModule 𝒪} (r : (T.points 𝒪 hS).Realization D F) :
    (T.points 𝒪' hS).Realization ((T.ringHom β).baseChange.obj D) ((OModule.baseChange β).obj F) where
  l {X} (f : S ⟶ X) := baseChangeL (f := f) β (r.l f)
  map_l {X Y} g (f : S ⟶ X) x := DFunLike.congr_fun (Pullback.semilinear_ext (f := (β.app S).hom) (M := D.obj) (g := (𝒪'.map (f ≫ g)).hom)
    (l := { ((((OModule.baseChange β).obj F).map g).toAddMonoidHom.comp (baseChangeL (f := f) β (r.l f)).toAddMonoidHom) with
      map_smul' := fun a x ↦ by
        change ((OModule.baseChange β).obj F).map g (baseChangeL (f := f) β (r.l f) (a • x)) = _
        rw [map_smulₛₗ, map_smulₛₗ, ← hom_comp]
        rfl })
    (l' := baseChangeL (f := f ≫ g) β (r.l (f ≫ g))) fun m ↦ by
      exact (congrArg (((OModule.baseChange β).obj F).map g) (baseChangeL_mk (f := f) β (r.l f) m)).trans
        ((F.toBaseChange_map β g _).symm.trans ((congrArg (F.toBaseChange β Y) (r.map_l g f m)).trans
          (baseChangeL_mk (f := f ≫ g) β (r.l (f ≫ g)) m).symm))) x
  isBaseChangeMap {X} (f : S ⟶ X) := isBaseChangeMap_baseChangeL (f := f) β (r.isBaseChangeMap f)
  lift_glue {X} (f f' : S ⟶ X) x := by
    have h1 : (T.points 𝒪' hS).glue ((T.ringHom β).baseChange.obj D) f f' = Pullback.twist (naturality_hom β f).symm
        (naturality_hom β f').symm ((T.points 𝒪 hS).glue D f f') :=
      Pullback.res_twist ((T.ringHom β).comm₁ 0) ((T.ringHom β).comm₁ 1) ((T.points 𝒪 hS).ev₁_zero f f') ((T.points 𝒪 hS).ev₁_one f f')
        ((T.points 𝒪' hS).ev₁_zero f f') ((T.points 𝒪' hS).ev₁_one f f') (naturality_hom β f).symm (naturality_hom β f').symm
        (naturality_hom β (T.desc f f')).symm (CosimplicialRing.ε D)
    have h2 := lift_baseChangeL_comp_twist (f := f) (f' := f') β (l := r.l f) (l' := r.l f') (g := (T.points 𝒪 hS).glue D f f') (r.lift_glue f f')
    exact (congrArg (fun k ↦ Pullback.lift (baseChangeL (f := f') β (r.l f')) (k x)) h1).trans (LinearMap.congr_fun h2 x)

theorem baseChangeL_naturality {F F' : OModule 𝒪} {M M' : Type u} [AddCommGroup M] [Module (𝒪.obj S) M] [AddCommGroup M']
    [Module (𝒪.obj S) M'] {X : 𝒟} {f : S ⟶ X} {l : M →ₛₗ[(𝒪.map f).hom] F.obj X} {l' : M' →ₛₗ[(𝒪.map f).hom] F'.obj X} {g : F ⟶ F'}
    {h : M →ₗ[𝒪.obj S] M'} (H : ∀ m, g.app X (l m) = l' (h m)) (x : Pullback (β.app S).hom M) :
    ((OModule.baseChange β).map g).app X (baseChangeL β l x) = baseChangeL β l' (Pullback.map _ h x) := by
  induction x using Pullback.induction with
  | smul_mk a m =>
    rw [map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, Pullback.map_mk, baseChangeL_mk, baseChangeL_mk, OModule.baseChange_map_mk, H]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable (T hS)

/-- The module over `𝒪` of a module with descent datum. It is a crystal. -/
noncomputable def toOModule (𝒪 : 𝒟 ⥤ CommRingCat.{u}) : DescentContext.Datum (T.ring 𝒪).context ⥤ OModule 𝒪 :=
  (T.points 𝒪 hS).toCrystal ⋙ ObjectProperty.ι _

instance : (T.toOModule hS 𝒪).Full :=
  have := T.isEquivalence_toCrystal (𝒪 := 𝒪) hS
  inferInstanceAs ((T.points 𝒪 hS).toCrystal ⋙ ObjectProperty.ι _).Full

instance : (T.toOModule hS 𝒪).Faithful :=
  have := T.isEquivalence_toCrystal (𝒪 := 𝒪) hS
  inferInstanceAs ((T.points 𝒪 hS).toCrystal ⋙ ObjectProperty.ι _).Faithful

/-- **The crystal of a descent datum commutes with change of coefficients.** -/
noncomputable def baseChangeIso : (T.ringHom β).baseChange ⋙ T.toOModule hS 𝒪' ≅ T.toOModule hS 𝒪 ⋙ OModule.baseChange β :=
  let r D := realizationBaseChange β ((T.points 𝒪 hS).realization D)
  let c D : Crystal 𝒪' := (Crystal.baseChange β).obj ((T.points 𝒪 hS).toCrystal.obj D)
  have h D := (T.points 𝒪' hS).exists_iso (F := c D) (r D)
  NatIso.ofComponents (fun D ↦ (ObjectProperty.ι _).mapIso (h D).choose) fun {D D'} f ↦
    (CosimplicialRing.Points.existsUnique_hom ((T.points 𝒪' hS).realization ((T.ringHom β).baseChange.obj D)) (r D')
      ((T.ringHom β).baseChange.map f)).unique (fun g x ↦
        (congrArg _ ((T.points 𝒪' hS).toCrystal_map_app ((T.ringHom β).baseChange.map f) g x)).trans ((h D').choose_spec g _))
      fun {X} (g : S ⟶ X) x ↦ (congrArg (((OModule.baseChange β).map ((T.toOModule hS 𝒪).map f)).app X) ((h D).choose_spec g x)).trans
        (baseChangeL_naturality β (f := g) (fun m ↦ (T.points 𝒪 hS).toCrystal_map_app f g m) x)

variable (φ : 𝒪 ⟶ 𝒪) (α : 𝒪 ⟶ L)

/-- The property of a module `M` with descent datum and with a map `L ⊗_φ M ⟶ L ⊗ M` of descent data: `M` is finite projective and the map is an
isomorphism. -/
abbrev IsFCrystalDatum : ObjectProperty (Inserter (T.ringHom (φ ≫ α)).baseChange (T.ringHom α).baseChange) := fun D ↦
  (T.ring 𝒪).IsVectorBundleDatum D.obj ∧ IsIso D.hom

/-- **The triples `(M, ε, Φ)`**: a finite projective module `M` over `𝒪 S`, a descent datum `ε` on it, and an isomorphism `Φ : L ⊗_φ M ≅ L ⊗ M` that
commutes with the descent data induced by `ε`. -/
abbrev FCrystalDatum := (T.IsFCrystalDatum φ α).FullSubcategory

variable {φ α}

theorem IsFCrystalDatum.isFCrystal {D : Inserter (T.ringHom (φ ≫ α)).baseChange (T.ringHom α).baseChange} (hD : T.IsFCrystalDatum φ α D) :
    OModule.IsFCrystal φ α ((Inserter.mapFunctor (T.toOModule hS 𝒪) (T.toOModule hS L) (T.baseChangeIso (φ ≫ α) hS)
      (T.baseChangeIso α hS)).obj D) := by
  have h : IsIso D.hom := hD.2
  refine ⟨((T.points 𝒪 hS).realization D.obj).isVectorBundle ((T.points 𝒪 hS).toCrystal.obj D.obj).property hD.1, ?_⟩
  change IsIso ((T.baseChangeIso (φ ≫ α) hS).inv.app D.obj ≫ (T.toOModule hS L).map D.hom ≫ (T.baseChangeIso α hS).hom.app D.obj)
  infer_instance

/-- The F-crystal of a triple `(M, ε, Φ)`. -/
noncomputable def toFCrystal : T.FCrystalDatum φ α ⥤ FCrystal φ α :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Inserter.mapFunctor (T.toOModule hS 𝒪) (T.toOModule hS L) (T.baseChangeIso (φ ≫ α) hS)
    (T.baseChangeIso α hS)) fun D ↦ IsFCrystalDatum.isFCrystal T hS D.property

/-- **F-crystals are triples `(M, ε, Φ)`**, if `S` maps to every object. -/
theorem isEquivalence_toFCrystal : (T.toFCrystal (φ := φ) (α := α) hS).IsEquivalence := by
  refine Inserter.isEquivalence_lift _ _ _ _ (P := (T.ring 𝒪).IsVectorBundleDatum) (P' := OModule.IsVectorBundle) (fun _ ↦ Iff.rfl)
    (fun _ ↦ Iff.rfl) (fun _ h ↦ IsFCrystalDatum.isFCrystal T hS h) (fun D D' _ _ ↦ ⟨(T.toOModule hS 𝒪).map_injective, (T.toOModule hS 𝒪).map_surjective⟩)
    (fun D D' _ _ ↦ ⟨(T.toOModule hS L).map_injective, (T.toOModule hS L).map_surjective⟩) (fun D _ h hh ↦ isIso_of_reflects_iso h (T.toOModule hS L)) fun F hF ↦ ?_
  obtain ⟨D, hD, ⟨e⟩⟩ := T.exists_vectorBundleDatum hS hF
  exact ⟨D, hD, ⟨(ObjectProperty.ι _).mapIso e⟩⟩

end SelfCoproducts

variable {φ : 𝒪 ⟶ 𝒪} {α : 𝒪 ⟶ L} {K : MorphismProperty 𝒟} {S : 𝒟} (T : SelfCoproducts (isUnder.self S))
  (hK : ∀ X : 𝒟, ∃ (C : 𝒟) (f : X ⟶ C), K f ∧ isUnder S C) {J I : IdealOn 𝒪}

/-- **Čech description of F-crystals** (`proofs.md`, 5.11). -/
noncomputable def FCrystal.equivalenceFCrystalDatum [J.IsComplete] (HK : IsAdicCoverClass J K) (hα : I.IsAway α)
    (hI : ∀ X, Function.Injective (α.app X).hom) :
    FCrystal φ α ≌ T.FCrystalDatum (Functor.whiskerLeft (isUnder S).ι φ) (Functor.whiskerLeft (isUnder S).ι α) :=
  have := FCrystal.isEquivalence_restrict (φ := φ) (P := isUnder S) HK (fun f h ↦ h.of_hom f) hK hα hI
  have := T.isEquivalence_toFCrystal (φ := Functor.whiskerLeft (isUnder S).ι φ) (α := Functor.whiskerLeft (isUnder S).ι α) isUnder.nonempty_hom
  (FCrystal.restrict (isUnder S).ι).asEquivalence.trans (T.toFCrystal isUnder.nonempty_hom).asEquivalence.symm

end TauCeti
