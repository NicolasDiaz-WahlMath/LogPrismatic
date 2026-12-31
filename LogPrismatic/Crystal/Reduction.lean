/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Adic
public import LogPrismatic.Crystal.Complete
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Vector bundles and their reductions

Let `𝒪` be a functor from `𝒟` to commutative rings with ideals `J X` that are compatible with the maps, and assume that every `𝒪 X` is
complete for `J X`. Then vector bundles over `𝒪` are the same as vector bundles over the functor `(X, n) ↦ 𝒪 X / J X ^ n` on `𝒟 × ℕᵒᵖ`,
that is, compatible systems of vector bundles modulo the powers of `J` (`proofs.md`, 5.8 and 5.9).

## Main definitions

* `IdealOn.IsComplete`: every `𝒪 X` is `J X`-adically complete.
* `OModule.Reductions J F G`: the module `G` over the quotients is the reduction of `F`.
* `OModule.truncate J`: the functor `F ↦ (𝒪 X / J X ^ n ⊗ F X)`.

## Main results

* `OModule.Reductions.existsUnique_hom`: maps between the reductions lift uniquely to maps of the modules.
* `VectorBundle.isEquivalence_truncate`: the equivalence.

## Tau Ceti

Roadmap PrismaticCohomology, Part III, §7.2.
-/

@[expose] public section

open CategoryTheory Opposite

namespace TauCeti

universe u v w

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 : 𝒟 ⥤ CommRingCat.{u}} (J : IdealOn 𝒪)

namespace IdealOn

/-- Every ring `𝒪 X` is complete for the ideal `J X`. -/
class IsComplete : Prop where
  isAdicComplete : ∀ X, IsAdicComplete (J.ideal X) (𝒪.obj X)

attribute [instance] IsComplete.isAdicComplete

/-- For fixed `X` the functor `n ↦ 𝒪 X / J X ^ n` consists of the quotients of `𝒪 X`. -/
def quotients (X : 𝒟) : AdicQuotients (J.ideal X) (Prod.sectR X ℕᵒᵖ ⋙ J.truncate) where
  q := J.quot X
  comp _ := RingHom.ext fun a ↦ congrArg (J.quot X _) (hom_id X a)
  surjective := J.quot_surjective X
  ker := J.ker_quot X

/-- The quotient maps, as a natural map. -/
def toTruncate : CategoryTheory.Prod.fst 𝒟 ℕᵒᵖ ⋙ 𝒪 ⟶ J.truncate where
  app p := CommRingCat.ofHom (J.quot p.1 p.2)
  naturality _ _ f := CommRingCat.hom_ext (J.truncate_map_comp_quot f).symm

end IdealOn

namespace OModule

/-- The module `G` over the functor of quotients is the reduction of `F`. -/
structure Reductions (F : OModule 𝒪) (G : OModule J.truncate) where
  /-- The quotient maps. -/
  ρ : ∀ X n, F.obj X →ₛₗ[J.quot X n] G.obj (X, n)
  map_ρ : ∀ {p p' : 𝒟 × ℕᵒᵖ} (f : p ⟶ p') (x : F.obj p.1), G.map f (ρ p.1 p.2 x) = ρ p'.1 p'.2 (F.map f.1 x)
  isBaseChangeMap : ∀ X n, IsBaseChangeMap (J.quot X n) (ρ X n)

/-- The functor `F ↦ ((X, n) ↦ 𝒪 X / J X ^ n ⊗ F X)`. -/
def truncate : OModule 𝒪 ⥤ OModule J.truncate := restrict (CategoryTheory.Prod.fst 𝒟 ℕᵒᵖ) ⋙ baseChange J.toTruncate

/-- The module `truncate J F` is the reduction of `F`. -/
def reductions (F : OModule 𝒪) : Reductions J F ((truncate J).obj F) where
  ρ X n := toBaseChange J.toTruncate (restrictObj (CategoryTheory.Prod.fst 𝒟 ℕᵒᵖ) F) (X, n)
  map_ρ f x := (toBaseChange_map J.toTruncate (restrictObj (CategoryTheory.Prod.fst 𝒟 ℕᵒᵖ) F) f x).symm
  isBaseChangeMap X n := isBaseChangeMap_toBaseChange J.toTruncate (restrictObj (CategoryTheory.Prod.fst 𝒟 ℕᵒᵖ) F) (X, n)

namespace Reductions

variable {J} {F F' : OModule 𝒪} {G G' : OModule J.truncate}

/-- The reductions of the value at `X`. -/
def value (R : Reductions J F G) (X : 𝒟) : (J.quotients X).Reductions ((restrict (Prod.sectR X ℕᵒᵖ)).obj G) (F.obj X) where
  ρ := R.ρ X
  map_ρ {n m} e x := (R.map_ρ (p := (X, n)) (p' := (X, m)) ⟨𝟙 X, e⟩ x).trans (congrArg _ (F.map_id X x))
  isBaseChangeMap := R.isBaseChangeMap X

/-- **Maps between the reductions lift uniquely.** -/
theorem existsUnique_hom (R : Reductions J F G) (R' : Reductions J F' G') [∀ X, IsAdicComplete (J.ideal X) (F'.obj X)] (g : G ⟶ G') :
    ∃! f : F ⟶ F', ∀ X n x, R'.ρ X n (f.app X x) = g.app (X, n) (R.ρ X n x) := by
  have h1 (X : 𝒟) (x : F.obj X) := (R'.value X).existsUnique (fun n ↦ g.app (X, n) (R.ρ X n x)) fun {n m} e ↦ by
    have h2 := g.naturality (X := (X, n)) (Y := (X, m)) ⟨𝟙 X, e⟩ (R.ρ X n x)
    refine h2.symm.trans (congrArg _ ?_)
    exact (R.value X).map_ρ e x
  choose f hf hu using h1
  have hext {X : 𝒟} {y y' : F'.obj X} (h : ∀ n, R'.ρ X n y = R'.ρ X n y') : y = y' := (R'.value X).ext h
  have hf' (X : 𝒟) (x : F.obj X) (n : ℕᵒᵖ) : R'.ρ X n (f X x) = g.app (X, n) (R.ρ X n x) := hf X x n
  refine ⟨⟨fun X ↦ { toFun := f X, map_add' := fun x y ↦ hext fun n ↦ ?_, map_smul' := fun a x ↦ hext fun n ↦ ?_ },
    fun {X Y} a x ↦ hext fun n ↦ ?_⟩, fun X n x ↦ hf' X x n, fun f' h ↦ hom_ext fun X x ↦ hext fun n ↦ ?_⟩
  · rw [map_add, hf', hf', hf', map_add, map_add]
  · rw [RingHom.id_apply, map_smulₛₗ, hf', hf', map_smulₛₗ, map_smul]
  · refine (hf' Y _ n).trans ?_
    have h2 := R.map_ρ (p := (X, n)) (p' := (Y, n)) ⟨a, 𝟙 n⟩ x
    have h3 := R'.map_ρ (p := (X, n)) (p' := (Y, n)) ⟨a, 𝟙 n⟩ (f X x)
    refine Eq.trans (congrArg _ h2.symm) (Eq.trans ?_ h3)
    rw [g.naturality]
    exact congrArg _ (hf' X x n).symm
  · exact (h X n x).trans (hf' X x n).symm

/-- A map between complete modules with the same reductions is bijective. -/
theorem bijective {A : Type u} [CommRing A] {I : Ideal A} {B : ℕᵒᵖ ⥤ CommRingCat.{u}} {Q : AdicQuotients I B} {G : OModule B}
    {P P' : Type u} [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P'] [IsAdicComplete I P] [IsAdicComplete I P']
    (R : Q.Reductions G P) (R' : Q.Reductions G P') (l : P → P') (h : ∀ n x, R'.ρ n (l x) = R.ρ n x) : Function.Bijective l := by
  refine ⟨fun x y hxy ↦ R.ext fun n ↦ by rw [← h, hxy, h], fun y ↦ ?_⟩
  obtain ⟨x, hx, -⟩ := R.existsUnique (fun n ↦ R'.ρ n y) fun e ↦ R'.map_ρ e y
  exact ⟨x, R'.ext fun n ↦ (h n x).trans (hx n)⟩

end Reductions

section Existence

variable {J}

/-- A module with the values `P X` and maps between them that are determined by the reductions. -/
theorem exists_of_values [J.IsComplete] {G : OModule J.truncate} (hG : G.IsVectorBundle) :
    ∃ F : OModule 𝒪, F.IsVectorBundle ∧ Nonempty (Reductions J F G) := by
  have h0 (X : 𝒟) := (J.quotients X).exists_reductions (hG.restrict (Prod.sectR X ℕᵒᵖ))
  choose P i₁ i₂ R hfin hproj using h0
  have hc (X : 𝒟) : IsAdicComplete (J.ideal X) (P X) := .of_finite_projective _ _
  have hext {X : 𝒟} {y y' : P X} (h : ∀ n, (R X).ρ n y = (R X).ρ n y') : y = y' := (R X).ext h
  have h1 {X Y : 𝒟} (a : X ⟶ Y) (x : P X) := (R Y).existsUnique
    (fun n ↦ G.map (X := (X, n)) (Y := (Y, n)) ⟨a, 𝟙 n⟩ ((R X).ρ n x)) fun {n m} e ↦ by
      refine (G.map_comp (X := (X, n)) (Y := (Y, n)) (Z := (Y, m)) ⟨a, 𝟙 n⟩ ⟨𝟙 Y, e⟩ ((R X).ρ n x)).symm.trans ?_
      refine Eq.trans ?_ (congrArg (G.map (X := (X, m)) (Y := (Y, m)) ⟨a, 𝟙 m⟩) ((R X).map_ρ e x))
      refine Eq.trans ?_ (G.map_comp (X := (X, n)) (Y := (X, m)) (Z := (Y, m)) ⟨𝟙 X, e⟩ ⟨a, 𝟙 m⟩ ((R X).ρ n x))
      exact congrArg (fun k ↦ G.map k ((R X).ρ n x)) (Prod.ext ((Category.comp_id a).trans (Category.id_comp a).symm)
        (Subsingleton.elim _ _))
  choose f hf hu using @h1
  let ρ (X : 𝒟) (n : ℕᵒᵖ) : P X →ₛₗ[J.quot X n] G.obj (X, n) := (R X).ρ n
  let r {X Y : 𝒟} (a : X ⟶ Y) (n : ℕᵒᵖ) : P X →ₛₗ[(J.quot Y n).comp (𝒪.map a).hom] G.obj (Y, n) :=
    { toFun := fun x ↦ G.map (X := (X, n)) (Y := (Y, n)) ⟨a, 𝟙 n⟩ (ρ X n x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun a x ↦ by
        rw [map_smulₛₗ, map_smulₛₗ]
        rfl }
  have hf' {X Y : 𝒟} (a : X ⟶ Y) (x : P X) (n : ℕᵒᵖ) : ρ Y n (f a x) = r a n x := hf a x n
  let F : OModule 𝒪 :=
    { obj := P
      map := fun {X Y} a ↦
        { toFun := f a
          map_add' := fun x y ↦ hext fun n ↦ by
            change ρ Y n _ = ρ Y n _
            rw [map_add, hf', hf', hf', map_add]
          map_smul' := fun b x ↦ hext fun n ↦ by
            change ρ Y n _ = ρ Y n _
            rw [map_smulₛₗ, hf', hf', map_smulₛₗ]
            rfl }
      map_id := fun X x ↦ hext fun n ↦ (hf' _ x n).trans (G.map_id (X, n) _)
      map_comp := fun a b x ↦ hext fun n ↦ (hf' _ x n).trans (Eq.trans
        (G.map_comp (X := (_, n)) (Y := (_, n)) (Z := (_, n)) ⟨a, 𝟙 n⟩ ⟨b, 𝟙 n⟩ _)
        ((hf' b (f a x) n).trans (congrArg (G.map (X := (_, n)) (Y := (_, n)) ⟨b, 𝟙 n⟩) (hf' a x n))).symm) }
  have hF : IsCrystal 𝒪 F := fun {X Y} a ↦ by
    -- the base change of `P X` has the same reductions as `P Y`
    have hr (n : ℕᵒᵖ) : IsBaseChangeMap _ (r a n) := (((R X).isBaseChangeMap n).trans_iff rfl
      (l' := G.map (X := (X, n)) (Y := (Y, n)) ⟨a, 𝟙 n⟩) (l'' := r a n) fun _ ↦ rfl).mpr (hG.isCrystal _)
    let R' : (J.quotients Y).Reductions ((restrict (Prod.sectR Y ℕᵒᵖ)).obj G) (Pullback (𝒪.map a).hom (P X)) :=
      { ρ := fun n ↦ Pullback.liftₛₗ (r a n)
        map_ρ := fun {n m} e x ↦ by
          induction x using Pullback.induction with
          | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
          | smul_mk b x =>
            rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, ← RingHom.comp_apply, (J.quotients Y).comp]
            refine congrArg (_ • ·) ((congrArg _ (Pullback.liftₛₗ_mk (r a n) x)).trans
              (Eq.trans ?_ (Pullback.liftₛₗ_mk (r a m) x).symm))
            exact ((congrArg _ (hf' a x n)).symm.trans ((R Y).map_ρ e (f a x))).trans (hf' a x m)
        isBaseChangeMap := fun n ↦ (isBaseChangeMap_mk.trans_iff rfl (l' := Pullback.liftₛₗ (r a n)) (l'' := r a n) fun x ↦
          (Pullback.liftₛₗ_mk _ x).symm).mp (hr n) }
    have hc' : IsAdicComplete (J.ideal Y) (Pullback (𝒪.map a).hom (P X)) := .of_finite_projective _ _
    refine Reductions.bijective R' (R Y) _ fun n x ↦ ?_
    induction x using Pullback.induction with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | smul_mk b x =>
      rw [map_smul, map_smulₛₗ, map_smulₛₗ, Pullback.lift_mk]
      refine congrArg (_ • ·) ((hf' a x n).trans ?_)
      exact (Pullback.liftₛₗ_mk (r a n) x).symm
  refine ⟨F, ⟨hF, hfin, hproj⟩, ⟨⟨fun X n ↦ (R X).ρ n, fun {p p'} g x ↦ ?_, fun X n ↦ (R X).isBaseChangeMap n⟩⟩⟩
  refine Eq.trans ?_ ((R p'.1).map_ρ g.2 (f g.1 x))
  refine Eq.trans ?_ (congrArg _ (hf' g.1 x p.2)).symm
  refine Eq.trans ?_ (G.map_comp (X := p) (Y := (p'.1, p.2)) (Z := p') ⟨g.1, 𝟙 _⟩ ⟨𝟙 _, g.2⟩ _)
  exact congrArg (fun k ↦ G.map k ((R p.1).ρ p.2 x)) (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)

end Existence

/-- The module `G` is isomorphic to `truncate J F` if it is the reduction of `F`. -/
theorem Reductions.nonempty_iso {J : IdealOn 𝒪} {F : OModule 𝒪} {G : OModule J.truncate} (R : Reductions J F G) :
    Nonempty ((truncate J).obj F ≅ G) := by
  let l (p : 𝒟 × ℕᵒᵖ) : ((truncate J).obj F).obj p →ₗ[J.truncate.obj p] G.obj p := Pullback.lift (R.ρ p.1 p.2)
  refine ⟨isoOfBijective (M := (truncate J).obj F) ⟨l, fun {p p'} a x ↦ ?_⟩ fun p ↦ R.isBaseChangeMap p.1 p.2⟩
  have key : (l p').comp (((truncate J).obj F).map a) = (G.map a).comp (l p) :=
    Pullback.semilinear_ext (A := 𝒪.obj p.1) (B := J.truncate.obj p) (f := J.quot p.1 p.2) (M := F.obj p.1) fun m ↦ ?_
  · exact DFunLike.congr_fun key x
  change l p' (((truncate J).obj F).map a ((reductions J F).ρ p.1 p.2 m)) = G.map a (l p (Pullback.mk _ _ m))
  rw [(reductions J F).map_ρ]
  exact (Pullback.lift_mk _ _).trans ((R.map_ρ a m).symm.trans (congrArg (G.map a) (Pullback.lift_mk (R.ρ p.1 p.2) m).symm))

end OModule

namespace VectorBundle

/-- The functor from vector bundles to compatible systems of vector bundles modulo the powers of `J`. -/
def truncate : VectorBundle 𝒪 ⥤ VectorBundle J.truncate :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ OModule.truncate J) fun F ↦
    (F.property.restrict (CategoryTheory.Prod.fst 𝒟 ℕᵒᵖ)).baseChange J.toTruncate

instance isAdicComplete_obj [J.IsComplete] (F : VectorBundle 𝒪) (X : 𝒟) : IsAdicComplete (J.ideal X) (F.obj.obj X) :=
  .of_finite_projective _ _

/-- **Vector bundles over complete rings are the compatible systems of vector bundles modulo the powers of the ideals**
(`proofs.md`, 5.8 and 5.9). -/
theorem isEquivalence_truncate [J.IsComplete] : (truncate J).IsEquivalence where
  faithful := ⟨fun {F F' f g} h ↦ ObjectProperty.hom_ext _ (((OModule.reductions J F.obj).existsUnique_hom
    (OModule.reductions J F'.obj) ((truncate J).map g).hom).unique
      (fun X n x ↦ h ▸ (OModule.baseChangeApp_toBaseChange J.toTruncate ((OModule.restrict (CategoryTheory.Prod.fst 𝒟 ℕᵒᵖ)).map f.hom) (X, n) x).symm)
      fun X n x ↦ (OModule.baseChangeApp_toBaseChange J.toTruncate ((OModule.restrict (CategoryTheory.Prod.fst 𝒟 ℕᵒᵖ)).map g.hom) (X, n) x).symm)⟩
  full := ⟨fun {F F'} g ↦ by
    obtain ⟨f, hf, -⟩ := (OModule.reductions J F.obj).existsUnique_hom (OModule.reductions J F'.obj) g.hom
    refine ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ (OModule.baseChange_hom_ext J.toTruncate fun p x ↦ ?_)⟩
    exact (OModule.baseChangeApp_toBaseChange J.toTruncate ((OModule.restrict (CategoryTheory.Prod.fst 𝒟 ℕᵒᵖ)).map f) p x).trans (hf p.1 p.2 x)⟩
  essSurj := ⟨fun G ↦ by
    obtain ⟨F, hF, ⟨R⟩⟩ := OModule.exists_of_values G.property
    obtain ⟨e⟩ := R.nonempty_iso
    exact ⟨⟨F, hF⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

end VectorBundle

end TauCeti
