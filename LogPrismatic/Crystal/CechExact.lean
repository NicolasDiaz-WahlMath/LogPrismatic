/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Crystal.Extension
public import LogPrismatic.Crystal.VectorBundle
public import LogPrismatic.Sites.NerveLimit
public import LogPrismatic.Sites.NerveBaseChange
import LogPrismatic.Pullback.Flat

/-!
# The Čech complex of a crystal is exact

Let `f : X ⟶ Y` be a cover and `M` a crystal of modules. We show that `0 → M X → M (Y ^ (0)) → M (Y ^ (1)) → …` is exact (`proofs.md`, 10.4 (a)).
After base change along `X ⟶ Y` it is the sequence of the cover `Y ⟶ Y ⊔_X Y`, which has a retraction, so that the sequence is split. As the
base change is faithfully flat, the original sequence is exact.

## Main definitions

* `OModule.toAb`: the functor to abelian groups.
* `PushoutNerve.linearD`, `PushoutNerve.linearBase`: the maps of the sequence, as linear maps over `𝒪 X`.

## Main results

* `IsBaseChangeMap.exact_iff`, `IsBaseChangeMap.exact`: base change and exactness.
* `OModule.IsCrystal.isResolution`: **exactness for crystals**.
* `OModule.Reductions.isResolution`, `OModule.IsVectorBundle.isResolution`: the same for complete modules whose reductions form a crystal, such as
  vector bundles (`proofs.md`, 10.4 (b) and (c)).

## Tau Ceti

Roadmap PrismaticCohomology, §1.1. Tau Ceti has the exactness of the Amitsur complex of a faithfully flat algebra
(`RingTheory/Flat/Amitsur/Complex.lean`). It can replace the proof here, if the values of a crystal on `Y ^ (n)` are identified with tensor products.
-/

@[expose] public section

universe u v w

open CategoryTheory

namespace TauCeti

section LinearAlgebra

variable {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* B} {L M N : Type*} [AddCommGroup L] [Module A L] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] {L' M' N' : Type*} [AddCommGroup L'] [Module B L'] [AddCommGroup M'] [Module B M'] [AddCommGroup N'] [Module B N']
  {a : L →ₗ[A] M} {b : M →ₗ[A] N} {a' : L' →ₗ[B] M'} {b' : M' →ₗ[B] N'} {l : L →ₛₗ[φ] L'} {m : M →ₛₗ[φ] M'} {n : N →ₛₗ[φ] N'}

private theorem IsBaseChangeMap.map_eq (hl : IsBaseChangeMap φ l) (hm : IsBaseChangeMap φ m) (ha : ∀ x, m (a x) = a' (l x)) (x : Pullback φ L) :
    hm.equiv (Pullback.map φ a x) = a' (hl.equiv x) := by
  refine LinearMap.congr_fun (f := hm.equiv.toLinearMap ∘ₗ Pullback.map φ a) (g := a' ∘ₗ hl.equiv.toLinearMap) (Pullback.hom_ext fun x ↦ ?_) x
  change hm.equiv (Pullback.map φ a (Pullback.mk φ L x)) = a' (hl.equiv (Pullback.mk φ L x))
  rw [Pullback.map_mk, hm.equiv_mk, hl.equiv_mk, ha]

private theorem IsBaseChangeMap.exact_map_iff (hl : IsBaseChangeMap φ l) (hm : IsBaseChangeMap φ m) (hn : IsBaseChangeMap φ n)
    (ha : ∀ x, m (a x) = a' (l x)) (hb : ∀ x, n (b x) = b' (m x)) :
    Function.Exact (Pullback.map φ a) (Pullback.map φ b) ↔ Function.Exact a' b' :=
  (Function.Exact.iff_of_ladder_linearEquiv (e₁ := hl.equiv) (e₂ := hm.equiv) (e₃ := hn.equiv)
    (LinearMap.ext fun x ↦ (hl.map_eq hm ha x).symm) (LinearMap.ext fun x ↦ (hm.map_eq hn hb x).symm)).symm

/-- Flat base change preserves exactness. -/
theorem IsBaseChangeMap.exact (hφ : φ.Flat) (hl : IsBaseChangeMap φ l) (hm : IsBaseChangeMap φ m) (hn : IsBaseChangeMap φ n)
    (ha : ∀ x, m (a x) = a' (l x)) (hb : ∀ x, n (b x) = b' (m x)) (h : Function.Exact a b) : Function.Exact a' b' := by
  have : Module.Flat A (Along φ) := hφ
  exact (hl.exact_map_iff hm hn ha hb).mp (Pullback.map_exact φ h)

/-- Exactness can be checked after a faithfully flat base change. -/
theorem IsBaseChangeMap.exact_iff (hφ : φ.FaithfullyFlat) (hl : IsBaseChangeMap φ l) (hm : IsBaseChangeMap φ m) (hn : IsBaseChangeMap φ n)
    (ha : ∀ x, m (a x) = a' (l x)) (hb : ∀ x, n (b x) = b' (m x)) : Function.Exact a b ↔ Function.Exact a' b' := by
  have : Module.FaithfullyFlat A (Along φ) := hφ
  exact (Pullback.map_exact_iff φ).symm.trans (hl.exact_map_iff hm hn ha hb)

end LinearAlgebra

variable {𝒟 : Type w} [Category.{v} 𝒟] {𝒪 : 𝒟 ⥤ CommRingCat.{u}}

/-- The underlying functor to abelian groups. -/
def OModule.toAb (M : OModule 𝒪) : 𝒟 ⥤ AddCommGrpCat.{u} where
  obj X := .of (M.obj X)
  map a := AddCommGrpCat.ofHom (M.map a).toAddMonoidHom
  map_id X := by ext x; exact M.map_id _ x
  map_comp a b := by ext x; exact M.map_comp _ _ x

namespace PushoutNerve

variable {X Y : 𝒟} {f : X ⟶ Y} (T : PushoutNerve f) (M : OModule 𝒪)

/-- The term in degree `n`, as a module over `𝒪 X`. -/
abbrev Term (n : ℕ) : Type u := Restrict (𝒪.map (T.base n)).hom (M.obj (T.obj n))

/-- The differential, as a linear map. -/
noncomputable def linearD (n : ℕ) : T.Term M n →ₗ[𝒪.obj X] T.Term M (n + 1) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Restrict.map (f := RingHom.id _) (i := (𝒪.map (CechNerve.δ T i)).hom)
    ((hom_comp _ _).trans (by rw [T.base_δ]; rfl)) (M.map (CechNerve.δ T i))

theorem linearD_apply {n : ℕ} (x : M.obj (T.obj n)) : T.linearD M n x = CechNerve.d T M.toAb n x := by
  refine Eq.trans ?_ (CechNerve.d_apply T M.toAb _).symm
  exact (congrArg (fun l : T.Term M n →ₗ[𝒪.obj X] T.Term M (n + 1) ↦ l (x : T.Term M n)) (linearD.eq_def T M n)).trans (LinearMap.sum_apply _ _ _)

/-- The augmentation, as a linear map. -/
noncomputable def linearBase : M.obj X →ₗ[𝒪.obj X] T.Term M 0 where
  toFun x := M.map (T.base 0) x
  map_add' := map_add _
  map_smul' a x := map_smulₛₗ (M.map (T.base 0)) a x

/-- The sequence, in terms of linear maps. -/
theorem isResolution_iff : T.IsResolution M.toAb ↔ Function.Exact (0 : M.obj X →ₗ[𝒪.obj X] M.obj X) (T.linearBase M) ∧
    Function.Exact (T.linearBase M) (T.linearD M 0) ∧ ∀ n, Function.Exact (T.linearD M n) (T.linearD M (n + 1)) := by
  constructor
  · intro h
    refine ⟨fun x ↦ ⟨fun hx ↦ ⟨0, (h.injective x hx).symm⟩, ?_⟩, fun y ↦ ⟨fun hy ↦ h.exact_zero y ((T.linearD_apply M y).symm.trans hy), ?_⟩,
      fun n y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
    · rintro ⟨x, rfl⟩
      exact map_zero (T.linearBase M)
    · rintro ⟨x, rfl⟩
      exact (T.linearD_apply M _).trans (T.d_base M.toAb x)
    · obtain ⟨x, hx⟩ := h.exact_succ n y ((T.linearD_apply M y).symm.trans hy)
      exact ⟨x, (T.linearD_apply M x).trans hx⟩
    · rintro ⟨x, rfl⟩
      exact ((T.linearD_apply M _).trans (congrArg (CechNerve.d T M.toAb (n + 1)) (T.linearD_apply M x))).trans (CechNerve.d_d T M.toAb x)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx ↦ let ⟨_, h⟩ := (h1 x).mp hx; h.symm, fun y hy ↦ (h2 y).mp ((T.linearD_apply M y).trans hy), fun n y hy ↦ ?_⟩
    obtain ⟨x, hx⟩ := (h3 n y).mp ((T.linearD_apply M y).trans hy)
    exact ⟨x, (T.linearD_apply M x).symm.trans hx⟩

section BaseChange

variable {X' Y' : 𝒟} {f' : X' ⟶ Y'} {T' : PushoutNerve f'} {𝒪' : 𝒟 ⥤ CommRingCat.{u}} {M' : OModule 𝒪'} {φ : 𝒪.obj X →+* 𝒪'.obj X'}
  (l : M.obj X →ₛₗ[φ] M'.obj X') (hl : IsBaseChangeMap φ l) (m : ∀ n, T.Term M n →ₛₗ[φ] T'.Term M' n)
  (hm : ∀ n, IsBaseChangeMap φ (m n)) (h0 : ∀ x, m 0 (T.linearBase M x) = T'.linearBase M' (l x))
  (hd : ∀ n x, m (n + 1) (T.linearD M n x) = T'.linearD M' n (m n x))

include hl hm h0 hd

theorem IsResolution.baseChange (hφ : φ.Flat) (h : T.IsResolution M.toAb) : T'.IsResolution M'.toAb := by
  rw [isResolution_iff] at h ⊢
  have h1 (x : M.obj X) : l ((0 : M.obj X →ₗ[𝒪.obj X] M.obj X) x) = (0 : M'.obj X' →ₗ[𝒪'.obj X'] M'.obj X') (l x) := map_zero l
  exact ⟨hl.exact hφ hl (hm 0) h1 h0 h.1, hl.exact hφ (hm 0) (hm 1) h0 (hd 0) h.2.1,
    fun n ↦ (hm n).exact hφ (hm (n + 1)) (hm (n + 2)) (hd n) (hd (n + 1)) (h.2.2 n)⟩

theorem IsResolution.of_baseChange (hφ : φ.FaithfullyFlat) (h : T'.IsResolution M'.toAb) : T.IsResolution M.toAb := by
  rw [isResolution_iff] at h ⊢
  have h1 (x : M.obj X) : l ((0 : M.obj X →ₗ[𝒪.obj X] M.obj X) x) = (0 : M'.obj X' →ₗ[𝒪'.obj X'] M'.obj X') (l x) := map_zero l
  exact ⟨(hl.exact_iff hφ hl (hm 0) h1 h0).mpr h.1, (hl.exact_iff hφ (hm 0) (hm 1) h0 (hd 0)).mpr h.2.1,
    fun n ↦ ((hm n).exact_iff hφ (hm (n + 1)) (hm (n + 2)) (hd n) (hd (n + 1))).mpr (h.2.2 n)⟩

end BaseChange

end PushoutNerve

/-- **The Čech complex of a crystal is exact** (`proofs.md`, 10.4 (a)). -/
theorem OModule.IsCrystal.isResolution {K : MorphismProperty 𝒟} (HK : IsCoverClass 𝒪 K) {M : OModule 𝒪} (hM : IsCrystal 𝒪 M) {X Y : 𝒟}
    {f : X ⟶ Y} (hf : K f) (T : PushoutNerve f) (hT : ∀ n, K (T.base n)) : T.IsResolution M.toAb := by
  obtain ⟨B, t, i, sq, -, -⟩ := HK.exists_isPushout f f hf
  obtain ⟨T', h, sq', hQ, hδ⟩ := T.exists_baseChange (Q := fun n B h i ↦ IsPushout (𝒪.map (T.base n)) (𝒪.map f) (𝒪.map h) (𝒪.map i)) f sq
    fun n ↦ by
      obtain ⟨B, h, i, sq', -, H⟩ := HK.exists_isPushout (T.base n) f (hT n)
      exact ⟨B, h, i, sq', H⟩
  have h1 : T'.IsResolution M.toAb := T'.isResolution_of_split M.toAb (s := sq.desc (𝟙 Y) (𝟙 Y) rfl) (sq.inr_desc _ _ _)
  have hw (n : ℕ) : (𝒪.map (h n)).hom.comp (𝒪.map (T.base n)).hom = (𝒪.map (T'.base n)).hom.comp (𝒪.map f).hom := hom_comp_eq (sq' n).w
  refine PushoutNerve.IsResolution.of_baseChange T M (M.map f) (hM f) (fun n ↦ Restrict.map (hw n) (M.map (h n)))
    (fun n ↦ IsBaseChangeMap.of_isPushout (hQ n).flip (hw n) (hM (h n))) (fun x ↦ ?_) (fun n x ↦ ?_) (HK.faithfullyFlat f hf) h1
  · exact (M.map_comp _ _ x).symm.trans ((congrArg (fun a ↦ M.map a x) (sq' 0).w).trans (M.map_comp _ _ x))
  · exact (congrArg (M.map (h (n + 1))) (T.linearD_apply M x)).trans ((CechNerve.map_d T M.toAb hδ x).trans (T'.linearD_apply M _).symm)

/-- Every cover has a Čech nerve of covers. -/
theorem IsAdicCoverClass.exists_pushoutNerve {J : IdealOn 𝒪} {K : MorphismProperty 𝒟} [K.IsStableUnderComposition] (HK : IsAdicCoverClass J K)
    {X Y : 𝒟} {f : X ⟶ Y} (hf : K f) : ∃ T : PushoutNerve f, ∀ n, K (T.base n) :=
  PushoutNerve.exists_of_isPushout (fun f g hf ↦ let ⟨B, h, i, sq, hi, _⟩ := HK.exists_isPushout f g hf; ⟨B, h, i, sq, hi⟩) hf

/-- **The Čech complex of a complete module is exact**, if its reductions form a crystal (`proofs.md`, 10.4 (b) and (c)). -/
theorem OModule.Reductions.isResolution {J : IdealOn 𝒪} {K : MorphismProperty 𝒟} (HK : IsAdicCoverClass J K) {F : OModule 𝒪}
    {G : OModule J.truncate} (R : Reductions J F G) (hG : IsCrystal J.truncate G) [∀ X, IsAdicComplete (J.ideal X) (F.obj X)] {X Y : 𝒟}
    {f : X ⟶ Y} (hf : K f) (T : PushoutNerve f) (hT : ∀ n, K (T.base n)) : T.IsResolution F.toAb := by
  let G' (n : ℕ) : OModule (J.level n) := (OModule.restrict (Prod.sectL 𝒟 (Opposite.op n))).obj G
  let φ (n : ℕ) : F.toAb ⟶ (G' n).toAb :=
    { app := fun Z ↦ AddCommGrpCat.ofHom (R.ρ Z (Opposite.op n)).toAddMonoidHom
      naturality := fun Z Z' a ↦ by
        ext x
        exact (R.map_ρ (p := (Z, Opposite.op n)) (p' := (Z', Opposite.op n)) ⟨a, 𝟙 _⟩ x).symm }
  have hρ {n m : ℕ} (h : m ≤ n) (Z : 𝒟) (x : F.obj Z) := (R.value Z).map_ρ (n := Opposite.op n) (m := Opposite.op m) (homOfLE h).op x
  refine .of_limit φ (fun n Z ↦ ?_) (fun n Z x hx ↦ ?_) (fun Z x hx ↦ ?_) (fun Z x hx ↦ ?_)
    fun n ↦ (hG.restrict (Prod.sectL 𝒟 (Opposite.op n))).isResolution (HK.level n) hf T hT
  · exact ((isBaseChangeMap_iff_of_surjective (J.quot_surjective Z _)).mp (R.isBaseChangeMap Z (Opposite.op n))).1
  · exact (hρ n.le_succ Z x).symm.trans ((congrArg _ hx).trans (map_zero _))
  · exact (R.value Z).ext fun n ↦ (hx n.unop).trans (map_zero _).symm
  · have h1 (m k : ℕ) : R.ρ Z (Opposite.op m) (x (m + k)) = R.ρ Z (Opposite.op m) (x m) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        refine Eq.trans ?_ ih
        exact (hρ (Nat.le_add_right m k) Z _).symm.trans ((congrArg _ (hx (m + k))).trans (hρ (Nat.le_add_right m k) Z _))
    obtain ⟨y, hy, -⟩ := (R.value Z).existsUnique (fun n ↦ R.ρ Z n (x n.unop)) fun {n m} e ↦ by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (leOfHom e.unop)
      refine ((R.value Z).map_ρ e _).trans ?_
      change R.ρ Z m (x n.unop) = R.ρ Z m (x m.unop)
      rw [hk]
      exact h1 m.unop k
    exact ⟨y, fun n ↦ hy (Opposite.op n)⟩

/-- **The Čech complex of a crystal in vector bundles is exact** (`proofs.md`, 10.4 (b)). -/
theorem OModule.IsVectorBundle.isResolution {J : IdealOn 𝒪} [J.IsComplete] {K : MorphismProperty 𝒟} (HK : IsAdicCoverClass J K) {F : OModule 𝒪}
    (hF : F.IsVectorBundle) {X Y : 𝒟} {f : X ⟶ Y} (hf : K f) (T : PushoutNerve f) (hT : ∀ n, K (T.base n)) : T.IsResolution F.toAb :=
  have (X : 𝒟) : IsAdicComplete (J.ideal X) (F.obj X) := VectorBundle.isAdicComplete_obj J ⟨F, hF⟩ X
  (reductions J F).isResolution HK ((hF.isCrystal.restrict _).baseChange J.toTruncate) hf T hT

end TauCeti
