/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Pullback.BaseChange

/-!
# Base change along edges

Let `a₀, a₁ : A → A₁` and `δ : A₁ → A₂`, with composites `c₀ = δ a₀` and `c₁ = δ a₁`. A linear map
`g : a₀^* M → a₁^* N` has a base change `δ^* g : c₀^* M → c₁^* N`. No flatness of `δ` is needed, since `δ^* g` is
described on the elements `1 ⊗ m`.

## Main definitions

* `Pullback.trans`: the map `a^* M → c^* M` for `c = δ a`.
* `Pullback.res`: the base change `δ^* g`.

## Main results

* `Pullback.res_res`, `Pullback.res_comp`, `Pullback.res_id`: functoriality.
* `Pullback.lift_res`: if `g` corresponds to the identity of a module over `A₁`, then `δ^* g` corresponds to the identity.

## Tau Ceti

If descent data become available in Mathlib or Tau Ceti for modules over a cosimplicial ring, they replace
this file.
-/

@[expose] public section

namespace TauCeti

namespace Pullback

section Basic

variable {A A₁ A₂ : Type*} [CommRing A] [CommRing A₁] [CommRing A₂] {a a₀ a₁ : A →+* A₁}
  {δ : A₁ →+* A₂} {c c₀ c₁ : A →+* A₂} {M M' N N' : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup M'] [Module A M'] [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']

variable (M) in
/-- The map `a^* M → c^* M`, for `c = δ a`. -/
def trans (hc : δ.comp a = c) : Pullback a M →ₛₗ[δ] Pullback c M :=
  (compEquiv M a δ ≪≫ₗ congrHom M hc).toLinearMap.comp (mk δ _)

@[simp]
theorem trans_mk (hc : δ.comp a = c) (m : M) : trans M hc (mk a M m) = mk c M m := by
  simp [trans]

theorem trans_map (hc : δ.comp a = c) (l : M →ₗ[A] N) (x : Pullback a M) :
    trans N hc (map a l x) = map c l (trans M hc x) := by
  induction x using Pullback.induction with
  | smul_mk r m => simp only [_root_.map_smul, LinearMap.map_smulₛₗ, map_mk, trans_mk]
  | add x y hx hy => simp only [_root_.map_add, hx, hy]

/-- The base change along `δ` of a linear map `a₀^* M → a₁^* N`. -/
def res (h₀ : δ.comp a₀ = c₀) (h₁ : δ.comp a₁ = c₁) (g : Pullback a₀ M →ₗ[A₁] Pullback a₁ N) :
    Pullback c₀ M →ₗ[A₂] Pullback c₁ N := lift
  { toFun := fun m ↦ trans N h₁ (g (mk a₀ M m))
    map_add' := fun x y ↦ by simp only [_root_.map_add]
    map_smul' := fun r x ↦ by
      rw [mk_smul, _root_.map_smul, LinearMap.map_smulₛₗ]
      exact congrArg (· • _) (RingHom.congr_fun h₀ r) }

@[simp]
theorem res_mk (h₀ : δ.comp a₀ = c₀) (h₁ : δ.comp a₁ = c₁) (g : Pullback a₀ M →ₗ[A₁] Pullback a₁ N)
    (m : M) : res h₀ h₁ g (mk c₀ M m) = trans N h₁ (g (mk a₀ M m)) := lift_mk _ _

theorem res_trans (h₀ : δ.comp a₀ = c₀) (h₁ : δ.comp a₁ = c₁)
    (g : Pullback a₀ M →ₗ[A₁] Pullback a₁ N) (x : Pullback a₀ M) :
    res h₀ h₁ g (trans M h₀ x) = trans N h₁ (g x) := by
  induction x using Pullback.induction with
  | smul_mk r m => simp only [_root_.map_smul, LinearMap.map_smulₛₗ, trans_mk, res_mk]
  | add x y hx hy => simp only [_root_.map_add, hx, hy]

theorem res_naturality (h₀ : δ.comp a₀ = c₀) (h₁ : δ.comp a₁ = c₁) (f : M →ₗ[A] M')
    (g : Pullback a₀ M' →ₗ[A₁] Pullback a₁ N) (f' : N →ₗ[A] N') :
    res h₀ h₁ ((map a₁ f' ∘ₗ g) ∘ₗ map a₀ f) = (map c₁ f' ∘ₗ res h₀ h₁ g) ∘ₗ map c₀ f := by
  refine hom_ext fun m ↦ ?_
  simp only [res_mk, LinearMap.comp_apply, map_mk, trans_map]

end Basic

section Functoriality

variable {A A₁ A₂ A₃ : Type*} [CommRing A] [CommRing A₁] [CommRing A₂] [CommRing A₃] {a a₀ a₁ a₂ : A →+* A₁}
  {δ : A₁ →+* A₂} {δ' : A₂ →+* A₃} {δ'' : A₁ →+* A₃} {c c₀ c₁ c₂ : A →+* A₂} {d d₀ d₁ : A →+* A₃} {M N P : Type*}
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

theorem trans_trans (hc : δ.comp a = c) (hd : δ'.comp c = d) (h : δ'.comp δ = δ'') (hd' : δ''.comp a = d)
    (x : Pullback a M) : trans M hd (trans M hc x) = trans M hd' x := by
  subst h
  induction x using Pullback.induction with
  | smul_mk r m => simp only [LinearMap.map_smulₛₗ, trans_mk, RingHom.comp_apply]
  | add x y hx hy => simp only [_root_.map_add, hx, hy]

theorem res_res (h₀ : δ.comp a₀ = c₀) (h₁ : δ.comp a₁ = c₁) (h₀' : δ'.comp c₀ = d₀) (h₁' : δ'.comp c₁ = d₁)
    (h : δ'.comp δ = δ'') (k₀ : δ''.comp a₀ = d₀) (k₁ : δ''.comp a₁ = d₁)
    (g : Pullback a₀ M →ₗ[A₁] Pullback a₁ N) : res h₀' h₁' (res h₀ h₁ g) = res k₀ k₁ g := by
  ext m
  rw [res_mk, res_mk, res_mk, trans_trans h₁ h₁' h k₁]

theorem res_comp (h₀ : δ.comp a₀ = c₀) (h₁ : δ.comp a₁ = c₁) (h₂ : δ.comp a₂ = c₂)
    (g : Pullback a₀ M →ₗ[A₁] Pullback a₁ N) (g' : Pullback a₁ N →ₗ[A₁] Pullback a₂ P) :
    res h₀ h₂ (g' ∘ₗ g) = res h₁ h₂ g' ∘ₗ res h₀ h₁ g := by
  ext m
  rw [res_mk, LinearMap.comp_apply, LinearMap.comp_apply, res_mk, res_trans]

theorem res_id (h₀ : δ.comp a₀ = c₀) : res h₀ h₀ (LinearMap.id : Pullback a₀ M →ₗ[A₁] _) = LinearMap.id := by
  ext m
  rw [res_mk, LinearMap.id_apply, trans_mk, LinearMap.id_apply]

theorem trans_congr {δ δ' : A₁ →+* A₂} (h : δ = δ') (hc : δ.comp a = c) (hc' : δ'.comp a = c) (x : Pullback a M) :
    trans M hc x = trans M hc' x := by subst h; rfl

theorem trans_of_eq_id {δ : A₁ →+* A₁} (hδ : δ = RingHom.id A₁) (hc : δ.comp a = a) (x : Pullback a M) :
    trans M hc x = x := by
  subst hδ
  induction x using Pullback.induction with
  | smul_mk r m => rw [LinearMap.map_smulₛₗ, trans_mk]; rfl
  | add x y hx hy => rw [_root_.map_add, hx, hy]

theorem res_of_eq_id {δ : A₁ →+* A₁} (hδ : δ = RingHom.id A₁) (h₀ : δ.comp a₀ = a₀) (h₁ : δ.comp a₁ = a₁)
    (g : Pullback a₀ M →ₗ[A₁] Pullback a₁ N) : res h₀ h₁ g = g := by
  ext m
  rw [res_mk, trans_of_eq_id hδ]

variable {Q Q' : Type*} [AddCommGroup Q] [Module A₁ Q] [AddCommGroup Q'] [Module A₂ Q']

/-- The linearization of a composite with a map over `δ`. -/
theorem lift_trans (hc : δ.comp a = c) {l : M →ₛₗ[a] Q} {l' : M →ₛₗ[c] Q'} {n : Q →ₛₗ[δ] Q'}
    (h : ∀ m, n (l m) = l' m) (x : Pullback a M) : lift l' (trans M hc x) = n (lift l x) := by
  induction x using Pullback.induction with
  | smul_mk r m => simp only [LinearMap.map_smulₛₗ, trans_mk, lift_mk, h, RingHom.id_apply]
  | add x y hx hy => simp only [_root_.map_add, hx, hy]

/-- If `g` corresponds to the identity of `Q`, then its base change corresponds to the identity of `Q'`. -/
theorem lift_res (h₀ : δ.comp a₀ = c₀) (h₁ : δ.comp a₁ = c₁) {g : Pullback a₀ M →ₗ[A₁] Pullback a₁ N}
    {l₀ : M →ₛₗ[a₀] Q} {l₁ : N →ₛₗ[a₁] Q} {l₀' : M →ₛₗ[c₀] Q'} {l₁' : N →ₛₗ[c₁] Q'} {n : Q →ₛₗ[δ] Q'}
    (e₀ : ∀ m, n (l₀ m) = l₀' m) (e₁ : ∀ m, n (l₁ m) = l₁' m) (h : ∀ x, lift l₁ (g x) = lift l₀ x)
    (x : Pullback c₀ M) : lift l₁' (res h₀ h₁ g x) = lift l₀' x := by
  refine LinearMap.congr_fun (f := lift l₁' ∘ₗ res h₀ h₁ g) (Pullback.hom_ext fun m ↦ ?_) x
  rw [LinearMap.comp_apply, res_mk, lift_trans h₁ e₁, h, lift_mk, lift_mk, e₀]

theorem isBaseChangeMap_trans (hc : δ.comp a = c) : IsBaseChangeMap δ (trans M hc) :=
  (isBaseChangeMap_mk.trans_iff hc fun m ↦ (trans_mk hc m).symm).mp isBaseChangeMap_mk

end Functoriality

end Pullback

end TauCeti
