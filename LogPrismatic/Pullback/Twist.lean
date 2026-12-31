/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Pullback.Edge

/-!
# Change of the base ring for maps between base changes

Let `a₀, a₁ : A → A₁` be ring maps, and `a₀', a₁' : A' → A₁'` two more, with maps `f : A → A'` and `b : A₁ → A₁'` such that `b aᵢ = aᵢ' f`.
A linear map `g : a₀^* M → a₁^* N` has a base change `a₀'^* (f^* M) → a₁'^* (f^* N)`. This gives the change of coefficients for descent
data.

## Main definitions

* `Pullback.twist`: the base change of `g`.

## Main results

* `Pullback.twist_id`, `Pullback.twist_comp`, `Pullback.twist_naturality`, `Pullback.res_twist`: functoriality.

## Tau Ceti

General commutative algebra, used for the Frobenius twist in roadmap PrismaticCohomology, Part III, §7.5.
-/

@[expose] public section

namespace TauCeti

namespace Pullback

variable {A A₁ A₂ A' A₁' A₂' : Type*} [CommRing A] [CommRing A₁] [CommRing A₂] [CommRing A'] [CommRing A₁'] [CommRing A₂']
  {a a₀ a₁ a₂ : A →+* A₁} {f : A →+* A'} {b : A₁ →+* A₁'} {a' a₀' a₁' a₂' : A' →+* A₁'} {δ : A₁ →+* A₂} {δ' : A₁' →+* A₂'} {b₂ : A₂ →+* A₂'}
  {c c₀ c₁ : A →+* A₂} {c' c₀' c₁' : A' →+* A₂'} {M M' N N' P : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P] [AddCommGroup M'] [Module A M'] [AddCommGroup N'] [Module A N']

/-- The base change of a linear map `a₀^* M → a₁^* N`. -/
def twist (h₀ : b.comp a₀ = a₀'.comp f) (h₁ : b.comp a₁ = a₁'.comp f) (g : Pullback a₀ M →ₗ[A₁] Pullback a₁ N) :
    Pullback a₀' (Pullback f M) →ₗ[A₁'] Pullback a₁' (Pullback f N) :=
  (compEquiv N f a₁').symm.toLinearMap ∘ₗ res h₀ h₁ g ∘ₗ (compEquiv M f a₀').toLinearMap

theorem twist_mk_mk (h₀ : b.comp a₀ = a₀'.comp f) (h₁ : b.comp a₁ = a₁'.comp f) (g : Pullback a₀ M →ₗ[A₁] Pullback a₁ N) (m : M) :
    twist h₀ h₁ g (mk a₀' _ (mk f M m)) = (compEquiv N f a₁').symm (trans N h₁ (g (mk a₀ M m))) := by
  simp [twist]

/-- Linear maps out of a double base change agree if they agree on the elements `1 ⊗ (1 ⊗ m)`. -/
theorem hom_ext₂ {Q : Type*} [AddCommGroup Q] [Module A₁' Q] {l l' : Pullback a' (Pullback f M) →ₗ[A₁'] Q}
    (h : ∀ m, l (mk a' _ (mk f M m)) = l' (mk a' _ (mk f M m))) : l = l' :=
  hom_ext fun x ↦ DFunLike.congr_fun (semilinear_ext (f := f) (l := l.comp (mk a' (Pullback f M))) (l' := l'.comp (mk a' (Pullback f M))) h) x

theorem twist_id (h₀ : b.comp a₀ = a₀'.comp f) : twist h₀ h₀ (LinearMap.id : Pullback a₀ M →ₗ[A₁] _) = LinearMap.id := by
  rw [twist, res_id, LinearMap.id_comp]
  ext x
  simp

theorem twist_comp (h₀ : b.comp a₀ = a₀'.comp f) (h₁ : b.comp a₁ = a₁'.comp f) (h₂ : b.comp a₂ = a₂'.comp f)
    (g : Pullback a₀ M →ₗ[A₁] Pullback a₁ N) (g' : Pullback a₁ N →ₗ[A₁] Pullback a₂ P) :
    twist h₀ h₂ (g' ∘ₗ g) = twist h₁ h₂ g' ∘ₗ twist h₀ h₁ g := by
  rw [twist, res_comp h₀ h₁ h₂]
  ext x
  simp [twist]

theorem compEquiv_symm_map (l : M →ₗ[A] N) (x : Pullback (a'.comp f) M) :
    (compEquiv N f a').symm (map _ l x) = map a' (map f l) ((compEquiv M f a').symm x) := by
  induction x using Pullback.induction with
  | smul_mk r m => simp only [_root_.map_smul, map_mk, compEquiv_symm_mk]
  | add x y hx hy => simp only [_root_.map_add, hx, hy]

theorem twist_naturality (h₀ : b.comp a₀ = a₀'.comp f) (h₁ : b.comp a₁ = a₁'.comp f) {g : Pullback a₀ M →ₗ[A₁] Pullback a₁ N}
    {g' : Pullback a₀ M' →ₗ[A₁] Pullback a₁ N'} {l : M →ₗ[A] M'} {l' : N →ₗ[A] N'} (h : g' ∘ₗ map a₀ l = map a₁ l' ∘ₗ g) :
    twist h₀ h₁ g' ∘ₗ map a₀' (map f l) = map a₁' (map f l') ∘ₗ twist h₀ h₁ g := hom_ext₂ fun m ↦ by
  have h2 := LinearMap.congr_fun h (mk a₀ M m)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_mk] at h2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_mk, map_mk, twist_mk_mk, twist_mk_mk, h2, trans_map, compEquiv_symm_map]

theorem trans_compEquiv_symm (hc : δ'.comp a' = c') (x : Pullback (a'.comp f) N) : trans (Pullback f N) hc ((compEquiv N f a').symm x) =
    (compEquiv N f c').symm (trans N (δ := δ') (c := c'.comp f) (by rw [← RingHom.comp_assoc, hc]) x) := by
  induction x using Pullback.induction with
  | smul_mk r m => simp only [_root_.map_smul, LinearMap.map_smulₛₗ, trans_mk, compEquiv_symm_mk]
  | add x y hx hy => simp only [_root_.map_add, hx, hy]

/-- The change of the base ring commutes with the base change along edges. -/
theorem res_twist (h₀ : b.comp a₀ = a₀'.comp f) (h₁ : b.comp a₁ = a₁'.comp f) (k₀ : δ.comp a₀ = c₀) (k₁ : δ.comp a₁ = c₁)
    (k₀' : δ'.comp a₀' = c₀') (k₁' : δ'.comp a₁' = c₁') (h₀' : b₂.comp c₀ = c₀'.comp f) (h₁' : b₂.comp c₁ = c₁'.comp f)
    (hb : b₂.comp δ = δ'.comp b) (g : Pullback a₀ M →ₗ[A₁] Pullback a₁ N) :
    res k₀' k₁' (twist h₀ h₁ g) = twist h₀' h₁' (res k₀ k₁ g) := hom_ext₂ fun m ↦ by
  have e : (b₂.comp δ).comp a₁ = c₁'.comp f := by rw [RingHom.comp_assoc, k₁, h₁']
  rw [res_mk, twist_mk_mk, twist_mk_mk, trans_compEquiv_symm, res_mk, trans_trans k₁ h₁' rfl e, trans_trans h₁ _ hb.symm e]

end Pullback

end TauCeti
