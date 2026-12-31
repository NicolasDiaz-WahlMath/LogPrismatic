/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Pullback of modules along a ring map

For a ring map `f : A →+* B` and an `A`-module `M`, `Pullback f M` is the `B`-module `B ⊗[A] M`,
where `A` acts on `B` through `f`. The map `f` is an explicit argument and no instance
`Algebra A B` is involved, so `f` may be an endomorphism of `A`: for a Frobenius lift `φ` this is
the module `φ^* M`.

The construction is a tensor product over a copy `Along f` of `B`. Outside this folder only the
interface below should be used.

## Main definitions

* `Pullback.mk f M : M →ₛₗ[f] Pullback f M`: the universal semilinear map, `m ↦ 1 ⊗ m`.
* `Pullback.lift`: semilinear maps `M →ₛₗ[f] N` are the same as linear maps `Pullback f M →ₗ[B] N`.
* `Pullback.map`: functoriality.
* `Pullback.compEquiv`, `Pullback.idEquiv`, `Pullback.congrHom`: compatibility with composition.

## Tau Ceti

Mathlib's `ModuleCat.extendScalars` is the same functor (`pullbackFunctorIso` in `Crystal/Initial.lean`), for modules in one universe.
-/

@[expose] public section

open TensorProduct

namespace TauCeti

universe u v w

/-- A copy of `B`, regarded as an `A`-algebra through `f : A →+* B`. -/
@[nolint unusedArguments]
def Along {A : Type u} {B : Type v} [CommRing A] [CommRing B] (_f : A →+* B) : Type v := B

namespace Along

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)

instance : CommRing (Along f) := inferInstanceAs (CommRing B)

instance : Algebra A (Along f) := f.toAlgebra

/-- The identity `B → Along f`. -/
def of : B ≃+* Along f := RingEquiv.refl B

theorem algebraMap_apply (a : A) : algebraMap A (Along f) a = of f (f a) := rfl

theorem smul_def (a : A) (b : Along f) : a • b = of f (f a) * b := rfl

end Along

/-- The pullback `B ⊗_{f, A} M` of an `A`-module `M` along a ring map `f : A →+* B`. -/
def Pullback {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (M : Type w) [AddCommGroup M] [Module A M] : Type (max v w) :=
  Along f ⊗[A] M

namespace Pullback

section Basic

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
variable (M : Type*) [AddCommGroup M] [Module A M]

instance : AddCommGroup (Pullback f M) := inferInstanceAs (AddCommGroup (Along f ⊗[A] M))

instance : Module B (Pullback f M) := inferInstanceAs (Module (Along f) (Along f ⊗[A] M))

/-- The universal semilinear map `m ↦ 1 ⊗ m`. -/
def mk : M →ₛₗ[f] Pullback f M where
  toFun m := (1 : Along f) ⊗ₜ[A] m
  map_add' := tmul_add _
  map_smul' a m := by
    change (1 : Along f) ⊗ₜ[A] (a • m) = Along.of f (f a) • ((1 : Along f) ⊗ₜ[A] m)
    rw [← smul_tmul, smul_tmul', Along.smul_def]
    rfl

variable {M}

theorem smul_mk_eq_tmul (b : B) (m : M) : b • mk f M m = Along.of f b ⊗ₜ[A] m := by
  change Along.of f b • ((1 : Along f) ⊗ₜ[A] m) = _
  rw [smul_tmul', smul_eq_mul, mul_one]

theorem mk_smul (a : A) (m : M) : mk f M (a • m) = f a • mk f M m := map_smulₛₗ _ _ _

variable {f}

@[elab_as_elim]
theorem induction {p : Pullback f M → Prop} (x : Pullback f M)
    (smul_mk : ∀ (b : B) (m : M), p (b • mk f M m))
    (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  TensorProduct.inductionOn x (fun b m ↦ smul_mk_eq_tmul f b m ▸ smul_mk b m) add

variable (f M) in
theorem span_range_mk : Submodule.span B (Set.range (mk f M)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  induction x using induction with
  | smul_mk b m => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

/-- If `f` is surjective, every element of the pullback is of the form `1 ⊗ m`. -/
theorem mk_surjective (hf : Function.Surjective f) : Function.Surjective (mk f M) := by
  intro x
  induction x using induction with
  | smul_mk b m =>
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a • m, mk_smul f a m⟩
  | add x y hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := hy
    exact ⟨m + n, map_add _ _ _⟩

variable {N : Type*} [AddCommGroup N] [Module B N]

/-- Two linear maps on a pullback agree if they agree on the elements `mk f M m`. -/
@[ext]
theorem hom_ext {l l' : Pullback f M →ₗ[B] N} (h : ∀ m, l (mk f M m) = l' (mk f M m)) :
    l = l' := by
  ext x
  induction x using induction with
  | smul_mk b m => simp [h]
  | add x y hx hy => simp [hx, hy]

/-- The linear map `Pullback f M → N` attached to a semilinear map `M → N`. -/
def lift (l : M →ₛₗ[f] N) : Pullback f M →ₗ[B] N :=
  letI : Module (Along f) N := inferInstanceAs (Module B N)
  letI : Module A N := Module.compHom N f
  haveI : IsScalarTower A (Along f) N := ⟨fun a b n ↦ mul_smul (f a) (b : B) n⟩
  (AlgebraTensorModule.lift
    (((LinearMap.lsmul (Along f) (M →ₗ[A] N)).flip
      ({ toFun := l, map_add' := l.map_add, map_smul' := l.map_smulₛₗ } : M →ₗ[A] N))) :
    Along f ⊗[A] M →ₗ[Along f] N)

@[simp]
theorem lift_mk (l : M →ₛₗ[f] N) (m : M) : lift l (mk f M m) = l m :=
  one_smul B (l m)

/-- Semilinear maps out of `M` are linear maps out of its pullback. -/
def liftEquiv : (M →ₛₗ[f] N) ≃+ (Pullback f M →ₗ[B] N) where
  toFun := lift
  invFun l := l.comp (mk f M)
  left_inv l := by ext m; simp
  right_inv l := by ext m; simp
  map_add' l l' := by ext m; simp

@[simp] theorem liftEquiv_apply (l : M →ₛₗ[f] N) : liftEquiv l = lift l := rfl

@[simp]
theorem liftEquiv_symm_apply (l : Pullback f M →ₗ[B] N) (m : M) :
    liftEquiv.symm l m = l (mk f M m) := rfl

theorem range_lift (l : M →ₛₗ[f] N) : (lift l).range = Submodule.span B (Set.range l) := by
  rw [LinearMap.range_eq_map, ← span_range_mk f M, Submodule.map_span, ← Set.range_comp]
  congr 2
  ext m
  simp

end Basic

section Map

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
variable {M N P : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P]

/-- Functoriality of the pullback: `b ⊗ m ↦ b ⊗ l m`. -/
def map (l : M →ₗ[A] N) : Pullback f M →ₗ[B] Pullback f N := lift ((mk f N).comp l)

@[simp]
theorem map_mk (l : M →ₗ[A] N) (m : M) : map f l (mk f M m) = mk f N (l m) := by simp [map]

@[simp] theorem map_id : map f (LinearMap.id : M →ₗ[A] M) = LinearMap.id := by ext; simp

theorem map_comp (l' : N →ₗ[A] P) (l : M →ₗ[A] N) : map f (l' ∘ₗ l) = map f l' ∘ₗ map f l := by
  ext; simp

theorem map_map (l' : N →ₗ[A] P) (l : M →ₗ[A] N) (x : Pullback f M) :
    map f l' (map f l x) = map f (l' ∘ₗ l) x := by rw [map_comp]; rfl

@[simp] theorem map_zero : map f (0 : M →ₗ[A] N) = 0 := by ext; simp

theorem map_add (l l' : M →ₗ[A] N) : map f (l + l') = map f l + map f l' := by ext; simp

theorem map_sub (l l' : M →ₗ[A] N) : map f (l - l') = map f l - map f l' := by ext; simp

theorem map_smul (a : A) (l : M →ₗ[A] N) : map f (a • l) = f a • map f l := by
  ext; simp

theorem map_smul_id (a : A) : map f (a • (LinearMap.id : M →ₗ[A] M)) = f a • LinearMap.id := by
  rw [map_smul, map_id]

/-- The pullback of a linear equivalence. -/
def congr (e : M ≃ₗ[A] N) : Pullback f M ≃ₗ[B] Pullback f N :=
  LinearEquiv.ofLinearMap (map f e.toLinearMap) (map f e.symm.toLinearMap)
    (by ext; simp) (by ext; simp)

@[simp] theorem congr_mk (e : M ≃ₗ[A] N) (m : M) : congr f e (mk f M m) = mk f N (e m) := by
  simp [congr]

@[simp]
theorem congr_symm_mk (e : M ≃ₗ[A] N) (n : N) : (congr f e).symm (mk f N n) = mk f M (e.symm n) := by
  simp [congr]

theorem coe_congr (e : M ≃ₗ[A] N) : (congr f e : Pullback f M →ₗ[B] Pullback f N) = map f e := rfl

/-- `map` is Mathlib's `lTensor`; used to import results, not part of the interface. -/
theorem coe_map_eq_lTensor (l : M →ₗ[A] N) :
    (map f l : Pullback f M → Pullback f N) = LinearMap.lTensor (Along f) l := by
  ext x
  induction x using induction with
  | smul_mk b m =>
    rw [LinearMap.map_smul, map_mk, smul_mk_eq_tmul, smul_mk_eq_tmul]
    rfl
  | add x y hx hy =>
    rw [LinearMap.map_add, hx, hy]
    exact (LinearMap.map_add (LinearMap.lTensor (Along f) l) x y).symm

end Map

section Comp

variable {A : Type*} {B : Type*} {C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable (M : Type*) [AddCommGroup M] [Module A M]

/-- Pullback along equal ring maps. -/
def congrHom {f g : A →+* B} (h : f = g) : Pullback f M ≃ₗ[B] Pullback g M :=
  h ▸ LinearEquiv.refl B _

@[simp]
theorem congrHom_mk {f g : A →+* B} (h : f = g) (m : M) :
    congrHom M h (mk f M m) = mk g M m := by
  subst h; rfl

@[simp]
theorem congrHom_symm_mk {f g : A →+* B} (h : f = g) (m : M) :
    (congrHom M h).symm (mk g M m) = mk f M m := by
  subst h; rfl

section

variable {M} {f : A →+* B} {g : B →+* C} {P : Type*} [AddCommGroup P] [Module C P]

/-- The `g`-semilinear map out of `Pullback f M` attached to a `g ∘ f`-semilinear map. -/
def liftₛₗ (l : M →ₛₗ[g.comp f] P) : Pullback f M →ₛₗ[g] P :=
  letI : Module B P := Module.compHom P g
  let l' : Pullback f M →ₗ[B] P :=
    lift { toFun := l, map_add' := l.map_add, map_smul' := l.map_smulₛₗ }
  { toFun := l', map_add' := l'.map_add, map_smul' := l'.map_smul }

@[simp]
theorem liftₛₗ_mk (l : M →ₛₗ[g.comp f] P) (m : M) : liftₛₗ l (mk f M m) = l m := by
  let : Module B P := Module.compHom P g
  exact lift_mk (f := f) (N := P) { toFun := l, map_add' := l.map_add, map_smul' := l.map_smulₛₗ } m

/-- Two semilinear maps on a pullback agree if they agree on the elements `mk f M m`. -/
theorem semilinear_ext {l l' : Pullback f M →ₛₗ[g] P} (h : ∀ m, l (mk f M m) = l' (mk f M m)) :
    l = l' := by
  ext x
  induction x using induction with
  | smul_mk b m => simp [h]
  | add x y hx hy => simp [hx, hy]

end

/-- `g^* f^* M = (g f)^* M`. -/
def compEquiv (f : A →+* B) (g : B →+* C) :
    Pullback g (Pullback f M) ≃ₗ[C] Pullback (g.comp f) M :=
  LinearEquiv.ofLinearMap (lift (liftₛₗ (mk (g.comp f) M)))
    (lift
      { toFun := fun m ↦ mk g _ (mk f M m)
        map_add' := by simp
        map_smul' := by simp })
    (by ext; simp)
    (by
      refine hom_ext fun x ↦ ?_
      induction x using induction with
      | smul_mk b m => simp
      | add x y hx hy => simp only [_root_.map_add, hx, hy])

@[simp]
theorem compEquiv_mk_mk (f : A →+* B) (g : B →+* C) (m : M) :
    compEquiv M f g (mk g _ (mk f M m)) = mk (g.comp f) M m := by
  simp [compEquiv]

@[simp]
theorem compEquiv_symm_mk (f : A →+* B) (g : B →+* C) (m : M) :
    (compEquiv M f g).symm (mk (g.comp f) M m) = mk g _ (mk f M m) := by
  simp [compEquiv]

/-- `id^* M = M`. -/
def idEquiv : Pullback (RingHom.id A) M ≃ₗ[A] M :=
  LinearEquiv.ofLinearMap (lift LinearMap.id) (mk (RingHom.id A) M) (by ext; simp) (by ext; simp)

@[simp] theorem idEquiv_mk (m : M) : idEquiv M (mk (RingHom.id A) M m) = m := by simp [idEquiv]

@[simp] theorem idEquiv_symm_apply (m : M) : (idEquiv M).symm m = mk (RingHom.id A) M m := rfl

/-- The pullback of `A` itself is `B`. -/
def selfEquiv (f : A →+* B) : Pullback f A ≃ₗ[B] B :=
  LinearEquiv.ofLinearMap (lift f.toSemilinearMap) (LinearMap.toSpanSingleton B _ (mk f A 1))
    (by ext; simp) (by ext a; simp [← mk_smul])

@[simp] theorem selfEquiv_mk (f : A →+* B) (a : A) : selfEquiv f (mk f A a) = f a := by
  simp [selfEquiv]

theorem selfEquiv_symm_apply (f : A →+* B) (b : B) : (selfEquiv f).symm b = b • mk f A 1 := by
  simp [selfEquiv]

/-- For a commutative square of ring maps `g ∘ f = g' ∘ f'`, the isomorphism
`g^* f^* M = g'^* f'^* M`. -/
def squareEquiv {B' : Type*} [CommRing B'] {f : A →+* B} {g : B →+* C} {f' : A →+* B'}
    {g' : B' →+* C} (h : g.comp f = g'.comp f') :
    Pullback g (Pullback f M) ≃ₗ[C] Pullback g' (Pullback f' M) :=
  compEquiv M f g ≪≫ₗ congrHom M h ≪≫ₗ (compEquiv M f' g').symm

@[simp]
theorem squareEquiv_mk_mk {B' : Type*} [CommRing B'] {f : A →+* B} {g : B →+* C} {f' : A →+* B'}
    {g' : B' →+* C} (h : g.comp f = g'.comp f') (m : M) :
    squareEquiv M h (mk g _ (mk f M m)) = mk g' _ (mk f' M m) := by
  simp [squareEquiv]

@[simp]
theorem squareEquiv_symm_mk_mk {B' : Type*} [CommRing B'] {f : A →+* B} {g : B →+* C}
    {f' : A →+* B'} {g' : B' →+* C} (h : g.comp f = g'.comp f') (m : M) :
    (squareEquiv M h).symm (mk g' _ (mk f' M m)) = mk g _ (mk f M m) := by
  simp [squareEquiv]

end Comp

end Pullback

end TauCeti
