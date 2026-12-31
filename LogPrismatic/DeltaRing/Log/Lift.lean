/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Log.LogRing
public import TauCeti.RingTheory.DeltaRing.Log.Basic

/-!
# `δ_log`-structures as lifts

For a `δ`-ring `A` let `R(A)` be the set of pairs `(a, d)` with `a ^ p * d = δ a`, with the product
`(a, d) (a', d') = (a a', d + d' + p d d')`. A `δ_log`-structure on a prelog ring `α : M →* A` is the same as a
homomorphism `M →* R(A)` over `A`, and `R(A)` is itself a log ring. This is `proofs.md`, 1.5.

## Main definitions

* `TauCeti.LogPair p A`: the monoid `R(A)`, with `TauCeti.LogPair.proj`, the first coordinate.
* `TauCeti.DeltaLogStructure.equivLift`: `δ_log`-structures are lifts to `R(A)`.
* `TauCeti.LogPair.map`: functoriality in the `δ`-ring.

## Main results

* `TauCeti.LogPair.isLogRing_proj`: `R(A)` is a log ring.

## Tau Ceti

Roadmap PrismaticCohomologyPartIV, §8.3 (the right adjoint of the functor from `δ_log`-rings to `δ`-rings). It is a variant of
`TauCeti.DeltaLogStructure.equivWittLog`.
-/

@[expose] public section

namespace TauCeti

open DeltaRing

/-- The pairs `(a, d)` with `a ^ p * d = δ a`. -/
@[ext]
structure LogPair (p : ℕ) (A : Type*) [CommRing A] [DeltaRing p A] where
  /-- The element of the ring. -/
  fst : A
  /-- The value of `δ_log`. -/
  snd : A
  pow_mul_snd : fst ^ p * snd = delta p fst

variable {p : ℕ} {A B M N : Type*} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B] [CommMonoid M]
  [CommMonoid N] {α : M →* A} {β : N →* B}

namespace LogPair

instance : One (LogPair p A) := ⟨⟨1, 0, by simp⟩⟩

instance : Mul (LogPair p A) := ⟨fun x y ↦ ⟨x.fst * y.fst, x.snd + y.snd + p * x.snd * y.snd, by
  rw [delta_mul, ← x.pow_mul_snd, ← y.pow_mul_snd]
  ring⟩⟩

@[simp] theorem fst_one : (1 : LogPair p A).fst = 1 := rfl
@[simp] theorem snd_one : (1 : LogPair p A).snd = 0 := rfl
@[simp] theorem fst_mul (x y : LogPair p A) : (x * y).fst = x.fst * y.fst := rfl
@[simp] theorem snd_mul (x y : LogPair p A) : (x * y).snd = x.snd + y.snd + p * x.snd * y.snd := rfl

instance : CommMonoid (LogPair p A) where
  mul_assoc x y z := LogPair.ext (by simp [mul_assoc]) (by simp only [snd_mul]; ring)
  one_mul x := LogPair.ext (by simp) (by simp)
  mul_one x := LogPair.ext (by simp) (by simp)
  mul_comm x y := LogPair.ext (by simp [mul_comm]) (by simp only [snd_mul]; ring)

variable (p A) in
/-- The first coordinate, which is the structure map of the prelog ring `R(A)`. -/
def proj : LogPair p A →* A where
  toFun := fst
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem proj_apply (x : LogPair p A) : proj p A x = x.fst := rfl

/-- The second coordinate is a `δ_log`-structure. -/
def deltaLogStructure : DeltaLogStructure p (proj p A) where
  deltaLog := snd
  deltaLog_one := rfl
  pow_mul_deltaLog := pow_mul_snd
  deltaLog_mul _ _ := rfl

@[simp] theorem deltaLog_deltaLogStructure (x : LogPair p A) : deltaLogStructure.deltaLog x = x.snd := rfl

/-- **`R(A)` is a log ring**: over a unit `δ_log` is determined by the structure map. -/
theorem isLogRing_proj : IsLogRing (proj p A) := by
  refine isLogRing_iff_existsUnique.mpr fun u ↦
    ⟨⟨u, (DeltaLogStructure.units p A).deltaLog u, (DeltaLogStructure.units p A).pow_mul_deltaLog u⟩, rfl, fun x hx ↦ ?_⟩
  change x.fst = u at hx
  refine LogPair.ext hx ((u.isUnit.pow p).mul_left_cancel ?_)
  exact (hx ▸ x.pow_mul_snd).trans ((DeltaLogStructure.units p A).pow_mul_deltaLog u).symm

/-- The map `R(A) → R(B)` given by a map of `δ`-rings. -/
def map (f : A →+* B) (hf : ∀ x, f (delta p x) = delta p (f x)) : LogPair p A →* LogPair p B where
  toFun x := ⟨f x.fst, f x.snd, by rw [← map_pow, ← map_mul, x.pow_mul_snd, hf]⟩
  map_one' := LogPair.ext (map_one f) (map_zero f)
  map_mul' x y := LogPair.ext (map_mul f _ _) (by simp)

@[simp] theorem fst_map (f : A →+* B) (hf : ∀ x, f (delta p x) = delta p (f x)) (x : LogPair p A) :
    (map f hf x).fst = f x.fst := rfl
@[simp] theorem snd_map (f : A →+* B) (hf : ∀ x, f (delta p x) = delta p (f x)) (x : LogPair p A) :
    (map f hf x).snd = f x.snd := rfl

theorem proj_comp_map (f : A →+* B) (hf : ∀ x, f (delta p x) = delta p (f x)) :
    (proj p B).comp (map f hf) = (f : A →* B).comp (proj p A) := rfl

end LogPair

namespace DeltaLogStructure

/-- The homomorphism `M →* R(A)` of a `δ_log`-structure, `m ↦ (α m, δ_log m)`. -/
def toLogPair (D : DeltaLogStructure p α) : M →* LogPair p A where
  toFun m := ⟨α m, D.deltaLog m, D.pow_mul_deltaLog m⟩
  map_one' := LogPair.ext (map_one α) D.deltaLog_one
  map_mul' x y := LogPair.ext (map_mul α x y) (D.deltaLog_mul x y)

@[simp] theorem fst_toLogPair (D : DeltaLogStructure p α) (m : M) : (D.toLogPair m).fst = α m := rfl
@[simp] theorem snd_toLogPair (D : DeltaLogStructure p α) (m : M) : (D.toLogPair m).snd = D.deltaLog m := rfl
theorem proj_comp_toLogPair (D : DeltaLogStructure p α) : (LogPair.proj p A).comp D.toLogPair = α := rfl

/-- The `δ_log`-structure of a homomorphism `M →* R(A)` over `A`. -/
def ofLogPair (g : M →* LogPair p A) (hg : (LogPair.proj p A).comp g = α) : DeltaLogStructure p α where
  deltaLog m := (g m).snd
  deltaLog_one := by simp
  pow_mul_deltaLog m := by
    have h : (g m).fst = α m := DFunLike.congr_fun hg m
    rw [← h, (g m).pow_mul_snd]
  deltaLog_mul _ _ := by simp

@[simp] theorem deltaLog_ofLogPair (g : M →* LogPair p A) (hg) (m : M) :
    (ofLogPair (α := α) g hg).deltaLog m = (g m).snd := rfl

/-- **`δ_log`-structures on `α` are the lifts of `α` to `R(A)`** (`proofs.md`, 1.5 (b)). -/
def equivLift : DeltaLogStructure p α ≃ {g : M →* LogPair p A // (LogPair.proj p A).comp g = α} where
  toFun D := ⟨D.toLogPair, D.proj_comp_toLogPair⟩
  invFun g := ofLogPair g.1 g.2
  left_inv _ := rfl
  right_inv g := Subtype.ext (MonoidHom.ext fun m ↦ LogPair.ext (DFunLike.congr_fun g.2 m).symm rfl)

theorem toLogPair_injective : Function.Injective (toLogPair (p := p) (α := α)) :=
  fun _ _ h ↦ equivLift.injective (Subtype.ext h)

/-- A map of prelog rings is compatible with `δ_log` if and only if the homomorphisms to `R(A)` and `R(B)` are
(`proofs.md`, 1.5 (d)). -/
theorem toLogPair_comp_iff (D : DeltaLogStructure p α) (E : DeltaLogStructure p β) (f : A →+* B)
    (hf : ∀ x, f (delta p x) = delta p (f x)) (h : M →* N) (w : β.comp h = (f : A →* B).comp α) :
    E.toLogPair.comp h = (LogPair.map f hf).comp D.toLogPair ↔ ∀ m, E.deltaLog (h m) = f (D.deltaLog m) :=
  ⟨fun H m ↦ congrArg LogPair.snd (DFunLike.congr_fun H m),
    fun H ↦ MonoidHom.ext fun m ↦ LogPair.ext (DFunLike.congr_fun w m) (H m)⟩

end DeltaLogStructure

end TauCeti
