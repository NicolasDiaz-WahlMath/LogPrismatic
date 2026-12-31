/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.DeltaRing.Log.Lift
public import LogPrismatic.Log.GroupBasis

/-!
# The group of values of `δ_log`

Let `A` be a `δ`-ring with `p` in its Jacobson radical. The formula for `δ_log` of a product says that `δ_log` is a homomorphism to `A`
with the operation `c ∗ c' = c + c' + p c c'`, which is a group. So a `δ_log`-structure on a monoid whose group completion is free is
determined by its values on a basis, and it can be changed to `0` by units with prescribed `δ`. This is part of `proofs.md`, 7.5(b).

## Main definitions

* `TauCeti.StarGroup A hp`: the group `(A, ∗)`.
* `TauCeti.DeltaLogStructure.toStar`: the homomorphism `δ_log`.

## Tau Ceti

Roadmap PrismaticCohomologyPartIV, §8.1.
-/

@[expose] public section

namespace TauCeti

open DeltaRing

variable {p : ℕ} {A B M : Type*} [CommRing A] [CommRing B] [CommMonoid M]

/-- The ring `A` with the operation `c ∗ c' = c + c' + p c c'`. -/
structure StarGroup (A : Type*) [CommRing A] (hp : (p : A) ∈ Ring.jacobson A) where
  /-- The element of `A`. -/
  val : A

namespace StarGroup

variable {hp : (p : A) ∈ Ring.jacobson A}

@[ext] theorem ext {x y : StarGroup A hp} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

include hp in
theorem isUnit_one_add (c : A) : IsUnit (1 + p * c) :=
  Ideal.isUnit_of_sub_one_mem_jacobson _ (by rw [add_sub_cancel_left]; exact Ideal.mul_mem_right _ _ hp)

instance : One (StarGroup A hp) := ⟨⟨0⟩⟩
instance : Mul (StarGroup A hp) := ⟨fun x y ↦ ⟨x.val + y.val + p * x.val * y.val⟩⟩
noncomputable instance : Inv (StarGroup A hp) := ⟨fun x ↦ ⟨-(x.val * ↑(isUnit_one_add (hp := hp) x.val).unit⁻¹)⟩⟩

@[simp] theorem val_one : (1 : StarGroup A hp).val = 0 := rfl
@[simp] theorem val_mul (x y : StarGroup A hp) : (x * y).val = x.val + y.val + p * x.val * y.val := rfl

noncomputable instance : CommGroup (StarGroup A hp) := fast_instance%
  { mul_assoc x y z := ext (by simp only [val_mul]; ring)
    one_mul x := ext (by simp)
    mul_one x := ext (by simp)
    mul_comm x y := ext (by simp only [val_mul]; ring)
    inv_mul_cancel x := ext (by
      have h := (isUnit_one_add (hp := hp) x.val).mul_val_inv
      change -(x.val * _) + x.val + p * -(x.val * _) * x.val = 0
      linear_combination (-x.val) * h) }

/-- The homomorphism of groups given by a map of rings. -/
def map (f : A →+* B) {hp' : (p : B) ∈ Ring.jacobson B} : StarGroup A hp →* StarGroup B hp' where
  toFun x := ⟨f x.val⟩
  map_one' := ext (map_zero f)
  map_mul' x y := ext (by simp)

@[simp] theorem val_map (f : A →+* B) {hp' : (p : B) ∈ Ring.jacobson B} (x : StarGroup A hp) :
    (map f x : StarGroup B hp').val = f x.val := rfl

end StarGroup

variable [DeltaRing p A] {α : M →* A}

/-- `δ_log` as a homomorphism to the group `(A, ∗)`. -/
def DeltaLogStructure.toStar (D : DeltaLogStructure p α) (hp : (p : A) ∈ Ring.jacobson A) : M →* StarGroup A hp where
  toFun m := ⟨D.deltaLog m⟩
  map_one' := StarGroup.ext D.deltaLog_one
  map_mul' m m' := StarGroup.ext (D.deltaLog_mul m m')

@[simp] theorem DeltaLogStructure.val_toStar (D : DeltaLogStructure p α) (hp : (p : A) ∈ Ring.jacobson A) (m : M) :
    (D.toStar hp m).val = D.deltaLog m := rfl

end TauCeti
