/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Etale.CompleteRing
public import Mathlib.CategoryTheory.Yoneda

/-!
# Functors on complete rings

A `p`-adic formal scheme `X` gives the functor `T ↦ Hom(Spf T, X)` from `p`-complete rings to sets. The log prismatic site of `X` and descent of
crystals only need this functor (`proofs.md`, 11.1). So we work with arbitrary functors.

## Main definitions

* `CompleteRing.IsEtaleCovering f`: finite étale coverings `T ⟶ S j`, in terms of rings.
* `FormalFunctor p`: functors from `p`-complete rings to sets.
* `FormalFunctor.spf R`: the functor of `Spf R`, and `FormalFunctor.ofPoint t : spf T ⟶ X` for `t ∈ X T`.
* `FormalFunctor.fiberProd u v`: fibre products.
* `FormalFunctor.IsAdditive X`: finite products of rings give products of sets.
* `FormalFunctor.IsEtaleLocallySurjective u`: every point of `X` comes, étale locally, from a point of one of the `X' i`.
* `FormalFunctor.IsDisjointUnion u`: `X` is the disjoint union of the `X' i`.
* `FormalFunctor.IsAffineEtaleCover v`: the points `v i : Spf (R i) → X` are an étale cover of `X` with affine pullbacks.

## Tau Ceti

None of the roadmaps contains functors on complete rings. For a `p`-adic formal scheme ([PrismaticCohomology], §1.0) the functor is the functor of
points, see `LogPrismatic.FormalScheme.Points`.
-/

@[expose] public section

universe u w

open CategoryTheory Opposite

namespace TauCeti

variable {p : ℕ}

namespace CompleteRing

variable {T : CompleteRing.{u} p} {ι : Type*} {S : ι → CompleteRing.{u} p}

/-- **Étale coverings**: étale maps `T ⟶ S j` such that the `Spec (S j / p)` cover `Spec (T / p)`. This is expressed by ideals. -/
def IsEtaleCovering (f : ∀ j, T ⟶ S j) : Prop :=
  (∀ j, isEtale p (f j)) ∧ ∀ J : Ideal ((reductionRing p).obj T), (∀ j, J.map ((reductionRing p).map (f j)).hom = ⊤) → J = ⊤

theorem isEtaleCovering_id (T : CompleteRing.{u} p) : IsEtaleCovering fun _ : Unit ↦ 𝟙 T :=
  ⟨fun _ ↦ isEtale_of_isIso _, fun J h ↦ by
    have h1 := h ()
    rwa [(reductionRing p).map_id, CommRingCat.hom_id, Ideal.map_id] at h1⟩

end CompleteRing

/-- **Functors from `p`-complete rings to sets.** An element of `X.obj T` stands for a map `Spf T → X`. -/
abbrev FormalFunctor (p : ℕ) : Type (u + 1) := CompleteRing.{u} p ⥤ Type u

namespace FormalFunctor

variable {X X' X'' : FormalFunctor.{u} p}

/-- The functor of `Spf R`, `T ↦ Hom(R, T)`. -/
abbrev spf (R : CompleteRing.{u} p) : FormalFunctor.{u} p := coyoneda.obj (op R)

/-- **Yoneda**: the map `Spf T → X` given by an element of `X T`. -/
def ofPoint {T : CompleteRing.{u} p} (t : X.obj T) : spf T ⟶ X where
  app S := TypeCat.ofHom fun f : T ⟶ S ↦ X.map f t
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun f ↦ X.map_comp_apply f g t

theorem ofPoint_id {T : CompleteRing.{u} p} (t : X.obj T) : (ofPoint t).app T (𝟙 T) = t := X.map_id_apply _ _

/-! ### Fibre products -/

/-- The fibre product `X' ×_X X''`. -/
def fiberProd (u : X' ⟶ X) (v : X'' ⟶ X) : FormalFunctor.{u} p where
  obj T := {z : X'.obj T × X''.obj T // u.app T z.1 = v.app T z.2}
  map f := TypeCat.ofHom fun z ↦ ⟨(X'.map f z.1.1, X''.map f z.1.2),
    (NatTrans.naturality_apply u f z.1.1).trans ((congrArg (X.map f) z.2).trans (NatTrans.naturality_apply v f z.1.2).symm)⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Prod.ext (X'.map_id_apply _ _) (X''.map_id_apply _ _))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Prod.ext (X'.map_comp_apply f g _) (X''.map_comp_apply f g _))

/-- The first projection. -/
def fiberFst (u : X' ⟶ X) (v : X'' ⟶ X) : fiberProd u v ⟶ X' where
  app _ := TypeCat.ofHom fun z ↦ z.1.1

/-- The second projection. -/
def fiberSnd (u : X' ⟶ X) (v : X'' ⟶ X) : fiberProd u v ⟶ X'' where
  app _ := TypeCat.ofHom fun z ↦ z.1.2

theorem fiber_condition (u : X' ⟶ X) (v : X'' ⟶ X) : fiberFst u v ≫ u = fiberSnd u v ≫ v := by
  ext T z
  exact z.2

/-! ### Additive functors -/

/-- **Additive functors** (`proofs.md`, 11.1 (a)): `X` sends finite products of rings to products of sets. The product is given by maps
`f i : T ⟶ S i` such that the ring map `T → ∏ S i` is bijective. -/
class IsAdditive (X : FormalFunctor.{u} p) : Prop where
  bijective {ι : Type} [Finite ι] {T : CompleteRing.{u} p} {S : ι → CompleteRing.{u} p} (f : ∀ i, T ⟶ S i)
    (_ : Function.Bijective fun (x : T.ring) i ↦ ((CompleteRing.toRing p).map (f i)).hom x) :
      Function.Bijective fun (t : X.obj T) i ↦ X.map (f i) t

/-- `Spf R` is additive. -/
instance (R : CompleteRing.{u} p) : IsAdditive (spf R) where
  bijective {ι _ T S} f hf := by
    refine ⟨fun a b h ↦ CommRingCat.hom_ext (RingHom.ext fun x ↦ hf.1 (funext fun i ↦ ?_)), fun t ↦ ?_⟩
    · exact RingHom.congr_fun (congrArg (fun k : R ⟶ S i ↦ ((CompleteRing.toRing p).map k).hom) (congrFun h i)) x
    · let t' (i : ι) : R.ring →+* (S i).ring := ((CompleteRing.toRing p).map (t i)).hom
      let e : T.ring ≃+* ∀ i, (S i).ring := RingEquiv.ofBijective (RingHom.pi fun i ↦ ((CompleteRing.toRing p).map (f i)).hom) hf
      refine ⟨CommRingCat.ofHom ((e.symm : (∀ i, (S i).ring) →+* T.ring).comp (RingHom.pi t')), funext fun i ↦ CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)⟩
      exact congrFun (e.apply_symm_apply (RingHom.pi t' x)) i

/-- Fibre products of additive functors are additive. -/
instance (u : X' ⟶ X) (v : X'' ⟶ X) [IsAdditive X] [IsAdditive X'] [IsAdditive X''] : IsAdditive (fiberProd u v) where
  bijective {ι _ T S} f hf := by
    refine ⟨fun a b h ↦ Subtype.ext (Prod.ext ?_ ?_), fun t ↦ ?_⟩
    · exact (IsAdditive.bijective f hf).1 (funext fun i ↦ congrArg (fun z ↦ z.1.1) (congrFun h i))
    · exact (IsAdditive.bijective f hf).1 (funext fun i ↦ congrArg (fun z ↦ z.1.2) (congrFun h i))
    · obtain ⟨a, ha⟩ := (IsAdditive.bijective (X := X') f hf).2 fun i ↦ (t i).1.1
      obtain ⟨b, hb⟩ := (IsAdditive.bijective (X := X'') f hf).2 fun i ↦ (t i).1.2
      refine ⟨⟨(a, b), (IsAdditive.bijective (X := X) f hf).1 (funext fun i ↦ ?_)⟩, funext fun i ↦ Subtype.ext (Prod.ext (congrFun ha i) (congrFun hb i))⟩
      refine (NatTrans.naturality_apply u (f i) a).symm.trans (((congrArg (u.app _) (congrFun ha i)).trans ((t i).2.trans ?_)).trans
        (NatTrans.naturality_apply v (f i) b))
      exact (congrArg (v.app _) (congrFun hb i)).symm

/-! ### Étale locally surjective families -/

variable {κ : Type w} {Y : κ → FormalFunctor.{u} p}

/-- **Étale locally surjective families** (`proofs.md`, 11.1 (b)): for every point `t ∈ X T` there is a finite étale covering `T ⟶ S j` such that the
image of `t` in every `X (S j)` comes from a point of some `Y i`. -/
def IsEtaleLocallySurjective (u : ∀ i, Y i ⟶ X) : Prop :=
  ∀ (T : CompleteRing.{u} p) (t : X.obj T), ∃ (ι : Type) (_ : Finite ι) (S : ι → CompleteRing.{u} p) (f : ∀ j, T ⟶ S j),
    CompleteRing.IsEtaleCovering f ∧ ∀ j, ∃ (i : κ) (s : (Y i).obj (S j)), (u i).app (S j) s = X.map (f j) t

/-- The pullback of an étale locally surjective family is étale locally surjective. -/
theorem IsEtaleLocallySurjective.fiberSnd {u : ∀ i, Y i ⟶ X} (hu : IsEtaleLocallySurjective u) (v : X' ⟶ X) :
    IsEtaleLocallySurjective fun i ↦ fiberSnd (u i) v := fun T t ↦ by
  obtain ⟨ι, hι, S, f, hf, h⟩ := hu T (v.app T t)
  refine ⟨ι, hι, S, f, hf, fun j ↦ ?_⟩
  obtain ⟨i, s, hs⟩ := h j
  exact ⟨i, ⟨(s, X'.map (f j) t), hs.trans (NatTrans.naturality_apply v (f j) t).symm⟩, rfl⟩

/-- A surjective family is étale locally surjective. -/
theorem IsEtaleLocallySurjective.of_surjective {u : ∀ i, Y i ⟶ X} (hu : ∀ T (t : X.obj T), ∃ i s, (u i).app T s = t) :
    IsEtaleLocallySurjective u := fun T t ↦
  ⟨Unit, inferInstance, fun _ ↦ T, fun _ ↦ 𝟙 T, CompleteRing.isEtaleCovering_id T, fun _ ↦ by
    obtain ⟨i, s, hs⟩ := hu T t
    exact ⟨i, s, hs.trans (X.map_id_apply _ _).symm⟩⟩

/-- **Disjoint unions** (`proofs.md`, 11.1 (c)): `X` is the disjoint union of the `Y i` if they are étale locally surjective, and if a point of
`X` with values in a non-zero ring comes from at most one point of one of the `Y i`. -/
structure IsDisjointUnion (u : ∀ i, Y i ⟶ X) : Prop where
  isEtaleLocallySurjective : IsEtaleLocallySurjective u
  eq {T : CompleteRing.{u} p} (_ : Nontrivial T.ring) {i j : κ} (x : (Y i).obj T) (y : (Y j).obj T) :
    (u i).app T x = (u j).app T y → (⟨i, x⟩ : Σ i, (Y i).obj T) = ⟨j, y⟩

/-! ### Affine étale covers -/

/-- **Affine étale covers** (`proofs.md`, 11.9): a finite family of points `v i : Spf (R i) → X` such that for every point `t ∈ X T` the fibre products
of `Spf T` and `Spf (R i)` over `X` are `Spf (T' i)` for the members `T ⟶ T' i` of an étale covering. -/
def IsAffineEtaleCover {ι : Type} {R : ι → CompleteRing.{u} p} (v : ∀ i, X.obj (R i)) : Prop :=
  ∀ (T : CompleteRing.{u} p) (t : X.obj T), ∃ (T' : ι → CompleteRing.{u} p) (f : ∀ i, T ⟶ T' i) (r : ∀ i, R i ⟶ T' i),
    CompleteRing.IsEtaleCovering f ∧ (∀ i, X.map (f i) t = X.map (r i) (v i)) ∧
      ∀ (i : ι) (W : CompleteRing.{u} p) (g : T ⟶ W) (s : R i ⟶ W), X.map g t = X.map s (v i) → ∃! l : T' i ⟶ W, f i ≫ l = g ∧ r i ≫ l = s

/-- Affine étale covers are étale locally surjective. -/
theorem IsAffineEtaleCover.isEtaleLocallySurjective {ι : Type} [Finite ι] {R : ι → CompleteRing.{u} p} {v : ∀ i, X.obj (R i)}
    (hv : IsAffineEtaleCover v) : IsEtaleLocallySurjective fun i ↦ ofPoint (v i) := fun T t ↦
  let ⟨T', f, r, hf, h, _⟩ := hv T t
  ⟨ι, inferInstance, T', f, hf, fun i ↦ ⟨i, r i, (h i).symm⟩⟩

end FormalFunctor

end TauCeti
