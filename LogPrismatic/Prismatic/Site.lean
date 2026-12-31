/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.BoundedCategory
public import LogPrismatic.Crystal.Sheaf
import LogPrismatic.Flat.Family
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The flat topology on a category of bounded prisms

Let `U` be a functor from `𝒞` to bounded prisms, such that `𝒞` has pushouts along flat maps and `U` preserves them. The finite families
`X ⟶ Y i` for which `X → ∏ Y i` is a cover generate a Grothendieck topology on `𝒞ᵒᵖ`. This is `proofs.md`, 5.5 (b).

In Mathlib's language a covering family of the precoverage is any family of flat maps that contains a finite covering family. The
topology is the same, and the families are stable under base change as they stand.

## Main definitions

* `HasFlatPushouts U`: the condition on `U`.
* `HasEpiProjections U`: the projections of finite products in `𝒞` are epimorphisms. This holds if `U` is faithful.
* `flatPrecoverage U`, `flatTopology U`: the covering families and the topology.
* `IsSheafForMap G f`, `CommutesWithFiniteProducts G`: the two parts of the sheaf condition.
* `HasUniqueGluing U G`: the sheaf condition for finite covering families, in terms of elements.

## Main results

* `isCover_lift_proj`: the projections of a finite product are a covering family.
* `isSheaf_flatTopology_iff`: a functor is a sheaf if and only if it commutes with finite products and satisfies the sheaf condition
  for every cover.
* `isSheaf_flatTopology_iff_hasUniqueGluing`: a functor is a sheaf if and only if it has unique gluing along finite covering families.

## Tau Ceti

Roadmap PrismaticCohomology, §§1.1, 1.2. Tau Ceti has the flat topology on all bounded prisms and on the prisms over a
ring and a base prism. Here the topology is defined for every category with a functor to bounded prisms, since categories of log prisms are
needed. For all bounded prisms the two agree, see `Prismatic/SiteComparison.lean`.
-/

@[expose] public section

universe u v w t

open CategoryTheory Limits Opposite

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {𝒞 : Type w} [Category.{v} 𝒞]

/-- The functor `U` has pushouts along flat maps: they exist in `𝒞` and are preserved by `U`. -/
class HasFlatPushouts (U : 𝒞 ⥤ BoundedPrismCat.{u} p) : Prop where
  exists_isPushout : ∀ {X Y X' : 𝒞} (f : X ⟶ Y) (g : X ⟶ X'), BoundedPrismCat.isFlat p (U.map f) →
    ∃ (B : 𝒞) (h : Y ⟶ B) (i : X' ⟶ B), IsPushout f g h i ∧ IsPushout (U.map f) (U.map g) (U.map h) (U.map i)

/-- The projections of finite products in `𝒞` are epimorphisms. The condition does not mention `U`. It is a class for `U`, so that
Lean can derive it from properties of `U`, such as faithfulness. -/
class HasEpiProjections (U : 𝒞 ⥤ BoundedPrismCat.{u} p) : Prop where
  eq_of_comp_eq : ∀ {ι : Type} [Finite ι] {P : 𝒞} {Y : ι → 𝒞} {π : ∀ i, P ⟶ Y i}, IsLimit (Fan.mk P π) →
    ∀ {i : ι} {Z : 𝒞} {a b : Y i ⟶ Z}, π i ≫ a = π i ≫ b → a = b

namespace BoundedPrismCat

variable {X Y : BoundedPrismCat.{u} p}

/-- Every pushout along a flat map is flat, and preserved by the reductions. -/
theorem of_isPushout {X' B : BoundedPrismCat.{u} p} {f : X ⟶ Y} {g : X ⟶ X'} {h : Y ⟶ B} {i : X' ⟶ B}
    (sq : IsPushout f g h i) (hf : isFlat p f) : isFlat p i ∧ (isCover p f → isCover p i) ∧
      ∀ n, IsPushout (((adicIdeal p).level n).map f) (((adicIdeal p).level n).map g) (((adicIdeal p).level n).map h)
        (((adicIdeal p).level n).map i) := by
  obtain ⟨B', h', i', sq', h1, h2, h3⟩ := exists_isPushout f g hf
  let e := sq'.isoIsPushout _ _ sq
  have hi : i' ≫ e.hom = i := sq'.inr_isoIsPushout_hom _ _ sq
  have hh : h' ≫ e.hom = h := sq'.inl_isoIsPushout_hom _ _ sq
  refine ⟨hi ▸ MorphismProperty.RespectsIso.postcomp _ e.hom _ h1,
    fun hf ↦ hi ▸ MorphismProperty.RespectsIso.postcomp _ e.hom _ (h2 hf), fun n ↦ ?_⟩
  refine (h3 n).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (((adicIdeal p).level n).mapIso e) ?_ ?_ ?_ ?_
  · simp
  · simp
  · rw [← hh, Functor.map_comp]; simp
  · rw [← hi, Functor.map_comp]; simp

/-- The reduction `A → A / K ^ 1`, with the target written as a value of the functor of reductions. -/
private def mkOne (X : BoundedPrismCat.{u} p) : X.obj →+* ((adicIdeal p).level 1).obj X :=
  Ideal.Quotient.mk (X.prism.adicIdeal ^ 1)

private theorem mkOne_surjective : Function.Surjective (mkOne X) := Ideal.Quotient.mk_surjective

private theorem mkOne_eq_zero {x : X.obj} (hx : x ∈ X.prism.adicIdeal) : mkOne X x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr ((pow_one X.prism.adicIdeal).symm ▸ hx)

private theorem eq_top_of_map_mkOne {J : Ideal X.obj} (hJ : X.prism.adicIdeal ≤ J) (h : J.map (mkOne X) = ⊤) : J = ⊤ :=
  (Ideal.comap_map_mk (I := X.prism.adicIdeal ^ 1) (J := J) ((pow_one X.prism.adicIdeal).trans_le hJ)).symm.trans
    ((congrArg (Ideal.comap (mkOne X)) h).trans Ideal.comap_top)

private theorem map_level_one (f : X ⟶ Y) (J : Ideal X.obj) :
    (J.map (mkOne X)).map (((adicIdeal p).level 1).map f).hom = (J.map (toHom f).toRingHom).map (mkOne Y) :=
  (Ideal.map_map (mkOne X) _).trans (Ideal.map_map (I := J) (toHom f).toRingHom (mkOne Y)).symm

/-- **Base change of a covering family.** -/
theorem isCover_lift_of_isPushout {ι : Type} [Finite ι] {X X' : BoundedPrismCat.{u} p} {Y B : ι → BoundedPrismCat.{u} p}
    {f : ∀ i, X ⟶ Y i} {g : X ⟶ X'} {h : ∀ i, Y i ⟶ B i} {k : ∀ i, X' ⟶ B i} (sq : ∀ i, IsPushout (f i) g (h i) (k i))
    (hf : isCover p (lift f)) : isCover p (lift k) := by
  rw [isCover_lift_iff] at hf ⊢
  refine ⟨fun i ↦ (of_isPushout (sq i) (hf.1 i)).1, fun J hJ h1 ↦ ?_⟩
  refine eq_top_of_map_mkOne hJ (ideal_eq_top_of_isPushout (fun i ↦ (of_isPushout (sq i) (hf.1 i)).2.2 1) ?_ fun i ↦ ?_)
  · refine faithfullyFlat_pi _ (fun i ↦ (isFlat_iff_level _).mp (hf.1 i) 1) fun L hL ↦ ?_
    let T : Ideal X.obj := L.comap (mkOne X)
    have hT : T.map (mkOne X) = L := Ideal.map_comap_of_surjective _ mkOne_surjective L
    have hT' : X.prism.adicIdeal ≤ T := fun x hx ↦ by
      change mkOne X x ∈ L
      rw [mkOne_eq_zero hx]; exact L.zero_mem
    have h2 : T = ⊤ := hf.2 T hT' fun i ↦ eq_top_of_map_mkOne ((toHom (f i)).map_adicIdeal.ge.trans (Ideal.map_mono hT'))
      ((map_level_one (f i) T).symm.trans ((congrArg _ hT).trans (hL i)))
    exact hT.symm.trans ((congrArg _ h2).trans (Ideal.map_top _))
  · exact (map_level_one (k i) J).trans ((congrArg _ (h1 i)).trans (Ideal.map_top _))

end BoundedPrismCat

open BoundedPrismCat

variable (U : 𝒞 ⥤ BoundedPrismCat.{u} p)

/-- **The covering families** of the flat topology on `𝒞ᵒᵖ`: families of flat maps with finitely many members `X ⟶ Y i` such that
`X ⟶ ∏ Y i` is a cover. -/
def flatPrecoverage : Precoverage 𝒞ᵒᵖ where
  coverings X := {S | (∀ ⦃Y : 𝒞ᵒᵖ⦄ ⦃f : Y ⟶ X⦄, S f → isFlat p (U.map f.unop)) ∧
    ∃ (ι : Type) (_ : Finite ι) (Y : ι → 𝒞) (f : ∀ i, X.unop ⟶ Y i), (∀ i, S (f i).op) ∧ isCover p (lift fun i ↦ U.map (f i))}

variable {U}

theorem ofArrows_mem_flatPrecoverage_iff {ι : Type} [Finite ι] {X : 𝒞} {Y : ι → 𝒞} (f : ∀ i, X ⟶ Y i) :
    Presieve.ofArrows (fun i ↦ op (Y i)) (fun i ↦ (f i).op) ∈ flatPrecoverage U (op X) ↔ isCover p (lift fun i ↦ U.map (f i)) := by
  refine ⟨fun ⟨h, κ, _, Z, g, hg, hc⟩ ↦ (isCover_lift_iff _).mpr ⟨fun i ↦ h ⟨i⟩, fun J hJ h1 ↦ ?_⟩, fun h ↦
    ⟨fun _ _ ⟨i⟩ ↦ (isFlat_lift_iff _).mp (isCover_le_isFlat _ h) i, ι, inferInstance, Y, f, fun i ↦ ⟨i⟩, h⟩⟩
  refine ((isCover_lift_iff _).mp hc).2 J hJ fun k ↦ ?_
  have h2 : ∀ {Z : 𝒞ᵒᵖ} (g : Z ⟶ op X), Presieve.ofArrows (fun i ↦ op (Y i)) (fun i ↦ (f i).op) g →
      J.map (toHom (U.map g.unop)).toRingHom = ⊤ := by
    rintro _ _ ⟨i⟩; exact h1 i
  exact h2 _ (hg k)

instance : (flatPrecoverage U).HasIsos := ⟨fun {S T} f hf ↦ by
  have h1 : isCover p (U.map f.unop) := isCover_of_isIso _
  refine ⟨fun _ _ ⟨⟩ ↦ isCover_le_isFlat _ h1, Unit, inferInstance, fun _ ↦ S.unop, fun _ ↦ f.unop, fun _ ↦ ⟨⟩,
    (isCover_lift_iff _).mpr ⟨fun _ ↦ isCover_le_isFlat _ h1, fun J hJ h ↦ ((isCover_iff _).mp h1).2 J hJ (h ())⟩⟩⟩

instance : (flatPrecoverage U).IsStableUnderComposition where
  comp_mem_coverings {ι S X} f hf {σ V} g hg := by
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨i⟩
      rw [unop_comp, Functor.map_comp]
      exact (isFlat p).comp_mem _ _ (hf.1 ⟨i.1⟩) ((hg i.1).1 ⟨i.2⟩)
    obtain ⟨-, κ, _, Z, k, hk, hc⟩ := hf
    have h1 : ∀ a, ∃ (τ : Type) (_ : Finite τ) (W : τ → 𝒞) (l : ∀ b, Z a ⟶ W b),
        (∀ b, Presieve.ofArrows (fun p : Σ i, σ i ↦ V _ p.2) (fun _ ↦ g _ _ ≫ f _) (k a ≫ l b).op) ∧
          isCover p (lift fun b ↦ U.map (l b)) := fun a ↦ by
      have h2 : ∀ {Z : 𝒞ᵒᵖ} (k : Z ⟶ S), Presieve.ofArrows X f k → ∃ (τ : Type) (_ : Finite τ) (W : τ → 𝒞)
          (l : ∀ b, Z.unop ⟶ W b), (∀ b, Presieve.ofArrows (fun p : Σ i, σ i ↦ V _ p.2) (fun _ ↦ g _ _ ≫ f _)
            (k.unop ≫ l b).op) ∧ isCover p (lift fun b ↦ U.map (l b)) := by
        rintro _ _ ⟨i⟩
        obtain ⟨-, τ, h3, W, l, hl, hc⟩ := hg i
        refine ⟨τ, h3, W, l, fun b ↦ ?_, hc⟩
        have h4 : ∀ {Z : 𝒞ᵒᵖ} (m : Z ⟶ X i), Presieve.ofArrows (V i) (g i) m →
            Presieve.ofArrows (fun p : Σ i, σ i ↦ V _ p.2) (fun _ ↦ g _ _ ≫ f _) (m ≫ f i) := by
          rintro _ _ ⟨j⟩; exact .mk (⟨i, j⟩ : Σ i, σ i)
        exact h4 _ (hl b)
      exact h2 _ (hk a)
    choose τ hτ W l hl hc' using h1
    refine ⟨Σ a, τ a, inferInstance, fun b ↦ W b.1 b.2, fun b ↦ k b.1 ≫ l b.1 b.2, fun b ↦ hl _ _,
      (isCover_lift_iff _).mpr ⟨fun b ↦ ?_, fun J hJ h ↦ ?_⟩⟩
    · rw [Functor.map_comp]
      exact (isFlat p).comp_mem _ _ (((isCover_lift_iff _).mp hc).1 _) (((isCover_lift_iff _).mp (hc' _)).1 _)
    · refine ((isCover_lift_iff _).mp hc).2 J hJ fun a ↦ ((isCover_lift_iff _).mp (hc' a)).2 _ ?_ fun b ↦ ?_
      · rw [← (toHom (U.map (k a))).map_adicIdeal]
        exact Ideal.map_mono hJ
      · rw [Ideal.map_map, ← toRingHom_comp, ← Functor.map_comp]
        exact h ⟨a, b⟩

variable [HasFlatPushouts U]

theorem isPushout_map {X Y X' B : 𝒞} {f : X ⟶ Y} {g : X ⟶ X'} {h : Y ⟶ B} {i : X' ⟶ B} (sq : IsPushout f g h i)
    (hf : isFlat p (U.map f)) : IsPushout (U.map f) (U.map g) (U.map h) (U.map i) := by
  obtain ⟨B', h', i', sq', H⟩ := HasFlatPushouts.exists_isPushout (U := U) f g hf
  let e := sq'.isoIsPushout _ _ sq
  refine H.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (U.mapIso e) (by simp) (by simp) ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp, Functor.mapIso_hom, ← U.map_comp, sq'.inl_isoIsPushout_hom]
  · rw [Iso.refl_hom, Category.id_comp, Functor.mapIso_hom, ← U.map_comp, sq'.inr_isoIsPushout_hom]

instance : (flatPrecoverage U).HasPullbacks := ⟨fun {X Y R} f hR ↦ ⟨fun {Z} g hg ↦ by
  obtain ⟨B, h, i, sq, -⟩ := HasFlatPushouts.exists_isPushout (U := U) g.unop f.unop (hR.1 hg)
  exact sq.op.flip.hasPullback⟩⟩

instance : (flatPrecoverage U).IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι S X} f hR {Y} g {P} p₁ p₂ h := by
    have hsq (i : ι) := isPushout_map (U := U) (h i).unop (hR.1 (.mk i))
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨i⟩
      exact (of_isPushout (hsq i) (hR.1 (.mk i))).1
    obtain ⟨hR, κ, _, Z, k, hk, hc⟩ := hR
    have h1 : ∀ a, ∃ (W : 𝒞) (l : Y.unop ⟶ W) (m : Z a ⟶ W), Presieve.ofArrows P p₁ l.op ∧
        IsPushout (U.map (k a)) (U.map g.unop) (U.map m) (U.map l) := fun a ↦ by
      have h2 : ∀ {Z : 𝒞ᵒᵖ} (k : Z ⟶ S), Presieve.ofArrows X f k → ∃ (W : 𝒞) (l : Y.unop ⟶ W) (m : Z.unop ⟶ W),
          Presieve.ofArrows P p₁ l.op ∧ IsPushout (U.map k.unop) (U.map g.unop) (U.map m) (U.map l) := by
        rintro _ _ ⟨i⟩
        exact ⟨_, (p₁ i).unop, (p₂ i).unop, .mk i, hsq i⟩
      exact h2 _ (hk a)
    choose W l m hl hm using h1
    exact ⟨κ, inferInstance, W, l, hl, isCover_lift_of_isPushout hm hc⟩

/-- A covering family has a base change along every map. -/
theorem exists_isCover_lift {ι : Type} [Finite ι] {X X' : 𝒞} {Y : ι → 𝒞} {f : ∀ i, X ⟶ Y i}
    (hf : isCover p (lift fun i ↦ U.map (f i))) (g : X ⟶ X') : ∃ (B : ι → 𝒞) (h : ∀ i, Y i ⟶ B i) (k : ∀ i, X' ⟶ B i),
      (∀ i, f i ≫ h i = g ≫ k i) ∧ isCover p (lift fun i ↦ U.map (k i)) := by
  choose B h k sq sq' using fun i ↦ HasFlatPushouts.exists_isPushout (U := U) (f i) g ((isFlat_lift_iff _).mp (isCover_le_isFlat _ hf) i)
  exact ⟨B, h, k, fun i ↦ (sq i).w, isCover_lift_of_isPushout sq' hf⟩

variable (U) in
/-- **The flat topology** on `𝒞ᵒᵖ`. -/
abbrev flatTopology : GrothendieckTopology 𝒞ᵒᵖ := (flatPrecoverage U).toGrothendieck

/-- The covering sieves are those that contain a covering family. -/
theorem mem_flatTopology_iff {X : 𝒞ᵒᵖ} {S : Sieve X} : S ∈ flatTopology U X ↔
    ∃ (ι : Type) (_ : Finite ι) (Y : ι → 𝒞) (f : ∀ i, X.unop ⟶ Y i), (∀ i, S (f i).op) ∧
      isCover p (lift fun i ↦ U.map (f i)) := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
  constructor
  · rintro ⟨R, ⟨-, ι, hι, Y, f, hf, hc⟩, hR⟩
    exact ⟨ι, hι, Y, f, fun i ↦ hR _ _ (hf i), hc⟩
  · rintro ⟨ι, hι, Y, f, hf, hc⟩
    refine ⟨_, (ofArrows_mem_flatPrecoverage_iff f).mpr hc, ?_⟩
    rintro _ _ ⟨i⟩
    exact hf i

/-! ### Sheaves -/

section Sheaf

variable (G : 𝒞 ⥤ Type t)

/-- The sheaf condition for one map. -/
def IsSheafForMap {X Y : 𝒞} (f : X ⟶ Y) : Prop :=
  ∀ y : G.obj Y, (∀ {Z : 𝒞} (a b : Y ⟶ Z), f ≫ a = f ≫ b → G.map a y = G.map b y) → ∃! x, G.map f x = y

/-- The functor `G` commutes with finite products, in terms of elements. -/
def CommutesWithFiniteProducts : Prop :=
  ∀ {ι : Type} [Finite ι] {X : ι → 𝒞} {P : 𝒞} (π : ∀ i, P ⟶ X i), Nonempty (IsLimit (Fan.mk P π)) →
    Function.Bijective fun (y : G.obj P) i ↦ G.map (π i) y

variable {G}

variable [HasFiniteProducts 𝒞] [PreservesFiniteProducts U]

omit [HasFlatPushouts U] [HasFiniteProducts 𝒞] in
/-- A family is covering if and only if the map to the product is a cover. -/
theorem isCover_lift_iff_of_isLimit {ι : Type} [Finite ι] {X P : 𝒞} {Y : ι → 𝒞} {π : ∀ i, P ⟶ Y i}
    (hπ : IsLimit (Fan.mk P π)) (l : X ⟶ P) : isCover p (lift fun i ↦ U.map (l ≫ π i)) ↔ isCover p (U.map l) := by
  have h1 : IsLimit (Fan.mk (U.obj P) fun i ↦ U.map (π i)) := isLimitFanMkObjOfIsLimit U _ _ hπ
  let e : U.obj P ≅ pi (U.obj ∘ Y) := h1.conePointUniqueUpToIso (isLimitPi (U.obj ∘ Y))
  have h2 : lift (fun i ↦ U.map (l ≫ π i)) = U.map l ≫ e.hom := (isLimitPi (U.obj ∘ Y)).hom_ext fun ⟨i⟩ ↦ by
    refine (lift_proj (U.obj ∘ Y) _ i).trans ?_
    have h3 : e.hom ≫ proj (U.obj ∘ Y) i = U.map (π i) := h1.conePointUniqueUpToIso_hom_comp (isLimitPi (U.obj ∘ Y)) ⟨i⟩
    exact (U.map_comp _ _).trans ((congrArg (U.map l ≫ ·) h3).symm.trans (Category.assoc _ _ _).symm)
  rw [h2]
  exact MorphismProperty.cancel_right_of_respectsIso _ _ _

variable (hP : CommutesWithFiniteProducts G) (hE : ∀ {X Y : 𝒞} (f : X ⟶ Y), isCover p (U.map f) → IsSheafForMap G f)

omit [HasFlatPushouts U] in
include hP hE in
private theorem ext_of_isCover_lift {ι : Type} [Finite ι] {X : 𝒞} {Y : ι → 𝒞} {f : ∀ i, X ⟶ Y i}
    (hf : isCover p (lift fun i ↦ U.map (f i))) {x x' : G.obj X} (h : ∀ i, G.map (f i) x = G.map (f i) x') : x = x' := by
  have h1 : ∀ i, Pi.lift f ≫ Pi.π Y i = f i := fun i ↦ limit.lift_π (Fan.mk X f) ⟨i⟩
  have hl : isCover p (U.map (Pi.lift f)) := (isCover_lift_iff_of_isLimit (productIsProduct Y) _).mp (by simpa only [h1] using hf)
  have h2 : G.map (Pi.lift f) x = G.map (Pi.lift f) x' := (hP (Pi.π Y) ⟨productIsProduct Y⟩).1 (funext fun i ↦ by
    change G.map (Pi.π Y i) _ = G.map (Pi.π Y i) _
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, h1, h i])
  exact (hE _ hl (G.map (Pi.lift f) x) fun a b h ↦ by
    rw [← Functor.map_comp_apply, h, Functor.map_comp_apply]).unique rfl h2.symm

include hP hE in
/-- Gluing along a finite covering family. -/
private theorem exists_glue {ι : Type} [Finite ι] {X : 𝒞} {Y : ι → 𝒞} {f : ∀ i, X ⟶ Y i}
    (hf : isCover p (lift fun i ↦ U.map (f i))) (s : ∀ i, G.obj (Y i))
    (hs : ∀ (i j) {Z : 𝒞} (a : Y i ⟶ Z) (b : Y j ⟶ Z), f i ≫ a = f j ≫ b → G.map a (s i) = G.map b (s j)) :
    ∃ x, ∀ i, G.map (f i) x = s i := by
  have h1 : ∀ i, Pi.lift f ≫ Pi.π Y i = f i := fun i ↦ limit.lift_π (Fan.mk X f) ⟨i⟩
  have hl : isCover p (U.map (Pi.lift f)) := (isCover_lift_iff_of_isLimit (productIsProduct Y) _).mp (by simpa only [h1] using hf)
  have hπ : isCover p (lift fun i ↦ U.map (Pi.π Y i)) := by
    have := (isCover_lift_iff_of_isLimit (U := U) (productIsProduct Y) (𝟙 _)).mpr (by
      rw [U.map_id]; exact (isCover p).id_mem _)
    simpa only [Category.id_comp] using this
  obtain ⟨y, hy⟩ := (hP (Pi.π Y) ⟨productIsProduct Y⟩).2 s
  have hy' (i) : G.map (Pi.π Y i) y = s i := congrFun hy i
  obtain ⟨x, hx, -⟩ := hE _ hl y fun {Z} a b h ↦ by
    obtain ⟨B, m, c, hm, hc⟩ := exists_isCover_lift hπ a
    refine ext_of_isCover_lift hP hE hc fun i ↦ ?_
    obtain ⟨B', n, d, hn, hd⟩ := exists_isCover_lift hπ (b ≫ c i)
    refine ext_of_isCover_lift hP hE hd fun j ↦ ?_
    have h2 : G.map (d j) (G.map (c i) (G.map a y)) = G.map (m i ≫ d j) (s i) := by
      rw [← hy', ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
        reassoc_of% hm i]
    have h3 : G.map (d j) (G.map (c i) (G.map b y)) = G.map (n j) (s j) := by
      rw [← hy', ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply, hn j,
        Category.assoc]
    rw [h2, h3]
    refine hs i j _ _ ?_
    rw [← h1, ← h1, Category.assoc, Category.assoc, reassoc_of% hm i, hn j, reassoc_of% h, Category.assoc]
  exact ⟨x, fun i ↦ by rw [← hy', ← hx, ← Functor.map_comp_apply, h1]⟩

include hP hE in
private theorem isSheafFor_of_mem {X : 𝒞ᵒᵖ} {R : Presieve X} (hR : R ∈ flatPrecoverage U X) :
    Presieve.IsSheafFor (unopUnop 𝒞 ⋙ G) R := by
  obtain ⟨-, ι, _, Y, f, hf, hc⟩ := hR
  intro x hx
  obtain ⟨t, ht⟩ := exists_glue hP hE hc (fun i ↦ x _ (hf i)) fun i j Z a b h ↦
    hx a.op b.op (hf i) (hf j) (congrArg Quiver.Hom.op h)
  refine ⟨t, fun Z g hg ↦ ?_, fun t' ht' ↦ ext_of_isCover_lift hP hE hc fun i ↦ (ht' _ (hf i)).trans (ht i).symm⟩
  obtain ⟨B, m, c, hm, hc'⟩ := exists_isCover_lift hc g.unop
  refine ext_of_isCover_lift hP hE hc' fun i ↦ ?_
  have h1 : G.map (c i) (G.map g.unop t) = G.map (m i) (x _ (hf i)) := by
    rw [← ht, ← Functor.map_comp_apply, ← Functor.map_comp_apply, hm]
  exact h1.trans (hx (m i).op (c i).op (hf i) hg (congrArg Quiver.Hom.op (hm i)))

omit [HasFlatPushouts U] [HasFiniteProducts 𝒞] in
/-- The projections of a product form a covering family. -/
theorem isCover_lift_proj {ι : Type} [Finite ι] {P : 𝒞} {Y : ι → 𝒞} {π : ∀ i, P ⟶ Y i} (hπ : IsLimit (Fan.mk P π)) :
    isCover p (lift fun i ↦ U.map (π i)) := by
  have := (isCover_lift_iff_of_isLimit (U := U) hπ (𝟙 _)).mpr (by rw [U.map_id]; exact (isCover p).id_mem _)
  simpa only [Category.id_comp] using this

omit [HasFlatPushouts U] [HasFiniteProducts 𝒞] in
/-- The comparison of two maps out of factors of a product, on elements. -/
private theorem apply_eq {ι : Type} [Finite ι] {P : 𝒞} {Y : ι → 𝒞} {π : ∀ i, P ⟶ Y i} (hπ : IsLimit (Fan.mk P π)) {i j : ι}
    {Z : 𝒞} {a : Y i ⟶ Z} {b : Y j ⟶ Z} (h : π i ≫ a = π j ≫ b) (x : ∀ k, (U.obj (Y k)).obj) :
    (toHom (U.map a)).toRingHom (x i) = (toHom (U.map b)).toRingHom (x j) := by
  have h1 : IsLimit (Fan.mk (U.obj P) fun i ↦ U.map (π i)) := isLimitFanMkObjOfIsLimit U _ _ hπ
  let e : pi (U.obj ∘ Y) ⟶ U.obj P := Fan.IsLimit.lift h1 (proj (U.obj ∘ Y))
  have he (k : ι) : e ≫ U.map (π k) = proj (U.obj ∘ Y) k := Fan.IsLimit.fac h1 _ k
  have h2 : proj (U.obj ∘ Y) i ≫ U.map a = proj (U.obj ∘ Y) j ≫ U.map b := by
    rw [← he, ← he, Category.assoc, Category.assoc, ← U.map_comp, ← U.map_comp, h]
  exact RingHom.congr_fun ((toRingHom_comp _ _).symm.trans ((congrArg (fun k ↦ (toHom k).toRingHom) h2).trans
    (toRingHom_comp _ _))) x

omit [HasFlatPushouts U] [HasFiniteProducts 𝒞] in
/-- Two maps out of different factors of a product that agree on the product have the zero ring as target. -/
private theorem subsingleton_of_ne {ι : Type} [Finite ι] {P : 𝒞} {Y : ι → 𝒞} {π : ∀ i, P ⟶ Y i} (hπ : IsLimit (Fan.mk P π))
    {i j : ι} (hij : i ≠ j) {Z : 𝒞} (a : Y i ⟶ Z) (b : Y j ⟶ Z) (h : π i ≫ a = π j ≫ b) : Subsingleton (U.obj Z).obj := by
  classical
  have h3 := apply_eq (U := U) hπ h (Pi.single i 1)
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, map_one, map_zero] at h3
  exact subsingleton_of_zero_eq_one h3.symm

omit [HasFlatPushouts U] [HasFiniteProducts 𝒞] in
/-- If `U` is faithful, the projections of a product are epimorphisms. -/
instance [U.Faithful] : HasEpiProjections U where
  eq_of_comp_eq {ι _ P Y π} hπ {i Z a b} h := by
    classical
    refine U.map_injective (hom_ext (RingHom.ext fun x ↦ ?_))
    have h1 := apply_eq (U := U) hπ h (Pi.single i x)
    rwa [Pi.single_eq_same] at h1

variable (U) (G) in
/-- **Unique gluing** along finite covering families, in terms of elements. -/
def HasUniqueGluing : Prop :=
  ∀ {ι : Type} [Finite ι] {X : 𝒞} {Y : ι → 𝒞} (f : ∀ i, X ⟶ Y i), isCover p (lift fun i ↦ U.map (f i)) →
    ∀ s : ∀ i, G.obj (Y i), (∀ (i j) {Z : 𝒞} (a : Y i ⟶ Z) (b : Y j ⟶ Z), f i ≫ a = f j ≫ b → G.map a (s i) = G.map b (s j)) →
      ∃! x, ∀ i, G.map (f i) x = s i

omit [HasFiniteProducts 𝒞] [PreservesFiniteProducts U] in
theorem hasUniqueGluing_of_isSheaf (h : Presieve.IsSheaf (flatTopology U) (unopUnop 𝒞 ⋙ G)) : HasUniqueGluing U G := by
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange] at h
  exact fun f hf s hs ↦ (Presieve.isSheafFor_arrows_iff _ _).mp (h _ ((ofArrows_mem_flatPrecoverage_iff f).mpr hf)) s
    fun i j Z a b e ↦ hs i j a.unop b.unop (congrArg Quiver.Hom.unop e)

omit [HasFlatPushouts U] [HasFiniteProducts 𝒞] in
theorem HasUniqueGluing.commutesWithFiniteProducts [HasEpiProjections U] (h : HasUniqueGluing U G) :
    CommutesWithFiniteProducts G := fun {ι} _ {Y P} π ⟨hπ⟩ ↦ (Function.bijective_iff_existsUnique _).mpr fun s ↦ by
  obtain ⟨x, hx, hu⟩ := h π (isCover_lift_proj hπ) s fun i j Z a b e ↦ by
    by_cases hij : i = j
    · subst hij
      rw [HasEpiProjections.eq_of_comp_eq (U := U) hπ e]
    · have := subsingleton_of_ne (U := U) hπ hij a b e
      exact (h (ι := Empty) (X := Z) (Y := fun e ↦ e.elim) (fun e ↦ e.elim) ((isCover_lift_iff _).mpr
        ⟨fun e ↦ e.elim, fun J _ _ ↦ Subsingleton.elim _ _⟩) (fun e ↦ e.elim) fun e ↦ e.elim).unique
          (fun e ↦ e.elim) fun e ↦ e.elim
  exact ⟨x, funext hx, fun x' hx' ↦ hu x' fun i ↦ congrFun hx' i⟩

omit [HasFlatPushouts U] [HasFiniteProducts 𝒞] [PreservesFiniteProducts U] in
/-- One cover as a covering family. -/
theorem isCover_lift_unit {X Y : 𝒞} {f : X ⟶ Y} (hf : isCover p (U.map f)) : isCover p (lift fun _ : Unit ↦ U.map f) :=
  (isCover_lift_iff _).mpr ⟨fun _ ↦ isCover_le_isFlat _ hf, fun J hJ h ↦ ((isCover_iff _).mp hf).2 J hJ (h ())⟩

omit [HasFlatPushouts U] [HasFiniteProducts 𝒞] [PreservesFiniteProducts U] in
theorem HasUniqueGluing.isSheafForMap (h : HasUniqueGluing U G) {X Y : 𝒞} {f : X ⟶ Y} (hf : isCover p (U.map f)) :
    IsSheafForMap G f := fun y hy ↦ by
  obtain ⟨x, hx, hu⟩ := h (fun _ ↦ f) (isCover_lift_unit hf) (fun _ ↦ y) fun _ _ _ a b e ↦ hy a b e
  exact ⟨x, hx (), fun x' hx' ↦ hu x' fun _ ↦ hx'⟩

/-- **Sheaves for the flat topology** (`proofs.md`, 5.5 (b)): a functor `G` on `𝒞` is a sheaf on `𝒞ᵒᵖ` if and only if it commutes
with finite products and satisfies the sheaf condition for every cover. -/
theorem isSheaf_flatTopology_iff [HasEpiProjections U] : Presieve.IsSheaf (flatTopology U) (unopUnop 𝒞 ⋙ G) ↔
    CommutesWithFiniteProducts G ∧ ∀ {X Y : 𝒞} (f : X ⟶ Y), isCover p (U.map f) → IsSheafForMap G f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : HasUniqueGluing U G := hasUniqueGluing_of_isSheaf h
    exact ⟨fun π hπ ↦ h1.commutesWithFiniteProducts π hπ, fun _ hf ↦ h1.isSheafForMap hf⟩
  · rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
    exact fun X R hR ↦ isSheafFor_of_mem h.1 h.2 hR

/-- Sheaves are the functors with unique gluing along finite covering families. -/
theorem isSheaf_flatTopology_iff_hasUniqueGluing [HasEpiProjections U] :
    Presieve.IsSheaf (flatTopology U) (unopUnop 𝒞 ⋙ G) ↔ HasUniqueGluing U G :=
  ⟨hasUniqueGluing_of_isSheaf, fun h ↦ isSheaf_flatTopology_iff.mpr ⟨fun π hπ ↦ h.commutesWithFiniteProducts π hπ, fun _ hf ↦ h.isSheafForMap hf⟩⟩

end Sheaf

end TauCeti
