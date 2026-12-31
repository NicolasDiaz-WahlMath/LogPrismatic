/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import LogPrismatic.Prismatic.Log.ChartedBaseChange
public import LogPrismatic.Prismatic.Sheaves

/-!
# The strict flat topology on log prisms over a chart

Log prisms over the chart `P → R` have pushouts along flat maps and finite products, and the functor to prisms preserves them. So the
topology, the crystals and the sheaf criteria of the theory without log structures are available for them, with no new proofs: apply
`flatTopology`, `PrismaticCrystal`, `PrismaticVectorBundle`, `PrismaticFCrystal`, `isSheaf_ring` and so on to
`U = ChartedLogPrism.toPrism p θ` (`proofs.md`, 6.6). The functor is not faithful, but projections of products are epimorphisms.

## Main definitions

* `TauCeti.ChartedLogPrism.pi`: the product of finitely many log prisms over a chart. Its monoid is the fibre product over `P`.
* `TauCeti.ChartedLogPrism.monoidFunctor`: the functor `X ↦ M_X`.

## Main results

* The instances of `HasFlatPushouts`, `PreservesFiniteProducts` and `HasEpiProjections` for `ChartedLogPrism.toPrism p θ`, and of
  `HasFiniteProducts` for `ChartedLogPrism p θ`.
* `TauCeti.ChartedLogPrism.isSheafForMap_monoid`: `X ↦ M_X` satisfies the sheaf condition for covers.

## Tau Ceti

There is no exact counterpart on the roadmaps. The nearest item is PrismaticCohomologyPartIV, §8.9.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TauCeti.ChartedLogPrism

variable {p : ℕ} [Fact p.Prime] {R : CommRingCat.{u}} {P : Type u} [CommMonoid P] {θ : P →* R}

instance : HasFlatPushouts (toPrism p θ) where
  exists_isPushout f g hf := by
    obtain ⟨B, h, i, sq, -⟩ := HasFlatPushouts.exists_isPushout (U := PrismsOver.toPrism p R) (Hom.base f) (Hom.base g) hf
    obtain ⟨W, h', i', sq', sq''⟩ := IsOpfiberedInGroupoids.exists_isPushout (toPrismsOver p θ) f g sq
    exact ⟨W, h', i', sq', isPushout_map (U := PrismsOver.toPrism p R) sq'' hf⟩

/-! ### Finite products -/

section Product

variable {ι : Type} [Finite ι] (X : ι → ChartedLogPrism p θ)

/-- The fibre product over `P` of the monoids. For the empty family it is `P`. -/
def piMonoid : Submonoid ((∀ i, (X i).monoid) × P) where
  carrier := {x | ∀ i, (X i).proj (x.1 i) = x.2}
  one_mem' _ := map_one _
  mul_mem' hx hy i := (map_mul _ _ _).trans (congrArg₂ _ (hx i) (hy i))

omit [Finite ι] in
theorem mem_piMonoid {x : (∀ i, (X i).monoid) × P} : x ∈ piMonoid X ↔ ∀ i, (X i).proj (x.1 i) = x.2 := .rfl

/-- The map to the product of the rings. -/
noncomputable def piStr : piMonoid X →* (PrismsOver.pi fun i ↦ (X i).base).ring where
  toFun x i := (X i).str (x.1.1 i)
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

theorem isLiftChart_pi : IsLiftChart (PrismsOver.pi fun i ↦ (X i).base).ideal (piStr X) ((PrismsOver.pi fun i ↦ (X i).base).chart θ)
    ((MonoidHom.snd _ _).comp (piMonoid X).subtype) where
  apply_eq x := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((PrismsOver.pi fun i ↦ (X i).base).structureMap (θ x.1.2))
    refine hb.symm.trans (Ideal.Quotient.eq.mpr ((PrismsOver.mem_ideal_pi _).mpr fun i ↦ Ideal.Quotient.eq.mp ?_))
    have h1 := PrismsOver.quotientMap_structureMap (PrismsOver.proj (fun i ↦ (X i).base) i) (θ x.1.2)
    rw [← hb] at h1
    exact h1.trans ((congrArg (fun q ↦ (X i).base.chart θ q) (x.2 i).symm).trans ((X i).isLiftChart.apply_eq _))
  surjective q := by
    choose m hm using fun i ↦ (X i).isLiftChart.surjective q
    exact ⟨⟨(m, q), hm⟩, rfl⟩
  existsUnique_ker {a} ha := by
    choose k hk hu using fun i ↦ (X i).isLiftChart.existsUnique_ker (a := a i) ((PrismsOver.mem_ideal_pi _).mp ha i)
    refine ⟨⟨(k, 1), fun i ↦ (hk i).1⟩, ⟨rfl, funext fun i ↦ (hk i).2⟩, fun ⟨⟨m, q⟩, hx⟩ ⟨h1, h2⟩ ↦ ?_⟩
    obtain rfl : q = 1 := h1
    exact Subtype.ext (Prod.ext (funext fun i ↦ hu i _ ⟨hx i, congrFun h2 i⟩) rfl)
  existsUnique_mul := by
    rintro ⟨⟨m, q⟩, hm⟩ ⟨⟨m', q'⟩, hm'⟩ e
    obtain rfl : q = q' := e
    choose k hk hu using fun i ↦ (X i).isLiftChart.existsUnique_mul ((hm i).trans (hm' i).symm)
    refine ⟨⟨(k, 1), fun i ↦ (hk i).1⟩, ⟨rfl, Subtype.ext (Prod.ext (funext fun i ↦ (hk i).2) (one_mul q).symm)⟩,
      fun ⟨⟨n, r⟩, hx⟩ ⟨h1, h2⟩ ↦ ?_⟩
    obtain rfl : r = 1 := h1
    exact Subtype.ext (Prod.ext (funext fun i ↦ hu i _ ⟨hx i, congrFun (congrArg (fun x ↦ x.1.1) h2) i⟩) rfl)

/-- **The product of finitely many log prisms over a chart** (`proofs.md`, 6.6 (b)). -/
noncomputable def pi : ChartedLogPrism p θ where
  base := PrismsOver.pi fun i ↦ (X i).base
  monoid := piMonoid X
  str := piStr X
  deltaLogStructure :=
    { deltaLog := fun x i ↦ (X i).deltaLogStructure.deltaLog (x.1.1 i)
      deltaLog_one := funext fun i ↦ (X i).deltaLogStructure.deltaLog_one
      pow_mul_deltaLog := fun _ ↦ funext fun i ↦ (X i).deltaLogStructure.pow_mul_deltaLog _
      deltaLog_mul := fun _ _ ↦ funext fun i ↦ (X i).deltaLogStructure.deltaLog_mul _ _ }
  proj := (MonoidHom.snd _ _).comp (piMonoid X).subtype
  isLiftChart := isLiftChart_pi X

/-- The projections of the product. -/
noncomputable def piProj (i : ι) : pi X ⟶ X i where
  base := PrismsOver.proj _ i
  monoidHom := (Pi.evalMonoidHom _ i).comp ((MonoidHom.fst _ _).comp (piMonoid X).subtype)
  str_monoidHom _ := rfl
  deltaLog_monoidHom _ := rfl
  proj_monoidHom x := x.2 i

variable {X} in
/-- The map into the product with given components. -/
noncomputable def lift {T : ChartedLogPrism p θ} (f : ∀ i, T ⟶ X i) : T ⟶ pi X where
  base := PrismsOver.lift fun i ↦ Hom.base (f i)
  monoidHom := ((MonoidHom.pi fun i ↦ Hom.monoidHom (f i)).prod T.proj).codRestrict (piMonoid X) fun m i ↦
    Hom.proj_monoidHom (f i) m
  str_monoidHom m := funext fun i ↦ Hom.str_monoidHom (f i) m
  deltaLog_monoidHom m := funext fun i ↦ Hom.deltaLog_monoidHom (f i) m
  proj_monoidHom _ := rfl

/-- **The universal property of the product.** -/
noncomputable def isLimitPi : IsLimit (Fan.mk (pi X) (piProj X)) :=
  Fan.IsLimit.mk _ (fun s ↦ lift s.proj) (fun _ i ↦ hom_ext (PrismsOver.lift_proj _ _ i) rfl) fun _s m hm ↦
    hom_ext (Fan.IsLimit.hom_ext (PrismsOver.isLimitPi _) _ _ fun i ↦
      (congrArg Hom.base (hm i)).trans (PrismsOver.lift_proj (fun i ↦ (X i).base) (fun i ↦ Hom.base (_s.proj i)) i).symm)
      (MonoidHom.ext fun x ↦ Subtype.ext (Prod.ext
        (funext fun i ↦ DFunLike.congr_fun (congrArg Hom.monoidHom (hm i)) x) (Hom.proj_monoidHom m x)))

instance : HasFiniteProducts (ChartedLogPrism p θ) := ⟨fun _ ↦ ⟨fun F ↦
  have : HasLimit (Discrete.functor (F.obj ∘ Discrete.mk)) := ⟨⟨_, isLimitPi _⟩⟩
  hasLimit_of_iso Discrete.natIsoFunctor.symm⟩⟩

instance : PreservesFiniteProducts (toPrismsOver p θ) := ⟨fun n ↦ ⟨fun {K} ↦ by
  have h1 : PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk)) (toPrismsOver p θ) :=
    preservesLimit_of_preserves_limit_cone (isLimitPi _) ((isLimitMapConeFanMkEquiv _ _ _).symm (PrismsOver.isLimitPi _))
  exact preservesLimit_of_iso_diagram _ (Discrete.natIsoFunctor (F := K)).symm⟩⟩

instance : PreservesFiniteProducts (toPrism p θ) := comp_preservesFiniteProducts _ _

/-- The projections of a product are surjective on the monoids. -/
theorem monoidHom_piProj_surjective (i : ι) : Function.Surjective (Hom.monoidHom (piProj X i)) := fun m ↦ by
  classical
  choose n hn using fun j ↦ (X j).isLiftChart.surjective ((X i).proj m)
  refine ⟨⟨(Function.update n i m, (X i).proj m), fun j ↦ ?_⟩, Function.update_self (β := fun j ↦ (X j).monoid) i m n⟩
  obtain rfl | hj := eq_or_ne j i
  · exact congrArg _ (Function.update_self (β := fun j ↦ (X j).monoid) j m n)
  · exact (congrArg _ (Function.update_of_ne hj m n)).trans (hn j)

end Product

/-- The functor to prisms is not faithful, but the projections of finite products are epimorphisms. -/
instance : HasEpiProjections (toPrism p θ) where
  eq_of_comp_eq {ι _ W Y π} hπ {i Z a b} h := by
    classical
    have h1 : piProj Y i ≫ a = piProj Y i ≫ b := by
      rw [← Fan.IsLimit.fac hπ (piProj Y) i, Category.assoc, Category.assoc]
      exact congrArg _ h
    refine hom_ext (PrismsOver.hom_ext (RingHom.ext fun x ↦ ?_)) (MonoidHom.ext fun m ↦ ?_)
    · have h2 := RingHom.congr_fun ((PrismsOver.ringHom_comp _ _).symm.trans ((congrArg (fun k ↦ PrismsOver.ringHom (Hom.base k))
        h1).trans (PrismsOver.ringHom_comp _ _))) (Pi.single (M := fun i ↦ (Y i).base.ring) i x)
      have h3 : PrismsOver.ringHom (Hom.base (piProj Y i)) (Pi.single (M := fun i ↦ (Y i).base.ring) i x) = x :=
        Pi.single_eq_same (M := fun i ↦ (Y i).base.ring) i x
      exact (congrArg _ h3.symm).trans (h2.trans (congrArg _ h3))
    · obtain ⟨m, rfl⟩ := monoidHom_piProj_surjective Y i m
      exact DFunLike.congr_fun (congrArg Hom.monoidHom h1) m

/-! ### The monoid -/

variable (p θ) in
/-- The functor `X ↦ M_X`. -/
def monoidFunctor : ChartedLogPrism p θ ⥤ Type u where
  obj X := X.monoid
  map f := ↾(Hom.monoidHom f)

private theorem injective_of_isSheafFor {𝒪 : ChartedLogPrism p θ ⥤ CommRingCat.{u}} {M : OModule 𝒪} {X Y : ChartedLogPrism p θ}
    {f : X ⟶ Y} (h : M.IsSheafFor f) : Function.Injective (M.map f) := fun x x' e ↦
  (h (M.map f x') fun a b e ↦ ((M.map_comp f a x').symm.trans (by rw [e])).trans (M.map_comp f b x')).unique e rfl

/-- **The functor `X ↦ M_X` satisfies the sheaf condition for covers** (`proofs.md`, 6.6 (d)). It does not commute with finite
products, because the monoid of a product is a fibre product over `P`. -/
theorem isSheafForMap_monoid {X Y : ChartedLogPrism p θ} (f : X ⟶ Y) (hf : prismCover (toPrism p θ) f) :
    IsSheafForMap (monoidFunctor p θ) f := by
  have hA := (OModule.isVectorBundle_unit (𝒪 := toPrism p θ ⋙ BoundedPrismCat.ring p)).isSheaf
    (isAdicCoverClass_prismCover (toPrism p θ)) f hf
  have hA' {a b : X.base.ring} (h : PrismsOver.ringHom (Hom.base f) a = PrismsOver.ringHom (Hom.base f) b) : a = b :=
    injective_of_isSheafFor hA h
  have hB (a : X.base.ring) (h : PrismsOver.ringHom (Hom.base f) a - 1 ∈ Y.base.ideal) : a - 1 ∈ X.base.ideal := by
    let I := (BoundedPrismCat.prismIdeal p).restrict (toPrism p θ)
    have h1 : I.quotient.IsSheafFor f := ((isSheaf_flatTopology_iff (U := toPrism p θ) (G := I.quotient.toType)).mp
      (isSheaf_quotient (toPrism p θ))).2 f hf
    refine I.toQuotient_eq_zero_iff.mp (injective_of_isSheafFor h1 ((I.quotient_map_toQuotient f _).trans
      ((I.toQuotient_eq_zero_iff.mpr ?_).trans (map_zero _).symm)))
    exact (congrArg (· ∈ Y.base.ideal) ((map_sub (PrismsOver.ringHom (Hom.base f)) a 1).trans (by rw [map_one]))).mpr h
  intro y hy
  change Y.monoid at y
  replace hy {Z : ChartedLogPrism p θ} (a b : Y ⟶ Z) (e : f ≫ a = f ≫ b) : Hom.monoidHom a y = Hom.monoidHom b y := hy a b e
  obtain ⟨m, hm⟩ := X.isLiftChart.surjective (Y.proj y)
  obtain ⟨w, rfl⟩ := Y.isLiftChart.exists_unitHom_mul Y.base.ideal_le_jacobson (m := Hom.monoidHom f m) (m' := y)
    ((Hom.proj_monoidHom f m).trans hm)
  have hκ {X Y : ChartedLogPrism p θ} (g : X ⟶ Y) (u : oneAddUnits X.base.ideal) : Hom.monoidHom g (X.isLiftChart.unitHom u) =
      Y.isLiftChart.unitHom (oneAddUnitsMap _ (PrismsOver.ideal_le_comap (Hom.base g)) u) :=
    X.isLiftChart.hom_unitHom Y.isLiftChart _ (Hom.str_monoidHom g) (Hom.proj_monoidHom g) u
  obtain ⟨v, hv, -⟩ := hA ((w : Y.base.ringˣ) : Y.base.ring) fun {Z} a b e ↦ by
    have h1 := hy a b e
    rw [map_mul, map_mul, show Hom.monoidHom a (Hom.monoidHom f m) = Hom.monoidHom b (Hom.monoidHom f m) from
      DFunLike.congr_fun (congrArg Hom.monoidHom e) m, hκ, hκ] at h1
    exact congrArg (fun u : oneAddUnits Z.base.ideal ↦ ((u : Z.base.ringˣ) : Z.base.ring)) (Z.isLiftChart.unitHom_mul_injective h1)
  change X.base.ring at v
  replace hv : PrismsOver.ringHom (Hom.base f) v = ((w : Y.base.ringˣ) : Y.base.ring) := hv
  have hv1 : v - 1 ∈ X.base.ideal := hB v (hv ▸ mem_oneAddUnits.mp w.2)
  have hv2 := Ideal.isUnit_of_sub_one_mem_jacobson _ (X.base.ideal_le_jacobson hv1)
  let v' : oneAddUnits X.base.ideal := ⟨hv2.unit, mem_oneAddUnits.mpr hv1⟩
  have hx : Hom.monoidHom f (X.isLiftChart.unitHom v' * m) = Y.isLiftChart.unitHom w * Hom.monoidHom f m := by
    rw [map_mul, hκ, show oneAddUnitsMap _ _ v' = w from Subtype.ext (Units.ext hv)]
  refine ⟨X.isLiftChart.unitHom v' * m, hx, fun x' hx' ↦ ?_⟩
  change X.monoid at x'
  replace hx' : Hom.monoidHom f x' = Hom.monoidHom f (X.isLiftChart.unitHom v' * m) := hx'.trans hx.symm
  obtain ⟨u, rfl⟩ := X.isLiftChart.exists_unitHom_mul X.base.ideal_le_jacobson (m := X.isLiftChart.unitHom v' * m) (m' := x') (by
    rw [← Hom.proj_monoidHom f, ← Hom.proj_monoidHom f, hx'])
  rw [map_mul, hκ] at hx'
  have h2 := Y.isLiftChart.unitHom_mul_injective (v := 1) (hx'.trans (by rw [map_one, one_mul]))
  have h3 : u = 1 := Subtype.ext (Units.ext (hA' ((congrArg (fun u : oneAddUnits Y.base.ideal ↦
    ((u : Y.base.ringˣ) : Y.base.ring)) h2).trans (map_one _).symm)))
  rw [h3, map_one, one_mul]

end TauCeti.ChartedLogPrism
