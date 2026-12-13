/-
Scalar base change for the reduced foam Hom complexes, dg categories, and link homology maps.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.FoamBaseChange
public import ExoticS4.Lib.Gl2.Tangle.Movie.LinkHomology
public import ExoticS4.Lib.Homological.BaseChange
public import ExoticS4.Lib.Homological.HomologicalGrading

/-!
# Base change of reduced foam Hom complexes

Building on `foamCat₀HomEquiv`, this module constructs the bigraded chain isomorphism
`(FoamCat.Reduced.homComplex K₁ K₂).baseChange L ≃ FoamCat.Reduced.homComplex (bcCx K₁) (bcCx K₂)`,
shows it preserves composition and identities (yielding a quasi-fully-faithful dg functor
`dgCatOnFunctor`), and computes its action on cohomology, bigraded pieces, homological pieces,
and `mapFromShift`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.BaseChange

open CategoryTheory TensorProduct Web
open scoped ExoticS4.Gl2.Tangle.BaseChange

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  {R : Type} [CommRing R] [Algebra K R] [Invertible (2 : R)]
  (P : Pigments R) (C : Type)

/-- Base change on finite complexes of foams. -/
def cxBC : Cx (FoamCat P K C) ⥤ Cx (FoamCat (P.baseChange K L) L C) :=
  Cx.map (foamCatFunctor K L P C)

/-- Matrix unit linear map into a quantum-`q` reduced Hom summand. -/
def homQUnitLin (K₁ K₂ : Cx (FoamCat P K C)) (q : ℤ) (i : K₁.X.ι) (j : K₂.X.ι) :
    ((FoamCat₀.reduce P K C).obj (K₁.X.X i) ⟶
      (FoamCat₀.reduce P K C).obj (FoamCat.shiftObj (K₂.X.X j) q)) →ₗ[K]
    (FoamCat.Reduced.homComplexQ K₁ K₂ q).V where
  toFun x := Cx.matrixUnit (FoamCat₀.reduceCx.obj K₁)
    ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K₂)) i j x
  map_add' x y := by
    classical
    dsimp only [Cx.matrixUnit]
    rw [Pi.single_add, Pi.single_add]
  map_smul' r x := by
    classical
    dsimp only [Cx.matrixUnit]
    rw [Pi.single_smul, Pi.single_smul]
    rfl

/-- Forward `L`-linear map on a quantum-`q` reduced Hom summand. -/
def homComplexQFwd (K₁ K₂ : Cx (FoamCat P K C)) (q : ℤ) :
    (L ⊗[K] (FoamCat.Reduced.homComplexQ K₁ K₂ q).V) →ₗ[L]
      (FoamCat.Reduced.homComplexQ ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q).V :=
  liftToLMod (K := K) (L := L)
    (fun f i j => foamCat₀Map K L P C (f i j))
    (fun _ _ => funext fun _ => funext fun _ => (foamCat₀Functor K L P C).map_add)
    (fun a f => funext fun i => funext fun j => foamCat₀Functor_map_smul K L P C a (f i j))

/-- Backward `L`-linear map on a quantum-`q` reduced Hom summand. -/
def homComplexQBwd (K₁ K₂ : Cx (FoamCat P K C)) (q : ℤ) :
    (FoamCat.Reduced.homComplexQ ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q).V →ₗ[L]
      (L ⊗[K] (FoamCat.Reduced.homComplexQ K₁ K₂ q).V) where
  toFun g :=
    ∑ i : K₁.X.ι, ∑ j : K₂.X.ι,
      (LinearMap.baseChange L (homQUnitLin K P C K₁ K₂ q i j))
        ((foamCat₀HomEquiv K L P C (K₁.X.X i) (FoamCat.shiftObj (K₂.X.X j) q)).symm (g i j))
  map_add' g₁ g₂ := by
    change (∑ i : K₁.X.ι, ∑ j : K₂.X.ι,
      (LinearMap.baseChange L (homQUnitLin K P C K₁ K₂ q i j))
        ((foamCat₀HomEquiv K L P C _ _).symm (g₁ i j + g₂ i j))) = _
    simp only [map_add, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (LinearMap.baseChange L (homQUnitLin K P C K₁ K₂ q i j))
      ((foamCat₀HomEquiv K L P C _ _).symm (c • g i j)) = _
    rw [map_smul, map_smul]

theorem homComplexQFwd_tmul (K₁ K₂ : Cx (FoamCat P K C)) (q : ℤ)
    (c : L) (f : (FoamCat.Reduced.homComplexQ K₁ K₂ q).V) (i : K₁.X.ι) (j : K₂.X.ι) :
    homComplexQFwd K L P C K₁ K₂ q (c ⊗ₜ[K] f) i j =
      c • foamCat₀Map K L P C (f i j) := by
  have h := liftToLMod_tmul (K := K) (L := L)
    (fun f i j => foamCat₀Map K L P C (f i j))
    (fun _ _ => funext fun _ => funext fun _ => (foamCat₀Functor K L P C).map_add)
    (fun a f => funext fun i => funext fun j => foamCat₀Functor_map_smul K L P C a (f i j)) c f
  exact congrFun (congrFun h i) j

/-- Entrywise `L`-linear equivalence on a single quantum summand `homComplexQ`. -/
def homComplexQEquiv (K₁ K₂ : Cx (FoamCat P K C)) (q : ℤ) :
    (L ⊗[K] (FoamCat.Reduced.homComplexQ K₁ K₂ q).V) ≃ₗ[L]
      (FoamCat.Reduced.homComplexQ ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q).V := by
  classical
  refine LinearEquiv.ofLinearMap (homComplexQFwd K L P C K₁ K₂ q)
    (homComplexQBwd K L P C K₁ K₂ q) ?_ ?_
  · apply LinearMap.ext
    intro g
    funext (a : K₁.X.ι) (b : K₂.X.ι)
    have hunit_eq : ∀ (z : L ⊗[K] _),
        homComplexQFwd K L P C K₁ K₂ q
            ((LinearMap.baseChange L (homQUnitLin K P C K₁ K₂ q a b)) z) a b =
          foamCat₀HomEquiv K L P C (K₁.X.X a) (FoamCat.shiftObj (K₂.X.X b) q) z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        rw [LinearMap.baseChange_tmul, homComplexQFwd_tmul, foamCat₀HomEquiv_tmul]
        change c • foamCat₀Map K L P C (Cx.matrixUnit (FoamCat₀.reduceCx.obj K₁)
            ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K₂)) a b x a b) = _
        simp only [Cx.matrixUnit, Pi.single_eq_same]
      | add z₁ z₂ h₁ h₂ =>
        rw [map_add, map_add, map_add]
        change homComplexQFwd K L P C K₁ K₂ q _ a b +
          homComplexQFwd K L P C K₁ K₂ q _ a b = _
        rw [h₁, h₂]
    have hunit_ne : ∀ (i : K₁.X.ι) (j : K₂.X.ι) (h : i ≠ a ∨ j ≠ b) (z : L ⊗[K] _),
        homComplexQFwd K L P C K₁ K₂ q
            ((LinearMap.baseChange L (homQUnitLin K P C K₁ K₂ q i j)) z) a b = 0 := by
      intro i j hij z
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        rw [LinearMap.baseChange_tmul, homComplexQFwd_tmul]
        change c • foamCat₀Map K L P C (Cx.matrixUnit (FoamCat₀.reduceCx.obj K₁)
            ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K₂)) i j x a b) = 0
        rcases hij with hi | hj
        · simp only [Cx.matrixUnit, Pi.single_eq_of_ne hi.symm, Pi.zero_apply, Functor.map_zero,
            smul_zero]
        · by_cases ha : a = i
          · subst ha
            simp only [Cx.matrixUnit, Pi.single_eq_same, Pi.single_eq_of_ne hj.symm,
              Functor.map_zero, smul_zero]
          · simp only [Cx.matrixUnit, Pi.single_eq_of_ne ha, Pi.zero_apply, Functor.map_zero,
              smul_zero]
      | add z₁ z₂ h₁ h₂ =>
        rw [map_add, map_add]
        change homComplexQFwd K L P C K₁ K₂ q _ a b +
          homComplexQFwd K L P C K₁ K₂ q _ a b = 0
        rw [h₁, h₂, add_zero]
    have hsum : homComplexQFwd K L P C K₁ K₂ q (homComplexQBwd K L P C K₁ K₂ q g) =
        ∑ i : K₁.X.ι, ∑ j : K₂.X.ι,
          homComplexQFwd K L P C K₁ K₂ q
            ((LinearMap.baseChange L (homQUnitLin K P C K₁ K₂ q i j))
              ((foamCat₀HomEquiv K L P C _ _).symm (g i j))) := by
      change homComplexQFwd K L P C K₁ K₂ q (∑ i : K₁.X.ι, ∑ j : K₂.X.ι, _) = _
      simp only [map_sum]
    rw [LinearMap.comp_apply, LinearMap.id_apply, hsum]
    change Cx.entryLinear (k := L) (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₁))
      ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₂))) a b
      (∑ i : K₁.X.ι, ∑ j : K₂.X.ι, _) = g a b
    simp only [map_sum]
    change ∑ i : K₁.X.ι, ∑ j : K₂.X.ι,
      homComplexQFwd K L P C K₁ K₂ q
        (LinearMap.baseChange L (homQUnitLin K P C K₁ K₂ q i j) _) a b = g a b
    rw [Finset.sum_eq_single a (fun i _ hi => Finset.sum_eq_zero fun j _ =>
          hunit_ne i j (Or.inl hi) _) (fun h => absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single b (fun j _ hj => hunit_ne a j (Or.inr hj) _)
        (fun h => absurd (Finset.mem_univ b) h),
      hunit_eq, LinearEquiv.apply_symm_apply]
  · apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [LinearMap.id_apply, map_add, h₁, h₂]
    | tmul c f =>
      change homComplexQBwd K L P C K₁ K₂ q (homComplexQFwd K L P C K₁ K₂ q (c ⊗ₜ[K] f)) =
        c ⊗ₜ[K] f
      have hterm : ∀ i j,
          (foamCat₀HomEquiv K L P C (K₁.X.X i) (FoamCat.shiftObj (K₂.X.X j) q)).symm
            (homComplexQFwd K L P C K₁ K₂ q (c ⊗ₜ[K] f) i j) = c ⊗ₜ[K] f i j := by
        intro i j
        rw [homComplexQFwd_tmul]
        exact (foamCat₀HomEquiv K L P C _ _).symm_apply_eq.mpr
          (foamCat₀HomEquiv_tmul K L P C c (f i j))
      change (∑ i : K₁.X.ι, ∑ j : K₂.X.ι,
        (LinearMap.baseChange L (homQUnitLin K P C K₁ K₂ q i j))
          ((foamCat₀HomEquiv K L P C _ _).symm
            (homComplexQFwd K L P C K₁ K₂ q (c ⊗ₜ[K] f) i j))) = c ⊗ₜ[K] f
      simp_rw [hterm, LinearMap.baseChange_tmul, ← TensorProduct.tmul_sum]
      exact congrArg (c ⊗ₜ[K] ·) (by
        have hsum := Cx.sum_matrixUnit (FoamCat₀.reduceCx.obj K₁)
          ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K₂)) f
        exact hsum)

@[simp] theorem homComplexQEquiv_tmul (K₁ K₂ : Cx (FoamCat P K C)) (q : ℤ)
    (c : L) (f : (FoamCat.Reduced.homComplexQ K₁ K₂ q).V) (i : K₁.X.ι) (j : K₂.X.ι) :
    homComplexQEquiv K L P C K₁ K₂ q (c ⊗ₜ[K] f) i j =
      c • foamCat₀Map K L P C (f i j) := by
  change homComplexQFwd K L P C K₁ K₂ q (c ⊗ₜ[K] f) i j = _
  exact homComplexQFwd_tmul K L P C K₁ K₂ q c f i j

theorem homComplexQEquiv_d (K₁ K₂ : Cx (FoamCat P K C)) (q : ℤ)
    (x : L ⊗[K] (FoamCat.Reduced.homComplexQ K₁ K₂ q).V) :
    homComplexQEquiv K L P C K₁ K₂ q ((FoamCat.Reduced.homComplexQ K₁ K₂ q).baseChange L |>.d x) =
      (FoamCat.Reduced.homComplexQ ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q).d
        (homComplexQEquiv K L P C K₁ K₂ q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c f =>
    funext i j
    let i' : K₁.X.ι := i
    let j' : K₂.X.ι := j
    change homComplexQEquiv K L P C K₁ K₂ q
        ((FoamCat.Reduced.homComplexQ K₁ K₂ q).baseChange L |>.d (c ⊗ₜ[K] f)) i' j' =
      (FoamCat.Reduced.homComplexQ ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q).d
        (homComplexQEquiv K L P C K₁ K₂ q (c ⊗ₜ[K] f)) i' j'
    rw [GComplex.baseChange_d_tmul, homComplexQEquiv_tmul]
    have hval : ∀ a b, homComplexQEquiv K L P C K₁ K₂ q (c ⊗ₜ[K] f) a b =
        c • (foamCat₀Functor K L P C).map (f a b) :=
      fun a b => homComplexQEquiv_tmul K L P C K₁ K₂ q c f a b
    have hrhs : (FoamCat.Reduced.homComplexQ ((cxBC K L P C).obj K₁)
          ((cxBC K L P C).obj K₂) q).d
          (homComplexQEquiv K L P C K₁ K₂ q (c ⊗ₜ[K] f)) i' j' =
        (∑ t, (c • (foamCat₀Functor K L P C).map (f i' t)) ≫
            (foamCat₀Functor K L P C).map
              (((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K₂)).d t j')) -
          ∑ t, (foamCat₀Functor K L P C).map ((FoamCat₀.reduceCx.obj K₁).d i' t) ≫
            ((Int.negOnePow (K₂.deg j' - K₁.deg t) : ℤ) •
              (c • (foamCat₀Functor K L P C).map (f t j'))) := by
      change (∑ t, (homComplexQEquiv K L P C K₁ K₂ q (c ⊗ₜ[K] f) i' t) ≫
            ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₂))).d t j') -
          ∑ t, (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₁)).d i' t ≫
            ((Int.negOnePow (K₂.deg j' - K₁.deg t) : ℤ) •
              (homComplexQEquiv K L P C K₁ K₂ q (c ⊗ₜ[K] f) t j')) = _
      simp_rw [hval]
      rfl
    rw [hrhs]
    change c • (foamCat₀Functor K L P C).map
        ((∑ t, f i' t ≫ ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K₂)).d t j') -
          ∑ t, (FoamCat₀.reduceCx.obj K₁).d i' t ≫
            ((Int.negOnePow (K₂.deg j' - K₁.deg t) : ℤ) • f t j')) = _
    simp only [Functor.map_sub, Functor.map_sum, Functor.map_comp, Functor.map_zsmul,
      smul_sub, Finset.smul_sum, Linear.smul_comp, Linear.comp_smul, smul_comm c]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem homComplexQEquiv_mem_deg (K₁ K₂ : Cx (FoamCat P K C)) (q h r : ℤ)
    {x : L ⊗[K] (FoamCat.Reduced.homComplexQ K₁ K₂ q).V}
    (hx : x ∈ ((FoamCat.Reduced.homComplexQ K₁ K₂ q).baseChange L).deg h r) :
    homComplexQEquiv K L P C K₁ K₂ q x ∈
      (FoamCat.Reduced.homComplexQ ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q).deg h r := by
  rcases hx with ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact add_mem h₁ h₂
  | tmul c u =>
    obtain ⟨v, hv⟩ := u
    rw [LinearMap.baseChange_tmul]
    have hdegL : (FoamCat.Reduced.homComplexQ ((cxBC K L P C).obj K₁)
        ((cxBC K L P C).obj K₂) q).deg h r =
        if r = q then Cx.homPart (k := L) _ _ h else ⊥ := by
      simp only [FoamCat.Reduced.homComplexQ, FoamCat₀.homComplexQ, GComplex.qshift,
        Cx.homComplex₀, Cx.homBideg, sub_eq_zero]
    have hdegK : (FoamCat.Reduced.homComplexQ K₁ K₂ q).deg h r =
        if r = q then Cx.homPart (k := K) _ _ h else ⊥ := by
      simp only [FoamCat.Reduced.homComplexQ, FoamCat₀.homComplexQ, GComplex.qshift,
        Cx.homComplex₀, Cx.homBideg, sub_eq_zero]
    rw [hdegL]
    rw [hdegK] at hv
    by_cases hrq : r = q
    · rw [ite_eq_left hrq] at hv ⊢
      intro i j hij
      apply hv i j
      intro h0
      apply hij
      change homComplexQEquiv K L P C K₁ K₂ q (c ⊗ₜ[K] v) i j = 0
      rw [homComplexQEquiv_tmul, h0]
      change c • (foamCat₀Functor K L P C).map 0 = 0
      rw [Functor.map_zero, smul_zero]
    · rw [ite_eq_right hrq, Submodule.mem_bot] at hv
      rw [ite_eq_right hrq, Submodule.mem_bot]
      change homComplexQEquiv K L P C K₁ K₂ q (c ⊗ₜ[K] v) = 0
      rw [hv, TensorProduct.tmul_zero, map_zero]

theorem homComplexQEquiv_symm_mem_deg (K₁ K₂ : Cx (FoamCat P K C)) (q h r : ℤ)
    {y : (FoamCat.Reduced.homComplexQ ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q).V}
    (hy : y ∈ (FoamCat.Reduced.homComplexQ ((cxBC K L P C).obj K₁)
      ((cxBC K L P C).obj K₂) q).deg h r) :
    (homComplexQEquiv K L P C K₁ K₂ q).symm y ∈
      ((FoamCat.Reduced.homComplexQ K₁ K₂ q).baseChange L).deg h r := by
  have hdegL : (FoamCat.Reduced.homComplexQ ((cxBC K L P C).obj K₁)
      ((cxBC K L P C).obj K₂) q).deg h r =
      if r = q then Cx.homPart (k := L) _ _ h else ⊥ := by
    simp only [FoamCat.Reduced.homComplexQ, FoamCat₀.homComplexQ, GComplex.qshift,
      Cx.homComplex₀, Cx.homBideg, sub_eq_zero]
  rw [hdegL] at hy
  by_cases hrq : r = q
  · subst hrq
    rw [ite_eq_left rfl] at hy
    have hsum : y = ∑ i : K₁.X.ι, ∑ j : K₂.X.ι,
        Cx.matrixUnit (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₁))
          ((FoamCat₀.shiftCx r).obj (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₂))) i j (y i j) :=
      (Cx.sum_matrixUnit _ _ y).symm
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hyij : y i j = 0
    · have h0 : Cx.matrixUnit (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₁))
          ((FoamCat₀.shiftCx r).obj (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₂)))
          i j (y i j) = 0 := by
        rw [hyij]
        simp only [Cx.matrixUnit, Pi.single_zero]
      rw [h0, map_zero]
      exact Submodule.zero_mem _
    · have hdeg : K₂.deg j = K₁.deg i + h := hy i j hyij
      let z := (foamCat₀HomEquiv K L P C (K₁.X.X i) (FoamCat.shiftObj (K₂.X.X j) r)).symm (y i j)
      have hz : y i j = foamCat₀HomEquiv K L P C _ _ z := (LinearEquiv.apply_symm_apply _ _).symm
      rw [hz]
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        let u := Cx.matrixUnit (FoamCat₀.reduceCx.obj K₁)
          ((FoamCat₀.shiftCx r).obj (FoamCat₀.reduceCx.obj K₂)) i j x
        have hu : Cx.matrixUnit (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₁))
            ((FoamCat₀.shiftCx r).obj (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₂)))
            i j (foamCat₀HomEquiv K L P C _ _ (c ⊗ₜ[K] x)) =
            homComplexQEquiv K L P C K₁ K₂ r (c ⊗ₜ[K] u) := by
          classical
          funext a b
          rw [foamCat₀HomEquiv_tmul, homComplexQEquiv_tmul]
          by_cases ha : a = i
          · subst ha
            by_cases hb : b = j
            · subst hb
              simp only [u, Cx.matrixUnit, Pi.single_eq_same]
            · simp only [u, Cx.matrixUnit, Pi.single_eq_same, Pi.single_eq_of_ne hb, foamCat₀Map,
                Functor.map_zero, smul_zero]
          · simp only [u, Cx.matrixUnit, Pi.single_eq_of_ne ha, Pi.zero_apply, foamCat₀Map,
              Functor.map_zero, smul_zero]
        rw [hu, LinearEquiv.symm_apply_apply]
        have humem : u ∈ (FoamCat.Reduced.homComplexQ K₁ K₂ r).deg h r := by
          change u ∈ Cx.homBideg (k := K) _ _ h (r - r)
          rw [sub_self, Cx.homBideg, ite_eq_left rfl]
          have hmu := Cx.matrixUnit_homPart (k := K) (FoamCat₀.reduceCx.obj K₁)
            ((FoamCat₀.shiftCx r).obj (FoamCat₀.reduceCx.obj K₂)) i j x
          have hdh : ((FoamCat₀.shiftCx r).obj (FoamCat₀.reduceCx.obj K₂)).deg j -
              (FoamCat₀.reduceCx.obj K₁).deg i = h := by
            change K₂.deg j - K₁.deg i = h
            omega
          rwa [hdh] at hmu
        exact GComplex.tmul_mem_baseChangeDeg c humem
      | add z₁ z₂ ih₁ ih₂ =>
        have hadd : Cx.matrixUnit (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₁))
            ((FoamCat₀.shiftCx r).obj (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₂)))
            i j (foamCat₀HomEquiv K L P C _ _ (z₁ + z₂)) =
            Cx.matrixUnit (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₁))
              ((FoamCat₀.shiftCx r).obj (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₂)))
              i j (foamCat₀HomEquiv K L P C _ _ z₁) +
            Cx.matrixUnit (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₁))
              ((FoamCat₀.shiftCx r).obj (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₂)))
              i j (foamCat₀HomEquiv K L P C _ _ z₂) := by
          simp only [Cx.matrixUnit, map_add, Pi.single_add]
        rw [hadd, map_add]
        exact Submodule.add_mem _ ih₁ ih₂
  · rw [ite_eq_right hrq, Submodule.mem_bot] at hy
    rw [hy, map_zero]
    exact zero_mem _

open Classical in
/-- Underlying function embedding `homComplex K₁ K₂` into `homComplex (bcCx K₁) (bcCx K₂)`. -/
def homComplexFwdFun (K₁ K₂ : Cx (FoamCat P K C))
    (x : (FoamCat.Reduced.homComplex K₁ K₂).V) :
    (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).V :=
  let M := (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).V
  letI : Module K M := Module.compHom M (algebraMap K L)
  (DirectSum.toModule K ℤ M fun q =>
    { toFun := fun f =>
        FoamCat.Reduced.homIncl ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q
          (homComplexQEquiv K L P C K₁ K₂ q ((1 : L) ⊗ₜ[K] f))
      map_add' := fun f g => by rw [TensorProduct.tmul_add, map_add, map_add]
      map_smul' := fun a f => by
        change FoamCat.Reduced.homIncl _ _ q (homComplexQEquiv K L P C K₁ K₂ q
          ((1 : L) ⊗ₜ[K] (a • f))) =
          (algebraMap K L a) • FoamCat.Reduced.homIncl _ _ q
            (homComplexQEquiv K L P C K₁ K₂ q ((1 : L) ⊗ₜ[K] f))
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          show (algebraMap K L a) ⊗ₜ[K] f = (algebraMap K L a) • ((1 : L) ⊗ₜ[K] f) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          map_smul, map_smul] }) x

theorem homComplexFwdFun_add (K₁ K₂ : Cx (FoamCat P K C))
    (x y : (FoamCat.Reduced.homComplex K₁ K₂).V) :
    homComplexFwdFun K L P C K₁ K₂ (x + y) =
      homComplexFwdFun K L P C K₁ K₂ x + homComplexFwdFun K L P C K₁ K₂ y := by
  open Classical in
  let M := (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).V
  let _ : Module K M := Module.compHom M (algebraMap K L)
  exact map_add (DirectSum.toModule K ℤ M _) x y

theorem homComplexFwdFun_smul (K₁ K₂ : Cx (FoamCat P K C)) (a : K)
    (x : (FoamCat.Reduced.homComplex K₁ K₂).V) :
    homComplexFwdFun K L P C K₁ K₂ (a • x) =
      (algebraMap K L a) • homComplexFwdFun K L P C K₁ K₂ x := by
  open Classical in
  let M := (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).V
  let _ : Module K M := Module.compHom M (algebraMap K L)
  exact (DirectSum.toModule K ℤ M _).map_smul a x

/-- Forward `L`-linear map on full reduced Hom complexes. -/
def homComplexFwd (K₁ K₂ : Cx (FoamCat P K C)) :
    (L ⊗[K] (FoamCat.Reduced.homComplex K₁ K₂).V) →ₗ[L]
      (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).V :=
  liftToLMod (K := K) (L := L)
    (homComplexFwdFun K L P C K₁ K₂)
    (homComplexFwdFun_add K L P C K₁ K₂)
    (homComplexFwdFun_smul K L P C K₁ K₂)

open Classical in
/-- Backward `L`-linear map on full reduced Hom complexes. -/
def homComplexBwd (K₁ K₂ : Cx (FoamCat P K C)) :
    (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).V →ₗ[L]
      (L ⊗[K] (FoamCat.Reduced.homComplex K₁ K₂).V) :=
  DirectSum.toModule L ℤ _ fun q =>
    (LinearMap.baseChange L (FoamCat.Reduced.homIncl K₁ K₂ q)).comp
      (homComplexQEquiv K L P C K₁ K₂ q).symm.toLinearMap

theorem directSum_of_eq_homIncl {R' k' : Type} [CommRing R'] [CommRing k'] [Algebra k' R']
    [Invertible (2 : R')] {P' : Pigments R'} {C' : Type}
    (K₁ K₂ : Cx (FoamCat P' k' C')) (q : ℤ) (f : (FoamCat.Reduced.homComplexQ K₁ K₂ q).V)
    (inst : DecidableEq ℤ) :
    @DirectSum.of ℤ (fun i => (FoamCat₀.homComplexQ (FoamCat₀.reduceCx.obj K₁)
      (FoamCat₀.reduceCx.obj K₂) i).V) _ inst q f =
      FoamCat.Reduced.homIncl K₁ K₂ q f := by
  unfold FoamCat.Reduced.homIncl FoamCat₀.homIncl GComplex.sumIncl
  change @DirectSum.of ℤ (fun i => (FoamCat₀.homComplexQ (FoamCat₀.reduceCx.obj K₁)
      (FoamCat₀.reduceCx.obj K₂) i).V) _ inst q f =
    @DirectSum.of ℤ (fun i => (FoamCat₀.homComplexQ (FoamCat₀.reduceCx.obj K₁)
      (FoamCat₀.reduceCx.obj K₂) i).V) _ (Classical.decEq ℤ) q f
  cases Subsingleton.elim inst (Classical.decEq ℤ)
  rfl

theorem homComplexFwd_tmul_incl (K₁ K₂ : Cx (FoamCat P K C)) (q : ℤ) (c : L)
    (f : (FoamCat.Reduced.homComplexQ K₁ K₂ q).V) :
    homComplexFwd K L P C K₁ K₂ (c ⊗ₜ[K] FoamCat.Reduced.homIncl K₁ K₂ q f) =
      FoamCat.Reduced.homIncl ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q
        (homComplexQEquiv K L P C K₁ K₂ q (c ⊗ₜ[K] f)) := by
  rw [homComplexFwd, liftToLMod_tmul]
  have hfk : homComplexFwdFun K L P C K₁ K₂ (FoamCat.Reduced.homIncl K₁ K₂ q f) =
      FoamCat.Reduced.homIncl _ _ q (homComplexQEquiv K L P C K₁ K₂ q ((1 : L) ⊗ₜ[K] f)) := by
    rw [← directSum_of_eq_homIncl K₁ K₂ q f Int.instDecidableEq]
    unfold homComplexFwdFun
    let N := (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).V
    let _ : Module K N := Module.compHom N (algebraMap K L)
    exact DirectSum.toModule_lof K
      (M := fun i => (FoamCat₀.homComplexQ (FoamCat₀.reduceCx.obj K₁)
        (FoamCat₀.reduceCx.obj K₂) i).V) (N := N) q f
  rw [hfk, ← map_smul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem homComplexBwd_incl (K₁ K₂ : Cx (FoamCat P K C)) (q : ℤ)
    (g : (FoamCat.Reduced.homComplexQ ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q).V) :
    homComplexBwd K L P C K₁ K₂
        (FoamCat.Reduced.homIncl ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q g) =
      (LinearMap.baseChange L (FoamCat.Reduced.homIncl K₁ K₂ q))
        ((homComplexQEquiv K L P C K₁ K₂ q).symm g) := by
  rw [← directSum_of_eq_homIncl ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q g
    Int.instDecidableEq]
  unfold homComplexBwd
  exact DirectSum.toModule_lof L
    (M := fun i => (FoamCat₀.homComplexQ (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₁))
      (FoamCat₀.reduceCx.obj ((cxBC K L P C).obj K₂)) i).V)
    (N := L ⊗[K] (FoamCat.Reduced.homComplex K₁ K₂).V) q g

/-- `L`-linear equivalence on full reduced Hom complexes. -/
def homComplexEquiv (K₁ K₂ : Cx (FoamCat P K C)) :
    (L ⊗[K] (FoamCat.Reduced.homComplex K₁ K₂).V) ≃ₗ[L]
      (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).V := by
  refine LinearEquiv.ofLinearMap (homComplexFwd K L P C K₁ K₂)
    (homComplexBwd K L P C K₁ K₂) ?_ ?_
  · apply LinearMap.ext
    intro y
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | of q g =>
      rw [directSum_of_eq_homIncl ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q g _,
        homComplexBwd_incl]
      let z := (homComplexQEquiv K L P C K₁ K₂ q).symm g
      have hz : g = homComplexQEquiv K L P C K₁ K₂ q z := (LinearEquiv.apply_symm_apply _ _).symm
      rw [hz, LinearEquiv.symm_apply_apply]
      induction z using TensorProduct.inductionOn with
      | tmul c f => rw [LinearMap.baseChange_tmul, homComplexFwd_tmul_incl]
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul c x =>
      induction x using DirectSum.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | of q f =>
        rw [directSum_of_eq_homIncl K₁ K₂ q f _, homComplexFwd_tmul_incl, homComplexBwd_incl,
          LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]

theorem homComplexEquiv_tmul_incl (K₁ K₂ : Cx (FoamCat P K C)) (q : ℤ) (c : L)
    (f : (FoamCat.Reduced.homComplexQ K₁ K₂ q).V) :
    homComplexEquiv K L P C K₁ K₂ (c ⊗ₜ[K] FoamCat.Reduced.homIncl K₁ K₂ q f) =
      FoamCat.Reduced.homIncl ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q
        (homComplexQEquiv K L P C K₁ K₂ q (c ⊗ₜ[K] f)) :=
  homComplexFwd_tmul_incl K L P C K₁ K₂ q c f

/-- Forward bigraded chain map on reduced Hom complexes. -/
def homComplexHom (K₁ K₂ : Cx (FoamCat P K C)) :
    GComplex.Hom ((FoamCat.Reduced.homComplex K₁ K₂).baseChange L)
      (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)) where
  f := (homComplexEquiv K L P C K₁ K₂).toLinearMap
  comm := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul c x =>
      induction x using DirectSum.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | of q f =>
        rw [directSum_of_eq_homIncl K₁ K₂ q f _]
        change homComplexEquiv K L P C K₁ K₂
            (c ⊗ₜ[K] (FoamCat.Reduced.homComplex K₁ K₂).d (FoamCat.Reduced.homIncl K₁ K₂ q f)) =
          (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).d
            (homComplexEquiv K L P C K₁ K₂ (c ⊗ₜ[K] FoamCat.Reduced.homIncl K₁ K₂ q f))
        have hd1 : (FoamCat.Reduced.homComplex K₁ K₂).d (FoamCat.Reduced.homIncl K₁ K₂ q f) =
            FoamCat.Reduced.homIncl K₁ K₂ q ((FoamCat.Reduced.homComplexQ K₁ K₂ q).d f) :=
          GComplex.sum_d_incl (FoamCat.Reduced.homComplexQ K₁ K₂) q f
        have hd2 : (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁)
              ((cxBC K L P C).obj K₂)).d
            (FoamCat.Reduced.homIncl ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q
              (homComplexQEquiv K L P C K₁ K₂ q (c ⊗ₜ[K] f))) =
            FoamCat.Reduced.homIncl ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂) q
              ((FoamCat.Reduced.homComplexQ ((cxBC K L P C).obj K₁)
                ((cxBC K L P C).obj K₂) q).d
                (homComplexQEquiv K L P C K₁ K₂ q (c ⊗ₜ[K] f))) :=
          GComplex.sum_d_incl _ q _
        rw [hd1, homComplexEquiv_tmul_incl, homComplexEquiv_tmul_incl, hd2,
          ← homComplexQEquiv_d K L P C K₁ K₂ q (c ⊗ₜ[K] f), GComplex.baseChange_d_tmul]
  deg_le h r := by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      change homComplexEquiv K L P C K₁ K₂
        ((LinearMap.baseChange L ((FoamCat.Reduced.homComplex K₁ K₂).deg h r).subtype) (t₁ + t₂)) ∈
        (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).deg h r
      rw [map_add, map_add]
      exact add_mem h₁ h₂
    | tmul c u =>
      change homComplexEquiv K L P C K₁ K₂
        ((LinearMap.baseChange L ((FoamCat.Reduced.homComplex K₁ K₂).deg h r).subtype)
          (c ⊗ₜ[K] u)) ∈
        (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).deg h r
      rw [LinearMap.baseChange_tmul]
      let S : Submodule K (FoamCat.Reduced.homComplex K₁ K₂).V :=
        { carrier := {y | homComplexEquiv K L P C K₁ K₂ (c ⊗ₜ[K] y) ∈
            (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).deg h r}
          zero_mem' := by
            change homComplexEquiv K L P C K₁ K₂ (c ⊗ₜ[K] 0) ∈
              (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).deg h r
            rw [TensorProduct.tmul_zero, map_zero]
            exact zero_mem _
          add_mem' := fun {y₁ y₂} hx hy => by
            change homComplexEquiv K L P C K₁ K₂ (c ⊗ₜ[K] (y₁ + y₂)) ∈
              (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).deg h r
            rw [TensorProduct.tmul_add, map_add]
            exact add_mem hx hy
          smul_mem' := fun a y hy => by
            change homComplexEquiv K L P C K₁ K₂ (c ⊗ₜ[K] (a • y)) ∈
              (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).deg h r
            rw [← TensorProduct.smul_tmul, Algebra.smul_def,
              show ((algebraMap K L a) * c) ⊗ₜ[K] y = (algebraMap K L a) • (c ⊗ₜ[K] y) by
                rw [TensorProduct.smul_tmul', smul_eq_mul],
              map_smul]
            exact Submodule.smul_mem _ _ hy }
      have hmem : (FoamCat.Reduced.homComplex K₁ K₂).deg h r ≤ S :=
        GComplex.sum_deg_le (A := FoamCat.Reduced.homComplexQ K₁ K₂) fun q f hf => by
          change homComplexEquiv K L P C K₁ K₂ (c ⊗ₜ[K] FoamCat.Reduced.homIncl K₁ K₂ q f) ∈
            (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).deg h r
          rw [homComplexEquiv_tmul_incl]
          exact GComplex.sumIncl_mem _ q
            (homComplexQEquiv_mem_deg K L P C K₁ K₂ q h r (GComplex.tmul_mem_baseChangeDeg c hf))
      exact hmem u.property

/-- Inverse bigraded chain map on reduced Hom complexes. -/
def homComplexHomInv (K₁ K₂ : Cx (FoamCat P K C)) :
    GComplex.Hom (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂))
      ((FoamCat.Reduced.homComplex K₁ K₂).baseChange L) where
  f := (homComplexEquiv K L P C K₁ K₂).symm.toLinearMap
  comm := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := (homComplexEquiv K L P C K₁ K₂).surjective y
    change (homComplexEquiv K L P C K₁ K₂).symm
        ((FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).d
          ((homComplexHom K L P C K₁ K₂).f x)) =
      ((FoamCat.Reduced.homComplex K₁ K₂).baseChange L).d
        ((homComplexEquiv K L P C K₁ K₂).symm (homComplexEquiv K L P C K₁ K₂ x))
    rw [← (homComplexHom K L P C K₁ K₂).comm_apply x, LinearEquiv.symm_apply_apply]
    exact (homComplexEquiv K L P C K₁ K₂).symm_apply_apply _
  deg_le h r := by
    refine GComplex.sum_deg_le
      (A := FoamCat.Reduced.homComplexQ ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂))
      (S := (((FoamCat.Reduced.homComplex K₁ K₂).baseChange L).deg h r).comap
        (homComplexEquiv K L P C K₁ K₂).symm.toLinearMap) fun q g hg => ?_
    change (homComplexEquiv K L P C K₁ K₂).symm (FoamCat.Reduced.homIncl _ _ q g) ∈
      ((FoamCat.Reduced.homComplex K₁ K₂).baseChange L).deg h r
    let z := (homComplexQEquiv K L P C K₁ K₂ q).symm g
    have hz : g = homComplexQEquiv K L P C K₁ K₂ q z := (LinearEquiv.apply_symm_apply _ _).symm
    have hzmem : z ∈ ((FoamCat.Reduced.homComplexQ K₁ K₂ q).baseChange L).deg h r :=
      homComplexQEquiv_symm_mem_deg K L P C K₁ K₂ q h r hg
    have hmap : ∀ u : L ⊗[K] (FoamCat.Reduced.homComplexQ K₁ K₂ q).V,
        (homComplexEquiv K L P C K₁ K₂).symm
          (FoamCat.Reduced.homIncl _ _ q (homComplexQEquiv K L P C K₁ K₂ q u)) =
          (LinearMap.baseChange L (FoamCat.Reduced.homIncl K₁ K₂ q)) u := by
      intro u
      apply (homComplexEquiv K L P C K₁ K₂).injective
      rw [LinearEquiv.apply_symm_apply]
      induction u using TensorProduct.inductionOn with
      | tmul c f => rw [LinearMap.baseChange_tmul, homComplexEquiv_tmul_incl]
      | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [hz, hmap z]
    rcases hzmem with ⟨t, ht⟩
    rw [← ht]
    clear ht
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact add_mem h₁ h₂
    | tmul c u =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      exact GComplex.tmul_mem_baseChangeDeg c (GComplex.sumIncl_mem _ q u.property)

theorem homComplexHom_comp (K₁ K₂ K₃ : Cx (FoamCat P K C))
    (g : ((FoamCat.Reduced.homComplex K₂ K₃).baseChange L).V)
    (f : ((FoamCat.Reduced.homComplex K₁ K₂).baseChange L).V) :
    (homComplexHom K L P C K₁ K₃).f
      (((FoamCat.Reduced.homComp K₁ K₂ K₃).baseChange L).f
        ((GComplex.baseChangeTensorHom L _ _).f (g ⊗ₜ[L] f))) =
      FoamCat.Reduced.homCompL ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)
        ((cxBC K L P C).obj K₃)
        ((homComplexHom K L P C K₂ K₃).f g) ((homComplexHom K L P C K₁ K₂).f f) := by
  classical
  induction g using TensorProduct.inductionOn with
  | add g₁ g₂ ih₁ ih₂ =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, ih₁, ih₂]
  | tmul c₂ g =>
    induction f using TensorProduct.inductionOn with
    | add f₁ f₂ ih₁ ih₂ =>
      simp only [TensorProduct.tmul_add, map_add, ih₁, ih₂]
    | tmul c₁ f =>
      have hlhs : ((FoamCat.Reduced.homComp K₁ K₂ K₃).baseChange L).f
          ((GComplex.baseChangeTensorHom L _ _).f ((c₂ ⊗ₜ[K] g) ⊗ₜ[L] (c₁ ⊗ₜ[K] f))) =
          (c₂ * c₁) ⊗ₜ[K] FoamCat.Reduced.homCompL K₁ K₂ K₃ g f := by
        rw [GComplex.baseChangeTensorHom_tmul]
        exact LinearMap.baseChange_tmul _ _ _
      rw [hlhs]
      clear hlhs
      induction g using DirectSum.induction_on with
      | zero =>
        simp only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
      | add g₁ g₂ ih₁ ih₂ =>
        rw [map_add, LinearMap.add_apply, TensorProduct.tmul_add, TensorProduct.tmul_add,
          map_add, map_add, map_add, LinearMap.add_apply, ih₁, ih₂]
      | of r g' =>
        induction f using DirectSum.induction_on with
        | zero =>
          simp only [map_zero, TensorProduct.tmul_zero]
        | add f₁ f₂ ih₁ ih₂ =>
          rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
            map_add, map_add, map_add, ih₁, ih₂]
        | of q f' =>
          rw [directSum_of_eq_homIncl K₂ K₃ r g' _, directSum_of_eq_homIncl K₁ K₂ q f' _]
          change homComplexEquiv K L P C K₁ K₃ ((c₂ * c₁) ⊗ₜ[K]
              FoamCat.Reduced.homCompL K₁ K₂ K₃ (FoamCat.Reduced.homIncl K₂ K₃ r g')
                (FoamCat.Reduced.homIncl K₁ K₂ q f')) =
            FoamCat.Reduced.homCompL _ _ _
              (homComplexEquiv K L P C K₂ K₃ (c₂ ⊗ₜ[K] FoamCat.Reduced.homIncl K₂ K₃ r g'))
              (homComplexEquiv K L P C K₁ K₂ (c₁ ⊗ₜ[K] FoamCat.Reduced.homIncl K₁ K₂ q f'))
          rw [FoamCat.Reduced.homCompL_incl, homComplexEquiv_tmul_incl, homComplexEquiv_tmul_incl,
            homComplexEquiv_tmul_incl, FoamCat.Reduced.homCompL_incl]
          congr 1
          funext i j
          let i' : K₁.X.ι := i
          let j' : K₃.X.ι := j
          change homComplexQEquiv K L P C K₁ K₃ (q + r)
              ((c₂ * c₁) ⊗ₜ[K] FoamCat.Reduced.matrixCompQ K₁ K₂ K₃ q r f' g') i' j' =
            FoamCat.Reduced.matrixCompQ ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)
              ((cxBC K L P C).obj K₃) q r
              (homComplexQEquiv K L P C K₁ K₂ q (c₁ ⊗ₜ[K] f'))
              (homComplexQEquiv K L P C K₂ K₃ r (c₂ ⊗ₜ[K] g')) i' j'
          rw [homComplexQEquiv_tmul]
          dsimp only [FoamCat.Reduced.matrixCompQ, LinearMap.mk₂_apply]
          simp_rw [homComplexQEquiv_tmul]
          change (c₂ * c₁) • (foamCat₀Functor K L P C).map
              (∑ t, FoamCat₀.compQ q r (f' i' t) (g' t j')) =
            ∑ t, FoamCat₀.compQ (X := objBC K L P C (K₁.X.X i')) (Y := objBC K L P C (K₂.X.X t))
              (Z := objBC K L P C (K₃.X.X j')) q r
              (c₁ • foamCat₀Map K L P C (f' i' t)) (c₂ • foamCat₀Map K L P C (g' t j'))
          rw [Functor.map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          let t' : K₂.X.ι := t
          have hcomp := foamCat₀Map_compQ K L P C q r (f' i' t') (g' t' j')
          change (c₂ * c₁) • foamCat₀Map K L P C (FoamCat₀.compQ q r (f' i' t') (g' t' j')) = _
          rw [hcomp]
          change (c₂ * c₁) • FoamCat₀.compQL (objBC K L P C (K₁.X.X i'))
              (objBC K L P C (K₂.X.X t')) (objBC K L P C (K₃.X.X j')) q r
              (foamCat₀Map K L P C (f' i' t')) (foamCat₀Map K L P C (g' t' j')) =
            FoamCat₀.compQL (objBC K L P C (K₁.X.X i'))
              (objBC K L P C (K₂.X.X t')) (objBC K L P C (K₃.X.X j')) q r
              (c₁ • foamCat₀Map K L P C (f' i' t')) (c₂ • foamCat₀Map K L P C (g' t' j'))
          rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]

theorem homComplexHom_reducedMatrix {K₁ K₂ : Cx (FoamCat P K C)} (f : K₁.X ⟶ K₂.X) :
    (homComplexHom K L P C K₁ K₂).f ((1 : L) ⊗ₜ[K] FoamCat.Reduced.reducedMatrix K₁ K₂ f) =
      FoamCat.Reduced.reducedMatrix ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)
        ((foamCatFunctor K L P C).mapMat_.map f) := by
  change homComplexEquiv K L P C K₁ K₂
      ((1 : L) ⊗ₜ[K] (FoamCat.Reduced.reduceHom K₁ K₂).f
        (FoamCat.homIncl K₁ K₂ 0 (FoamCat.matrixAtZero K₁ K₂ f))) =
    (FoamCat.Reduced.reduceHom ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).f
      (FoamCat.homIncl _ _ 0 (FoamCat.matrixAtZero _ _ ((foamCatFunctor K L P C).mapMat_.map f)))
  rw [FoamCat.Reduced.reduceHom_incl, FoamCat.Reduced.reduceHom_incl, homComplexEquiv_tmul_incl]
  congr 1
  funext i j
  rw [homComplexQEquiv_tmul, one_smul]
  rfl

theorem homComplexHom_id (K₁ : Cx (FoamCat P K C)) :
    (homComplexHom K L P C K₁ K₁).f ((1 : L) ⊗ₜ[K] FoamCat.Reduced.homId K₁) =
      FoamCat.Reduced.homId ((cxBC K L P C).obj K₁) := by
  have hid : (foamCatFunctor K L P C).mapMat_.map (𝟙 K₁.X) = 𝟙 ((cxBC K L P C).obj K₁).X :=
    (foamCatFunctor K L P C).mapMat_.map_id K₁.X
  have h := homComplexHom_reducedMatrix K L P C (𝟙 K₁.X)
  rw [hid] at h
  exact h

/-- The dg functor comparing `(dgCatOn F).baseChange L` with `dgCatOn (bcCx ∘ F)`. -/
def dgCatOnFunctor {I : Type} (F : I → Cx (FoamCat P K C)) :
    DGCat.DGFunctor ((FoamCat.Reduced.dgCatOn F).baseChange L)
      (FoamCat.Reduced.dgCatOn fun i => (cxBC K L P C).obj (F i)) where
  obj := id
  map a b := homComplexHom K L P C (F a) (F b)
  map_id a := homComplexHom_id K L P C (F a)
  map_comp a b c f g := homComplexHom_comp K L P C (F a) (F b) (F c) g f

theorem homComplexHom_mapH_left_inv (K₁ K₂ : Cx (FoamCat P K C))
    (ξ : ((FoamCat.Reduced.homComplex K₁ K₂).baseChange L).H) :
    (homComplexHomInv K L P C K₁ K₂).mapH ((homComplexHom K L P C K₁ K₂).mapH ξ) = ξ := by
  obtain ⟨x, hx, rfl⟩ := ((FoamCat.Reduced.homComplex K₁ K₂).baseChange L).exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ ((homComplexEquiv K L P C K₁ K₂).symm_apply_apply x)

theorem homComplexHom_mapH_right_inv (K₁ K₂ : Cx (FoamCat P K C))
    (ξ : (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).H) :
    (homComplexHom K L P C K₁ K₂).mapH ((homComplexHomInv K L P C K₁ K₂).mapH ξ) = ξ := by
  obtain ⟨y, hy, rfl⟩ :=
    (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ ((homComplexEquiv K L P C K₁ K₂).apply_symm_apply y)

/-- Cohomology `L`-linear equivalence induced by `homComplexHom`. -/
def homComplexMapHEquiv (K₁ K₂ : Cx (FoamCat P K C)) :
    ((FoamCat.Reduced.homComplex K₁ K₂).baseChange L).H ≃ₗ[L]
      (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).H where
  toLinearMap := (homComplexHom K L P C K₁ K₂).mapH
  invFun := (homComplexHomInv K L P C K₁ K₂).mapH
  left_inv := homComplexHom_mapH_left_inv K L P C K₁ K₂
  right_inv := homComplexHom_mapH_right_inv K L P C K₁ K₂

theorem dgCatOnFunctor_ff {I : Type} (F : I → Cx (FoamCat P K C)) :
    (dgCatOnFunctor K L P C F).IsQuasiFullyFaithful := fun a b =>
  (homComplexMapHEquiv K L P C (F a) (F b)).bijective

/-- Cohomology equivalence `L ⊗[K] H(homComplex K₁ K₂) ≃ₗ[L] H(homComplex (bcCx K₁) (bcCx K₂))`. -/
def homComplexCohEquiv (K₁ K₂ : Cx (FoamCat P K C)) :
    (L ⊗[K] (FoamCat.Reduced.homComplex K₁ K₂).H) ≃ₗ[L]
      (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).H :=
  (GComplex.baseChangeCohEquiv L (FoamCat.Reduced.homComplex K₁ K₂)).trans
    (homComplexMapHEquiv K L P C K₁ K₂)

theorem homComplexCohEquiv_apply (K₁ K₂ : Cx (FoamCat P K C))
    (z : L ⊗[K] (FoamCat.Reduced.homComplex K₁ K₂).H) :
    homComplexCohEquiv K L P C K₁ K₂ z =
      (homComplexHom K L P C K₁ K₂).mapH
        (GComplex.baseChangeCohEquiv L (FoamCat.Reduced.homComplex K₁ K₂) z) := rfl

theorem homComplexCohEquiv_tmul_cls (K₁ K₂ : Cx (FoamCat P K C)) (c : L)
    (x : (FoamCat.Reduced.homComplex K₁ K₂).V)
    (hx : (FoamCat.Reduced.homComplex K₁ K₂).d x = 0) :
    homComplexCohEquiv K L P C K₁ K₂ (c ⊗ₜ[K] (FoamCat.Reduced.homComplex K₁ K₂).cls x hx) =
      (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).cls
        ((homComplexHom K L P C K₁ K₂).f (c ⊗ₜ[K] x))
        ((homComplexHom K L P C K₁ K₂).map_closed
          (by change c ⊗ₜ[K] (FoamCat.Reduced.homComplex K₁ K₂).d x = 0
              rw [hx, TensorProduct.tmul_zero])) := by
  rw [homComplexCohEquiv_apply, GComplex.baseChangeCohEquiv_tmul_cls, GComplex.Hom.mapH_cls]

theorem homComplexCohEquiv_map_Hdeg (K₁ K₂ : Cx (FoamCat P K C)) (h q : ℤ) :
    (LinearMap.range (((FoamCat.Reduced.homComplex K₁ K₂).Hdeg h q).subtype.baseChange L)).map
        (homComplexCohEquiv K L P C K₁ K₂).toLinearMap =
      (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).Hdeg h q := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : GComplex.baseChangeCohEquiv L _ z ∈
        ((FoamCat.Reduced.homComplex K₁ K₂).baseChange L).Hdeg h q := by
      rw [← GComplex.baseChangeCohEquiv_map_Hdeg L (FoamCat.Reduced.homComplex K₁ K₂) h q]
      exact ⟨z, hz, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, homComplexCohEquiv_apply]
    exact (homComplexHom K L P C K₁ K₂).mapH_mem_Hdeg hz'
  · intro y hy
    let u := (homComplexHomInv K L P C K₁ K₂).mapH y
    have hu : u ∈ ((FoamCat.Reduced.homComplex K₁ K₂).baseChange L).Hdeg h q :=
      (homComplexHomInv K L P C K₁ K₂).mapH_mem_Hdeg hy
    rw [← GComplex.baseChangeCohEquiv_map_Hdeg L (FoamCat.Reduced.homComplex K₁ K₂) h q] at hu
    obtain ⟨z, hz, hzu⟩ := hu
    refine ⟨z, hz, ?_⟩
    rw [LinearEquiv.coe_toLinearMap, homComplexCohEquiv_apply]
    rw [LinearEquiv.coe_toLinearMap] at hzu
    rw [hzu]
    exact homComplexHom_mapH_right_inv K L P C K₁ K₂ y

theorem homComplexCohEquiv_map_homologicalPiece (K₁ K₂ : Cx (FoamCat P K C)) (h : ℤ) :
    (LinearMap.range
      (((FoamCat.Reduced.homComplex K₁ K₂).homologicalPiece h).subtype.baseChange L)).map
        (homComplexCohEquiv K L P C K₁ K₂).toLinearMap =
      (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁)
        ((cxBC K L P C).obj K₂)).homologicalPiece h := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact add_mem h₁ h₂
    | tmul c u =>
      obtain ⟨v, hv⟩ := u
      change homComplexCohEquiv K L P C K₁ K₂ (c ⊗ₜ[K] v) ∈
        (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁)
          ((cxBC K L P C).obj K₂)).homologicalPiece h
      let S : Submodule K (FoamCat.Reduced.homComplex K₁ K₂).H :=
        { carrier := {w | homComplexCohEquiv K L P C K₁ K₂ (c ⊗ₜ[K] w) ∈
            (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁)
              ((cxBC K L P C).obj K₂)).homologicalPiece h}
          zero_mem' := by
            change homComplexCohEquiv K L P C K₁ K₂ (c ⊗ₜ[K] 0) ∈
              (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁)
                ((cxBC K L P C).obj K₂)).homologicalPiece h
            rw [TensorProduct.tmul_zero, map_zero]
            exact zero_mem _
          add_mem' := fun {w₁ w₂} hx hy => by
            change homComplexCohEquiv K L P C K₁ K₂ (c ⊗ₜ[K] (w₁ + w₂)) ∈
              (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁)
                ((cxBC K L P C).obj K₂)).homologicalPiece h
            rw [TensorProduct.tmul_add, map_add]
            exact add_mem hx hy
          smul_mem' := fun a w hw => by
            change homComplexCohEquiv K L P C K₁ K₂ (c ⊗ₜ[K] (a • w)) ∈
              (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁)
                ((cxBC K L P C).obj K₂)).homologicalPiece h
            rw [← TensorProduct.smul_tmul, Algebra.smul_def,
              show ((algebraMap K L a) * c) ⊗ₜ[K] w = (algebraMap K L a) • (c ⊗ₜ[K] w) by
                rw [TensorProduct.smul_tmul', smul_eq_mul],
              map_smul]
            exact Submodule.smul_mem _ _ hw }
      have hle : (FoamCat.Reduced.homComplex K₁ K₂).homologicalPiece h ≤ S :=
        iSup_le fun q w hw => by
          change homComplexCohEquiv K L P C K₁ K₂ (c ⊗ₜ[K] w) ∈
            (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁)
              ((cxBC K L P C).obj K₂)).homologicalPiece h
          have hmem : homComplexCohEquiv K L P C K₁ K₂ (c ⊗ₜ[K] w) ∈
              (FoamCat.Reduced.homComplex ((cxBC K L P C).obj K₁)
                ((cxBC K L P C).obj K₂)).Hdeg h q := by
            rw [← homComplexCohEquiv_map_Hdeg K L P C K₁ K₂ h q]
            exact ⟨c ⊗ₜ[K] w, ⟨c ⊗ₜ[K] ⟨w, hw⟩, rfl⟩, rfl⟩
          exact Submodule.mem_iSup_of_mem q hmem
      exact hle hv
  · refine iSup_le fun q => ?_
    rw [← homComplexCohEquiv_map_Hdeg K L P C K₁ K₂ h q]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨_, ?_, rfl⟩
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add]
      exact add_mem h₁ h₂
    | tmul c u =>
      rw [LinearMap.baseChange_tmul]
      exact ⟨c ⊗ₜ[K] ⟨u.val, Submodule.mem_iSup_of_mem q u.property⟩, rfl⟩

theorem homComplexCohEquiv_chainClass {K₁ K₂ : Cx (FoamCat P K C)} (φ : K₁ ⟶ K₂) :
    homComplexCohEquiv K L P C K₁ K₂ ((1 : L) ⊗ₜ[K] FoamCat.Reduced.chainClass φ) =
      FoamCat.Reduced.chainClass ((cxBC K L P C).map φ) := by
  rw [FoamCat.Reduced.chainClass, homComplexCohEquiv_tmul_cls]
  exact GComplex.cls_congr _ _ _ (homComplexHom_reducedMatrix K L P C φ.f)

theorem homComplexCohEquiv_shiftedChainClass {K₁ K₂ : Cx (FoamCat P K C)} (q : ℤ)
    (φ : K₁ ⟶ (FoamCat.shiftCx q).obj K₂) :
    homComplexCohEquiv K L P C K₁ K₂
        ((1 : L) ⊗ₜ[K] FoamCat.Reduced.shiftedChainClass q φ) =
      FoamCat.Reduced.shiftedChainClass q ((cxBC K L P C).map φ) := by
  rw [FoamCat.Reduced.shiftedChainClass, homComplexCohEquiv_tmul_cls]
  apply GComplex.cls_congr
  change homComplexEquiv K L P C K₁ K₂
      ((1 : L) ⊗ₜ[K] (FoamCat.Reduced.reduceHom K₁ K₂).f (FoamCat.homIncl K₁ K₂ q φ.f)) =
    (FoamCat.Reduced.reduceHom ((cxBC K L P C).obj K₁) ((cxBC K L P C).obj K₂)).f
      (FoamCat.homIncl _ _ q ((cxBC K L P C).map φ).f)
  rw [FoamCat.Reduced.reduceHom_incl, FoamCat.Reduced.reduceHom_incl, homComplexEquiv_tmul_incl]
  congr 1
  funext i j
  rw [homComplexQEquiv_tmul, one_smul]
  rfl

theorem homComplexCohEquiv_mapFromShift (vac : Cx (FoamCat P K C)) {K₁ K₂ : Cx (FoamCat P K C)}
    (q : ℤ) (φ : K₁ ⟶ (FoamCat.shiftCx q).obj K₂) (c : L)
    (x : (FoamCat.Reduced.homComplex vac K₁).H) :
    homComplexCohEquiv K L P C vac K₂
        (c ⊗ₜ[K] FoamCat.Reduced.mapFromShift vac q φ x) =
      FoamCat.Reduced.mapFromShift ((cxBC K L P C).obj vac) q ((cxBC K L P C).map φ)
        (homComplexCohEquiv K L P C vac K₁ (c ⊗ₜ[K] x)) := by
  obtain ⟨v, hv, rfl⟩ := (FoamCat.Reduced.homComplex vac K₁).exists_cls x
  rw [FoamCat.Reduced.mapFromShift, FoamCat.Reduced.shiftedChainClass, GComplex.Hom.mapH₂_cls,
    homComplexCohEquiv_tmul_cls, homComplexCohEquiv_tmul_cls, FoamCat.Reduced.mapFromShift,
    ← homComplexCohEquiv_shiftedChainClass K L P C q φ, FoamCat.Reduced.shiftedChainClass,
    homComplexCohEquiv_tmul_cls, GComplex.Hom.mapH₂_cls]
  apply GComplex.cls_congr
  have h := homComplexHom_comp K L P C vac K₁ K₂
    ((1 : L) ⊗ₜ[K] (FoamCat.Reduced.reduceHom K₁ K₂).f (FoamCat.homIncl K₁ K₂ q φ.f))
    (c ⊗ₜ[K] v)
  have hlhs : ((FoamCat.Reduced.homComp vac K₁ K₂).baseChange L).f
      ((GComplex.baseChangeTensorHom L _ _).f
        (((1 : L) ⊗ₜ[K] (FoamCat.Reduced.reduceHom K₁ K₂).f (FoamCat.homIncl K₁ K₂ q φ.f)) ⊗ₜ[L]
          (c ⊗ₜ[K] v))) =
      c ⊗ₜ[K] (FoamCat.Reduced.homComp vac K₁ K₂).f
        ((FoamCat.Reduced.reduceHom K₁ K₂).f (FoamCat.homIncl K₁ K₂ q φ.f) ⊗ₜ[K] v) := by
    rw [GComplex.baseChangeTensorHom_tmul, one_mul]
    exact LinearMap.baseChange_tmul _ _ _
  rw [hlhs] at h
  exact h

end ExoticS4.Gl2.Tangle.BaseChange
