module

public import ExoticS4.Paper.Sewing
public import ExoticS4.Paper.VacuumJointFractions
public import ExoticS4.Paper.VacuumSweepCone
public import ExoticS4.Paper.SewingWidthClasses
public import ExoticS4.Paper.SewingWidthParity
public import ExoticS4.Paper.SewingWidthValuation
public import ExoticS4.Paper.Sewing.MiddleLocalization
public import ExoticS4.Paper.NeutralSewing.RootDescent
public import ExoticS4.Lib.Gluing.SweepAlgebra.SweepDescentRealization
public import ExoticS4.Lib.Gluing.SweepAlgebra.MixedDigon

/-!
# Connecting `SweepAlgebra` to `VacuumSewing`, `SewingWidth`, and `SweepTheory`

Connects the `SweepAlgebra` modules (`SweepDescentRealization`, `WidthRegularization`,
`CapCompression`, `CyclicSweepTrace`, `SquareRootDescent`, `CollisionCompletion`, and
`MixedDigon`) directly into `ExoticS4.Paper.Sewing` (`VacuumSewing`, `ExternalPinWord`),
`ExoticS4.Paper.SewingWidth*`, `ExoticS4.Paper.VacuumJointFractions`, and
`ExoticS4.Lib.Gluing.Sweep` (`SweepTheory`):

1. **Vacuum trace algebra and `SL₂` descent on `SweepTheory` (F l.2457–2469, 2581–2619,
   3095–3145):**
   Every `SweepTheory k F G` natively yields a commutative vacuum trace `k`-algebra
   `VacTraceRing W` inside `H*(End(vacObj))` and a `SweepAlgebra.RankTwoTrace` on
   `W.Lift` whose paired trace equals `W.vacuumCoeff (W.proj g) 0`. This feeds directly into
   `SquareRootDescent` (`detRootCover`, `deckZeroSubalgebra`, localized lifts) and
   `CyclicSweepFamily.descendRankTwoTrace` (descending along `W.proj : W.Lift →* G.Word`).
2. **External pin compatibility, multi-vertex realization, and joint vacuum fractions
   (X l.1998–2024, 2130–2160, 3147–3170):**
   Connects `VacuumSewing`, `ExternalPinWord`, `MatchedPin`, and `pin.jointTest` with
   `oneColorDenominators_mem_pinDenominators` and `exists_joint_specialLinearReps_of_deckZeroPoint`,
   and discharges `JointVacuumCone` and `vacuumFractionClasses` from locally nilpotent
   perturbations of units.
3. **Width-`m` sweep regularization and `TensorInvertible` leading units → `SewingWidth*` and
   Theorem 5.A (F l.2805–2933, X l.2221–2245):**
   Discharges `SignedStringAt` (supplying `inverse` and `inverseAction`) and
   `MarkedInitialSewing.zeroIncl.QuasiIso` (`VacuumSewing.thm_5A`) directly from
   `width_regularization_paired_unit` (`TensorInvertible` stacking traces modulo lower-width
   ideals), including the general locally-nilpotent lower-width ideal case and
   `PassageCone`-chain Verdier invertibility for `SweepWidthClause.leading`.
4. **Bar-length cap compression and localization preservation on `Wini`, `Wzero`, `Wclv`, and
   middle localization (F l.3061–3079, 3155–3179, X l.3464–3530, 3751–3774):**
   Applies `FilteredBarEnd` cap-compression invertibility and localization invariance directly to
   `S.Wini`, `S.Wzero`, `S.Wclv = DGCat.barTensor S.N S.Kmod`, and `Sewing.middleLocalizationMap`
   (deriving Lemma 6.6 acyclicity), and connects `NeutralSewing.RootPresentation` descent to
   `VacuumSewing`.
5. **Separated-color collision completion and mixed-digon cone/red-lift splittings
   (F l.2153–2171, 2273–2392, 2812–2827):**
   Uses `SweepFaceGeometry.separated` to invert non-active color linear-passage pole products in
   `OrderedCompletion (X - C (G.center i))` and transfer finite-order perturbed automorphisms to
   `ModuleInverseLimit` and its ordered Laurent localization; connects `MixedDigon` commuting
   parity-reconnection idempotents, `Cx.coneSplitIso` triangle splittings, and unique red homology
   lift transfer into `VacuumSewing`.
6. **Unified `VacuumSewingSweepPackage`:**
   Bundles the canonical `SweepAlgebra` structures and direct discharge corollaries for a
   `VacuumSewing G K pin`, verifying full compatibility with `ExternalPinWord`, `MatchedPin`,
   `toClv_torusClass`, and the Theorem 5.A / Proposition 5.4 / Proposition 6.5 / Lemma 6.6 /
   Theorem 6.8 chain.
-/

@[expose] public noncomputable section

namespace ExoticS4

open CategoryTheory MonoidalCategory TensorProduct Matrix Polynomial
open ExoticS4.SweepAlgebra

/-! ## Section 1: `SweepTheory` vacuum trace algebra and `SL₂` descent -/

namespace SweepTheory

section VacuumRankTwoTrace

variable {k : Type} [Field k] {M4 : ClosedSmooth4} {o : M4.Orientation}
  {cut : Cut M4} {T : ThomModel} {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}

/-- The cohomology endomorphism ring on the vacuum object of a face theory. -/
@[instance_reducible]
def vacEndRing (F : FaceTheory k o cut T) : Ring (F.C.Hom F.vacObj F.vacObj).H :=
  DGCat.cohEndRing F.C F.vacObj

/-- The `k`-algebra structure on vacuum endomorphism cohomology. -/
@[instance_reducible]
def vacEndAlgebra (F : FaceTheory k o cut T) :
    letI := vacEndRing F
    Algebra k (F.C.Hom F.vacObj F.vacObj).H :=
  letI := vacEndRing F
  Algebra.ofModule
    (fun _ _ _ => by simp only [DGCat.cohEnd_mul, LinearMap.map_smul₂])
    (fun _ _ _ => by simp only [DGCat.cohEnd_mul, map_smul])

/-- Cohomologous vacuum cocycles define equal classes in `H*(End(vacObj))`. -/
theorem cls_eq_of_vacCohomologous {a b : (F.C.Hom F.vacObj F.vacObj).V}
    (ha : (F.C.Hom F.vacObj F.vacObj).d a = 0)
    (hb : (F.C.Hom F.vacObj F.vacObj).d b = 0)
    (h : F.VacCohomologous a b) :
    (F.C.Hom F.vacObj F.vacObj).cls a ha = (F.C.Hom F.vacObj F.vacObj).cls b hb :=
  let ⟨z, hz⟩ := h
  (F.C.Hom F.vacObj F.vacObj).cls_eq_of_sub_eq_d ha hb z hz.symm

private theorem vacMul_closed {a b : (F.C.Hom F.vacObj F.vacObj).V}
    (ha : (F.C.Hom F.vacObj F.vacObj).d a = 0)
    (hb : (F.C.Hom F.vacObj F.vacObj).d b = 0) :
    (F.C.Hom F.vacObj F.vacObj).d (F.vacMul a b) = 0 := by
  have h0 : ((F.C.Hom F.vacObj F.vacObj).tensor (F.C.Hom F.vacObj F.vacObj)).d (a ⊗ₜ[k] b) = 0 := by
    rw [GComplex.tensor_d_tmul, ha, hb, zero_tmul, tmul_zero, add_zero]
    rfl
  have h := (F.C.comp F.vacObj F.vacObj F.vacObj).comm_apply (a ⊗ₜ[k] b)
  rw [h0, map_zero] at h
  exact h.symm

private theorem cls_vacMul {a b : (F.C.Hom F.vacObj F.vacObj).V}
    (ha : (F.C.Hom F.vacObj F.vacObj).d a = 0)
    (hb : (F.C.Hom F.vacObj F.vacObj).d b = 0) :
    letI := vacEndRing F
    (F.C.Hom F.vacObj F.vacObj).cls (F.vacMul a b) (vacMul_closed ha hb) =
      (F.C.Hom F.vacObj F.vacObj).cls a ha * (F.C.Hom F.vacObj F.vacObj).cls b hb := by
  let _ := vacEndRing F
  rw [DGCat.cohEnd_mul]
  exact ((F.C.comp F.vacObj F.vacObj F.vacObj).mapH₂_cls ha hb).symm

/-- The cohomology class of the unlifted vacuum sweep `vacT g` in `H*(End(vacObj))`
(F l.2457–2467). -/
def vacTClass (W : SweepTheory k F G) (g : W.Lift) : (F.C.Hom F.vacObj F.vacObj).H :=
  (F.C.Hom F.vacObj F.vacObj).cls (W.vacT g) (W.vacT_closed g)

/-- All unlifted vacuum sweep classes pairwise commute in `H*(End(vacObj))` (F l.2460). -/
theorem vacTClass_comm (W : SweepTheory k F G) (g h : W.Lift) :
    letI := vacEndRing F
    Commute (W.vacTClass g) (W.vacTClass h) := by
  let _ := vacEndRing F
  change W.vacTClass g * W.vacTClass h = W.vacTClass h * W.vacTClass g
  unfold vacTClass
  rw [← cls_vacMul (W.vacT_closed g) (W.vacT_closed h),
    ← cls_vacMul (W.vacT_closed h) (W.vacT_closed g)]
  exact cls_eq_of_vacCohomologous _ _ (W.vacT_comm g h)

/-- The vacuum class of `vacT 1` equals `2` in `H*(End(vacObj))` (F l.2462). -/
theorem vacTClass_one (W : SweepTheory k F G) :
    letI := vacEndRing F
    W.vacTClass 1 = 2 := by
  let _ := vacEndRing F
  have h2d : (F.C.Hom F.vacObj F.vacObj).d ((2 : k) • F.C.id F.vacObj) = 0 := by
    rw [map_smul, F.C.id_closed, smul_zero]
  have h1 := cls_eq_of_vacCohomologous (W.vacT_closed 1) h2d W.vacT_one
  have h2 : (F.C.Hom F.vacObj F.vacObj).cls ((2 : k) • F.C.id F.vacObj) h2d =
      (2 : k) • (1 : (F.C.Hom F.vacObj F.vacObj).H) :=
    GComplex.cls_smul' (2 : k) (F.C.id F.vacObj) (F.C.id_closed F.vacObj)
  have h3 : (2 : k) • (1 : (F.C.Hom F.vacObj F.vacObj).H) = 2 := by
    rw [show (2 : k) = 1 + 1 by norm_num, add_smul, one_smul, one_add_one_eq_two]
  exact h1.trans (h2.trans h3)

/-- Unlifted vacuum sweep classes are conjugation invariant (F l.2457–2458). -/
theorem vacTClass_conj (W : SweepTheory k F G) (g h : W.Lift) :
    W.vacTClass (h * g * h⁻¹) = W.vacTClass g :=
  cls_eq_of_vacCohomologous (W.vacT_closed _) (W.vacT_closed _) (W.vacT_conj g h)

/-- Unlifted vacuum sweep classes are cyclically invariant (`T(ab) = T(ba)`). -/
theorem vacTClass_cyclic (W : SweepTheory k F G) (a b : W.Lift) :
    W.vacTClass (a * b) = W.vacTClass (b * a) := by
  have h := W.vacTClass_conj (b * a) a
  have hgrp : a * (b * a) * a⁻¹ = a * b := by group
  rw [hgrp] at h
  exact h

/-- Unlifted vacuum sweep classes satisfy the polarized rank-two trace identity
(F l.2461–2464). -/
theorem vacTClass_polarized (W : SweepTheory k F G) (a b c : W.Lift) :
    letI := vacEndRing F
    W.vacTClass a * W.vacTClass b * W.vacTClass c -
      W.vacTClass a * W.vacTClass (b * c) -
      W.vacTClass b * W.vacTClass (c * a) -
      W.vacTClass c * W.vacTClass (a * b) +
      W.vacTClass (a * b * c) + W.vacTClass (a * c * b) = 0 := by
  let _ := vacEndRing F
  have hab : (F.C.Hom F.vacObj F.vacObj).d (F.vacMul (W.vacT a) (W.vacT b)) = 0 :=
    vacMul_closed (W.vacT_closed a) (W.vacT_closed b)
  have habc : (F.C.Hom F.vacObj F.vacObj).d
      (F.vacMul (F.vacMul (W.vacT a) (W.vacT b)) (W.vacT c)) = 0 :=
    vacMul_closed hab (W.vacT_closed c)
  have h1 : (F.C.Hom F.vacObj F.vacObj).d (F.vacMul (W.vacT a) (W.vacT (b * c))) = 0 :=
    vacMul_closed (W.vacT_closed a) (W.vacT_closed (b * c))
  have h2 : (F.C.Hom F.vacObj F.vacObj).d (F.vacMul (W.vacT b) (W.vacT (c * a))) = 0 :=
    vacMul_closed (W.vacT_closed b) (W.vacT_closed (c * a))
  have h3 : (F.C.Hom F.vacObj F.vacObj).d (F.vacMul (W.vacT c) (W.vacT (a * b))) = 0 :=
    vacMul_closed (W.vacT_closed c) (W.vacT_closed (a * b))
  have hL0 : (F.C.Hom F.vacObj F.vacObj).d
      (F.vacMul (F.vacMul (W.vacT a) (W.vacT b)) (W.vacT c) + W.vacT (a * b * c)) = 0 := by
    rw [map_add, habc, W.vacT_closed, add_zero]
  have hL : (F.C.Hom F.vacObj F.vacObj).d
      (F.vacMul (F.vacMul (W.vacT a) (W.vacT b)) (W.vacT c) +
        W.vacT (a * b * c) + W.vacT (a * c * b)) = 0 := by
    rw [map_add, hL0, W.vacT_closed, add_zero]
  have hR0 : (F.C.Hom F.vacObj F.vacObj).d
      (F.vacMul (W.vacT a) (W.vacT (b * c)) + F.vacMul (W.vacT b) (W.vacT (c * a))) = 0 := by
    rw [map_add, h1, h2, add_zero]
  have hR : (F.C.Hom F.vacObj F.vacObj).d
      (F.vacMul (W.vacT a) (W.vacT (b * c)) + F.vacMul (W.vacT b) (W.vacT (c * a)) +
        F.vacMul (W.vacT c) (W.vacT (a * b))) = 0 := by
    rw [map_add, hR0, h3, add_zero]
  have heq := cls_eq_of_vacCohomologous hL hR (W.vacT_trace a b c)
  have hL1 : (F.C.Hom F.vacObj F.vacObj).cls
      (F.vacMul (F.vacMul (W.vacT a) (W.vacT b)) (W.vacT c) +
        W.vacT (a * b * c) + W.vacT (a * c * b)) hL =
      W.vacTClass a * W.vacTClass b * W.vacTClass c +
        W.vacTClass (a * b * c) + W.vacTClass (a * c * b) := by
    have ha1 := GComplex.cls_add' _ _ hL0 (W.vacT_closed (a * c * b))
    have ha2 := GComplex.cls_add' _ _ habc (W.vacT_closed (a * b * c))
    rw [ha1, ha2, cls_vacMul hab (W.vacT_closed c),
      cls_vacMul (W.vacT_closed a) (W.vacT_closed b)]
    rfl
  have hR1 : (F.C.Hom F.vacObj F.vacObj).cls
      (F.vacMul (W.vacT a) (W.vacT (b * c)) + F.vacMul (W.vacT b) (W.vacT (c * a)) +
        F.vacMul (W.vacT c) (W.vacT (a * b))) hR =
      W.vacTClass a * W.vacTClass (b * c) + W.vacTClass b * W.vacTClass (c * a) +
        W.vacTClass c * W.vacTClass (a * b) := by
    have hb1 := GComplex.cls_add' _ _ hR0 h3
    have hb2 := GComplex.cls_add' _ _ h1 h2
    rw [hb1, hb2, cls_vacMul (W.vacT_closed a) (W.vacT_closed (b * c)),
      cls_vacMul (W.vacT_closed b) (W.vacT_closed (c * a)),
      cls_vacMul (W.vacT_closed c) (W.vacT_closed (a * b))]
    rfl
  rw [hL1, hR1] at heq
  have hsub : W.vacTClass a * W.vacTClass b * W.vacTClass c -
      W.vacTClass a * W.vacTClass (b * c) -
      W.vacTClass b * W.vacTClass (c * a) -
      W.vacTClass c * W.vacTClass (a * b) +
      W.vacTClass (a * b * c) + W.vacTClass (a * c * b) =
      (W.vacTClass a * W.vacTClass b * W.vacTClass c +
        W.vacTClass (a * b * c) + W.vacTClass (a * c * b)) -
      (W.vacTClass a * W.vacTClass (b * c) + W.vacTClass b * W.vacTClass (c * a) +
        W.vacTClass c * W.vacTClass (a * b)) := by abel
  rw [hsub, heq, sub_self]

/-- The order-zero paired vacuum coefficient `W.vacuumCoeff (W.proj g) 0` equals the product
`W.vacTClass g * W.vacTClass g⁻¹` in `H*(End(vacObj))` (F l.2468). -/
theorem vacuumCoeff_zero_eq_vacTClass_paired (W : SweepTheory k F G) (g : W.Lift) :
    letI := vacEndRing F
    W.vacuumCoeff (W.proj g) 0 = W.vacTClass g * W.vacTClass g⁻¹ := by
  let _ := vacEndRing F
  have h1 := (W.vacValue_class (W.proj g)).symm
  have h2 := cls_eq_of_vacCohomologous (W.vacValue_closed (W.proj g))
    (vacMul_closed (W.vacT_closed g) (W.vacT_closed g⁻¹)) (W.vacValue_paired g)
  exact h1.trans (h2.trans (cls_vacMul (W.vacT_closed g) (W.vacT_closed g⁻¹)))

/-- The `k`-subalgebra of `H*(End(vacObj))` generated by the unlifted vacuum sweep classes
`W.vacTClass g` (F l.2460–2468). -/
def vacTraceSubalgebra (W : SweepTheory k F G) :
    letI := vacEndRing F
    letI := vacEndAlgebra F
    Subalgebra k (F.C.Hom F.vacObj F.vacObj).H :=
  letI := vacEndRing F
  letI := vacEndAlgebra F
  Algebra.adjoin k (Set.range W.vacTClass)

/-- The commutative `k`-algebra of unlifted vacuum sweep traces inside `H*(End(vacObj))`,
equipped with canonical `CommRing` and `Algebra k` instances (F l.2460–2468). -/
structure VacTraceRing (W : SweepTheory k F G) where
  /-- The underlying element of `W.vacTraceSubalgebra`. -/
  toSub : W.vacTraceSubalgebra

namespace VacTraceRing

variable {W : SweepTheory k F G}

@[ext]
theorem ext {a b : VacTraceRing W} (h : a.toSub = b.toSub) : a = b := by
  cases a; cases b; cases h; rfl

/-- The underlying cohomology class in `H*(End(vacObj))`. -/
def val (a : VacTraceRing W) : (F.C.Hom F.vacObj F.vacObj).H := a.toSub.val

instance : CommRing (VacTraceRing W) :=
  letI := vacEndRing F
  letI := vacEndAlgebra F
  { zero := ⟨0⟩
    one := ⟨1⟩
    add a b := ⟨a.toSub + b.toSub⟩
    neg a := ⟨-a.toSub⟩
    sub a b := ⟨a.toSub - b.toSub⟩
    mul a b := ⟨a.toSub * b.toSub⟩
    nsmul n a := ⟨n • a.toSub⟩
    zsmul z a := ⟨z • a.toSub⟩
    npow n a := ⟨a.toSub ^ n⟩
    natCast n := ⟨n⟩
    intCast z := ⟨z⟩
    add_assoc _ _ _ := ext (add_assoc _ _ _)
    zero_add _ := ext (zero_add _)
    add_zero _ := ext (add_zero _)
    add_comm _ _ := ext (add_comm _ _)
    nsmul_zero _ := ext (zero_nsmul _)
    nsmul_succ _ _ := ext (succ_nsmul _ _)
    zsmul_zero' _ := ext (zero_zsmul _)
    zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.toSub)
    zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.toSub)
    neg_add_cancel _ := ext (neg_add_cancel _)
    sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
    mul_assoc _ _ _ := ext (mul_assoc _ _ _)
    one_mul _ := ext (one_mul _)
    mul_one _ := ext (mul_one _)
    zero_mul _ := ext (zero_mul _)
    mul_zero _ := ext (mul_zero _)
    left_distrib _ _ _ := ext (left_distrib _ _ _)
    right_distrib _ _ _ := ext (right_distrib _ _ _)
    npow_zero _ := ext (pow_zero _)
    npow_succ _ _ := ext (pow_succ _ _)
    natCast_zero := ext Nat.cast_zero
    natCast_succ _ := ext (Nat.cast_succ _)
    intCast_ofNat _ := ext (Int.cast_natCast _)
    intCast_negSucc _ := ext (Int.cast_negSucc _)
    mul_comm a b := ext (Subtype.ext (SweepAlgebra.commute_adjoin (by
      rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
      exact W.vacTClass_comm g h) a.toSub.property b.toSub.property)) }

instance : Algebra k (VacTraceRing W) :=
  letI := vacEndRing F
  letI := vacEndAlgebra F
  { smul r a := ⟨r • a.toSub⟩
    algebraMap :=
      { toFun r := ⟨algebraMap k W.vacTraceSubalgebra r⟩
        map_one' := ext ((algebraMap k W.vacTraceSubalgebra).map_one)
        map_mul' x y := ext ((algebraMap k W.vacTraceSubalgebra).map_mul x y)
        map_zero' := ext ((algebraMap k W.vacTraceSubalgebra).map_zero)
        map_add' x y := ext ((algebraMap k W.vacTraceSubalgebra).map_add x y) }
    commutes' _ _ := mul_comm _ _
    smul_def' r a := ext (Algebra.smul_def r a.toSub) }

end VacTraceRing

/-- **Canonical `RankTwoTrace` on any `SweepTheory`** (F l.2457–2468, 2609–2619):
packages the unlifted vacuum sweep classes `W.vacTClass` inside the commutative `k`-algebra
`VacTraceRing W` as a `SweepAlgebra.RankTwoTrace`. -/
def vacRankTwoTrace (W : SweepTheory k F G) : RankTwoTrace W.Lift (VacTraceRing W) :=
  letI := vacEndRing F
  letI := vacEndAlgebra F
  { trace := fun g => ⟨⟨W.vacTClass g, Algebra.subset_adjoin ⟨g, rfl⟩⟩⟩
    one := VacTraceRing.ext (Subtype.ext W.vacTClass_one)
    cyclic := fun a b => VacTraceRing.ext (Subtype.ext (W.vacTClass_cyclic a b))
    polarized := fun a b c => VacTraceRing.ext (Subtype.ext (W.vacTClass_polarized a b c)) }

/-- The paired trace of `W.vacRankTwoTrace` recovers the centered order-zero paired vacuum
coefficient `W.vacuumCoeff (W.proj g) 0` on the nose (F l.2468). -/
theorem vacRankTwoTrace_pairedTrace_val (W : SweepTheory k F G) (g : W.Lift) :
    (W.vacRankTwoTrace.pairedTrace g).val = W.vacuumCoeff (W.proj g) 0 :=
  (W.vacuumCoeff_zero_eq_vacTClass_paired g).symm

/-- Over a characteristic-zero field `k`, `2` is regular (and invertible) in `VacTraceRing W`. -/
theorem vacTraceRing_two_regular [CharZero k] (W : SweepTheory k F G) :
    ∀ x : VacTraceRing W, 2 * x = 0 → x = 0 := by
  intro x hx
  have h2 : IsUnit (2 : VacTraceRing W) := by
    have h2k : IsUnit (2 : k) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using h2k.map (algebraMap k (VacTraceRing W))
  exact h2.mul_left_cancel (hx.trans (mul_zero 2).symm)

/-- **Double-cover `SL₂` realization of any `SweepTheory` vacuum point**
(F l.2581–2619, 3095–3112):
without assuming `twiceDet = 2`, every characteristic-zero field point
`ψ : VacTraceRing W →+* K` lifts to a semisimple `SL₂(AlgebraicClosure K)` representation
on the canonical square-root double cover `detRootCover` whose `PGL₂` adjoint character matches
the order-zero paired vacuum coefficient `W.vacuumCoeff (W.proj _) 0`. -/
theorem exists_specialLinearRep_on_detRootCover {K : Type*} [Field K] [CharZero K]
    (W : SweepTheory k F G) (ψ : VacTraceRing W →+* K) :
    let ιK := algebraMap K (AlgebraicClosure K)
    let T := W.vacRankTwoTrace.map (ιK.comp ψ)
    ∃ ρ : T.detRootCover →* SpecialLinearGroup (Fin 2) (AlgebraicClosure K),
      (Representation.ofGL (SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ x, (ρ x).val.trace =
        (T.detRootCoverChar x : AlgebraicClosure K) *
          ιK (ψ (W.vacRankTwoTrace.trace (T.detRootCoverProj x)))) ∧
      (∀ x, (adRep ρ).character x =
        ιK (ψ (W.vacRankTwoTrace.pairedTrace (T.detRootCoverProj x)))) := by
  intro ιK T
  obtain ⟨hdet, hsq⟩ := T.comap_detRootCover_normalize
  let T' := (T.comap T.detRootCoverProj).twist
    ((Units.coeHom (AlgebraicClosure K)).comp T.detRootCoverChar)
  obtain ⟨ρ, hss, hρ⟩ := T'.exists_specialLinearRep hdet
  refine ⟨ρ, hss, fun x => hρ x, fun x => ?_⟩
  rw [adRep_character, hρ x, hsq x]
  simp [T, RankTwoTrace.pairedTrace, RankTwoTrace.map, map_mul]

/-- **Deck-displacement-zero `SL₂` realization for a determinant-one `SweepTheory`**
(F l.2500–2619, 3095–3145):
for any deck-displacement homomorphism `δ : W.Lift →* M` and any characteristic-zero field point
`χ` of `deckZeroSubalgebra`, `χ` lifts integrally to `fullTraceAlgebra` over `AlgebraicClosure K`
preserving all pin denominators and producing a semisimple `SL₂(AlgebraicClosure K)`
representation matching all paired vacuum coefficients, `ker δ` traces, and commutator traces. -/
theorem exists_specialLinearRep_of_deckZeroPoint [CharZero k] {M K : Type*}
    [CommGroup M] [Field K] [CharZero K]
    (W : SweepTheory k F G) (hdet : ∀ g, W.vacRankTwoTrace.twiceDet g = 2)
    (δ : W.Lift →* M)
    (χ : deckZeroSubalgebra (R := k) W.vacRankTwoTrace δ →+* K) :
    let ιK := algebraMap K (AlgebraicClosure K)
    let incl :=
      (Subalgebra.inclusion
        (deckZeroSubalgebra_le_fullTraceAlgebra (R := k) W.vacRankTwoTrace δ)).toRingHom
    ∃ (ψ : fullTraceAlgebra (R := k) W.vacRankTwoTrace →+* AlgebraicClosure K)
      (ρ : W.Lift →* SpecialLinearGroup (Fin 2) (AlgebraicClosure K)),
      ψ.comp incl = ιK.comp χ ∧
      (pinDenominators ψ).comap incl = pinDenominators χ ∧
      (Representation.ofGL (SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (ρ g).val.trace =
        ψ ⟨W.vacRankTwoTrace.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩) ∧
      (∀ g, (adRep ρ).character g =
        ιK (χ ⟨W.vacRankTwoTrace.pairedTrace g,
          pairedTrace_mem_deckZeroSubalgebra W.vacRankTwoTrace δ g⟩)) ∧
      (∀ g : δ.ker, (ρ g.val).val.trace =
        ιK (χ ⟨W.vacRankTwoTrace.trace g.val,
          trace_mem_deckZeroSubalgebra_of_ker W.vacRankTwoTrace δ g.property⟩)) := by
  obtain ⟨ψ, ρ, hcomp, hpin, hss, hρ, had, hker, _⟩ :=
    W.vacRankTwoTrace.exists_specialLinearRep_of_deckZeroPoint_closure (R := k) δ
      W.vacTraceRing_two_regular hdet χ
  exact ⟨ψ, ρ, hcomp, hpin, hss, hρ, had, hker⟩

/-- **Localization-compatible deck-zero descent on `SweepTheory`** (F l.3095–3145):
inverting any submonoid `S ≤ pinDenominators χ` commutes with the integral lift to
`fullTraceAlgebra` over `AlgebraicClosure K`. -/
theorem exists_specialLinearRep_of_deckZero_localized [CharZero k] {M K : Type*}
    [CommGroup M] [Field K] [CharZero K]
    (W : SweepTheory k F G) (hdet : ∀ g, W.vacRankTwoTrace.twiceDet g = 2)
    (δ : W.Lift →* M)
    (χ : deckZeroSubalgebra (R := k) W.vacRankTwoTrace δ →+* K)
    (S : Submonoid (deckZeroSubalgebra (R := k) W.vacRankTwoTrace δ))
    (hS : S ≤ pinDenominators χ) :
    let ιK := algebraMap K (AlgebraicClosure K)
    let incl :=
      (Subalgebra.inclusion
        (deckZeroSubalgebra_le_fullTraceAlgebra (R := k) W.vacRankTwoTrace δ)).toRingHom
    let iS : Localization S →+* Localization (S.map incl) :=
      IsLocalization.map (Localization (S.map incl)) incl (Submonoid.le_comap_map S)
    let χS : Localization S →+* K :=
      IsLocalization.lift (M := S) (g := χ) fun s => isUnit_iff_ne_zero.mpr (hS s.property)
    ∃ (ψ : fullTraceAlgebra (R := k) W.vacRankTwoTrace →+* AlgebraicClosure K)
      (ψS : Localization (S.map incl) →+* AlgebraicClosure K)
      (ρ : W.Lift →* SpecialLinearGroup (Fin 2) (AlgebraicClosure K)),
      ψ.comp incl = ιK.comp χ ∧
      ψS.comp (algebraMap (fullTraceAlgebra (R := k) W.vacRankTwoTrace) _) = ψ ∧
      ψS.comp iS = ιK.comp χS ∧
      (pinDenominators ψ).comap incl = pinDenominators χ ∧
      (Representation.ofGL (SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (adRep ρ).character g =
        ιK (χS (algebraMap (deckZeroSubalgebra (R := k) W.vacRankTwoTrace δ) _
          ⟨W.vacRankTwoTrace.pairedTrace g,
            pairedTrace_mem_deckZeroSubalgebra W.vacRankTwoTrace δ g⟩))) := by
  obtain ⟨ψ, ψS, ρ, hcomp, hψS, hsq, hpin, hss, _, had⟩ :=
    W.vacRankTwoTrace.exists_specialLinearRep_of_deckZero_localized_closure (R := k) δ
      W.vacTraceRing_two_regular hdet χ S hS
  exact ⟨ψ, ψS, ρ, hcomp, hψS, hsq, hpin, hss, had⟩

/-- **Puncture-filling descent along `W.proj : W.Lift →* G.Word`** (F l.2457, 2581–2619,
3095–3145):
if a determinant-one `CyclicSkeinTrace` on `W.Lift` is invariant on fibers of `W.proj`, then
`CyclicSweepFamily.descendRankTwoTrace` descends it to `G.Word` and realizes any deck-zero
characteristic-zero field point by a semisimple `SL₂(AlgebraicClosure K)` representation of
`G.Word`. -/
theorem descend_proj_exists_specialLinearRep {A M K : Type*}
    [CommRing A] [Algebra k A] [CommGroup M] [Field K] [CharZero K]
    (W : SweepTheory k F G) (C : CyclicSkeinTrace W.Lift A)
    (hdet : ∀ g, C.detChar g = 1)
    (hinv : ∀ g₁ g₂ : W.Lift, W.proj g₁ = W.proj g₂ → C.trace g₁ = C.trace g₂)
    (δ : G.Word →* M) (h2 : ∀ x : A, 2 * x = 0 → x = 0)
    (χ : deckZeroSubalgebra (R := k)
      (CyclicSweepFamily.descendRankTwoTrace C W.proj W.proj_surjective hinv) δ →+* K) :
    let T := CyclicSweepFamily.descendRankTwoTrace C W.proj W.proj_surjective hinv
    let ιK := algebraMap K (AlgebraicClosure K)
    let incl :=
      (Subalgebra.inclusion (deckZeroSubalgebra_le_fullTraceAlgebra (R := k) T δ)).toRingHom
    ∃ (ψ : fullTraceAlgebra (R := k) T →+* AlgebraicClosure K)
      (ρ : G.Word →* SpecialLinearGroup (Fin 2) (AlgebraicClosure K)),
      ψ.comp incl = ιK.comp χ ∧
      (pinDenominators ψ).comap incl = pinDenominators χ ∧
      (Representation.ofGL (SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g : W.Lift, (adRep ρ).character (W.proj g) =
        ιK (χ ⟨C.toRankTwoTrace.pairedTrace g, by
          have heq : T.pairedTrace (W.proj g) = C.toRankTwoTrace.pairedTrace g := by
            change T.trace (W.proj g) * T.trace (W.proj g)⁻¹ = C.trace g * C.trace g⁻¹
            rw [← map_inv, CyclicSweepFamily.descendRankTwoTrace_apply,
              CyclicSweepFamily.descendRankTwoTrace_apply]
          rw [← heq]
          exact pairedTrace_mem_deckZeroSubalgebra T δ (W.proj g)⟩)) := by
  obtain ⟨ψ, ρ, hcomp, hpin, hss, _, had⟩ :=
    CyclicSweepFamily.descendRankTwoTrace_exists_specialLinearRep_of_deckZeroPoint
      (R := k) C hdet W.proj W.proj_surjective hinv δ h2 χ
  exact ⟨ψ, ρ, hcomp, hpin, hss, had⟩

end VacuumRankTwoTrace

end SweepTheory

/-! ## Section 2: `VacuumSewing` external pin compatibility, multi-vertex realization, and
joint fraction discharge -/

namespace VacuumSewing

section ExternalPinAndRealization

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}

/-- The squared-trace pin evaluation function on `ExternalPinWord K.bars` (X l.1998–2024). -/
def externalPinValues (pin : MatchedPin k K.bars) : ExternalPinWord K.bars → k :=
  fun w => (pin.ρ w.1 w.2.val).val.trace ^ 2

/-- **Compatibility of `ExternalPinWord` and `MatchedPin` with integral pin-denominator lifting**
(F l.3124–3150, X l.2014–2024, 3161–3170):
if `ev : MvPolynomial (ExternalPinWord K.bars × ℤ) ℚ →ₐ[ℚ] B` specialized at `χ : B →+* k`
matches `externalPinValues pin` at order `0` and vanishes at nonzero orders, then under any
integral lift `ψ : C →+* AlgebraicClosure k` preserving `pinDenominators`:
1. Every `f ∈ oneColorDenominators (externalPinValues pin)` evaluates to a pin denominator of `χ`
   and remains nonzero under `ψ ∘ incl`.
2. In particular, `pin.jointTest`, every rational shift `X (w, 0) - C c` (`c ≠ tr(ρ w)^2`), and
   every distinct trace difference `X (w, 0) - X (w', 0)` remain nonzero under `ψ ∘ incl`. -/
theorem externalPin_denominators_lift {B C : Type*} [CommRing B] [CommRing C] [Algebra ℚ B]
    (ev : MvPolynomial (ExternalPinWord K.bars × ℤ) ℚ →ₐ[ℚ] B)
    (χ : B →+* k) (incl : B →+* C) (ψ : C →+* AlgebraicClosure k)
    (hpin : (pinDenominators ψ).comap incl = pinDenominators χ)
    (hev : ∀ (w : ExternalPinWord K.bars) (n : ℤ),
      χ (ev (MvPolynomial.X (w, n))) = if n = 0 then externalPinValues pin w else 0) :
    (∀ f ∈ oneColorDenominators (externalPinValues pin),
      ev f ∈ pinDenominators χ ∧ ψ (incl (ev f)) ≠ 0) ∧
    (ev pin.jointTest ∈ pinDenominators χ ∧ ψ (incl (ev pin.jointTest)) ≠ 0) ∧
    (∀ (w : ExternalPinWord K.bars) (c : ℚ), (c : k) ≠ externalPinValues pin w →
      ψ (incl (ev (MvPolynomial.X (w, 0) - MvPolynomial.C c))) ≠ 0) ∧
    (∀ (w w' : ExternalPinWord K.bars),
      externalPinValues pin w ≠ externalPinValues pin w' →
      ψ (incl (ev (MvPolynomial.X (w, 0) - MvPolynomial.X (w', 0)))) ≠ 0) := by
  have hall : ∀ f ∈ oneColorDenominators (externalPinValues pin),
      ev f ∈ pinDenominators χ ∧ ψ (incl (ev f)) ≠ 0 := fun f hf =>
    oneColorDenominators_mem_pinDenominators (externalPinValues pin) ev χ incl ψ hpin hev hf
  refine ⟨hall, hall pin.jointTest pin.jointTest_mem, fun w c hc => ?_, fun w w' hne => ?_⟩
  · exact (hall _ (oneColorShift_mem (externalPinValues pin) w c hc)).2
  · exact (hall _ (oneColorTraceSub_mem (externalPinValues pin) hne)).2

/-- **Multi-vertex bar-group `SL₂` realization preserving polygon matching and `ExternalPinWord`
pin tests** (F l.3095–3150, X l.2130–2160):
for rank-two traces `T : ∀ i : Fin 3, RankTwoTrace (K.bars.H i) A` in a common commutative
`ℚ`-algebra `A` with `twiceDet = 2` and deck-displacement homomorphisms `δ i`, any
characteristic-zero `k`-point `χ` of `jointDeckZeroSubalgebra T δ` lifts integrally over
`AlgebraicClosure k` to simultaneous semisimple `SL₂(AlgebraicClosure k)` representations of all
three handle bars `K.bars.H i` such that:
- `PolygonMatched K.bars` on paired traces in `A` transfers directly to squared traces of `ρ`,
- every `ker (δ i)` ordinary trace matches `χ`, and
- every `f ∈ oneColorDenominators (externalPinValues pin)` (including `pin.jointTest`) stays
  nonzero under the lifted point `ψ`. -/
theorem exists_bar_specialLinearReps_of_deckZeroPoint
    {A : Type} [CommRing A] [Algebra ℚ A]
    {M : Fin 3 → Type*} [∀ i, CommGroup (M i)]
    (T : ∀ i : Fin 3, RankTwoTrace (K.bars.H i) A)
    (δ : ∀ i : Fin 3, K.bars.H i →* M i)
    (h2 : ∀ x : A, 2 * x = 0 → x = 0) (hdet : ∀ i g, (T i).twiceDet g = 2)
    (χ : jointDeckZeroSubalgebra (R := ℚ) T δ →+* k)
    (ev : MvPolynomial (ExternalPinWord K.bars × ℤ) ℚ →ₐ[ℚ]
      jointDeckZeroSubalgebra (R := ℚ) T δ)
    (hev : ∀ (w : ExternalPinWord K.bars) (n : ℤ),
      χ (ev (MvPolynomial.X (w, n))) = if n = 0 then externalPinValues pin w else 0)
    (tA : Fin 4 → A)
    (hpoly : PolygonMatched K.bars (fun i g => (T i).pairedTrace g) tA) :
    let ιk := algebraMap k (AlgebraicClosure k)
    let incl :=
      (Subalgebra.inclusion
        (jointDeckZeroSubalgebra_le_jointFullTraceAlgebra (R := ℚ) T δ)).toRingHom
    ∃ (ψ : jointFullTraceAlgebra (R := ℚ) T →+* AlgebraicClosure k)
      (ρ : ∀ i : Fin 3, K.bars.H i →* SpecialLinearGroup (Fin 2) (AlgebraicClosure k))
      (t' : Fin 4 → AlgebraicClosure k),
      ψ.comp incl = ιk.comp χ ∧
      (pinDenominators ψ).comap incl = pinDenominators χ ∧
      (∀ i,
        (Representation.ofGL (SpecialLinearGroup.toGL.comp (ρ i))).IsSemisimpleRepresentation) ∧
      PolygonMatched K.bars (fun i g => (ρ i g).val.trace ^ 2) t' ∧
      (∀ i (g : (δ i).ker), (ρ i g.val).val.trace =
        ιk (χ ⟨(T i).trace g.val,
          Algebra.subset_adjoin (Set.mem_iUnion.mpr
            ⟨i, ⟨[g.val], by simp [MonoidHom.mem_ker.mp g.property], by simp⟩⟩)⟩)) ∧
      (∀ f ∈ oneColorDenominators (externalPinValues pin), ψ (incl (ev f)) ≠ 0) ∧
      ψ (incl (ev pin.jointTest)) ≠ 0 := by
  intro ιk incl
  obtain ⟨ψ, ρ, hcomp, hpin, hss, _, hker, hmatch⟩ :=
    exists_joint_specialLinearReps_of_deckZeroPoint (R := ℚ) T δ h2 hdet χ
  let t' : Fin 4 → AlgebraicClosure k := fun j =>
    match j with
    | 0 => (ρ 0 (K.bars.selfA 0)).val.trace ^ 2
    | 1 => (ρ 0 (K.bars.selfB 0)).val.trace ^ 2
    | 2 => (ρ 1 (K.bars.selfA 1)).val.trace ^ 2
    | 3 => (ρ 1 (K.bars.selfB 1)).val.trace ^ 2
  have hsq_eq : ∀ i₁ i₂ (g₁ : K.bars.H i₁) (g₂ : K.bars.H i₂),
      (T i₁).pairedTrace g₁ = (T i₂).pairedTrace g₂ →
        (ρ i₁ g₁).val.trace ^ 2 = (ρ i₂ g₂).val.trace ^ 2 := fun i₁ i₂ g₁ g₂ h => by
    simpa only [adRep_character] using hmatch i₁ i₂ g₁ g₂ h
  have hpm : PolygonMatched K.bars (fun i g => (ρ i g).val.trace ^ 2) t' :=
    { p0 := ⟨rfl,
        hsq_eq 2 0 _ _ (hpoly.p0.2.1.trans hpoly.p0.1.symm),
        hsq_eq 0 0 _ _ (hpoly.p0.2.2.trans hpoly.p0.1.symm)⟩
      p1 := ⟨rfl, hsq_eq 1 0 _ _ (hpoly.p1.2.trans hpoly.p1.1.symm)⟩
      p2 := ⟨rfl, hsq_eq 2 1 _ _ (hpoly.p2.2.trans hpoly.p2.1.symm)⟩
      p3 := ⟨rfl, hsq_eq 2 1 _ _ (hpoly.p3.2.trans hpoly.p3.1.symm)⟩ }
  have hden := externalPin_denominators_lift (K := K) (pin := pin) ev χ incl ψ hpin hev
  exact ⟨ψ, ρ, t', hcomp, hpin, hss, hpm, hker, fun f hf => (hden.1 f hf).2, hden.2.1.2⟩

/-- **Joint vacuum cone discharge from a locally nilpotent perturbation of a unit**
(F l.3151–3163, X l.3161–3170):
if postcomposition by `S.jointImageCycle` on `H*(S.R.Hom S.pt S.pt)` differs from a unit `u` by a
commuting locally nilpotent endomorphism `N`, then `S.jointRepresentableCone.obj S.pt` is acyclic,
yielding `S.JointVacuumCone` and its fraction actions on `S.R`, `S.Kmod`, and `S.N`. -/
def jointVacuumConeOfUnitSubLocallyNilpotent (S : VacuumSewing G K pin)
    (u : (Module.End k (S.R.Hom S.pt S.pt).H)ˣ)
    (N : Module.End k (S.R.Hom S.pt S.pt).H)
    (hcomm : Commute (u : Module.End k (S.R.Hom S.pt S.pt).H) N)
    (hN : ∀ ξ : (S.R.Hom S.pt S.pt).H, ∃ n : ℕ, (N ^ n) ξ = 0)
    (heq : (S.R.postComp S.jointImageCycle.val.val S.jointImageCycle.val.property
      S.jointImageCycle.property S.pt).mapH = (u : Module.End k (S.R.Hom S.pt S.pt).H) - N) :
    S.JointVacuumCone := by
  have hu : IsUnit (S.R.postComp S.jointImageCycle.val.val S.jointImageCycle.val.property
      S.jointImageCycle.property S.pt).mapH := by
    rw [heq]
    exact isUnit_unit_sub u N hcomm hN
  have hqi : (S.R.postComp S.jointImageCycle.val.val S.jointImageCycle.val.property
      S.jointImageCycle.property S.pt).QuasiIso :=
    (Module.End.isUnit_iff _).mp hu
  exact S.jointVacuumConeOfAcyclic (GComplex.Hom.acyclic_cone _ hqi)

/-- If every denominator `d ∈ D` has `S.vacuumAction (map d)` differing from a unit by a commuting
locally nilpotent endomorphism on `H*(S.R.Hom S.pt S.pt)`, then every `d ∈ D` is a unit in the
vacuum cohomology ring, supplying `S.vacuumFractionClasses D` directly (F l.3155–3163). -/
def vacuumFractionClassesOfUnitSubLocallyNilpotent (S : VacuumSewing G K pin)
    (D : Submonoid (MvPolynomial (ExternalPinWord K.bars × ℤ) ℚ))
    (hD : ∀ d : D, ∃ (u : (Module.End k (S.R.Hom S.pt S.pt).H)ˣ)
      (N : Module.End k (S.R.Hom S.pt S.pt).H),
      Commute (u : Module.End k (S.R.Hom S.pt S.pt).H) N ∧
      (∀ ξ : (S.R.Hom S.pt S.pt).H, ∃ n : ℕ, (N ^ n) ξ = 0) ∧
      S.vacuumAction (MvPolynomial.map (algebraMap ℚ k) d.val) =
        (u : Module.End k (S.R.Hom S.pt S.pt).H) - N) :
    letI := DGCat.cohEndRing S.R S.pt
    Localization D →+* (S.R.Hom S.pt S.pt).H :=
  S.vacuumFractionClasses D fun d => by
    obtain ⟨u, N, hcomm, hN, heq⟩ := hD d
    exact (S.vacuumPolynomialClass_isUnit_iff d.val).mpr (heq ▸ isUnit_unit_sub u N hcomm hN)

end ExternalPinAndRealization

end VacuumSewing

/-! ## Section 3: Width-`m` sweep regularization & `TensorInvertible` leading units →
`SewingWidth*` and Theorem 5.A -/

namespace MarkedInitialSewing

section WidthRegularizationBridge

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {T : ThomModel} {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
  {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T} {S : MarkedInitialSewing Y P}

/-- Every width component of a marked tuple is even (`2 * (m / 2) = m`, X l.2025–2028). -/
theorem two_mul_div_two_widthTuple (a : S.localized.Obj) (site : S.WidthSite) :
    2 * (S.widthTuple a site / 2) = S.widthTuple a site := by
  have heven : 2 ∣ S.widthTuple a site := match site with
    | .inl (e, j) => (S.presentation a).1.two_dvd_width (S.slotIndex e) j
    | .inr ⟨f, e, j⟩ => ((S.presentation a).2 f).two_dvd_width (P.cuffIndex f e) j
  omega

/-- Width-regularization leading-unit data at a marked vertex `x` and site `site` in a
commutative symbol ring `A` acting on a module `H` (F l.2805–2933, X l.2233–2243):
packages the two balanced oriented passage sequences, `TensorInvertible` stacking traces modulo a
lower-width ideal `I (m - 2)`, and agreement with the leading symbol `faces.collar site (-m)`. -/
structure WidthRegLeadingWitness (x : S.localized.Obj) (site : S.WidthSite)
    (A : Type) [CommRing A] (E : SweepTheory k F Y)
    (B : ∀ j, SweepTheory k (P.face j) (P.geometry j))
    (faces : SignedFourFaces E B x A) where
  /-- Ambient `A`-linear monoidal category carrying the stacking traces (F l.2828–2848). -/
  Cat : Type
  [cat : Category Cat]
  [preadd : Preadditive Cat]
  [monoidal : MonoidalCategory Cat]
  [monoidalPreadd : MonoidalPreadditive Cat]
  [linear : Linear A Cat]
  [monoidalLinear : MonoidalLinear A Cat]
  /-- Identification of `End(𝟙_ Cat)` with scalars in `A`. -/
  unitScalars : UnitScalars A Cat
  /-- Monoidal lower-width ideal `J` of morphisms. -/
  monoidalIdeal : MonoidalIdeal Cat
  /-- Scalar lower-width ideal filtration `I : ℕ → Ideal A`. -/
  lowerIdeal : ℕ → Ideal A
  /-- Lower-width endomorphisms of `𝟙_ Cat` evaluate in `I (m - 2)`. -/
  idealCompat : ∀ e : 𝟙_ Cat ⟶ 𝟙_ Cat,
    monoidalIdeal.mem e → unitScalars.eval e ∈ lowerIdeal (S.widthTuple x site - 2)
  /-- Forward oriented single-pole passages of length `m / 2`. -/
  posPass : Fin (S.widthTuple x site / 2) → PoleSeries A 1
  /-- Backward oriented single-pole passages of length `m / 2`. -/
  negPass : Fin (S.widthTuple x site / 2) → PoleSeries A 1
  /-- Positive tensor-invertible object modulo `J`. -/
  Bpos : Cat
  /-- Negative tensor-invertible object modulo `J`. -/
  Bneg : Cat
  /-- Tensor-invertibility witness on `Bpos`. -/
  Tpos : TensorInvertible monoidalIdeal Bpos
  /-- Tensor-invertibility witness on `Bneg`. -/
  Tneg : TensorInvertible monoidalIdeal Bneg
  /-- Forward smoothing transition invertible modulo `J`. -/
  fpos : ModIso monoidalIdeal Bpos Bpos
  /-- Backward smoothing transition invertible modulo `J`. -/
  fneg : ModIso monoidalIdeal Bneg Bneg
  /-- Forward leading product matches the stacking trace modulo `I (m - 2)`. -/
  posCone : (∏ j : Fin (S.widthTuple x site / 2), (posPass j).leading) -
    unitScalars.eval (Tpos.stackTrace fpos.hom) ∈ lowerIdeal (S.widthTuple x site - 2)
  /-- Backward leading product matches the stacking trace modulo `I (m - 2)`. -/
  negCone : (∏ j : Fin (S.widthTuple x site / 2), (negPass j).leading) -
    unitScalars.eval (Tneg.stackTrace fneg.hom) ∈ lowerIdeal (S.widthTuple x site - 2)
  /-- The signed collar leading symbol agrees with the paired balanced sweep leading coefficient
  modulo `I (m - 2)`. -/
  collarMatchesLeading :
    faces.collar site (-(S.widthTuple x site : ℤ)) -
      (PoleSeries.pairedBalancedSweep (S.two_mul_div_two_widthTuple x site)
        (PoleSeries.finProd posPass) (PoleSeries.finProd negPass)).leading ∈
      lowerIdeal (S.widthTuple x site - 2)

attribute [instance] WidthRegLeadingWitness.cat WidthRegLeadingWitness.preadd
  WidthRegLeadingWitness.monoidal WidthRegLeadingWitness.monoidalPreadd
  WidthRegLeadingWitness.linear WidthRegLeadingWitness.monoidalLinear

/-- From a `WidthRegLeadingWitness`, the signed collar leading symbol
`faces.collar site (-m)` is a unit modulo `W.lowerIdeal (m - 2)` (F l.2805–2933). -/
theorem WidthRegLeadingWitness.collar_leading_isUnit_mod {x : S.localized.Obj}
    {site : S.WidthSite} {A : Type} [CommRing A] {E : SweepTheory k F Y}
    {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)}
    {faces : SignedFourFaces E B x A}
    (W : WidthRegLeadingWitness (S := S) x site A E B faces) :
    IsUnit (Ideal.Quotient.mk (W.lowerIdeal (S.widthTuple x site - 2))
      (faces.collar site (-(S.widthTuple x site : ℤ)))) := by
  have hposU : IsUnit (Ideal.Quotient.mk (W.lowerIdeal (S.widthTuple x site - 2))
      (PoleSeries.finProd W.posPass).leading) := by
    refine isUnit_mod_of_sub_mem (W.lowerIdeal (S.widthTuple x site - 2))
      (W.Tpos.stackTrace_isUnit_mod W.unitScalars
        (W.lowerIdeal (S.widthTuple x site - 2)) W.idealCompat W.fpos) ?_
    simpa only [PoleSeries.leading_finProd] using W.posCone
  have hnegU : IsUnit (Ideal.Quotient.mk (W.lowerIdeal (S.widthTuple x site - 2))
      (PoleSeries.finProd W.negPass).leading) := by
    refine isUnit_mod_of_sub_mem (W.lowerIdeal (S.widthTuple x site - 2))
      (W.Tneg.stackTrace_isUnit_mod W.unitScalars
        (W.lowerIdeal (S.widthTuple x site - 2)) W.idealCompat W.fneg) ?_
    simpa only [PoleSeries.leading_finProd] using W.negCone
  have hpaired := pairedBalancedSweep_leading_isUnit_mod W.lowerIdeal
    (S.two_mul_div_two_widthTuple x site)
    (PoleSeries.finProd W.posPass) (PoleSeries.finProd W.negPass) hposU hnegU
  exact isUnit_mod_of_sub_mem (W.lowerIdeal (S.widthTuple x site - 2))
    hpaired W.collarMatchesLeading

/-- **Direct construction of `SignedStringAt` from `WidthRegularization`**
(F l.2805–2933, X l.2233–2243):
whenever a `WidthRegLeadingWitness` has `W.lowerIdeal (m - 2)` annihilating the string coefficient
module `H`, the inverse symbol `inverse` and `inverseAction` fields of `SignedStringAt` are
discharged automatically by `width_regularization_paired_unit`. -/
def SignedStringAt.ofWidthRegularization {x : S.localized.Obj} {site : S.WidthSite}
    {A : Type} [CommRing A] {H : ModuleCat.{0} A} {E : SweepTheory k F Y}
    {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)}
    (faces : SignedFourFaces E B x A)
    (W : WidthRegLeadingWitness (S := S) x site A E B faces)
    (hAnn : ∀ r ∈ W.lowerIdeal (S.widthTuple x site - 2), ∀ z : H, r • z = 0)
    (exterior : ∀ r ∈ faces.exterior.ideal, ∀ z : H, ∃ d : ℕ, r ^ d • z = 0)
    (pages : ∀ j, ∀ r ∈ (faces.page j).ideal, ∀ z : H, ∃ d : ℕ, r ^ d • z = 0)
    (pinned : ∀ q ∈ Module.support A H, faces.exterior.ideal ≤ q.asIdeal →
      (∀ j, (faces.page j).ideal ≤ q.asIdeal) →
      Nonempty (Characters.MatchedCoordinateRing.PinSeriesReading pin.toMatchedPinData
        (faces.collar site) q.asIdeal)) :
    SignedStringAt x site A H E B := by
  have hu := W.collar_leading_isUnit_mod
  let u := hu.unit
  let inv : A := Classical.choose (Ideal.Quotient.mk_surjective u.inv)
  have hinv_mk : Ideal.Quotient.mk (W.lowerIdeal (S.widthTuple x site - 2)) inv = u.inv :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective u.inv)
  have hmem : faces.collar site (-(S.widthTuple x site : ℤ)) * inv - 1 ∈
      W.lowerIdeal (S.widthTuple x site - 2) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_mul, map_one, hinv_mk, ← hu.unit_spec, u.val_inv, sub_self]
  exact
    { faces := faces
      exterior := exterior
      pages := pages
      inverse := inv
      inverseAction := fun z => hAnn _ hmem z
      pinned := pinned }

/-- Empty support and `Subsingleton` from a locally nilpotent lower-width ideal and pin series
(F l.2805–2933, X l.2205–2243):
even when `W.lowerIdeal (m - 2)` acts only *locally nilpotently* (rather than strictly by zero)
on a string module `H` at a positive-width site `0 < S.widthTuple x site`, combining
`WidthRegLeadingWitness` with `PinSeriesReading` and `pin.affineRigid` forces
`Module.support A H = ∅` and `Subsingleton H`. -/
theorem subsingleton_of_widthReg_locallyNilpotent {x : S.localized.Obj} {site : S.WidthSite}
    {A : Type} [CommRing A] {H : ModuleCat.{0} A} {E : SweepTheory k F Y}
    {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)}
    (hpos : 0 < S.widthTuple x site)
    (faces : SignedFourFaces E B x A)
    (W : WidthRegLeadingWitness (S := S) x site A E B faces)
    (hNil : W.lowerIdeal (S.widthTuple x site - 2) ≤ nilScalarIdeal A H)
    (exterior : ∀ r ∈ faces.exterior.ideal, ∀ z : H, ∃ d : ℕ, r ^ d • z = 0)
    (pages : ∀ j, ∀ r ∈ (faces.page j).ideal, ∀ z : H, ∃ d : ℕ, r ^ d • z = 0)
    (pinned : ∀ q ∈ Module.support A H, faces.exterior.ideal ≤ q.asIdeal →
      (∀ j, (faces.page j).ideal ≤ q.asIdeal) →
      Nonempty (Characters.MatchedCoordinateRing.PinSeriesReading pin.toMatchedPinData
        (faces.collar site) q.asIdeal)) :
    Module.support A H = ∅ ∧ Subsingleton H := by
  have hsup : Module.support A H = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hu := W.collar_leading_isUnit_mod
    obtain ⟨u, hu_eq⟩ := hu
    obtain ⟨inv, hinv⟩ := Ideal.Quotient.mk_surjective u.inv
    have hmem : faces.collar site (-(S.widthTuple x site : ℤ)) * inv - 1 ∈
        W.lowerIdeal (S.widthTuple x site - 2) := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_mul, map_one, hinv, ← hu_eq, u.val_inv, sub_self]
    have hinv_nil : ∀ z : H, ∃ d : ℕ,
        (faces.collar site (-(S.widthTuple x site : ℤ)) * inv - 1) ^ d • z = 0 := by
      intro z
      obtain ⟨d, hd⟩ := hNil hmem z
      exact ⟨d, by simpa only [← map_pow, Module.algebraMap_end_apply] using hd⟩
    have ext : faces.exterior.ideal ≤ q.asIdeal := fun r hr =>
      mem_of_mem_support_of_locallyNilpotent (exterior r hr) hq
    have pg : ∀ j, (faces.page j).ideal ≤ q.asIdeal := fun j r hr =>
      mem_of_mem_support_of_locallyNilpotent (pages j r hr) hq
    have hinv_q : faces.collar site (-(S.widthTuple x site : ℤ)) * inv - 1 ∈ q.asIdeal :=
      mem_of_mem_support_of_locallyNilpotent hinv_nil hq
    exact DGCat.DGFunctor.no_prime_of_signed_leading hpos (faces.collar site) inv q
      faces.exterior.ideal (fun j => (faces.page j).ideal) ext pg
      (fun he hp e he0 => let ⟨D⟩ := pinned q hq he hp; D.mem_of_neg pin.affineRigid he0) hinv_q
  exact ⟨hsup, (Module.support_eq_empty_iff (R := A)).mp hsup⟩

/-- **Acyclicity of a `GeometricWidthQuotient` from width regularization on fixed-string classes**
(F l.2805–2933, 3022–3041, X l.2224–2244):
combines `GeometricWidthQuotient.acyclic_of_fixedString` with
`subsingleton_of_widthReg_locallyNilpotent`, requiring only local nilpotence of the lower-width
ideal on each surviving fixed-string subgroup. -/
theorem GeometricWidthQuotient.acyclic_of_widthRegularization {n : ℕ}
    (V : S.GeometricWidthQuotient n) (site : S.WidthSite)
    (E : SweepTheory k F Y) (B : ∀ j, SweepTheory k (P.face j) (P.geometry j))
    (hw : ∀ x : S.localized.Obj, S.widthIndex x = n + 1 → 0 < S.widthTuple x site)
    {symbols : DGCat k} (ρ : DGCat.DGFunctor symbols V.target.cohomologyCategory)
    (hρ : DGCat.RelativeString.DisjointVertices symbols)
    (surj : Function.Surjective ρ.obj)
    (A : ∀ i : ℕ, (Fin (i + 1) → symbols.Obj) → CommRingCat.{0})
    [∀ i s, Module (A i s) (fixedStringClasses V ρ hρ s)]
    (wit : ∀ i (s : Fin (i + 1) → symbols.Obj) (x : (S.tupleStage (n + 1)).Obj),
      ρ.obj (s (Fin.last i)) = V.projection.obj x → S.widthIndex x.val = n + 1 →
      ∃ (faces : SignedFourFaces E B x.val (A i s))
        (W : WidthRegLeadingWitness (S := S) x.val site (A i s) E B faces),
        W.lowerIdeal (S.widthTuple x.val site - 2) ≤
          nilScalarIdeal (A i s) (ModuleCat.of (A i s) (fixedStringClasses V ρ hρ s)) ∧
        (∀ r ∈ faces.exterior.ideal, ∀ z : fixedStringClasses V ρ hρ s, ∃ d : ℕ, r ^ d • z = 0) ∧
        (∀ j, ∀ r ∈ (faces.page j).ideal,
          ∀ z : fixedStringClasses V ρ hρ s, ∃ d : ℕ, r ^ d • z = 0) ∧
        (∀ q ∈ Module.support (A i s) (ModuleCat.of (A i s) (fixedStringClasses V ρ hρ s)),
          faces.exterior.ideal ≤ q.asIdeal →
          (∀ j, (faces.page j).ideal ≤ q.asIdeal) →
          Nonempty (Characters.MatchedCoordinateRing.PinSeriesReading pin.toMatchedPinData
            (faces.collar site) q.asIdeal))) :
    (DGCat.barTensor V.pos V.neg).Acyclic :=
  V.acyclic_of_fixedString ρ hρ surj fun i s x hx hwx => by
    obtain ⟨faces, W, hNil, hext, hpg, hpin⟩ := wit i s x hx hwx
    exact (subsingleton_of_widthReg_locallyNilpotent (hw x.val hwx) faces W hNil hext hpg hpin).2

/-- **Direct Theorem 5.A discharge from width regularization at occupied positive width tuples**
(F l.2805–2933, X l.2034–2035, 2221–2245):
if at every occupied successor tuple `n + 1`, some positive site admits a
`GeometricWidthQuotient n` whose fixed-string modules carry a `WidthRegLeadingWitness` with
locally nilpotent lower-width ideal and pin series evaluations, then `S.zeroIncl.QuasiIso`. -/
theorem zeroIncl_quasiIso_of_widthRegularization (E : SweepTheory k F Y)
    (B : ∀ j, SweepTheory k (P.face j) (P.geometry j))
    (tests : ∀ n (a : S.localized.Obj), S.widthIndex a = n + 1 →
      ∃ (site : S.WidthSite) (V : S.GeometricWidthQuotient n)
        (symbols : DGCat k) (ρ : DGCat.DGFunctor symbols V.target.cohomologyCategory)
        (hρ : DGCat.RelativeString.DisjointVertices symbols),
        0 < S.widthTuple a site ∧
        Function.Surjective ρ.obj ∧
        ∃ (A : ∀ i : ℕ, (Fin (i + 1) → symbols.Obj) → CommRingCat.{0})
          (_ : ∀ i s, Module (A i s) (fixedStringClasses V ρ hρ s)),
          ∀ i (s : Fin (i + 1) → symbols.Obj) (x : (S.tupleStage (n + 1)).Obj),
            ρ.obj (s (Fin.last i)) = V.projection.obj x → S.widthIndex x.val = n + 1 →
            ∃ (faces : SignedFourFaces E B x.val (A i s))
              (W : WidthRegLeadingWitness (S := S) x.val site (A i s) E B faces),
              W.lowerIdeal (S.widthTuple x.val site - 2) ≤
                nilScalarIdeal (A i s) (ModuleCat.of (A i s) (fixedStringClasses V ρ hρ s)) ∧
              (∀ r ∈ faces.exterior.ideal,
                ∀ z : fixedStringClasses V ρ hρ s, ∃ d : ℕ, r ^ d • z = 0) ∧
              (∀ j, ∀ r ∈ (faces.page j).ideal,
                ∀ z : fixedStringClasses V ρ hρ s, ∃ d : ℕ, r ^ d • z = 0) ∧
              (∀ q ∈ Module.support (A i s) (ModuleCat.of (A i s) (fixedStringClasses V ρ hρ s)),
                faces.exterior.ideal ≤ q.asIdeal →
                (∀ j, (faces.page j).ideal ≤ q.asIdeal) →
                Nonempty (Characters.MatchedCoordinateRing.PinSeriesReading pin.toMatchedPinData
                  (faces.collar site) q.asIdeal))) :
    S.zeroIncl.QuasiIso := by
  apply S.zeroIncl_quasiIso_of_tupleSteps
  intro n
  by_cases occ : ∃ a, S.widthIndex a = n + 1
  · obtain ⟨a, ha⟩ := occ
    obtain ⟨site, V, symbols, ρ, hρ, hpos, surj, A, instMod, wit⟩ := tests n a ha
    have hw : ∀ x : S.localized.Obj, S.widthIndex x = n + 1 → 0 < S.widthTuple x site :=
      fun x hx =>
        (congrFun (S.widthTuple_eq_of_widthIndex_eq (hx.trans ha.symm)) site).symm ▸ hpos
    exact V.step_quasiIso (V.acyclic_of_widthRegularization site E B hw ρ hρ surj A wit)
  · exact DGCat.fullBarMap_quasiIso_of_iff _ _ _ fun a =>
      ⟨fun h => h.trans (Nat.le_succ n), fun h =>
        Nat.le_of_lt_succ (lt_of_le_of_ne h fun he => occ ⟨a, he⟩)⟩

omit [CharZero k] in
/-- **Verdier-quotient `SweepWidthClause.leading` discharge via `PassageCone` transition chains**
(F l.2491–2496, 2864–2927):
given a triangulated placement `place : HomotopyCategory C (.up ℤ) ⥤ page.Cat` into a
`SweepPerfectPage`, any finite chain of `PassageCone.upper` transitions whose mixed corners land in
`Strict.LowerWidth.thick (page.generators G₀ p t i)` maps into `(Strict.LowerWidth.thick ...).trW`.
-/
theorem placed_passageCone_chain_mem_trW
    {M4 : ClosedSmooth4} {o : M4.Orientation} {cut : Cut M4} {T₀ : ThomModel}
    {F₀ : FaceTheory k o cut T₀} {G₀ : SweepFaceGeometry F₀}
    {C : Type} [Category C] [Preadditive C] [Limits.HasZeroObject C] [Limits.HasBinaryBiproducts C]
    (page : SweepPerfectPage (F := F₀))
    (place : HomotopyCategory C (ComplexShape.up ℤ) ⥤ page.Cat)
    [place.CommShift ℤ] [place.IsTriangulated]
    (p : G₀.geometry.AdaptedPresentation) (t : Fin G₀.geometry.numCuts)
    (i : Fin G₀.geometry.numColors)
    {m : ℕ} {Z : Fin (m + 1) → CochainComplex C ℤ}
    (f : ∀ j : Fin m, Z j.castSucc ⟶ Z j.succ)
    (hstep : ∀ j : Fin m, ∃ (A B D E : CochainComplex C ℤ)
      (v : A ⟶ D) (w : B ⟶ E) (a : A ⟶ B) (b : D ⟶ E)
      (H : Homotopy (v ≫ b) (a ≫ w))
      (e₁ : Z j.castSucc ≅ CochainComplex.mappingCone w)
      (e₂ : CochainComplex.mappingCone (a⟦(1 : ℤ)⟧') ≅ Z j.succ),
      f j = e₁.hom ≫ PassageCone.upper H ≫ e₂.hom ∧
        (Strict.LowerWidth.thick (page.generators G₀ p t i))
          (place.obj ((HomotopyCategory.quotient C (.up ℤ)).obj A)) ∧
        (Strict.LowerWidth.thick (page.generators G₀ p t i))
          (place.obj ((HomotopyCategory.quotient C (.up ℤ)).obj E))) :
    (Strict.LowerWidth.thick (page.generators G₀ p t i)).trW
      (place.map ((HomotopyCategory.quotient C (.up ℤ)).map (chainComp f))) := by
  let Q : ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ)) :=
    fun Y => Strict.LowerWidth.thick (page.generators G₀ p t i) (place.obj Y)
  have hQ : (Strict.LowerWidth.thick Q).trW
      ((HomotopyCategory.quotient C (.up ℤ)).map (chainComp f)) :=
    passageCone_chain_mem_trW (Strict.LowerWidth.thick Q) f fun j => by
      obtain ⟨A, B, D, E, v, w, a, b, H, e₁, e₂, hfj, hA, hE⟩ := hstep j
      exact ⟨A, B, D, E, v, w, a, b, H, e₁, e₂, hfj,
        Strict.LowerWidth.le_thick Q _ hA, Strict.LowerWidth.le_thick Q _ hE⟩
  exact Strict.LowerWidth.map_thick_trW place Q (page.generators G₀ p t i) (fun _ hY => hY) _ hQ

end WidthRegularizationBridge

end MarkedInitialSewing

/-! ## Section 4: Bar-length cap compression, localization invariance, neutral root descent,
and Lemma 6.6 acyclicity -/

section BarCapCompressionWiring

variable {k : Type} [Field k]

/-- **Universal bar-acyclicity criterion**: if a `k`-linear endomorphism of `H*(barTensor M L)` is
simultaneously a unit (e.g. from a width-regularized `FilteredBarEnd`) and locally nilpotent
(e.g. from pin regularity / cap relations), then `barTensor M L` is acyclic. -/
theorem barTensor_acyclic_of_isUnit_and_locallyNilpotent {C : DGCat k}
    {M : C.RightModule} {L : C.LeftModule}
    (f : Module.End k (DGCat.barTensor M L).H)
    (hu : IsUnit f) (hnil : ∀ ξ : (DGCat.barTensor M L).H, ∃ n : ℕ, (f ^ n) ξ = 0) :
    (DGCat.barTensor M L).Acyclic := by
  intro ξ
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨n, hn⟩ := hnil ξ
  have h1 : ((u⁻¹ ^ n : (Module.End k (DGCat.barTensor M L).H)ˣ).val) ((u.val ^ n) ξ) = 0 := by
    rw [hn, map_zero]
  have h2 : (u⁻¹ ^ n : (Module.End k (DGCat.barTensor M L).H)ˣ).val * (u.val ^ n) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
  calc ξ = (1 : Module.End k (DGCat.barTensor M L).H) ξ := rfl
    _ = ((u⁻¹ ^ n : (Module.End k (DGCat.barTensor M L).H)ˣ).val * (u.val ^ n)) ξ := by rw [h2]
    _ = ((u⁻¹ ^ n : (Module.End k (DGCat.barTensor M L).H)ˣ).val) ((u.val ^ n) ξ) := rfl
    _ = 0 := h1

/-- **Acyclicity of a bar complex from a width-regularized `FilteredBarEnd` with locally
nilpotent total cohomology action** (F l.2805–2933, 3061–3079, 3155–3179). -/
theorem barTensor_acyclic_of_filteredBarEnd_pairedBalancedSweep {C : DGCat k}
    {M : C.RightModule} {L : C.LeftModule}
    (Φ : FilteredBarEnd M L) (I : ℕ → Ideal k) {m : ℕ} (hm : 2 * (m / 2) = m)
    (pos neg : PoleSeries k (m / 2))
    (hpos : IsUnit (Ideal.Quotient.mk (I (m - 2)) pos.leading))
    (hneg : IsUnit (Ideal.Quotient.mk (I (m - 2)) neg.leading))
    (hI : I (m - 2) ≤ nilScalarIdeal k (DGCat.barTensor M L).H)
    (hgr : ∀ n, Φ.associatedGradedMapH n =
      algebraMap k (Module.End k (barAssociatedGraded M L n).H)
        (PoleSeries.pairedBalancedSweep hm pos neg).leading)
    (hnil : ∀ ξ : (DGCat.barTensor M L).H, ∃ d : ℕ, (Φ.mapH ^ d) ξ = 0) :
    (DGCat.barTensor M L).Acyclic :=
  barTensor_acyclic_of_isUnit_and_locallyNilpotent Φ.mapH
    (Φ.isUnit_mapH_of_pairedBalancedSweep I hm pos neg hpos hneg hI hgr).1 hnil

/-- **Lemma 6.6 (`Sewing.middleLocalizationMap`) discharge via bar-length cap compression and
width regularization** (F l.2805–2933, 3061–3079, X l.3464–3530):
if the paired middle cofiber `barTensor M (P.tensorLeft (j.relativeCofiber.tensorLeft L))` carries
a `FilteredBarEnd` whose associated graded action matches a width-regularized leading unit modulo
a locally nilpotent ideal `I (m - 2)` and whose total cohomology action is locally nilpotent, then
`Sewing.middleLocalizationMap j M P L` is a quasi-isomorphism. -/
theorem middleLocalization_quasiIso_of_filteredBarEnd_widthUnit
    {A Aa D : DGCat k} (j : DGCat.DGFunctor A Aa)
    (M : D.RightModule) (P : Strict.Bimodule A D) (L : A.LeftModule)
    (Φ : FilteredBarEnd M (P.tensorLeft (j.relativeCofiber.tensorLeft L)))
    (I : ℕ → Ideal k) {m : ℕ} (hm : 2 * (m / 2) = m)
    (pos neg : PoleSeries k (m / 2))
    (hpos : IsUnit (Ideal.Quotient.mk (I (m - 2)) pos.leading))
    (hneg : IsUnit (Ideal.Quotient.mk (I (m - 2)) neg.leading))
    (hI : I (m - 2) ≤ nilScalarIdeal k
      (DGCat.barTensor M (P.tensorLeft (j.relativeCofiber.tensorLeft L))).H)
    (hgr : ∀ n, Φ.associatedGradedMapH n =
      algebraMap k (Module.End k
        (barAssociatedGraded M (P.tensorLeft (j.relativeCofiber.tensorLeft L)) n).H)
        (PoleSeries.pairedBalancedSweep hm pos neg).leading)
    (hnil : ∀ ξ : (DGCat.barTensor M (P.tensorLeft (j.relativeCofiber.tensorLeft L))).H,
      ∃ d : ℕ, (Φ.mapH ^ d) ξ = 0) :
    (Sewing.middleLocalizationMap j M P L).QuasiIso :=
  (Sewing.middleLocalization_quasiIso_iff j M P L).mpr
    (barTensor_acyclic_of_filteredBarEnd_pairedBalancedSweep Φ I hm pos neg hpos hneg hI hgr hnil)

namespace VacuumSewing

variable [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} (S : VacuumSewing G K pin)

/-- **Cap-compression invertibility and localization transfer on `S.Wini`**
(F l.2920–2933, 3061–3079, 3161–3176, X l.2023–2038):
for any two pairwise-commuting families of filtered bar endomorphisms `Φ₁, Φ₂` on
`S.Wini = DGCat.barTensor S.initialSewing.pos S.initialSewing.neg` agreeing on associated graded
cohomology `H*(F_n / F_{n-1})`, every multivariate polynomial `p` evaluated at a unit modulo a
locally nilpotent ideal `I` acts invertibly and bijectively through both `Φ₁` and `Φ₂`, and
localizing `H*(barTensor S.initialSewing.pos S.initialSewing.neg)` at any multiplicative set `D`
yields canonically isomorphic `InsertionAlg`-modules. -/
theorem Wini_capCompression_transfer {ι : Type*}
    {Φ₁ Φ₂ : ι → FilteredBarEnd S.initialSewing.pos S.initialSewing.neg}
    (hcomm : PairwiseCommuting Φ₁ Φ₂)
    (hgr : ∀ i n, (Φ₁ i).associatedGradedMapH n = (Φ₂ i).associatedGradedMapH n)
    (I : Ideal k)
    (hI : I ≤ nilScalarIdeal k (DGCat.barTensor S.initialSewing.pos S.initialSewing.neg).H)
    (p : MvPolynomial ι k) (c : k) (hc : IsUnit (Ideal.Quotient.mk I c))
    (hp₁ : evalBarEndLeft hcomm p =
      algebraMap k (Module.End k (DGCat.barTensor S.initialSewing.pos S.initialSewing.neg).H) c)
    (D : Submonoid (MvPolynomial ι k)) :
    IsUnit (evalBarEndLeft hcomm p) ∧
    IsUnit (evalBarEndRight hcomm p) ∧
    Function.Bijective (evalBarEndRight hcomm p) ∧
    Nonempty (LocalizedModule (D.map (evalInsertionLeft hcomm).toMonoidHom)
        (DGCat.barTensor S.initialSewing.pos S.initialSewing.neg).H
      ≃ₗ[InsertionAlg Φ₁ Φ₂ hcomm]
      LocalizedModule (D.map (evalInsertionRight hcomm).toMonoidHom)
        (DGCat.barTensor S.initialSewing.pos S.initialSewing.neg).H) :=
  width_unit_cap_compression_transfer hcomm hgr I hI p c hc hp₁ D

/-- **Cap-compression invertibility and localization transfer on the cleaved complex
`S.Wclv = N ⊗^L_R K`** (F l.2920–2933, 3061–3079, 3161–3176, X l.3739–3774). -/
theorem Wclv_capCompression_transfer {ι : Type*}
    {Φ₁ Φ₂ : ι → FilteredBarEnd S.N S.Kmod}
    (hcomm : PairwiseCommuting Φ₁ Φ₂)
    (hgr : ∀ i n, (Φ₁ i).associatedGradedMapH n = (Φ₂ i).associatedGradedMapH n)
    (I : Ideal k) (hI : I ≤ nilScalarIdeal k S.Wclv.H)
    (p : MvPolynomial ι k) (c : k) (hc : IsUnit (Ideal.Quotient.mk I c))
    (hp₁ : evalBarEndLeft hcomm p = algebraMap k (Module.End k S.Wclv.H) c)
    (D : Submonoid (MvPolynomial ι k)) :
    IsUnit (evalBarEndLeft hcomm p) ∧
    IsUnit (evalBarEndRight hcomm p) ∧
    Function.Bijective (evalBarEndRight hcomm p) ∧
    Nonempty (LocalizedModule (D.map (evalInsertionLeft hcomm).toMonoidHom) S.Wclv.H
      ≃ₗ[InsertionAlg Φ₁ Φ₂ hcomm]
      LocalizedModule (D.map (evalInsertionRight hcomm).toMonoidHom) S.Wclv.H) :=
  width_unit_cap_compression_transfer hcomm hgr I hI p c hc hp₁ D

/-- **Automatic `oneColorDenominators`-locality of `S.Wclv`** (F l.3061–3079, 3155–3179):
if a pairwise-commuting family `Φ` of filtered bar endomorphisms on `S.Wclv = N ⊗^L_R K` indexed
by `ExternalPinWord K.bars × ℤ` agrees on every associated graded layer `H*(F_n / F_{n-1})` with
the pin values `externalPinValues pin` at order `0` and `0` at nonzero orders, then `S.Wclv.H` is
already local at the image of `oneColorDenominators (externalPinValues pin)` (including
`pin.jointTest`). -/
def wclvLocalizedEquivSelfOfOneColorPin
    (Φ : ExternalPinWord K.bars × ℤ → FilteredBarEnd S.N S.Kmod)
    (hΦ : ∀ i j, Commute (Φ i).mapH (Φ j).mapH)
    (hgr : ∀ (w : ExternalPinWord K.bars) (n : ℤ) (m : ℕ),
      (Φ (w, n)).associatedGradedMapH m =
        algebraMap k (Module.End k (barAssociatedGraded S.N S.Kmod m).H)
          (if n = 0 then externalPinValues pin w else 0)) :
    let c : ExternalPinWord K.bars × ℤ → k :=
      fun wn => if wn.2 = 0 then externalPinValues pin wn.1 else 0
    let hcomm := pairwiseCommuting_with_scalar Φ c hΦ
    let D := (oneColorDenominators (externalPinValues pin)).map
      (MvPolynomial.map (algebraMap ℚ k)).toMonoidHom
    S.Wclv.H ≃ₗ[InsertionAlg Φ (fun i => FilteredBarEnd.scalar S.N S.Kmod (c i)) hcomm]
      LocalizedModule (D.map (evalInsertionLeft hcomm).toMonoidHom) S.Wclv.H := by
  intro c hcomm D
  refine localizedBarCohomologyEquivSelf Φ c hcomm (fun ⟨w, n⟩ m => hgr w n m)
    ⊥ (fun r hr => by
      rw [Ideal.mem_bot.mp hr]
      exact fun ξ => ⟨1, by simp⟩) D ?_
  rintro _ ⟨f, hf, rfl⟩
  change IsUnit (Ideal.Quotient.mk (⊥ : Ideal k)
    (MvPolynomial.eval c (MvPolynomial.map (algebraMap ℚ k) f)))
  have hval : MvPolynomial.eval c (MvPolynomial.map (algebraMap ℚ k) f) =
      oneColorPin (externalPinValues pin) f := by
    rw [MvPolynomial.eval_map]
    rfl
  rw [hval]
  have hne : oneColorPin (externalPinValues pin) f ≠ 0 := hf.2
  have hu : IsUnit (oneColorPin (externalPinValues pin) f) := isUnit_iff_ne_zero.mpr hne
  exact hu.map (Ideal.Quotient.mk (⊥ : Ideal k))

/-- **Neutral root descent in `VacuumSewing`** (X l.3046–3070; F l.3398–3416, 3469–3486):
over a characteristic-zero field `k` (`IsUnit (2 : k)`), any `RootPresentation` of
`S.rootedSewing` over a base complex `C` identifies `C` quasi-isomorphically with `S.W`,
transferring every marked cap/torus class through `S.proj0`, `S.prop_5_4`, `S.prop_6_5`,
`S.undoLocMid`, and `S.vert` to `S.Wclv`. -/
theorem rootPresentation_descent_quasiIso {Sring : Type} [CommRing Sring] [Algebra k Sring]
    [DecidableEq S.rootedSewing.PageCut]
    {D : S.rootedSewing.PageCut ⊕ Fin 4 → k}
    (Rext : MultiRootExt k Sring D) (C : GComplex k)
    (P : S.rootedSewing.RootPresentation Rext C) :
    Function.Bijective P.descent.f ∧ P.descent.QuasiIso ∧ GComplex.QuasiIsomorphic C S.W := by
  have h2 : IsUnit (2 : k) := isUnit_iff_ne_zero.mpr (by norm_num)
  exact ⟨P.descent_bijective h2, P.descent_quasiIso h2, P.quasiIsomorphic h2⟩

end VacuumSewing

end BarCapCompressionWiring

/-! ## Section 5: Separated-color collision completion and mixed-digon cone/red-lift splittings -/

section CollisionAndMixedDigon

variable {k : Type} [Field k] [CharZero k]

section SweepFaceCollisions

variable {M4 : ClosedSmooth4} {o : M4.Orientation} {cut : Cut M4} {T : ThomModel}
  {F : FaceTheory k o cut T} (G : SweepFaceGeometry F)

omit [CharZero k] in
/-- **Separated-color passage pole invertibility on `SweepFaceGeometry`**
(F l.2153–2171, 2491–2499, 2812–2824):
for an active color `i`, any finite list of `LinearPassage`s whose centers belong to other colors
`j ≠ i` has invertible pole product in `OrderedCompletion (X - C (G.center i))`, directly from
`G.separated`. -/
theorem SweepFaceGeometry.otherColorPassages_isUnit (i : Fin G.geometry.numColors)
    (passages : List (LinearPassage G.WeightRing (OrderedCompletion (X - C (G.center i)))))
    (hother : ∀ p ∈ passages, ∃ j : Fin G.geometry.numColors, j ≠ i ∧ p.center = G.center j) :
    IsUnit (algebraMap G.WeightRing[X] (OrderedCompletion (X - C (G.center i)))
      (passages.map (fun p => X - C p.center)).prod) :=
  linearPassage_listProd_isUnit_of_separated (G.center i) passages fun p hp => by
    obtain ⟨j, hji, hcj⟩ := hother p hp
    rw [hcj]
    exact G.separated i j hji.symm

omit [CharZero k] in
/-- **Unregularized composite recovery for separated-color passages on `SweepFaceGeometry`**
(F l.2153–2171, 2491–2499, 2812–2824). -/
theorem SweepFaceGeometry.otherColorPassages_op_eq (i : Fin G.geometry.numColors)
    (passages : List (LinearPassage G.WeightRing (OrderedCompletion (X - C (G.center i)))))
    (hother : ∀ p ∈ passages, ∃ j : Fin G.geometry.numColors, j ≠ i ∧ p.center = G.center j) :
    let u := (G.otherColorPassages_isUnit i passages hother).unit
    (passages.map (·.op)).prod = (↑u⁻¹ : OrderedCompletion (X - C (G.center i))) *
      (passages.map (·.numerator)).prod :=
  linearPassage_listProd_op_eq_of_separated (G.center i) passages fun p hp => by
    obtain ⟨j, hji, hcj⟩ := hother p hp
    rw [hcj]
    exact G.separated i j hji.symm

omit [CharZero k] in
/-- **Finite-order seam collision inverse-limit transfer for separated colors**
(F l.2153–2171, 2920–2933, 3161–3176):
for distinct colors `i ≠ j` on `G`, any compatible inverse system `(M, tM)` of
`G.WeightRing[X]`-modules annihilated by `(X - C (G.center i)) ^ n` at level `n` with a compatible
family of endomorphisms differing from `X - C (G.center j)` by a locally nilpotent perturbation
induces canonical `G.WeightRing[X]`-linear automorphisms on both `ModuleInverseLimit M tM` and its
`(X - C (G.center i))`-localized ordered Laurent module. -/
def SweepFaceGeometry.separatedColorInverseLimitEquivs (i j : Fin G.geometry.numColors)
    (hij : i ≠ j)
    {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module G.WeightRing[X] (M n)]
    (tM : ∀ n, M (n + 1) →ₗ[G.WeightRing[X]] M n)
    (hpow : ∀ n (x : M n), (X - C (G.center i)) ^ n • x = 0)
    (φ : ∀ n, Module.End G.WeightRing[X] (M n))
    (hcompat : ∀ n (x : M (n + 1)), tM n (φ (n + 1) x) = φ n (tM n x))
    (hpert : ∀ n (x : M n), ∃ d : ℕ,
      (((algebraMap G.WeightRing[X] (Module.End G.WeightRing[X] (M n))
        (X - C (G.center j)) - φ n) ^ d) x) = 0) :
    (ModuleInverseLimit M tM ≃ₗ[G.WeightRing[X]] ModuleInverseLimit M tM) ×
    (LocalizedModule (Submonoid.powers (X - C (G.center i))) (ModuleInverseLimit M tM)
      ≃ₗ[G.WeightRing[X]]
      LocalizedModule (Submonoid.powers (X - C (G.center i))) (ModuleInverseLimit M tM)) :=
  moduleInverseLimitEquivsOfCoprimePerturbation tM
    (isCoprime_X_sub_C (G.separated i j hij)) hpow φ hcompat hpert

end SweepFaceCollisions

section MixedDigonWiring

/-- Over any characteristic-zero field `k`, `2` is automatically invertible for red homology lift
transfer (`MixedDigon`, F l.2371–2392). -/
@[instance_reducible]
def invertibleTwoOfCharZero (k : Type*) [Field k] [CharZero k] : Invertible (2 : k) :=
  invertibleOfNonzero (by norm_num)

/-- **Unique red homology lift and reorientation/reconnection transfer on any `k`-module**
(F l.2371–2392) specialized to the characteristic-zero ground field `k` of `VacuumSewing`. -/
theorem charZero_red_lift_transfer {H : Type*} [AddCommGroup H] [Module k H]
    (b b₁ b₂ c δ : H) :
    (∃! r : H, b + (r + r) = 0) ∧
    (∀ r r', b + (r + r) = 0 → (b - (c + c)) + (r' + r') = 0 → r' = r + c) ∧
    (∀ r r', b + (r + r) = 0 → (-b) + (r' + r') = 0 → r' = -r) ∧
    (∀ r₁ r₂ rTotal, b₁ + (r₁ + r₁) = 0 → b₂ + (r₂ + r₂) = 0 →
      (b₁ + b₂) + (rTotal + rTotal) = 0 →
      rTotal = r₁ + r₂ ∧
      (b₁ - (δ + δ)) + ((r₁ + δ) + (r₁ + δ)) = 0 ∧
      (b₂ + (δ + δ)) + ((r₂ - δ) + (r₂ - δ)) = 0) := by
  let _ : Invertible (2 : k) := invertibleTwoOfCharZero k
  exact ⟨red_correction_existsUnique k b,
    fun r r' => red_reorientation_transfer k b c r r',
    fun r r' => red_full_reversal_transfer k b r r',
    fun r₁ r₂ rTotal => red_reconnection_transfer k b₁ b₂ r₁ r₂ rTotal δ⟩

omit [CharZero k] in
/-- **Commuting digon parity-reconnection idempotents in any dg cohomology endomorphism ring**
(e.g. `S.R.Hom S.pt S.pt`, `S.eval.face.C.Hom vacObj vacObj`, or `Module.End k S.Wclv.H`;
F l.2302–2327, 2371–2392). -/
theorem cohEnd_commuting_digon_reconnection {C : DGCat k} (a : C.Obj)
    {pPos pNeg qPos qNeg : (C.Hom a a).H}
    (hpPos : letI := DGCat.cohEndRing C a; IsIdempotentElem pPos)
    (hpNeg : letI := DGCat.cohEndRing C a; IsIdempotentElem pNeg)
    (hpOrth₁ : letI := DGCat.cohEndRing C a; pPos * pNeg = 0)
    (hpOrth₂ : letI := DGCat.cohEndRing C a; pNeg * pPos = 0)
    (hpSum : letI := DGCat.cohEndRing C a; pPos + pNeg = 1)
    (hqPos : letI := DGCat.cohEndRing C a; IsIdempotentElem qPos)
    (hqNeg : letI := DGCat.cohEndRing C a; IsIdempotentElem qNeg)
    (hqOrth₁ : letI := DGCat.cohEndRing C a; qPos * qNeg = 0)
    (hqOrth₂ : letI := DGCat.cohEndRing C a; qNeg * qPos = 0)
    (hqSum : letI := DGCat.cohEndRing C a; qPos + qNeg = 1)
    (hcomm : letI := DGCat.cohEndRing C a; Commute pPos qPos) :
    letI := DGCat.cohEndRing C a
    let ePP := pPos * qPos
    let ePN := pPos * qNeg
    let eNP := pNeg * qPos
    let eNN := pNeg * qNeg
    IsIdempotentElem ePP ∧ IsIdempotentElem ePN ∧
      IsIdempotentElem eNP ∧ IsIdempotentElem eNN ∧
      ePP + ePN + eNP + eNN = 1 ∧
      IsIdempotentElem (ePP + eNN) ∧ IsIdempotentElem (ePN + eNP) ∧
      (ePP + eNN) * (ePN + eNP) = 0 ∧ (ePN + eNP) * (ePP + eNN) = 0 ∧
      (ePP + eNN) + (ePN + eNP) = 1 :=
  letI := DGCat.cohEndRing C a
  commuting_digon_reconnection hpPos hpNeg hpOrth₁ hpOrth₂ hpSum
    hqPos hqNeg hqOrth₁ hqOrth₂ hqSum hcomm

omit [CharZero k] in
/-- **Mixed-digon cone splitting and contractibility reduction inside any `DiagramContext`**
(F l.2280–2335):
for any chain map `φ` between two bare-circle digon complexes plugged into contexts `H₁, H₂`
commuting with the digon projectors, `Cx.cone φ` splits as the direct sum of the cones on the two
shifted summands compatibly with the exact triangle, and `Cx.cone φ` is contractible iff both
shifted summand cones are contractible. -/
theorem diagramContext_digon_cone_reduction {R : Type} [CommRing R] [Invertible (2 : R)]
    [Algebra k R] {P : Gl2.Pigments R} {C₁ C₂ D : Type}
    (H₁ : Gl2.Tangle.DiagramContext P k C₁ D) (H₂ : Gl2.Tangle.DiagramContext P k C₂ D)
    (X₁ : Gl2.Tangle.FoamCat P k C₁) (X₂ : Gl2.Tangle.FoamCat P k C₂)
    (cup₁ dot₁ cap₁ cup₂ dot₂ cap₂ : k)
    (hs₁ : cup₁ * dot₁ * cap₁ = 1) (hs₂ : cup₂ * dot₂ * cap₂ = 1)
    (φ : (H₁.plug (.flat X₁.circleObject)).complex ⟶
      (H₂.plug (.flat X₂.circleObject)).complex)
    (hcomm : (H₁.digonSplitting X₁ cup₁ dot₁ cap₁ hs₁).pPos ≫ φ =
      φ ≫ (H₂.digonSplitting X₂ cup₂ dot₂ cap₂ hs₂).pPos) :
    let S₁ := H₁.digonSplitting X₁ cup₁ dot₁ cap₁ hs₁
    let S₂ := H₂.digonSplitting X₂ cup₂ dot₂ cap₂ hs₂
    Nonempty (Gl2.Tangle.Cx.cone φ ≅
      Gl2.Tangle.Cx.directSum
        (Gl2.Tangle.Cx.cone (S₁.mapPos S₂ φ))
        (Gl2.Tangle.Cx.cone (S₁.mapNeg S₂ φ))) ∧
    (Gl2.Tangle.Cx.Contractible (Gl2.Tangle.Cx.cone φ) ↔
      Gl2.Tangle.Cx.Contractible (Gl2.Tangle.Cx.cone (S₁.mapPos S₂ φ)) ∧
      Gl2.Tangle.Cx.Contractible (Gl2.Tangle.Cx.cone (S₁.mapNeg S₂ φ))) :=
  ⟨⟨Gl2.Tangle.Cx.coneSplitIso (H₁.digonSplitting X₁ cup₁ dot₁ cap₁ hs₁)
      (H₂.digonSplitting X₂ cup₂ dot₂ cap₂ hs₂) φ hcomm⟩,
   Gl2.Tangle.Cx.cone_contractible_iff (H₁.digonSplitting X₁ cup₁ dot₁ cap₁ hs₁)
      (H₂.digonSplitting X₂ cup₂ dot₂ cap₂ hs₂) φ hcomm⟩

end MixedDigonWiring

end CollisionAndMixedDigon

/-! ## Section 6: Unified `VacuumSewingSweepPackage` and direct discharge theorems -/

namespace VacuumSewing

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}

/-- Combined `SweepAlgebra` comparison data for a `VacuumSewing G K pin`:
collects the canonical vacuum trace `k`-algebra `VacTraceRing S.sweeps` and `RankTwoTrace` on
`S.sweeps.Lift`, its compatibility with `S.sweeps.vacuumCoeff`, `ExternalPinWord K.bars`,
`MatchedPin k K.bars`, the bar-length cohomology filtrations on `S.Wini` and `S.Wclv`, the
invertibility of `2` for red-lift transfer and root descent, and the Theorem 5.A / Theorem 6.8
comparisons. -/
structure VacuumSewingSweepPackage (S : VacuumSewing G K pin) where
  /-- Canonical rank-two trace on `S.sweeps.Lift` valued in `SweepTheory.VacTraceRing S.sweeps`. -/
  vacTrace : RankTwoTrace S.sweeps.Lift (SweepTheory.VacTraceRing S.sweeps)
  /-- Paired trace recovers the centered order-zero paired vacuum coefficient. -/
  paired_eq_vacuumCoeff : ∀ g : S.sweeps.Lift,
    (vacTrace.pairedTrace g).val = S.sweeps.vacuumCoeff (S.sweeps.proj g) 0
  /-- Exhaustive bar-length cohomology filtration on `S.Wini`. -/
  winiFiltration : LengthFiltration (R := k) S.Wini.H
  /-- Exhaustive bar-length cohomology filtration on `S.Wclv = N ⊗^L_R K`. -/
  wclvFiltration : LengthFiltration (R := k) S.Wclv.H
  /-- `pin.jointTest` belongs to `oneColorDenominators (externalPinValues pin)`. -/
  jointTest_mem_pin : pin.jointTest ∈ oneColorDenominators (externalPinValues pin)
  /-- Invertibility of `2` in `k` for red homology lift transfer and neutral root descent. -/
  two_isUnit : IsUnit (2 : k)
  /-- Width-zero comparison (Theorem 5.A). -/
  widthZero_qi : S.zeroIncl.QuasiIso
  /-- Cleaved torus-pair comparison `H V(X) → H W^clv` (Node G.1 / Theorem 6.8). -/
  torus_to_clv : ∀ j : ℕ,
    S.toClv (S.eval.torusClass (K.cap 0) j) =
      DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j) S.kO_closed S.kO_deg

/-- Canonical constructor of `VacuumSewingSweepPackage S` requiring no extra assumptions beyond
`S : VacuumSewing G K pin`. -/
def sweepPackage (S : VacuumSewing G K pin) : VacuumSewingSweepPackage S where
  vacTrace := S.sweeps.vacRankTwoTrace
  paired_eq_vacuumCoeff := S.sweeps.vacRankTwoTrace_pairedTrace_val
  winiFiltration := barCohomologyFiltration S.initialSewing.pos S.initialSewing.neg
  wclvFiltration := barCohomologyFiltration S.N S.Kmod
  jointTest_mem_pin := pin.jointTest_mem
  two_isUnit := isUnit_iff_ne_zero.mpr (by norm_num)
  widthZero_qi := S.thm_5A
  torus_to_clv := S.toClv_torusClass

/-- Conditional Theorem 5.A and `toClv` torus-class transport derived from
`WidthRegularization` (F l.2805–2933, X l.2034–2035, 2221–2245, 8162–8171):
given a `VacuumSewing` whose `initialSewing` carries width-regularized leading-unit witnesses
at occupied positive tuples (without even using `S.signedWidthTests`), we obtain an independent
proof `h5A : S.zeroIncl.QuasiIso` and verify that the resulting `H V(X) → H W^clv` composite
sends `S.eval.torusClass (K.cap 0) j` to `DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO ...`. -/
theorem thm_5A_and_toClv_of_widthRegularization (S : VacuumSewing G K pin)
    (B : ∀ j, SweepTheory k (S.pageMarking.face j) (S.pageMarking.geometry j))
    (tests : ∀ n (a : S.initialSewing.localized.Obj), S.initialSewing.widthIndex a = n + 1 →
      ∃ (site : S.initialSewing.WidthSite)
        (V : S.initialSewing.GeometricWidthQuotient n)
        (symbols : DGCat k)
        (ρ : DGCat.DGFunctor symbols V.target.cohomologyCategory)
        (hρ : DGCat.RelativeString.DisjointVertices symbols),
        0 < S.initialSewing.widthTuple a site ∧
        Function.Surjective ρ.obj ∧
        ∃ (A : ∀ i : ℕ, (Fin (i + 1) → symbols.Obj) → CommRingCat.{0})
          (_ : ∀ i s, Module (A i s) (MarkedInitialSewing.fixedStringClasses V ρ hρ s)),
          ∀ i (s : Fin (i + 1) → symbols.Obj) (x : (S.initialSewing.tupleStage (n + 1)).Obj),
            ρ.obj (s (Fin.last i)) = V.projection.obj x →
            S.initialSewing.widthIndex x.val = n + 1 →
            ∃ (faces : MarkedInitialSewing.SignedFourFaces S.sweeps B x.val (A i s))
              (W : MarkedInitialSewing.WidthRegLeadingWitness (S := S.initialSewing)
                x.val site (A i s) S.sweeps B faces),
              W.lowerIdeal (S.initialSewing.widthTuple x.val site - 2) ≤
                nilScalarIdeal (A i s)
                  (ModuleCat.of (A i s) (MarkedInitialSewing.fixedStringClasses V ρ hρ s)) ∧
              (∀ r ∈ faces.exterior.ideal,
                ∀ z : MarkedInitialSewing.fixedStringClasses V ρ hρ s,
                  ∃ d : ℕ, r ^ d • z = 0) ∧
              (∀ j, ∀ r ∈ (faces.page j).ideal,
                ∀ z : MarkedInitialSewing.fixedStringClasses V ρ hρ s,
                  ∃ d : ℕ, r ^ d • z = 0) ∧
              (∀ q ∈ Module.support (A i s)
                  (ModuleCat.of (A i s) (MarkedInitialSewing.fixedStringClasses V ρ hρ s)),
                faces.exterior.ideal ≤ q.asIdeal →
                (∀ j, (faces.page j).ideal ≤ q.asIdeal) →
                Nonempty (Characters.MatchedCoordinateRing.PinSeriesReading pin.toMatchedPinData
                  (faces.collar site) q.asIdeal))) :
    ∃ h5A : S.zeroIncl.QuasiIso, ∀ j : ℕ,
      (S.vert ∘ₗ S.proj0.mapH ∘ₗ S.zeroToW.mapH ∘ₗ
        (LinearEquiv.ofBijective S.zeroIncl.mapH h5A).symm.toLinearMap ∘ₗ S.toIni.mapH)
        (S.eval.torusClass (K.cap 0) j) =
      DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j)
        S.kO_closed S.kO_deg := by
  have h5A : S.zeroIncl.QuasiIso :=
    MarkedInitialSewing.zeroIncl_quasiIso_of_widthRegularization S.sweeps B tests
  refine ⟨h5A, fun j => ?_⟩
  have h : (LinearEquiv.ofBijective S.zeroIncl.mapH h5A).symm
      (S.toIni.mapH (S.eval.torusClass (K.cap 0) j)) = S.torusZero j := by
    rw [LinearEquiv.symm_apply_eq]
    exact (S.torus_width_zero j).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h]
  exact S.vert_torus j

end VacuumSewing

end ExoticS4
