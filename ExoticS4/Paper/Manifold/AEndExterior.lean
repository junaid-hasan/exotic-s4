module

public import ExoticS4.Paper.Manifold.AEndRegularLoops
public import ExoticS4.Paper.Manifold.CoreWinding

/-!
# The stationary exterior of the regular A-end orbit

Beyond the support of both slit twists, the original bundle is a product.
The far part of the framed A-end chart factors through this product with
its original base coordinate (X l.469–504, 525–535).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

/-- A common stationary exterior of the two original transition maps. -/
abbrev StationaryExteriorFiber := {f : ℂ // 4 < ‖f - 1‖}

private theorem exterior_notMem {f : ℂ} (hf : 4 < ‖f - 1‖) : f ∉ punctures := by
  rintro (rfl | rfl | rfl) <;> norm_num at hf

private theorem exterior_pw {f : ℂ} (hf : 4 < ‖f - 1‖) (w : ℂ) : pw (-1) w f = f := by
  have hb := norm_sub_le f (1 : ℂ)
  rw [norm_one] at hb
  have hc := norm_add_le (f - 2) (1 : ℂ)
  rw [show f - 2 + 1 = f - 1 by ring, norm_one] at hc
  have hb' : (2 : ℝ) ^ 2 ≤ Complex.normSq (f - 0) := by
    rw [sub_zero, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg f]
  have hc' : (2 : ℝ) ^ 2 ≤ Complex.normSq (f - 2) := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (f - 2)]
  simp [pw, halfTwist_of_outer (-1) hb', fullTwist_of_outer 1 hc']

private def exteriorPoint (p : ℂ × ℂ) : BundleSpace := by
  classical
  exact if p.2 ∈ baseA then ptA p else ptB p

private theorem exteriorPoint_A {p : ℂ × ℂ} (h : p.2 ∈ baseA) :
    exteriorPoint p = ptA p := by simp [exteriorPoint, h]

private theorem exteriorPoint_B {p : ℂ × ℂ} (hf : 4 < ‖p.1 - 1‖) (hb : p.2 ∈ baseB) :
    exteriorPoint p = ptB p := by
  by_cases ha : p.2 ∈ baseA
  · exact (exteriorPoint_A ha).trans (ptA_eq_ptB_of_fixed (exterior_notMem hf)
      (mem_baseA_and_baseB.mp ⟨ha, hb⟩) (exterior_pw hf _))
  · simp [exteriorPoint, ha]

/-- Include the exterior product into the actual slit bundle. -/
def stationaryExteriorMap : C(StationaryExteriorFiber × ↥PantsShear.pants, BundleSpace) := by
  let U : Set (StationaryExteriorFiber × ↥PantsShear.pants) := {p | p.2.val ∈ baseA}
  let V : Set (StationaryExteriorFiber × ↥PantsShear.pants) := {p | p.2.val ∈ baseB}
  let coords : StationaryExteriorFiber × ↥PantsShear.pants → ℂ × ℂ :=
    fun p ↦ (p.1.val, p.2.val)
  have hcoords : Continuous coords := continuous_subtypeVal.fst'.prodMk continuous_subtypeVal.snd'
  have hU : IsOpen U := isOpen_baseA.preimage continuous_subtypeVal.snd'
  have hV : IsOpen V := isOpen_baseB.preimage continuous_subtypeVal.snd'
  have huv : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro p
    change p.2.val ∈ baseA ∪ baseB
    rw [baseA_union_baseB]
    exact p.2.property
  refine ⟨exteriorPoint ∘ coords, continuousOn_univ.mp ?_⟩
  rw [← huv, continuousOn_union_iff_of_isOpen hU hV]
  exact ⟨(continuousOn_ptA.comp hcoords.continuousOn
      (fun p h ↦ ⟨exterior_notMem p.1.property, h⟩)).congr (fun _ h ↦ exteriorPoint_A h),
    (continuousOn_ptB.comp hcoords.continuousOn
      (fun p h ↦ ⟨exterior_notMem p.1.property, h⟩)).congr
        (fun p h ↦ exteriorPoint_B p.1.property h)⟩

theorem stationaryExteriorMap_A (p : StationaryExteriorFiber × ↥PantsShear.pants)
    (h : p.2.val ∈ baseA) : stationaryExteriorMap p = ptA (p.1.val, p.2.val) :=
  exteriorPoint_A h

theorem stationaryExteriorMap_B (p : StationaryExteriorFiber × ↥PantsShear.pants)
    (h : p.2.val ∈ baseB) : stationaryExteriorMap p = ptB (p.1.val, p.2.val) :=
  exteriorPoint_B p.1.property h

/-- The inverse of the A-end chart, read in the slit bundle before filling. -/
def aEndModelInBundle : C(aEndModelRegion, BundleSpace) :=
  ⟨fun p ↦ aEndBundleChart.symm p, aEndBundleChart.continuousOn_symm.comp_continuous
    continuous_subtypeVal (fun p ↦ aEndBundleChart_target.symm ▸ p.property)⟩

theorem aEndModelInCore_eq (p : aEndModelRegion) :
    aEndModelInCore p = bundleInclusion (aEndModelInBundle p) := rfl

private theorem aEndInverse_A (p : aEndModelRegion) (h : p.val.2 ∈ baseA) :
    aEndModelInBundle p = OpenGlue.inl bundleGlue ((aEndBlockAChart aEndFramedIsotopy).symm p) := by
  apply OpenGlue.partialHomeomorph_symm_left _ _
    (aEndBlock_agree aEndFramedIsotopy) (aEndBlock_inj aEndFramedIsotopy)
  exact (aEndBlockAChart_target _ _).mpr ⟨p.property, h⟩

private theorem aEndInverse_B (p : aEndModelRegion) (h : p.val.2 ∈ baseB) :
    aEndModelInBundle p = OpenGlue.inr bundleGlue ((aEndBlockBChart aEndFramedIsotopy).symm p) := by
  apply OpenGlue.partialHomeomorph_symm_right _ _
    (aEndBlock_agree aEndFramedIsotopy) (aEndBlock_inj aEndFramedIsotopy)
  exact (aEndBlockBChart_target _ _).mpr ⟨p.property, h⟩

private theorem aEndInverse_coords_A (p : aEndModelRegion) (h : p.val.2 ∈ baseA) :
    (((aEndBlockAChart aEndFramedIsotopy).symm p : blockA) : ℂ × ℂ) =
      (aEndFirstSector aEndFramedIsotopy p.val.2 (1 + p.val.1 * aEndLeftRoot p.val.2), p.val.2) := by
  refine ((aEndFirstCoordinates aEndFramedIsotopy).subtypeRestr_symm_apply _
    ((aEndBlockAChart_target _ _).mpr ⟨p.property, h⟩)).trans ?_
  exact aEndFirstCoordinates_symm _ ((aEndFirstCoordinates_target _ _).mpr ⟨p.property.1, h⟩)

private theorem aEndInverse_coords_B (p : aEndModelRegion) (h : p.val.2 ∈ baseB) :
    (((aEndBlockBChart aEndFramedIsotopy).symm p : blockB) : ℂ × ℂ) =
      (aEndSecondSector aEndFramedIsotopy p.val.2 (1 + p.val.1 * aEndSecondRoot p.val.2), p.val.2) := by
  refine ((aEndSecondCoordinates aEndFramedIsotopy).subtypeRestr_symm_apply _
    ((aEndBlockBChart_target _ _).mpr ⟨p.property, h⟩)).trans ?_
  exact aEndSecondCoordinates_symm _ ((aEndSecondCoordinates_target _ _).mpr ⟨p.property.1, h⟩)

/-- The native first-slit representative of the inverse A-end model chart. -/
theorem aEndModelInBundle_firstSector (p : aEndModelRegion) (h : p.val.2 ∈ baseA) :
    aEndModelInBundle p = ptA
      (aEndFirstSector aEndFramedIsotopy p.val.2 (1 + p.val.1 * aEndLeftRoot p.val.2), p.val.2) := by
  have he := aEndInverse_coords_A p h
  rw [aEndInverse_A p h, ptA_of_mem (he ▸ ((aEndBlockAChart aEndFramedIsotopy).symm p).property)]
  exact congrArg (OpenGlue.inl bundleGlue) (Subtype.ext he)

/-- The native second-slit representative of the inverse A-end model chart. -/
theorem aEndModelInBundle_secondSector (p : aEndModelRegion) (h : p.val.2 ∈ baseB) :
    aEndModelInBundle p = ptB
      (aEndSecondSector aEndFramedIsotopy p.val.2 (1 + p.val.1 * aEndSecondRoot p.val.2), p.val.2) := by
  have he := aEndInverse_coords_B p h
  rw [aEndInverse_B p h, ptB_of_mem (he ▸ ((aEndBlockBChart aEndFramedIsotopy).symm p).property)]
  exact congrArg (OpenGlue.inr bundleGlue) (Subtype.ext he)

private theorem aEndModel_base_mem (p : aEndModelRegion) : p.val.2 ∈ PantsShear.pants := by
  have hp := p.property.1
  exact ⟨fun e ↦ by norm_num [e] at hp, fun e ↦ by norm_num [e] at hp⟩

/-- The actual A-end inverse preserves the base coordinate (X l.492–504). -/
theorem aEndModelInBundle_proj (p : aEndModelRegion) : (aEndModelInBundle p).proj = p.val.2 := by
  have h : p.val.2 ∈ baseA ∪ baseB := baseA_union_baseB.symm ▸ aEndModel_base_mem p
  rcases h with ha | hb
  · rw [aEndInverse_A p ha]
    have hs := congrArg (fun q : ℂ × ℂ ↦ q.2) (aEndInverse_coords_A p ha)
    exact hs
  · rw [aEndInverse_B p hb]
    have hs := congrArg (fun q : ℂ × ℂ ↦ q.2) (aEndInverse_coords_B p hb)
    exact hs

/-- The squared distance from the middle tag expressed on the model side. -/
def aEndFiberRadiusSq (p : aEndModelRegion) : ℝ := ‖p.val.1 ^ 2 * p.val.2‖

private theorem aEndFiberRadiusSq_root (p : aEndModelRegion) {r : ℂ} (hr : r ^ 2 = p.val.2) :
    ‖p.val.1 * r‖ ^ 2 = aEndFiberRadiusSq p := by
  rw [← norm_pow, mul_pow, hr]
  rfl

/-- The far model region at radius at least `R`. -/
abbrev AEndFarModel (R : ℝ) := {p : aEndModelRegion // R ^ 2 ≤ aEndFiberRadiusSq p}

private theorem AEndFarModel_root {R : ℝ} (hR : 0 ≤ R) (p : AEndFarModel R)
    {r : ℂ} (hr : r ^ 2 = p.val.val.2) : R ≤ ‖p.val.val.1 * r‖ := by
  have hp : R ^ 2 ≤ ‖p.val.val.1 * r‖ ^ 2 := (aEndFiberRadiusSq_root p.val hr).symm ▸ p.property
  exact (sq_le_sq₀ hR (norm_nonneg _)).mp hp

private def aEndExteriorRaw {R : ℝ} (p : AEndFarModel R) : ℂ := by
  classical
  exact if p.val.val.2 ∈ baseA then ((aEndFirstCoordinates aEndFramedIsotopy).symm p.val).1
    else ((aEndSecondCoordinates aEndFramedIsotopy).symm p.val).1

private theorem aEndExteriorRaw_A {R : ℝ} (p : AEndFarModel R) (h : p.val.val.2 ∈ baseA) :
    aEndExteriorRaw p = ((aEndFirstCoordinates aEndFramedIsotopy).symm p.val).1 := by
  simp [aEndExteriorRaw, h]

private theorem aEndExteriorRaw_B {R : ℝ} (p : AEndFarModel R)
    (hA : ∀ p : AEndFarModel R, p.val.val.2 ∈ baseA →
      4 < ‖((aEndFirstCoordinates aEndFramedIsotopy).symm p.val).1 - 1‖)
    (h : p.val.val.2 ∈ baseB) :
    aEndExteriorRaw p = ((aEndSecondCoordinates aEndFramedIsotopy).symm p.val).1 := by
  by_cases ha : p.val.val.2 ∈ baseA
  · rw [aEndExteriorRaw_A p ha]
    have hfar := hA p ha
    rw [aEndFirstCoordinates_symm _ ((aEndFirstCoordinates_target _ _).mpr ⟨p.val.property.1, ha⟩)] at hfar ⊢
    rw [aEndSecondCoordinates_symm _ ((aEndSecondCoordinates_target _ _).mpr ⟨p.val.property.1, h⟩)]
    obtain ⟨hi, hr⟩ := mem_baseA_and_baseB.mp ⟨ha, h⟩
    rw [← aEndSector_agree aEndFramedIsotopy hr hi p.val.val.1]
    exact (exterior_pw hfar _).symm
  · simp [aEndExteriorRaw, ha]

/-- The framed exterior rotation along the clockwise base coordinate. -/
def aEndExteriorRotation (w : ℂ) : ℂ :=
  Complex.exp (-((aEndAngle (Real.smoothTransition (aEndClock w)) : ℂ) * Complex.I))

/-- The exterior framing rotation is trivial on the positive real base ray. -/
theorem aEndExteriorRotation_pos_real {w : ℂ} (hi : w.im = 0) (hr : 0 < w.re) :
    aEndExteriorRotation w = 1 := by
  have hw : w = (w.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hi
  have hclock : aEndClock w ≤ 0 := by
    unfold aEndClock
    rw [hw, ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (neg_neg_of_pos hr),
      div_self Real.pi_ne_zero]
    norm_num
  simp [aEndExteriorRotation, aEndAngle, Real.smoothTransition.zero_of_nonpos hclock]

/-- The far A-end inverse factors continuously through the stationary exterior
of the original bundle, preserving the actual base coordinate (X l.492–504). -/
theorem aEndModel_farExterior : ∃ R : ℝ, 4 < R ∧
    ∃ F : C(AEndFarModel R, StationaryExteriorFiber × ↥PantsShear.pants),
      (∀ p, (F p).2.val = p.val.val.2) ∧
      (∀ p, stationaryExteriorMap (F p) = aEndModelInBundle p.val) ∧
      ∀ p, ((F p).1.val - 1) ^ 2 =
        aEndExteriorRotation p.val.val.2 ^ 2 * (p.val.val.1 ^ 2 * p.val.val.2) := by
  obtain ⟨R, hR, hfar⟩ := aEndSector_far aEndFramedIsotopy
  have hR0 : 0 ≤ R := by linarith
  let U : Set (AEndFarModel R) := {p | p.val.val.2 ∈ baseA}
  let V : Set (AEndFarModel R) := {p | p.val.val.2 ∈ baseB}
  have hc : Continuous (fun p : AEndFarModel R ↦ p.val.val) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have hU : IsOpen U := isOpen_baseA.preimage (continuous_snd.comp hc)
  have hV : IsOpen V := isOpen_baseB.preimage (continuous_snd.comp hc)
  have huv : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro p
    change p.val.val.2 ∈ baseA ∪ baseB
    rw [baseA_union_baseB]
    exact aEndModel_base_mem p.val
  have hA (p : AEndFarModel R) (ha : p ∈ U) :
      4 < ‖((aEndFirstCoordinates aEndFramedIsotopy).symm p.val).1 - 1‖ := by
    have hr := AEndFarModel_root hR0 p (aEndLeftRoot_sq p.val.val.2)
    have he := (hfar p.val.val.2 (1 + p.val.val.1 * aEndLeftRoot p.val.val.2)
      (by rwa [add_sub_cancel_left])).1
    rw [aEndFirstCoordinates_symm _ ((aEndFirstCoordinates_target _ _).mpr ⟨p.val.property.1, ha⟩),
      he]
    simp only [add_sub_cancel_left, ← neg_mul, ← Complex.ofReal_neg, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hR.trans_le (by simpa only [norm_mul] using hr)
  have hB (p : AEndFarModel R) (hb : p ∈ V) :
      4 < ‖((aEndSecondCoordinates aEndFramedIsotopy).symm p.val).1 - 1‖ := by
    have hr := AEndFarModel_root hR0 p (aEndSecondRoot_sq p.val.val.2)
    have he := (hfar p.val.val.2 (1 + p.val.val.1 * aEndSecondRoot p.val.val.2)
      (by rwa [add_sub_cancel_left])).2
    rw [aEndSecondCoordinates_symm _ ((aEndSecondCoordinates_target _ _).mpr ⟨p.val.property.1, hb⟩),
      he]
    split_ifs
    · simp only [add_sub_cancel_left, ← neg_mul, ← Complex.ofReal_neg, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hR.trans_le (by simpa only [norm_mul] using hr)
    · rw [add_sub_cancel_left]
      exact hR.trans_le hr
  have hA' (p : AEndFarModel R) (hp : p ∈ U) := aEndExteriorRaw_A p hp
  have hB' (p : AEndFarModel R) (hp : p ∈ V) := aEndExteriorRaw_B p hA hp
  have hmem (p : AEndFarModel R) : 4 < ‖aEndExteriorRaw p - 1‖ := by
    rcases (show p ∈ U ∪ V from huv.symm ▸ mem_univ p) with ha | hb
    · rw [hA' p ha]
      exact hA p ha
    · rw [hB' p hb]
      exact hB p hb
  have hcont : Continuous (aEndExteriorRaw (R := R)) := by
    apply continuousOn_univ.mp
    rw [← huv, continuousOn_union_iff_of_isOpen hU hV]
    constructor
    · exact (((aEndFirstCoordinates aEndFramedIsotopy).continuousOn_symm.comp
        hc.continuousOn (fun p hp ↦ (aEndFirstCoordinates_target _ _).mpr
          ⟨p.val.property.1, hp⟩)).fst).congr hA'
    · exact (((aEndSecondCoordinates aEndFramedIsotopy).continuousOn_symm.comp
        hc.continuousOn (fun p hp ↦ (aEndSecondCoordinates_target _ _).mpr
          ⟨p.val.property.1, hp⟩)).fst).congr hB'
  refine ⟨R, hR, ⟨fun p ↦ (⟨aEndExteriorRaw p, hmem p⟩, ⟨p.val.val.2, aEndModel_base_mem p.val⟩),
    (hcont.subtype_mk hmem).prodMk ((continuous_snd.comp hc).subtype_mk fun p ↦ aEndModel_base_mem p.val)⟩,
    fun _ ↦ rfl, ?_, ?_⟩
  · intro p
    rcases (show p ∈ U ∪ V from huv.symm ▸ mem_univ p) with ha | hb
    · rw [stationaryExteriorMap_A _ ha, aEndInverse_A p.val ha]
      change ptA (aEndExteriorRaw p, p.val.val.2) = _
      rw [hA' p ha]
      have hpy := aEndInverse_coords_A p.val ha
      have hxy := aEndFirstCoordinates_symm aEndFramedIsotopy
        ((aEndFirstCoordinates_target _ _).mpr ⟨p.val.property.1, ha⟩)
      rw [hxy]
      exact (ptA_of_mem (show _ from
        hpy ▸ ((aEndBlockAChart aEndFramedIsotopy).symm p.val).property)).trans
          (congrArg (OpenGlue.inl bundleGlue) (Subtype.ext hpy.symm))
    · rw [stationaryExteriorMap_B _ hb, aEndInverse_B p.val hb]
      change ptB (aEndExteriorRaw p, p.val.val.2) = _
      rw [hB' p hb]
      have hpy := aEndInverse_coords_B p.val hb
      have hxy := aEndSecondCoordinates_symm aEndFramedIsotopy
        ((aEndSecondCoordinates_target _ _).mpr ⟨p.val.property.1, hb⟩)
      rw [hxy]
      exact (ptB_of_mem (show _ from
        hpy ▸ ((aEndBlockBChart aEndFramedIsotopy).symm p.val).property)).trans
          (congrArg (OpenGlue.inr bundleGlue) (Subtype.ext hpy.symm))

  · intro p
    change (aEndExteriorRaw p - 1) ^ 2 = _
    by_cases ha : p ∈ U
    · have hr := AEndFarModel_root hR0 p (aEndLeftRoot_sq p.val.val.2)
      have he := (hfar p.val.val.2 (1 + p.val.val.1 * aEndLeftRoot p.val.val.2)
        (by rwa [add_sub_cancel_left])).1
      rw [hA' p ha, aEndFirstCoordinates_symm _
        ((aEndFirstCoordinates_target _ _).mpr ⟨p.val.property.1, ha⟩), he]
      simp only [aEndExteriorRotation, add_sub_cancel_left, mul_pow, aEndLeftRoot_sq]
      ac_rfl
    · have hb : p ∈ V := (show p ∈ U ∪ V from huv.symm ▸ mem_univ p).resolve_left ha
      have hr := AEndFarModel_root hR0 p (aEndSecondRoot_sq p.val.val.2)
      have he := (hfar p.val.val.2 (1 + p.val.val.1 * aEndSecondRoot p.val.val.2)
        (by rwa [add_sub_cancel_left])).2
      rw [hB' p hb, aEndSecondCoordinates_symm _
        ((aEndSecondCoordinates_target _ _).mpr ⟨p.val.property.1, hb⟩), he]
      split_ifs with hleft
      · simp only [aEndExteriorRotation, add_sub_cancel_left, mul_pow, aEndSecondRoot_sq]
        ac_rfl
      · have him : p.val.val.2.im = 0 := not_ne_iff.mp (fun h ↦ ha (.inl h))
        have hre : 0 < p.val.val.2.re := lt_of_lt_of_le (by norm_num) (not_lt.mp hleft)
        rw [aEndExteriorRotation_pos_real him hre, one_pow, one_mul]
        simp only [add_sub_cancel_left, mul_pow, aEndSecondRoot_sq]

/-- The model fiber radius stays constant throughout a regular orbit. -/
theorem aEndFiberRadiusSq_move (u : Circle) (p : aEndModelRegion) :
    aEndFiberRadiusSq (aEndOrbitMove u p) = aEndFiberRadiusSq p := by
  change ‖((u : ℂ) * p.val.1) ^ 2 * (p.val.2 / (u : ℂ) ^ 2)‖ = _
  congr 1
  field_simp [u.coe_ne_zero]

/-- A regular orbit through a far model point stays in the far model. -/
def aEndFarOrbit {R : ℝ} (p : AEndFarModel R) : Path p p where
  toFun t := ⟨aEndRegularOrbit p.val t, by
    change R ^ 2 ≤ aEndFiberRadiusSq (aEndOrbitMove (Circle.expLoop t) p.val)
    rw [aEndFiberRadiusSq_move]
    exact p.property⟩
  continuous_toFun := (aEndRegularOrbit p.val).continuous.subtype_mk _
  source' := Subtype.ext (aEndRegularOrbit p.val).source
  target' := Subtype.ext (aEndRegularOrbit p.val).target

/-- The exterior factorization gives a path through the stationary bundle product
for a whole regular orbit (X l.496–504). -/
theorem aEndOrbit_farExterior : ∃ R : ℝ, 4 < R ∧
    ∃ F : C(AEndFarModel R, StationaryExteriorFiber × ↥PantsShear.pants),
      ∀ p : AEndFarModel R, ∀ t : I,
        bundleInclusion (stationaryExteriorMap (F (aEndFarOrbit p t))) =
          aEndModelInCore (aEndRegularOrbit p.val t) := by
  obtain ⟨R, hR, F, _, hF, _⟩ := aEndModel_farExterior
  refine ⟨R, hR, F, fun p t ↦ ?_⟩
  rw [hF, aEndModelInCore_eq]
  rfl

/-- The actual base projection of the regular orbit, in complex coordinates. -/
def aEndOrbitBase (p : aEndModelRegion) : Path p.val.2 p.val.2 :=
  (((aEndRegularOrbit p).map aEndModelInBundle.continuous).map BundleSpace.continuous_proj).cast
    (aEndModelInBundle_proj p).symm (aEndModelInBundle_proj p).symm

theorem aEndOrbitBase_apply (p : aEndModelRegion) (t : I) :
    aEndOrbitBase p t = p.val.2 * ((Circle.expLoop t : Circle) : ℂ)⁻¹ ^ 2 := by
  change (aEndModelInBundle (aEndRegularOrbit p t)).proj = _
  rw [aEndModelInBundle_proj]
  change p.val.2 / ((Circle.expLoop t : Circle) : ℂ) ^ 2 = _
  rw [div_eq_mul_inv, inv_pow]

/-- Translate the projected regular orbit by the chosen base puncture. -/
def aEndOrbitAround (p : aEndModelRegion) (c : ℂ) : Path (p.val.2 - c) (p.val.2 - c) :=
  (aEndOrbitBase p).map (continuous_id.sub continuous_const)

theorem aEndOrbitAround_ne (p : aEndModelRegion) {c : ℂ} (hc : ‖c‖ ≤ 1) (t : I) :
    aEndOrbitAround p c t ≠ 0 := by
  intro h
  have he : aEndOrbitBase p t = c := sub_eq_zero.mp h
  have hh := p.property.1
  have hn := congrArg norm he
  rw [aEndOrbitBase_apply, norm_mul, norm_pow, norm_inv, Circle.norm_coe, inv_one, one_pow,
    mul_one] at hn
  linarith

/-- The positive regular orbit of A has winding `-2` around each of the actual
base punctures `0` and `1` (X l.492–504, 525–535, 587). -/
theorem aEndOrbitBase_degree (p : aEndModelRegion) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    Circle.degree (PantsShear.phaseLoop (aEndOrbitAround p c) (aEndOrbitAround_ne p hc)) = -2 := by
  have hp : p.val.2 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans p.property.1)
  let η := (Path.refl (PantsShear.circlePhase p.val.2 hp)).mul
    (Circle.expLoop.map (continuous_pow 2)).inv
  have hn (t : I) : ‖aEndOrbitBase p t‖ = ‖p.val.2‖ := by
    simp only [aEndOrbitBase_apply, norm_mul, norm_pow, norm_inv, Circle.norm_coe, inv_one,
      one_pow, mul_one]
  have hη (t : I) : η t = PantsShear.circlePhase p.val.2 hp * ((Circle.expLoop t) ^ 2)⁻¹ := rfl
  have he (t : I) : (η t : ℂ) = aEndOrbitBase p t / ‖aEndOrbitBase p t‖ := by
    rw [hn, aEndOrbitBase_apply, hη]
    simp only [Circle.coe_mul, Circle.coe_inv, Circle.coe_pow, inv_pow]
    change p.val.2 / (‖p.val.2‖ : ℂ) * _ = _
    ring
  rw [Circle.degree_eq_of_norm_sub_lt _ η (fun _ ↦ rfl) he (fun t ↦ by
      change ‖aEndOrbitBase p t - c - aEndOrbitBase p t‖ < ‖aEndOrbitBase p t‖
      rw [sub_sub_cancel_left, norm_neg, hn]
      exact hc.trans_lt p.property.1)]
  simp [η, Circle.degree_mul, Circle.degree_inv, Circle.degree_map_pow, Circle.degree_expLoop]

end ExoticS4.KnotBar
