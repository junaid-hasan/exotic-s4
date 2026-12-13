module

public import ExoticS4.Paper.Manifold.GenusTwoPantsEnds
public import ExoticS4.Paper.Manifold.SeamThreeTaper
public import ExoticS4.Paper.Manifold.StationaryMidpointHomology

/-!
# The corrected middle leg of the seam-three collar

The middle framed germ rotates oppositely to the exterior germ. A positive
fiber turn over the positive middle pants leg gives the stationary midpoint
class in row 8 of Table 1 (X l.525–535, 592).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

open PantsShear BarPantsCollar

private theorem middleTwists {d : ℂ} (hd : ‖d‖ ≤ 1 / 8) :
    rightHalfTwist (1 + d) = 3 - d ∧ fullTwist (-1) (3 - d) = 3 - d ∧
      halfTwist (-1) (3 - d) = 3 - d := by
  have hn : ‖d - 1‖ ≤ 3 / 2 := by
    have := norm_sub_le d 1
    rw [norm_one] at this
    linarith
  have hs : Complex.normSq (d - 1) ≤ (3 / 2 : ℝ) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  refine ⟨?_, ?_, ?_⟩
  · rw [rightHalfTwist, twistProfile, twist_of_le 2 _ twistProfile_lt
      (show Complex.normSq (1 + d - 2) ≤ _ by rwa [show 1 + d - 2 = d - 1 by ring]),
      Complex.exp_pi_mul_I]
    ring
  · apply fullTwist_of_inner _ (.inr rfl)
    rw [show 3 - d - 2 = -(d - 1) by ring, Complex.normSq_neg]
    exact hs
  · apply halfTwist_eq_self_of_norm
    have h := norm_sub_norm_le (3 : ℂ) d
    rw [show ‖(3 : ℂ)‖ = 3 by norm_num] at h
    linarith

private theorem middleSectors : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ ∀ (w d : ℂ), ‖d‖ ≤ ε →
    aEndFirstSector aEndFramedIsotopy w (1 + d) = 3 - d * (aEndExteriorRotation w)⁻¹ ∧
    aEndSecondSector aEndFramedIsotopy w (1 + d) =
      if w.re < 1 / 2 then 3 - d * (aEndExteriorRotation w)⁻¹ else 3 - d := by
  obtain ⟨ε, _, hε, _, hg, _⟩ := aEndFramedIsotopy.germs
  refine ⟨min ε (1 / 8), lt_min hε (by norm_num), min_le_right _ _, fun w d hd ↦ ?_⟩
  let e := d * Complex.exp ((aEndAngle (Real.smoothTransition (aEndClock w)) : ℂ) * Complex.I)
  have he : ‖e‖ ≤ 1 / 8 := by
    dsimp [e]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hd.trans (min_le_right _ _)
  have hm := hg (aEndClock w) d (hd.trans (min_le_left _ _))
  have hr : d * (aEndExteriorRotation w)⁻¹ = e := by
    simp [e, aEndExteriorRotation, Complex.exp_neg]
  rw [hr]
  obtain ⟨h₁, h₂, h₃⟩ := middleTwists he
  constructor
  · unfold aEndFirstSector aEndReturn
    rw [hm, h₁]
    change (if w.im < 0 then fullTwist (-1) (3 - e) else halfTwist (-1) (fullTwist (-1) (3 - e))) = _
    rw [h₂, h₃, ite_self]
  · unfold aEndSecondSector aEndReturn
    rw [hm, h₁, h₂, h₃, (middleTwists (hd.trans (min_le_right _ _))).1]

private theorem modelBase_pants (p : aEndModelRegion) : p.val.2 ∈ PantsShear.pants := by
  have hp := p.property.1
  exact ⟨fun e ↦ by norm_num [e] at hp, fun e ↦ by norm_num [e] at hp⟩

private theorem rotation_norm (w : ℂ) : ‖aEndExteriorRotation w‖ = 1 := by
  rw [aEndExteriorRotation, Complex.exp_neg, norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one]

/-- On a neighborhood of the middle A-end germ the model point lies in the actual
stationary seam-one chart. Its centered squared coordinate is the orbit invariant
times the inverse squared exterior rotation. -/
theorem aEndMiddle_chart : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ ∀ p : aEndModelRegion,
    aEndFiberRadiusSq p ≤ ε ^ 2 →
    aEndModelInCore p ∈ seamOneChart.source ∧
    (seamOneChart (aEndModelInCore p)).2 = p.val.2 ∧
    ((seamOneChart (aEndModelInCore p)).1 - 3) ^ 2 =
      (p.val.1 ^ 2 * p.val.2) * (aEndExteriorRotation p.val.2 ^ 2)⁻¹ ∧
    0 < ‖(seamOneChart (aEndModelInCore p)).1 - 3‖ ∧
      ‖(seamOneChart (aEndModelInCore p)).1 - 3‖ < 1 / 5 := by
  obtain ⟨ε, hε, hε', hsector⟩ := middleSectors
  refine ⟨ε, hε, hε', fun p hp ↦ ?_⟩
  let w := p.val.2
  let a := p.val.1
  let E := aEndExteriorRotation w
  have hE : ‖E‖ = 1 := rotation_norm _
  have hw : w ∈ PantsShear.pants := modelBase_pants p
  have hd {z : ℂ} (hz : z ^ 2 = w) : 0 < ‖a * z‖ ∧ ‖a * z‖ ≤ ε := by
    refine ⟨norm_pos_iff.mpr (mul_ne_zero p.property.2.1 (fun e ↦ hw.1 (by simp [← hz, e]))), ?_⟩
    have hs : ‖a * z‖ ^ 2 ≤ ε ^ 2 := by
      rwa [← norm_pow, mul_pow, hz]
    nlinarith
  obtain ⟨f, hmem, hnorm, hs, hcore⟩ : ∃ f : ℂ, f ∈ seamOneFiber ∧ ‖f - 3‖ ≤ ε ∧
      (f - 3) ^ 2 = (a ^ 2 * w) * (E ^ 2)⁻¹ ∧
      aEndModelInCore p = seamOneChart.symm (f, w) := by
    have branch {z : ℂ} (hz : z ^ 2 = w) :
        (3 - a * z * E⁻¹) ∈ seamOneFiber ∧ ‖3 - a * z * E⁻¹ - 3‖ ≤ ε ∧
        (3 - a * z * E⁻¹ - 3) ^ 2 = (a ^ 2 * w) * (E ^ 2)⁻¹ := by
      have hn : ‖3 - a * z * E⁻¹ - 3‖ = ‖a * z‖ := by
        rw [show 3 - a * z * E⁻¹ - 3 = -(a * z * E⁻¹) by ring, norm_neg, norm_mul, norm_inv, hE, inv_one, mul_one]
      have h := hd hz
      refine ⟨⟨hn.symm ▸ h.1, by rw [hn]; linarith⟩, hn.symm ▸ h.2, ?_⟩
      rw [← hz, ← inv_pow]
      ring
    by_cases ha : w ∈ baseA
    · let z := aEndLeftRoot w
      have hz := aEndLeftRoot_sq w
      obtain ⟨hm, hn, hs⟩ := branch hz
      refine ⟨_, hm, hn, hs, ?_⟩
      rw [aEndModelInCore_eq, aEndModelInBundle_firstSector p ha,
        (hsector w (a * z) (hd hz).2).1]
      exact ((seamOneChart_slit_reading hm).1 ha).symm
    · have hb : w ∈ baseB := (show w ∈ baseA ∪ baseB from baseA_union_baseB.symm ▸ hw).resolve_left ha
      let z := aEndSecondRoot w
      have hz := aEndSecondRoot_sq w
      obtain ⟨hm, hn, hs⟩ := branch hz
      refine ⟨_, hm, hn, hs, ?_⟩
      rw [aEndModelInCore_eq, aEndModelInBundle_secondSector p hb,
        (hsector w (a * z) (hd hz).2).2]
      have hr : (if w.re < 1 / 2 then 3 - a * z * E⁻¹ else 3 - a * z) = 3 - a * z * E⁻¹ := by
        split_ifs with h
        · rfl
        · have hi : w.im = 0 := not_ne_iff.mp (fun hn ↦ ha (.inl hn))
          rw [show E = 1 from aEndExteriorRotation_pos_real hi (by linarith), inv_one, mul_one]
      rw [hr]
      exact ((seamOneChart_slit_reading hm).2 hb).symm
  have ht : (f, w) ∈ seamOneChart.target := seamOneChart_target.symm ▸ ⟨hmem, hw⟩
  rw [hcore, seamOneChart.right_inv ht]
  exact ⟨seamOneChart.map_target ht, rfl, hs, hmem.1, by linarith⟩

private theorem invariant_ref (a : ℝ) (u : Circle) :
    ((a : ℂ) * (u : ℂ)) ^ 2 * (2 * ((u⁻¹ : Circle) : ℂ)) = ((a ^ 2 * 2 : ℝ) : ℂ) * u := by
  rw [Circle.coe_inv]
  push_cast
  field_simp [u.coe_ne_zero]

private def middleRef (a : ℝ) (ha : 0 < a) (ha' : a < 1) : C(Circle, aEndModelRegion) := by
  have hm (u : Circle) : ((a : ℂ) * (u : ℂ), 2 * ((u⁻¹ : Circle) : ℂ)) ∈ aEndModelRegion := by
    refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') u.coe_ne_zero, ?_⟩
    · change 1 < ‖(2 : ℂ) * ((u⁻¹ : Circle) : ℂ)‖
      rw [norm_mul, Circle.norm_coe, mul_one]
      norm_num
    · rw [invariant_ref]
      intro he
      have hh := congrArg norm he
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), show ‖(4 : ℂ)‖ = 4 by norm_num] at hh
      nlinarith [mul_pos (sub_pos.mpr ha') (show 0 < a + 1 by linarith)]
  exact ⟨fun u ↦ ⟨_, hm u⟩, ((continuous_const.mul
    (continuous_subtypeVal : Continuous (fun u : Circle ↦ (u : ℂ)))).prodMk
      (continuous_const.mul ((continuous_subtypeVal : Continuous (fun u : Circle ↦ (u : ℂ))).comp
        (continuous_inv : Continuous (Inv.inv : Circle → Circle))))).subtype_mk hm⟩

private abbrev MiddleProduct := (Circle × Ioo (0 : ℝ) (1 / 5)) × BundleBasePants

private theorem refNativeFiberDegree (d : C(Circle, ℂ)) (H : C(Circle, Circle))
    (hH : ∀ u, (H u : ℂ) = PantsShear.phase (d u)) {k : ℝ} (hk : 0 < k)
    (hs : ∀ u : Circle, d u ^ 2 = ((k : ℂ) * u) *
      (aEndExteriorRotation (2 * ((u⁻¹ : Circle) : ℂ)) ^ 2)⁻¹) :
    Circle.degree (Circle.expLoop.map H.continuous) = 1 := by
  obtain ⟨θ, hθ, hrot⟩ := aEndExteriorRotation_clockwiseLift
  let γ := Circle.expLoop.map H.continuous
  have hh : Circle.degree (γ.map (continuous_pow 2)) = 2 := by
    apply Circle.degree_eq_of_sub_eq _ (θ := fun t ↦ 2 * Real.pi * (t : ℝ) - θ t)
      ((continuous_const.mul continuous_subtypeVal).sub θ.continuous) _ ?_
    · intro t
      let u := Circle.expLoop t
      apply Circle.ext
      change (Circle.exp (2 * Real.pi * (t : ℝ) - θ t) : ℂ) = (H u : ℂ) ^ 2
      rw [hH, show ∀ z : ℂ, PantsShear.phase z ^ 2 = PantsShear.phase (z ^ 2) from
        fun z ↦ by simp [PantsShear.phase, div_pow, norm_pow, Complex.ofReal_pow], hs,
        hrot, Circle.exp_sub, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv,
        mul_assoc (k : ℂ), ← Circle.expLoop_apply]
      simpa only [Circle.coe_mul, Circle.coe_inv] using
        (PantsShear.phase_pos_mul hk (u * (Circle.exp (θ t))⁻¹)).symm
    · change 2 * Real.pi * 1 - θ 1 - (2 * Real.pi * 0 - θ 0) = _
      push_cast
      linarith
  change Circle.degree γ = 1
  rw [Circle.degree_map_pow] at hh
  omega

private theorem refMiddle_tableOne : ∃ (a : ℝ) (ha : 0 < a) (ha' : a < 1),
    ∀ β : Path oBase (aEndModelInCore (middleRef a ha ha' 1)),
      oLoopClass (basedLoop β (Circle.expLoop.map (aEndModelInCore.comp (middleRef a ha ha')).continuous)) =
        tableOneImage 8 := by
  obtain ⟨ε, hε, hε', hchart⟩ := aEndMiddle_chart
  let a := ε / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a < 1 := by dsimp [a]; linarith
  let P := middleRef a ha ha'
  let J := aEndModelInCore.comp P
  have hs (u : Circle) := hchart (P u) (by
    change ‖((a : ℂ) * (u : ℂ)) ^ 2 * (2 * ((u⁻¹ : Circle) : ℂ))‖ ≤ ε ^ 2
    rw [invariant_ref, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    dsimp [a]
    nlinarith [sq_nonneg ε])
  let C₀ : C(Circle, ℂ × ℂ) := ⟨fun u ↦ seamOneChart (J u),
    seamOneChart.continuousOn.comp_continuous J.continuous (fun u ↦ (hs u).1)⟩
  let d : C(Circle, ℂ) := (ContinuousMap.fst.comp C₀) - ContinuousMap.const _ 3
  have hd (u : Circle) : d u ≠ 0 := norm_pos_iff.mp (hs u).2.2.2.1
  let H : C(Circle, Circle) := ⟨fun u ↦ PantsShear.circlePhase (d u) (hd u),
    (contDiffOn_phase.continuousOn.comp_continuous d.continuous hd).subtype_mk _⟩
  let ρ : C(Circle, Ioo (0 : ℝ) (1 / 5)) := ⟨fun u ↦ ⟨‖d u‖, (hs u).2.2.2⟩,
    d.continuous.norm.subtype_mk _⟩
  let B : C(Circle, BundleBasePants) := ⟨fun u ↦ ⟨(P u).val.2, modelBase_pants _⟩,
    (continuous_snd.comp (continuous_subtypeVal.comp P.continuous)).subtype_mk _⟩
  let F : C(Circle, MiddleProduct) := (H.prodMk ρ).prodMk B
  have he (u : Circle) : stationaryMiddleInCore (F u) = J u := by
    rw [stationaryMiddleInCore_apply]
    have hc : ((ρ u).val : ℂ) * (H u : ℂ) = d u := by
      change (‖d u‖ : ℂ) * (d u / ↑‖d u‖) = _
      field_simp [norm_ne_zero_iff.mpr (hd u)]
    change seamOneChart.symm (((ρ u).val : ℂ) * (H u : ℂ) + 3, (P u).val.2) = _
    rw [hc, ← (hs u).2.1]
    change seamOneChart.symm ((seamOneChart (J u)).1 - 3 + 3, (seamOneChart (J u)).2) = _
    rw [sub_add_cancel, Prod.mk.eta]
    exact seamOneChart.left_inv (hs u).1
  let γ := Circle.expLoop.map F.continuous
  have hf := refNativeFiberDegree d H (fun _ ↦ rfl) (by positivity : 0 < a ^ 2 * 2) (fun u ↦ by
    have hh := (hs u).2.2.1
    change d u ^ 2 = ((a : ℂ) * (u : ℂ)) ^ 2 * (2 * ((u⁻¹ : Circle) : ℂ)) * _ at hh
    rwa [invariant_ref] at hh)
  have hw (t : I) : (γ t).2.val = PantsShear.legLoop 2 t := by
    change 2 * (((Circle.expLoop t)⁻¹ : Circle) : ℂ) = 0 + (↑(2 : ℝ) : ℂ) * (Circle.expLoop.symm t : ℂ)
    rw [zero_add, StandardMarking.expLoop_reverse]
    norm_num
  have hb : Circle.degree (γ.map ((basePuncturePhase 0 (.inl rfl)).continuous.comp continuous_snd)) = -1 := by
    refine (Circle.degree_congr _ (phaseLoop (PantsShear.legLoop 2) (fun t ↦ (legLoop_mem 2 t).1)) ?_).trans
      (degree_leg_zero 2)
    intro t
    apply Circle.ext
    change phase ((γ t).2.val - 0) = _
    rw [sub_zero, hw]
    rfl
  have hc : Circle.degree (γ.map ((basePuncturePhase 1 (.inr rfl)).continuous.comp continuous_snd)) = -1 := by
    refine (Circle.degree_congr _ (phaseLoop (subOneLoop (PantsShear.legLoop 2))
      (fun t ↦ sub_ne_zero.mpr (legLoop_mem 2 t).2)) ?_).trans (degree_leg_one 2)
    intro t
    apply Circle.ext
    change phase ((γ t).2.val - 1) = _
    rw [hw]
    rfl
  refine ⟨a, ha, ha', fun β ↦ ?_⟩
  have h := stationaryMiddleLoop_tableOneEight γ (β.cast rfl (he 1)) hf hb hc
  exact (basedClass_of_pointwise β (β.cast rfl (he 1)) (γ := Circle.expLoop.map J.continuous)
    (δ := γ.map stationaryMiddleInCore.continuous) (fun t ↦ (he (Circle.expLoop t)).symm)).trans h

private abbrev MiddleRadii := ↥(Ioo (0 : ℝ) 4 ×ˢ Ioo (0 : ℝ) 1)
private abbrev DiagonalDomain := Circle × MiddleRadii

private instance : SimplyConnectedSpace MiddleRadii :=
  ((convex_Ioo (𝕜 := ℝ) (0 : ℝ) 4).prod (convex_Ioo (𝕜 := ℝ) (0 : ℝ) 1)).isSimplyConnected
    ⟨(1, 1 / 2), by constructor <;> norm_num⟩

private def diagonalDisc : C(DiagonalDomain, ℂ × ℂ) :=
  ⟨fun p ↦ ((p.2.val.2 : ℂ) * (p.1 : ℂ), (p.2.val.1 : ℂ) * (p.1 : ℂ)), by fun_prop⟩

private theorem diagonalDisc_mem (p : DiagonalDomain) : diagonalDisc p ∈ aEndDiscProductChart.target := by
  obtain ⟨hA, hρ⟩ := p.2.property
  have hn (s : ℝ) (hs : 0 ≤ s) : ‖(s : ℂ) * (p.1 : ℂ)‖ = s := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change dist ((p.2.val.2 : ℂ) * (p.1 : ℂ)) 0 < 1
    rw [dist_zero_right, hn _ hρ.1.le]
    exact hρ.2
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.1.ne') p.1.coe_ne_zero
  · change (p.2.val.1 : ℂ) * (p.1 : ℂ) ∉ ({0, 4} : Set ℂ)
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hA.1.ne') p.1.coe_ne_zero, fun e ↦ ?_⟩
    have hh := hn _ hA.1.le
    rw [e, show ‖(4 : ℂ)‖ = 4 by norm_num] at hh
    exact hA.2.ne hh.symm

private def diagonalCore : C(DiagonalDomain, OSpace) :=
  aEndModelInCore.comp ⟨fun p ↦ ⟨aEndDiscProductChart.symm (diagonalDisc p),
    aEndDiscProductChart.map_target (diagonalDisc_mem p)⟩,
    (aEndDiscProductChart.continuousOn_symm.comp_continuous diagonalDisc.continuous diagonalDisc_mem).subtype_mk _⟩

private theorem diagonal_transport {p q : DiagonalDomain} (γ : Path p p) (δ : Path q q)
    (α : Path oBase (diagonalCore p)) (τ : Path p q)
    (h : Circle.degree (γ.map continuous_fst) = Circle.degree (δ.map continuous_fst)) :
    oLoopClass (basedLoop α (γ.map diagonalCore.continuous)) =
      oLoopClass (basedLoop (α.trans (τ.map diagonalCore.continuous)) (δ.map diagonalCore.continuous)) := by
  let η := basedLoop τ δ
  have hs : γ.Homotopic η := by
    suffices he : FundamentalGroup.fromPath (.mk γ) = FundamentalGroup.fromPath (.mk η) from
      Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath he)
    apply (FundamentalGroup.prodMulEquiv p.1 p.2).injective
    apply Prod.ext
    · simp only [FundamentalGroup.prodMulEquiv_apply, TauCeti.FundamentalGroup.map_fromPath]
      apply (Circle.fundamentalGroupMulEquiv _).injective
      rw [Circle.fundamentalGroupMulEquiv_fromPath, Circle.fundamentalGroupMulEquiv_fromPath]
      exact congrArg Multiplicative.ofAdd (h.trans (degree_basedLoop_map τ δ ContinuousMap.fst).symm)
    · exact Subsingleton.elim _ _
  have he := basedLoop_homotopic α (hs.map diagonalCore)
  dsimp only [η] at he
  rw [path_map_basedLoop] at he
  exact congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq
    (he.trans (basedLoop_nested_exterior α (τ.map diagonalCore.continuous) _)))

private def middleCollarRadii (h : ℝ) : C(↥PantsShear.pants, MiddleRadii) := by
  have hc : Continuous (fun z : ↥PantsShear.pants ↦ fiberSeamRadius z.val h) :=
    continuous_const.mul (contDiff_pantsTaper.continuous.comp continuous_subtypeVal)
  have hm (z : ↥PantsShear.pants) : (1, fiberSeamRadius z h) ∈ Ioo (0 : ℝ) 4 ×ˢ Ioo (0 : ℝ) 1 := by
    refine ⟨by norm_num, fiberSeamRadius_pos z.property h, ?_⟩
    linarith [fiberSeamRadius_lt_bound z.property h, pantsTaper_lt_one z.val]
  exact ⟨fun z ↦ ⟨_, hm z⟩, (continuous_const.prodMk hc).subtype_mk hm⟩

private abbrev middleCollarLoop (h : ℝ) :=
  Circle.expLoop.prod ((BarPantsCollar.legLoop 0).map (middleCollarRadii h).continuous)

private theorem middleCollarLoop_apply (h : ℝ) (t : I) :
    diagonalCore (middleCollarLoop h t) = seamThreeBarCollar (BarPantsCollar.sectionLoop Circle.expLoop 0 h t) := by
  let p := BarPantsCollar.sectionLoop Circle.expLoop 0 h t
  have hx := seamThreeBarCollar.map_source (seamThreeBarCollar_source ▸ mem_univ p)
  have hc := ((mem_seamThreeBarCollar_target _).mp hx).1
  have hm := aEndChart.map_source hc
  rw [aEndChart_target] at hm
  have he : diagonalDisc (middleCollarLoop h t) = aEndDiscProductChart (aEndChart (seamThreeBarCollar p)) := by
    rw [seamThreeBarCollar_coordinates]
    apply Prod.ext
    · rfl
    · change (↑(1 : ℝ) : ℂ) * (Circle.expLoop t : ℂ) = 4 * (0 + (↑(1 / 4 : ℝ) : ℂ) * (Circle.expLoop t : ℂ))
      push_cast
      ring
  change aEndChart.symm (aEndDiscProductChart.symm (diagonalDisc (middleCollarLoop h t))) = _
  rw [he, aEndDiscProductChart.left_inv hm, aEndChart.left_inv hc]

private def referenceRadii (a : ℝ) (ha : 0 < a) (ha' : a < 1) : MiddleRadii :=
  ⟨(a ^ 2 * 2, (Real.sqrt 2)⁻¹), by
    refine ⟨⟨by positivity, ?_⟩, inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)), inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two⟩
    nlinarith [mul_pos (sub_pos.mpr ha') (show 0 < a + 1 by linarith)]⟩

private abbrev diagonalRef (a : ℝ) (ha : 0 < a) (ha' : a < 1) :=
  Circle.expLoop.prod (Path.refl (referenceRadii a ha ha'))

private theorem diagonalRef_apply (a : ℝ) (ha : 0 < a) (ha' : a < 1) (t : I) :
    diagonalCore (diagonalRef a ha ha' t) = aEndModelInCore (middleRef a ha ha' (Circle.expLoop t)) := by
  let u := Circle.expLoop t
  let q := middleRef a ha ha' u
  have hi : q.val.1 ^ 2 * q.val.2 = ((a ^ 2 * 2 : ℝ) : ℂ) * u := invariant_ref a u
  have hn : ‖q.val.1 ^ 2 * q.val.2‖ = a ^ 2 * 2 := by
    rw [hi, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have he : diagonalDisc (diagonalRef a ha ha' t) = aEndDiscProductChart q.val := by
    apply Prod.ext
    · change (↑((Real.sqrt 2)⁻¹) : ℂ) * (u : ℂ) = ((a : ℂ) * (u : ℂ)) / (Real.sqrt ‖q.val.1 ^ 2 * q.val.2‖ : ℂ)
      rw [hn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le, Complex.ofReal_mul, Complex.ofReal_inv]
      field_simp [Complex.ofReal_ne_zero.mpr ha.ne',
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    · exact hi.symm
  change aEndChart.symm (aEndDiscProductChart.symm (diagonalDisc (diagonalRef a ha ha' t))) = aEndChart.symm q.val
  rw [he, aEndDiscProductChart.left_inv q.property]

/-- At every normal height, adding one positive fiber turn to the actual positive
middle pants leg of seam three gives row 8 of Table 1, with any basing path (X l.525–535, 592). -/
theorem seamThree_middleLeg_tableOne (h : ℝ)
    (α : Path oBase (seamThreeBarCollar (1, BarPantsCollar.legBase 0, h))) :
    oLoopClass (basedLoop α ((BarPantsCollar.sectionLoop Circle.expLoop 0 h).map
      isOpenEmbedding_seamThreeBarCollar.continuous)) = tableOneImage 8 := by
  obtain ⟨a, ha, ha', href⟩ := refMiddle_tableOne
  let γ := middleCollarLoop h
  let δ := diagonalRef a ha ha'
  have hg := middleCollarLoop_apply h 0
  rw [Path.source, Path.source] at hg
  let β := α.cast rfl hg
  let τ := PathConnectedSpace.somePath (X := DiagonalDomain)
    ((1 : Circle), middleCollarRadii h (BarPantsCollar.legBase 0)) ((1 : Circle), referenceRadii a ha ha')
  have he := diagonal_transport γ δ β τ rfl
  have hd := diagonalRef_apply a ha ha' 0
  rw [Path.source, Path.source] at hd
  let c := β.trans (τ.map diagonalCore.continuous)
  let c' := c.cast rfl hd.symm
  exact (basedClass_of_pointwise α β (γ := (BarPantsCollar.sectionLoop Circle.expLoop 0 h).map _)
    (δ := γ.map diagonalCore.continuous) (fun t ↦ (middleCollarLoop_apply h t).symm)).trans
    (he.trans ((basedClass_of_pointwise c c' (γ := δ.map diagonalCore.continuous)
      (δ := Circle.expLoop.map (aEndModelInCore.comp (middleRef a ha ha')).continuous)
      (diagonalRef_apply a ha ha')).trans (href c')))

/-- The diagonal middle section is the sum of the actual positive circle fiber
and the untwisted middle pants section in based core homology. -/
theorem seamThree_middleLeg_decomposition (h : ℝ)
    (α : Path oBase (seamThreeBarCollar (1, BarPantsCollar.legBase 0, h))) :
    oLoopClass (basedLoop α ((BarPantsCollar.sectionLoop Circle.expLoop 0 h).map
      isOpenEmbedding_seamThreeBarCollar.continuous)) =
    oLoopClass (basedLoop α ((circleFiberAt ((1 : Circle), BarPantsCollar.legBase 0, h)).map
      isOpenEmbedding_seamThreeBarCollar.continuous)) +
    oLoopClass (basedLoop α ((BarPantsCollar.sectionLoop (Path.refl (1 : Circle)) 0 h).map
      isOpenEmbedding_seamThreeBarCollar.continuous)) := by
  let δ := (BarPantsCollar.legLoop 0).prod (Path.refl h)
  let fiber := circleFiberAt ((1 : Circle), BarPantsCollar.legBase 0, h)
  let raw := BarPantsCollar.sectionLoop (Path.refl (1 : Circle)) 0 h
  have hf : fiber = Circle.expLoop.prod (Path.refl (BarPantsCollar.legBase 0, h)) := by
    apply Path.ext
    funext t
    exact Prod.ext (mul_one _) rfl
  have hp : (Circle.expLoop.prod δ).Homotopic (fiber.trans raw) := by
    rw [hf]
    change (Circle.expLoop.prod δ).Homotopic
      ((Circle.expLoop.prod (Path.refl _)).trans ((Path.refl _).prod δ))
    rw [Path.trans_prod_eq_prod_trans]
    obtain ⟨Hα⟩ := Path.Homotopic.trans_refl Circle.expLoop
    obtain ⟨Hβ⟩ := Path.Homotopic.refl_trans δ
    exact (show ((Circle.expLoop.trans (Path.refl 1)).prod ((Path.refl _).trans δ)).Homotopic
      (Circle.expLoop.prod δ) from ⟨Path.Homotopic.prodHomotopy Hα Hβ⟩).symm
  let J : C(Domain, OSpace) := ⟨_, isOpenEmbedding_seamThreeBarCollar.continuous⟩
  have hh := hp.map J
  rw [Path.map_trans] at hh
  have hk := (basedLoop_homotopic α hh).trans (basedLoop_trans α (fiber.map J.continuous) (raw.map J.continuous)).symm
  exact (congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq hk)).trans (oLoopClass_trans _ _)

end ExoticS4.KnotBar
