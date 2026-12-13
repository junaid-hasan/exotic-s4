module

public import ExoticS4.Paper.Manifold.AEndExteriorMarking
public import ExoticS4.Paper.Manifold.BarSelfTransport
public import ExoticS4.Paper.Manifold.SeamBarCollars
public import ExoticS4.Paper.Manifold.StationarySections

/-!
# Marked stationary midpoint classes

The midpoint loops of seams 1 and 2 are read in the stationary product
coordinates of the original bundle (X l.525–535, 592–593).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

open StationarySections PantsShear

private abbrev MidRadius := Ioo (0 : ℝ) (1 / 5)
private abbrev MidFiber := Circle × MidRadius
private abbrev MidProduct := MidFiber × BundleBasePants

private def midCoord (i : Fin 2) (p : MidProduct) : ℂ × ℂ :=
  (fiberOf i ((p.1.2.val : ℂ) * (p.1.1 : ℂ)), p.2.val)

private theorem midCoord_mem (i : Fin 2) (p : MidProduct) : midCoord i p ∈ (seamChart i).target := by
  have hp : 0 < p.1.2.val ∧ p.1.2.val < 1 / 5 := p.1.2.property
  have hn : ‖(p.1.2.val : ℂ) * (p.1.1 : ℂ)‖ = p.1.2.val := by
    simp [Real.norm_of_nonneg hp.1.le]
  fin_cases i
  · change midCoord 0 p ∈ seamOneChart.target
    rw [seamOneChart_target]
    refine ⟨⟨?_, ?_⟩, p.2.property⟩
    · change 0 < ‖(p.1.2.val : ℂ) * (p.1.1 : ℂ) + 3 - 3‖
      rw [add_sub_cancel_right, hn]
      exact hp.1
    · change ‖(p.1.2.val : ℂ) * (p.1.1 : ℂ) + 3 - 3‖ < 1 / 4
      rw [add_sub_cancel_right, hn]
      linarith [hp.2]
  · change midCoord 1 p ∈ seamTwoChart.target
    rw [seamTwoChart_target]
    refine ⟨?_, p.2.property⟩
    change 5 < ‖((p.1.2.val : ℂ) * (p.1.1 : ℂ))⁻¹‖
    rw [norm_inv, hn, lt_inv_comm₀ (by norm_num) hp.1]
    simpa only [one_div] using hp.2

private def midInCore (i : Fin 2) : C(MidProduct, OSpace) := by
  let normCoord : MidProduct → ℂ := fun p ↦ (p.1.2.val : ℂ) * (p.1.1 : ℂ)
  have hc : Continuous normCoord := by unfold normCoord; fun_prop
  have hz (p : MidProduct) : normCoord p ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr p.1.2.property.1.ne') p.1.1.coe_ne_zero
  have h : Continuous (midCoord i) :=
    ((continuousOn_fiberOf i).comp_continuous hc hz).prodMk continuous_subtypeVal.snd'
  exact ⟨(seamChart i).symm ∘ midCoord i,
    (seamChart i).continuousOn_symm.comp_continuous h (midCoord_mem i)⟩

private theorem stationaryInv_ptA {U : TopologicalSpace.Opens ℂ}
    (hfix : ∀ w f, f ∈ U → pw (-1) w f = f) {p : ℂ × ℂ}
    (hp : p ∈ blockA) (hU : p.1 ∈ U) :
    (stationaryOSpaceChart U hfix).symm p = bundleInclusion (ptA p) :=
  let ht : p ∈ (stationaryBlockChart blockA U).target :=
    (stationaryBlockChart_target blockA U).symm ▸ ⟨hp, hU⟩
  (congrArg bundleInclusion (OpenGlue.partialHomeomorph_symm_left
      (stationaryBlockChart blockA U) (stationaryBlockChart blockB U)
      (stationary_agree U hfix) (stationary_inj U hfix) ht)).trans
    (congrArg bundleInclusion ((congrArg (OpenGlue.inl bundleGlue)
      (Subtype.ext ((stationaryBlockChart blockA U).right_inv ht))).trans (ptA_of_mem hp).symm))

private theorem stationaryInv_ptB {U : TopologicalSpace.Opens ℂ}
    (hfix : ∀ w f, f ∈ U → pw (-1) w f = f) {p : ℂ × ℂ}
    (hp : p ∈ blockB) (hU : p.1 ∈ U) :
    (stationaryOSpaceChart U hfix).symm p = bundleInclusion (ptB p) :=
  let ht : p ∈ (stationaryBlockChart blockB U).target :=
    (stationaryBlockChart_target blockB U).symm ▸ ⟨hp, hU⟩
  (congrArg bundleInclusion (OpenGlue.partialHomeomorph_symm_right
      (stationaryBlockChart blockA U) (stationaryBlockChart blockB U)
      (stationary_agree U hfix) (stationary_inj U hfix) ht)).trans
    (congrArg bundleInclusion ((congrArg (OpenGlue.inr bundleGlue)
      (Subtype.ext ((stationaryBlockChart blockB U).right_inv ht))).trans (ptB_of_mem hp).symm))

private theorem midInCore_A (i : Fin 2) (p : MidProduct) (h : p.2.val ∈ baseA) :
    midInCore i p = bundleInclusion (ptA (midCoord i p)) := by
  have hp := midCoord_mem i p
  fin_cases i
  · change midCoord 0 p ∈ seamOneChart.target at hp
    rw [seamOneChart_target] at hp
    exact stationaryInv_ptA seamOneFiber_fixed ⟨seamOneFiber_notMem_punctures _ hp.1, h⟩ hp.1
  · change midCoord 1 p ∈ seamTwoChart.target at hp
    rw [seamTwoChart_target] at hp
    exact stationaryInv_ptA seamTwoFiber_fixed ⟨seamTwoFiber_notMem_punctures _ hp.1, h⟩ hp.1

private theorem midInCore_B (i : Fin 2) (p : MidProduct) (h : p.2.val ∈ baseB) :
    midInCore i p = bundleInclusion (ptB (midCoord i p)) := by
  have hp := midCoord_mem i p
  fin_cases i
  · change midCoord 0 p ∈ seamOneChart.target at hp
    rw [seamOneChart_target] at hp
    exact stationaryInv_ptB seamOneFiber_fixed ⟨seamOneFiber_notMem_punctures _ hp.1, h⟩ hp.1
  · change midCoord 1 p ∈ seamTwoChart.target at hp
    rw [seamTwoChart_target] at hp
    exact stationaryInv_ptB seamTwoFiber_fixed ⟨seamTwoFiber_notMem_punctures _ hp.1, h⟩ hp.1

private def midpointRadius (i : Fin 2) : MidRadius :=
  ⟨fiberRadius i, by fin_cases i <;> norm_num [fiberRadius, mem_Ioo]⟩

private def midpointBase : BundleBasePants :=
  ⟨(baseTrackData 0).1, (baseTrack 0).source ▸ baseTrack_mem 0 0⟩

private def midpointBasePath : Path midpointBase midpointBase where
  toFun t := ⟨baseTrack 0 t, baseTrack_mem 0 t⟩
  continuous_toFun := (baseTrack 0).continuous.subtype_mk _
  source' := Subtype.ext (baseTrack 0).source
  target' := Subtype.ext (baseTrack 0).target

private def midpointTrack (i : Fin 2) : Path (((1 : Circle), midpointRadius i), midpointBase)
    (((1 : Circle), midpointRadius i), midpointBase) :=
  (Circle.expLoop.prod (Path.refl (midpointRadius i))).prod midpointBasePath

private theorem midpointTrack_apply (i : Fin 2) (t : I) :
    midInCore i (midpointTrack i t) = sectionLoop i 0 t := by
  rw [sectionLoop, pathOn_apply, coordinateTrack_apply]
  change (seamChart i).symm (midCoord i (midpointTrack i t)) = _
  apply congrArg (seamChart i).symm
  apply Prod.ext
  · change fiberOf i ((fiberRadius i : ℂ) * (Circle.expLoop t : ℂ)) = fiberOf i (fiberTrack i 0 t)
    change _ = fiberOf i (0 + (fiberRadius i : ℂ) * (Circle.expLoop t : ℂ))
    rw [zero_add]
  · rfl

private def innerDirection : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
private def outerDirection : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩

private def markedFiber (i : Fin 2) : MidFiber :=
  ![(innerDirection, ⟨1 / 8, by norm_num [mem_Ioo]⟩),
    (outerDirection, ⟨1 / 6, by norm_num [mem_Ioo]⟩)] i

private def actualFiberMark (i : Fin 2) : ℂ := ![meridianTop 3, outerMeridianTop] i

private abbrev mark (i : Fin 2) : MidProduct := (markedFiber i, projectedBasepoint)

private def meridianModel (i : Fin 2) : Path (markedFiber i) (markedFiber i) where
  toFun t := ((markedFiber i).1 * Circle.expLoop t, (markedFiber i).2)
  continuous_toFun := (continuous_const.mul Circle.expLoop.continuous).prodMk continuous_const
  source' := by rw [Circle.expLoop.source, mul_one]
  target' := by rw [Circle.expLoop.target, mul_one]

private theorem markedFiber_apply (i : Fin 2) (t : I) :
    fiberOf i ((((meridianModel i t).2.val : ℂ) * (meridianModel i t).1)) =
      (![(meridianCircle 3 t), (enclosingCircle.symm t)] : Fin 2 → ℂ) i := by
  fin_cases i
  · change (↑(1 / 8 : ℝ) : ℂ) * (Complex.I * (Circle.expLoop t : ℂ)) + 3 = meridianCircle 3 t
    rw [Circle.expLoop_apply, Circle.coe_exp]
    change _ = ↑(3 : ℝ) + Complex.I / 8 * Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I)
    push_cast
    ring
  · change ((↑(1 / 6 : ℝ) : ℂ) * (-Complex.I * (Circle.expLoop t : ℂ)))⁻¹ =
      enclosingCircle (unitInterval.symm t)
    rw [enclosingCircle_as_meridian]
    have hrev : Circle.expLoop (unitInterval.symm t) = (Circle.expLoop t)⁻¹ := by
      rw [Circle.expLoop_apply, Circle.expLoop_apply, ← Circle.exp_neg]
      change Circle.exp (2 * Real.pi * (1 - (t : ℝ))) = _
      rw [show 2 * Real.pi * (1 - (t : ℝ)) = -(2 * Real.pi * (t : ℝ)) + 2 * Real.pi by ring,
        Circle.exp_add_two_pi]
    have he : 48 * meridianCircle 0 (unitInterval.symm t) =
        6 * Complex.I * (Circle.expLoop (unitInterval.symm t) : ℂ) := by
      rw [Circle.expLoop_apply, Circle.coe_exp]
      change 48 * (↑(0 : ℝ) + Complex.I / 8 *
        Complex.exp (↑(2 * Real.pi * ((unitInterval.symm t : I) : ℝ)) * Complex.I)) = _
      push_cast
      ring
    rw [he, hrev, Circle.coe_inv]
    field_simp [Complex.I_ne_zero, (Circle.expLoop t).coe_ne_zero]
    ring_nf
    simp [Complex.I_sq]

private theorem mark_fiber_coord (i : Fin 2) : (midCoord i (mark i)).1 = actualFiberMark i := by
  have h := markedFiber_apply i 0
  rw [(meridianModel i).source] at h
  fin_cases i
  · exact h.trans ((meridianCircle 3).source)
  · exact h.trans (enclosingCircle.symm.source)

private theorem marked_puncture_free (i : Fin 2) : actualFiberMark i ∉ punctures := by
  fin_cases i
  · exact meridianTopY_notMem
  · exact outerMeridianTop_notMem

private theorem midMark_apply (i : Fin 2) :
    midInCore i (mark i) = bundleInclusion (ptA (actualFiberMark i,wUL)) := by
  rw [midInCore_A i (mark i) (show (mark i).2.val ∈ baseA from projectedBasepoint_val.symm ▸ wUL_mem)]
  exact congrArg (fun q : ℂ × ℂ ↦ bundleInclusion (ptA q))
    (Prod.ext (mark_fiber_coord i) projectedBasepoint_val)

private def midMeridian (i : Fin 2) : Path (mark i) (mark i) :=
  (meridianModel i).prod (Path.refl projectedBasepoint)

private def midLegB (i : Fin 2) : Path (mark i) (mark i) :=
  (Path.refl (markedFiber i)).prod projectedLoopB

private def midLegC (i : Fin 2) : Path (mark i) (mark i) :=
  (Path.refl (markedFiber i)).prod projectedLoopC

private def midpointCandidate (i : Fin 2) : Path (mark i) (mark i) :=
  (midMeridian i).trans ((midLegB i).trans (midLegC i)).symm

private def midFiberPhase : C(MidProduct, Circle) := ContinuousMap.fst.comp ContinuousMap.fst

private def midBasePhase (c : ℂ) (hc : c = 0 ∨ c = 1) : C(MidProduct, Circle) :=
  (basePuncturePhase c hc).comp ContinuousMap.snd

private theorem midpointCandidate_degree_fiber (i : Fin 2) :
    Circle.degree ((midpointCandidate i).map midFiberPhase.continuous) = 1 := by
  simp only [midpointCandidate, Path.map_trans, ← Path.map_symm, Circle.degree_trans, Circle.degree_symm]
  have h := Circle.degree_congr ((midMeridian i).map midFiberPhase.continuous)
    ((Path.refl (markedFiber i).1).mul Circle.expLoop) (fun _ ↦ rfl)
  rw [h, Circle.degree_mul, Circle.degree_refl, Circle.degree_expLoop]
  change 0 + 1 + -(Circle.degree (Path.refl (markedFiber i).1) +
    Circle.degree (Path.refl (markedFiber i).1)) = 1
  simp

private theorem midpointCandidate_degree_B (i : Fin 2) :
    Circle.degree ((midpointCandidate i).map (midBasePhase 0 (.inl rfl)).continuous) = -1 := by
  simp only [midpointCandidate, Path.map_trans, ← Path.map_symm, Circle.degree_trans, Circle.degree_symm]
  change Circle.degree (Path.refl (basePuncturePhase 0 (.inl rfl) projectedBasepoint)) +
    -(Circle.degree (projectedLoopB.map (basePuncturePhase 0 (.inl rfl)).continuous) +
      Circle.degree (projectedLoopC.map (basePuncturePhase 0 (.inl rfl)).continuous)) = -1
  simp [projectedLoopB_degree_B, projectedLoopC_degree_B]

private theorem midpointCandidate_degree_C (i : Fin 2) :
    Circle.degree ((midpointCandidate i).map (midBasePhase 1 (.inr rfl)).continuous) = -1 := by
  simp only [midpointCandidate, Path.map_trans, ← Path.map_symm, Circle.degree_trans, Circle.degree_symm]
  change Circle.degree (Path.refl (basePuncturePhase 1 (.inr rfl) projectedBasepoint)) +
    -(Circle.degree (projectedLoopB.map (basePuncturePhase 1 (.inr rfl)).continuous) +
      Circle.degree (projectedLoopC.map (basePuncturePhase 1 (.inr rfl)).continuous)) = -1
  simp [projectedLoopB_degree_C, projectedLoopC_degree_C]

private theorem midpointTrack_degree_B (i : Fin 2) :
    Circle.degree ((midpointTrack i).map (midBasePhase 0 (.inl rfl)).continuous) = -1 := by
  refine (Circle.degree_congr _ (phaseLoop (baseTrack 0) (fun t ↦ (baseTrack_mem 0 t).1)) ?_).trans
    (section_base_degree 0).1
  intro t
  apply Circle.ext
  change phase (baseTrack 0 t - 0) = phase (baseTrack 0 t)
  rw [sub_zero]

private theorem midpointTrack_degree_C (i : Fin 2) :
    Circle.degree ((midpointTrack i).map (midBasePhase 1 (.inr rfl)).continuous) = -1 :=
  (Circle.degree_congr _ (phaseLoop (subOneLoop (baseTrack 0))
    (fun t ↦ sub_ne_zero.mpr (baseTrack_mem 0 t).2)) (fun _ ↦ rfl)).trans (section_base_degree 0).2

private theorem midFiber_homotopic {p : MidFiber} (γ δ : Path p p)
    (h : Circle.degree (γ.map continuous_fst) = Circle.degree (δ.map continuous_fst)) :
    γ.Homotopic δ := by
  suffices he : FundamentalGroup.fromPath (.mk γ) = FundamentalGroup.fromPath (.mk δ) from
    Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath he)
  apply (FundamentalGroup.prodMulEquiv p.1 p.2).injective
  apply Prod.ext
  · simp only [FundamentalGroup.prodMulEquiv_apply, TauCeti.FundamentalGroup.map_fromPath]
    apply (Circle.fundamentalGroupMulEquiv _).injective
    rw [Circle.fundamentalGroupMulEquiv_fromPath, Circle.fundamentalGroupMulEquiv_fromPath]
    exact congrArg Multiplicative.ofAdd h
  · let : SimplyConnectedSpace MidRadius := (convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 5)).isSimplyConnected
      ⟨1 / 8, by norm_num⟩
    exact Subsingleton.elim _ _

/-- The start of the actual stationary midpoint in the receiving chart. -/
abbrev stationaryMidpointStart (i : Fin 2) : OSpace :=
  (seamChart i).symm (fiberOf i (0 + (fiberRadius i : ℂ)), (baseTrackData 0).1)

private theorem midpointTrack_class (i : Fin 2)
    (β : Path oBase (midInCore i (mark i)))
    (α : Path oBase (stationaryMidpointStart i)) :
    oLoopClass (basedLoop α (sectionLoop i 0)) =
      oLoopClass (basedLoop β ((midpointCandidate i).map (midInCore i).continuous)) := by
  let : PathConnectedSpace BundleBasePants := BarAttachment.pantsPathConnected
  let : PathConnectedSpace MidRadius := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 5)).isPathConnected ⟨1 / 8, by norm_num⟩)
  let τ : Path (mark i) (((1 : Circle), midpointRadius i), midpointBase) :=
    PathConnectedSpace.somePath (X := MidProduct) _ _
  let γ := basedLoop τ (midpointTrack i)
  have hF : Circle.degree (γ.map midFiberPhase.continuous) =
      Circle.degree ((midpointCandidate i).map midFiberPhase.continuous) := by
    dsimp only [γ]
    rw [degree_basedLoop_map, midpointCandidate_degree_fiber]
    exact Circle.degree_expLoop
  have hB : Circle.degree (γ.map (midBasePhase 0 (.inl rfl)).continuous) =
      Circle.degree ((midpointCandidate i).map (midBasePhase 0 (.inl rfl)).continuous) := by
    dsimp only [γ]
    rw [degree_basedLoop_map, midpointCandidate_degree_B, midpointTrack_degree_B]
  have hC : Circle.degree (γ.map (midBasePhase 1 (.inr rfl)).continuous) =
      Circle.degree ((midpointCandidate i).map (midBasePhase 1 (.inr rfl)).continuous) := by
    dsimp only [γ]
    rw [degree_basedLoop_map, midpointCandidate_degree_C, midpointTrack_degree_C]
  have hh := stationaryProduct_same_class (midInCore i) (markedFiber i) β γ (midpointCandidate i)
    (midFiber_homotopic _ _ hF) hB hC
  dsimp only [γ] at hh
  rw [path_map_basedLoop τ (midpointTrack i) (midInCore i)] at hh
  let τ' := τ.map (midInCore i).continuous
  let δ := (midpointTrack i).map (midInCore i).continuous
  have hclass : oLoopClass (basedLoop β (basedLoop τ' δ)) =
      oLoopClass (basedLoop (β.trans τ') δ) :=
    congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq (basedLoop_nested_exterior β τ' δ))
  rw [hclass] at hh
  have hsource := (midpointTrack_apply i 0)
  rw [Path.source, Path.source] at hsource
  let α' := (β.trans τ').cast rfl hsource.symm
  have hα' : oLoopClass (basedLoop (β.trans τ') δ) = oLoopClass (basedLoop α' (sectionLoop i 0)) := by
    apply congrArg oLoopClass
    apply Path.ext
    funext t
    let x := β.trans τ'
    let η := sectionLoop i 0
    refine trans_pointwise (id : OSpace → OSpace) (id : OSpace → OSpace)
      (α := x.trans δ) (β := x.symm) (α' := α'.trans η) (β' := α'.symm) (fun s ↦ ?_)
      (fun _ ↦ rfl) t
    exact trans_pointwise (id : OSpace → OSpace) (id : OSpace → OSpace)
      (α := x) (β := δ) (α' := α') (β' := η) (fun _ ↦ rfl) (midpointTrack_apply i) s
  exact (oLoopClass_based_independent α α' _).trans (hα'.symm.trans hh)

private theorem midAt_A (i : Fin 2) {w : ℂ} (hw : w ∈ baseA) :
    midInCore i (markedFiber i, bundleBaseProjection (ptA (fiberBase, w))) =
      bundleInclusion (ptA (actualFiberMark i, w)) := by
  have he : (bundleBaseProjection (ptA (fiberBase, w))).val = w := by
    change (ptA (fiberBase, w)).proj = w
    rw [ptA_of_mem ⟨fiberBase_notMem, hw⟩]
    rfl
  rw [midInCore_A _ _ (show (bundleBaseProjection (ptA (fiberBase, w))).val ∈ baseA from he.symm ▸ hw)]
  exact congrArg (fun q : ℂ × ℂ ↦ bundleInclusion (ptA q)) (Prod.ext (mark_fiber_coord i) he)

private theorem midAt_B (i : Fin 2) {w : ℂ} (hw : w ∈ baseB) :
    midInCore i (markedFiber i, bundleBaseProjection (ptB (fiberBase, w))) =
      bundleInclusion (ptB (actualFiberMark i, w)) := by
  have he : (bundleBaseProjection (ptB (fiberBase, w))).val = w := by
    change (ptB (fiberBase, w)).proj = w
    rw [ptB_of_mem ⟨fiberBase_notMem, hw⟩]
    rfl
  rw [midInCore_B _ _ (show (bundleBaseProjection (ptB (fiberBase, w))).val ∈ baseB from he.symm ▸ hw)]
  exact congrArg (fun q : ℂ × ℂ ↦ bundleInclusion (ptB q)) (Prod.ext (mark_fiber_coord i) he)

private theorem midLegB_apply (i : Fin 2) (t : I) (h : halfTwist 1 (actualFiberMark i) = actualFiberMark i) :
    midInCore i (midLegB i t) = bundleInclusion (loopBAt (marked_puncture_free i) h t) := by
  change midInCore i (markedFiber i, bundleBaseProjection (loopB t)) = _
  unfold loopB loopBAt
  let j := fun x : BundleSpace ↦ midInCore i (markedFiber i, bundleBaseProjection x)
  refine trans_pointwise j bundleInclusion (fun s ↦ ?_) (fun s ↦ midAt_A i (segB₃_mem s)) t
  exact trans_pointwise j bundleInclusion (fun u ↦ midAt_B i (segB₁_mem u)) (fun u ↦ midAt_A i (segB₂_mem u)) s

private theorem midLegC_apply (i : Fin 2) (t : I) (h : fullTwist 1 (actualFiberMark i) = actualFiberMark i) :
    midInCore i (midLegC i t) = bundleInclusion (loopCAt (marked_puncture_free i) h t) := by
  change midInCore i (markedFiber i, bundleBaseProjection (loopC t)) = _
  unfold loopC loopCAt
  let j := fun x : BundleSpace ↦ midInCore i (markedFiber i, bundleBaseProjection x)
  refine trans_pointwise j bundleInclusion (fun s ↦ ?_) (fun s ↦ midAt_A i (segC₃_mem s)) t
  exact trans_pointwise j bundleInclusion (fun u ↦ midAt_A i (segC₁_mem u)) (fun u ↦ midAt_B i (segC₂_mem u)) s

private theorem midMeridian_apply (i : Fin 2) (t : I) :
    midInCore i (midMeridian i t) = bundleInclusion (ptA
      ((![(meridianCircle 3 t), (enclosingCircle.symm t)] : Fin 2 → ℂ) i,wUL)) := by
  rw [midInCore_A _ _ (show projectedBasepoint.val ∈ baseA from projectedBasepoint_val.symm ▸ wUL_mem)]
  exact congrArg (fun q : ℂ × ℂ ↦ bundleInclusion (ptA q))
    (Prod.ext (markedFiber_apply i t) projectedBasepoint_val)

private theorem midpointCandidate_word (i : Fin 2)
    (τ : Path bundleBase (ptA (actualFiberMark i,wUL)))
    (m : Path (ptA (actualFiberMark i,wUL)) (ptA (actualFiberMark i,wUL)))
    (hm : ∀ t : I, m t = ptA ((![(meridianCircle 3 t), (enclosingCircle.symm t)] : Fin 2 → ℂ) i,wUL))
    (hB : halfTwist 1 (actualFiberMark i) = actualFiberMark i)
    (hC : fullTwist 1 (actualFiberMark i) = actualFiberMark i)
    (α : Path oBase (stationaryMidpointStart i)) :
    oLoopClass (basedLoop α (sectionLoop i 0)) =
      oLoopClass (((basedLoop τ m).trans ((basedLoop τ (loopBAt (marked_puncture_free i) hB)).trans
        (basedLoop τ (loopCAt (marked_puncture_free i) hC))).symm).map bundleInclusion.continuous) := by
  let β : Path oBase (midInCore i (mark i)) := (τ.map bundleInclusion.continuous).cast rfl (midMark_apply i)
  have he := midpointTrack_class i β α
  let b := loopBAt (marked_puncture_free i) hB
  let c := loopCAt (marked_puncture_free i) hC
  let δ := m.trans (b.trans c).symm
  have hp (t : I) : midInCore i (midpointCandidate i t) = bundleInclusion (δ t) := by
    exact trans_pointwise (midInCore i) bundleInclusion
      (α := midMeridian i) (β := ((midLegB i).trans (midLegC i)).symm)
      (α' := m) (β' := (b.trans c).symm)
      (fun s ↦ (midMeridian_apply i s).trans (congrArg bundleInclusion (hm s).symm))
      (fun s ↦ trans_pointwise (midInCore i) bundleInclusion
        (α := midLegB i) (β := midLegC i) (α' := b) (β' := c)
        (fun t ↦ midLegB_apply i t hB) (fun t ↦ midLegC_apply i t hC) (unitInterval.symm s)) t
  have hpath : basedLoop β ((midpointCandidate i).map (midInCore i).continuous) =
      (basedLoop τ δ).map bundleInclusion.continuous := by
    apply Path.ext
    funext t
    let γ := (midpointCandidate i).map (midInCore i).continuous
    refine trans_pointwise (id : OSpace → OSpace) bundleInclusion
      (α := β.trans γ) (β := β.symm) (α' := τ.trans δ) (β' := τ.symm)
      (fun s ↦ ?_) (fun _ ↦ rfl) t
    exact trans_pointwise (id : OSpace → OSpace) bundleInclusion
      (α := β) (β := γ) (α' := τ) (β' := δ) (fun _ ↦ rfl) hp s
  refine he.trans ((congrArg oLoopClass hpath).trans ?_)
  have h₁ := (basedLoop_trans τ m (b.trans c).symm).symm
  have h₂ := (Path.Homotopic.refl (basedLoop τ m)).hcomp (basedLoop_symm τ (b.trans c))
  have h₃ := (Path.Homotopic.refl (basedLoop τ m)).hcomp (basedLoop_trans τ b c).symm.symm₂
  exact congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq ((h₁.trans (h₂.trans h₃)).map bundleInclusion))

private theorem coreClass_of_bundle_homotopy {γ δ : Path bundleBase bundleBase} (h : γ.Homotopic δ) :
    oLoopClass (γ.map bundleInclusion.continuous) = oLoopClass (δ.map bundleInclusion.continuous) :=
  congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq (h.map bundleInclusion))

private theorem coreClass_transport_square {p : BundleSpace} (τ : Path bundleBase p)
    (γ : Path p p) (δ : Path bundleBase bundleBase) (h : (τ.trans γ).Homotopic (δ.trans τ)) :
    oLoopClass ((basedLoop τ γ).map bundleInclusion.continuous) =
      oLoopClass (δ.map bundleInclusion.continuous) := by
  apply coreClass_of_bundle_homotopy ((h.hcomp (Path.Homotopic.refl τ.symm)).trans ?_)
  rw [← Path.Homotopic.Quotient.eq]
  simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]

private theorem outerTail_twist_norms (t : I) :
    (2 : ℝ) ^ 2 ≤ Complex.normSq (outerMeridianTail t) ∧
      (2 : ℝ) ^ 2 ≤ Complex.normSq (outerMeridianTail t - 2) := by
  have him : 3 ≤ (outerMeridianTail t).im := by
    rw [outerMeridianTail, segment_im]
    norm_num [fiberBase, outerMeridianTop, meridianTop, Complex.mul_im]
    linarith [t.property.1]
  constructor <;> simp only [Complex.normSq_apply, Complex.sub_im, Complex.im_ofNat, sub_zero]
  all_goals nlinarith [sq_nonneg (outerMeridianTail t).re, sq_nonneg (outerMeridianTail t - 2).re]

/-- The actual stationary sector section at `y` gives row 8 of Table 1,
with any basing into `O` (X l.525–535, 592). -/
theorem stationaryMidpointY_tableOne (α : Path oBase (stationaryMidpointStart 0)) :
    oLoopClass (basedLoop α (sectionLoop 0 0)) = tableOneImage 8 := by
  let m := fibA (meridianCircle 3) (meridianCircle_notMem (.inr (.inr rfl))) wUL_mem
  let b := loopBAt meridianTopY_notMem meridianTopY_halfTwist
  let c := loopCAt meridianTopY_notMem fullTwist_meridianTopY
  have h := midpointCandidate_word 0 fixedHoleYTail m (fun _ ↦ rfl)
    meridianTopY_halfTwist fullTwist_meridianTopY α
  have hy : oLoopClass ((basedLoop fixedHoleYTail m).map bundleInclusion.continuous) = oLoopClass oLoopY := by
    exact congrArg (fun γ : Path bundleBase bundleBase ↦ oLoopClass (γ.map bundleInclusion.continuous))
      (bundleMeridian_eq_basedLoop 3 (.inr (.inr rfl))).symm
  have hb : oLoopClass ((basedLoop fixedHoleYTail b).map bundleInclusion.continuous) = oLoopClass oLoopB :=
    coreClass_transport_square fixedHoleYTail b loopB
      (loopBAt_comm (meridianTail 3) (meridianTail_notMem 3)
        (fun s ↦ halfTwist_of_outer 1 (meridianTailY_outerB s)))
  have hc : oLoopClass ((basedLoop fixedHoleYTail c).map bundleInclusion.continuous) = oLoopClass oLoopX7 := rfl
  change oLoopClass (basedLoop α (sectionLoop 0 0)) =
    oLoopClass (((basedLoop fixedHoleYTail m).trans
      ((basedLoop fixedHoleYTail b).trans (basedLoop fixedHoleYTail c)).symm).map bundleInclusion.continuous) at h
  rw [h, Path.map_trans, ← Path.map_symm, Path.map_trans, oLoopClass_trans, oLoopClass_symm, oLoopClass_trans,
    hy, hb, hc, tableOneCoreImages.2.2.2.2.2.2.2.1]
  simp [oLoopX8Candidate]

/-- The polar product around the stationary middle puncture in the filled core. -/
def stationaryMiddleInCore : C((Circle × Ioo (0 : ℝ) (1 / 5)) × BundleBasePants, OSpace) := midInCore 0

/-- This product uses the argument and modulus of the ordinary displacement from three. -/
theorem stationaryMiddleInCore_apply (p : (Circle × Ioo (0 : ℝ) (1 / 5)) × BundleBasePants) :
    stationaryMiddleInCore p = seamOneChart.symm
      (((p.1.2.val : ℂ) * (p.1.1 : ℂ)) + 3, p.2.val) := rfl

/-- Both stationary slit inverses represent the same middle product chart in the core. -/
theorem seamOneChart_slit_reading {f w : ℂ} (hf : f ∈ seamOneFiber) :
    (w ∈ baseA → seamOneChart.symm (f, w) = bundleInclusion (ptA (f, w))) ∧
    (w ∈ baseB → seamOneChart.symm (f, w) = bundleInclusion (ptB (f, w))) :=
  ⟨fun ha ↦ stationaryInv_ptA seamOneFiber_fixed ⟨seamOneFiber_notMem_punctures _ hf, ha⟩ hf,
   fun hb ↦ stationaryInv_ptB seamOneFiber_fixed ⟨seamOneFiber_notMem_punctures _ hf, hb⟩ hf⟩

/-- A positive native middle-fiber turn over one clockwise circuit of both base
punctures represents row 8 of Table 1, for arbitrary basing. -/
theorem stationaryMiddleLoop_tableOneEight {p : (Circle × Ioo (0 : ℝ) (1 / 5)) × BundleBasePants}
    (γ : Path p p) (α : Path oBase (stationaryMiddleInCore p))
    (hf : Circle.degree (γ.map (continuous_fst.comp continuous_fst)) = 1)
    (hb : Circle.degree (γ.map ((basePuncturePhase 0 (.inl rfl)).continuous.comp continuous_snd)) = -1)
    (hc : Circle.degree (γ.map ((basePuncturePhase 1 (.inr rfl)).continuous.comp continuous_snd)) = -1) :
    oLoopClass (basedLoop α (γ.map stationaryMiddleInCore.continuous)) = tableOneImage 8 := by
  let : PathConnectedSpace BundleBasePants := BarAttachment.pantsPathConnected
  let : PathConnectedSpace MidRadius := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 5)).isPathConnected ⟨1 / 8, by norm_num⟩)
  let β : Path oBase (midInCore 0 (mark 0)) :=
    (fixedHoleYTail.map bundleInclusion.continuous).cast rfl (midMark_apply 0)
  let τ := PathConnectedSpace.somePath (X := MidProduct) (mark 0) p
  let η := basedLoop τ γ
  have hF := (degree_basedLoop_map τ γ midFiberPhase).trans (hf.trans (midpointCandidate_degree_fiber 0).symm)
  have hB := (degree_basedLoop_map τ γ (midBasePhase 0 (.inl rfl))).trans (hb.trans (midpointCandidate_degree_B 0).symm)
  have hC := (degree_basedLoop_map τ γ (midBasePhase 1 (.inr rfl))).trans (hc.trans (midpointCandidate_degree_C 0).symm)
  have h := stationaryProduct_same_class (midInCore 0) (markedFiber 0) β η (midpointCandidate 0)
    (midFiber_homotopic _ _ hF) hB hC
  dsimp only [η] at h
  rw [path_map_basedLoop] at h
  let k := τ.map (midInCore 0).continuous
  have move := congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq
    (basedLoop_nested_exterior β k (γ.map (midInCore 0).continuous)))
  let pathToStart := PathConnectedSpace.somePath (X := MidProduct) (mark 0) (((1 : Circle), midpointRadius 0), midpointBase)
  have hs := midpointTrack_apply 0 0
  rw [Path.source, Path.source] at hs
  let b := (β.trans (pathToStart.map (midInCore 0).continuous)).cast rfl hs.symm
  exact (oLoopClass_based_independent α (β.trans k) _).trans
    (move.symm.trans (h.trans ((midpointTrack_class 0 β b).symm.trans (stationaryMidpointY_tableOne b))))

private theorem outerBasedLegB_class :
    oLoopClass ((basedLoop fixedHoleZTail (loopBAt outerMeridianTop_notMem outerMeridianTop_halfTwist)).map
      bundleInclusion.continuous) = oLoopClass oLoopB :=
  coreClass_transport_square fixedHoleZTail _ loopB
    (loopBAt_comm outerMeridianTail outerMeridianTail_notMem (fun s ↦
      halfTwist_of_outer 1 (by simpa only [sub_zero] using (outerTail_twist_norms s).1)))

private theorem outerBasedLegC_class :
    oLoopClass ((basedLoop fixedHoleZTail (loopCAt outerMeridianTop_notMem outerMeridianTop_fullTwist)).map
      bundleInclusion.continuous) = oLoopClass oLoopX5 :=
  coreClass_transport_square fixedHoleZTail _ loopC
    (loopCAt_comm outerMeridianTail outerMeridianTail_notMem (fun s ↦
      fullTwist_of_outer 1 (outerTail_twist_norms s).2))

/-- The actual stationary sector section at `z` gives row 9 of Table 1,
with any basing into `O` (X l.525–535, 593). -/
theorem stationaryMidpointZ_tableOne (α : Path oBase (stationaryMidpointStart 1)) :
    oLoopClass (basedLoop α (sectionLoop 1 0)) = tableOneImage 9 := by
  let m := (fibA enclosingCircle enclosingCircle_notMem wUL_mem).symm
  let b := loopBAt outerMeridianTop_notMem outerMeridianTop_halfTwist
  let c := loopCAt outerMeridianTop_notMem outerMeridianTop_fullTwist
  have h := midpointCandidate_word 1 fixedHoleZTail m (fun _ ↦ rfl)
    outerMeridianTop_halfTwist outerMeridianTop_fullTwist α
  have hz : oLoopClass ((basedLoop fixedHoleZTail m).map bundleInclusion.continuous) = oLoopClass oLoopZ :=
    coreClass_of_bundle_homotopy (basedLoop_symm fixedHoleZTail (fibA enclosingCircle enclosingCircle_notMem wUL_mem))
  have hb : oLoopClass ((basedLoop fixedHoleZTail b).map bundleInclusion.continuous) = oLoopClass oLoopB :=
    outerBasedLegB_class
  have hc : oLoopClass ((basedLoop fixedHoleZTail c).map bundleInclusion.continuous) = oLoopClass oLoopX5 :=
    outerBasedLegC_class
  change oLoopClass (basedLoop α (sectionLoop 1 0)) =
    oLoopClass (((basedLoop fixedHoleZTail m).trans
      ((basedLoop fixedHoleZTail b).trans (basedLoop fixedHoleZTail c)).symm).map bundleInclusion.continuous) at h
  rw [h, Path.map_trans, ← Path.map_symm, Path.map_trans, oLoopClass_trans, oLoopClass_symm, oLoopClass_trans,
    hz, hb, hc, tableOneCoreImages.2.2.2.2.2.2.2.2.1]
  simp [oLoopX9Candidate]

open BarPantsCollar BarAttachment

private abbrev OuterProduct := Circle × (MidRadius × BundleBasePants)

private def outerProductInCore : C(OuterProduct, OSpace) :=
  (midInCore 1).comp ⟨fun p ↦ ((p.1, p.2.1), p.2.2), by fun_prop⟩

private def outerCollarPoint (p : Domain) : OuterProduct :=
  (p.1, ⟨fiberSeamRadius p.2.1 p.2.2, fiberSeamRadius_pos p.2.1.property _,
    by linarith [fiberSeamRadius_lt_bound p.2.1.property p.2.2, pantsTaper_lt_one p.2.1]⟩, p.2.1)

private theorem outerCollarPoint_apply (p : Domain) :
    outerProductInCore (outerCollarPoint p) = seamInCore barTwelveSeamPair 1 p := by
  change seamTwoChart.symm (_, _) = seamTwoChart.symm (seamTwoParam p)
  rw [seamTwoParam_apply]
  apply congrArg seamTwoChart.symm
  refine Prod.ext ?_ rfl
  change ((fiberSeamRadius p.2.1 p.2.2 : ℂ) * (p.1 : ℂ))⁻¹ = _
  simp [seamTwoCoord, mul_inv_rev, mul_comm]

/-- Pointwise equal loops represent the same homology class with any basing paths. -/
theorem basedClass_of_pointwise {x y : OSpace} (α : Path oBase x) (β : Path oBase y)
    {γ : Path x x} {δ : Path y y} (h : ∀ t, γ t = δ t) :
    oLoopClass (basedLoop α γ) = oLoopClass (basedLoop β δ) := by
  have hxy := γ.source.symm.trans ((h 0).trans δ.source)
  subst y
  rw [show γ = δ from Path.ext (funext h)]
  exact oLoopClass_based_independent _ _ _

/-- Every positive circle fiber of the actual seam-2 collar represents row 2 of
Table 1 in the core, with any path from the global basepoint (X l.571–595, 800–839). -/
theorem seamTwo_regularFiber_tableOne (p : Domain) (α : Path oBase (seamInCore barTwelveSeamPair 1 p)) :
    oLoopClass (basedLoop α ((circleFiberAt p).map (seamInCore barTwelveSeamPair 1).continuous)) =
      tableOneImage 2 := by
  let : PathConnectedSpace BundleBasePants := pantsPathConnected
  let : PathConnectedSpace MidRadius := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 5)).isPathConnected ⟨1 / 6, by norm_num⟩)
  let ref : OuterProduct := ((markedFiber 1).1, (markedFiber 1).2, projectedBasepoint)
  let τ : Path ref (outerCollarPoint p) := PathConnectedSpace.somePath _ _
  let f := outerProductInCore
  let β : Path oBase (f ref) :=
    (fixedHoleZTail.map bundleInclusion.continuous).cast rfl (midMark_apply 1)
  let m := (fibA enclosingCircle enclosingCircle_notMem wUL_mem).symm
  have transport := congrArg (PathGroup.map f ref) (conjPath_circleFiberAt τ)
  rw [PathGroup.map_conjPath, PathGroup.map_pathClass, PathGroup.map_pathClass] at transport
  have basedTransport := congrArg (PathGroup.conjPath β) transport
  rw [← PathGroup.conjPath_trans, PathGroup.conjPath_pathClass, PathGroup.conjPath_pathClass] at basedTransport
  calc
    _ = oLoopClass (basedLoop (β.trans (τ.map f.continuous))
        ((circleFiberAt (outerCollarPoint p)).map f.continuous)) :=
      basedClass_of_pointwise _ _ (fun t ↦ (outerCollarPoint_apply (circleFiberAt p t)).symm)
    _ = oLoopClass (basedLoop β ((circleFiberAt ref).map f.continuous)) :=
      congrArg (fun g ↦ (ospaceHurewicz g).toAdd) basedTransport
    _ = oLoopClass (basedLoop (fixedHoleZTail.map bundleInclusion.continuous)
        (m.map bundleInclusion.continuous)) := by
      apply basedClass_of_pointwise
      intro t
      refine Eq.trans ?_ (midMeridian_apply 1 t)
      change midInCore 1 ((Circle.expLoop t * (markedFiber 1).1, _), _) =
        midInCore 1 (((markedFiber 1).1 * Circle.expLoop t, _), _)
      rw [mul_comm]
      rfl
    _ = oLoopClass oLoopZ := by
      rw [← path_map_basedLoop fixedHoleZTail m bundleInclusion]
      exact coreClass_of_bundle_homotopy (basedLoop_symm fixedHoleZTail _)
    _ = _ := tableOneCoreImages.2.2.1.symm

private def outerCollarModel : C(Domain, MidProduct) where
  toFun p := ((p.1, (outerCollarPoint p).2.1), p.2.1)
  continuous_toFun := by
    have hr : Continuous (fun p : Domain ↦ fiberSeamRadius p.2.1 p.2.2) := by
      unfold fiberSeamRadius
      exact (continuous_const.mul (contDiff_unitSigmoid.continuous.comp continuous_snd.snd)).mul
        (contDiff_pantsTaper.continuous.comp (continuous_subtypeVal.comp continuous_snd.fst))
    exact (continuous_fst.prodMk (hr.subtype_mk _)).prodMk continuous_snd.fst

private abbrev outerLeg (r : Fin 3) := (legSectionLoop r).map outerCollarModel.continuous

private theorem outerLeg_degree_B (r : Fin 3) :
    Circle.degree ((outerLeg r).map (midBasePhase 0 (.inl rfl)).continuous) =
      (![1, 0, -1] : Fin 3 → ℤ) r := by
  refine (Circle.degree_congr _ (phaseLoop (PantsShear.legLoop r) (fun t ↦ (legLoop_mem r t).1)) ?_).trans
    (degree_leg_zero r)
  intro t
  apply Circle.ext
  change phase (PantsShear.legLoop r t - 0) = phase (PantsShear.legLoop r t)
  rw [sub_zero]

private theorem outerLeg_degree_C (r : Fin 3) :
    Circle.degree ((outerLeg r).map (midBasePhase 1 (.inr rfl)).continuous) =
      (![0, 1, -1] : Fin 3 → ℤ) r :=
  (Circle.degree_congr _ (phaseLoop (subOneLoop (PantsShear.legLoop r))
    (fun t ↦ sub_ne_zero.mpr (legLoop_mem r t).2)) (fun _ ↦ rfl)).trans (degree_leg_one r)

private theorem outerLeg_class (r : Fin 3) (α : Path oBase (seamInCore barTwelveSeamPair 1 (legParamBase r)))
    (δ : Path (mark 1) (mark 1)) (β : Path oBase (midInCore 1 (mark 1)))
    (hf : Circle.degree (δ.map midFiberPhase.continuous) = 0)
    (hb : Circle.degree (δ.map (midBasePhase 0 (.inl rfl)).continuous) = (![1, 0, -1] : Fin 3 → ℤ) r)
    (hc : Circle.degree (δ.map (midBasePhase 1 (.inr rfl)).continuous) = (![0, 1, -1] : Fin 3 → ℤ) r) :
    oLoopClass (basedLoop α ((legSectionLoop r).map (seamInCore barTwelveSeamPair 1).continuous)) =
      oLoopClass (basedLoop β (δ.map (midInCore 1).continuous)) := by
  let : PathConnectedSpace BundleBasePants := pantsPathConnected
  let : PathConnectedSpace MidRadius := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 5)).isPathConnected ⟨1 / 6, by norm_num⟩)
  let τ : Path (mark 1) (outerCollarModel (legParamBase r)) := PathConnectedSpace.somePath _ _
  let γ := basedLoop τ (outerLeg r)
  have hF : Circle.degree (γ.map midFiberPhase.continuous) = Circle.degree (δ.map midFiberPhase.continuous) := by
    rw [degree_basedLoop_map, hf]
    exact Circle.degree_refl 1
  have hB : Circle.degree (γ.map (midBasePhase 0 (.inl rfl)).continuous) = _ :=
    (degree_basedLoop_map τ _ _).trans ((outerLeg_degree_B r).trans hb.symm)
  have hC : Circle.degree (γ.map (midBasePhase 1 (.inr rfl)).continuous) = _ :=
    (degree_basedLoop_map τ _ _).trans ((outerLeg_degree_C r).trans hc.symm)
  have h := stationaryProduct_same_class (midInCore 1) (markedFiber 1) β γ δ (midFiber_homotopic _ _ hF) hB hC
  dsimp only [γ] at h
  rw [path_map_basedLoop τ (outerLeg r) (midInCore 1)] at h
  refine Eq.trans (basedClass_of_pointwise α (β.trans (τ.map (midInCore 1).continuous))
    (γ := (legSectionLoop r).map _) (δ := (outerLeg r).map (midInCore 1).continuous)
    (fun t ↦ (outerCollarPoint_apply (legSectionLoop r t)).symm)) ?_
  exact (congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq
    (basedLoop_nested_exterior β (τ.map (midInCore 1).continuous) _).symm)).trans h

private abbrev outerMarkTail : Path oBase (midInCore 1 (mark 1)) :=
  (fixedHoleZTail.map bundleInclusion.continuous).cast rfl (midMark_apply 1)

/-- The first seam-2 leg in the actual bar-12 collar represents the B section,
row 4 of Table 1, for any basing into the core (X l.571–595, 800–839). -/
theorem seamTwo_legB_tableOne (α : Path oBase (seamInCore barTwelveSeamPair 1 (legParamBase 0))) :
    oLoopClass (basedLoop α ((legSectionLoop 0).map (seamInCore barTwelveSeamPair 1).continuous)) =
      tableOneImage 4 := by
  refine (outerLeg_class 0 α (midLegB 1) outerMarkTail (Circle.degree_refl _)
    projectedLoopB_degree_B projectedLoopB_degree_C).trans ?_
  have h := outerBasedLegB_class
  rw [path_map_basedLoop] at h
  exact (basedClass_of_pointwise _ _ (fun t ↦ midLegB_apply 1 t outerMeridianTop_halfTwist)).trans
    (h.trans tableOneCoreImages.2.2.2.2.1.symm)

/-- The second seam-2 leg in the actual bar-12 collar represents the C section,
row 5 of Table 1, for any basing into the core (X l.571–595, 800–839). -/
theorem seamTwo_legC_tableOne (α : Path oBase (seamInCore barTwelveSeamPair 1 (legParamBase 1))) :
    oLoopClass (basedLoop α ((legSectionLoop 1).map (seamInCore barTwelveSeamPair 1).continuous)) =
      tableOneImage 5 := by
  refine (outerLeg_class 1 α (midLegC 1) outerMarkTail (Circle.degree_refl _)
    projectedLoopC_degree_B projectedLoopC_degree_C).trans ?_
  have h := outerBasedLegC_class
  rw [path_map_basedLoop] at h
  exact (basedClass_of_pointwise _ _ (fun t ↦ midLegC_apply 1 t outerMeridianTop_fullTwist)).trans
    (h.trans tableOneCoreImages.2.2.2.2.2.1.symm)

private def midpointExteriorFiber (u : Circle) : StationaryExteriorFiber :=
  ⟨10 * ((u⁻¹ : Circle) : ℂ), by
    have h := norm_sub_norm_le (10 * ((u⁻¹ : Circle) : ℂ)) (1 : ℂ)
    rw [norm_mul, Circle.norm_coe, mul_one, norm_one] at h
    rw [show ‖(10 : ℂ)‖ = 10 by norm_num] at h
    linarith⟩

private abbrev midpointExterior :=
  (Circle.expLoop.map (f := midpointExteriorFiber) ((continuous_const.mul
    ((continuous_subtypeVal : Continuous (fun u : Circle ↦ (u : ℂ))).comp
      (continuous_inv : Continuous (Inv.inv : Circle → Circle)))).subtype_mk _)).prod midpointBasePath

private theorem midpointExterior_apply (t : I) :
    bundleInclusion (stationaryExteriorMap (midpointExterior t)) = sectionLoop 1 0 t := by
  rw [← midpointTrack_apply 1]
  have e : (midpointExterior t).1.val = (midCoord 1 (midpointTrack 1 t)).1 := by
    change 10 * ((Circle.expLoop t)⁻¹ : Circle) = (((1 / 10 : ℝ) : ℂ) * (Circle.expLoop t : ℂ))⁻¹
    rw [Circle.coe_inv, mul_inv_rev, mul_comm]
    norm_num
  have h : (midpointExterior t).2.val ∈ baseA ∪ baseB :=
    baseA_union_baseB.symm ▸ (midpointExterior t).2.property
  rcases h with ha | hb
  · rw [stationaryExteriorMap_A _ ha, midInCore_A _ _ ha]
    exact congrArg (fun z : ℂ ↦ bundleInclusion (ptA (z, (midpointExterior t).2.val))) e
  · rw [stationaryExteriorMap_B _ hb, midInCore_B _ _ hb]
    exact congrArg (fun z : ℂ ↦ bundleInclusion (ptB (z, (midpointExterior t).2.val))) e

private theorem midpointExterior_degree :
    Circle.degree (midpointExterior.map (stationaryExteriorPhase.continuous.comp continuous_fst)) = -1 := by
  have h : Circle.degree (midpointExterior.map (stationaryExteriorPhase.continuous.comp continuous_fst)) =
      Circle.degree Circle.expLoop.inv := by
    apply Circle.degree_eq_of_norm_sub_lt _ _ (z := fun t ↦ (midpointExterior t).1.val - 1)
      (w := fun t ↦ (midpointExterior t).1.val) (fun _ ↦ rfl)
    · intro t
      let u : Circle := (Circle.expLoop t)⁻¹
      change (u : ℂ) = (10 * (u : ℂ)) / ↑‖10 * (u : ℂ)‖
      rw [norm_mul, Circle.norm_coe, mul_one, show ‖(10 : ℂ)‖ = 10 by norm_num]
      push_cast
      ring
    · intro t
      change ‖10 * (((Circle.expLoop t)⁻¹ : Circle) : ℂ) - 1 -
        10 * (((Circle.expLoop t)⁻¹ : Circle) : ℂ)‖ < ‖10 * (((Circle.expLoop t)⁻¹ : Circle) : ℂ)‖
      rw [sub_right_comm, sub_self, norm_mul, Circle.norm_coe, mul_one]
      norm_num
  simpa [Circle.degree_inv] using h

/-- An exterior product loop with three clockwise windings represents row 9, with
arbitrary basing. The actual stationary midpoint supplies the reference loop. -/
theorem exteriorLoop_tableOneNine {p : StationaryExteriorFiber × BundleBasePants} (γ : Path p p)
    (α : Path oBase (bundleInclusion (stationaryExteriorMap p)))
    (hf : Circle.degree (γ.map (stationaryExteriorPhase.continuous.comp continuous_fst)) = -1)
    (hb : Circle.degree (γ.map ((basePuncturePhase 0 (.inl rfl)).continuous.comp continuous_snd)) = -1)
    (hc : Circle.degree (γ.map ((basePuncturePhase 1 (.inr rfl)).continuous.comp continuous_snd)) = -1) :
    oLoopClass (basedLoop α (γ.map (bundleInclusion.comp stationaryExteriorMap).continuous)) =
      tableOneImage 9 := by
  let : PathConnectedSpace BundleBasePants := BarAttachment.pantsPathConnected
  let τ := PathConnectedSpace.somePath (X := StationaryExteriorFiber × BundleBasePants)
    p (midpointExteriorFiber 1, midpointBase)
  let β := α.trans (τ.map (bundleInclusion.comp stationaryExteriorMap).continuous)
  have he := exteriorProduct_same_class_of_degrees γ midpointExterior α β
    (hf.trans midpointExterior_degree.symm) (hb.trans (midpointTrack_degree_B 1).symm)
    (hc.trans (midpointTrack_degree_C 1).symm)
  have hs := midpointExterior_apply 0
  rw [Path.source, Path.source] at hs
  exact he.trans ((basedClass_of_pointwise β (β.cast rfl hs.symm) (midpointExterior_apply)).trans
    (stationaryMidpointZ_tableOne _))

end ExoticS4.KnotBar
