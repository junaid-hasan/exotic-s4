module

public import ExoticS4.Paper.Manifold.CoreWinding

/-!
# The marked loops in the base of the starting bundle

The stationary fiber point above the three punctures gives a continuous
section across both original slit charts. The projection kills the three
fiber meridians, so the two marked projected loops generate the
fundamental group of the actual punctured base (X l.467–475, 733–741).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

/-- The base pair of pants of the original slit bundle (X l.469–475). -/
abbrev BundleBasePants := {w : ℂ // w ≠ 0 ∧ w ≠ 1}

private theorem bundleProj_mem (x : BundleSpace) : x.proj ≠ 0 ∧ x.proj ≠ 1 :=
  show x.proj ∈ {w : ℂ | w ≠ 0 ∧ w ≠ 1} from by
    rw [← BundleSpace.range_proj]
    exact mem_range_self x

/-- The bundle projection with its image restricted to the punctured base. -/
def bundleBaseProjection : C(BundleSpace, BundleBasePants) :=
  ⟨fun x ↦ ⟨x.proj, bundleProj_mem x⟩, BundleSpace.continuous_proj.subtype_mk _⟩

private def stationarySection (w : ℂ) : BundleSpace := by
  classical
  exact if w ∈ baseA then ptA (fiberBase, w) else ptB (fiberBase, w)

private theorem stationarySection_A {w : ℂ} (h : w ∈ baseA) :
    stationarySection w = ptA (fiberBase, w) := by simp [stationarySection, h]

private theorem stationarySection_B {w : ℂ} (h : w ∈ baseB) :
    stationarySection w = ptB (fiberBase, w) := by
  by_cases ha : w ∈ baseA
  · rw [stationarySection_A ha]
    exact ptA_eq_ptB_of_fixed fiberBase_notMem (mem_baseA_and_baseB.mp ⟨ha, h⟩)
      (pw_fiberBase (-1) w)
  · simp [stationarySection, ha]

private theorem stationarySection_continuous :
    ContinuousOn stationarySection {w | w ≠ 0 ∧ w ≠ 1} := by
  rw [← baseA_union_baseB, continuousOn_union_iff_of_isOpen isOpen_baseA isOpen_baseB]
  have h : Continuous (fun w : ℂ ↦ (fiberBase, w)) := continuous_const.prodMk continuous_id
  exact ⟨(continuousOn_ptA.comp (h.continuousOn (s := baseA))
      (fun w hw ↦ ⟨fiberBase_notMem, hw⟩)).congr (fun _ hw ↦ stationarySection_A hw),
    (continuousOn_ptB.comp (h.continuousOn (s := baseB))
      (fun w hw ↦ ⟨fiberBase_notMem, hw⟩)).congr (fun _ hw ↦ stationarySection_B hw)⟩

/-- The constant fiber point `3i` is fixed by both transitions. It yields a
section over the entire base, with the original marked basepoint
(X l.469–475, 733–741). -/
def bundleBaseSection : C(BundleBasePants, BundleSpace) :=
  ⟨fun w ↦ stationarySection w, stationarySection_continuous.comp_continuous
    continuous_subtypeVal Subtype.property⟩

private theorem proj_ptA_at {f w : ℂ} (hf : f ∉ punctures) (hw : w ∈ baseA) :
    (ptA (f, w)).proj = w := by
  rw [ptA_of_mem ⟨hf, hw⟩]
  rfl

private theorem proj_ptB_at {f w : ℂ} (hf : f ∉ punctures) (hw : w ∈ baseB) :
    (ptB (f, w)).proj = w := by
  rw [ptB_of_mem ⟨hf, hw⟩]
  rfl

theorem bundleBaseProjection_section (w : BundleBasePants) :
    bundleBaseProjection (bundleBaseSection w) = w := by
  apply Subtype.ext
  change (stationarySection w).proj = w.val
  have hw : w.val ∈ baseA ∪ baseB := baseA_union_baseB.symm ▸ w.property
  rcases hw with h | h
  · rw [stationarySection_A h, proj_ptA_at fiberBase_notMem h]
  · rw [stationarySection_B h, proj_ptB_at fiberBase_notMem h]

/-- The basepoint of the projected B and C loops. -/
abbrev projectedBasepoint : BundleBasePants := bundleBaseProjection bundleBase

theorem bundleBaseSection_point : bundleBaseSection projectedBasepoint = bundleBase := by
  change stationarySection (BundleSpace.proj bundleBase) = bundleBase
  rw [show BundleSpace.proj bundleBase = wUL from proj_ptA_at fiberBase_notMem wUL_mem,
    stationarySection_A wUL_mem]
  rfl

/-- The projected positive B section. -/
def projectedLoopB : Path projectedBasepoint projectedBasepoint :=
  loopB.map bundleBaseProjection.continuous

/-- The projected positive C section. -/
def projectedLoopC : Path projectedBasepoint projectedBasepoint :=
  loopC.map bundleBaseProjection.continuous

private theorem bundleBaseProjection_meridian (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    (bundleMeridian c hc).map bundleBaseProjection.continuous = Path.refl projectedBasepoint := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change (ptA (artinMeridian c t, wUL)).proj = bundleBase.proj
  rw [proj_ptA_at (artinMeridian_notMem hc t) wUL_mem,
    show bundleBase.proj = wUL from proj_ptA_at fiberBase_notMem wUL_mem]

theorem bundleBaseProjection_fundamentalGroup_surjective :
    Function.Surjective (FundamentalGroup.map bundleBaseProjection bundleBase) := by
  intro g
  let γ : Path projectedBasepoint projectedBasepoint := Quotient.out (FundamentalGroup.toPath g)
  let γ' := (γ.map bundleBaseSection.continuous).cast
    bundleBaseSection_point.symm bundleBaseSection_point.symm
  refine ⟨FundamentalGroup.fromPath (.mk γ'), ?_⟩
  rw [TauCeti.FundamentalGroup.map_fromPath]
  have hγ : γ'.map bundleBaseProjection.continuous = γ := by
    apply Path.ext
    funext t
    exact bundleBaseProjection_section (γ t)
  rw [hγ]
  exact FundamentalGroup.fromPath_mk_out g

/-- The two marked projections generate the fundamental group of the
geometric base (X l.469–470, 573, 733–741). -/
theorem projectedLoops_generate : Subgroup.closure
    {FundamentalGroup.fromPath (.mk projectedLoopB),
      FundamentalGroup.fromPath (.mk projectedLoopC)} = ⊤ := by
  let φ := FundamentalGroup.map bundleBaseProjection bundleBase
  let K : Subgroup (FundamentalGroup BundleBasePants projectedBasepoint) :=
    Subgroup.closure {FundamentalGroup.fromPath (.mk projectedLoopB),
      FundamentalGroup.fromPath (.mk projectedLoopC)}
  have hK : Subgroup.closure {
      FundamentalGroup.fromPath (.mk bundleP), FundamentalGroup.fromPath (.mk bundleQ),
      FundamentalGroup.fromPath (.mk bundleY), FundamentalGroup.fromPath (.mk loopB),
      FundamentalGroup.fromPath (.mk loopC)} ≤ K.comap φ := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [mem_insert_iff, mem_singleton_iff] at hg
    change φ g ∈ K
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · rw [show φ (FundamentalGroup.fromPath (.mk bundleP)) =
          FundamentalGroup.fromPath (.mk (bundleP.map bundleBaseProjection.continuous)) from rfl,
        bundleP, bundleBaseProjection_meridian]
      exact K.one_mem
    · rw [show φ (FundamentalGroup.fromPath (.mk bundleQ)) =
          FundamentalGroup.fromPath (.mk (bundleQ.map bundleBaseProjection.continuous)) from rfl,
        bundleQ, bundleBaseProjection_meridian]
      exact K.one_mem
    · rw [show φ (FundamentalGroup.fromPath (.mk bundleY)) =
          FundamentalGroup.fromPath (.mk (bundleY.map bundleBaseProjection.continuous)) from rfl,
        bundleY, bundleBaseProjection_meridian]
      exact K.one_mem
    · exact Subgroup.subset_closure (.inl rfl)
    · exact Subgroup.subset_closure (.inr rfl)
  rw [bundleMarked_generate] at hK
  apply top_unique
  intro g _
  obtain ⟨pre, rfl⟩ := bundleBaseProjection_fundamentalGroup_surjective g
  exact hK (Subgroup.mem_top pre)

/-- The bundle projection of the marked C loop is its three base segments. -/
theorem loopC_proj (t : I) : BundleSpace.proj (loopC t) =
    (((Path.segment wUL wLR).trans (Path.segment wLR wUR)).trans
      (Path.segment wUR wUL)) t := by
  unfold loopC loopCAt
  refine trans_pointwise BundleSpace.proj id (fun s ↦ ?_) (fun s ↦ ?_) t
  · refine trans_pointwise BundleSpace.proj id (fun u ↦ ?_) (fun u ↦ ?_) s
    · exact proj_ptA_at (f := fiberBase) fiberBase_notMem (segC₁_mem u)
    · exact proj_ptB_at (f := fiberBase) fiberBase_notMem (segC₂_mem u)
  · exact proj_ptA_at (f := fiberBase) fiberBase_notMem (segC₃_mem s)

/-- The normalized phase around a specified puncture of the base. -/
def basePuncturePhase (c : ℂ) (hc : c = 0 ∨ c = 1) : C(BundleBasePants, Circle) :=
  let h (w : BundleBasePants) : (w : ℂ) - c ≠ 0 :=
    sub_ne_zero.mpr (hc.elim (fun e ↦ e.symm ▸ w.property.1) (fun e ↦ e.symm ▸ w.property.2))
  ⟨fun w ↦ PantsShear.circlePhase ((w : ℂ) - c) (h w),
    (PantsShear.contDiffOn_phase.continuousOn.comp_continuous
      (continuous_subtypeVal.sub continuous_const) h).subtype_mk _⟩

private def shiftedPath {a b : ℂ} (γ : Path a b) : Path (a - 1) (b - 1) :=
  γ.map (continuous_id.sub continuous_const)

private theorem cEdgeOne_neg_slit (t : I) :
    -shiftedPath (Path.segment wUL wLR) t ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  change 0 < (-(Path.segment wUL wLR t - 1)).re ∨
    (-(Path.segment wUL wLR t - 1)).im ≠ 0
  rw [Complex.neg_re, Complex.neg_im, Complex.sub_im, Complex.one_im, sub_zero]
  by_cases h : (Path.segment wUL wLR t).im = 0
  · have ht : (t : ℝ) = 1 / 2 := by
      rw [segment_im] at h
      norm_num [wUL, wLR] at h
      linarith
    left
    rw [Complex.sub_re, Complex.one_re, segment_re, ht]
    norm_num [wUL, wLR]
  · exact .inr (neg_ne_zero.mpr h)

private theorem cEdgeTwo_slit (t : I) :
    shiftedPath (Path.segment wLR wUR) t ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  change 0 < (Path.segment wLR wUR t - 1).re
  rw [Complex.sub_re, Complex.one_re, segment_re]
  norm_num [wLR, wUR]

private theorem cEdgeThree_slit (t : I) :
    shiftedPath (Path.segment wUR wUL) t ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  right
  change (Path.segment wUR wUL t - 1).im ≠ 0
  rw [Complex.sub_im, Complex.one_im, sub_zero, segment_im]
  norm_num [wUR, wUL]

private theorem cEdgeOne_ne (t : I) : shiftedPath (Path.segment wUL wLR) t ≠ 0 :=
  neg_ne_zero.mp (Complex.slitPlane_ne_zero (cEdgeOne_neg_slit t))

private def cTrianglePhase :=
  ((phasePath (shiftedPath (Path.segment wUL wLR)) cEdgeOne_ne).trans
    (phasePath (shiftedPath (Path.segment wLR wUR))
      (fun t ↦ Complex.slitPlane_ne_zero (cEdgeTwo_slit t)))).trans
    (phasePath (shiftedPath (Path.segment wUR wUL))
      (fun t ↦ Complex.slitPlane_ne_zero (cEdgeThree_slit t)))

private theorem cTrianglePhase_degree : Circle.degree cTrianglePhase = 1 := by
  have h := Circle.angleChange_eq_degree_mul cTrianglePhase
  unfold cTrianglePhase at h
  rw [Circle.angleChange_trans, Circle.angleChange_trans,
    phasePath_angleChange_neg _ cEdgeOne_neg_slit, phasePath_angleChange _ cEdgeTwo_slit,
    phasePath_angleChange _ cEdgeThree_slit,
    Complex.arg_neg_eq_arg_add_pi_of_im_neg (show (wLR - 1).im < 0 by norm_num [wLR]),
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos (show 0 < (wUL - 1).im by norm_num [wUL])] at h
  change _ = (Circle.degree cTrianglePhase : ℝ) * (2 * Real.pi) at h
  have heq : (1 : ℝ) * (2 * Real.pi) = (Circle.degree cTrianglePhase : ℝ) * (2 * Real.pi) :=
    (by linear_combination h)
  exact_mod_cast (mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0) heq).symm

/-- The actual C path projects with positive winding one around the C
puncture (X l.470, 733–741). -/
theorem projectedLoopC_degree_C :
    Circle.degree (projectedLoopC.map (basePuncturePhase 1 (.inr rfl)).continuous) = 1 := by
  apply (Circle.degree_congr _ cTrianglePhase ?_).trans cTrianglePhase_degree
  intro t
  apply Circle.ext
  change PantsShear.phase (BundleSpace.proj (loopC t) - 1) = _
  rw [loopC_proj]
  unfold cTrianglePhase
  exact trans_pointwise (fun z : ℂ ↦ PantsShear.phase (z - 1)) (fun z : Circle ↦ (z : ℂ))
    (fun s ↦ trans_pointwise (fun z : ℂ ↦ PantsShear.phase (z - 1)) (fun z : Circle ↦ (z : ℂ))
      (fun _ ↦ rfl) (fun _ ↦ rfl) s) (fun _ ↦ rfl) t

/-- The actual B path winds once in the positive direction around B. -/
theorem projectedLoopB_degree_B :
    Circle.degree (projectedLoopB.map (basePuncturePhase 0 (.inl rfl)).continuous) = 1 := by
  refine (Circle.degree_congr _ _ ?_).trans degree_oLoopB_phase
  intro t
  apply Circle.ext
  change PantsShear.phase (BundleSpace.proj (loopB t) - 0) =
    PantsShear.phase (filledBase (bundleInclusion (loopB t)))
  simp

private theorem circlePhase_ne_one {z : ℂ} (h : z.re < 0) (hz : z ≠ 0) :
    PantsShear.circlePhase z hz ≠ 1 := by
  intro h'
  have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
  have he : z / (‖z‖ : ℂ) = 1 := congrArg (fun u : Circle ↦ (u : ℂ)) h'
  rw [div_eq_iff hzn, one_mul] at he
  rw [he, Complex.ofReal_re] at h
  exact (norm_nonneg z).not_gt h

private theorem circlePhase_ne_neg_one {z : ℂ} (h : z ∈ Complex.slitPlane) (hz : z ≠ 0) :
    PantsShear.circlePhase z hz ≠ -1 := by
  intro h'
  have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
  have he : z / (‖z‖ : ℂ) = -1 := congrArg (fun u : Circle ↦ (u : ℂ)) h'
  rw [div_eq_iff hzn, neg_one_mul] at he
  rw [Complex.mem_slitPlane_iff, he, Complex.neg_re, Complex.ofReal_re,
    Complex.neg_im, Complex.ofReal_im, neg_zero] at h
  exact h.elim (fun h ↦ by linarith [norm_nonneg z]) (fun h ↦ h rfl)

private theorem trans_mem {X : Type} [TopologicalSpace X] {a b c : X} {U : Set X}
    (α : Path a b) (β : Path b c) (hα : ∀ t, α t ∈ U)
    (hβ : ∀ t, β t ∈ U) (t : I) : (α.trans β) t ∈ U := by
  rw [Path.trans_apply]
  split
  · exact hα _
  · exact hβ _

private theorem bTriangle_re_lt_one (t : I) : (BundleSpace.proj (loopB t)).re < 1 := by
  rw [loopB_proj]
  change _ ∈ {w : ℂ | w.re < 1}
  apply trans_mem
  · apply trans_mem
    · intro t
      change (Path.segment wUL wLL t).re < 1
      rw [segment_re]
      norm_num [wUL, wLL]
    · intro t
      change (Path.segment wLL wMid t).re < 1
      rw [segment_re]
      norm_num [wLL, wMid]
      linarith [t.property.2]
  · intro t
    change (Path.segment wMid wUL t).re < 1
    rw [segment_re]
    norm_num [wMid, wUL]
    linarith [t.property.1]

/-- The B section stays in a half-plane to the left of C. -/
theorem projectedLoopB_degree_C :
    Circle.degree (projectedLoopB.map (basePuncturePhase 1 (.inr rfl)).continuous) = 0 := by
  apply Circle.degree_eq_zero_of_forall_ne (c := 1)
  intro t
  have hn : BundleSpace.proj (loopB t) - 1 ≠ 0 := sub_ne_zero.mpr (bundleProj_mem _).2
  change PantsShear.circlePhase (BundleSpace.proj (loopB t) - 1) hn ≠ 1
  apply circlePhase_ne_one
  rw [Complex.sub_re, Complex.one_re]
  linarith [bTriangle_re_lt_one t]

private theorem cTriangle_slit (t : I) : BundleSpace.proj (loopC t) ∈ Complex.slitPlane := by
  rw [loopC_proj]
  apply trans_mem
  · apply trans_mem
    · intro t
      rcases segC₁_mem t with h | h
      · exact Complex.mem_slitPlane_iff.mpr (.inr h)
      · exact Complex.mem_slitPlane_iff.mpr (.inl h.1)
    · intro t
      apply Complex.mem_slitPlane_iff.mpr
      left
      rw [segment_re]
      norm_num [wLR, wUR]
  · intro t
    rcases segC₃_mem t with h | h
    · exact Complex.mem_slitPlane_iff.mpr (.inr h)
    · exact Complex.mem_slitPlane_iff.mpr (.inl h.1)

/-- The C section stays in the usual slit plane for the B puncture. -/
theorem projectedLoopC_degree_B :
    Circle.degree (projectedLoopC.map (basePuncturePhase 0 (.inl rfl)).continuous) = 0 := by
  apply Circle.degree_eq_zero_of_forall_ne (c := -1)
  intro t
  have hn : BundleSpace.proj (loopC t) - 0 ≠ 0 := sub_ne_zero.mpr (bundleProj_mem _).1
  change PantsShear.circlePhase (BundleSpace.proj (loopC t) - 0) hn ≠ -1
  apply circlePhase_ne_neg_one
  simpa only [sub_zero] using cTriangle_slit t

/-- Integer winding about a puncture, viewed as a group homomorphism. -/
def basePunctureWinding (c : ℂ) (hc : c = 0 ∨ c = 1) :
    FundamentalGroup BundleBasePants projectedBasepoint →* Multiplicative ℤ :=
  (Circle.fundamentalGroupMulEquiv _).toMonoidHom.comp
    (FundamentalGroup.map (basePuncturePhase c hc) projectedBasepoint)

theorem basePunctureWinding_loop (c : ℂ) (hc : c = 0 ∨ c = 1)
    (γ : Path projectedBasepoint projectedBasepoint) :
    (basePunctureWinding c hc (FundamentalGroup.fromPath (.mk γ))).toAdd =
      Circle.degree (γ.map (basePuncturePhase c hc).continuous) := by
  change ((Circle.fundamentalGroupMulEquiv _) (FundamentalGroup.map (basePuncturePhase c hc) _
    (FundamentalGroup.fromPath (.mk γ)))).toAdd = _
  rw [TauCeti.FundamentalGroup.map_fromPath, Circle.fundamentalGroupMulEquiv_fromPath]
  rfl

/-- An abelian reading of a base loop is determined by its two integer
windings evaluated on the actual B and C marks (X l.469–475, 571–574). -/
theorem baseLoop_abelian_reading {G : Type} [CommGroup G]
    (φ : FundamentalGroup BundleBasePants projectedBasepoint →* G)
    (γ : Path projectedBasepoint projectedBasepoint) :
    φ (FundamentalGroup.fromPath (.mk γ)) =
      (φ (FundamentalGroup.fromPath (.mk projectedLoopB))) ^
        (Circle.degree (γ.map (basePuncturePhase 0 (.inl rfl)).continuous)) *
      (φ (FundamentalGroup.fromPath (.mk projectedLoopC))) ^
        (Circle.degree (γ.map (basePuncturePhase 1 (.inr rfl)).continuous)) := by
  classical
  let b := FundamentalGroup.fromPath (.mk projectedLoopB)
  let c := FundamentalGroup.fromPath (.mk projectedLoopC)
  let dB := basePunctureWinding 0 (.inl rfl)
  let dC := basePunctureWinding 1 (.inr rfl)
  have hg (g : FundamentalGroup BundleBasePants projectedBasepoint) :
      g ∈ Subgroup.closure {b, c} := projectedLoops_generate.symm ▸ Subgroup.mem_top g
  have h (g : FundamentalGroup BundleBasePants projectedBasepoint) :
      φ g = φ b ^ (dB g).toAdd * φ c ^ (dC g).toAdd := by
    induction hg g using Subgroup.closure_induction with
    | mem v hv =>
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · simp [b, dB, dC, basePunctureWinding_loop, projectedLoopB_degree_B, projectedLoopB_degree_C]
      · simp [c, dB, dC, basePunctureWinding_loop, projectedLoopC_degree_B, projectedLoopC_degree_C]
    | one => simp
    | mul x y _ _ hx hy =>
      rw [map_mul φ, hx, hy, map_mul dB, map_mul dC]
      change _ = φ b ^ ((dB x).toAdd + (dB y).toAdd) * φ c ^ ((dC x).toAdd + (dC y).toAdd)
      rw [zpow_add, zpow_add]
      ac_rfl
    | inv x _ hx =>
      rw [map_inv φ, hx, map_inv dB, map_inv dC]
      change _ = φ b ^ (-(dB x).toAdd) * φ c ^ (-(dC x).toAdd)
      rw [zpow_neg, zpow_neg, mul_inv_rev]
      ac_rfl
  simpa only [b, c, dB, dC, basePunctureWinding_loop] using h (FundamentalGroup.fromPath (.mk γ))

end ExoticS4.KnotBar
