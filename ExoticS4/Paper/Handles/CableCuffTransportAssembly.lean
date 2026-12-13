/-
Paper X §2.2–2.3 (l.619–648), §4 (l.1619–1629), and §9 (l.5844–5871) cable/cuff
transport assembly:
1. Cable bar 67 tapered core diffeomorphism, slope/meridian winding, and A-end midpoint
   homology (`CableBarMatchPackage`).
2. Rounded product-bar Heegaard splitting, disjoint thin theta self-collars, cut components,
   and pants boundary incidence (`ProductBarThetaPackage`).
3. Cable-cut rotation passages, oriented lasagna skein/vacuum returns, and exchanged
   frame monodromy (`CableCutSkeinReturnPackage`).
4. Jordan-diagonal first-cuff factorization and Zariski-dense narrow-marking jet fibers
   descending to tested cuff splittings (`CuffJetDensityPackage`).
-/
import ExoticS4.Paper.Manifold.CableCoreMatch
import ExoticS4.Paper.Manifold.CableConeSlope
import ExoticS4.Paper.Manifold.CableOrdinaryMarks
import ExoticS4.Paper.Manifold.AEndMidpointHomology
import ExoticS4.Paper.Manifold.ProductBarDiskTransport
import ExoticS4.Paper.Manifold.ProductBarThetaSelfCollars
import ExoticS4.Paper.Manifold.ProductBarThetaComponents
import ExoticS4.Paper.Manifold.ProductBarThetaLegCharts
import ExoticS4.Paper.Manifold.ProductBarThetaIncidence
import ExoticS4.Paper.Handles.CableCutRotation
import ExoticS4.Paper.Handles.CableCutSkein
import ExoticS4.Paper.Handles.CuffFirstDiagonal
import ExoticS4.Paper.Handles.CuffMarkedConstantJet

/-!
# Cable and Cuff Transport Assembly (C6 / C8 / C10)

This module unifies four geometric-to-algebraic transport layers along the C6/C8/C10 path
to `Detection.lean`:

1. **Cable bar 67 tapered core match & midpoint homology (`CableBarMatchPackage`)**:
   Assembles the global smooth solid-torus diffeomorphism `cableCoreDiffeo` between
   `seamSixCoreBlock` and `fillBlock` (`CableCoreMatch`), its inverse slope law
   `(a', b') ↦ (a' + b', b')` and positive orbit-scaling bounds, the tapered exceptional
   slope winding `(a, b) ↦ (a - b, b)` specialized to the Table 2 slopes `(1, 2) ↦ (-1, 2)`,
   `(1, 1) ↦ (0, 1)`, and `(1, 0) ↦ (1, 0)` (`CableConeSlope`), the ordinary B-meridian
   winding matching the stationary C-node mark (`CableOrdinaryMarks`), and singular-homology
   additivity and midpoint relations on the `1|3` and `2|3` A-end slots
   (`AEndMidpointHomology`).
2. **Rounded product-bar Heegaard splitting & theta self-collars (`ProductBarThetaPackage`)**:
   Bridges `ProductBarDiskTransport` (`roundedBarHeegaardSplitting`, `exists_parallelCore_chart`,
   `exists_complete_parallel_disks`) with `ProductBarThetaSelfCollars` (`thinSelfCollar`,
   `thinSelfCollars_disjoint`, `thinSelfCollar_legs_disjoint`,
   `exists_thinSelfCollars_avoiding_outer`), `ProductBarThetaComponents`
   (`thetaCut_component_cover`), `ProductBarThetaLegCharts` (`six_theta_end_charts`,
   `exists_six_theta_ends`), and `ProductBarThetaIncidence` (`roundedCuffs_pants_incidence`).
   A single outer collar disjoint from the protected closed self-collars yields pairwise
   disjointness of all three collars and all six signed level circles, the two-component cut
   cover, all six smooth planar end charts, and the exact pants boundary incidence.
3. **Cable-cut rotation passages & oriented skein/vacuum return (`CableCutSkeinReturnPackage`)**:
   Connects the thickened cut slab geometry and oriented lasagna skein returns (`CableCutSkein`,
   `CableCutSlab`) with the dg framed rotation passages and trace quasi-isomorphisms
   (`CableCutRotation`). Specializes `cutSkeinReturn` and `cutVacuumReturn` to `fixedCutCuff`
   and both sheets of `exchangedCutCuff`, proves involutivity of the fixed-cuff and double
   exchanged-cuff vacuum returns, links slab points directly to `framedTrack`, and pairs the
   trivial double vacuum return with the nontrivial winding-`-1` frame monodromy
   `exchangedFrame_basis_ne_id`.
4. **Jordan-diagonal cuff factorization & narrow-marking jet fibers (`CuffJetDensityPackage`)**:
   Bridges `CuffFirstDiagonal` with `CuffMarkedConstantJet`, `ProjectiveCuffKernels`, and
   `CuffFiberDescent`. Eliminates the infinite tower of higher congruence-kernel hypotheses in
   `NarrowMarking.hasDenseCuffFiber` in favor of a single diagonalized first cuff with nonzero
   first squared trace, obtaining `CuffPairDense`, `HasDenseCuffFiber`, and tested linear
   splittings over the base ring from fiberwise `CuffJetDensityPackage` data.
-/

set_option autoImplicit false

noncomputable section

namespace ExoticS4.Handles.CableCuffTransport

open Set Topology CategoryTheory Matrix Polynomial TauCeti WithConv
open scoped Manifold ContDiff unitInterval MatrixGroups PowerSeries TensorProduct

/-! ### Section 1: Cable bar 67 tapered core match, slope winding, and A-end homology -/

section CableBarMatch

open KnotBar KnotBar.CableBar

/-- The inverse core diffeomorphism `cableCoreDiffeo.symm` sends slope `(a', b')` on `fillBlock`
back to slope `(a' + b', b')` on `seamSixCoreBlock` (X l.619–623, 646–647). -/
theorem cableCoreDiffeo_symm_slope (a' b' : ℤ) (u : Circle) (p : fillBlock) :
    cableCoreDiffeo.symm (cornerSlopePoint a' b' u p) =
      seamSixSlopePoint (a' + b') b' u (cableCoreDiffeo.symm p) := by
  have h := cableCoreDiffeo_slope (a' + b') b' u (cableCoreDiffeo.symm p)
  rw [add_sub_cancel_right, cableCoreDiffeo.apply_symm_apply] at h
  exact (congrArg cableCoreDiffeo.symm h).symm.trans (cableCoreDiffeo.symm_apply_apply _)

/-- The real orbit-scaling factor `(1 / 4) * (2 - 6 * ‖w‖)` of `cableCoreDiffeo_orbit` lies
strictly in `(1 / 8, 1 / 2)` everywhere on `seamSixCoreBlock` (X l.620–621). -/
theorem cableCoreDiffeo_orbit_scale_bounds (q : seamSixCoreBlock) :
    (1 / 8 : ℝ) < (1 / 4 : ℝ) * (2 - 6 * ‖(q : ℂ × ℂ).2‖) ∧
      (1 / 4 : ℝ) * (2 - 6 * ‖(q : ℂ × ℂ).2‖) < 1 / 2 := by
  have hw0 : 0 < ‖(q : ℂ × ℂ).2‖ := by simpa only [sub_zero] using q.property.1.1
  have hw4 : ‖(q : ℂ × ℂ).2‖ < 1 / 4 := by simpa only [sub_zero] using q.property.1.2
  constructor <;> linarith

/-- Publicly stated exceptional slope winding in the tapered C chart: near the exceptional axis
every marked slope loop `(a, b)` on `seamSixCoreBlock` reads with degrees `(a - b, b)`
(X l.621–623, 646–647). -/
theorem taperedExceptional_slope_winding :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : seamSixCoreBlock) (a b : ℤ),
      q.val.1 ≠ 0 → ‖seamSixOrbit q.val‖ < ε →
      ∃ (u v : Circle) (μ : Path u u) (ν : Path v v),
        (∀ t, let p := (taperedOverlapDiffeomorph
            ⟨(seamSixSlopeLoop a b q t).val,
              seamSixCoreBlock_subset (seamSixSlopeLoop a b q t).property⟩).val
          (μ t : ℂ) = PantsShear.phase p.1 ∧ (ν t : ℂ) = PantsShear.phase p.2) ∧
        Circle.degree μ = a - b ∧ Circle.degree ν = b :=
  taperedExceptional_marked_winding

/-- Specialization of `taperedExceptional_slope_winding` to the three Table 2 exceptional slopes:
regular fiber `(1, 2) ↦ (-1, 2)`, section 10 `(1, 1) ↦ (0, 1)`, and solid-torus meridian
`(1, 0) ↦ (1, 0)`, verifying the slope midpoint identity `2 • (0, 1) = (1, 0) + (-1, 2)`
(X l.619–623, 646–647). -/
theorem taperedExceptional_tableTwo_slopes :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : seamSixCoreBlock),
      q.val.1 ≠ 0 → ‖seamSixOrbit q.val‖ < ε →
      (∃ (u v : Circle) (μ : Path u u) (ν : Path v v),
        (∀ t, let p := (taperedOverlapDiffeomorph
            ⟨(seamSixSlopeLoop 1 2 q t).val,
              seamSixCoreBlock_subset (seamSixSlopeLoop 1 2 q t).property⟩).val
          (μ t : ℂ) = PantsShear.phase p.1 ∧ (ν t : ℂ) = PantsShear.phase p.2) ∧
        Circle.degree μ = -1 ∧ Circle.degree ν = 2) ∧
      (∃ (u v : Circle) (μ : Path u u) (ν : Path v v),
        (∀ t, let p := (taperedOverlapDiffeomorph
            ⟨(seamSixSlopeLoop 1 1 q t).val,
              seamSixCoreBlock_subset (seamSixSlopeLoop 1 1 q t).property⟩).val
          (μ t : ℂ) = PantsShear.phase p.1 ∧ (ν t : ℂ) = PantsShear.phase p.2) ∧
        Circle.degree μ = 0 ∧ Circle.degree ν = 1) ∧
      (∃ (u v : Circle) (μ : Path u u) (ν : Path v v),
        (∀ t, let p := (taperedOverlapDiffeomorph
            ⟨(seamSixSlopeLoop 1 0 q t).val,
              seamSixCoreBlock_subset (seamSixSlopeLoop 1 0 q t).property⟩).val
          (μ t : ℂ) = PantsShear.phase p.1 ∧ (ν t : ℂ) = PantsShear.phase p.2) ∧
        Circle.degree μ = 1 ∧ Circle.degree ν = 0) := by
  obtain ⟨ε, hε, hwind⟩ := taperedExceptional_slope_winding
  refine ⟨ε, hε, fun q hq hεq ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa using hwind q 1 2 hq hεq
  · simpa using hwind q 1 1 hq hεq
  · simpa using hwind q 1 0 hq hεq

/-- Publicly packaged ordinary B-meridian winding in the tapered match: there is a closed loop in
`LeftSection × LeftBand` whose projected C-cuff direction has winding `-1` (matching the
stationary C-node mark `cNodeOrbitLoop`) and whose transported transverse phase lifts to a circle
loop of degree `0 = Circle.degree Circle.expLoop - 1` (X Table 2 l.605, (2.2) l.615–617). -/
theorem exists_taperedOrdinaryBMark :
    let c : C(LeftSection × LeftBand, Circle) :=
      cCuffDirection.comp (rightOrbitMap.comp
        ⟨fun p ↦ (matchedLeftParameters p).1, matchedLeftParameters.continuous.fst⟩)
    ∃ (x : LeftSection × LeftBand) (γ : Path x x),
      Circle.degree (γ.map c.continuous) = -1 ∧
      Circle.degree (γ.map c.continuous) =
        Circle.degree (cNodeOrbitLoop.map cCuffDirection.continuous) ∧
      ∃ (u : Circle) (θ : Path u u),
        Circle.degree θ = 0 ∧
        Circle.degree θ = Circle.degree Circle.expLoop - 1 ∧
        ∀ t, (θ t : ℂ) = PantsShear.phase
          (taperedProduct (matchedLeftParameters (γ t))).val.1 := by
  obtain ⟨hdeg, u, θ, hθ0, hθt⟩ := taperedBPuncture_winding
  obtain ⟨hcnode, _, _, _, _⟩ := taperedBPuncture_signed_winding
  refine ⟨_, _, hdeg, hcnode, u, θ, hθ0, ?_, hθt⟩
  rw [hθ0, Circle.degree_expLoop, sub_self]

/-- General `H₁(OSpace)` additivity for any continuous map out of `fixedHoleSlotBlock`:
concatenating two slope tracks adds their integral exponents in `OSpaceH1` (X l.525–535). -/
theorem oLoopClass_fixedHoleSlope_add (f : C(fixedHoleSlotBlock, OSpace))
    (p : fixedHoleSlotBlock) (τ : Path oBase (f p)) (a b c d : ℤ) :
    oLoopClass (basedLoop τ ((fixedHoleSlopeLoop (a + c) (b + d) p).map f.continuous)) =
      oLoopClass (basedLoop τ ((fixedHoleSlopeLoop a b p).map f.continuous)) +
        oLoopClass (basedLoop τ ((fixedHoleSlopeLoop c d p).map f.continuous)) := by
  let v := (fixedHoleSlopeLoop a b p).map f.continuous
  let w := (fixedHoleSlopeLoop c d p).map f.continuous
  let u := (fixedHoleSlopeLoop (a + c) (b + d) p).map f.continuous
  have hs : (v.trans w).Homotopic u := by
    rw [← Path.map_trans]
    exact (fixedHoleSlopeLoop_add p a b c d).map f
  have hh : (basedLoop τ u).Homotopic ((basedLoop τ v).trans (basedLoop τ w)) :=
    (basedLoop_homotopic τ hs.symm).trans (basedLoop_trans τ v w).symm
  have hclass := congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq hh)
  change oLoopClass (basedLoop τ u) =
    oLoopClass ((basedLoop τ v).trans (basedLoop τ w)) at hclass
  exact hclass.trans (oLoopClass_trans _ _)

/-- In the `1|3` stationary slot, `slotOneThreeLoop` is additive in the slope exponents in
`OSpaceH1` (X l.525–535). -/
theorem slotOneThree_add (p : fixedHoleSlotBlock) (τ : Path oBase (slotOneThreeChart.symm p))
    (a b c d : ℤ) :
    oLoopClass (basedLoop τ (slotOneThreeLoop (a + c) (b + d) p)) =
      oLoopClass (basedLoop τ (slotOneThreeLoop a b p)) +
        oLoopClass (basedLoop τ (slotOneThreeLoop c d p)) :=
  oLoopClass_fixedHoleSlope_add
    ⟨fun q ↦ slotOneThreeChart.symm q,
      slotOneThreeChart.continuousOn_symm.comp_continuous continuous_subtypeVal
        (fun q ↦ fixedHoleSlotBlock_target_one q.property)⟩
    p τ a b c d

/-- In the `2|3` stationary slot, `slotTwoThreeLoop` is additive in the slope exponents in
`OSpaceH1` (X l.525–535). -/
theorem slotTwoThree_add (p : fixedHoleSlotBlock) (τ : Path oBase (slotTwoThreeChart.symm p))
    (a b c d : ℤ) :
    oLoopClass (basedLoop τ (slotTwoThreeLoop (a + c) (b + d) p)) =
      oLoopClass (basedLoop τ (slotTwoThreeLoop a b p)) +
        oLoopClass (basedLoop τ (slotTwoThreeLoop c d p)) :=
  oLoopClass_fixedHoleSlope_add
    ⟨fun q ↦ slotTwoThreeChart.symm q,
      slotTwoThreeChart.continuousOn_symm.comp_continuous continuous_subtypeVal
        (fun q ↦ fixedHoleSlotBlock_target_two q.property)⟩
    p τ a b c d

/-- Bundled cable bar 67 core-matching, tapered-slope winding, ordinary-mark winding, and
A-end midpoint homology package (Paper X §2.2–2.3 l.525–539, 605, 619–648). -/
structure CableBarMatchPackage where
  /-- Global smooth solid-torus diffeomorphism matching seam 6's core block to seam 7's fill. -/
  coreDiffeo : seamSixCoreBlock ≃ₘ⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ fillBlock
  /-- The order-two core `z = 0` maps to the order-two core `α = 0`. -/
  corePreserved : ∀ (w : ℂ) (hw : w ∈ baseEndAnnulus 0),
    ((coreDiffeo (seamSixCorePoint w hw) : fillBlock) : ℂ × ℂ).1 = 0
  /-- General slope equivariance `(a, b) ↦ (a - b, b)`. -/
  slopeLaw : ∀ (a b : ℤ) (u : Circle) (q : seamSixCoreBlock),
    coreDiffeo (seamSixSlopePoint a b u q) = cornerSlopePoint (a - b) b u (coreDiffeo q)
  /-- Regular-fiber reversal `x₆ ↦ -x₇`. -/
  regularReversal : ∀ (u : Circle) (q : seamSixCoreBlock),
    coreDiffeo (seamSixCoreRotate u q) = seamSevenFillRotate u⁻¹ (coreDiffeo q)
  /-- Exceptional section match `x₁₀ ↦ x₁₁ - x₇`. -/
  sectionTenMatch : ∀ (u : Circle) (q : seamSixCoreBlock),
    coreDiffeo (seamSixSlopePoint 1 1 u q) = cornerSlopePoint 0 1 u (coreDiffeo q)
  /-- Solid-torus meridian preservation `2x₁₀ - x₆ ↦ 2x₁₁ - x₇`. -/
  meridianPreserved : ∀ (u : Circle) (q : seamSixCoreBlock),
    coreDiffeo (seamSixSlopePoint 1 0 u q) = cornerSlopePoint 1 0 u (coreDiffeo q)
  /-- Orbit orientation preservation via a strictly positive real scaling factor. -/
  orbitPositiveScale : ∀ q : seamSixCoreBlock,
    ∃ c : ℝ, 0 < c ∧ cornerOrbit (coreDiffeo q) = (c : ℂ) * seamSixOrbit q
  /-- Disjointness of the seam 6 and seam 7 core regions inside `OSpace`. -/
  coresDisjoint : Disjoint (range seamSixCoreInO) (range (OpenGlue.inr fillGlue))
  /-- Tapered exceptional slope winding `(a, b) ↦ (a - b, b)` near the cone axis. -/
  taperedConeWinding : ∃ ε : ℝ, 0 < ε ∧ ∀ (q : seamSixCoreBlock) (a b : ℤ),
    q.val.1 ≠ 0 → ‖seamSixOrbit q.val‖ < ε →
    ∃ (u v : Circle) (μ : Path u u) (ν : Path v v),
      (∀ t, let p := (taperedOverlapDiffeomorph
          ⟨(seamSixSlopeLoop a b q t).val,
            seamSixCoreBlock_subset (seamSixSlopeLoop a b q t).property⟩).val
        (μ t : ℂ) = PantsShear.phase p.1 ∧ (ν t : ℂ) = PantsShear.phase p.2) ∧
      Circle.degree μ = a - b ∧ Circle.degree ν = b
  /-- Ordinary B-meridian winding matching the stationary C-node mark. -/
  ordinaryMarkWinding :
    let c : C(LeftSection × LeftBand, Circle) :=
      cCuffDirection.comp (rightOrbitMap.comp
        ⟨fun p ↦ (matchedLeftParameters p).1, matchedLeftParameters.continuous.fst⟩)
    ∃ (x : LeftSection × LeftBand) (γ : Path x x),
      Circle.degree (γ.map c.continuous) = -1 ∧
      Circle.degree (γ.map c.continuous) =
        Circle.degree (cNodeOrbitLoop.map cCuffDirection.continuous) ∧
      ∃ (u : Circle) (θ : Path u u),
        Circle.degree θ = 0 ∧
        Circle.degree θ = Circle.degree Circle.expLoop - 1 ∧
        ∀ t, (θ t : ℂ) = PantsShear.phase
          (taperedProduct (matchedLeftParameters (γ t))).val.1
  /-- A-end `1|3` stationary slot midpoint relation in `OSpaceH1`. -/
  slotOneThreeMidpoint : ∀ (p : fixedHoleSlotBlock)
      (τ : Path oBase (slotOneThreeChart.symm p)),
    (2 : ℤ) • oLoopClass (basedLoop τ (slotOneThreeLoop 1 1 p)) =
      oLoopClass (basedLoop τ (slotOneThreeLoop 1 0 p)) +
        oLoopClass (basedLoop τ (slotOneThreeLoop 1 2 p))
  /-- A-end `2|3` stationary slot midpoint relation in `OSpaceH1`. -/
  slotTwoThreeMidpoint : ∀ (p : fixedHoleSlotBlock)
      (τ : Path oBase (slotTwoThreeChart.symm p)),
    (2 : ℤ) • oLoopClass (basedLoop τ (slotTwoThreeLoop 1 1 p)) =
      oLoopClass (basedLoop τ (slotTwoThreeLoop 1 0 p)) +
        oLoopClass (basedLoop τ (slotTwoThreeLoop 1 2 p))

/-- Canonical cable bar 67 matching package assembling `CableCoreMatch`, `CableConeSlope`,
`CableOrdinaryMarks`, and `AEndMidpointHomology` (X l.525–539, 605, 619–648). -/
def canonicalCableBarMatchPackage : CableBarMatchPackage where
  coreDiffeo := cableCoreDiffeo
  corePreserved := cableCoreDiffeo_core
  slopeLaw := cableCoreDiffeo_slope
  regularReversal := cableCoreDiffeo_regular
  sectionTenMatch := cableCoreDiffeo_sectionTen
  meridianPreserved := cableCoreDiffeo_meridian
  orbitPositiveScale q :=
    ⟨(1 / 4 : ℝ) * (2 - 6 * ‖(q : ℂ × ℂ).2‖),
      lt_trans (by norm_num) (cableCoreDiffeo_orbit_scale_bounds q).1,
      cableCoreDiffeo_orbit q⟩
  coresDisjoint := disjoint_seamSixCore_fillBlock
  taperedConeWinding := taperedExceptional_slope_winding
  ordinaryMarkWinding := exists_taperedOrdinaryBMark
  slotOneThreeMidpoint := slotOneThree_midpoint
  slotTwoThreeMidpoint := slotTwoThree_midpoint

/-- Any `CableBarMatchPackage` satisfies the inverse slope law `(a', b') ↦ (a' + b', b')`
on `fillBlock`. -/
theorem CableBarMatchPackage.symm_slope (M : CableBarMatchPackage) (a' b' : ℤ) (u : Circle)
    (p : fillBlock) :
    M.coreDiffeo.symm (cornerSlopePoint a' b' u p) =
      seamSixSlopePoint (a' + b') b' u (M.coreDiffeo.symm p) := by
  have h := M.slopeLaw (a' + b') b' u (M.coreDiffeo.symm p)
  rw [add_sub_cancel_right, M.coreDiffeo.apply_symm_apply] at h
  exact (congrArg M.coreDiffeo.symm h).symm.trans (M.coreDiffeo.symm_apply_apply _)

end CableBarMatch

/-! ### Section 2: Rounded product-bar Heegaard splitting & disjoint theta self-collars -/

section ProductBarTheta

open KnotBar KnotBar.ProductBar KnotBar.ProductBar.ThetaBand

/-- An outer collar disjoint from the protected closed self-collars is automatically disjoint
from both open thin self-collars (X l.1619–1624). -/
theorem outerCollar_disjoint_thinSelfCollar {δ : Bool → ℝ} (hδ : ∀ b, 0 < δ b)
    (c : Collar) (hcDisj : ∀ b, Disjoint c.target (closedSelfCollar b (δ b))) (b : Bool) :
    Disjoint c.target (thinSelfCollar b (δ b) (hδ b)).target :=
  (hcDisj b).mono_right (thinSelfCollar_target_subset b (hδ b))

/-- Each self cuff lies inside its thin self-collar target and hence inside the protected
closed self-collar (X l.1619–1624). -/
theorem range_selfCuff_subset_thinSelfCollar_target (b : Bool) {δ : ℝ} (hδ : 0 < δ) :
    range (selfCuff b) ⊆ (thinSelfCollar b δ hδ).target := by
  rintro _ ⟨z, rfl⟩
  rw [← thinSelfCollar_zero b hδ z]
  exact (thinSelfCollar b δ hδ).toPartialEquiv.map_source
    (thinSelfCollar_source b hδ ▸ mem_univ _)

/-- An outer collar disjoint from both protected closed self-collars automatically lies in the
complement of the two self-cuff circles, discharging the self-avoidance hypothesis of
`thetaCut_component_cover` (X l.1619–1624). -/
theorem outerCollar_subset_selfCut {δ : Bool → ℝ} (hδ : ∀ b, 0 < δ b)
    (c : Collar) (hcDisj : ∀ b, Disjoint c.target (closedSelfCollar b (δ b))) :
    c.target ⊆ (range (selfCuff true) ∪ range (selfCuff false))ᶜ := by
  intro x hx hmem
  rcases hmem with ht | hf
  · exact disjoint_left.mp (outerCollar_disjoint_thinSelfCollar hδ c hcDisj true) hx
      (range_selfCuff_subset_thinSelfCollar_target true (hδ true) ht)
  · exact disjoint_left.mp (outerCollar_disjoint_thinSelfCollar hδ c hcDisj false) hx
      (range_selfCuff_subset_thinSelfCollar_target false (hδ false) hf)

/-- The three smooth theta collars (the two thin self-collars and the disjoint outer collar)
have pairwise disjoint open targets on `RoundedBoundary` (X l.1619–1624). -/
theorem threeThetaCollars_pairwise_disjoint {δ : Bool → ℝ} (hδ : ∀ b, 0 < δ b)
    (c : Collar) (hcDisj : ∀ b, Disjoint c.target (closedSelfCollar b (δ b))) :
    let collars : Fin 3 → Collar :=
      ![thinSelfCollar true (δ true) (hδ true), thinSelfCollar false (δ false) (hδ false), c]
    Pairwise fun i j : Fin 3 ↦ Disjoint (collars i).target (collars j).target := by
  intro collars i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact thinSelfCollars_disjoint hδ (by decide)
    | exact (outerCollar_disjoint_thinSelfCollar hδ c hcDisj _).symm
    | exact outerCollar_disjoint_thinSelfCollar hδ c hcDisj _

/-- All six signed level circles (at `±1` inside the two thin self-collars and the outer collar)
are pairwise disjoint on `RoundedBoundary` (X l.1619–1624). -/
theorem sixThetaLevelCircles_pairwise_disjoint {δ : Bool → ℝ} (hδ : ∀ b, 0 < δ b)
    (c : Collar) (hc : c.source = univ)
    (hcDisj : ∀ b, Disjoint c.target (closedSelfCollar b (δ b))) :
    let collars : Fin 3 → Collar :=
      ![thinSelfCollar true (δ true) (hδ true), thinSelfCollar false (δ false) (hδ false), c]
    Pairwise fun p q : Fin 3 × Bool ↦
      Disjoint
        (range fun z : Circle ↦ collars p.1 (z, if p.2 then 1 else -1))
        (range fun z : Circle ↦ collars q.1 (z, if q.2 then 1 else -1)) := by
  intro collars
  have hsrc : ∀ i : Fin 3, (collars i).source = univ := by
    intro i
    fin_cases i
    · exact thinSelfCollar_source true (hδ true)
    · exact thinSelfCollar_source false (hδ false)
    · exact hc
  rintro ⟨i, a⟩ ⟨j, b⟩ hne
  apply disjoint_left.mpr
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  dsimp only at hv
  by_cases hij : i = j
  · subst j
    have he := (collars i).toPartialEquiv.injOn
      (hsrc i ▸ mem_univ _) (hsrc i ▸ mem_univ _) hv
    have hsnd := congrArg Prod.snd he
    cases a <;> cases b
    · exact hne rfl
    · norm_num at hsnd
    · norm_num at hsnd
    · exact hne rfl
  · exact disjoint_left.mp (threeThetaCollars_pairwise_disjoint hδ c hcDisj hij)
      ((collars i).toPartialEquiv.map_source (hsrc i ▸ mem_univ _))
      (hv ▸ (collars j).toPartialEquiv.map_source (hsrc j ▸ mem_univ _))

/-- Two-component cut cover derived directly from disjointness of the outer collar from the
protected closed self-collars (X l.1619–1624). -/
theorem thetaCut_component_cover_of_disjoint {d : C(Circle, RoundedBoundary)}
    {δ : Bool → ℝ} (hδ : ∀ b, 0 < δ b) (c : Collar) (hc : c.source = univ)
    (hc0 : ∀ z : Circle, c (z, 0) = d z)
    (hcDisj : ∀ b, Disjoint c.target (closedSelfCollar b (δ b))) :
    let Y := (range (selfCuff true) ∪ range (selfCuff false) ∪ range d)ᶜ
    Y = connectedComponentIn Y (c (1, 1)) ∪ connectedComponentIn Y (c (1, -1)) :=
  thetaCut_component_cover c hc hc0 (outerCollar_subset_selfCut hδ c hcDisj)

/-- Self-collar and Heegaard-splitting package on the rounded genus-two bar 45 end at any
negative collar height `h < 0` (X l.1455–1461, 1477–1480, 1619–1629). -/
structure ProductBarSelfThetaData (h : ℝ) (hh : h < 0) where
  /-- The bar 45 boundary-parallel genus-two Heegaard splitting at height `h`. -/
  splitting : BarHeegaardSplitting roundedCollaredGenusTwoEnd 2
  /-- The splitting surface is the boundary-parallel surface at height `h`. -/
  splittingSurface : splitting.surface = roundedCollaredGenusTwoEnd.boundaryParallelSurface hh
  /-- Positive half-widths for the two thin self-collars. -/
  widths : Bool → ℝ
  /-- Strict positivity of both thin self-collar widths. -/
  widthsPos : ∀ b, 0 < widths b
  /-- Both thin self-collars avoid the piecewise-smooth outer cuff. -/
  selfCollarsAvoidOuter :
    ∀ b, Disjoint (range outerCuff) (thinSelfCollar b (widths b) (widthsPos b)).target
  /-- Pairwise disjointness of the two thin self-collar targets. -/
  selfCollarsDisjoint :
    Pairwise fun b c ↦ Disjoint (thinSelfCollar b (widths b) (widthsPos b)).target
      (thinSelfCollar c (widths c) (widthsPos c)).target
  /-- Pairwise disjointness of all four signed level circles of the thin self-collars. -/
  selfLegsDisjoint :
    Pairwise fun (p q : Bool × Bool) ↦
      Disjoint
        (range fun z : Circle ↦
          thinSelfCollar p.1 (widths p.1) (widthsPos p.1) (z, if p.2 then 1 else -1))
        (range fun z : Circle ↦
          thinSelfCollar q.1 (widths q.1) (widthsPos q.1) (z, if q.2 then 1 else -1))
  /-- Exact pants boundary incidence for the unrounded outer cuff class. -/
  outerIncidence :
    ∃ a : Path (selfCuff true 1) (outerCuff 1),
      let c := ![pathClass (basedSelf true), pathClass (basedSelf false),
        PathGroup.conjPath a (pathClass (Circle.expLoop.map outerCuff.continuous))]
      ∀ (e : Fin 3 → Fin 3) (rev : Fin 3 → Bool)
        (legs : Fin 3 → PathGroup RoundedBoundary (selfCuff true 1)),
        (∀ i, IsConj (legs i) (if rev i then (c (e i))⁻¹ else c (e i))) →
        legs 0 * legs 1 * legs 2 = 1 →
        Function.Bijective e ∧ ∃ flip : Bool, ∀ i, rev i = xor flip (decide (e i ≠ 0))

/-- Canonical `ProductBarSelfThetaData` at any negative collar height `h < 0`. -/
def canonicalProductBarSelfThetaData {h : ℝ} (hh : h < 0) : ProductBarSelfThetaData h hh :=
  let hEx := exists_thinSelfCollars_avoiding_outer
  { splitting := roundedBarHeegaardSplitting hh
    splittingSurface := roundedBarHeegaardSplitting_surface hh
    widths := hEx.choose
    widthsPos := hEx.choose_spec.choose
    selfCollarsAvoidOuter := hEx.choose_spec.choose_spec
    selfCollarsDisjoint := thinSelfCollars_disjoint hEx.choose_spec.choose
    selfLegsDisjoint := thinSelfCollar_legs_disjoint hEx.choose_spec.choose
    outerIncidence := roundedCuffs_pants_incidence (ContinuousMap.Homotopy.refl outerCuff) }

/-- Full product-bar Heegaard splitting and theta-collar package at collar height `h < 0`,
unifying `ProductBarDiskTransport`, `ProductBarThetaSelfCollars`, `ProductBarThetaComponents`,
`ProductBarThetaLegCharts`, and `ProductBarThetaIncidence` (Paper X §4 l.1455–1480, 1619–1629). -/
structure ProductBarThetaPackage (h : ℝ) (hh : h < 0) where
  /-- The boundary-parallel genus-two Heegaard splitting of bar 45 at height `h`. -/
  splitting : BarHeegaardSplitting roundedCollaredGenusTwoEnd 2
  /-- The splitting surface is `boundaryParallelSurface hh`. -/
  splittingSurface : splitting.surface = roundedCollaredGenusTwoEnd.boundaryParallelSurface hh
  /-- Complete positive meridian disk system whose cut side is a closed 3-ball. -/
  parallelDisks :
    ∃ D : BarDiskSystem (roundedCollaredGenusTwoEnd.boundaryParallelSurface hh)
        (roundedCollaredGenusTwoEnd.boundaryParallelCore h) 2,
      Nonempty (D.cutSide ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  /-- Ambient collar transport moving `RoundedBoundary` to height `h` in `roundedEndAmbient`. -/
  ambientTransport :
    ∃ e : Ambient ≃ₘ⟮ambientModel, ambientModel⟯ Ambient, ∀ b : RoundedBoundary,
      e b.val.val = roundedEndAmbient (roundedCollaredGenusTwoEnd.collar (b, h))
  /-- Smooth rounded outer cuff curve. -/
  outerCurve : C(Circle, RoundedBoundary)
  /-- Homotopy from `outerCuff` to `outerCurve`. -/
  outerHomotopy : Nonempty (outerCuff.Homotopy outerCurve)
  /-- Positive half-widths for the two thin self-collars. -/
  widths : Bool → ℝ
  /-- Strict positivity of both self-collar half-widths. -/
  widthsPos : ∀ b, 0 < widths b
  /-- Full-source tubular collar around `outerCurve`. -/
  outerCollar : Collar
  /-- The outer collar has full cylinder source `univ`. -/
  outerCollarSource : outerCollar.source = univ
  /-- Central circle of `outerCollar` is `outerCurve`. -/
  outerCollarZero : ∀ z : Circle, outerCollar (z, 0) = outerCurve z
  /-- `outerCollar` is disjoint from both protected closed self-collars. -/
  outerCollarDisjointClosed : ∀ b, Disjoint outerCollar.target (closedSelfCollar b (widths b))
  /-- All three open collars (two thin self-collars and outer collar) are pairwise disjoint. -/
  threeCollarsDisjoint :
    let collars : Fin 3 → Collar :=
      ![thinSelfCollar true (widths true) (widthsPos true),
        thinSelfCollar false (widths false) (widthsPos false), outerCollar]
    Pairwise fun i j : Fin 3 ↦ Disjoint (collars i).target (collars j).target
  /-- All six signed level circles are pairwise disjoint. -/
  sixLevelsDisjoint :
    let collars : Fin 3 → Collar :=
      ![thinSelfCollar true (widths true) (widthsPos true),
        thinSelfCollar false (widths false) (widthsPos false), outerCollar]
    Pairwise fun p q : Fin 3 × Bool ↦
      Disjoint
        (range fun z : Circle ↦ collars p.1 (z, if p.2 then 1 else -1))
        (range fun z : Circle ↦ collars q.1 (z, if q.2 then 1 else -1))
  /-- Every component of the three-circle cut meets `outerCollar (1, 1)` or
  `outerCollar (1, -1)`. -/
  componentCover :
    let Y := (range (selfCuff true) ∪ range (selfCuff false) ∪ range outerCurve)ᶜ
    Y = connectedComponentIn Y (outerCollar (1, 1)) ∪
      connectedComponentIn Y (outerCollar (1, -1))
  /-- Six smooth planar end charts for every angular orientation choice `rev`. -/
  sixThetaEnds : ∀ rev : Bool → Fin 3 → Bool, HasSixThetaEnds outerCurve widths outerCollar rev
  /-- Exact pants boundary incidence and relative orientation of the three rounded cuffs. -/
  pantsIncidence :
    ∃ a : Path (selfCuff true 1) (outerCurve 1),
      let c := ![pathClass (basedSelf true), pathClass (basedSelf false),
        PathGroup.conjPath a (pathClass (Circle.expLoop.map outerCurve.continuous))]
      ∀ (e : Fin 3 → Fin 3) (rev : Fin 3 → Bool)
        (legs : Fin 3 → PathGroup RoundedBoundary (selfCuff true 1)),
        (∀ i, IsConj (legs i) (if rev i then (c (e i))⁻¹ else c (e i))) →
        legs 0 * legs 1 * legs 2 = 1 →
        Function.Bijective e ∧ ∃ flip : Bool, ∀ i, rev i = xor flip (decide (e i ≠ 0))

/-- Construct a complete `ProductBarThetaPackage` at collar height `h < 0` from a rounded outer
curve homotopic to `outerCuff` and a disjoint outer tubular collar (X l.1455–1480, 1619–1629). -/
def ProductBarThetaPackage.ofOuterCollar {h : ℝ} (hh : h < 0)
    (d : C(Circle, RoundedBoundary)) (H : outerCuff.Homotopy d)
    (δ : Bool → ℝ) (hδ : ∀ b, 0 < δ b)
    (c : Collar) (hc : c.source = univ) (hc0 : ∀ z : Circle, c (z, 0) = d z)
    (hcDisj : ∀ b, Disjoint c.target (closedSelfCollar b (δ b))) :
    ProductBarThetaPackage h hh where
  splitting := roundedBarHeegaardSplitting hh
  splittingSurface := roundedBarHeegaardSplitting_surface hh
  parallelDisks := exists_complete_parallel_disks hh
  ambientTransport := exists_ambient_collar_transport h
  outerCurve := d
  outerHomotopy := ⟨H⟩
  widths := δ
  widthsPos := hδ
  outerCollar := c
  outerCollarSource := hc
  outerCollarZero := hc0
  outerCollarDisjointClosed := hcDisj
  threeCollarsDisjoint := threeThetaCollars_pairwise_disjoint hδ c hcDisj
  sixLevelsDisjoint := sixThetaLevelCircles_pairwise_disjoint hδ c hc hcDisj
  componentCover := thetaCut_component_cover_of_disjoint hδ c hc hc0 hcDisj
  sixThetaEnds := six_theta_end_charts hδ c hc hc0 hcDisj
  pantsIncidence := roundedCuffs_pants_incidence H

open private closedSelfCollar_closed from ExoticS4.Paper.Manifold.ProductBarThetaCorners in
/-- Existence of a full `ProductBarThetaPackage` at every negative collar height `h < 0` from the
tubular-neighborhood input on `RoundedBoundary` (X l.1455–1480, 1619–1629). -/
theorem exists_productBarThetaPackage {h : ℝ} (hh : h < 0)
    (tubular : ∀ (d : C(Circle, RoundedBoundary)), Topology.IsEmbedding d →
      ContMDiff (𝓡 1) (𝓡 2) ∞ d → (∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡 2) d z)) →
      ∀ U : Set RoundedBoundary, IsOpen U → range d ⊆ U →
        ∃ c : Collar, c.source = univ ∧ c.target ⊆ U ∧ ∀ z : Circle, c (z, 0) = d z) :
    Nonempty (ProductBarThetaPackage h hh) := by
  obtain ⟨δ, _, d, hδ, _, _, _, he, hs, hi, H, hH⟩ := exists_smooth_outerCuff
  let U := (closedSelfCollar true (δ true) ∪ closedSelfCollar false (δ false))ᶜ
  have hU : IsOpen U :=
    ((closedSelfCollar_closed _ _).union (closedSelfCollar_closed _ _)).isOpen_compl
  have hd : ∀ b, Disjoint (range d) (closedSelfCollar b (δ b)) := fun b ↦ by
    simpa only [H.apply_one] using (hH 1).2.2 b
  obtain ⟨c, hc, ht, h0⟩ := tubular d he hs hi U hU (fun x hx hmem ↦
    hmem.elim (disjoint_left.mp (hd true) hx) (disjoint_left.mp (hd false) hx))
  have hcDisj : ∀ b, Disjoint c.target (closedSelfCollar b (δ b)) := fun b ↦
    disjoint_left.mpr fun x hx hb ↦ by
      cases b
      · exact ht hx (Or.inr hb)
      · exact ht hx (Or.inl hb)
  exact ⟨ProductBarThetaPackage.ofOuterCollar hh d H δ hδ c hc h0 hcDisj⟩

end ProductBarTheta

/-! ### Section 3: Cable-cut rotation passages & oriented skein/vacuum return -/

section CableCutSkeinReturn

open DGCat DGCat.ReturningCollar KnotBar.CableBar CableCutRotation Strict
open TauCeti.Manifold.Orientation TopologicalSpace

/-- Extract the underlying `HalfTurnFiber` point of a point in `cutSlab V J`. -/
def cutSlabFiber {V : Opens ℂ} {J : Opens ℝ} (p : cutSlab V J) : HalfTurnFiber :=
  ⟨(cutCoordinates p).1, p.property.1⟩

/-- Every point of the fixed-cuff cut slab projects to `fixedCuffBase` under squaring. -/
theorem cutSlabFiber_fixed_sq_mem {J : Opens ℝ} (p : cutSlab fixedCutCuff J) :
    (cutSlabFiber p : ℂ) ^ 2 ∈ fixedCuffBase :=
  p.property.2.1

/-- Every point of either exchanged-cuff cut slab projects to `exchangedCuffBase` under squaring. -/
theorem cutSlabFiber_exchanged_sq_mem {J : Opens ℝ} (sheet : Bool)
    (p : cutSlab (exchangedCutCuff sheet) J) :
    (cutSlabFiber p : ℂ) ^ 2 ∈ exchangedCuffBase :=
  p.property.2.1.1

/-- The first coordinate of `framedTrack` evaluated at the shifted local angle agrees with
`unfoldSlab` on every slab point (X l.5844–5849). -/
theorem framedTrack_fst_eq_unfoldSlab {U V : Opens ℂ} {J : Opens ℝ}
    (p : cutSlab V J) (hp : (cutSlabFiber p : ℂ) ^ 2 ∈ U) (s : ℝ) :
    (framedTrack (cutSlabFiber p) hp ((cutCoordinates p).2.1 + s)).1.val =
      unfoldSlab s p := rfl

/-- Advancing the angle by one period `2π` negates the ambient frame phase on `framedTrack`,
matching `angularFrame_return` (X l.5845–5849). -/
theorem framedTrack_period_frame {U : Opens ℂ} (z : HalfTurnFiber) (hz : (z : ℂ) ^ 2 ∈ U)
    (t : ℝ) :
    ((framedTrack z hz (t + 2 * Real.pi)).2 : ℂ) = -((framedTrack z hz t).2 : ℂ) := by
  rw [framedTrack_frame, framedTrack_frame, ← angularFrame_return t 1, map_neg, neg_neg]

/-- Advancing the angle by two periods `4π` returns the ambient frame phase to its initial
value (X l.5848–5849, 5867–5871). -/
theorem framedTrack_double_period_frame {U : Opens ℂ} (z : HalfTurnFiber) (hz : (z : ℂ) ^ 2 ∈ U)
    (t : ℝ) :
    ((framedTrack z hz (t + 4 * Real.pi)).2 : ℂ) = ((framedTrack z hz t).2 : ℂ) := by
  rw [show t + 4 * Real.pi = (t + 2 * Real.pi) + 2 * Real.pi by ring,
    framedTrack_period_frame, framedTrack_period_frame, neg_neg]

/-- The inverse of `cutSlabReturn J hV` equals `cutSlabReturn J hV'` whenever `hV'` is the
reversed membership equivalence. -/
theorem cutSlabReturn_symm_eq {V V' : Opens ℂ} (J : Opens ℝ)
    (hV : ∀ z : ℂ, -z ∈ V' ↔ z ∈ V) (hV' : ∀ z : ℂ, -z ∈ V ↔ z ∈ V') :
    (cutSlabReturn J hV).symm = cutSlabReturn J hV' := by
  ext p
  rfl

/-- Applying two successive `cutVacuumReturn` equivalences across inverse openings recovers the
identity on the skein module (X l.5844–5849, 5860–5861). -/
theorem cutVacuumReturn_comp_reverse {k : Type} [CommRing k] {A : LasagnaAlgebra k}
    {V V' : Opens ℂ} {J : Opens ℝ}
    (hV : ∀ z : ℂ, -z ∈ V' ↔ z ∈ V) (hV' : ∀ z : ℂ, -z ∈ V ↔ z ∈ V')
    (x : Skein A (cutSlab V J) (stdOrientation.restrict (cutSlab V J))
      (SurfaceData.empty (cutSlab V J))) :
    cutVacuumReturn (A := A) hV' (cutVacuumReturn (A := A) hV x) = x := by
  have hlin : (cutVacuumReturn (A := A) (J := J) hV').toLinearMap.comp
      (cutVacuumReturn (A := A) (J := J) hV).toLinearMap = LinearMap.id := by
    apply Skein.hom_ext
    intro F
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
      cutVacuumReturn, Skein.mapEquiv_mk]
    apply congrArg Skein.mk
    have hsymm : cutSlabReturn J hV' = (cutSlabReturn J hV).symm :=
      (cutSlabReturn_symm_eq J hV hV').symm
    have hmap : ∀ (φ : cutSlab V' J ≃ₘ⟮𝓡 4, 𝓡 4⟯ cutSlab V J)
        (hφ : ∀ p, IsOrientationPreservingAt
          (stdOrientation.restrict (cutSlab V' J))
          (stdOrientation.restrict (cutSlab V J)) φ p)
        (hc : (SurfaceData.empty (cutSlab V J)).IsMapOf φ.toEquiv
          (SurfaceData.empty (cutSlab V' J))),
        φ = (cutSlabReturn J hV).symm →
        (F.map (cutSlabReturn J hV) (cutSlabReturn_oriented hV)
          (Filter.Eventually.of_forall fun _ ↦ ⟨rfl, Iff.rfl⟩)).map φ hφ hc = F := by
      rintro φ hφ hc rfl
      exact Filling.map_map_symm F (cutSlabReturn J hV) (cutSlabReturn_oriented hV) _ hφ hc
    exact hmap (cutSlabReturn J hV') (cutSlabReturn_oriented hV') _ hsymm
  exact LinearMap.congr_fun hlin x

/-- Fixed-cuff oriented skein return on `cutSlab fixedCutCuff J` (X l.5844–5849, 5860–5861). -/
def fixedCutSkeinReturn {k : Type} [CommRing k] (A : LasagnaAlgebra k) (J : Opens ℝ)
    (c : SurfaceData (cutSlab fixedCutCuff J)) :
    Skein A (cutSlab fixedCutCuff J) (stdOrientation.restrict (cutSlab fixedCutCuff J)) c ≃ₗ[k]
      Skein A (cutSlab fixedCutCuff J) (stdOrientation.restrict (cutSlab fixedCutCuff J))
        (c.map (cutSlabReturn J neg_mem_fixedCutCuff).toEquiv) :=
  cutSkeinReturn (A := A) (J := J) neg_mem_fixedCutCuff c

/-- Fixed-cuff oriented vacuum return on `cutSlab fixedCutCuff J` (X l.5860–5861). -/
def fixedCutVacuumReturn {k : Type} [CommRing k] (A : LasagnaAlgebra k) (J : Opens ℝ) :
    Skein A (cutSlab fixedCutCuff J) (stdOrientation.restrict (cutSlab fixedCutCuff J))
      (SurfaceData.empty (cutSlab fixedCutCuff J)) ≃ₗ[k]
    Skein A (cutSlab fixedCutCuff J) (stdOrientation.restrict (cutSlab fixedCutCuff J))
      (SurfaceData.empty (cutSlab fixedCutCuff J)) :=
  cutVacuumReturn (A := A) (J := J) neg_mem_fixedCutCuff

/-- The fixed-cuff vacuum return fixes the chosen geometric vacuum class. -/
theorem fixedCutVacuumReturn_vacuum {k : Type} [CommRing k] (A : LasagnaAlgebra k) (J : Opens ℝ) :
    fixedCutVacuumReturn A J (cutSlabVacuum A fixedCutCuff J) =
      cutSlabVacuum A fixedCutCuff J :=
  cutVacuumReturn_vacuum (A := A) (J := J) neg_mem_fixedCutCuff

/-- The fixed-cuff vacuum return is an involution on the empty-boundary skein module. -/
theorem fixedCutVacuumReturn_involutive {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    (J : Opens ℝ)
    (x : Skein A (cutSlab fixedCutCuff J) (stdOrientation.restrict (cutSlab fixedCutCuff J))
      (SurfaceData.empty (cutSlab fixedCutCuff J))) :
    fixedCutVacuumReturn A J (fixedCutVacuumReturn A J x) = x :=
  cutVacuumReturn_comp_reverse neg_mem_fixedCutCuff neg_mem_fixedCutCuff x

/-- Exchanged-cuff single-passage oriented skein return from `sheet` to `!sheet`
(X l.5844–5849, 5860–5861, 5866–5869). -/
def exchangedCutSkeinReturn {k : Type} [CommRing k] (A : LasagnaAlgebra k) (J : Opens ℝ)
    (sheet : Bool) (c : SurfaceData (cutSlab (exchangedCutCuff sheet) J)) :
    Skein A (cutSlab (exchangedCutCuff sheet) J)
        (stdOrientation.restrict (cutSlab (exchangedCutCuff sheet) J)) c ≃ₗ[k]
      Skein A (cutSlab (exchangedCutCuff (!sheet)) J)
        (stdOrientation.restrict (cutSlab (exchangedCutCuff (!sheet)) J))
        (c.map (cutSlabReturn J (neg_mem_exchangedCutCuff sheet)).toEquiv) :=
  cutSkeinReturn (A := A) (J := J) (neg_mem_exchangedCutCuff sheet) c

/-- Exchanged-cuff single-passage oriented vacuum return from `sheet` to `!sheet`. -/
def exchangedCutVacuumReturn {k : Type} [CommRing k] (A : LasagnaAlgebra k) (J : Opens ℝ)
    (sheet : Bool) :
    Skein A (cutSlab (exchangedCutCuff sheet) J)
        (stdOrientation.restrict (cutSlab (exchangedCutCuff sheet) J))
        (SurfaceData.empty (cutSlab (exchangedCutCuff sheet) J)) ≃ₗ[k]
      Skein A (cutSlab (exchangedCutCuff (!sheet)) J)
        (stdOrientation.restrict (cutSlab (exchangedCutCuff (!sheet)) J))
        (SurfaceData.empty (cutSlab (exchangedCutCuff (!sheet)) J)) :=
  cutVacuumReturn (A := A) (J := J) (neg_mem_exchangedCutCuff sheet)

/-- Two-passage exchanged-cuff vacuum return `sheet → !sheet → sheet`, corresponding to a full
`4π` rotation across both exchanged banks (X l.5848–5849, 5867–5871). -/
def exchangedDoubleVacuumReturn {k : Type} [CommRing k] (A : LasagnaAlgebra k) (J : Opens ℝ)
    (sheet : Bool) :
    Skein A (cutSlab (exchangedCutCuff sheet) J)
        (stdOrientation.restrict (cutSlab (exchangedCutCuff sheet) J))
        (SurfaceData.empty (cutSlab (exchangedCutCuff sheet) J)) ≃ₗ[k]
      Skein A (cutSlab (exchangedCutCuff sheet) J)
        (stdOrientation.restrict (cutSlab (exchangedCutCuff sheet) J))
        (SurfaceData.empty (cutSlab (exchangedCutCuff sheet) J)) :=
  (exchangedCutVacuumReturn A J sheet).trans
    (cutVacuumReturn (A := A) (J := J) (by
      intro z
      simpa only [Bool.not_not] using neg_mem_exchangedCutCuff (!sheet) z))

/-- The single exchanged-cuff vacuum return carries the vacuum class of `sheet` to that of
`!sheet`. -/
theorem exchangedCutVacuumReturn_vacuum {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    (J : Opens ℝ) (sheet : Bool) :
    exchangedCutVacuumReturn A J sheet (cutSlabVacuum A (exchangedCutCuff sheet) J) =
      cutSlabVacuum A (exchangedCutCuff (!sheet)) J :=
  cutVacuumReturn_vacuum (A := A) (J := J) (neg_mem_exchangedCutCuff sheet)

/-- The two-passage exchanged-cuff vacuum return is the identity on the empty-boundary skein
module, contrasting with the nontrivial winding-`-1` frame monodromy `exchangedFrame_basis_ne_id`
(X l.5848–5849, 5860–5861, 5867–5871). -/
theorem exchangedDoubleVacuumReturn_apply {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    (J : Opens ℝ) (sheet : Bool)
    (x : Skein A (cutSlab (exchangedCutCuff sheet) J)
      (stdOrientation.restrict (cutSlab (exchangedCutCuff sheet) J))
      (SurfaceData.empty (cutSlab (exchangedCutCuff sheet) J))) :
    exchangedDoubleVacuumReturn A J sheet x = x :=
  cutVacuumReturn_comp_reverse (neg_mem_exchangedCutCuff sheet)
    (fun z ↦ by simpa only [Bool.not_not] using neg_mem_exchangedCutCuff (!sheet) z) x

/-- Composing two successive exchanged-bank chart transports shifts `placeSlab` by `4π` and
recovers the original physical placement of every input ball (X l.5847–5849, 5867–5871). -/
theorem exchangedCutSkeinReturn_double_place_chart {k : Type} [CommRing k]
    {A : LasagnaAlgebra k} {J : Opens ℝ} (sheet : Bool)
    {c : SurfaceData (cutSlab (exchangedCutCuff sheet) J)}
    (F : Filling A.H (cutSlab (exchangedCutCuff sheet) J)
      (stdOrientation.restrict (cutSlab (exchangedCutCuff sheet) J)) c)
    (i : Fin F.n) (s : ℝ) :
    let h₁ := neg_mem_exchangedCutCuff sheet
    let h₂ : ∀ z : ℂ, -z ∈ exchangedCutCuff sheet ↔ z ∈ exchangedCutCuff (!sheet) :=
      fun z ↦ by simpa only [Bool.not_not] using neg_mem_exchangedCutCuff (!sheet) z
    let F₁ := F.map (cutSlabReturn J h₁) (cutSlabReturn_oriented h₁) (c.isMapOf_map _)
    let F₂ := F₁.map (cutSlabReturn J h₂) (cutSlabReturn_oriented h₂)
      ((c.map (cutSlabReturn J h₁).toEquiv).isMapOf_map _)
    placeSlab (s + 4 * Real.pi) ∘ F₂.chart i = placeSlab s ∘ F.chart i := by
  dsimp only
  rw [show s + 4 * Real.pi = (s + 2 * Real.pi) + 2 * Real.pi by ring]
  exact (cutSkeinReturn_place_chart (A := A) (J := J)
      (fun z ↦ by simpa only [Bool.not_not] using neg_mem_exchangedCutCuff (!sheet) z)
      (F.map (cutSlabReturn J (neg_mem_exchangedCutCuff sheet))
        (cutSlabReturn_oriented (neg_mem_exchangedCutCuff sheet)) (c.isMapOf_map _))
      i (s + 2 * Real.pi)).trans
    (cutSkeinReturn_place_chart (A := A) (J := J) (neg_mem_exchangedCutCuff sheet) F i s)

/-- Unified cable-cut rotation and oriented skein/vacuum return package, bridging
`CableCutRotation` with `CableCutSkein` and `CableCutSlab` (Paper X §9 l.5844–5871). -/
structure CableCutSkeinReturnPackage (k : Type) [Field k] (A : LasagnaAlgebra k)
    (J : Opens ℝ) (sheet : Bool) {B L : DGCat k} (compare : DGFunctor B L)
    (fixed : DGFunctor ((pathCategory k (cuffRegion fixedCuffBase × Circle)).tensor L) B)
    (exchanged : DGFunctor ((pathCategory k (cuffRegion exchangedCuffBase × Circle)).tensor L) B)
    (pFix : cutSlab fixedCutCuff J)
    (pExch : cutSlab (exchangedCutCuff sheet) J) where
  /-- Fixed-cuff dg return rotation quasi-isomorphism over one period `2π`. -/
  fixedNatQuasiIso :
    (atMark (fixed.comp compare)
        ⟨framedTrack (cutSlabFiber pFix) (cutSlabFiber_fixed_sq_mem pFix) 0⟩).NatQuasiIso
      (atMark (fixed.comp compare)
        ⟨framedTrack (cutSlabFiber pFix) (cutSlabFiber_fixed_sq_mem pFix) (2 * Real.pi)⟩)
  /-- Exchanged-cuff dg return rotation quasi-isomorphism over two periods `4π`. -/
  exchangedNatQuasiIso :
    (atMark (exchanged.comp compare)
        ⟨framedTrack (cutSlabFiber pExch)
          (cutSlabFiber_exchanged_sq_mem sheet pExch) 0⟩).NatQuasiIso
      (atMark (exchanged.comp compare)
        ⟨framedTrack (cutSlabFiber pExch)
          (cutSlabFiber_exchanged_sq_mem sheet pExch) (4 * Real.pi)⟩)
  /-- The normalized trace map induced by `fixedNatQuasiIso` is a quasi-isomorphism. -/
  fixedTraceQuasiIso :
    (Trace.mapHom (collarReturnCoefficient _ _ fixedNatQuasiIso)).QuasiIso
  /-- The normalized trace map induced by `exchangedNatQuasiIso` is a quasi-isomorphism. -/
  exchangedTraceQuasiIso :
    (Trace.mapHom (collarReturnCoefficient _ _ exchangedNatQuasiIso)).QuasiIso
  /-- Contraction of an intermediate exchanged cuff yields a trace quasi-isomorphism. -/
  exchangedContractTraceQuasiIso :
    ∀ {L' : DGCat k} (F : DGFunctor L' L) (G : DGFunctor L L')
      (start : F.compFunctor G = atMark (exchanged.comp compare)
        ⟨framedTrack (cutSlabFiber pExch) (cutSlabFiber_exchanged_sq_mem sheet pExch) 0⟩),
      (exchangedCollarTrace
        (atMark (exchanged.comp compare)
          ⟨framedTrack (cutSlabFiber pExch)
            (cutSlabFiber_exchanged_sq_mem sheet pExch) (4 * Real.pi)⟩) F G
        ((congrArg (fun H : DGFunctor L L ↦ H.NatQuasiIso
          (atMark (exchanged.comp compare)
            ⟨framedTrack (cutSlabFiber pExch)
              (cutSlabFiber_exchanged_sq_mem sheet pExch) (4 * Real.pi)⟩)) start).mpr
          exchangedNatQuasiIso)).QuasiIso
  /-- Fixed-cuff oriented vacuum return equivalence. -/
  fixedVacuum :
    Skein A (cutSlab fixedCutCuff J) (stdOrientation.restrict (cutSlab fixedCutCuff J))
      (SurfaceData.empty (cutSlab fixedCutCuff J)) ≃ₗ[k]
    Skein A (cutSlab fixedCutCuff J) (stdOrientation.restrict (cutSlab fixedCutCuff J))
      (SurfaceData.empty (cutSlab fixedCutCuff J))
  /-- Fixed-cuff vacuum return preserves the geometric vacuum class. -/
  fixedVacuumPreserved :
    fixedVacuum (cutSlabVacuum A fixedCutCuff J) = cutSlabVacuum A fixedCutCuff J
  /-- Fixed-cuff vacuum return is involutive. -/
  fixedVacuumInvolutive : ∀ x, fixedVacuum (fixedVacuum x) = x
  /-- Exchanged-cuff single-passage vacuum return `sheet → !sheet`. -/
  exchangedVacuum :
    Skein A (cutSlab (exchangedCutCuff sheet) J)
        (stdOrientation.restrict (cutSlab (exchangedCutCuff sheet) J))
        (SurfaceData.empty (cutSlab (exchangedCutCuff sheet) J)) ≃ₗ[k]
      Skein A (cutSlab (exchangedCutCuff (!sheet)) J)
        (stdOrientation.restrict (cutSlab (exchangedCutCuff (!sheet)) J))
        (SurfaceData.empty (cutSlab (exchangedCutCuff (!sheet)) J))
  /-- Exchanged-cuff two-passage vacuum return `sheet → !sheet → sheet`. -/
  exchangedDoubleVacuum :
    Skein A (cutSlab (exchangedCutCuff sheet) J)
        (stdOrientation.restrict (cutSlab (exchangedCutCuff sheet) J))
        (SurfaceData.empty (cutSlab (exchangedCutCuff sheet) J)) ≃ₗ[k]
      Skein A (cutSlab (exchangedCutCuff sheet) J)
        (stdOrientation.restrict (cutSlab (exchangedCutCuff sheet) J))
        (SurfaceData.empty (cutSlab (exchangedCutCuff sheet) J))
  /-- The two-passage exchanged vacuum return acts as the identity. -/
  exchangedDoubleVacuumId : ∀ x, exchangedDoubleVacuum x = x
  /-- On the exchanged double passage the ambient frame traces `exchangedFrameLoop`. -/
  exchangedDoubleFrame : ∀ t : I,
    (framedTrack (cutSlabFiber pExch) (cutSlabFiber_exchanged_sq_mem sheet pExch)
      (4 * Real.pi * (t : ℝ))).2 = exchangedFrameLoop t
  /-- The linear path basis chain of `exchangedFrameLoop` is strictly nontrivial (`≠ id`). -/
  exchangedFrameNontrivial :
    (basisCycle k (FundamentalGroupoid.fromPath (.mk exchangedFrameLoop))).val ≠
      (pathCategory k Circle).id ⟨(1 : Circle) ^ (-1 : ℤ)⟩

/-- Construct `CableCutSkeinReturnPackage` directly from the linearized framed collar placements
and slab basepoints on the fixed and exchanged cuffs (X l.5844–5871). -/
def CableCutSkeinReturnPackage.ofLinearOrbit {k : Type} [Field k] (A : LasagnaAlgebra k)
    (J : Opens ℝ) (sheet : Bool) {B L : DGCat k} (compare : DGFunctor B L)
    (fixed : DGFunctor ((pathCategory k (cuffRegion fixedCuffBase × Circle)).tensor L) B)
    (exchanged : DGFunctor ((pathCategory k (cuffRegion exchangedCuffBase × Circle)).tensor L) B)
    (pFix : cutSlab fixedCutCuff J)
    (pExch : cutSlab (exchangedCutCuff sheet) J) :
    CableCutSkeinReturnPackage k A J sheet compare fixed exchanged pFix pExch :=
  let a := cutSlabFiber pFix
  let ha := cutSlabFiber_fixed_sq_mem pFix
  let b := cutSlabFiber pExch
  let hb := cutSlabFiber_exchanged_sq_mem sheet pExch
  let rots := linearOrbitRotations compare fixed exchanged a b ha hb
  { fixedNatQuasiIso := rots.1
    exchangedNatQuasiIso := rots.2
    fixedTraceQuasiIso := fixedTrace_quasiIso compare fixed _ a ha (basisPassage a ha k _ _)
    exchangedTraceQuasiIso := collarReturnTrace_quasiIso _ _ rots.2
    exchangedContractTraceQuasiIso := fun F G start ↦
      exchangedTrace_quasiIso compare exchanged _ b hb
        (basisPassage b hb k _ _) (basisPassage b hb k _ _) F G start
    fixedVacuum := fixedCutVacuumReturn A J
    fixedVacuumPreserved := fixedCutVacuumReturn_vacuum A J
    fixedVacuumInvolutive := fixedCutVacuumReturn_involutive A J
    exchangedVacuum := exchangedCutVacuumReturn A J sheet
    exchangedDoubleVacuum := exchangedDoubleVacuumReturn A J sheet
    exchangedDoubleVacuumId := exchangedDoubleVacuumReturn_apply A J sheet
    exchangedDoubleFrame := framedTrack_double b hb
    exchangedFrameNontrivial := exchangedFrame_basis_ne_id k }

end CableCutSkeinReturn

/-! ### Section 4: Jordan-diagonal cuff factorization & narrow-marking jet fibers -/

section CuffJetDensity

open ArcGroup Handles Annular.DefectRealization
open TauCeti.HopfAlgebra

/-- Over the algebraic closure of a characteristic-zero field, `2 ≠ 0`. -/
theorem two_ne_zero_algebraicClosure {k : Type} [Field k] [CharZero k] :
    (2 : AlgebraicClosure k) ≠ 0 := by
  have : CharZero (AlgebraicClosure k) :=
    charZero_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective
  exact two_ne_zero

/-- Combining `NarrowMarking.cuffMatrixJetPair_one_dense` with Jordan factorization
(`cuffFirstDiagonal_mem_of_factorization`) and `cuffMatrixKernels_of_diagonal`: a single
factored first cuff with nonzero unipotent diagonal coefficient forces ALL higher projective
congruence kernels into the reduced cuff closure (X l.1456–1473, 5615–5637). -/
theorem narrowMarking_cuffMatrixKernels_of_factoredFirstCuff {k : Type} [Field k] [CharZero k]
    {B : BarGroups} {i : Fin 3} {ρ : B.H i →* SpecialLinearGroup (Fin 2) k}
    (M : NarrowMarking B i ρ) (P : Fin (2 * M.genus - 2)) {u v : B.H i}
    (hu : M.cuff (M.pants P 0) = u ∨ M.cuff (M.pants P 0) = u⁻¹)
    (hv : M.cuff (M.pants P 1) = v ∨ M.cuff (M.pants P 1) = v⁻¹)
    (hw : M.cuff (M.pants P 2) = u * v ∨ M.cuff (M.pants P 2) = (u * v)⁻¹)
    (a b : PGL(Fin 2, (AlgebraicClosure k)⟦X⟧))
    (ha : ProjGenLinGroup.map PowerSeries.constantCoeff a =
      SpecialLinearGroup.toPGL
        (SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) (ρ u)))
    (hb : ProjGenLinGroup.map PowerSeries.constantCoeff b =
      SpecialLinearGroup.toPGL
        (SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) (ρ v)))
    (a₀ : (AlgebraicClosure k)ˣ) (d : AlgebraicClosure k) (hd : d ≠ 0)
    (hf : cuffFirstConstantDiagonalPoint a₀ * cuffFirstDiagonalPoint d ∈
      cuffMatrixJetPair 2 a b) :
    ∀ (n : ℕ) (g : PGL(Fin 2, AdjoinRoot (X ^ (n + 2) : (AlgebraicClosure k)[X]))),
      cuffMatrixReduction (k := AlgebraicClosure k) (n + 1) g = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair (n + 2) a b),
        (cuffMatrixJetPoint (n + 2) g).ofConv x = 0 := by
  have hconst := M.cuffMatrixJetPair_one_dense P hu hv hw a b ha hb
  have hdiag : ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair 2 a b),
      (cuffFirstDiagonalPoint d).ofConv x = 0 :=
    cuffFirstDiagonal_mem_of_factorization (cuffMatrixJetPair 2 a b) a₀ d fun x hx ↦
      (HopfIdeal.mem_vanishingIdeal _ x).mp hx ⟨_, hf⟩
  exact cuffMatrixKernels_of_diagonal (two_ne_zero_algebraicClosure (k := k)) a b hconst d hd hdiag

/-- Combining `NarrowMarking.cuffMatrixJetPair_one_dense` with `cuffFirstMatrix_factorization`:
a single diagonalized first cuff with nonzero first squared trace forces ALL higher projective
congruence kernels into the reduced cuff closure (X l.1456–1473, 5615–5637). -/
theorem narrowMarking_cuffMatrixKernels_of_diagonalFirstCuff {k : Type} [Field k] [CharZero k]
    {B : BarGroups} {i : Fin 3} {ρ : B.H i →* SpecialLinearGroup (Fin 2) k}
    (M : NarrowMarking B i ρ) (P : Fin (2 * M.genus - 2)) {u v : B.H i}
    (hu : M.cuff (M.pants P 0) = u ∨ M.cuff (M.pants P 0) = u⁻¹)
    (hv : M.cuff (M.pants P 1) = v ∨ M.cuff (M.pants P 1) = v⁻¹)
    (hw : M.cuff (M.pants P 2) = u * v ∨ M.cuff (M.pants P 2) = (u * v)⁻¹)
    (a b : PGL(Fin 2, (AlgebraicClosure k)⟦X⟧))
    (ha : ProjGenLinGroup.map PowerSeries.constantCoeff a =
      SpecialLinearGroup.toPGL
        (SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) (ρ u)))
    (hb : ProjGenLinGroup.map PowerSeries.constantCoeff b =
      SpecialLinearGroup.toPGL
        (SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) (ρ v)))
    (g : SL(2, AdjoinRoot (X ^ 2 : (AlgebraicClosure k)[X])))
    (h01 : g.val 0 1 = 0) (h10 : g.val 1 0 = 0)
    (htr : (ArcGroup.Unipotent.secondJetCoefficientEquiv (AlgebraicClosure k)
      (g.val.trace ^ 2)).snd ≠ 0)
    (hg : cuffMatrixJetPoint 2 (SpecialLinearGroup.toPGL g) ∈ cuffMatrixJetPair 2 a b) :
    ∀ (n : ℕ) (h : PGL(Fin 2, AdjoinRoot (X ^ (n + 2) : (AlgebraicClosure k)[X]))),
      cuffMatrixReduction (k := AlgebraicClosure k) (n + 1) h = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair (n + 2) a b),
        (cuffMatrixJetPoint (n + 2) h).ofConv x = 0 := by
  obtain ⟨a₀, d, hd, he⟩ := cuffFirstMatrix_factorization g h01 h10 htr
  exact narrowMarking_cuffMatrixKernels_of_factoredFirstCuff M P hu hv hw a b ha hb a₀ d hd
    (he ▸ hg)

/-- A narrow marking plus a single factored first cuff with nonzero normalized diagonal
coefficient proves full Zariski density `CuffPairDense` of the projective cuff pair on the
rational arc group (X l.1456–1473, 5615–5637). -/
theorem narrowMarking_cuffPairDense_of_factoredFirstCuff {k : Type} [Field k] [CharZero k]
    {B : BarGroups} {i : Fin 3} {ρ : B.H i →* SpecialLinearGroup (Fin 2) k}
    (M : NarrowMarking B i ρ) (P : Fin (2 * M.genus - 2)) {u v : B.H i}
    (hu : M.cuff (M.pants P 0) = u ∨ M.cuff (M.pants P 0) = u⁻¹)
    (hv : M.cuff (M.pants P 1) = v ∨ M.cuff (M.pants P 1) = v⁻¹)
    (hw : M.cuff (M.pants P 2) = u * v ∨ M.cuff (M.pants P 2) = (u * v)⁻¹)
    (a b : PGL(Fin 2, (AlgebraicClosure k)⟦X⟧))
    (ha : ProjGenLinGroup.map PowerSeries.constantCoeff a =
      SpecialLinearGroup.toPGL
        (SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) (ρ u)))
    (hb : ProjGenLinGroup.map PowerSeries.constantCoeff b =
      SpecialLinearGroup.toPGL
        (SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) (ρ v)))
    (a₀ : (AlgebraicClosure k)ˣ) (d : AlgebraicClosure k) (hd : d ≠ 0)
    (hf : cuffFirstConstantDiagonalPoint a₀ * cuffFirstDiagonalPoint d ∈
      cuffMatrixJetPair 2 a b) :
    CuffPairDense (cuffMatrixArcPoint a).ofConv (cuffMatrixArcPoint b).ofConv :=
  cuffPairDense_of_factoredFirstCuff (two_ne_zero_algebraicClosure (k := k)) a b
    (M.cuffMatrixJetPair_one_dense P hu hv hw a b ha hb) a₀ d hd hf

/-- A narrow marking plus a single diagonalized first cuff with nonzero first squared trace
proves full Zariski density `CuffPairDense` of the projective cuff pair (X l.1456–1473,
5615–5637). -/
theorem narrowMarking_cuffPairDense_of_diagonalFirstCuff {k : Type} [Field k] [CharZero k]
    {B : BarGroups} {i : Fin 3} {ρ : B.H i →* SpecialLinearGroup (Fin 2) k}
    (M : NarrowMarking B i ρ) (P : Fin (2 * M.genus - 2)) {u v : B.H i}
    (hu : M.cuff (M.pants P 0) = u ∨ M.cuff (M.pants P 0) = u⁻¹)
    (hv : M.cuff (M.pants P 1) = v ∨ M.cuff (M.pants P 1) = v⁻¹)
    (hw : M.cuff (M.pants P 2) = u * v ∨ M.cuff (M.pants P 2) = (u * v)⁻¹)
    (a b : PGL(Fin 2, (AlgebraicClosure k)⟦X⟧))
    (ha : ProjGenLinGroup.map PowerSeries.constantCoeff a =
      SpecialLinearGroup.toPGL
        (SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) (ρ u)))
    (hb : ProjGenLinGroup.map PowerSeries.constantCoeff b =
      SpecialLinearGroup.toPGL
        (SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) (ρ v)))
    (g : SL(2, AdjoinRoot (X ^ 2 : (AlgebraicClosure k)[X])))
    (h01 : g.val 0 1 = 0) (h10 : g.val 1 0 = 0)
    (htr : (ArcGroup.Unipotent.secondJetCoefficientEquiv (AlgebraicClosure k)
      (g.val.trace ^ 2)).snd ≠ 0)
    (hg : cuffMatrixJetPoint 2 (SpecialLinearGroup.toPGL g) ∈ cuffMatrixJetPair 2 a b) :
    CuffPairDense (cuffMatrixArcPoint a).ofConv (cuffMatrixArcPoint b).ofConv :=
  cuffPairDense_of_diagonalFirstCuff (two_ne_zero_algebraicClosure (k := k)) a b
    (M.cuffMatrixJetPair_one_dense P hu hv hw a b ha hb) g h01 h10 htr hg

/-- Eliminating the infinite higher-kernel hypothesis from `NarrowMarking.hasDenseCuffFiber`:
a narrow marking plus a single diagonalized first cuff with nonzero first squared trace directly
produces `HasDenseCuffFiber A T (AlgebraicClosure k)` (X l.1456–1473, 5615–5644). -/
theorem narrowMarking_hasDenseCuffFiber_of_diagonalFirstCuff
    {k R W : Type} [Field k] [CharZero k] [CommRing R] [AddCommGroup W] [Module R W]
    [Algebra R (AlgebraicClosure k)]
    {B : BarGroups} {i : Fin 3} {ρ : B.H i →* SpecialLinearGroup (Fin 2) k}
    (M : NarrowMarking B i ρ) (P : Fin (2 * M.genus - 2)) {u v : B.H i}
    (hu : M.cuff (M.pants P 0) = u ∨ M.cuff (M.pants P 0) = u⁻¹)
    (hv : M.cuff (M.pants P 1) = v ∨ M.cuff (M.pants P 1) = v⁻¹)
    (hw : M.cuff (M.pants P 2) = u * v ∨ M.cuff (M.pants P 2) = (u * v)⁻¹)
    {C : DGCat (AlgebraicClosure k)} {one : C.Obj}
    (D : Annular.DefectRealization C one) (hD : D.InvariantsVanish)
    (A T : W →ₗ[R] W)
    (j : AlgebraicClosure k ⊗[R] W →ₗ[AlgebraicClosure k] D.cuffCoefficient)
    (hj : Function.Injective j)
    (a b : PGL(Fin 2, (AlgebraicClosure k)⟦X⟧))
    (ha : ProjGenLinGroup.map PowerSeries.constantCoeff a =
      SpecialLinearGroup.toPGL
        (SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) (ρ u)))
    (hb : ProjGenLinGroup.map PowerSeries.constantCoeff b =
      SpecialLinearGroup.toPGL
        (SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) (ρ v)))
    (readA : ∀ x, j (A.lTensor (AlgebraicClosure k) x) = cuffHolonomy D.cuffCoefficient
      (cuffMatrixArcPoint (k := AlgebraicClosure k) a).ofConv (j x))
    (readB : ∀ x, j (T.lTensor (AlgebraicClosure k) x) = cuffHolonomy D.cuffCoefficient
      (cuffMatrixArcPoint (k := AlgebraicClosure k) b).ofConv (j x))
    (g : SL(2, AdjoinRoot (X ^ 2 : (AlgebraicClosure k)[X])))
    (h01 : g.val 0 1 = 0) (h10 : g.val 1 0 = 0)
    (htr : (ArcGroup.Unipotent.secondJetCoefficientEquiv (AlgebraicClosure k)
      (g.val.trace ^ 2)).snd ≠ 0)
    (hg : cuffMatrixJetPoint 2 (SpecialLinearGroup.toPGL g) ∈ cuffMatrixJetPair 2 a b) :
    HasDenseCuffFiber A T (AlgebraicClosure k) :=
  M.hasDenseCuffFiber P hu hv hw D hD A T j hj a b ha hb readA readB
    (narrowMarking_cuffMatrixKernels_of_diagonalFirstCuff M P hu hv hw a b ha hb g h01 h10 htr hg)

/-- Bundled Jordan-diagonal cuff factorization and Zariski-dense narrow-marking jet package over
a characteristic-zero field `k` (Paper X §3–4 l.1456–1473, §9 l.5615–5644). -/
structure CuffJetDensityPackage (k : Type) [Field k] [CharZero k] where
  /-- Ambient bar-group triple. -/
  bars : BarGroups
  /-- Marked handlebody index. -/
  barIndex : Fin 3
  /-- Character-variety representation on the marked handlebody. -/
  rep : bars.H barIndex →* SpecialLinearGroup (Fin 2) k
  /-- Narrow marking on the marked handlebody. -/
  marking : NarrowMarking bars barIndex rep
  /-- Chosen pants face. -/
  face : Fin (2 * marking.genus - 2)
  /-- First oriented cuff word of `face`. -/
  wordU : bars.H barIndex
  /-- Second oriented cuff word of `face`. -/
  wordV : bars.H barIndex
  /-- First cuff orientation witness. -/
  hu : marking.cuff (marking.pants face 0) = wordU ∨
    marking.cuff (marking.pants face 0) = wordU⁻¹
  /-- Second cuff orientation witness. -/
  hv : marking.cuff (marking.pants face 1) = wordV ∨
    marking.cuff (marking.pants face 1) = wordV⁻¹
  /-- Third cuff orientation witness (`u * v` up to inversion). -/
  hw : marking.cuff (marking.pants face 2) = wordU * wordV ∨
    marking.cuff (marking.pants face 2) = (wordU * wordV)⁻¹
  /-- First formal projective cuff arc over `AlgebraicClosure k`. -/
  arcA : PGL(Fin 2, (AlgebraicClosure k)⟦X⟧)
  /-- Second formal projective cuff arc over `AlgebraicClosure k`. -/
  arcB : PGL(Fin 2, (AlgebraicClosure k)⟦X⟧)
  /-- Order-zero agreement of `arcA` with `rep wordU`. -/
  constA : ProjGenLinGroup.map PowerSeries.constantCoeff arcA =
    SpecialLinearGroup.toPGL
      (SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) (rep wordU))
  /-- Order-zero agreement of `arcB` with `rep wordV`. -/
  constB : ProjGenLinGroup.map PowerSeries.constantCoeff arcB =
    SpecialLinearGroup.toPGL
      (SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) (rep wordV))
  /-- Diagonalized first-jet cuff matrix in `SL(2, (AlgebraicClosure k)[t]/(t²))`. -/
  diagFirstCuff : SL(2, AdjoinRoot (X ^ 2 : (AlgebraicClosure k)[X]))
  /-- Upper-right entry vanishes. -/
  diag01 : diagFirstCuff.val 0 1 = 0
  /-- Lower-left entry vanishes. -/
  diag10 : diagFirstCuff.val 1 0 = 0
  /-- Nonzero first coefficient of the squared trace. -/
  diagTraceNeZero :
    (ArcGroup.Unipotent.secondJetCoefficientEquiv (AlgebraicClosure k)
      (diagFirstCuff.val.trace ^ 2)).snd ≠ 0
  /-- The projectivized first jet lies in the subgroup generated by `arcA` and `arcB`. -/
  diagMem : cuffMatrixJetPoint 2 (SpecialLinearGroup.toPGL diagFirstCuff) ∈
    cuffMatrixJetPair 2 arcA arcB

/-- Order-zero Zariski density on the first represented jet of a `CuffJetDensityPackage`. -/
theorem CuffJetDensityPackage.constantDense {k : Type} [Field k] [CharZero k]
    (P : CuffJetDensityPackage k) :
    ∀ x : jetHopfAlgebra (AlgebraicClosure k)
        (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 (AlgebraicClosure k)) 1,
      (∀ g ∈ cuffMatrixJetPair 1 P.arcA P.arcB, g.ofConv x = 0) → x = 0 :=
  P.marking.cuffMatrixJetPair_one_dense P.face P.hu P.hv P.hw P.arcA P.arcB P.constA P.constB

/-- Jordan factorization of the diagonalized first cuff into semisimple constant diagonal times
nonzero unipotent first diagonal (X l.5620–5635). -/
theorem CuffJetDensityPackage.firstFactorization {k : Type} [Field k] [CharZero k]
    (P : CuffJetDensityPackage k) :
    ∃ (a₀ : (AlgebraicClosure k)ˣ) (d : AlgebraicClosure k), d ≠ 0 ∧
      cuffMatrixJetPoint 2 (SpecialLinearGroup.toPGL P.diagFirstCuff) =
        cuffFirstConstantDiagonalPoint a₀ * cuffFirstDiagonalPoint d :=
  cuffFirstMatrix_factorization P.diagFirstCuff P.diag01 P.diag10 P.diagTraceNeZero

/-- All higher projective congruence kernels lie in the reduced closure of `P.arcA, P.arcB`
(X l.5620–5637). -/
theorem CuffJetDensityPackage.allMatrixKernels {k : Type} [Field k] [CharZero k]
    (P : CuffJetDensityPackage k) :
    ∀ (n : ℕ) (h : PGL(Fin 2, AdjoinRoot (X ^ (n + 2) : (AlgebraicClosure k)[X]))),
      cuffMatrixReduction (k := AlgebraicClosure k) (n + 1) h = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair (n + 2) P.arcA P.arcB),
        (cuffMatrixJetPoint (n + 2) h).ofConv x = 0 :=
  narrowMarking_cuffMatrixKernels_of_diagonalFirstCuff P.marking P.face P.hu P.hv P.hw
    P.arcA P.arcB P.constA P.constB P.diagFirstCuff P.diag01 P.diag10 P.diagTraceNeZero P.diagMem

/-- Full Zariski density `CuffPairDense` of the projective cuff pair on the rational arc group
(X l.1456–1473, 5615–5637). -/
theorem CuffJetDensityPackage.cuffPairDense {k : Type} [Field k] [CharZero k]
    (P : CuffJetDensityPackage k) :
    CuffPairDense (cuffMatrixArcPoint P.arcA).ofConv (cuffMatrixArcPoint P.arcB).ofConv :=
  narrowMarking_cuffPairDense_of_diagonalFirstCuff P.marking P.face P.hu P.hv P.hw
    P.arcA P.arcB P.constA P.constB P.diagFirstCuff P.diag01 P.diag10 P.diagTraceNeZero P.diagMem

/-- Realization of a `CuffJetDensityPackage` on an annular defect module yields
`HasDenseCuffFiber A T (AlgebraicClosure k)` (X l.5615–5644). -/
theorem CuffJetDensityPackage.hasDenseCuffFiber {k R W : Type} [Field k] [CharZero k]
    [CommRing R] [AddCommGroup W] [Module R W] [Algebra R (AlgebraicClosure k)]
    (P : CuffJetDensityPackage k)
    {C : DGCat (AlgebraicClosure k)} {one : C.Obj}
    (D : Annular.DefectRealization C one) (hD : D.InvariantsVanish)
    (A T : W →ₗ[R] W)
    (j : AlgebraicClosure k ⊗[R] W →ₗ[AlgebraicClosure k] D.cuffCoefficient)
    (hj : Function.Injective j)
    (readA : ∀ x, j (A.lTensor (AlgebraicClosure k) x) = cuffHolonomy D.cuffCoefficient
      (cuffMatrixArcPoint (k := AlgebraicClosure k) P.arcA).ofConv (j x))
    (readB : ∀ x, j (T.lTensor (AlgebraicClosure k) x) = cuffHolonomy D.cuffCoefficient
      (cuffMatrixArcPoint (k := AlgebraicClosure k) P.arcB).ofConv (j x)) :
    HasDenseCuffFiber A T (AlgebraicClosure k) :=
  narrowMarking_hasDenseCuffFiber_of_diagonalFirstCuff P.marking P.face P.hu P.hv P.hw
    D hD A T j hj P.arcA P.arcB P.constA P.constB readA readB
    P.diagFirstCuff P.diag01 P.diag10 P.diagTraceNeZero P.diagMem

/-- A fiberwise defect-realized `CuffJetDensityPackage` over `AlgebraicClosure k` eliminates
every common fixed vector of `A.lTensor` and `T.lTensor` (X l.5620–5644). -/
theorem CuffJetDensityPackage.fixed_eq_zero {k R W : Type} [Field k] [CharZero k]
    [CommRing R] [AddCommGroup W] [Module R W] [Algebra R (AlgebraicClosure k)]
    (P : CuffJetDensityPackage k)
    {C : DGCat (AlgebraicClosure k)} {one : C.Obj}
    (D : Annular.DefectRealization C one) (hD : D.InvariantsVanish)
    (A T : W →ₗ[R] W)
    (j : AlgebraicClosure k ⊗[R] W →ₗ[AlgebraicClosure k] D.cuffCoefficient)
    (hj : Function.Injective j)
    (readA : ∀ x, j (A.lTensor (AlgebraicClosure k) x) = cuffHolonomy D.cuffCoefficient
      (cuffMatrixArcPoint (k := AlgebraicClosure k) P.arcA).ofConv (j x))
    (readB : ∀ x, j (T.lTensor (AlgebraicClosure k) x) = cuffHolonomy D.cuffCoefficient
      (cuffMatrixArcPoint (k := AlgebraicClosure k) P.arcB).ofConv (j x))
    (x : AlgebraicClosure k ⊗[R] W)
    (hAx : A.lTensor (AlgebraicClosure k) x = x)
    (hTx : T.lTensor (AlgebraicClosure k) x = x) : x = 0 :=
  (P.hasDenseCuffFiber D hD A T j hj readA readB).fixed_eq_zero x hAx hTx

/-- Descent from fiberwise `CuffJetDensityPackage` realizations at every maximal ideal of `R`
(with characteristic-zero residue fields) to a global linear splitting of the simultaneous cuff
difference on a finite projective stage `W` and on every module test `M ⊗[R] W`
(Paper X l.5615–5644). -/
theorem cuff_split_tested_of_diagonalNarrowMarkings
    {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    [Module.Finite R W] [Module.Projective R W]
    (A T : W →ₗ[R] W)
    (hChar : ∀ (m : Ideal R) [m.IsMaximal], CharZero m.ResidueField)
    (hFiber : ∀ (m : Ideal R) [m.IsMaximal],
      letI : CharZero m.ResidueField := hChar m
      ∃ (P : CuffJetDensityPackage m.ResidueField)
        (C : DGCat (AlgebraicClosure m.ResidueField)) (one : C.Obj)
        (D : Annular.DefectRealization C one)
        (j : AlgebraicClosure m.ResidueField ⊗[R] W →ₗ[AlgebraicClosure m.ResidueField]
          D.cuffCoefficient),
        D.InvariantsVanish ∧ Function.Injective j ∧
        (∀ x, j (A.lTensor (AlgebraicClosure m.ResidueField) x) = cuffHolonomy D.cuffCoefficient
          (cuffMatrixArcPoint (k := AlgebraicClosure m.ResidueField) P.arcA).ofConv (j x)) ∧
        (∀ x, j (T.lTensor (AlgebraicClosure m.ResidueField) x) = cuffHolonomy D.cuffCoefficient
          (cuffMatrixArcPoint (k := AlgebraicClosure m.ResidueField) P.arcB).ofConv (j x))) :
    (∃ r : W × W →ₗ[R] W, ∀ x, r (A x - x, T x - x) = x) ∧
    (∀ (M : Type) [AddCommGroup M] [Module R M],
      ∃ s : (M ⊗[R] W) × (M ⊗[R] W) →ₗ[R] (M ⊗[R] W), ∀ x,
        s (A.lTensor M x - x, T.lTensor M x - x) = x) := by
  have hDense : ∀ (m : Ideal R) [m.IsMaximal],
      HasDenseCuffFiber A T (AlgebraicClosure m.ResidueField) := by
    intro m _
    have : CharZero m.ResidueField := hChar m
    obtain ⟨P, C, one, D, j, hD, hj, readA, readB⟩ := hFiber m
    exact P.hasDenseCuffFiber D hD A T j hj readA readB
  exact ⟨cuff_split_of_geometricFibers A T fun m _ ↦ (hDense m).fixed_eq_zero,
    fun M _ _ ↦ cuff_split_tested_of_markedFibers A T hDense M⟩

end CuffJetDensity

/-! ### Section 5: Joint Cable/Cuff Transport Bundle -/

section JointBundle

open DGCat DGCat.ReturningCollar KnotBar.CableBar CableCutRotation Strict TopologicalSpace

/-- Joint assembly record pairing all four cable/cuff transport packages for downstream C6/C8/C10
consumption:
1. Cable bar 67 core matching, tapered slope/ordinary winding, and A-end midpoint homology;
2. Rounded product-bar Heegaard splitting, disjoint theta self-collars, components, and incidence;
3. Cable-cut dg rotation quasi-isomorphisms and oriented lasagna skein/vacuum returns;
4. Jordan-diagonal first-cuff factorization and Zariski-dense narrow-marking jet fibers. -/
structure CableCuffTransportBundle (k : Type) [Field k] [CharZero k]
    (A : LasagnaAlgebra k) (J : Opens ℝ) (sheet : Bool)
    {B L : DGCat k} (compare : DGFunctor B L)
    (fixed : DGFunctor ((pathCategory k (cuffRegion fixedCuffBase × Circle)).tensor L) B)
    (exchanged : DGFunctor ((pathCategory k (cuffRegion exchangedCuffBase × Circle)).tensor L) B)
    (pFix : cutSlab fixedCutCuff J)
    (pExch : cutSlab (exchangedCutCuff sheet) J)
    (h : ℝ) (hh : h < 0) where
  /-- Pillar 1: cable bar 67 tapered core match and A-end midpoint homology. -/
  cableBar : CableBarMatchPackage
  /-- Pillar 2: rounded product-bar Heegaard splitting and theta self-collars. -/
  productBar : ProductBarThetaPackage h hh
  /-- Pillar 3: cable-cut rotation passages and oriented skein/vacuum returns. -/
  cableCut : CableCutSkeinReturnPackage k A J sheet compare fixed exchanged pFix pExch
  /-- Pillar 4: Jordan-diagonal cuff factorization and narrow-marking jet density. -/
  cuffJet : CuffJetDensityPackage k

/-- Build the joint `CableCuffTransportBundle` using the canonical cable bar 67 match and
linearized orbit rotations alongside supplied `ProductBarThetaPackage` and
`CuffJetDensityPackage` data. -/
def CableCuffTransportBundle.ofThetaAndJet {k : Type} [Field k] [CharZero k]
    (A : LasagnaAlgebra k) (J : Opens ℝ) (sheet : Bool)
    {B L : DGCat k} (compare : DGFunctor B L)
    (fixed : DGFunctor ((pathCategory k (cuffRegion fixedCuffBase × Circle)).tensor L) B)
    (exchanged : DGFunctor ((pathCategory k (cuffRegion exchangedCuffBase × Circle)).tensor L) B)
    (pFix : cutSlab fixedCutCuff J)
    (pExch : cutSlab (exchangedCutCuff sheet) J)
    {h : ℝ} (hh : h < 0)
    (theta : ProductBarThetaPackage h hh)
    (jet : CuffJetDensityPackage k) :
    CableCuffTransportBundle k A J sheet compare fixed exchanged pFix pExch h hh where
  cableBar := canonicalCableBarMatchPackage
  productBar := theta
  cableCut := CableCutSkeinReturnPackage.ofLinearOrbit A J sheet compare fixed exchanged pFix pExch
  cuffJet := jet

/-- Summary transport theorem for a `CableCuffTransportBundle`: simultaneously extracts core
disjointness, product-bar splitting surface identification, fixed-cuff trace quasi-isomorphism,
exchanged double-vacuum triviality vs. nontrivial frame monodromy, and Zariski density of the
projective cuff arc pair. -/
theorem CableCuffTransportBundle.transport_summary {k : Type} [Field k] [CharZero k]
    {A : LasagnaAlgebra k} {J : Opens ℝ} {sheet : Bool}
    {B L : DGCat k} {compare : DGFunctor B L}
    {fixed : DGFunctor ((pathCategory k (cuffRegion fixedCuffBase × Circle)).tensor L) B}
    {exchanged : DGFunctor ((pathCategory k (cuffRegion exchangedCuffBase × Circle)).tensor L) B}
    {pFix : cutSlab fixedCutCuff J}
    {pExch : cutSlab (exchangedCutCuff sheet) J}
    {h : ℝ} {hh : h < 0}
    (T : CableCuffTransportBundle k A J sheet compare fixed exchanged pFix pExch h hh) :
    Disjoint (range KnotBar.seamSixCoreInO) (range (OpenGlue.inr KnotBar.fillGlue)) ∧
    T.productBar.splitting.surface =
      KnotBar.ProductBar.roundedCollaredGenusTwoEnd.boundaryParallelSurface hh ∧
    (Trace.mapHom (collarReturnCoefficient _ _ T.cableCut.fixedNatQuasiIso)).QuasiIso ∧
    (∀ x, T.cableCut.exchangedDoubleVacuum x = x) ∧
    ((basisCycle k (FundamentalGroupoid.fromPath (.mk exchangedFrameLoop))).val ≠
      (pathCategory k Circle).id ⟨(1 : Circle) ^ (-1 : ℤ)⟩) ∧
    Annular.DefectRealization.CuffPairDense
      (cuffMatrixArcPoint T.cuffJet.arcA).ofConv
      (cuffMatrixArcPoint T.cuffJet.arcB).ofConv :=
  ⟨T.cableBar.coresDisjoint,
    T.productBar.splittingSurface,
    T.cableCut.fixedTraceQuasiIso,
    T.cableCut.exchangedDoubleVacuumId,
    T.cableCut.exchangedFrameNontrivial,
    T.cuffJet.cuffPairDense⟩

end JointBundle

end ExoticS4.Handles.CableCuffTransport
