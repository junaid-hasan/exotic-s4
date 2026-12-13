module

public import ExoticS4.Paper.Manifold.BCableHomology
public import ExoticS4.Paper.Manifold.BarTwelveGlobalTransport
public import ExoticS4.Paper.Manifold.TaperedCableTransport

/-!
# The exceptional marking across the cable cylinder

On the exceptional axis the section exchange changes the annular phase by a
constant. Thus the positive C turn is the positive once-around B loop of row
10 of Table 1 (X l.619–623, 646–647, 833–839).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.CableBar

noncomputable section

private abbrev leftRadius : LeftBand :=
  (matchedLeftParameters.symm (exceptionalBase, cornerRadius)).2

private abbrev leftPhase : Circle := (sectionEndExchange.symm exceptionalBase).val.2

private theorem leftAxis_phase (t : I) :
    (sectionEndExchange.symm (exceptionalTurn t)).val.2 = leftPhase * Circle.expLoop t := by
  have he : rightOrbitMap (exceptionalTurn t) = rightOrbitMap exceptionalBase := by
    apply Subtype.ext
    change (0 : ℂ) ^ 2 * _ = 0 ^ 2 * _
    simp
  let phase (a : LeftOrbit) := PantsShear.circlePhase (endExchange.factor a) (endExchange.factor_ne_zero a)
  change (exceptionalBase.val.2 * Circle.expLoop t) / phase (endExchange.base.symm (rightOrbitMap (exceptionalTurn t))) =
    (exceptionalBase.val.2 / phase (endExchange.base.symm (rightOrbitMap exceptionalBase))) * Circle.expLoop t
  simp only [he]
  simp [div_eq_mul_inv, mul_right_comm]

/-- The point on the B exceptional core paired to the marked C turn by the
actual end exchange. -/
def exceptionalBPoint : seamSixCoreBlock :=
  seamSixCorePoint ((leftRadius.val : ℂ) * (leftPhase : ℂ)) (by
    change 0 < ‖_ - (0 : ℂ)‖ ∧ ‖_ - (0 : ℂ)‖ < 1 / 4
    rw [sub_zero, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg leftRadius.property.1.le]
    exact leftRadius.property)

/-- The marked C turn, viewed on the B side, is exactly the section-10 slope
through the B exceptional point. -/
theorem exceptionalTurn_left_apply (t : I) :
    leftCoreSlice matchedEndCollars cornerRadius (exceptionalTurn t) =
      seamSixCoreInO (seamSixSlopeLoop 1 1 exceptionalBPoint t) := by
  apply congrArg seamSixChart.symm
  let v := sectionEndExchange.symm (exceptionalTurn t)
  have hz : v.val.1 = 0 := by
    change (0 : ℂ) / _ = 0
    simp
  change ((Real.sqrt leftRadius.val : ℂ) * v.val.1 * (v.val.2 : ℂ), (leftRadius.val : ℂ) * (v.val.2 : ℂ)) =
    ((Circle.expLoop t : ℂ) ^ (1 : ℤ) * 0,
      (Circle.expLoop t : ℂ) ^ (1 : ℤ) * ((leftRadius.val : ℂ) * (leftPhase : ℂ)))
  simp [hz, v, leftAxis_phase, mul_left_comm, mul_comm, mul_assoc]

private theorem basedLoop_eq_of_track {X : Type*} [TopologicalSpace X] {x y z : X}
    (η : Path x y) (e : y = z) (α : Path y y) (β : Path z z) (h : ∀ t, α t = β t) :
    basedLoop η α = basedLoop (η.cast rfl e.symm) β := by
  subst z
  have he : α = β := Path.ext (funext h)
  subst β
  rfl

/-- At every B-side basing path the exchanged positive exceptional turn has the
homology class of row 10 of Table 1. -/
theorem exceptionalTurn_left_tableOne
    (η : Path oBase (leftCoreSlice matchedEndCollars cornerRadius exceptionalBase)) :
    oLoopClass (basedLoop η (exceptionalTurn.map (leftCoreSlice matchedEndCollars cornerRadius).continuous)) =
      tableOneImage 10 := by
  let s := leftCoreSlice matchedEndCollars cornerRadius
  have e : s exceptionalBase = seamSixCoreInO exceptionalBPoint := by
    simpa only [s, Path.source] using exceptionalTurn_left_apply 0
  rw [basedLoop_eq_of_track η e _ ((seamSixSlopeLoop 1 1 exceptionalBPoint).map bCableCoreMap.continuous)
    exceptionalTurn_left_apply]
  exact seamSix_sectionTen_tableOne exceptionalBPoint _

private theorem exceptionalStage_of_basing {X : Type*} [TopologicalSpace X]
    (f : C(OSpace, X))
    (δ : Path (f oBase) (f (leftCoreSlice matchedEndCollars cornerRadius exceptionalBase)))
    (readQ : PathGroup.conjPath δ
      (PathGroup.map (f.comp (leftCoreSlice matchedEndCollars cornerRadius))
        exceptionalBase (pathClass exceptionalTurn)) = PathGroup.map f oBase (pathClass oLoopQ))
    {G : Type*} [Group G] (φ : PathGroup X (f oBase) →* G) :
    let i := φ.comp (PathGroup.map f oBase)
    let p := i (pathClass oLoopP)
    let y := i (pathClass oLoopY)
    let b := i (pathClass oLoopB)
    p = i (pathClass oLoopQ) → Commute p y → Commute p b → Commute y b →
      ∃ g, g * Pi1.slope p y b 10 * g⁻¹ = Pi1.slope p y b 11 * (Pi1.slope p y b 7)⁻¹ := by
  intro i p y b hpq hpy hpb hyb
  let : IsMulCommutative i.range := ospace_range_commutative_of_generators i hpq hpy hpb hyb
  let s := leftCoreSlice matchedEndCollars cornerRadius
  let η := (PathConnectedSpace.joined oBase (s exceptionalBase)).somePath
  let β := η.map f.continuous
  let v := PathGroup.map (f.comp s) exceptionalBase (pathClass exceptionalTurn)
  have readB : φ (PathGroup.conjPath β v) = Pi1.slope p y b 10 := by
    have h := map_eq_slope_of_tableOneImage i _ 10 (exceptionalTurn_left_tableOne η)
    simpa only [i, p, y, b, β, v, s, MonoidHom.comp_apply, PathGroup.map_pathClass,
      path_map_basedLoop, PathGroup.conjPath_pathClass, basedLoop, Path.map_trans, Path.map_symm,
      Path.map_map] using h
  have hc := PathGroup.conjPath_trans δ β.symm (PathGroup.conjPath β v)
  rw [PathGroup.conjPath_symm, MulEquiv.symm_apply_apply, PathGroup.conjPath_loop_apply, readQ] at hc
  refine ⟨φ (pathClass (δ.trans β.symm)), ?_⟩
  have h := congrArg φ hc
  simp only [map_mul, map_inv, readB] at h
  have hq : φ (PathGroup.map f oBase (pathClass oLoopQ)) = p := hpq.symm
  rw [hq] at h
  convert h using 1
  simp [Pi1.slope, Pi1.table1]
  group

/-- After the core image becomes abelian, the exceptional turn of the open
matched cable conjugates x₁₀ to x₁₁ x₇⁻¹ (X l.833–839). -/
theorem matchedCable_exceptionalStage {G : Type*} [Group G]
    (φ : PathGroup MatchedSpace (coreMap matchedEndCollars oBase) →* G) :
    let i := φ.comp (PathGroup.map (coreMap matchedEndCollars) oBase)
    let p := i (pathClass oLoopP)
    let y := i (pathClass oLoopY)
    let b := i (pathClass oLoopB)
    p = i (pathClass oLoopQ) → Commute p y → Commute p b → Commute y b →
      ∃ g, g * Pi1.slope p y b 10 * g⁻¹ = Pi1.slope p y b 11 * (Pi1.slope p y b 7)⁻¹ :=
  exceptionalStage_of_basing _ _ matchedExceptionalTurn_left_basing φ

private theorem taperedExceptional_left_basing :
    let f := coreMap taperedEndCollars
    let slide : Path (rightCoreSlice taperedEndCollars cornerRadius exceptionalBase)
        (rightCoreSlice matchedEndCollars cornerRadius exceptionalBase) :=
      taperedRightCollarHomotopy.evalAt (exceptionalBase, cornerRadius)
    let η := exceptionalApproach.trans slide.symm
    let across := coreAcross taperedEndCollars exceptionalBase cornerRadius
    PathGroup.conjPath ((η.map f.continuous).trans across.symm)
      (PathGroup.map (f.comp (leftCoreSlice taperedEndCollars cornerRadius))
        exceptionalBase (pathClass exceptionalTurn)) = PathGroup.map f oBase (pathClass oLoopQ) := by
  intro f slide η across
  let v := pathClass exceptionalTurn
  have hc := coreAcross_conjPath taperedEndCollars exceptionalBase cornerRadius v
  change PathGroup.conjPath across _ = _ at hc
  rw [PathGroup.conjPath_trans, ← hc, PathGroup.conjPath_symm, MulEquiv.symm_apply_apply,
    PathGroup.map_comp, MonoidHom.comp_apply, ← PathGroup.map_conjPath]
  have hs := taperedRightCollar_conjPath exceptionalBase cornerRadius v
  change PathGroup.conjPath slide _ = _ at hs
  rw [PathGroup.conjPath_trans, ← hs, PathGroup.conjPath_symm, MulEquiv.symm_apply_apply,
    exceptionalTurn_basing]

/-- The exceptional-cable input of `Pi1.BarTransport.of_stages` for the
actual tapered cylinder, after the four late-stage relations (X l.833–839). -/
theorem taperedCable_exceptionalStage {G : Type*} [Group G]
    (φ : PathGroup TaperedSpace (coreMap taperedEndCollars oBase) →* G) :
    let i := φ.comp (PathGroup.map (coreMap taperedEndCollars) oBase)
    let p := i (pathClass oLoopP)
    let y := i (pathClass oLoopY)
    let b := i (pathClass oLoopB)
    p = i (pathClass oLoopQ) → Commute p y → Commute p b → Commute y b →
      ∃ g, g * Pi1.slope p y b 10 * g⁻¹ = Pi1.slope p y b 11 * (Pi1.slope p y b 7)⁻¹ :=
  exceptionalStage_of_basing _ _ taperedExceptional_left_basing φ

end

end ExoticS4.KnotBar.CableBar
