module

public import ExoticS4.Paper.Manifold.CableEndExchange
public import ExoticS4.Paper.Manifold.OSpaceBundleRel

/-!
# The marked exceptional turn in the C cable collar

The normalized exceptional circle is the original filling annulus at `α = 0`.
A radial path in the filling joins it to the small meridian used to define the
global class `q` (X l.513–523, 734–743, 786–787).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.CableBar

noncomputable section

private def axisPhase : Circle := ⟨-Complex.I, by simp [Submonoid.unitSphere]⟩

/-- The normal radius of the based C section. -/
abbrev cornerRadius : Band := ⟨1, by norm_num⟩

private def phaseLoop : Path axisPhase axisPhase where
  toFun t := axisPhase * Circle.expLoop t
  continuous_toFun := continuous_const.mul Circle.expLoop.continuous
  source' := by simp
  target' := by simp

private def discCenter : Metric.ball (0 : ℂ) (1 / 4) := ⟨0, by norm_num⟩

private def discRadius : Path cornerDiscPoint discCenter := by
  let p := Path.segment (cornerDiscPoint : ℂ) (discCenter : ℂ)
  have hp (t : I) : p t ∈ Metric.ball (0 : ℂ) (1 / 4) :=
    (convex_ball (0 : ℂ) (1 / 4)).lineMap_mem
      cornerDiscPoint.property discCenter.property t.property
  exact ⟨⟨fun t ↦ ⟨p t, hp t⟩, p.continuous.subtype_mk hp⟩,
    Subtype.ext p.source, Subtype.ext p.target⟩

private def axisCollar : C(Circle, OSpace) :=
  ⟨fun u ↦ rightCollar (exceptionalAxis u, cornerRadius),
    isOpenEmbedding_rightCollar.continuous.comp (exceptionalAxis.continuous.prodMk
      continuous_const)⟩

private theorem axisCollar_apply (u : Circle) :
    axisCollar u = fillCoordinates (discCenter, ⟨u, by norm_num⟩) := by
  rw [show axisCollar u = rightCollar (exceptionalAxis u, cornerRadius) from rfl,
    rightCollar_exceptionalAxis]
  simp only [Complex.ofReal_one, one_mul]
  rfl

private theorem phaseLoop_agrees (t : I) : (phaseLoop t : ℂ) = (cornerAnnulusCircle t : ℂ) := by
  change ((axisPhase * Circle.expLoop t : Circle) : ℂ) = -Complex.I *
    Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  rw [Circle.coe_mul, Circle.expLoop_apply, Circle.coe_exp]
  rfl

private theorem axisEndpoint : axisCollar axisPhase = fillCoordinates (discCenter,
    cornerAnnulusPoint) := axisCollar_apply _

private theorem axisLoop_agrees :
    (phaseLoop.map axisCollar.continuous).cast axisEndpoint.symm axisEndpoint.symm =
      fillProductLoop (Path.refl discCenter) cornerAnnulusCircle := by
  ext t
  rw [Path.cast_coe, Path.map_coe, Function.comp_apply, axisCollar_apply]
  exact congrArg (fun β : FillAnnulus ↦ fillCoordinates (discCenter, β))
    (Subtype.ext (phaseLoop_agrees t))

private def discTransport : Path (fillCoordinates (cornerDiscPoint, cornerAnnulusPoint))
    (fillCoordinates (discCenter, cornerAnnulusPoint)) :=
  (discRadius.prod (Path.refl cornerAnnulusPoint)).map fillCoordinates.continuous

private theorem discTransport_conj : PathGroup.conjPath discTransport
    (pathClass (fillProductLoop (Path.refl discCenter) cornerAnnulusCircle)) =
      pathClass cornerLocalQ := by
  apply conjPath_eq_of_homotopic
  exact homotopic_of_square
    ⟨fun p ↦ fillCoordinates (discRadius p.2, cornerAnnulusCircle p.1),
      fillCoordinates.continuous.comp ((discRadius.continuous.comp continuous_snd).prodMk
        (cornerAnnulusCircle.continuous.comp continuous_fst))⟩
    _ _ _ _ (fun t ↦ congrArg (fun α ↦ fillCoordinates (α, cornerAnnulusCircle t))
      discRadius.source.symm)
    (fun t ↦ congrArg (fun β ↦ fillCoordinates (discRadius t, β)) cornerAnnulusCircle.target.symm)
    (fun t ↦ congrArg (fun β ↦ fillCoordinates (discRadius t, β)) cornerAnnulusCircle.source.symm)
    (fun t ↦ congrArg (fun α ↦ fillCoordinates (α, cornerAnnulusCircle t)) discRadius.target.symm)

/-- Moving a cast from the endpoint of an approach to the loop it bases. -/
theorem conjPath_cast_target {x y z : OSpace} (h : z = y) (a : Path x y)
    (p : Path z z) : PathGroup.conjPath (a.cast rfl h) (pathClass p) =
      PathGroup.conjPath a (pathClass (p.cast h.symm h.symm)) := by
  subst z
  rfl

/-- Use normal radius one to include the C cable section in the core. -/
abbrev cornerSlice : C(Section, OSpace) := rightCoreSlice matchedEndCollars cornerRadius

/-- The basepoint with the same annular phase as the marked filling meridian. -/
abbrev exceptionalBase : Section := exceptionalAxis axisPhase

/-- The positive turn at the exceptional circle (X l.786–787). -/
def exceptionalTurn : Path exceptionalBase exceptionalBase :=
  phaseLoop.map exceptionalAxis.continuous

/-- Keep the original Artin tail and continue radially in the filled disc to the
exceptional axis (X l.513–523, 734–743, 786–787). -/
def exceptionalApproach : Path oBase (cornerSlice exceptionalBase) :=
  cornerApproachInO.trans (discTransport.cast rfl axisEndpoint)

/-- The positively oriented exceptional turn is the globally based meridian `q`
(X l.734–743, 786–787). -/
theorem exceptionalTurn_basing : PathGroup.conjPath exceptionalApproach
    (PathGroup.map cornerSlice exceptionalBase (pathClass exceptionalTurn)) = pathClass oLoopQ := by
  rw [PathGroup.map_pathClass, exceptionalTurn, Path.map_map, exceptionalApproach,
    PathGroup.conjPath_trans]
  change PathGroup.conjPath cornerApproachInO
    (PathGroup.conjPath (discTransport.cast rfl axisEndpoint)
      (pathClass (phaseLoop.map axisCollar.continuous))) = pathClass oLoopQ
  rw [conjPath_cast_target, axisLoop_agrees, discTransport_conj,
    PathGroup.conjPath_pathClass]
  exact bundleQ_cornerLocalQ_class.symm

end

end ExoticS4.KnotBar.CableBar
