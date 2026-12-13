module

public import ExoticS4.Paper.Manifold.ProductBarThetaSweep
public import ExoticS4.Paper.Manifold.ProductBarThetaWord
import all TauCeti.Topology.Circle.Loop
import all TauCeti.Topology.Circle.Degree
import all ExoticS4.Paper.Manifold.ProductBarThetaOuter
import all ExoticS4.Paper.Manifold.ProductBarProjection
import all ExoticS4.Paper.Manifold.ProductBarTorus

/-!
# Placed word of the outer theta cuff

The oriented circle tracing the attached band gives the same based class as
its spine on the surface and at every inward height of #912 (X l.1619–1624).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

noncomputable section

/-- The parametrized outer cuff based on the upper self circle by following
the joining arc and its upper foot (X l.1619–1624). -/
def outerBasedLoop : Path (selfCuff true 1) (selfCuff true 1) :=
  (cuffAccess.trans outerPath).trans cuffAccess.symm

/-- One full turn around the cuff follows the four arcs in their specified order. -/
theorem outerCuff_expLoop (t : I) : outerCuff (Circle.expLoop t) = outerPath t :=
  outerPath.toCircle_exp t

/-- The based outer cuff and spine are homotopic on the actual rounded surface. -/
theorem outerBasedLoop_homotopic_spine : outerBasedLoop.Homotopic thetaBandLoop := by
  have hs : (cuffAccess.trans outerPath).Homotopic (thetaBandLoop.trans cuffAccess) :=
    outerPath_surface_word
  exact (((hs.hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_assoc _ _ _)).trans
    ((Path.Homotopic.refl _).hcomp (Path.Homotopic.trans_symm _))).trans
      (Path.Homotopic.trans_refl _)

/-- Positive loops around the two self circles, based at the upper marked point by
the same bridge that enters the outer cuff word (X l.1621–1624). -/
def basedSelf (upper : Bool) : Path (selfCuff true 1) (selfCuff true 1) :=
  if upper then Circle.expLoop.map (selfCuff true).continuous
  else (thetaBridge.trans (Circle.expLoop.map (selfCuff false).continuous)).trans thetaBridge.symm

/-- The based difference identity already holds on the marked surface. Consequently
any single representation or specialization evaluates the three physical loops
with the same choice of base paths (X l.1621–1629). -/
theorem outerBasedLoop_class :
    pathClass outerBasedLoop = pathClass (basedSelf true) * (pathClass (basedSelf false))⁻¹ := by
  rw [pathClass_eq outerBasedLoop_homotopic_spine, ← pathClass_symm, ← pathClass_trans]
  apply pathClass_eq
  change ((((Circle.expLoop.map (selfCuff true).continuous).trans thetaBridge).trans
    (Circle.expLoop.map (selfCuff false).continuous).symm).trans thetaBridge.symm).Homotopic
    ((Circle.expLoop.map (selfCuff true).continuous).trans
      ((thetaBridge.trans (Circle.expLoop.map (selfCuff false).continuous)).trans
        thetaBridge.symm).symm)
  rw [Path.trans_symm, Path.trans_symm, Path.symm_symm]
  exact (Path.Homotopic.trans_assoc _ _ _).trans (Path.Homotopic.trans_assoc _ _ _)

private theorem upper_base : roundedBoundaryTorusProjection (selfCuff true 1) = torusBase :=
  Subtype.ext (selfCuff_horizontal_torus 1)

/-- In the marked free group the outer cuff reads the first generator times the
inverse second generator (X l.1621–1624). -/
theorem torusGroupEquiv_outerBasedLoop :
    torusGroupEquiv (pathClass ((outerBasedLoop.map roundedBoundaryTorusProjection.continuous).cast
      upper_base.symm upper_base.symm)) = FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ := by
  apply Eq.trans _ torusGroupEquiv_thetaBandLoop
  apply congrArg torusGroupEquiv
  apply pathClass_eq
  exact ((outerBasedLoop_homotopic_spine.map roundedBoundaryTorusProjection).pathCast _ _)

/-- At each negative height of #912, the placed cuff and spine have the same
based homotopy in the product bar (X l.1619–1624). -/
theorem placedOuterBasedLoop_homotopic_spine {h : ℝ} (hh : h < 0) :
    let j := (roundedCollaredGenusTwoEnd.boundaryParallelSurface hh).incl
    (outerBasedLoop.map j.continuous).Homotopic (thetaBandLoop.map j.continuous) :=
  outerBasedLoop_homotopic_spine.map _

private def reading := torusGroupEquiv.toMonoidHom.comp
  (PathGroup.mapOfEq roundedBoundaryTorusProjection upper_base)

private theorem reading_upper : reading (pathClass (basedSelf true)) = FreeGroup.of 0 := by
  change torusGroupEquiv (PathGroup.mapOfEq _ _ _) = _
  rw [PathGroup.mapOfEq_pathClass]
  have he : (((basedSelf true).map roundedBoundaryTorusProjection.continuous).cast
      upper_base.symm upper_base.symm) = horizontalLoop :=
    Path.ext (funext fun t => Subtype.ext (selfCuff_horizontal_torus (Circle.expLoop t)))
  rw [he, torusGroupEquiv_horizontal]

private theorem reading_outer :
    reading (pathClass outerBasedLoop) = FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ := by
  change torusGroupEquiv (PathGroup.mapOfEq _ _ _) = _
  rw [PathGroup.mapOfEq_pathClass]
  exact torusGroupEquiv_outerBasedLoop

private theorem reading_lower : reading (pathClass (basedSelf false)) = FreeGroup.of 1 := by
  have he := congrArg reading outerBasedLoop_class
  rw [map_mul, map_inv, reading_outer, reading_upper] at he
  exact inv_injective (mul_left_cancel he).symm

/-- One path from the marked base of the open bar calibrates all three loops
simultaneously, at the chosen negative level. Thus a single integral representation
of that marked bar evaluates these physical loops at its two specified self
matrices and their difference word (X l.1619–1629). -/
theorem placedCuffs_commonTail {h : ℝ} (hh : h < 0) :
    let H := roundedCollaredGenusTwoEnd
    let j := (H.boundaryParallelSurface hh).incl
    ∃ t : Path H.basepoint (j (selfCuff true 1)),
      let atBase (l : Path (selfCuff true 1) (selfCuff true 1)) :=
        pathClass ((t.trans (l.map j.continuous)).trans t.symm)
      atBase (basedSelf true) = H.cuffClass 0 ∧
        atBase (basedSelf false) = H.cuffClass 1 ∧
        atBase outerBasedLoop = H.cuffClass 0 * (H.cuffClass 1)⁻¹ := by
  obtain ⟨t, ht⟩ := roundedEnd_wordTail upper_base h
  refine ⟨t, roundedEndGroupEquiv.injective ?_, roundedEndGroupEquiv.injective ?_,
    roundedEndGroupEquiv.injective ?_⟩
  · exact (ht (basedSelf true)).trans (reading_upper.trans roundedEnd_cuffWords.1.symm)
  · exact (ht (basedSelf false)).trans (reading_lower.trans roundedEnd_cuffWords.2.1.symm)
  · rw [map_mul, map_inv, roundedEnd_cuffWords.1, roundedEnd_cuffWords.2.1]
    exact (ht outerBasedLoop).trans reading_outer

end

end ExoticS4.KnotBar.ProductBar.ThetaBand
