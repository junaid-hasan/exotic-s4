module

public import ExoticS4.Paper.Manifold.ProductBarThetaBand
public import ExoticS4.Paper.Manifold.ProductBarProjection
public import ExoticS4.Paper.Manifold.ProductBarCollaredEnd
public import ExoticS4.Paper.Manifold.BarHeegaard
import all ExoticS4.Paper.Manifold.ProductBarProjection
import all ExoticS4.Paper.Manifold.ProductBarTorus

/-!
# The band-sum word on the parallel bar-45 surface

The retracted outer boundary of the proposed pants runs once around the
upper self circle, crosses the joining arc, runs backwards around the lower
circle and returns across the arc. Its projection reads the third theta word
with the original marking of the punctured torus (X l.1619–1624).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

private def selfLoop (b : Bool) := Circle.expLoop.map (selfCuff b).continuous

/-- The spine loop for the band sum with the oppositely oriented lower
self circle, on the actual rounded surface (X l.1620–1624). -/
def thetaBandLoop : Path (selfCuff true 1) (selfCuff true 1) :=
  (((selfLoop true).trans thetaBridge).trans (selfLoop false).symm).trans thetaBridge.symm

private theorem proj_base (b : Bool) :
    roundedBoundaryTorusProjection (selfCuff b 1) = torusBase :=
  Subtype.ext (by cases b <;> first | exact selfCuff_vertical_torus 1 |
    exact selfCuff_horizontal_torus 1)

private def projectedBridge : Path torusBase torusBase :=
  (thetaBridge.map roundedBoundaryTorusProjection.continuous).cast
    (proj_base true).symm (proj_base false).symm

/-- Reading the band-sum spine in the marked punctured torus gives the
difference of the two free generators (X l.1621–1624). -/
theorem torusGroupEquiv_thetaBandLoop :
    torusGroupEquiv (pathClass ((thetaBandLoop.map roundedBoundaryTorusProjection.continuous).cast
      (proj_base true).symm (proj_base true).symm)) =
      FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ := by
  have hp : pathClass projectedBridge = 1 :=
    pathClass_eq (thetaBridge_projection_null _ fun _ => rfl)
  have hA : ((selfLoop true).map roundedBoundaryTorusProjection.continuous).cast
      (proj_base true).symm (proj_base true).symm = horizontalLoop :=
    Path.ext (funext fun t => Subtype.ext (selfCuff_horizontal_torus (Circle.expLoop t)))
  have hB : ((selfLoop false).map roundedBoundaryTorusProjection.continuous).cast
      (proj_base false).symm (proj_base false).symm = verticalLoop :=
    Path.ext (funext fun t => Subtype.ext (selfCuff_vertical_torus (Circle.expLoop t)))
  have he : ((thetaBandLoop.map roundedBoundaryTorusProjection.continuous).cast
      (proj_base true).symm (proj_base true).symm) =
      ((horizontalLoop.trans projectedBridge).trans verticalLoop.symm).trans
        projectedBridge.symm := by
    rw [← hA, ← hB, thetaBandLoop, Path.map_trans, Path.map_trans, Path.map_trans,
      ← Path.map_symm, ← Path.map_symm]
    rfl
  simp [he, hp]

/-- On every interior parallel level of #912 the same band core is
embedded, with endpoints on the two placed self circles (X l.1619–1624). -/
theorem placedThetaBridge_isEmbedding {h : ℝ} (hh : h < 0) :
    IsEmbedding (fun t : I =>
      (roundedCollaredGenusTwoEnd.boundaryParallelSurface hh).incl (thetaBridge t)) :=
  (roundedCollaredGenusTwoEnd.boundaryParallelSurface hh).embedding.comp thetaBridge_isEmbedding

namespace ThetaBand

/-- Place the annuli and attached rectangle at the chosen height inside
the product bar (X l.1619–1624). -/
def placed {h : ℝ} (hh : h < 0) : Set roundedCollaredGenusTwoEnd.carrier :=
  (roundedCollaredGenusTwoEnd.boundaryParallelSurface hh).incl '' pants

/-- The actual placement of the closed annuli and band is a homeomorphism
onto its image on the boundary-parallel surface (X l.1619–1624). -/
def placementHomeomorph {h : ℝ} (hh : h < 0) : pants ≃ₜ placed hh :=
  (roundedCollaredGenusTwoEnd.boundaryParallelSurface hh).embedding.homeomorphImage pants

end ThetaBand

end

end ExoticS4.KnotBar.ProductBar
