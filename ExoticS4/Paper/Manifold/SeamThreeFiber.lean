module

public import ExoticS4.Paper.Manifold.AEndExteriorMarking
public import ExoticS4.Paper.Manifold.BarFundamentalGroup
public import ExoticS4.Paper.Manifold.SeamThreeTaper

/-!
# The regular fiber of the tapered seam-3 collar

Rotation of the collar circle fixes the A-end orbit coordinate and rotates
the normal disc. Its positive loop therefore gives row 3 of Table 1
(X l.496–504, 586–595).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

open BarPantsCollar

private theorem collar_mem_chart (p : Domain) : seamThreeBarCollar p ∈ aEndChart.source :=
  ((mem_seamThreeBarCollar_target _).mp
    (seamThreeBarCollar.map_source (seamThreeBarCollar_source ▸ mem_univ p))).1

private def modelPoint (p : Domain) : aEndModelRegion :=
  ⟨aEndChart (seamThreeBarCollar p), by
    have hm := aEndChart.map_source (collar_mem_chart p)
    rw [aEndChart_target] at hm
    exact hm⟩

private theorem modelPoint_core (p : Domain) : aEndModelInCore (modelPoint p) = seamThreeBarCollar p :=
  aEndChart.left_inv (collar_mem_chart p)

private theorem modelPoint_rotate (u : Circle) (p : Domain) :
    modelPoint (u * p.1, p.2) = aEndOrbitMove u (modelPoint p) := by
  let q := modelPoint p
  have hI := congrArg Prod.fst (aEndOrbitCoordinates_move u q)
  change ((aEndOrbitMove u q).val.1 ^ 2 * (aEndOrbitMove u q).val.2) = q.val.1 ^ 2 * q.val.2 at hI
  have hdisc : aEndDiscProductChart (aEndOrbitMove u q).val =
      ((u : ℂ) * (aEndDiscProductChart q.val).1, (aEndDiscProductChart q.val).2) := by
    refine Prod.ext ?_ hI
    change ((u : ℂ) * q.val.1) / (Real.sqrt ‖(aEndOrbitMove u q).val.1 ^ 2 * (aEndOrbitMove u q).val.2‖ : ℂ) =
      (u : ℂ) * (q.val.1 / (Real.sqrt ‖q.val.1 ^ 2 * q.val.2‖ : ℂ))
    rw [hI, mul_div_assoc]
  apply Subtype.ext
  apply aEndDiscProductChart.injOn (modelPoint _).property (aEndOrbitMove u q).property
  rw [hdisc]
  change aEndDiscProductChart (aEndChart (seamThreeBarCollar (u * p.1, p.2))) =
    ((u : ℂ) * (aEndDiscProductChart (aEndChart (seamThreeBarCollar p))).1,
      (aEndDiscProductChart (aEndChart (seamThreeBarCollar p))).2)
  rw [seamThreeBarCollar_coordinates, seamThreeBarCollar_coordinates]
  simp [mul_left_comm]

private theorem basedLoop_cast_orbit {x y : OSpace} (h : x = y) (α : Path oBase y) (δ : Path x x) :
    basedLoop α (δ.cast h.symm h.symm) = basedLoop (α.cast rfl h) δ := by
  subst y
  rfl

/-- Every positive circle fiber of the actual seam-3 collar represents Table 1 row 3
in integral homology of the core, for every basing path (X l.496–504, 586–595). -/
theorem seamThree_regularFiber_tableOne (p : Domain) (α : Path oBase (seamThreeBarCollar p)) :
    oLoopClass (basedLoop α ((circleFiberAt p).map isOpenEmbedding_seamThreeBarCollar.continuous)) =
      tableOneImage 3 := by
  let q := modelPoint p
  have h := modelPoint_core p
  let δ := (aEndRegularOrbit q).map aEndModelInCore.continuous
  have hloop : (circleFiberAt p).map isOpenEmbedding_seamThreeBarCollar.continuous =
      δ.cast h.symm h.symm := by
    ext t
    change seamThreeBarCollar (Circle.expLoop t * p.1, p.2) =
      aEndModelInCore (aEndOrbitMove (Circle.expLoop t) q)
    rw [← modelPoint_core, modelPoint_rotate]
  rw [hloop, basedLoop_cast_orbit h α δ]
  exact aEndRegularOrbit_tableOne q (α.cast rfl h)

end ExoticS4.KnotBar
