module

/-
Unconditional proof of the bundle relations (2.4)–(2.5) in the corner-filled manifold OSpace.
-/
public import ExoticS4.Paper.Manifold.ArtinNodeWord
public import ExoticS4.Paper.Manifold.NodeCircle
public import ExoticS4.Paper.Manifold.BundleRelations
public import ExoticS4.Topology.Pi1.Presentation

/-!
# Unconditional bundle relations `Pi1.BundleRel` in `OSpace`

Paper X l.732–745, equations (2.4)–(2.5). Assembling:
* the first planar Artin comparison `σ₁(q) ≃ p` (`ArtinComparison.lean`),
* the second planar Artin comparison `σ₁(p) ≃ p q p⁻¹` (`ArtinBraidP.lean`),
* the stationary-fiber commutators `[b, y] = 1` and `[x₅, p] = 1` and inner commutator
  `[x₇, y] = 1` (`ArtinLoops.lean`),
* the node enclosing-word comparison `x₇ ≃ x₅ (q y)` (`ArtinNodeWord.lean`), and
* the global corner relation `x₇ ≃ (q · q)⁻¹` (`NodeCircle.lean`),

all seven path-homotopy inputs of `bundleRel_of_homotopies` hold unconditionally on the explicit
marked loops of `OSpace`. Hence `Pi1.BundleRel` holds unconditionally in `PathGroup OSpace oBase`
(and on reversed loops in Mathlib's `FundamentalGroup OSpace oBase`), inducing a canonical
homomorphism `BundleGroup →* PathGroup OSpace oBase`.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace ExoticS4.KnotBar

/-- The marked basepoint `bundleInclusion bundleBase` of `OSpace` (paper X l.734). -/
noncomputable abbrev oBase : OSpace := bundleInclusion bundleBase

/-- The marked meridian `p` in `OSpace` (paper X l.733–739). -/
noncomputable def oLoopP : Path oBase oBase := bundleP.map bundleInclusion.continuous

/-- The marked meridian `q` in `OSpace` (paper X l.733–743). -/
noncomputable def oLoopQ : Path oBase oBase := bundleQ.map bundleInclusion.continuous

/-- The marked meridian `y` in `OSpace` (paper X l.733–743). -/
noncomputable def oLoopY : Path oBase oBase := bundleY.map bundleInclusion.continuous

/-- The marked base loop `b = x₄` in `OSpace` (paper X l.733–739). -/
noncomputable def oLoopB : Path oBase oBase := loopB.map bundleInclusion.continuous

/-- The marked base loop `x₅` in `OSpace` (paper X l.740–743). -/
noncomputable def oLoopX5 : Path oBase oBase := loopC.map bundleInclusion.continuous

/-- The marked regular fiber `x₇` at the C-end node in `OSpace` (paper X l.740–743). -/
noncomputable def oLoopX7 : Path oBase oBase := loopX7.map bundleInclusion.continuous

/-- Path-homotopy form `(x₇ · q²) ≃ refl` of the global corner relation in `OSpace`. -/
theorem oLoopX7_trans_oLoopQ_sq_nullhomotopic :
    (oLoopX7.trans (oLoopQ.trans oLoopQ)).Homotopic (Path.refl oBase) :=
  (loopX7_homotopic_bundleQ_invSquare_inO.hcomp
    (Path.Homotopic.refl (oLoopQ.trans oLoopQ))).trans
    (Path.Homotopic.symm_trans (oLoopQ.trans oLoopQ))

/-- The stationary commutator `b · y ≃ y · b` in `OSpace`. -/
theorem oLoopB_comm_oLoopY : (oLoopB.trans oLoopY).Homotopic (oLoopY.trans oLoopB) := by
  simpa only [oLoopB, oLoopY, Path.map_trans] using bundleY_comm_loopB.symm.map bundleInclusion

/-- The stationary commutator `x₅ · p ≃ p · x₅` in `OSpace`. -/
theorem oLoopX5_comm_oLoopP : (oLoopX5.trans oLoopP).Homotopic (oLoopP.trans oLoopX5) := by
  simpa only [oLoopX5, oLoopP, Path.map_trans] using bundleP_comm_loopC.symm.map bundleInclusion

/-- **Unconditional `Pi1.BundleRel` in `OSpace`** (paper X l.738–743, equations (2.4)–(2.5)),
in the paper's path-order multiplication on `PathGroup OSpace oBase`. -/
theorem ospace_bundleRel :
    Pi1.BundleRel (pathClass oLoopP) (pathClass oLoopQ) (pathClass oLoopY)
      (pathClass oLoopB) (pathClass oLoopX5) :=
  bundleRel_of_homotopies oLoopP oLoopQ oLoopY oLoopB oLoopX5 oLoopX7
    bundleQ_trans_loopB_homotopic_inO
    bundleP_trans_loopB_homotopic_inO
    oLoopB_comm_oLoopY
    loopX7_homotopic_loopC_QY_inO
    oLoopX7_trans_oLoopQ_sq_nullhomotopic
    loopX7_comm_bundleY_inO
    oLoopX5_comm_oLoopP

/-- **Unconditional `Pi1.BundleRel` in Mathlib's `FundamentalGroup OSpace oBase`**,
evaluated on the reversed marked loops (paper X l.736–743). -/
theorem ospace_bundleRel_fundamentalGroup :
    Pi1.BundleRel
      (FundamentalGroup.fromPath (.mk oLoopP.symm))
      (FundamentalGroup.fromPath (.mk oLoopQ.symm))
      (FundamentalGroup.fromPath (.mk oLoopY.symm))
      (FundamentalGroup.fromPath (.mk oLoopB.symm))
      (FundamentalGroup.fromPath (.mk oLoopX5.symm)) :=
  bundleRel_inverses oLoopP oLoopQ oLoopY oLoopB oLoopX5 ospace_bundleRel

/-- The canonical group homomorphism from the presented `Pi1.BundleGroup` to
`PathGroup OSpace oBase` induced by `ospace_bundleRel` (paper X l.738–745). -/
noncomputable def ospaceBundleHom : Pi1.BundleGroup →* PathGroup OSpace oBase :=
  ospace_bundleRel.lift

end ExoticS4.KnotBar
