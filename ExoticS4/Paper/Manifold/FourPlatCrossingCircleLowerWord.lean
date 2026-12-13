import ExoticS4.Paper.Manifold.FourPlatCrossingCircleSubdivision
import ExoticS4.Paper.Manifold.FourPlatCrossingInnerCircuit

/-!
# The physical crossing circle in the lower half

The two inserted pairs of inner annulus circuits vanish in the lower round half,
so the physical crossing circle has the same stable-letter word as its unrotated
comparison. See X, lines 947–955 and 1034–1039.
-/

open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private theorem map_cast_path {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x y x' y' : X} (p : Path x y) (f : C(X, Y)) (hx : x' = x) (hy : y' = y) :
    (p.cast hx hy).map f.continuous =
      (p.map f.continuous).cast (congrArg f hx) (congrArg f hy) := by
  subst x' y'
  rfl

private theorem comparison_homotopic_lower {h : Height} (hh : cutoff ≤ directed false h.val)
    (s : CrossingCircleSubdivision h) :
    (s.comparison.map (roundSliceLevel false h hh).continuous).Homotopic
      (roundCrossingCircle false h hh) := by
  let γ := crossingCircleSlice h
  let f := roundSliceLevel false h hh
  let a := γ.subpath 0 s.t₁
  let b := γ.subpath s.t₁ s.t₂
  let c := γ.subpath s.t₂ s.t₃
  let d := γ.subpath s.t₃ s.t₄
  let e := γ.subpath s.t₄ 1
  let qi := innerCircuitAt h (γ s.t₂) s.second_eq
  let qo := innerCircuitAt h (γ s.t₃) s.third_eq
  let plain := a.trans (b.trans (c.trans (d.trans e)))
  let twisted := a.trans ((b.trans (qi.symm.trans qi.symm)).trans
    (c.trans (((qo.trans qo).trans d).trans e)))
  have hi : Path.Homotopic.Quotient.mk (qi.map f.continuous).symm = .refl (f (γ s.t₂)) :=
    Path.Homotopic.Quotient.eq.mpr (innerCircuitAt_false_homotopic h hh _ _).symm₂
  have ho : Path.Homotopic.Quotient.mk (qo.map f.continuous) = .refl (f (γ s.t₃)) :=
    Path.Homotopic.Quotient.eq.mpr (innerCircuitAt_false_homotopic h hh _ _)
  have hsplit : plain.Homotopic (γ.subpath 0 1) := by
    apply Path.Homotopic.Quotient.eq.mp
    simp only [plain, a, b, c, d, e, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.mk_subpath_trans_mk_subpath]
  have hdelete : (twisted.map f.continuous).Homotopic (plain.map f.continuous) := by
    apply Path.Homotopic.Quotient.eq.mp
    simp only [twisted, plain, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      hi, ho, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  have hc := (hdelete.trans (hsplit.map f)).pathCast
    (congrArg f γ.source.symm) (congrArg f γ.target.symm)
  rw [← map_cast_path twisted f γ.source.symm γ.target.symm,
    ← map_cast_path (γ.subpath 0 1) f γ.source.symm γ.target.symm,
    Path.subpath_zero_one] at hc
  exact hc

/-- The basepoint of the native crossing circle agrees with its round-slice basepoint
under `heightHalfRound` (X, lines 947–955). -/
theorem nativeCrossingCircle_round_base (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    heightHalfRound b (nativeSliceInclusion b h hh (crossingCircleMap h 1)) =
      roundSliceLevel b h hh (crossingCircleMap h 1) := by
  rw [heightHalfRound_nativeSliceInclusion, slicePlanarAuto_crossingCircle_base]

/-- In the round coordinates, the inclusion of the native crossing circle is angular untwisting
(X, lines 947–955 and 1034–1039). -/
theorem nativeCrossingCircle_round (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    ((((crossingCircleSlice h).map (nativeSliceInclusion b h hh).continuous).map
      (heightHalfRound b).continuous).cast (nativeCrossingCircle_round_base b h hh).symm
        (nativeCrossingCircle_round_base b h hh).symm) =
      (crossingCircleUntwisted h).map (roundSliceLevel b h hh).continuous := by
  apply Path.ext
  funext t
  change heightHalfRound b (nativeSliceInclusion b h hh (crossingCircleSlice h t)) =
    roundSliceLevel b h hh (slicePlanarAuto h (crossingCircleSlice h t))
  exact heightHalfRound_nativeSliceInclusion b h hh _

/-- The basing of the physical crossing circle is taken in the positive transverse piece. -/
def physicalLowerCrossingCircleLoop (h : Height) (hh : cutoff ≤ directed false h.val)
    (l : Arrow (roundStar false).center (roundCrossingCircleBase false h hh)) :
    Loops (roundHalf false) (roundHalfMark false 2) :=
  let access := l.map (into (roundStar false).U)
  toLoop (access ▷ Path.Homotopic.Quotient.mk
    ((crossingCircleUntwisted h).map (roundSliceLevel false h hh).continuous) ▷ access.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Given a whisker `l` in the positive transverse open set, the physical crossing circle
in the lower round half has stable-letter word `g₀ * g₁⁻¹` (X, lines 947–955 and 1034–1039). -/
theorem physicalLowerCrossingCircleLoop_word (h : Height) (hh : cutoff ≤ directed false h.val)
    (l : Arrow (roundStar false).center (roundCrossingCircleBase false h hh)) :
    physicalLowerCrossingCircleLoop h hh l =
      (roundStar false).stableLetter () 0 * ((roundStar false).stableLetter () 1)⁻¹ := by
  obtain ⟨s⟩ := crossingCircleSubdivision_nonempty h
  have hcomp := (s.untwist_homotopic.map (roundSliceLevel false h hh)).trans
    (comparison_homotopic_lower hh s)
  have hEq := Path.Homotopic.Quotient.eq.mpr hcomp
  simp only [physicalLowerCrossingCircleLoop]
  rw [hEq]
  exact roundCrossingCircleLoop_words false h hh l

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
