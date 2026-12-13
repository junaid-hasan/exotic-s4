import ExoticS4.Paper.Manifold.FourPlatComponents
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Oriented core tangents in four-plat coordinates

The height derivative on the left inner strand and the horizontal derivative
on the crossing circle specify the oriented core tangents used for the normal
meridians (X, lines 926–961 and 1034–1035). Given the explicit parametrizations
in `FourPlatComponents`, these are local derivative computations. Identification
of the resulting normal orientations with the compact peripheral marking is additional
geometry.
-/

namespace ExoticS4.KnotBar.Satellite.FourPlat

/-- Given a circle parameter `z`, the height derivative of the explicit surviving-strand
parametrization under positive circle rotation (X, lines 926–930). -/
theorem strandHeight_hasDerivAt_rotate (z : Circle) :
    HasDerivAt (fun θ : ℝ ↦ (strand (z * Circle.exp θ)).2)
      ((z : ℂ).re * (1 / 2 - 4 * (z : ℂ).im)) 0 := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  simpa only [← Circle.exp_add, strand, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] using
    HasDerivAt.comp_const_add t 0 (by simpa only [add_zero] using height_derivative t)

/-- Given `Re(z) < 0` and `Im(z) > 1/8`, positive parameter-circle rotation has
positive height derivative (X, lines 926–950 and 1034–1035). -/
theorem strandHeight_deriv_pos_of_left_inner {z : Circle}
    (hx : (z : ℂ).re < 0) (hy : 1 / 8 < (z : ℂ).im) :
    0 < deriv (fun θ : ℝ ↦ (strand (z * Circle.exp θ)).2) 0 := by
  rw [(strandHeight_hasDerivAt_rotate z).deriv]
  exact mul_pos_of_neg_of_neg hx (by linarith)

/-- At the unit parameter, the explicitly parametrized crossing core has tangent
`(0, 1, 0)` in real, imaginary and height coordinates (X, lines 947–955). -/
theorem crossingCore_tangent_one :
    HasDerivAt (fun θ : ℝ ↦ (crossing (Circle.exp θ)).1.re) 0 0 ∧
      HasDerivAt (fun θ : ℝ ↦ (crossing (Circle.exp θ)).1.im) 1 0 ∧
      HasDerivAt (fun θ : ℝ ↦ (crossing (Circle.exp θ)).2) 0 0 := by
  refine ⟨?_, ?_, hasDerivAt_const _ _⟩
  · simpa [crossing, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] using
      (Real.hasDerivAt_cos 0).sub_const 1
  · simpa [crossing, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] using Real.hasDerivAt_sin 0

end ExoticS4.KnotBar.Satellite.FourPlat
