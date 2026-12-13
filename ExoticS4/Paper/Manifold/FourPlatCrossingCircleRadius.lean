import ExoticS4.Paper.Manifold.FourPlatCrossingCircleWord

/-!
# The squared radius of the native crossing circle

The circle is parametrized about `-1`. Its distance from `0` determines when the
circle passes through the two boundaries of the annulus used to untwist a crossing.
-/

open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

theorem normSq_crossingCirclePoint (z : Circle) :
    Complex.normSq (crossingCirclePoint z) = 313 / 144 + (13 / 6) * (z : ℂ).im := by
  have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 :=
    Circle.normSq_coe z
  rw [Complex.normSq_apply]
  unfold crossingCirclePoint
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, Complex.one_re, Complex.one_im, mul_zero, zero_mul, mul_one,
    sub_zero, zero_sub, add_zero, zero_add, neg_zero]
  linear_combination (169 / 144 : ℝ) * hz

theorem normSq_crossingCircleSlice (h : Height) (t : I) :
    Complex.normSq (crossingCircleSlice h t).val =
      313 / 144 + (13 / 6) * Real.sin (2 * Real.pi * (t : ℝ)) := by
  change Complex.normSq (crossingCirclePoint (Circle.expLoop t)) = _
  rw [normSq_crossingCirclePoint, Circle.expLoop_apply, Circle.coe_exp]
  congr 1
  congr 1
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_ofReal_mul_I_im (2 * Real.pi * (t : ℝ))

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
