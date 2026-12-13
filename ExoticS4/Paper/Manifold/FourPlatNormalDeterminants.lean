import Mathlib.Basic.Sign.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Normal determinant factorizations for the four-plat

Use coordinate order `(x,y,h)` and place the ordered normal pair before the
oriented tangent in the ambient determinant (X, lines 947–961 and 1034–1039).
Given the displayed tangent vectors, these are algebraic identities for arbitrary
vectors. The functions give coordinates modulo the tangent line; they do not assert
orthogonal projection or identify a geometric tubular neighborhood.
-/

namespace ExoticS4.KnotBar.Satellite.FourPlat

/-- The ordered normal coordinates to the crossing-circle tangent `(0,1,0)` in
coordinates `(x,y,h)` (X, lines 947–961). -/
def crossingCircleNormal (u : Fin 3 → ℝ) : Fin 2 → ℝ := ![-u 0, u 2]

/-- The ordered normal coordinates to the surviving-strand tangent `(dx,dy,1)` in
coordinates `(x,y,h)` (X, lines 947–961 and 1034–1039). -/
def survivingStrandNormal (dx dy : ℝ) (u : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![u 0 - dx * u 2, u 1 - dy * u 2]

/-- Given two vectors and tangent coefficient `t`, the ambient determinant factors
through the crossing-circle normal coordinates (X, lines 947–961). -/
theorem crossingCircleNormal_det (u v : Fin 3 → ℝ) (t : ℝ) :
    (Matrix.of ![u, v, t • ![0, 1, 0]]).transpose.det =
      t * (Matrix.of ![crossingCircleNormal u, crossingCircleNormal v]).transpose.det := by
  simp [Matrix.det_fin_three, Matrix.det_fin_two, crossingCircleNormal, smul_eq_mul]
  ring

/-- Given tangent slopes, two vectors and tangent coefficient `t`, the ambient determinant
factors through the surviving-strand normal coordinates (X, lines 947–961 and 1034–1039). -/
theorem survivingStrandNormal_det (dx dy : ℝ) (u v : Fin 3 → ℝ) (t : ℝ) :
    (Matrix.of ![u, v, t • ![dx, dy, 1]]).transpose.det =
      t * (Matrix.of ![survivingStrandNormal dx dy u,
        survivingStrandNormal dx dy v]).transpose.det := by
  simp [Matrix.det_fin_three, Matrix.det_fin_two, survivingStrandNormal, smul_eq_mul]
  ring

/-- Given positive crossing-circle tangent coefficient `t`, the normal-coordinate
determinant has the same sign as the ambient determinant
(X, lines 947–961). -/
theorem crossingCircleNormal_det_sign (u v : Fin 3 → ℝ) {t : ℝ} (ht : 0 < t) :
    SignType.sign (Matrix.of ![u, v, t • ![0, 1, 0]]).transpose.det =
      SignType.sign
        (Matrix.of ![crossingCircleNormal u, crossingCircleNormal v]).transpose.det := by
  rw [crossingCircleNormal_det, sign_mul, sign_pos ht, one_mul]

/-- Given positive surviving-strand tangent coefficient `t`, the normal-coordinate
determinant has the same sign as the ambient determinant
(X, lines 947–961 and 1034–1039). -/
theorem survivingStrandNormal_det_sign (dx dy : ℝ) (u v : Fin 3 → ℝ) {t : ℝ} (ht : 0 < t) :
    SignType.sign (Matrix.of ![u, v, t • ![dx, dy, 1]]).transpose.det =
      SignType.sign (Matrix.of ![survivingStrandNormal dx dy u,
        survivingStrandNormal dx dy v]).transpose.det := by
  rw [survivingStrandNormal_det, sign_mul, sign_pos ht, one_mul]

end ExoticS4.KnotBar.Satellite.FourPlat
