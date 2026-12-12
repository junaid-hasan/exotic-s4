module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.RankTwo
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Blanchet evaluation at an ordered binding

The positive and negative blue facets at a binding have different roles. BHPW
(2.23), lines 702–747, contracts their states as `ε(a * conjugate b)`, multiplied
by the red state. We use TauCeti's equivariant circle algebra, with `h = e₁` and
`t = -e₂`, and its sphere normalization `ε(x) = 1`. These local contractions are
inputs to the red/blue foam evaluation used in F lines 1213–1219 and 1272–1283.

This module proves the contraction and dot-moving identities. It does not define
a category of embedded foams or identify the geometric movie comparisons.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra
open scoped QuadraticAlgebra

variable (R : Type*) [CommRing R]

/-- The full equivariant coefficient ring for the binding evaluation
(BHPW (2.23), l.702–747; F l.1213–1219). -/
abbrev Coeff := RankTwoCoefficients R

/-- The blue circle state space is TauCeti's rank-two circle algebra
(BHPW §2.5, l.702–714; F l.1213–1219). -/
abbrev Blue := RankTwo R

/-- Conjugation on the negative blue facet sends `x` to `e₁-x`
(BHPW (2.12), l.532–536, and §2.5, l.716–724; F l.1213–1219). -/
def conjugate : Blue R ≃ₐ[Coeff R] Blue R :=
  ((RankTwo.quadraticEquiv R).trans QuadraticAlgebra.starAlgEquiv).trans
    (RankTwo.quadraticEquiv R).symm

/-- The normalized blue sphere functional from BHPW §2.5, l.710–714.
This uses TauCeti's sphere functional, rather than the quadratic field trace. -/
def blueTrace : Blue R →ₗ[Coeff R] Coeff R := RankTwo.sphereTrace R 1

/-- Contraction at one ordered binding. The arguments are the positive blue,
negative blue and red states, in that order (BHPW (2.23), l.730–747;
F l.1213–1219). The red circle algebra is the coefficient ring itself. -/
def seam (a b : Blue R) (c : Coeff R) : Coeff R :=
  c * blueTrace R (a * conjugate R b)

/-- The dot changes to its dual when crossing an ordered binding
(BHPW (2.8), l.499–501, and l.762–767; F l.1213–1219). -/
theorem conjugate_x : conjugate R (RankTwo.x R) = e 0 - RankTwo.x R := by
  apply (RankTwo.quadraticEquiv R).injective
  ext <;> simp [conjugate, e_def]

/-- Reversing the facet convention twice restores the state
(BHPW (2.12), l.532–536; F l.1213–1219). -/
@[simp] theorem conjugate_conjugate (a : Blue R) :
    conjugate R (conjugate R a) = a := by
  simp [conjugate]

/-- Conjugation reverses the blue counit, including before specialization
(BHPW §2.5, l.719–724; F l.1213–1219). -/
@[simp] theorem blueTrace_conjugate (a : Blue R) :
    blueTrace R (conjugate R a) = -blueTrace R a := by
  simp [blueTrace, conjugate, RankTwo.sphereTrace_apply]

/-- The binding contraction is the alternating determinant in the circle basis.
In particular the equivariant parameters cancel (BHPW (2.23), l.730–747;
F l.1213–1219). -/
theorem seam_coordinates (a b : Blue R) (c : Coeff R) :
    seam R a b c = c *
      ((RankTwo.quadraticEquiv R a).im * (RankTwo.quadraticEquiv R b).re -
        (RankTwo.quadraticEquiv R a).re * (RankTwo.quadraticEquiv R b).im) := by
  simp [seam, blueTrace, conjugate, RankTwo.sphereTrace_apply,
    QuadraticAlgebra.im_mul]
  ring

/-- The three elementary theta evaluations, including BHPW Example 2.12,
are the entries of this alternating matrix (l.749–761, 768–777;
F l.1213–1219). The negative dotted facet evaluates to `-1`. -/
theorem seam_basis :
    (fun i j : Fin 2 => seam R (RankTwo.basis R i) (RankTwo.basis R j) 1) =
      !![0, -1; 1, 0] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [seam_coordinates, RankTwo.basis_zero, RankTwo.basis_one]

/-- Interchanging positive and negative blue facets reverses the evaluation
(BHPW Figure 1, l.465–479, and (2.23); F l.1213–1219). -/
theorem seam_swap (a b : Blue R) (c : Coeff R) :
    seam R b a c = -seam R a b c := by
  simp only [seam_coordinates]; ring

/-- Dot-moving across a binding changes `x` into `e₁-x` on the other facet
(BHPW (2.8) and proof of Theorem 2.13, l.762–767; F l.1213–1219). -/
theorem seam_dot (a b : Blue R) (c : Coeff R) :
    seam R (RankTwo.x R * a) b c =
      seam R a ((e 0 - RankTwo.x R) * b) c := by
  simp only [seam, ← conjugate_x, map_mul, conjugate_conjugate]
  rw [mul_assoc, mul_left_comm a]

/-- The ordered binding has unit determinant without inverting two or any
polynomial in the equivariant parameters (BHPW (2.23), l.730–777;
F l.1213–1219). -/
theorem seam_basis_det :
    Matrix.det (fun i j : Fin 2 =>
      seam R (RankTwo.basis R i) (RankTwo.basis R j) 1) = 1 := by
  simp [seam_basis, Matrix.det_fin_two]

/-- The two dotted theta evaluations recover an arbitrary blue state. This
is the nondegeneracy needed when a detecting cup is glued in BHPW §4.2,
l.1150–1161; the local formula is (2.23). See F l.1213–1219, 1272–1276. -/
theorem seam_reconstruct (a : Blue R) :
    seam R a 1 1 • RankTwo.x R - seam R a (RankTwo.x R) 1 • (1 : Blue R) = a := by
  apply (RankTwo.quadraticEquiv R).injective
  ext <;> simp [seam_coordinates, Algebra.smul_def]

/-- Testing with the undotted and dotted negative cup determines the positive
blue state, over the integral equivariant coefficient ring
(BHPW §4.2, l.1150–1161; F l.1213–1219, 1272–1276). -/
theorem seam_ext {a b : Blue R}
    (h1 : seam R a 1 1 = seam R b 1 1)
    (hx : seam R a (RankTwo.x R) 1 = seam R b (RankTwo.x R) 1) : a = b :=
  (seam_reconstruct R a).symm.trans
    ((congrArg₂ (fun u v : Coeff R =>
      u • RankTwo.x R - v • (1 : Blue R)) h1 hx).trans (seam_reconstruct R b))

end ExoticS4.Gl2.Blanchet
