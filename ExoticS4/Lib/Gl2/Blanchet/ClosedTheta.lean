module

public import ExoticS4.Lib.Gl2.Blanchet.ClosedPrefoam
import Mathlib.Tactic.FinCases

/-!
# Closed theta foams

For three disks joined along a single circular binding, the full Blanchet
evaluation (BHPW (2.23), l.730–747) reduces to one ordered binding contraction.
This gives the signs of Example 2.12 and the dot relation (2.8) for arbitrarily
many dots on either blue disk (l.499–501, 749–777; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ClosedPrefoam

open TauCeti.CircleAlgebra

/-- The closed theta foam with `p` dots on the positive blue disk and `n`
dots on the negative blue disk (BHPW Example 2.12, l.749–761). -/
def theta (p n : ℕ) : ClosedPrefoam where
  Binding := Unit
  blue := { Component := Unit × Fin 2, genus := fun _ => 0, boundary := id }
  red := FacetSurface.connected _ 0
  dots b := if b.2 = 0 then p else n

private def thetaAssignments : ((Unit × Fin 2) → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun i := (i ((), 0), i ((), 1))
  invFun p b := if b.2 = 0 then p.1 else p.2
  left_inv i := by
    funext ⟨⟨⟩, j⟩
    fin_cases j <;> rfl
  right_inv p := rfl

variable (R : Type*) [CommRing R]

/-- The state sum of a closed theta foam is the contraction of the two
decorated disks (BHPW (2.23), l.730–747, and Example 2.12, l.749–761). -/
theorem eval_theta (p n : ℕ) :
    (theta p n).eval R = seam R (RankTwo.x R ^ p) (RankTwo.x R ^ n) 1 := by
  classical
  dsimp only [eval, theta, FacetSurface.redState, FacetSurface.blueState,
    FacetSurface.connected, redStateCoefficient, FacetSurface.boundaryCount, blueStateCoefficient]
  have reindex {A : Type} (inst : Fintype A) (e : A ≃ Fin 2 × Fin 2) (f : A → Coeff R) :
      ∑ a, f a = ∑ b, f (e.symm b) := (e.symm.sum_comp f).symm
  rw [reindex _ thetaAssignments, ← seam_stateCoefficients]
  simp [Fintype.sum_prod_type, Fintype.prod_prod_type, Fin.prod_univ_two, thetaAssignments]

/-- Moving a dot between the blue disks retains the equivariant correction
`e₁` (BHPW (2.8), l.499–501, and proof of Theorem 2.13, l.762–767). -/
theorem eval_theta_dot (p n : ℕ) :
    (theta (p + 1) n).eval R + (theta p (n + 1)).eval R =
      MvPolynomial.X (0 : Fin 2) * (theta p n).eval R := by
  simp only [eval_theta, pow_succ', seam_dot]
  simp only [seam, one_mul, sub_mul, map_sub, mul_sub, sub_add_cancel]
  simp only [e_def, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
    mul_smul_comm, smul_eq_mul]

/-- Equal dot counts give zero by alternation of the binding pairing
(BHPW (2.23), l.730–747). -/
@[simp] theorem eval_theta_self (p : ℕ) : (theta p p).eval R = 0 := by
  rw [eval_theta, seam_coordinates, one_mul, mul_comm, sub_self]

/-- The positive dotted blue disk contributes `+1`
(BHPW (2.23), l.730–747, Example 2.12, l.749–761). -/
@[simp] theorem eval_theta_positive : (theta 1 0).eval R = 1 := by
  simp [eval_theta, seam, blueTrace]

/-- The negative dotted blue disk contributes `-1`
(BHPW Example 2.12, l.749–761). -/
@[simp] theorem eval_theta_negative : (theta 0 1).eval R = -1 := by
  apply eq_neg_of_add_eq_zero_right
  simpa using eval_theta_dot R 0 0

end ExoticS4.Gl2.Blanchet.ClosedPrefoam
