module

public import ExoticS4.Lib.Gl2.Blanchet.ClosedTheta
public import ExoticS4.Lib.Gl2.Blanchet.BindingOrder
public import ExoticS4.Lib.Gl2.Blanchet.RedDetachment

/-!
# Reconstructing the binding pairing from closed theta evaluations

Evaluate the four closed theta foams obtained by decorating either blue
disk with `1` or `x`, and contract this matrix with the trace-dual
coordinates of two arbitrary blue states. The resulting pairing is the
ordered binding contraction of BHPW (2.23), l.730–747. Its compatibility
with a regular-circle gluing is proved using the Frobenius pairing.
These are local tensor identities, not a proof of the embedded relation
(2.10) at l.514–520 or the exercise at l.774.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra
open scoped QuadraticAlgebra

variable (R : Type*) [CommRing R]

/-- The matrix of actual closed theta evaluations is the ordered binding
pairing in the blue circle basis (BHPW Example 2.12, l.749–761). -/
theorem theta_basis_pairing (i j : Fin 2) :
    (ClosedPrefoam.theta i.val j.val).eval R =
      seam R (RankTwo.basis R i) (RankTwo.basis R j) 1 := by
  fin_cases i <;> fin_cases j
  all_goals simp [seam_coordinates]

/-- Contract the matrix of closed theta evaluations with the trace-dual
coordinates of the two incident blue surface states. The first state is
on the positive side (BHPW (2.23), l.730–747). -/
def thetaContraction (a b : Blue R) : Coeff R :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    blueTrace R (a * blueDual R i) * blueTrace R (b * blueDual R j) *
      (ClosedPrefoam.theta i.val j.val).eval R

/-- The closed-theta matrix reconstructs the binding contraction for
arbitrary blue states (BHPW (2.23), l.730–747). -/
theorem thetaContraction_eq_seam (a b : Blue R) :
    thetaContraction R a b = seam R a b 1 := by
  simp only [thetaContraction, theta_basis_pairing]
  exact seam_stateCoefficients R a b 1

/-- Matrix contraction recovers every dotted closed theta foam, not just
the four basis entries (BHPW (2.23), l.730–761). -/
theorem thetaContraction_powers (p n : ℕ) :
    thetaContraction R (RankTwo.x R ^ p) (RankTwo.x R ^ n) =
      (ClosedPrefoam.theta p n).eval R :=
  (thetaContraction_eq_seam R _ _).trans (ClosedPrefoam.eval_theta R p n).symm

/-- Dot moving survives reconstruction from the actual closed evaluations,
including the equivariant correction (BHPW (2.8), l.499–501, 762–767). -/
theorem thetaContraction_dot (p n : ℕ) :
    thetaContraction R (RankTwo.x R ^ (p + 1)) (RankTwo.x R ^ n) +
      thetaContraction R (RankTwo.x R ^ p) (RankTwo.x R ^ (n + 1)) =
      MvPolynomial.X (0 : Fin 2) * thetaContraction R (RankTwo.x R ^ p) (RankTwo.x R ^ n) := by
  simpa only [thetaContraction_powers] using ClosedPrefoam.eval_theta_dot R p n

/-- Equal dot counts vanish before specialization, in the reconstructed
pairing as well as the original closed evaluation (BHPW l.730–747). -/
@[simp] theorem thetaContraction_self_power (p : ℕ) :
    thetaContraction R (RankTwo.x R ^ p) (RankTwo.x R ^ p) = 0 := by
  rw [thetaContraction_powers, ClosedPrefoam.eval_theta_self]

/-- Reconstruct the matrix after reversing the single binding order in
each actual closed theta foam (BHPW Figure 1, l.465–487). -/
def reversedThetaContraction (a b : Blue R) : Coeff R :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    blueTrace R (a * blueDual R i) * blueTrace R (b * blueDual R j) *
      ((ClosedPrefoam.theta i.val j.val).reverseBindings {()}).eval R

/-- The closed-prefoam binding reversal theorem fixes the sign of the
reconstructed pairing (BHPW Figure 1, l.465–487, (2.23), l.730–747). -/
theorem reversedThetaContraction_eq_neg (a b : Blue R) :
    reversedThetaContraction R a b = -thetaContraction R a b := by
  have h (p n : ℕ) :
      ((ClosedPrefoam.theta p n).reverseBindings {()}).eval R =
        -(ClosedPrefoam.theta p n).eval R :=
    ClosedPrefoam.eval_reverseBindings_singleton R (ClosedPrefoam.theta p n) ()
  simp only [reversedThetaContraction, h, mul_neg, Finset.sum_neg_distrib, thetaContraction]

/-- Sewing two reconstructed binding pairings along a regular blue
circle gives its ordinary Frobenius pairing. The incident states and
all their decorations are arbitrary (BHPW l.710–747; F l.1213–1219). -/
theorem thetaContraction_sew (a b : Blue R) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      thetaContraction R a (RankTwo.basis R i) *
        thetaContraction R (RankTwo.basis R j) b *
        bluePair R (blueDual R i) (blueDual R j)) = bluePair R a b := by
  simpa only [thetaContraction_eq_seam, one_mul] using seam_sew R a b 1 1

/-- Reversing one actual binding negates the result of regular-circle
sewing, with no hypothesis on the coefficient characteristic
(BHPW Figure 1, l.465–487, (2.23), l.730–747; F l.1213–1219). -/
theorem thetaContraction_sew_reversed (a b : Blue R) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      reversedThetaContraction R a (RankTwo.basis R i) *
        thetaContraction R (RankTwo.basis R j) b *
        bluePair R (blueDual R i) (blueDual R j)) = -bluePair R a b := by
  simp only [reversedThetaContraction_eq_neg, neg_mul, Finset.sum_neg_distrib,
    thetaContraction_sew]

end ExoticS4.Gl2.Blanchet
