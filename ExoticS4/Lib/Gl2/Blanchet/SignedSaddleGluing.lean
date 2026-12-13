module

public import ExoticS4.Lib.Gl2.Blanchet.SignedSaddleEquations
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Preservation of the signed saddle equations in closed gluing

Extend the actual whole-boundary evaluation linearly in the arbitrary
exterior prefoam. Both local saddle differences evaluate to zero in
every such gluing, as required in the closed-evaluation exercise of
BHPW Theorem 2.13, l.774. Descent of partial-boundary composition and
comparison with embedded representatives are separate requirements.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SignedSaddle

/-- Arbitrary exterior prefoams whose ordered blue boundary agrees with
the indicated local saddle diagrams (BHPW l.478–487, 514–523, 774). -/
abbrev ClosingPrefoam (c : Bool) := {G : WebPrefoam web // (foam false c).BlueCornersCompatible G}

/-- Actual closed gluing, extended to finite linear combinations of
arbitrary exterior prefoams (BHPW (2.23), l.728–747, and l.774). -/
def closingEvaluation (R : Type*) [CommRing R] (s c : Bool) :
    (ClosingPrefoam c →₀ Coeff R) →ₗ[Coeff R] Coeff R :=
  Finsupp.lift _ _ _ fun G =>
    ((foam s c).closedWebComposite G.val
      (fun v j => (foam_blueCornersCompatible s false c v j).trans (G.property v j))).eval R

/-- Gluing either signed saddle equation to an arbitrary linear exterior
preserves the equation. The gluing is the actual constructed closed
prefoam, rather than an assumed functional (BHPW l.514–523, 774). -/
theorem closingEvaluation_signed (R : Type*) [CommRing R] (c : Bool) :
    closingEvaluation R false c = (if c then 1 else -1 : Coeff R) • closingEvaluation R true c := by
  classical
  refine Finsupp.lhom_ext (fun G a => ?_)
  simp only [LinearMap.smul_apply, closingEvaluation, Finsupp.lift_apply,
    Finsupp.sum_single_index, zero_mul, smul_eq_mul]
  rw [foam_eval_signed R c G.val G.property]
  ring

end ExoticS4.Gl2.Blanchet.SignedSaddle
