module

public import ExoticS4.Lib.Gl2.Blanchet.SignedSaddleGluing
public import ExoticS4.Lib.Gl2.Blanchet.WebUniversalConstruction

/-!
# Signed saddle equations in universal web states

The two signed saddle differences belong to the evaluation radicals for
their common ordered web boundary (BHPW (2.10), l.514–523, and
Theorem 2.13, l.774). These are quotient-state equalities for the local
prefoams. Preservation under partial composition still requires the
comparison with complementary closing prefoams.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SignedSaddle

/-- Both local prefoams have the same ordered blue boundary sides
(BHPW Figure 1, l.478–487, and (2.10), l.514–523). -/
def compatibleFoam (s c : Bool) : (foam false c).CompatiblePrefoam :=
  ⟨foam s c, foam_blueCornersCompatible false s c⟩

variable (R : Type*) [CommRing R]

/-- Both signed saddle relations hold as equalities in the universal
state space of their common ordered web. The quotient uses all actual
compatible closures, including arbitrary binding intervals, genera,
dots and internal circular bindings (BHPW l.514–523, 728–747, 774). -/
theorem webState_signed (c : Bool) :
    (foam false c).webState R (compatibleFoam false c) =
      (if c then 1 else -1 : Coeff R) •
        (foam false c).webState R (compatibleFoam true c) :=
  ((foam false c).webState_eq_smul_iff R (compatibleFoam false c)
    (compatibleFoam true c) _).mpr (fun G => foam_eval_signed R c G.val G.property)

/-- Positive saddle relation in universal web states
(BHPW (2.10), l.514–523). -/
theorem webState_positive :
    (foam false true).webState R (compatibleFoam false true) =
      (foam false true).webState R (compatibleFoam true true) := by
  simpa using webState_signed R true

/-- Negative saddle relation in universal web states
(BHPW (2.10), l.514–523). -/
theorem webState_negative :
    (foam false false).webState R (compatibleFoam false false) =
      -(foam false false).webState R (compatibleFoam true false) := by
  simpa using webState_signed R false

/-- The explicit signed saddle difference vanishes against every
compatible closing prefoam and hence belongs to the actual evaluation
radical (BHPW l.514–523, 728–747, 774). -/
theorem signedDifference_mem_webRadical (c : Bool) :
    Finsupp.single (compatibleFoam false c) (1 : Coeff R) -
        (if c then 1 else -1 : Coeff R) • Finsupp.single (compatibleFoam true c) 1 ∈
      (foam false c).webRadical R := by
  rw [← Submodule.Quotient.mk_eq_zero]
  change ((foam false c).webRadical R).mkQ _ = 0
  rw [map_sub, map_smul]
  exact sub_eq_zero.mpr (webState_signed R c)

end ExoticS4.Gl2.Blanchet.SignedSaddle
