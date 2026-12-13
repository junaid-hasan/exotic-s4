module

public import ExoticS4.Lib.Gl2.Blanchet.ClosedEvalCongr
public import ExoticS4.Lib.Gl2.Blanchet.BindingOrder
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# The universal construction for regular-circle boundaries

For a vertex-free web, whole-boundary gluing defines a symmetric bilinear
pairing on finite linear combinations of abstract prefoams. Its radical
consists of combinations whose evaluation vanishes against every closing
prefoam. The pairing descends to the quotient by this radical.

This is the universal construction applied to BHPW (2.23), l.730–747,
and the regular-circle gluings of l.597–627. It does not identify this
quotient with the embedded foam category of F l.1213–1219, or prove that
the pairing is contraction of the independently defined Frobenius states.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

variable (R : Type*) [CommRing R] (W : BicoloredWeb) [IsEmpty W.Vertex]

/-- Finite linear combinations of abstract prefoams with common regular-circle
boundary (BHPW l.458–487, 597–627). -/
abbrev CircleCombinations := WebPrefoam W →₀ Coeff R

/-- Extend the actual closed gluing evaluation linearly in both pieces
(BHPW (2.23), l.730–747; F l.1213–1219). -/
def circleClosurePairing :
    CircleCombinations R W →ₗ[Coeff R] CircleCombinations R W →ₗ[Coeff R] Coeff R :=
  Finsupp.lift _ _ _ fun F => Finsupp.lift _ _ _ fun G => (F.closedCircleComposite G).eval R

/-- On generators the pairing evaluates the constructed glued foam, including
its ordered binding sides, genera and dots (BHPW l.728–747). -/
@[simp] theorem circleClosurePairing_single (F G : WebPrefoam W) (a b : Coeff R) :
    circleClosurePairing R W (Finsupp.single F a) (Finsupp.single G b) =
      a * b * (F.closedCircleComposite G).eval R := by
  simp [circleClosurePairing, Finsupp.lift_apply, Finsupp.sum_single_index, mul_assoc]

/-- Symmetry of whole-boundary gluing makes the extended pairing symmetric
(BHPW l.597–627, 730–747). -/
theorem circleClosurePairing_symmetric :
    circleClosurePairing R W = (circleClosurePairing R W).flip := by
  refine Finsupp.lhom_ext fun F a => Finsupp.lhom_ext fun G b => ?_
  simp [LinearMap.flip_apply, closedCircleComposite_eval_swap R F G, mul_comm a b]

/-- Symmetry on arbitrary finite linear combinations (BHPW l.597–627, 730–747). -/
theorem circleClosurePairing_comm (x y : CircleCombinations R W) :
    circleClosurePairing R W x y = circleClosurePairing R W y x :=
  congrArg (fun B => B x y) (circleClosurePairing_symmetric R W)

/-- A linear combination is in the radical when its evaluation against
all closing prefoams vanishes (BHPW (2.23), l.730–747). -/
def circleRadical : Submodule (Coeff R) (CircleCombinations R W) :=
  LinearMap.ker (circleClosurePairing R W)

/-- The universal state space of the abstract regular-circle gluing
pairing. Equality means equality of evaluations in all its closures;
no presentation by embedded local relations is asserted
(BHPW l.730–747; F l.1213–1219). -/
abbrev CircleStateSpace := CircleCombinations R W ⧸ circleRadical R W

/-- The two evaluation radicals agree because whole-boundary gluing is
symmetric (BHPW l.597–627, 730–747). -/
theorem circleRadical_le_flip_ker :
    circleRadical R W ≤ LinearMap.ker (circleClosurePairing R W).flip := by
  rw [← circleClosurePairing_symmetric]
  exact le_rfl

/-- The gluing pairing on universal states is well-defined in both
arguments over every commutative base ring (BHPW l.597–627, 730–747). -/
def circleStatePairing :
    CircleStateSpace R W →ₗ[Coeff R] CircleStateSpace R W →ₗ[Coeff R] Coeff R :=
  (circleClosurePairing R W).liftQ₂ (circleRadical R W) (circleRadical R W)
    le_rfl (circleRadical_le_flip_ker R W)

/-- The universal evaluation of a piece is its class modulo the
vanishing of all closures (BHPW l.730–747; F l.1213–1219). -/
def circleState (F : WebPrefoam W) : CircleStateSpace R W :=
  (circleRadical R W).mkQ (Finsupp.single F 1)

/-- Closing the two pieces equals pairing their universal evaluations.
This uses the quotient pairing; identification with Frobenius tensor
contraction is a separate assertion (BHPW l.597–627, 730–747). -/
theorem closedCircleComposite_eval_pairing (F G : WebPrefoam W) :
    (F.closedCircleComposite G).eval R = circleStatePairing R W
      (circleState R W F) (circleState R W G) := by
  change _ = circleClosurePairing R W (Finsupp.single F 1) (Finsupp.single G 1)
  simp

/-- Pairing quotient classes reproduces the finite linear combination
of closed gluing evaluations (BHPW l.597–627, 730–747). -/
@[simp] theorem circleStatePairing_mk (x y : CircleCombinations R W) :
    circleStatePairing R W (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      circleClosurePairing R W x y := rfl

/-- A vanishing universal evaluation is equivalent to vanishing against
every generator of the opposite boundary state space (BHPW l.730–747). -/
theorem circleStateSpace_mk_eq_zero_iff (x : CircleCombinations R W) :
    (circleRadical R W).mkQ x = 0 ↔
      ∀ G : WebPrefoam W, circleClosurePairing R W x (Finsupp.single G 1) = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change circleClosurePairing R W x = 0 ↔ _
  rw [← (Finsupp.lift (Coeff R) (Coeff R) (WebPrefoam W)).symm.injective.eq_iff]
  exact funext_iff

/-- The quotient pairing detects every state. This proves separation,
not finite rank or the cup-basis theorem (BHPW l.730–747; F l.1213–1220). -/
theorem circleStatePairing_separating (x : CircleStateSpace R W)
    (h : ∀ y, circleStatePairing R W x y = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := (circleRadical R W).mkQ_surjective x
  exact (circleStateSpace_mk_eq_zero_iff R W x).mpr (fun G => h (circleState R W G))

/-- Two quotient states agree exactly when every closing generator gives
the same evaluation (BHPW l.597–627, 730–747). -/
theorem circleStateSpace_mk_eq_iff (x y : CircleCombinations R W) :
    (circleRadical R W).mkQ x = (circleRadical R W).mkQ y ↔
      ∀ G : WebPrefoam W, circleClosurePairing R W x (Finsupp.single G 1) =
        circleClosurePairing R W y (Finsupp.single G 1) := by
  rw [← sub_eq_zero, ← map_sub, circleStateSpace_mk_eq_zero_iff]
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero]

/-- Equality of universal evaluations is equality in every closed gluing
test (BHPW l.597–627, 730–747). -/
theorem circleState_eq_iff (F G : WebPrefoam W) :
    circleState R W F = circleState R W G ↔
      ∀ H : WebPrefoam W, (F.closedCircleComposite H).eval R =
        (G.closedCircleComposite H).eval R := by
  simpa only [circleState, circleClosurePairing_single, one_mul] using
    circleStateSpace_mk_eq_iff R W (Finsupp.single F 1) (Finsupp.single G 1)

/-- The descended pairing is symmetric (BHPW l.597–627, 730–747). -/
theorem circleStatePairing_comm (x y : CircleStateSpace R W) :
    circleStatePairing R W x y = circleStatePairing R W y x := by
  obtain ⟨x, rfl⟩ := (circleRadical R W).mkQ_surjective x
  obtain ⟨y, rfl⟩ := (circleRadical R W).mkQ_surjective y
  exact circleClosurePairing_comm R W x y

/-- A closed binding incident twice to the same blue component gives a
zero universal pairing. This applies in every characteristic, including
two (BHPW (2.23), l.730–747). -/
theorem circleStatePairing_eq_zero_of_same_blue_component (F G : WebPrefoam W)
    (s : (F.closedCircleComposite G).Binding)
    (h : (F.closedCircleComposite G).blue.boundary (s, 0) =
      (F.closedCircleComposite G).blue.boundary (s, 1)) :
    circleStatePairing R W (circleState R W F) (circleState R W G) = 0 :=
  (closedCircleComposite_eval_pairing R W F G).symm.trans
    (ClosedPrefoam.eval_eq_zero_of_same_blue_component R _ s h)

end ExoticS4.Gl2.Blanchet.WebPrefoam
