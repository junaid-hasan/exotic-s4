module

public import ExoticS4.Lib.Gl2.Blanchet.OpenPrefoam

/-!
# Red tube detachment in cut-surface coordinates

BHPW (2.9), l.504–523, detaches a red tube passing through a blue sheet.
Cutting at its circular binding leaves a blue disk and a blue annulus,
and a red annulus whose state is `-1`. We contract these states in the
ordered binding basis, rather than assign the detachment sign. The inner
blue disk being positive gives `+1`, and being negative gives `-1`, with
its decorations conjugated when the tube is removed.
This is a local cut-surface calculation, not an embedding or isotopy theorem.
The embedded relation (2.10), with binding intervals, remains separate.
The foam relations enter F l.1189–1190, 1213–1219; ETW Theorem 4.5,
l.1826–1835, and Remark 4.21, l.2399–2403, concern the further movie
functoriality invoked in F l.1272–1283.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra
open scoped QuadraticAlgebra TensorProduct

variable (R : Type*) [CommRing R]

/-- Contracting a blue disk with decoration `u` at one ordered binding
is a linear functional on the other blue boundary (BHPW (2.23),
l.728–740; F l.1213–1219). -/
def bindingWithDisk (innerPositive : Bool) (u : Blue R) :
    Blue R →ₗ[Coeff R] Coeff R :=
  if innerPositive then
    (blueTrace R).comp ((LinearMap.mulLeft (Coeff R) u).comp (conjugate R).toLinearMap)
  else
    (blueTrace R).comp (LinearMap.mulLeft (Coeff R) (conjugate R u))

/-- The functional is the actual ordered binding contraction, with the
disk in its indicated positive or negative position (BHPW (2.23),
l.728–740; F l.1213–1219). -/
theorem bindingWithDisk_apply (innerPositive : Bool) (u b : Blue R) :
    bindingWithDisk R innerPositive u b =
      if innerPositive then seam R u b 1 else seam R b u 1 := by
  cases innerPositive
  all_goals simp only [bindingWithDisk, Bool.false_eq_true, ite_false, ite_true,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgEquiv.toLinearMap_apply, seam, one_mul]
  exact congrArg (blueTrace R) (mul_comm (conjugate R u) b)

/-- Cut-surface contraction for a red annulus meeting a blue sheet in
one binding circle. The blue disk inside the tube is positive when
`innerPositive = true`. The inner blue disk carries `u`; the outer blue annulus carries `a`.
The red annulus contributes its actual coefficient `-1`
(BHPW (2.9), l.504–523, §2.5, l.710–740; F l.1213–1219). -/
def redTube (innerPositive : Bool) (u a : Blue R) : Blue R :=
  redStateCoefficient R 0 2 • ∑ i : Fin 2,
    (if innerPositive then seam R u (RankTwo.basis R i) 1
      else seam R (RankTwo.basis R i) u 1) • (blueDual R i * a)

/-- When the inner blue disk is positive, red tube detachment conjugates
its decoration and multiplies the outer blue state. This includes the
dot-moving convention (BHPW (2.8)–(2.9), l.500–523, proof of
Theorem 2.13, l.759–774; F l.1213–1219). -/
theorem redTube_positive (u a : Blue R) :
    redTube R true u a = conjugate R u * a := by
  apply (RankTwo.quadraticEquiv R).injective
  ext1
  all_goals simp [redTube, redStateCoefficient, pow_succ, Fin.sum_univ_two, seam_coordinates,
    blueDual_zero, blueDual_one, RankTwo.basis_zero, RankTwo.basis_one,
    conjugate, Algebra.smul_def, e_def, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul]
  all_goals ring

/-- Interchanging the positive and negative blue facets reverses the tube
contraction, with decorations retained (BHPW Figure 1, l.478–487,
(2.9), l.504–523; F l.1213–1219). -/
theorem redTube_reverse (u a : Blue R) :
    redTube R false u a = -redTube R true u a := by
  simp only [redTube, Bool.false_eq_true, ite_false, ite_true]
  simp_rw [seam_swap R u]
  simp only [neg_smul, Finset.sum_neg_distrib, smul_neg]

/-- When the inner disk is negative, detachment has the opposite sign
with the same conjugated decoration (BHPW (2.9), l.504–523;
F l.1213–1219). -/
theorem redTube_negative (u a : Blue R) :
    redTube R false u a = -(conjugate R u * a) :=
  (redTube_reverse R u a).trans (congrArg Neg.neg (redTube_positive R u a))

/-- The positive-inner-disk form of the undecorated red detachment
(BHPW (2.9), l.504–523; F l.1213–1219). -/
@[simp] theorem redTube_positive_one (a : Blue R) : redTube R true 1 a = a := by
  simp [redTube_positive]

/-- The negative-inner-disk form of the undecorated red detachment
(BHPW (2.9), l.504–523; F l.1213–1219). -/
@[simp] theorem redTube_negative_one (a : Blue R) : redTube R false 1 a = -a := by
  simp [redTube_negative]

/-- After detachment, a dot on the inner blue disk becomes the dual dot
on the remaining blue sheet (BHPW (2.8)–(2.9), l.500–523;
F l.1213–1219). -/
theorem redTube_positive_dot (a : Blue R) :
    redTube R true (RankTwo.x R) a = (e 0 - RankTwo.x R) * a := by
  rw [redTube_positive, conjugate_x]

/-- The positive red tube detachment has the same evaluation in every
linear closure test on its remaining blue boundary. Such tests are the
local form of the universal construction in ETW (2-7), l.610–623;
the relation is BHPW (2.9), l.504–523; F l.1213–1219. -/
theorem redTube_positive_test (L : Blue R →ₗ[Coeff R] Coeff R) (a : Blue R) :
    L (redTube R true 1 a) = L a :=
  congrArg L (redTube_positive_one R a)

/-- The opposite red tube has the negative evaluation in every linear
closure test. Linearity moves the derived minus sign outside the test
(BHPW (2.9), l.504–523; ETW (2-7), l.610–623; F l.1213–1219). -/
theorem redTube_negative_test (L : Blue R →ₗ[Coeff R] Coeff R) (a : Blue R) :
    L (redTube R false 1 a) = -L a := by
  simp

/-- Sewing the adjacent blue boundaries of two ordered binding
contractions gives the ordinary blue pairing. The boundary factors may
be arbitrary; neither specialization nor division is used
(BHPW (2.23), l.728–740; F l.1213–1219, 1272–1283). -/
theorem seam_sew (a b : Blue R) (c d : Coeff R) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      seam R a (RankTwo.basis R i) c * seam R (RankTwo.basis R j) b d *
        bluePair R (blueDual R i) (blueDual R j)) =
      c * d * bluePair R a b := by
  simp [Fin.sum_univ_two, seam_coordinates, bluePair, blueTrace,
    RankTwo.sphereTrace_apply, blueDual_zero, blueDual_one,
    RankTwo.basis_zero, RankTwo.basis_one, e_def, QuadraticAlgebra.im_mul]
  ring

/-- Reversing one of the two ordered bindings negates the sewn blue
pairing. This records the order-sensitive sign before any geometric
recut identification (BHPW Figure 1, l.478–487, (2.23), l.728–740;
F l.1213–1219, 1272–1283). -/
theorem seam_sew_reversed (a b : Blue R) (c d : Coeff R) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      seam R (RankTwo.basis R i) a c * seam R (RankTwo.basis R j) b d *
        bluePair R (blueDual R i) (blueDual R j)) =
      -(c * d * bluePair R a b) := by
  simp_rw [seam_swap R a]
  simp only [neg_mul, Finset.sum_neg_distrib, seam_sew]

/-- The tube formula contracts the actual Frobenius coproduct of the
outer blue annulus with the inner disk's binding functional, then
multiplies by the red annulus state. Thus its sign comes from the cut
surfaces of (2.23) (BHPW l.710–740, (2.9), l.504–523;
F l.1213–1219). -/
theorem redTube_eq_blueComul (innerPositive : Bool) (u a : Blue R) :
    redTube R innerPositive u a =
      redStateCoefficient R 0 2 •
        TensorProduct.lid (Coeff R) (Blue R)
          (TensorProduct.map (bindingWithDisk R innerPositive u) LinearMap.id
            (blueComul R a)) := by
  cases innerPositive
  all_goals simp [redTube, Fin.sum_univ_two, blueComul_apply, bindingWithDisk_apply]

end ExoticS4.Gl2.Blanchet
