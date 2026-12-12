module

public import ExoticS4.Lib.Gl2.Blanchet.SeamEvaluation

/-!
# The circle membrane and its Morse identities

Contract a red disk at an ordered binding, using the incoming blue state on the
negative facet and a detecting cup on the positive facet. The perfect blue trace
recovers the outgoing state. We prove that the resulting operator is conjugation.
This evaluates the local red membrane of BHPW Example 4.4 (l.1172–1192) by its
binding contraction (2.23), l.702–777, and the blue coevaluation. It supplies local
algebra for F l.1213–1219 and 1272–1283; it does not construct the comparison foams
for general completed webs or their framed movie identifications.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra
open scoped QuadraticAlgebra TensorProduct

variable (R : Type*) [CommRing R]

/-- The red-disk contraction reconstructed in the blue trace-dual basis
`(x-e₁,1)`. The positive test is the first argument of `seam`, and the
incoming negative state is the second (BHPW (2.23), l.730–777, and
Example 4.4, l.1172–1192; F l.1213–1219, 1272–1283). -/
def circleMembrane (a : Blue R) : Blue R :=
  seam R 1 a 1 • (RankTwo.x R - e 0) +
    seam R (RankTwo.x R) a 1 • (1 : Blue R)

/-- The red-disk contraction is exactly the conjugation `x ↦ e₁-x`.
This fixes its scalar by the undotted cup, rather than assigning a free sign
(BHPW Example 4.4, l.1172–1192; F l.1213–1219, 1272–1283). -/
theorem circleMembrane_eq_conjugate (a : Blue R) :
    circleMembrane R a = conjugate R a := by
  apply (RankTwo.quadraticEquiv R).injective
  ext1 <;> simp [circleMembrane, conjugate, seam_coordinates, e_def, Algebra.smul_def]
  ring

/-- The defining formula is precisely contraction with TauCeti's blue
coevaluation in its basis and trace-dual basis (BHPW (2.23), l.730–747;
F l.1213–1219). -/
theorem circleMembrane_traceDualBasis (a : Blue R) :
    circleMembrane R a = ∑ i : Fin 2,
      seam R (RankTwo.basis R i) a 1 •
        LinearMap.traceDualBasis (R := RankTwoCoefficients R) (A := RankTwo R)
          (RankTwo.sphereTrace R 1) (RankTwo.basis R) i := by
  simp [circleMembrane, Fin.sum_univ_two]

/-- The evaluated membrane is its own inverse, before any specialization
(BHPW Example 4.4, l.1172–1192; F l.1213–1219, 1272–1283). -/
@[simp] theorem circleMembrane_involutive (a : Blue R) :
    circleMembrane R (circleMembrane R a) = a := by
  simp [circleMembrane_eq_conjugate]

/-- The membrane fixes the undotted cup, so its birth phase in these
coordinates is `+1` (BHPW Example 4.4, l.1172–1192;
F l.1213–1219, 1272–1283). -/
@[simp] theorem circleMembrane_one : circleMembrane R 1 = 1 := by
  simp [circleMembrane_eq_conjugate]

/-- The dotted cup changes to the dual dot; at `e₁=0` it is negated
(BHPW (2.12), l.532–536, Example 4.4; F l.1213–1219, 1272–1283). -/
theorem circleMembrane_x : circleMembrane R (RankTwo.x R) = e 0 - RankTwo.x R :=
  (circleMembrane_eq_conjugate R _).trans (conjugate_x R)

/-- The undotted cap acquires phase `-1` for this membrane, consistent with
the once-dotted sphere (BHPW §2.5, l.719–724, Example 4.4;
F l.1213–1219, 1272–1283). -/
theorem circleMembrane_cap (a : Blue R) :
    blueTrace R (circleMembrane R a) = -blueTrace R a := by
  simp [circleMembrane_eq_conjugate]

/-- Reversing all three circle conventions preserves the merging saddle
(BHPW §2.5, l.716–724; F l.1213–1219, 1272–1283). -/
theorem circleMembrane_merge (a b : Blue R) :
    circleMembrane R (a * b) = circleMembrane R a * circleMembrane R b := by
  simp [circleMembrane_eq_conjugate]

/-- The blue splitting saddle is the coproduct reconstructed from TauCeti's
perfect sphere trace (BHPW §2.5, l.710–714; F l.1213–1219, 1272–1283). -/
def blueComul (a : Blue R) : Blue R ⊗[Coeff R] Blue R :=
  (RankTwo.sphereTrace R 1).frobeniusCoalgebra.comul a

/-- The explicit blue coproduct retains the full equivariant correction
(BHPW §2.5, l.710–714; F l.1213–1219, 1272–1283). -/
theorem blueComul_apply (a : Blue R) :
    blueComul R a = (1 : Blue R) ⊗ₜ[Coeff R] ((RankTwo.x R - e 0) * a) +
      RankTwo.x R ⊗ₜ[Coeff R] a := by
  simpa [blueComul] using RankTwo.comul_apply R 1 a

/-- Reversing all three circle conventions negates the splitting saddle.
This is the coproduct sign in BHPW §2.5, l.719–724, derived from TauCeti's
Frobenius coproduct (F l.1213–1219, 1272–1283). -/
theorem conjugate_blueComul (a : Blue R) :
    TensorProduct.map (conjugate R).toLinearMap (conjugate R).toLinearMap
      (blueComul R a) = -blueComul R (conjugate R a) := by
  simp only [blueComul_apply, map_add, TensorProduct.map_tmul,
    AlgEquiv.toLinearMap_apply, map_one, map_mul, map_sub, conjugate_x]
  simp only [e_def, AlgEquiv.commutes, sub_sub_cancel_left,
    TensorProduct.sub_tmul, sub_mul, TensorProduct.tmul_sub]
  rw [neg_mul (RankTwo.x R) (conjugate R a), TensorProduct.tmul_neg]
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  abel

/-- Gluing any positive blue test to the membrane gives exactly the
ordered binding contraction (BHPW (2.23), l.730–747, §4.2, l.1150–1161;
F l.1213–1219, 1272–1283). -/
theorem circleMembrane_trace (a b : Blue R) :
    blueTrace R (b * circleMembrane R a) = seam R b a 1 := by
  simp [seam, circleMembrane_eq_conjugate]

end ExoticS4.Gl2.Blanchet
