module

public import ExoticS4.Lib.Gl2.Blanchet.ClosedPrefoam

/-!
# Sewing the cut facet surfaces

The blue and red Frobenius algebras in BHPW §2.5, l.702–740, determine
sewing along regular boundary circles. The blue pairing is the sphere trace
of a product; the red pairing is minus multiplication. These are different
from the ordered binding contraction. We prove separating and nonseparating
sewing with arbitrary remaining boundary factors, over the full equivariant
coefficient ring. This supplies cut-surface calculations for the foam
relations used in F l.1213–1219 and the movie functor at l.1272–1283.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra
open scoped QuadraticAlgebra

variable (R : Type*) [CommRing R]

/-- The blue circle pairing for sewing regular facet boundaries, rather than
bindings (BHPW §2.5, l.702–740; F l.1213–1219). -/
def bluePair (a b : Blue R) : Coeff R := blueTrace R (a * b)

/-- The red circle pairing has counit `-1` (BHPW §2.5, l.710–714;
F l.1213–1219). -/
def redPair (a b : Coeff R) : Coeff R := -(a * b)

/-- Sewing the last boundaries of two blue surfaces multiplies their
remaining decorations. The two sums are the coefficient contraction in the
circle basis (BHPW §2.5, l.702–740; F l.1213–1219). -/
theorem blue_sew (a b : Blue R) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      blueTrace R (a * blueDual R i) * blueTrace R (b * blueDual R j) *
        bluePair R (RankTwo.basis R i) (RankTwo.basis R j)) =
      blueTrace R (a * b) := by
  simp [Fin.sum_univ_two, bluePair, blueTrace, RankTwo.sphereTrace_apply,
    blueDual_zero, blueDual_one, RankTwo.basis_zero, RankTwo.basis_one,
    e_def, QuadraticAlgebra.im_mul]
  ring

/-- Sewing two boundaries of the same blue surface adds one handle. This
is the nonseparating case, with arbitrary remaining decorations
(BHPW §2.5, l.702–740; F l.1213–1219). -/
theorem blue_self_sew (a : Blue R) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      blueTrace R (a * blueDual R i * blueDual R j) *
        bluePair R (RankTwo.basis R i) (RankTwo.basis R j)) =
      blueTrace R (a * blueHandle R) := by
  simp [Fin.sum_univ_two, bluePair, blueTrace, RankTwo.sphereTrace_apply,
    blueDual_zero, blueDual_one, RankTwo.basis_zero, RankTwo.basis_one,
    blueHandle, map_ofNat, e_def, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul]
  ring

/-- A blue connected surface with one distinguished sewing circle. The
argument records all other boundary factors and dots (BHPW §2.5,
l.702–740; F l.1213–1219). -/
def blueSewingCoefficient (g : ℕ) (a : Blue R) (i : Fin 2) : Coeff R :=
  blueTrace R (blueHandle R ^ g * a * blueDual R i)

/-- Separating blue sewing adds the genera and multiplies the remaining
boundary decorations (BHPW §2.5, l.702–740; F l.1213–1219). -/
theorem blue_sew_genus (g h : ℕ) (a b : Blue R) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      blueSewingCoefficient R g a i * blueSewingCoefficient R h b j *
        bluePair R (RankTwo.basis R i) (RankTwo.basis R j)) =
      blueTrace R (blueHandle R ^ (g + h) * (a * b)) := by
  exact (blue_sew R (blueHandle R ^ g * a) (blueHandle R ^ h * b)).trans
    (congrArg (blueTrace R) (by rw [pow_add]; ring))

/-- Nonseparating blue sewing raises genus by one with all remaining
boundary decorations unchanged (BHPW §2.5, l.702–740; F l.1213–1219). -/
theorem blue_self_sew_genus (g : ℕ) (a : Blue R) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      blueTrace R (blueHandle R ^ g * a * blueDual R i * blueDual R j) *
        bluePair R (RankTwo.basis R i) (RankTwo.basis R j)) =
      blueTrace R (blueHandle R ^ (g + 1) * a) := by
  simpa only [pow_succ, mul_assoc, mul_comm a (blueHandle R)] using
    blue_self_sew R (blueHandle R ^ g * a)

/-- Separating red sewing adds genera, removes two boundaries, and uses
the negative red pairing (BHPW §2.5, l.710–714; F l.1213–1219). -/
theorem red_sew_genus (g h b c : ℕ) :
    redPair R (redStateCoefficient R g (b + 1))
      (redStateCoefficient R h (c + 1)) =
      redStateCoefficient R (g + h) (b + c) := by
  simp [redPair, redStateCoefficient, pow_add, mul_assoc]
  ring

/-- Nonseparating red sewing raises genus by one. The negative pairing
is essential for this identity (BHPW §2.5, l.710–714; F l.1213–1219). -/
theorem red_self_sew_genus (g b : ℕ) :
    -redStateCoefficient R g (b + 2) = redStateCoefficient R (g + 1) b := by
  simp [redStateCoefficient, pow_add]

/-- Isolating one boundary in the connected surface coefficient gives the
trace against its dual basis vector. The other boundaries remain explicit
(BHPW §2.5, l.702–740; F l.1213–1219). -/
theorem blueStateCoefficient_option {B : Type} [Fintype B]
    (g d : ℕ) (i : Fin 2) (k : B → Fin 2) :
    blueStateCoefficient R g d (fun b : Option B => b.elim i k) =
      blueSewingCoefficient R g
        (RankTwo.x R ^ d * ∏ b, blueDual R (k b)) i := by
  simp only [blueStateCoefficient, blueSewingCoefficient, Fintype.prod_option,
    Option.elim_none, Option.elim_some]
  congr 1
  ring

end ExoticS4.Gl2.Blanchet
