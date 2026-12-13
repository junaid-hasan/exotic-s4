module

public import ExoticS4.Lib.Gl2.Blanchet.ParallelCircleSewing
public import ExoticS4.Lib.Gl2.Blanchet.OpenCircleGluing

/-!
# Frobenius sewing of disconnected facet surfaces

The red rank-one Frobenius theory is compatible with the actual finite
multigraph sewing construction, including disconnected surfaces, isolated
facets, parallel circles and empty sewing families. No connectedness or
parity hypothesis is imposed (BHPW l.710–714, 728–747; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace FacetSurface

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  (S : FacetSurface (B ⊕ E)) (T : FacetSurface (C ⊕ E))

open Classical in
/-- Every original facet contributes its genus once, including components
not incident to a sewing circle (BHPW l.728–747; F l.1213–1219). -/
theorem sum_originalGenus :
    ∑ K, S.originalGenus T K = ∑ a, S.genus a + ∑ b, T.genus b := by
  exact (Fintype.sum_fiberwise (S.sewnComponent T) (Sum.elim S.genus T.genus)).trans
    (Fintype.sum_sum_type _)

open Classical in
/-- The fibers of the actual component quotient partition all original
facets (BHPW l.728–747; F l.1213–1219). -/
theorem sum_originalComponentCount :
    ∑ K, S.originalComponentCount T K =
      Fintype.card S.Component + Fintype.card T.Component := by
  simpa only [originalComponentCount, Nat.card_eq_fintype_card, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_sum] using
    Fintype.sum_fiberwise (S.sewnComponent T) (fun _ => (1 : ℕ))

open Classical in
/-- Every selected sewing circle belongs to exactly one resulting facet,
with parallel circles counted separately (BHPW l.728–747; F l.1213–1219). -/
theorem sum_sewingCircleCount :
    ∑ K, S.sewingCircleCount T K = Fintype.card E := by
  simpa only [sewingCircleCount, Nat.card_eq_fintype_card, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] using
    Fintype.sum_fiberwise
      (fun e => S.sewnComponent T (.inl (S.boundary (.inr e)))) (fun _ => (1 : ℕ))

open Classical in
/-- The total genus changes by the first Betti numbers of all sewing
components. The equality avoids truncated subtraction
(BHPW l.728–747; F l.1213–1219). -/
theorem sum_sewnGenus_add_card :
    (∑ K, S.sewnGenus T K) +
        (Fintype.card S.Component + Fintype.card T.Component) =
      (∑ a, S.genus a) + (∑ b, T.genus b) + Fintype.card E +
        Fintype.card (S.SewnComponent T) := by
  have h (K : S.SewnComponent T) :
      S.sewnGenus T K + S.originalComponentCount T K =
        S.originalGenus T K + S.sewingCircleCount T K + 1 := by
    dsimp [sewnGenus]
    have := S.originalComponentCount_le T K
    omega
  have hsum := congrArg (fun f : S.SewnComponent T → ℕ => ∑ K, f K) (funext h)
  simpa only [Finset.sum_add_distrib, sum_originalComponentCount, sum_originalGenus,
    sum_sewingCircleCount, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] using hsum

variable (R : Type*) [CommRing R]

open Classical in
/-- The rank-one red state depends on total genus, boundary count and
number of connected components (BHPW l.710–714, 728–747). -/
theorem redState_eq_pow {A : Type} [Fintype A] (U : FacetSurface A) :
    U.redState R = (-1 : Coeff R) ^
      ((∑ K, U.genus K) + Fintype.card A + Fintype.card U.Component) := by
  have hb : ∑ K, U.boundaryCount K = Fintype.card A := by
    simpa only [boundaryCount, Nat.card_eq_fintype_card, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one] using
      Fintype.sum_fiberwise U.boundary (fun _ => (1 : ℕ))
  simp only [redState, redStateCoefficient, Finset.prod_pow_eq_pow_sum,
    Finset.sum_add_distrib, hb, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]

/-- Contracting the independent red states along every selected regular
circle gives the state of the actual sewn surface. This holds for
arbitrary disconnected sewing multigraphs over every commutative ring
(BHPW l.710–714, 728–747; F l.1213–1219). -/
theorem redState_sew :
    (-1 : Coeff R) ^ Fintype.card E * S.redState R * T.redState R =
      (S.sew T).redState R := by
  classical
  rw [redState_eq_pow, redState_eq_pow, redState_eq_pow]
  simp only [Fintype.card_sum, ← pow_add]
  have h := S.sum_sewnGenus_add_card T
  let lhs := Fintype.card E +
    ((∑ a, S.genus a) + (Fintype.card B + Fintype.card E) + Fintype.card S.Component) +
    ((∑ b, T.genus b) + (Fintype.card C + Fintype.card E) + Fintype.card T.Component)
  let rhs := (∑ K, S.sewnGenus T K) + (Fintype.card B + Fintype.card C) +
    Fintype.card (S.SewnComponent T)
  have hexp : lhs + 2 * Fintype.card (S.SewnComponent T) =
      rhs + 2 * (Fintype.card E + Fintype.card S.Component + Fintype.card T.Component) := by
    dsimp [lhs, rhs]
    omega
  have hp := congrArg (fun n => (-1 : Coeff R) ^ n) hexp
  have even_pow (n : ℕ) : (-1 : Coeff R) ^ (2 * n) = 1 := by
    rw [pow_mul, neg_one_sq, one_pow]
  have add_even (n m : ℕ) : (-1 : Coeff R) ^ (n + 2 * m) = (-1 : Coeff R) ^ n := by
    rw [pow_add, even_pow, mul_one]
  rw [add_even, add_even] at hp
  change (-1 : Coeff R) ^ lhs = (-1 : Coeff R) ^ rhs
  exact hp

/-- Relabeling regular red boundaries leaves every connected red state
unchanged (BHPW l.710–714, 728–747). -/
theorem redState_reindexBoundary {X Y : Type} [Fintype X] [Fintype Y]
    (U : FacetSurface X) (e : Y ≃ X) :
    (U.reindexBoundary e).redState R = U.redState R :=
  redState_congr R e (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)

end FacetSurface

namespace OpenPrefoam

variable {B C D H E J : Type} [Fintype B] [Fintype C] [Fintype D] [Fintype H]
  [Fintype E] [Fintype J]
  (F : OpenPrefoam (B ⊕ E) (C ⊕ J)) (G : OpenPrefoam (D ⊕ E) (H ⊕ J))
  (R : Type*) [CommRing R]

/-- The red factor of the actual partially sewn prefoam equals its
independent rank-one contraction, with every old binding retained.
No connectedness assumption on the red sewing graph is needed
(BHPW l.710–714, 728–747; F l.1213–1219). -/
theorem sewCircles_redState :
    (F.sewCircles G).red.redState R =
      (-1 : Coeff R) ^ Fintype.card J * F.red.redState R * G.red.redState R := by
  change (F.sewnRed G).redState R = _
  rw [sewnRed, FacetSurface.redState_reindexBoundary]
  rw [← FacetSurface.redState_sew]
  simp only [redSewingSurface, FacetSurface.redState_reindexBoundary]

end OpenPrefoam

end ExoticS4.Gl2.Blanchet
