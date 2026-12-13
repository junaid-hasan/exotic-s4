module

public import ExoticS4.Lib.Gl2.Blanchet.OpenPrefoam
public import ExoticS4.Lib.Gl2.Blanchet.CircleGluing
public import ExoticS4.Lib.Gl2.Blanchet.ClosedEvalCongr
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sewing connected blue surfaces along several regular circles

The first sewing circle joins the two connected surfaces. Every subsequent
circle adds a handle. We retain arbitrary algebra decorations, which can
include genus, dots and remaining boundary dual vectors
(BHPW l.702–747; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra
open scoped QuadraticAlgebra

variable (R : Type*) [CommRing R]

/-- Summing the basis contraction for a self-sewn blue circle gives the
handle element, before applying a trace (BHPW l.710–714, 730–747). -/
theorem blueDual_sewing_handle :
    (∑ i : Fin 2, ∑ j : Fin 2,
      bluePair R (RankTwo.basis R i) (RankTwo.basis R j) •
        (blueDual R i * blueDual R j)) = blueHandle R := by
  simp only [bluePair, blueTrace, RankTwo.sphereTrace_apply, Units.val_one, Fin.isValue,
    map_mul, QuadraticAlgebra.im_mul, one_mul, Fin.sum_univ_two, RankTwo.basis_zero,
    map_one, QuadraticAlgebra.im_one, mul_zero, QuadraticAlgebra.re_one, mul_one,
    zero_add, add_zero, blueDual_zero, e_def, RankTwo.basis_one,
    RankTwo.quadraticEquiv_x, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_omega,
    blueDual_one, zero_smul, one_smul, blueHandle]
  rw [← Algebra.algebraMap_eq_smul_one]
  ring

open Classical in
/-- Independent self-sewings multiply their handle elements. This is a
finite tensor contraction, with no connectedness assumption on a graph
(BHPW l.710–714, 730–747). -/
theorem blueDual_sewing_handles (E : Type) [Fintype E] :
    (∑ k : E → Fin 2 × Fin 2, ∏ e,
      bluePair R (RankTwo.basis R (k e).1) (RankTwo.basis R (k e).2) •
        (blueDual R (k e).1 * blueDual R (k e).2)) =
      blueHandle R ^ Fintype.card E := by
  rw [← Fintype.prod_sum (fun (_ : E) (k : Fin 2 × Fin 2) =>
    bluePair R (RankTwo.basis R k.1) (RankTwo.basis R k.2) •
      (blueDual R k.1 * blueDual R k.2))]
  simp only [Fintype.sum_prod_type, blueDual_sewing_handle, Finset.prod_const,
    Finset.card_univ]

open Classical in
/-- Sewing any finite family of pairs of regular boundaries on one
connected blue surface inserts one handle per pair. The remaining
decoration is arbitrary (BHPW l.702–747; F l.1213–1219). -/
theorem blue_multiple_self_sew (E : Type) [Fintype E] (a : Blue R) :
    (∑ k : E → Fin 2 × Fin 2,
      (∏ e, bluePair R (RankTwo.basis R (k e).1) (RankTwo.basis R (k e).2)) *
        blueTrace R (a * ∏ e, blueDual R (k e).1 * blueDual R (k e).2)) =
      blueTrace R (a * blueHandle R ^ Fintype.card E) := by
  simpa only [Finset.mul_sum, map_sum, Finset.prod_smul, mul_smul_comm,
    map_smul, smul_eq_mul] using
    congrArg (fun z => blueTrace R (a * z)) (blueDual_sewing_handles R E)

open Classical in
/-- Contract every pair of selected regular blue boundaries between two
connected surface states. Their remaining genus, dot and boundary
factors are recorded in `a` and `b` (BHPW l.702–747). -/
def connectedBlueCircleContraction (E : Type) [Fintype E] (a b : Blue R) : Coeff R :=
  ∑ k : E → Fin 2 × Fin 2,
    (∏ e, bluePair R (RankTwo.basis R (k e).1) (RankTwo.basis R (k e).2)) *
      blueTrace R (a * ∏ e, blueDual R (k e).1) *
      blueTrace R (b * ∏ e, blueDual R (k e).2)

/-- A single regular-circle contraction in the paired-index convention
(BHPW l.710–747). -/
private theorem blue_sew_paired (a b : Blue R) :
    (∑ k : Fin 2 × Fin 2,
      bluePair R (RankTwo.basis R k.1) (RankTwo.basis R k.2) *
        (blueTrace R (a * blueDual R k.1) * blueTrace R (b * blueDual R k.2))) =
      blueTrace R (a * b) := by
  refine (Fintype.sum_prod_type _).trans (Eq.trans ?_ (blue_sew R a b))
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Isolate a regular circle while retaining all other boundary factors
(BHPW l.702–747). -/
private theorem blue_sew_paired_context (a b u v : Blue R) (c : Coeff R) :
    (∑ k : Fin 2 × Fin 2,
      (bluePair R (RankTwo.basis R k.1) (RankTwo.basis R k.2) * c) *
        blueTrace R (a * (blueDual R k.1 * u)) *
        blueTrace R (b * (blueDual R k.2 * v))) =
      c * blueTrace R (a * b * (u * v)) := by
  have ha (i : Fin 2) : a * (blueDual R i * u) = (a * u) * blueDual R i := by ring
  have hb (i : Fin 2) : b * (blueDual R i * v) = (b * v) * blueDual R i := by ring
  have reorder (x y z : Coeff R) : x * c * y * z = c * (x * (y * z)) := by ring
  simp_rw [ha, hb, reorder]
  rw [← Finset.mul_sum, blue_sew_paired]
  congr 2
  ring

open Classical in
/-- The first selected circle joins connected blue surfaces; every
additional selected circle adds one handle. All remaining decorations
are arbitrary (BHPW l.702–747; F l.1213–1219). -/
theorem connectedBlueCircleContraction_option (E : Type) [Fintype E] (a b : Blue R) :
    connectedBlueCircleContraction R (Option E) a b =
      blueTrace R (a * b * blueHandle R ^ Fintype.card E) := by
  let : DecidableEq (Option E) := fun x y => Classical.propDecidable (x = y)
  unfold connectedBlueCircleContraction
  refine (Fintype.sum_equiv
    (Equiv.piOptionEquivProd (β := fun _ : Option E => Fin 2 × Fin 2)) _
    (fun z =>
      (bluePair R (RankTwo.basis R z.1.1) (RankTwo.basis R z.1.2) *
        ∏ e, bluePair R (RankTwo.basis R (z.2 e).1) (RankTwo.basis R (z.2 e).2)) *
      blueTrace R (a * (blueDual R z.1.1 * ∏ e, blueDual R (z.2 e).1)) *
      blueTrace R (b * (blueDual R z.1.2 * ∏ e, blueDual R (z.2 e).2))) ?_).trans ?_
  · simp [Equiv.piOptionEquivProd, Fintype.prod_option]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans
      (blue_multiple_self_sew R E (a * b))
    simpa only [← Finset.prod_mul_distrib] using
      blue_sew_paired_context R a b (∏ e, blueDual R (k e).1)
        (∏ e, blueDual R (k e).2)
        (∏ e, bluePair R (RankTwo.basis R (k e).1) (RankTwo.basis R (k e).2))

/-- Parallel regular-circle sewing adds the two genera, the two dot
counts and one handle per additional circle, with arbitrary remaining
boundary factors (BHPW l.702–747; F l.1213–1219). -/
theorem connectedBlueCircleContraction_genus (E : Type) [Fintype E]
    (g h d e : ℕ) (a b : Blue R) :
    connectedBlueCircleContraction R (Option E)
      (blueHandle R ^ g * RankTwo.x R ^ d * a)
      (blueHandle R ^ h * RankTwo.x R ^ e * b) =
      blueTrace R (blueHandle R ^ (g + h + Fintype.card E) *
        RankTwo.x R ^ (d + e) * (a * b)) := by
  rw [connectedBlueCircleContraction_option]
  congr 1
  simp only [pow_add]
  ring

open Classical in
/-- Sew any finite family of regular blue boundary circles, contracting
with the Frobenius pairing and retaining all unsewn boundary indices
(BHPW l.702–747; F l.1213–1219). -/
def sewBlueCircles {B C E : Type} [Fintype E]
    (f : CircleState R (B ⊕ E)) (g : CircleState R (C ⊕ E)) :
    CircleState R (B ⊕ C) := fun k =>
  ∑ t : E → Fin 2 × Fin 2,
    (∏ e, bluePair R (RankTwo.basis R (t e).1) (RankTwo.basis R (t e).2)) *
      f (Sum.elim (fun b => k (.inl b)) (fun e => (t e).1)) *
      g (Sum.elim (fun c => k (.inr c)) (fun e => (t e).2))

/-- Frobenius sewing of connected blue surface states agrees with the
state of the connected sewn surface. The sewing has `card E + 1`
circles and retains every external boundary label
(BHPW l.702–747; F l.1213–1219). -/
theorem sewBlueCircles_connected {B C : Type} [Fintype B] [Fintype C]
    (E : Type) [Fintype E] (g h d e : ℕ) :
    sewBlueCircles R (E := Option E)
      (connectedBlueState R (B := B ⊕ Option E) g d)
      (connectedBlueState R (B := C ⊕ Option E) h e) =
      connectedBlueState R (B := B ⊕ C) (g + h + Fintype.card E) (d + e) := by
  funext k
  simpa only [sewBlueCircles, connectedBlueState, blueStateCoefficient,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, mul_assoc,
    connectedBlueCircleContraction] using
    connectedBlueCircleContraction_genus R E g h d e
      (∏ b, blueDual R (k (.inl b))) (∏ c, blueDual R (k (.inr c)))

/-- Closing all boundaries of two connected blue pieces along `n+1`
regular circles gives the Blanchet evaluation of the closed surface of
genus `g+h+n`, with all dots retained (BHPW l.702–747). -/
theorem eval_closedBlue_parallel_sewing (E : Type) [Fintype E] (g h d e : ℕ)
    (k : Empty ⊕ Empty → Fin 2) :
    sewBlueCircles R (E := Option E)
      (connectedBlueState R (B := Empty ⊕ Option E) g d)
      (connectedBlueState R (B := Empty ⊕ Option E) h e) k =
      (ClosedPrefoam.closedBlue (g + h + Fintype.card E) (d + e)).eval R := by
  simpa only [connectedBlueState, blueStateCoefficient, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one, ClosedPrefoam.eval_closedBlue] using
    congrFun (sewBlueCircles_connected R (B := Empty) (C := Empty) E g h d e) k

/-- The rank-one red pairing contributes one minus sign per sewn
circle. Connected red sewing has the same genus formula as blue sewing
(BHPW l.710–714, 730–747). -/
theorem red_parallel_sew (n g h b c : ℕ) :
    (-1 : Coeff R) ^ (n + 1) * redStateCoefficient R g (b + (n + 1)) *
      redStateCoefficient R h (c + (n + 1)) =
      redStateCoefficient R (g + h + n) (b + c) := by
  simp only [redStateCoefficient, ← pow_add]
  rw [show n + 1 + (g + (b + (n + 1)) + 1) + (h + (c + (n + 1)) + 1) =
    (g + h + n + (b + c) + 1) + 2 * (n + 2) by omega, pow_add, pow_mul]
  simp

namespace FacetSurface

/-- Two connected surfaces sewn along a nonempty family of regular
circles have one connected component (BHPW l.702–747). -/
def connectedSewingComponentEquiv (B C E : Type)
    [Fintype B] [Fintype C] [Fintype E] (g h : ℕ) :
    (connected (B ⊕ Option E) g).SewnComponent (connected (C ⊕ Option E) h) ≃ Unit where
  toFun _ := ()
  invFun _ := (connected (B ⊕ Option E) g).sewnComponent (connected (C ⊕ Option E) h) (.inl ())
  left_inv := Quot.ind (fun v => match v with
    | .inl () => rfl
    | .inr () => (connected (B ⊕ Option E) g).sewnComponent_circle
        (connected (C ⊕ Option E) h) none)
  right_inv := fun | () => rfl

/-- The existing sewing-multigraph construction gives genus `g+h+n`
when two connected surfaces are sewn along `n+1` regular circles
(BHPW l.702–747). -/
theorem connected_sewnGenus (B C E : Type) [Fintype B] [Fintype C] [Fintype E]
    (g h : ℕ) (K : (connected (B ⊕ Option E) g).SewnComponent
      (connected (C ⊕ Option E) h)) :
    (connected (B ⊕ Option E) g).sewnGenus (connected (C ⊕ Option E) h) K =
      g + h + Fintype.card E := by
  classical
  have all (v : Unit ⊕ Unit) :
      (connected (B ⊕ Option E) g).sewnComponent (connected (C ⊕ Option E) h) v = K :=
    (connectedSewingComponentEquiv B C E g h).injective (Subsingleton.elim _ _)
  have vertices :
      (connected (B ⊕ Option E) g).originalComponentCount (connected (C ⊕ Option E) h) K = 2 :=
    (Nat.card_congr (Equiv.subtypeUnivEquiv all)).trans (by simp)
  have circles :
      (connected (B ⊕ Option E) g).sewingCircleCount (connected (C ⊕ Option E) h) K =
        Fintype.card E + 1 :=
    (Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => all (.inl ())))).trans (by simp)
  have genera :
      (connected (B ⊕ Option E) g).originalGenus (connected (C ⊕ Option E) h) K = g + h :=
    ((Equiv.subtypeUnivEquiv all).sum_comp
      (Sum.elim (fun _ : Unit => g) (fun _ : Unit => h))).trans (by simp)
  rw [sewnGenus, genera, circles, vertices]
  omega

end FacetSurface

/-- The closed blue foam made with the existing regular-circle surface
sewing, including its actual quotient of connected components
(BHPW l.702–747; F l.1213–1219). -/
def connectedBlueSewnFoam (E : Type) [Fintype E] (g h d e : ℕ) : ClosedPrefoam where
  Binding := Empty
  blue := ((FacetSurface.connected (Empty ⊕ Option E) g).sew
    (FacetSurface.connected (Empty ⊕ Option E) h)).reindexBoundary (Equiv.equivOfIsEmpty _ _)
  red := FacetSurface.empty _
  dots _ := d + e

/-- The genus computed by the sewing graph identifies the actual sewn
blue foam's evaluation with the closed connected-surface formula
(BHPW l.702–747; F l.1213–1219). -/
theorem connectedBlueSewnFoam_eval (E : Type) [Fintype E] (g h d e : ℕ) :
    (connectedBlueSewnFoam E g h d e).eval R =
      (ClosedPrefoam.closedBlue (g + h + Fintype.card E) (d + e)).eval R := by
  refine ClosedPrefoam.eval_congr R (Equiv.refl Empty)
    (FacetSurface.connectedSewingComponentEquiv Empty Empty E g h) (Equiv.refl Empty)
    (fun s => s.elim) (fun s => s.elim) ?_ (fun s => s.elim) (fun _ => rfl)
  exact FacetSurface.connected_sewnGenus Empty Empty E g h

/-- Blanchet evaluation of the constructed closed blue gluing is the
Frobenius pairing of its two pieces' independent connected-surface
states, for any positive number of sewing circles and all genera and
dots (BHPW l.702–747; F l.1213–1219). -/
theorem connectedBlueSewnFoam_eval_pairing (E : Type) [Fintype E] (g h d e : ℕ)
    (k : Empty ⊕ Empty → Fin 2) :
    (connectedBlueSewnFoam E g h d e).eval R =
      sewBlueCircles R (E := Option E)
        (connectedBlueState R (B := Empty ⊕ Option E) g d)
        (connectedBlueState R (B := Empty ⊕ Option E) h e) k :=
  (connectedBlueSewnFoam_eval R E g h d e).trans
    (eval_closedBlue_parallel_sewing R E g h d e k).symm

/-- The corresponding closed red foam uses the same surface sewing;
its genus is computed, not supplied (BHPW l.710–714, 730–747). -/
def connectedRedSewnFoam (E : Type) [Fintype E] (g h : ℕ) : ClosedPrefoam where
  Binding := Empty
  blue := FacetSurface.empty _
  red := ((FacetSurface.connected (Empty ⊕ Option E) g).sew
    (FacetSurface.connected (Empty ⊕ Option E) h)).reindexBoundary (Equiv.equivOfIsEmpty _ _)
  dots := Empty.elim

/-- The actual red sewn surface has its expected closed evaluation
(BHPW l.710–714, 730–747). -/
theorem connectedRedSewnFoam_eval (E : Type) [Fintype E] (g h : ℕ) :
    (connectedRedSewnFoam E g h).eval R =
      (ClosedPrefoam.closedRed (g + h + Fintype.card E)).eval R := by
  refine ClosedPrefoam.eval_congr R (Equiv.refl Empty) (Equiv.refl Empty)
    (FacetSurface.connectedSewingComponentEquiv Empty Empty E g h)
    (fun s => s.elim) (fun s => s.elim) (fun s => s.elim) ?_ (fun s => s.elim)
  exact FacetSurface.connected_sewnGenus Empty Empty E g h

/-- Closing the two red pieces equals their rank-one Frobenius pairing,
with its negative factor at every actual sewing circle
(BHPW l.710–714, 730–747; F l.1213–1219). -/
theorem connectedRedSewnFoam_eval_pairing (E : Type) [Fintype E] (g h : ℕ) :
    (connectedRedSewnFoam E g h).eval R =
      (-1 : Coeff R) ^ (Fintype.card E + 1) *
        redStateCoefficient R g (Fintype.card E + 1) *
        redStateCoefficient R h (Fintype.card E + 1) := by
  rw [connectedRedSewnFoam_eval, ClosedPrefoam.eval_closedRed]
  simpa only [redStateCoefficient, zero_add, add_zero] using
    (red_parallel_sew R (Fintype.card E) g h 0 0).symm

end ExoticS4.Gl2.Blanchet
