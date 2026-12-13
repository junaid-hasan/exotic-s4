module

public import ExoticS4.Lib.Gl2.Blanchet.BoundaryTrace
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Oriented finite positions on boundary circles

Choose one origin on each actual boundary circle and enumerate it by its
oriented successor. The number of pieces is the minimal period, so no
piece is repeated (BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BoundaryCycles

variable {X : Type} [Finite X] (p : Equiv.Perm X)

/-- The number of actual pieces on a circle, measured in the oriented
boundary permutation (BHPW (2.19), l.616–620). -/
def length (c : BoundaryCycles p) : ℕ := Function.minimalPeriod p c.out

/-- Every actual boundary circle contains at least one piece
(BHPW (2.19), l.616–620). -/
theorem length_pos (c : BoundaryCycles p) : 0 < length p c :=
  (show Function.IsPeriodicPt p (orderOf p) c.out from by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow,
      pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]).minimalPeriod_pos (orderOf_pos p)

/-- The piece in an oriented finite position on an actual circle
(BHPW (2.19), l.616–620). -/
def piece (c : BoundaryCycles p) (i : Fin (length p c)) : X :=
  (p : X → X)^[i.val] c.out

omit [Finite X] in
/-- Every position belongs to the specified actual circle
(BHPW (2.19), l.616–620). -/
@[simp] theorem piece_class (c : BoundaryCycles p) (i : Fin (length p c)) :
    (⟦piece p c i⟧ : BoundaryCycles p) = c := by
  simpa only [piece, ← Equiv.Perm.coe_pow] using
    (Quotient.sound (Equiv.Perm.SameCycle.rfl.pow_left (f := p) (n := i.val) (x := c.out))).trans
      c.out_eq

/-- Every actual piece has an oriented position on its own boundary
circle (BHPW (2.19), l.616–620). -/
theorem exists_position (x : X) :
    ∃ i : Fin (length p ⟦x⟧), piece p ⟦x⟧ i = x := by
  obtain ⟨n, hn⟩ := (Quotient.exact (Quotient.out_eq (⟦x⟧ : BoundaryCycles p))).exists_nat_pow_eq
  exact ⟨⟨n % length p ⟦x⟧, Nat.mod_lt _ (length_pos p ⟦x⟧)⟩, by
    simpa only [piece, length, ← Equiv.Perm.coe_pow] using
      (Function.iterate_mod_minimalPeriod_eq (f := (p : X → X))
        (x := (⟦x⟧ : BoundaryCycles p).out) (n := n)).trans hn⟩

omit [Finite X] in
/-- Positions on one circle are distinct because the length is the
minimal period (BHPW (2.19), l.616–620). -/
theorem piece_injective (c : BoundaryCycles p) : Function.Injective (piece p c) :=
  fun i j h => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h)

/-- The subdivision of every actual circle by its oriented positions.
No original or newly closed circle is discarded
(BHPW (2.19), l.616–620). -/
def subdivision : ((c : BoundaryCycles p) × Fin (length p c)) ≃ X :=
  Equiv.ofBijective (fun z => piece p z.1 z.2) ⟨by
    rintro ⟨c, i⟩ ⟨d, j⟩ h
    have hcd : c = d := (piece_class p c i).symm.trans
      ((congrArg (fun x : X => (⟦x⟧ : BoundaryCycles p)) h).trans (piece_class p d j))
    subst d
    exact congrArg (Sigma.mk c) (piece_injective p c h),
    fun x => (exists_position p x).elim (fun i hi => ⟨⟨⟦x⟧, i⟩, hi⟩)⟩

/-- The subdivision equivalence evaluates an oriented position on its
specified circle (BHPW (2.19), l.616–620). -/
@[simp] theorem subdivision_apply (c : BoundaryCycles p) (i : Fin (length p c)) :
    subdivision p ⟨c, i⟩ = piece p c i := rfl

omit [Finite X] in
/-- Successive internal positions follow the actual boundary orientation
(BHPW (2.19), l.616–620). -/
theorem piece_succ (c : BoundaryCycles p) (i : ℕ) (hi : i + 1 < length p c) :
    piece p c ⟨i + 1, hi⟩ = p (piece p c ⟨i, by omega⟩) :=
  Function.iterate_succ_apply' p i c.out

/-- After the last position, continuation returns to position zero
(BHPW (2.19), l.616–620). -/
theorem piece_last (c : BoundaryCycles p) :
    p (piece p c ⟨length p c - 1, Nat.sub_lt (length_pos p c) Nat.zero_lt_one⟩) =
      piece p c ⟨0, length_pos p c⟩ := by
  change p ((p : X → X)^[length p c - 1] c.out) = c.out
  rw [← Function.iterate_succ_apply' (p : X → X) (length p c - 1) c.out,
    show (length p c - 1).succ = length p c by have := length_pos p c; omega]
  exact Function.iterate_minimalPeriod

/-- Labels constant around a circle are retained at every oriented
position (BHPW l.458–487, 616–620, 728–740). -/
theorem piece_preserves {M : Type} (l : X → M) (hl : ∀ x, l (p x) = l x)
    (c : BoundaryCycles p) (i : Fin (length p c)) :
    l (piece p c i) = BoundaryCycles.lift p l hl c := by
  exact congrArg (BoundaryCycles.lift p l hl) (piece_class p c i)

end ExoticS4.Gl2.Blanchet.BoundaryCycles
