module

public import ExoticS4.Lib.Gl2.Blanchet.BoundaryTrace
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Logic.Equiv.Fintype

/-!
# Inserting marked points in regular boundary intervals

Each original oriented boundary segment is replaced by a nonempty finite
sequence. The successor joins these sequences according to the original
boundary permutation. This retains marked boundary points before rounding
the Hom boundary (BHPW (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularSubdivision


variable {A : Type} [Fintype A] (p : Equiv.Perm A) (n : A → ℕ)

/-- The `n a` marked points split segment `a` into `n a + 1` successive
oriented pieces (BHPW (2.19), l.616–620). -/
abbrev Segment := (a : A) × Fin (n a + 1)

/-- The first piece of each original segment
(BHPW (2.19), l.616–620). -/
def first : A ↪ Segment n where
  toFun a := ⟨a, 0⟩
  inj' _ _ h := congrArg Sigma.fst h

omit [Fintype A] in
/-- The initial piece is indexed by zero (BHPW (2.19), l.616–620). -/
@[simp] theorem first_apply (a : A) : first n a = ⟨a, 0⟩ := rfl

open Classical in
/-- The subdivided boundary successor. Rotation advances through the
pieces of one segment; at the end, the original successor is applied
(BHPW (2.19), l.616–620). -/
def next : Equiv.Perm (Segment n) :=
  (Equiv.sigmaCongrRight (fun a => finRotate (n a + 1))).trans
    (Equiv.Perm.viaFintypeEmbedding p (first n))

open Classical in
/-- The final piece of an original segment is followed by the first
piece of its original successor (BHPW (2.19), l.616–620). -/
@[simp] theorem next_last (a : A) :
    next p n ⟨a, Fin.last (n a)⟩ = first n (p a) := by
  simpa only [next, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    finRotate_last, first_apply] using
    Equiv.Perm.viaFintypeEmbedding_apply_image p (first n) a

open Classical in
/-- At a marked regular point, boundary continuation stays on the
same original segment (BHPW (2.19), l.616–620). -/
theorem next_of_lt (a : A) (i : Fin (n a + 1)) (hi : i.val < n a) :
    next p n ⟨a, i⟩ = ⟨a, ⟨i.val + 1, by omega⟩⟩ := by
  rw [show next p n ⟨a, i⟩ = Equiv.Perm.viaFintypeEmbedding p (first n)
    ⟨a, finRotate (n a + 1) i⟩ from rfl, finRotate_of_lt hi]
  apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨b, hb⟩
  have hv := congrArg (fun x : Segment n => x.2.val) hb
  simp [first_apply] at hv

/-- The first `k` steps traverse exactly the first `k` marked points
of the original segment (BHPW (2.19), l.616–620). -/
theorem pow_first (a : A) (k : ℕ) (hk : k ≤ n a) :
    (next p n ^ k) (first n a) = ⟨a, ⟨k, by omega⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [pow_succ', Equiv.Perm.mul_apply, ih (by omega)] using
      next_of_lt p n a ⟨k, by omega⟩ (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)

/-- Traversing all pieces of one segment reaches its original
successor (BHPW (2.19), l.616–620). -/
theorem pow_first_full (a : A) :
    (next p n ^ (n a + 1)) (first n a) = first n (p a) := by
  simpa only [pow_succ', Equiv.Perm.mul_apply, pow_first p n a (n a) le_rfl, Fin.last] using
    next_last p n a

/-- Each subdivided piece belongs to the same actual boundary circle
as the first piece (BHPW (2.19), l.616–620). -/
theorem circle_piece (a : A) (i : Fin (n a + 1)) :
    (⟦Sigma.mk a i⟧ : BoundaryCycles (next p n)) = ⟦first n a⟧ :=
  (congrArg (fun x => (⟦x⟧ : BoundaryCycles (next p n)))
    (pow_first p n a i.val (by omega)).symm).trans
      (Quotient.sound (Equiv.Perm.SameCycle.rfl.pow_left (f := next p n)))

/-- Each subdivided step preserves the original boundary circle
(BHPW (2.19), l.616–620). -/
theorem projection_next (x : Segment n) :
    (⟦(next p n x).1⟧ : BoundaryCycles p) = ⟦x.1⟧ := by
  rcases x with ⟨a, i⟩
  by_cases hi : i.val < n a
  · rw [next_of_lt p n a i hi]
  · have he : i = Fin.last (n a) := Fin.ext (by simp only [Fin.val_last]; omega)
    subst i
    rw [next_last, first_apply]
    exact Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (f := p) (x := a))

/-- Forget marked regular points on the actual boundary circles
(BHPW (2.19), l.616–620). -/
def toOriginal : BoundaryCycles (next p n) → BoundaryCycles p :=
  BoundaryCycles.lift (next p n) (fun x => ⟦x.1⟧) (projection_next p n)

/-- Expanding an original boundary step does not change its subdivided
boundary circle (BHPW (2.19), l.616–620). -/
theorem first_next (a : A) :
    (⟦first n (p a)⟧ : BoundaryCycles (next p n)) = ⟦first n a⟧ :=
  (congrArg (fun x => (⟦x⟧ : BoundaryCycles (next p n))) (pow_first_full p n a).symm).trans
    (Quotient.sound (Equiv.Perm.SameCycle.rfl.pow_left (f := next p n)))

/-- Insert every marked regular point on an original boundary circle
(BHPW (2.19), l.616–620). -/
def fromOriginal : BoundaryCycles p → BoundaryCycles (next p n) :=
  BoundaryCycles.lift p (fun a => ⟦first n a⟧) (first_next p n)

/-- Inserting any finite number of regular marked points changes no
actual boundary circle. Every original circle is retained, including
vertex-free circles represented by fixed points
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283). -/
def circleEquiv : BoundaryCycles (next p n) ≃ BoundaryCycles p where
  toFun := toOriginal p n
  invFun := fromOriginal p n
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h x => exact (circle_piece p n x.1 x.2).symm
  right_inv c := by
    induction c using Quotient.inductionOn with
    | h a => rfl

/-- The explicit equivalence remembers the original regular segment
of each subdivided piece (BHPW (2.19), l.616–620). -/
@[simp] theorem circleEquiv_mk (x : Segment n) :
    circleEquiv p n ⟦x⟧ = ⟦x.1⟧ := rfl

end ExoticS4.Gl2.Blanchet.RegularSubdivision
