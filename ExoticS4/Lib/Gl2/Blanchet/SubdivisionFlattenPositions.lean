module

public import ExoticS4.Lib.Gl2.Blanchet.RegularSubdivision
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Concatenating finite oriented subdivisions

Flatten the marked pieces of each original boundary segment in their
oriented order. Counts are computed from the actual extra subdivisions,
rather than equating independently chosen marking counts
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularSubdivision

variable {A : Type} (n : A → ℕ) (m : Segment n → ℕ)

/-- Total marks on an original segment after subdividing its marked
pieces (BHPW (2.19), l.616–620). -/
def flattenCount (a : A) : ℕ := n a + ∑ i : Fin (n a + 1), m ⟨a, i⟩

/-- The total number of pieces is the sum of the nonempty piece counts
(BHPW (2.19), l.616–620). -/
theorem flattenCount_add_one (a : A) :
    flattenCount n m a + 1 = ∑ i : Fin (n a + 1), (m ⟨a, i⟩ + 1) := by
  simp [flattenCount, Finset.sum_add_distrib, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Concatenation of the oriented finite subdivisions of one segment
(BHPW (2.19), l.616–620). -/
def flattenPosition (a : A) :
    ((i : Fin (n a + 1)) × Fin (m ⟨a, i⟩ + 1)) ≃ Fin (flattenCount n m a + 1) :=
  finSigmaFinEquiv.trans (finCongr (flattenCount_add_one n m a).symm)

/-- The position is the number of preceding pieces plus the position
inside the current piece (BHPW (2.19), l.616–620). -/
theorem flattenPosition_val (a : A) (i : Fin (n a + 1))
    (j : Fin (m ⟨a, i⟩ + 1)) :
    (flattenPosition n m a ⟨i, j⟩).val =
      (∑ k : Fin i.val, (m ⟨a, Fin.castLE i.isLt.le k⟩ + 1)) + j.val :=
  finSigmaFinEquiv_apply (n := fun i => m ⟨a, i⟩ + 1) ⟨i, j⟩

/-- The first new piece starts at the original initial endpoint
(BHPW (2.19), l.616–620). -/
@[simp] theorem flattenPosition_zero (a : A) :
    flattenPosition n m a ⟨0, 0⟩ = 0 := by
  apply Fin.ext
  simp [flattenPosition_val]

/-- The prefix before a successive old piece includes exactly the
preceding piece's subdivisions (BHPW (2.19), l.616–620). -/
theorem flattenPrefix_succ (a : A) (i : Fin (n a + 1)) :
    (∑ k : Fin (i.val + 1),
      (m ⟨a, Fin.castLE (by omega : i.val + 1 ≤ n a + 1) k⟩ + 1)) =
    (∑ k : Fin i.val, (m ⟨a, Fin.castLE i.isLt.le k⟩ + 1)) +
      (m ⟨a, i⟩ + 1) := by
  simpa only [Fin.castLE, Fin.val_castSucc, Fin.val_last] using
    Fin.sum_univ_castSucc (fun k : Fin (i.val + 1) =>
      m ⟨a, Fin.castLE (by omega : i.val + 1 ≤ n a + 1) k⟩ + 1)

/-- The final subdivision reaches the original terminal endpoint
(BHPW (2.19), l.616–620). -/
@[simp] theorem flattenPosition_last (a : A) :
    flattenPosition n m a
      ⟨Fin.last (n a), Fin.last (m ⟨a, Fin.last (n a)⟩)⟩ =
      Fin.last (flattenCount n m a) := by
  apply Fin.ext
  have h := flattenCount_add_one n m a
  rw [Fin.sum_univ_castSucc] at h
  exact Nat.add_right_cancel (by simpa only [flattenPosition_val, Fin.val_last,
    Fin.castLE, Fin.castSucc, Fin.castAdd, Nat.add_assoc] using h.symm)

/-- Successive inner pieces have successive flattened positions
(BHPW (2.19), l.616–620). -/
theorem flattenPosition_inner_succ (a : A) (i : Fin (n a + 1))
    (j : Fin (m ⟨a, i⟩ + 1)) (hj : j.val < m ⟨a, i⟩) :
    (flattenPosition n m a ⟨i, ⟨j.val + 1, by omega⟩⟩).val =
      (flattenPosition n m a ⟨i, j⟩).val + 1 := by
  simp only [flattenPosition_val, Nat.add_assoc]

/-- Concatenation joins the last inner piece to the next old piece
without inserting a gap (BHPW (2.19), l.616–620). -/
theorem flattenPosition_outer_succ (a : A) (i : Fin (n a + 1)) (hi : i.val < n a) :
    (flattenPosition n m a ⟨⟨i.val + 1, by omega⟩, 0⟩).val =
      (flattenPosition n m a ⟨i, Fin.last (m ⟨a, i⟩)⟩).val + 1 := by
  simpa only [flattenPosition_val, Fin.val_zero, Fin.val_mk,
    Fin.val_last, Nat.add_zero, Nat.add_assoc] using (flattenPrefix_succ n m a i)

/-- A flattened initial inner piece is initial precisely when its old
piece is initial (BHPW (2.19), l.616–620). -/
theorem flattenPosition_first_zero_iff (a : A) (i : Fin (n a + 1)) :
    (flattenPosition n m a ⟨i, 0⟩).val = 0 ↔ i.val = 0 := by
  exact ⟨fun h => congrArg (fun y : ((i : Fin (n a + 1)) × Fin (m ⟨a, i⟩ + 1)) =>
      y.1.val) ((flattenPosition n m a).injective
        ((Fin.ext h).trans (flattenPosition_zero n m a).symm)),
    fun h => congrArg Fin.val ((congrArg (fun i => flattenPosition n m a ⟨i, 0⟩)
      (show i = 0 from Fin.ext h)).trans (flattenPosition_zero n m a))⟩

/-- An unsubdivided selected piece reaches the flattened terminal
endpoint exactly when it was already terminal (BHPW l.616–620). -/
theorem flattenPosition_first_last_iff (a : A) (i : Fin (n a + 1))
    (hm : m ⟨a, i⟩ = 0) :
    (flattenPosition n m a ⟨i, 0⟩).val = flattenCount n m a ↔ i.val = n a := by
  constructor
  · exact fun h => congrArg (fun y : ((i : Fin (n a + 1)) × Fin (m ⟨a, i⟩ + 1)) =>
      y.1.val) ((flattenPosition n m a).injective
        ((Fin.ext h).trans (flattenPosition_last n m a).symm))
  · intro hi
    cases (show i = Fin.last (n a) from Fin.ext hi)
    exact congrArg Fin.val ((congrArg (fun j => flattenPosition n m a ⟨Fin.last (n a), j⟩)
      (show (0 : Fin (m ⟨a, Fin.last (n a)⟩ + 1)) = Fin.last _ from
        Fin.ext hm.symm)).trans (flattenPosition_last n m a))

end ExoticS4.Gl2.Blanchet.RegularSubdivision
