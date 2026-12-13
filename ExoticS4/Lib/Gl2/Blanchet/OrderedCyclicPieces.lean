module

public import ExoticS4.Lib.Gl2.Blanchet.OrderedIntervalPieces
public import ExoticS4.Lib.Gl2.Blanchet.IntervalEndpointPositions
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic adjacency of ordered closed pieces

For a circle cut at an original endpoint, consecutive pieces include
the last-to-first step. Keep that step explicitly when comparing
coarsened boundary permutations (BHPW l.430–432, 616–620, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.IntervalCommonRefinement

/-- Identifying finite cardinalities commutes with the actual cyclic
successor (BHPW l.616–620, 774). -/
theorem finCongr_rotate {a b : ℕ} (h : a = b) (i : Fin a) :
    finCongr h (finRotate a i) = finRotate b (finCongr h i) := by
  cases h
  rfl

/-- Cyclic adjacency in finite positions includes precisely the
ordinary successor and the last-to-first step (BHPW l.616–620, 774). -/
theorem finRotate_eq_iff {m : ℕ} (i j : Fin (m + 1)) :
    finRotate (m + 1) i = j ↔
      i.val + 1 = j.val ∨ (i.val = m ∧ j.val = 0) := by
  by_cases hi : i.val < m
  · rw [finRotate_of_lt hi]
    simp only [Fin.ext_iff]
    omega
  · have he : i = Fin.last m := Fin.ext (by have hb := i.isLt; simp only [Fin.val_last]; omega)
    simp only [he, finRotate_last, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    have hj := j.isLt
    exact ⟨fun hz => .inr ⟨trivial, hz.symm⟩,
      fun hz => hz.elim (fun heq => False.elim ((Nat.ne_of_gt hj) heq))
        (fun h => h.2.symm)⟩

/-- The actual cyclic adjacency criterion for a finite ordered
endpoint set with its original first and last endpoints
(BHPW l.430–432, 616–620, 774). -/
theorem pieceIndex_cyclic_iff (s : Finset ℕ) (m N : ℕ)
    (hm : s.card = m + 2) (hzero : 0 ∈ s) (hN : N ∈ s)
    (hbound : ∀ a ∈ s, a ≤ N) (x y : Piece s) :
    finRotate (m + 1) (pieceIndex s m hm x) = pieceIndex s m hm y ↔
      x.val.2 = y.val.1 ∨ (x.val.2 = N ∧ y.val.1 = 0) := by
  rw [finRotate_eq_iff, pieceIndex_val, pieceIndex_val,
    piecePosition_succ_iff]
  exact or_congr Iff.rfl (and_congr
    (pieceIndex_val_last_iff s m hm N hN hbound x)
    (pieceIndex_val_zero_iff s m hm hzero y))

end ExoticS4.Gl2.Blanchet.IntervalCommonRefinement
