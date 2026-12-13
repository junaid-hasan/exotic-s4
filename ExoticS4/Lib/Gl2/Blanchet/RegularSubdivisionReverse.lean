module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedRegularAdjacency
public import ExoticS4.Lib.Gl2.Blanchet.BoundaryCycleEquiv
public import Mathlib.Data.Fin.Rev

/-!
# Reflection of subdivided oriented boundary segments

Reflection reverses the finite positions on every original segment as
well as the original boundary permutation. The resulting comparison
retains each actual boundary circle (BHPW (2.20), l.621–627).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularSubdivision

variable {A : Type} [Fintype A] (p : Equiv.Perm A) (n : A → ℕ)

omit [Fintype A] in
/-- Reindex finite positions by an equality of subdivision counts
(BHPW (2.19), l.616–620). -/
def countEquiv {m : A → ℕ} (h : n = m) : Segment n ≃ Segment m :=
  Equiv.sigmaCongrRight (fun a => finCongr (congrArg (· + 1) (congrFun h a)))

/-- Equal subdivision counts give the same actual successor
(BHPW (2.19), l.616–620). -/
theorem countEquiv_next {m : A → ℕ} (h : n = m) (x : Segment n) :
    countEquiv n h (next p n x) = next p m (countEquiv n h x) := by
  cases h
  rfl

/-- Equal subdivision counts also give the same actual predecessor
(BHPW (2.19), l.616–620). -/
theorem countEquiv_prev {m : A → ℕ} (h : n = m) (x : Segment n) :
    countEquiv n h ((next p n).symm x) = (next p m).symm (countEquiv n h x) := by
  cases h
  rfl

/-- Reverse the finite positions on each original segment
(BHPW (2.20), l.621–627). -/
def reverse : Segment n ≃ Segment n := Equiv.sigmaCongrRight (fun _ => Fin.revPerm)

omit [Fintype A] in
/-- Reflection keeps the original segment and reverses its position
(BHPW (2.20), l.621–627). -/
@[simp] theorem reverse_apply (a : A) (i : Fin (n a + 1)) :
    reverse n ⟨a, i⟩ = ⟨a, i.rev⟩ := rfl

omit [Fintype A] in
/-- Reflecting twice restores every actual marked position
(BHPW (2.20), l.621–627). -/
@[simp] theorem reverse_reverse (x : Segment n) : reverse n (reverse n x) = x := by
  exact Sigma.ext rfl (heq_of_eq (Fin.rev_rev x.2))

/-- Reflection exchanges the marked successor with the marked
predecessor, including the last-to-first step between original segments
(BHPW (2.20), l.621–627). -/
theorem reverse_next (x : Segment n) :
    reverse n (next p n x) = (next p.symm n).symm (reverse n x) := by
  rcases x with ⟨a, i⟩
  by_cases hi : i.val < n a
  · rw [next_of_lt p n a i hi, reverse_apply, reverse_apply,
      prev_of_pos p.symm n a i.rev (by simp only [Fin.val_rev]; omega)]
    exact congrArg (Sigma.mk a) (Fin.ext (by simp only [Fin.val_rev]; omega))
  · have he : i = Fin.last (n a) := Fin.ext (by simp only [Fin.val_last]; omega)
    simp only [he, next_last, first_apply, reverse_apply, Fin.rev_zero, Fin.rev_last,
      prev_first, Equiv.symm_symm]

/-- Reflected circles retain their original segment labels
(BHPW (2.20), l.621–627). -/
def reverseCircleEquiv : BoundaryCycles (next p n) ≃ BoundaryCycles (next p.symm n).symm :=
  BoundaryCycles.congr _ _ (reverse n) (reverse_next p n)

end ExoticS4.Gl2.Blanchet.RegularSubdivision
