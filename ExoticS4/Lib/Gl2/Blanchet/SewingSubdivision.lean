module

public import ExoticS4.Lib.Gl2.Blanchet.RegularSubdivision
public import ExoticS4.Lib.Gl2.Blanchet.BoundaryCycleEquiv

/-!
# Subdivision outside the selected sewing intervals

Inserting extra marks away from the selected interval interiors commutes
with the permutation which exchanges their two occurrences. The actual
sewn boundary therefore has the same circles before and after subdivision.
The hypothesis on subdivision counts excludes only subdivision of the
selected intervals themselves (BHPW l.597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularSubdivision

variable {A E : Type} [Fintype A] [Fintype E]
  (p : Equiv.Perm A) (n : A → ℕ)

/-- An unsubdivided segment has precisely its original boundary step
(BHPW l.616–620). -/
theorem next_zero (a : A) (ha : n a = 0) :
    next p n (first n a) = first n (p a) := by
  have he : (0 : Fin (n a + 1)) = Fin.last (n a) := Fin.ext ha.symm
  rw [first_apply, he, next_last]

/-- Only the original successor of a segment affects its subdivided
boundary step (BHPW l.616–620). -/
theorem next_congr_at (q : Equiv.Perm A) (a : A) (ha : p a = q a)
    (i : Fin (n a + 1)) : next p n ⟨a, i⟩ = next q n ⟨a, i⟩ := by
  by_cases hi : i.val < n a
  · exact (next_of_lt p n a i hi).trans (next_of_lt q n a i hi).symm
  · have he : i = Fin.last (n a) := Fin.ext (by simp only [Fin.val_last]; omega)
    simp only [he, next_last, ha]

end ExoticS4.Gl2.Blanchet.RegularSubdivision

namespace ExoticS4.Gl2.Blanchet.SewingSubdivision

variable {A E : Type} [Fintype A] [Fintype E]
  (p : Equiv.Perm A) (s : E ↪ A) (r : Equiv.Perm E)
  (n : A → ℕ) (hn : ∀ e, n (s e) = 0)

omit [Fintype A] in
/-- Extending a finite sewing permutation is independent of the algorithm
used to compare boundary segment labels (BHPW l.597–620). -/
theorem viaEmbedding_decidableEq (d d' : DecidableEq A) :
    @Equiv.Perm.viaFintypeEmbedding E A _ d r s =
      @Equiv.Perm.viaFintypeEmbedding E A _ d' r s :=
  congrArg (fun t => @Equiv.Perm.viaFintypeEmbedding E A _ t r s) (Subsingleton.elim d d')

open Classical in
/-- The actual original boundary successor after exchanging specified
sewing occurrences (BHPW l.597–620). -/
def sewnNext : Equiv.Perm A := (r.viaFintypeEmbedding s).trans p

/-- The selected occurrences in the subdivided original boundary. They
have no extra interior marks, by the count hypothesis (BHPW l.616–620). -/
def selected : E ↪ RegularSubdivision.Segment n := s.trans (RegularSubdivision.first n)

open Classical in
/-- Subdivide the input boundary first, then exchange its actual selected
occurrences (BHPW l.597–620). -/
def refinedNext : Equiv.Perm (RegularSubdivision.Segment n) :=
  (r.viaFintypeEmbedding (selected s n)).trans (RegularSubdivision.next p n)

include hn in
/-- Subdivision outside the selected interiors commutes with actual
sewing boundary continuation (BHPW l.597–620). -/
theorem refinedNext_eq (x : RegularSubdivision.Segment n) :
    refinedNext p s r n x = RegularSubdivision.next (sewnNext p s r) n x := by
  classical
  rcases x with ⟨a, i⟩
  by_cases ha : a ∈ Set.range s
  · obtain ⟨e, rfl⟩ := ha
    have hi : i = 0 := Fin.ext (by
      have h := i.isLt
      have he := hn e
      simp only [Fin.val_zero]
      omega)
    subst i
    change RegularSubdivision.next p n
      ((r.viaFintypeEmbedding (selected s n)) (selected s n e)) = _
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
    change RegularSubdivision.next p n (RegularSubdivision.first n (s (r e))) =
      RegularSubdivision.next (sewnNext p s r) n (RegularSubdivision.first n (s e))
    rw [RegularSubdivision.next_zero p n _ (hn (r e)),
      RegularSubdivision.next_zero (sewnNext p s r) n _ (hn e)]
    simp only [sewnNext, Equiv.trans_apply, Equiv.Perm.viaFintypeEmbedding_apply_image]
  · have hs : (⟨a, i⟩ : RegularSubdivision.Segment n) ∉ Set.range (selected s n) :=
      fun ⟨e, he⟩ => ha ⟨e, congrArg Sigma.fst he⟩
    change RegularSubdivision.next p n
      ((r.viaFintypeEmbedding (selected s n)) ⟨a, i⟩) = _
    rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hs]
    exact RegularSubdivision.next_congr_at p n (sewnNext p s r) a
      (by simp only [sewnNext, Equiv.trans_apply,
        Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ ha]) i

/-- The actual circle bijection obtained by sewing after subdivision,
without a supplied boundary comparison (BHPW l.597–620). -/
def circleEquiv : BoundaryCycles (refinedNext p s r n) ≃
    BoundaryCycles (sewnNext p s r) :=
  (BoundaryCycles.congr _ _ (Equiv.refl _) (refinedNext_eq p s r n hn)).trans
    (RegularSubdivision.circleEquiv (sewnNext p s r) n)

/-- Every subdivided piece retains the boundary circle of its original
segment, even when the circle crosses a sewn interval (BHPW l.597–620). -/
@[simp] theorem circleEquiv_mk (x : RegularSubdivision.Segment n) :
    circleEquiv p s r n hn ⟦x⟧ = ⟦x.1⟧ := rfl

end ExoticS4.Gl2.Blanchet.SewingSubdivision
