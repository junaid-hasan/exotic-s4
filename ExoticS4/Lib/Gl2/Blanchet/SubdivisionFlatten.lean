module

public import ExoticS4.Lib.Gl2.Blanchet.SubdivisionFlattenPositions
public import ExoticS4.Lib.Gl2.Blanchet.BoundaryCycleEquiv

/-!
# Flattening nested oriented boundary subdivisions

Concatenating the finite positions conjugates the actual boundary
successors. In particular, a nested subdivision and the single computed
marking have the same actual oriented boundary circles
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularSubdivision

variable {A : Type} (n : A → ℕ) (m : Segment n → ℕ)

/-- Flatten all actual original segment occurrences, retaining each
original segment label (BHPW (2.19), l.616–620). -/
def flatten : Segment m ≃ Segment (flattenCount n m) where
  toFun x := ⟨x.1.1, flattenPosition n m x.1.1 ⟨x.1.2, x.2⟩⟩
  invFun x := let y := (flattenPosition n m x.1).symm x.2; ⟨⟨x.1, y.1⟩, y.2⟩
  left_inv x := by
    rcases x with ⟨⟨a, i⟩, j⟩
    exact congrArg (fun y : ((i : Fin (n a + 1)) × Fin (m ⟨a, i⟩ + 1)) =>
      (⟨⟨a, y.1⟩, y.2⟩ : Segment m)) ((flattenPosition n m a).symm_apply_apply ⟨i, j⟩)
  right_inv x := by
    rcases x with ⟨a, i⟩
    exact congrArg (fun y => (⟨a, y⟩ : Segment (flattenCount n m)))
      ((flattenPosition n m a).apply_symm_apply i)

/-- Flattening retains the original boundary segment
(BHPW (2.19), l.616–620). -/
@[simp] theorem flatten_component (x : Segment m) :
    (flatten n m x).1 = x.1.1 := rfl

/-- The nested initial piece is the flattened initial piece
(BHPW (2.19), l.616–620). -/
theorem flatten_first (a : A) :
    flatten n m (first m (first n a)) = first (flattenCount n m) a :=
  congrArg (Sigma.mk a) (flattenPosition_zero n m a)

/-- The nested terminal piece is the flattened terminal piece
(BHPW (2.19), l.616–620). -/
@[simp] theorem flatten_last (a : A) :
    flatten n m ⟨⟨a, Fin.last (n a)⟩, Fin.last (m ⟨a, Fin.last (n a)⟩)⟩ =
      ⟨a, Fin.last (flattenCount n m a)⟩ :=
  congrArg (Sigma.mk a) (flattenPosition_last n m a)

variable [Fintype A] (p : Equiv.Perm A)

/-- A pair of successive finite positions is an actual oriented
boundary step (BHPW (2.19), l.616–620). -/
theorem next_eq_of_succ (a : A) (i j : Fin (n a + 1)) (h : j.val = i.val + 1) :
    next p n ⟨a, i⟩ = ⟨a, j⟩ :=
  (next_of_lt p n a i (by omega)).trans
    (congrArg (Sigma.mk a) (Fin.ext h.symm))

variable [Fintype (Segment n)]

/-- Concatenation conjugates the actual nested and flattened oriented
boundary successors (BHPW (2.19), l.616–620). -/
theorem flatten_next (x : Segment m) :
    flatten n m (next (next p n) m x) =
      next p (flattenCount n m) (flatten n m x) := by
  rcases x with ⟨⟨a, i⟩, j⟩
  by_cases hj : j.val < m ⟨a, i⟩
  · rw [next_of_lt (next p n) m ⟨a, i⟩ j hj]
    exact (next_eq_of_succ (flattenCount n m) p a _ _
      (flattenPosition_inner_succ n m a i j hj)).symm
  · have he : j = Fin.last (m ⟨a, i⟩) := Fin.ext (show j.val = m ⟨a, i⟩ from by omega)
    subst j
    rw [next_last]
    by_cases hi : i.val < n a
    · rw [next_of_lt p n a i hi]
      exact (next_eq_of_succ (flattenCount n m) p a _ _
        (flattenPosition_outer_succ n m a i hi)).symm
    · have he : i = Fin.last (n a) := Fin.ext (show i.val = n a from by omega)
      subst i
      simp only [next_last, flatten_first, flatten_last]

/-- Actual boundary circles are identified by concatenating their
nested finite positions (BHPW (2.19), l.616–620). -/
def flattenCircleEquiv : BoundaryCycles (next (next p n) m) ≃
    BoundaryCycles (next p (flattenCount n m)) :=
  BoundaryCycles.congr _ _ (flatten n m) (flatten_next n m p)

/-- The boundary-circle comparison uses the explicit flattened piece
(BHPW (2.19), l.616–620). -/
@[simp] theorem flattenCircleEquiv_mk (x : Segment m) :
    flattenCircleEquiv n m p ⟦x⟧ = ⟦flatten n m x⟧ := rfl

/-- Forgetting nested marks successively or after flattening gives
exactly the same original circle (BHPW (2.19), l.616–620). -/
theorem flattenCircleEquiv_original (c : BoundaryCycles (next (next p n) m)) :
    circleEquiv p (flattenCount n m) (flattenCircleEquiv n m p c) =
      circleEquiv p n (circleEquiv (next p n) m c) :=
  Quotient.inductionOn c (fun _ => rfl)

end ExoticS4.Gl2.Blanchet.RegularSubdivision
