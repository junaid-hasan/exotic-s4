module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedWebIncidence
public import ExoticS4.Lib.Gl2.Blanchet.MarkedRegularAdjacency

/-!
# Positions in marked regular edges and circles

Separate each marked regular piece into its actual regular component and
its finite oriented position. Binding sides are excluded
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)

/-- Actual marked regular pieces are exactly finite oriented positions
on regular edges and unselected regular circles
(BHPW (2.19), l.616–620). -/
def regularPieceEquiv :
    RegularPiece F red circle n ≃ ((r : Regular red circle) × Fin (n r + 1)) where
  toFun x := match x with
    | ⟨⟨.inl (.inl _), _⟩, h⟩ => False.elim h
    | ⟨⟨.inl (.inr e), i⟩, _⟩ => ⟨.inl e, i⟩
    | ⟨⟨.inr c, i⟩, _⟩ => ⟨.inr c, i⟩
  invFun x := match x with
    | ⟨.inl e, i⟩ => ⟨⟨.inl (.inr e), i⟩, trivial⟩
    | ⟨.inr c, i⟩ => ⟨⟨.inr c, i⟩, trivial⟩
  left_inv x := by
    rcases x with ⟨⟨((s | e) | c), i⟩, h⟩ <;> first | exact False.elim h | rfl
  right_inv x := by
    rcases x with ⟨e | c, i⟩ <;> rfl

/-- An edge position is its original marked regular occurrence
(BHPW (2.19), l.616–620). -/
@[simp] theorem regularPieceEquiv_symm_edge
    (e : {e : W.Edge // W.redEdge e = red}) (i : Fin (n (.inl e) + 1)) :
    (regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩ =
      ⟨⟨.inl (.inr e), i⟩, trivial⟩ := rfl

/-- A circle position is its original marked regular occurrence
(BHPW (2.19), l.616–620). -/
@[simp] theorem regularPieceEquiv_symm_circle
    (c : UnselectedCircle red circle) (i : Fin (n (.inr c) + 1)) :
    (regularPieceEquiv F red circle n).symm ⟨.inr c, i⟩ =
      ⟨⟨.inr c, i⟩, trivial⟩ := rfl

/-- Ordered sides are finite (BHPW Figure 1, l.478–487). -/
local instance positionsSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Original corner segments are finite (BHPW l.616–620). -/
local instance positionsCornerFintype : Fintype (F.intervals.Segment red) := Fintype.ofFinite _

/-- Unselected regular circles are finite (BHPW l.616–620). -/
local instance positionsCircleFintype : Fintype (UnselectedCircle red circle) := Fintype.ofFinite _

/-- Every internal marked position follows the actual boundary
successor (BHPW (2.19), l.616–620). -/
theorem next_position (r : Regular red circle) (i : Fin (n r + 1)) (hi : i.val < n r) :
    next F red circle n ((regularPieceEquiv F red circle n).symm ⟨r, i⟩).val =
      ((regularPieceEquiv F red circle n).symm ⟨r, ⟨i.val + 1, by omega⟩⟩).val := by
  cases r with
  | inl e =>
    exact RegularSubdivision.next_of_lt (baseNext F red circle) (count F red circle n)
      (.inl (.inr e)) i hi
  | inr c =>
    exact RegularSubdivision.next_of_lt (baseNext F red circle) (count F red circle n)
      (.inr c) i hi

/-- The last piece of a circle is followed by its first piece
(BHPW (2.19), l.616–620). -/
theorem next_circle_last (c : UnselectedCircle red circle) :
    next F red circle n
      ((regularPieceEquiv F red circle n).symm ⟨.inr c, Fin.last (n (.inr c))⟩).val =
      ((regularPieceEquiv F red circle n).symm ⟨.inr c, 0⟩).val :=
  RegularSubdivision.next_last (baseNext F red circle) (count F red circle n) (.inr c)

/-- After the final edge piece one reaches a binding side, rather than
another regular piece (BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
theorem next_edge_last_not_regular (e : {e : W.Edge // W.redEdge e = red}) :
    ¬ IsRegular F red circle n (next F red circle n
      ((regularPieceEquiv F red circle n).symm ⟨.inl e, Fin.last (n (.inl e))⟩).val) := by
  rw [show next F red circle n
    ((regularPieceEquiv F red circle n).symm ⟨.inl e, Fin.last (n (.inl e))⟩).val =
      RegularSubdivision.first (count F red circle n) (.inl ((F.corners red).next (.inr e))) from
        RegularSubdivision.next_last (baseNext F red circle) (count F red circle n) (.inl (.inr e))]
  exact not_regular_next_edge F red circle n e

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
