module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionPositions

/-!
# Regular marked boundary transport between different fillings

The regular edge and circle coordinates, their adjacency and their web
endpoints depend on the marked web rather than on the filling's binding
interval matching. This permits an arbitrary actual closing prefoam in
the complementary construction (BHPW l.616–627, 728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F H : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)

/-- Finite ordered sides (BHPW Figure 1, l.478–487). -/
local instance fillingSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite first corner segments (BHPW l.616–620). -/
local instance fillingLeftCornerFintype : Fintype (F.intervals.Segment red) := Fintype.ofFinite _
/-- Finite second corner segments (BHPW l.616–620). -/
local instance fillingRightCornerFintype : Fintype (H.intervals.Segment red) := Fintype.ofFinite _

/-- Equality of actual regular pieces is equality of their component
and finite oriented position (BHPW l.616–620). -/
theorem position_val_eq_iff
    (x y : (r : Regular red circle) × Fin (n r + 1)) :
    ((regularPieceEquiv F red circle n).symm x).val =
        ((regularPieceEquiv F red circle n).symm y).val ↔ x = y :=
  Subtype.ext_iff.symm.trans (regularPieceEquiv F red circle n).symm.injective.eq_iff

/-- Oriented adjacency between regular pieces is independent of the
binding matching of the filling (BHPW l.616–620, 774). -/
theorem position_adjacency_independent
    (r : Regular red circle) (i : Fin (n r + 1))
    (y : (r : Regular red circle) × Fin (n r + 1)) :
    next F red circle n ((regularPieceEquiv F red circle n).symm ⟨r, i⟩).val =
        ((regularPieceEquiv F red circle n).symm y).val ↔
      next H red circle n ((regularPieceEquiv H red circle n).symm ⟨r, i⟩).val =
        ((regularPieceEquiv H red circle n).symm y).val := by
  by_cases hi : i.val < n r
  · rw [next_position F red circle n r i hi, next_position H red circle n r i hi,
      position_val_eq_iff, position_val_eq_iff]
  · have hilast : i = Fin.last (n r) := Fin.ext (show i.val = n r from by omega)
    cases r with
    | inl e =>
      exact iff_of_false
        (fun hh => next_edge_last_not_regular F red circle n e
          (hilast ▸ hh.symm ▸ ((regularPieceEquiv F red circle n).symm y).property))
        (fun hh => next_edge_last_not_regular H red circle n e
          (hilast ▸ hh.symm ▸ ((regularPieceEquiv H red circle n).symm y).property))
    | inr c =>
      rw [hilast, next_circle_last, next_circle_last, position_val_eq_iff, position_val_eq_iff]

/-- Transport regular coordinates between arbitrary fillings of the
same marked web (BHPW l.616–627, 774). -/
def regularFillingEquiv : RegularPiece F red circle n ≃ RegularPiece H red circle n :=
  (regularPieceEquiv F red circle n).trans (regularPieceEquiv H red circle n).symm

/-- This transport retains every regular adjacency, regardless of the
two binding interval matchings (BHPW l.616–627, 774). -/
theorem regularFillingEquiv_adjacency (x y : RegularPiece F red circle n) :
    next F red circle n x.val = y.val ↔
      next H red circle n (regularFillingEquiv F H red circle n x).val =
        (regularFillingEquiv F H red circle n y).val := by
  change next F red circle n x.val = y.val ↔
    next H red circle n
      ((regularPieceEquiv H red circle n).symm (regularPieceEquiv F red circle n x)).val =
      ((regularPieceEquiv H red circle n).symm (regularPieceEquiv F red circle n y)).val
  simpa only [Sigma.eta, Equiv.symm_apply_apply] using
    position_adjacency_independent F H red circle n
    (regularPieceEquiv F red circle n x).1 (regularPieceEquiv F red circle n x).2
    (regularPieceEquiv F red circle n y)

/-- Transport does not alter which endpoints are original trivalent
web ends and which are regular marked points (BHPW l.616–627, 774). -/
theorem regularFillingEquiv_endpoint (x : RegularPiece F red circle n) (b : Bool) :
    endpoint H red circle n (regularFillingEquiv F H red circle n x) b =
      endpoint F red circle n x b := by
  rcases x with ⟨⟨((s | e) | c), i⟩, hx⟩
  · exact False.elim hx
  · rfl
  · rfl

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
