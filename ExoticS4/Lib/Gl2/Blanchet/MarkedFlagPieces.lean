module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionPositions
public import ExoticS4.Lib.Gl2.Blanchet.MarkedRegularEndpoints

/-!
# Unique marked pieces at ordered trivalent flags

Each original oriented edge end determines exactly one marked piece,
independently of all interior marks (BHPW Figure 1, l.478–487,
(2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)

/-- The first or last marked piece incident to a specified original
oriented edge end (BHPW Figure 1, l.478–487, 616–620). -/
def flagPiece (e : {e : W.Edge // W.redEdge e = red}) (b : Bool) :
    RegularPiece F red circle n :=
  (regularPieceEquiv F red circle n).symm
    ⟨.inl e, if b then Fin.last (n (.inl e)) else 0⟩

/-- The constructed piece has the entire specified oriented endpoint
(BHPW Figure 1, l.478–487, 616–620). -/
@[simp] theorem endpoint_flagPiece (e : {e : W.Edge // W.redEdge e = red}) (b : Bool) :
    endpoint F red circle n (flagPiece F red circle n e b) b = some (e.val, b) := by
  cases b <;> simp [flagPiece, endpoint]

/-- Any piece meeting that endpoint is precisely the constructed one
(BHPW Figure 1, l.478–487, 616–620). -/
theorem eq_flagPiece {x : RegularPiece F red circle n}
    (e : {e : W.Edge // W.redEdge e = red}) (b : Bool)
    (hx : endpoint F red circle n x b = some (e.val, b)) :
    x = flagPiece F red circle n e b :=
  (endpoint_injective F red circle n hx (endpoint_flagPiece F red circle n e b)).1

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
