module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementarySewing
public import ExoticS4.Lib.Gl2.Blanchet.MarkedOrderedFlagTransport
public import ExoticS4.Lib.Gl2.Blanchet.RegularIntervalEndpoints

/-!
# Oriented complementary interval flags on both actual boundaries

Identify the original trivalent ends and regular ports of every complete
coarsened complementary selection. Reflection reverses the direction;
the arbitrary closing prefoam retains the original output cyclic order
(BHPW Figure 1, l.478–487, (2.19)–(2.20), l.616–627, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- The original supported piece at either oriented complementary
interval end (BHPW l.616–627, 774). -/
def complementaryEndSupport (a : D.ComplementaryInterval red) (b : Bool) :
    Piece (D.ComplementaryRegular red) :=
  if b then (endpoints (D.complementaryInputNext red) (D.ComplementaryRegular red) a).val
  else a.val

/-- The actual original piece at an oriented complementary interval
end, before reflection or coarsening (BHPW l.616–627, 774). -/
abbrev complementaryEndPiece (a : D.ComplementaryInterval red) (b : Bool) :=
  intervalEndPiece G red (D.sewing red).circleRight (D.sewing red).marksRight
    (D.ComplementaryRegular red) (fun _ hx => hx.1) a b

/-- The actual coarsened exterior endpoint is the reflection of the
opposite original complementary endpoint (BHPW l.621–627, 774). -/
theorem complementaryExteriorSelection_endpoint (a : D.ComplementaryInterval red) (b : Bool) :
    endpoint G.reverse red (D.complementaryExteriorCircle red)
      (D.complementaryExteriorCoarsenedMarks red) (D.complementaryExteriorSelection red a) b =
      (endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight
        (D.complementaryEndPiece red a (!b)) (!b)).map (fun e => (e.1, !e.2)) := by
  cases b
  · rw [D.complementaryExteriorSelection_initial_endpoint]
    exact D.complementaryReverse_endpoint red
      (endpoints (D.complementaryInputNext red) (D.ComplementaryRegular red) a).val false
  · rw [D.complementaryExteriorSelection_terminal_endpoint, D.complementaryReverse_endpoints]
    exact D.complementaryReverse_endpoint red a.val true

/-- The actual coarsened closing endpoint is the original output
endpoint at the corresponding complementary piece (BHPW l.616–627, 774). -/
theorem complementaryClosingSelection_endpoint (a : D.ComplementaryInterval red) (b : Bool) :
    endpoint H red (D.complementaryClosingCircle h H red)
      (D.complementaryClosingCoarsenedMarks h H red) (D.complementaryClosingSelection h H red a)
      b =
      endpoint (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        ⟨(D.complementaryPieceEquiv h red (D.complementaryEndSupport red a b)).val,
          D.complementaryOutput_regular h red _⟩ b := by
  cases b
  · rw [D.complementaryClosingSelection_initial_endpoint]
    exact (congrArg (fun x : RegularPiece H red (D.subdivisionCircle red)
      (D.subdivisionMarks red) => endpoint H red (D.subdivisionCircle red)
        (D.subdivisionMarks red) x false)
      (Subtype.ext (D.complementaryTestEquiv_val h H red a.val))).trans
        (D.complementaryTestPiece_endpoint h H red a.val false)
  · rw [D.complementaryClosingSelection_terminal_endpoint]
    exact (congrArg (fun x : RegularPiece H red (D.subdivisionCircle red)
      (D.subdivisionMarks red) => endpoint H red (D.subdivisionCircle red)
        (D.subdivisionMarks red) x true)
      (Subtype.ext ((congrArg (fun t : Terminal (D.complementaryTestNext H red)
        (D.ComplementaryTestRegular h H red) => t.val.val)
        (endpoints_transport (D.complementaryInputNext red) (D.complementaryTestNext H red)
          (D.ComplementaryRegular red) (D.ComplementaryTestRegular h H red)
          (D.complementaryTestEquiv h H red)
          (D.complementaryTestEquiv_adjacency h H red) a).symm).trans
            (D.complementaryTestEquiv_val h H red
              (endpoints (D.complementaryInputNext red)
                (D.ComplementaryRegular red) a).val)))).trans
      (D.complementaryTestPiece_endpoint h H red
        (endpoints (D.complementaryInputNext red) (D.ComplementaryRegular red) a).val true)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
