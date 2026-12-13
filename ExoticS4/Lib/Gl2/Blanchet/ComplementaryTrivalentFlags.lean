module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryIntervalFlags

/-!
# Constructing the common complementary trivalent flags

The unsewn exterior vertices supply the common vertices. Each of their
three original flags selects its actual maximal complementary interval;
reflection reverses its end and the closing occurrence retains its
original cyclic slot (BHPW Figure 1, l.478–487, l.616–627, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Every original external end lies in the actual complementary
support (BHPW Figure 1, l.478–487, 616–627). -/
def complementaryFlagSupport (e : {e : V.Edge // V.redEdge e = red}) (b : Bool)
    (hv : V.toClosedWeb.incident (e.val, b) ∉ Set.range D.vertexRight) :
    Piece (D.ComplementaryRegular red) :=
  ⟨(flagPiece G red (D.sewing red).circleRight (D.sewing red).marksRight e b).val,
    (flagPiece G red (D.sewing red).circleRight (D.sewing red).marksRight e b).property,
    fun ⟨a, ha⟩ => hv ((D.selectedRight_iff red
      (endpoint_flagPiece G red (D.sewing red).circleRight (D.sewing red).marksRight e b)).mp
        ⟨a, Subtype.ext ha⟩)⟩

/-- The maximal complementary interval incident to an original
external trivalent end (BHPW Figure 1, l.478–487, 616–627, 774). -/
def complementaryFlagInterval (e : {e : V.Edge // V.redEdge e = red}) (b : Bool)
    (hv : V.toClosedWeb.incident (e.val, b) ∉ Set.range D.vertexRight) :
    D.ComplementaryInterval red :=
  intervalAtEndpoint G red (D.sewing red).circleRight (D.sewing red).marksRight
    (D.ComplementaryRegular red) (fun _ hx => hx.1)
    (D.complementaryFlagSupport red e b hv) b (e.val, b)
    (endpoint_flagPiece G red (D.sewing red).circleRight (D.sewing red).marksRight e b)

/-- The chosen complementary interval retains the entire original
flag piece, including its actual position (BHPW l.478–487, 616–627). -/
theorem complementaryFlagInterval_piece (e : {e : V.Edge // V.redEdge e = red}) (b : Bool)
    (hv : V.toClosedWeb.incident (e.val, b) ∉ Set.range D.vertexRight) :
    D.complementaryEndPiece red (D.complementaryFlagInterval red e b hv) b =
      flagPiece G red (D.sewing red).circleRight (D.sewing red).marksRight e b :=
  intervalAtEndpoint_piece G red (D.sewing red).circleRight (D.sewing red).marksRight
    (D.ComplementaryRegular red) (fun _ hx => hx.1) (D.complementaryFlagSupport red e b hv) b
    (e.val, b) (endpoint_flagPiece G red (D.sewing red).circleRight (D.sewing red).marksRight e b)

/-- Its actual coarsened reflected occurrence has the original edge
end with the opposite induced direction (BHPW l.478–487, 621–627). -/
theorem complementaryExteriorSelection_flag (e : {e : V.Edge // V.redEdge e = red}) (b : Bool)
    (hv : V.toClosedWeb.incident (e.val, b) ∉ Set.range D.vertexRight) :
    endpoint G.reverse red (D.complementaryExteriorCircle red)
      (D.complementaryExteriorCoarsenedMarks red)
      (D.complementaryExteriorSelection red (D.complementaryFlagInterval red e b hv)) (!b) =
      some (e.val, !b) := by
  rw [D.complementaryExteriorSelection_endpoint, Bool.not_not,
    D.complementaryFlagInterval_piece, endpoint_flagPiece, Option.map_some]

/-- Supported original end pieces agree with their regular-piece
coordinates (BHPW l.616–627, 774). -/
theorem complementaryEndSupport_piece (a : D.ComplementaryInterval red) (b : Bool) :
    (D.complementaryInputEquiv red (D.complementaryEndSupport red a b)).val =
      D.complementaryEndPiece red a b := by
  cases b <;> rfl

/-- The closing occurrence of each common flag is the exact original
cyclically ordered flag of the actual output web (BHPW l.478–487, 616–627). -/
theorem complementaryClosingSelection_flag (e : {e : V.Edge // V.redEdge e = red}) (b : Bool)
    (hv : V.toClosedWeb.incident (e.val, b) ∉ Set.range D.vertexRight) :
    endpoint H red (D.complementaryClosingCircle h H red)
      (D.complementaryClosingCoarsenedMarks h H red)
      (D.complementaryClosingSelection h H red (D.complementaryFlagInterval red e b hv)) b =
      some (D.outputWeb.ends (D.externalFlagEquiv.symm ⟨red, b, .inr ⟨e, hv⟩⟩)) := by
  rw [D.complementaryClosingSelection_endpoint]
  exact D.residualRight_endpoint_flag red h
    (D.complementaryInputEquiv red
      (D.complementaryEndSupport red (D.complementaryFlagInterval red e b hv) b)) b ⟨e, hv⟩
    (by rw [D.complementaryEndSupport_piece, D.complementaryFlagInterval_piece, endpoint_flagPiece])

/-- Every trivalent endpoint in the complementary support is an
unsewn original exterior vertex (BHPW l.478–487, 616–627). -/
theorem complementaryEnd_external (a : D.ComplementaryInterval red) (b : Bool)
    (e : V.Edge × Bool)
    (hx : endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight
      (D.complementaryEndPiece red a b) b = some e) :
    V.toClosedWeb.incident e ∉ Set.range D.vertexRight :=
  D.endpointRight_external red
    (D.complementaryInputEquiv red (D.complementaryEndSupport red a b)).val
    (D.complementaryInputEquiv red (D.complementaryEndSupport red a b)).property b e
    ((congrArg (fun x => endpoint G red (D.sewing red).circleRight
      (D.sewing red).marksRight x b) (D.complementaryEndSupport_piece red a b)).trans hx)

/-- The interval chosen at a trivalent end is the original maximal
complementary interval, rather than merely one on the same component
(BHPW l.616–627, 774). -/
theorem complementaryFlagInterval_unique (a : D.ComplementaryInterval red) (b : Bool)
    (e : {e : V.Edge // V.redEdge e = red})
    (hv : V.toClosedWeb.incident (e.val, b) ∉ Set.range D.vertexRight)
    (hx : endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight
      (D.complementaryEndPiece red a b) b = some (e.val, b)) :
    a = D.complementaryFlagInterval red e b hv :=
  intervalEndPiece_injective G red (D.sewing red).circleRight (D.sewing red).marksRight
    (D.ComplementaryRegular red) (fun _ hx => hx.1) b
    ((eq_flagPiece G red _ _ e b hx).trans (D.complementaryFlagInterval_piece red e b hv).symm)

/-- The arbitrary closing occurrence retains exactly the same regular
ports as the original complementary interval end (BHPW l.616–627, 774). -/
theorem complementaryClosingSelection_port_iff (a : D.ComplementaryInterval red) (b : Bool) :
    endpoint H red (D.complementaryClosingCircle h H red)
      (D.complementaryClosingCoarsenedMarks h H red) (D.complementaryClosingSelection h H red a)
      b = none ↔
    endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight
      (D.complementaryEndPiece red a b) b = none := by
  rw [D.complementaryClosingSelection_endpoint]
  exact (D.residualRight_endpoint_none_iff h red
    (D.complementaryInputEquiv red (D.complementaryEndSupport red a b)) b).trans
      ((congrArg (fun x => endpoint G red (D.sewing red).circleRight
        (D.sewing red).marksRight x b = none) (D.complementaryEndSupport_piece red a b)).to_iff)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
