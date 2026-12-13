module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlattenOutputWeb
public import ExoticS4.Lib.Gl2.Blanchet.WebPrefoamIso

/-!
# Ordered output corner incidence after flattening

The actual regular-edge comparison retains every outgoing and incoming
ordered binding side, and therefore the entire output corner successor
(BHPW Figure 1, l.478–487, 616–627; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)
  (m : (red : Bool) → RegularPiece F red (D.sewing red).circleLeft
    (D.sewing red).marksLeft → ℕ)
  (n : (red : Bool) → RegularPiece G red (D.sewing red).circleRight
    (D.sewing red).marksRight → ℕ)
  (hm : ∀ red i, m red ((D.sewing red).intervalLeft i) = 0)
  (hn : ∀ red i, n red ((D.sewing red).intervalRight i) = 0)

/-- Continued ordered sides retain their actual external interfaces
under flattening (BHPW Figure 1, l.478–487, 616–620). -/
theorem flatten_externalSideEquiv (red b : Bool) :
    (D.flatten m n hm hn).externalSideEquiv red b = D.externalSideEquiv red b := by
  apply Equiv.ext
  rintro (x | x) <;> rfl

/-- The outgoing ordered side uses its actual initial regular interface
(BHPW Figure 1, l.478–487, 616–620). -/
theorem initialSideEquiv_external (red : Bool) (s : D.OpenContinuedBinding × FacetSide red) :
    D.initialSideEquiv red s =
      D.regularInitialEquiv red ((D.externalSideEquiv red true).symm s) := rfl

/-- The incoming ordered side uses its actual terminal regular interface
(BHPW Figure 1, l.478–487, 616–620). -/
theorem terminalSideEquiv_external (red : Bool) (s : D.OpenContinuedBinding × FacetSide red) :
    D.terminalSideEquiv red s =
      D.regularTerminalEquiv red ((D.externalSideEquiv red false).symm s) := rfl

/-- Outgoing ordered sides retain their actual maximal regular intervals
(BHPW Figure 1, l.478–487, 616–620). -/
theorem flatten_initialSideEquiv (red : Bool) (s : D.OpenContinuedBinding × FacetSide red) :
    (D.sewing red).flattenRegularInitialEquiv (m red) (n red) (hm red) (hn red)
      (D.initialSideEquiv red s) = (D.flatten m n hm hn).initialSideEquiv red s :=
  (congrArg ((D.sewing red).flattenRegularInitialEquiv (m red) (n red) (hm red) (hn red))
    (D.initialSideEquiv_external red s)).trans
    ((D.flatten_regularInitialEquiv m n hm hn red _).trans
      ((congrArg (fun e => (D.flatten m n hm hn).regularInitialEquiv red (e.symm s))
        (D.flatten_externalSideEquiv m n hm hn red true)).symm.trans
          ((D.flatten m n hm hn).initialSideEquiv_external red s).symm))

/-- Incoming ordered sides retain their actual terminal interfaces
(BHPW Figure 1, l.478–487, 616–620). -/
theorem flatten_terminalSideEquiv (red : Bool) (s : D.OpenContinuedBinding × FacetSide red) :
    (D.sewing red).flattenRegularTerminalEquiv (m red) (n red) (hm red) (hn red)
      (D.terminalSideEquiv red s) = (D.flatten m n hm hn).terminalSideEquiv red s :=
  (congrArg ((D.sewing red).flattenRegularTerminalEquiv (m red) (n red) (hm red) (hn red))
    (D.terminalSideEquiv_external red s)).trans
    ((D.flatten_regularTerminalEquiv m n hm hn red _).trans
      ((congrArg (fun e => (D.flatten m n hm hn).regularTerminalEquiv red (e.symm s))
        (D.flatten_externalSideEquiv m n hm hn red false)).symm.trans
          ((D.flatten m n hm hn).terminalSideEquiv_external red s).symm))

/-- The actual output edge comparison at a fixed color
(BHPW Figure 1, l.478–487). -/
def flattenColoredEdgeEquiv (red : Bool) :
    {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red} ≃
      {e : (D.flatten m n hm hn).outputWeb.Edge //
        (D.flatten m n hm hn).outputWeb.redEdge e = red} :=
  (D.flattenOutputEdgeEquiv m n hm hn).subtypeEquiv (fun _ => Iff.rfl)

/-- The actual outgoing edge at every ordered binding side is preserved
(BHPW Figure 1, l.478–487, 616–620). -/
theorem flatten_outputEdgeAfter (red : Bool) (s : D.OpenContinuedBinding × FacetSide red) :
    D.flattenColoredEdgeEquiv m n hm hn red (D.outputEdgeAfterEquiv red s) =
      (D.flatten m n hm hn).outputEdgeAfterEquiv red s := by
  apply Subtype.ext
  exact congrArg (fun a => (⟨red, a⟩ : (D.flatten m n hm hn).outputWeb.Edge))
    (D.flatten_initialSideEquiv m n hm hn red s)

/-- Recovering a maximal interval from its terminal interface commutes
with the constructed refinement comparison (BHPW l.616–620). -/
theorem flatten_regularEndpoints_inverse (red : Bool) (t : (D.sewing red).RegularTerminal) :
    (D.sewing red).flattenRegularInitialEquiv (m red) (n red) (hm red) (hn red)
      ((D.sewing red).regularEndpoints.symm t) =
    ((D.flatten m n hm hn).sewing red).regularEndpoints.symm
      ((D.sewing red).flattenRegularTerminalEquiv (m red) (n red) (hm red) (hn red) t) :=
  ((D.flatten m n hm hn).sewing red).regularEndpoints.injective
    (((D.sewing red).flatten_regularEndpoints (m red) (n red) (hm red) (hn red)
      ((D.sewing red).regularEndpoints.symm t)).symm.trans
      ((congrArg ((D.sewing red).flattenRegularTerminalEquiv (m red) (n red) (hm red) (hn red))
        ((D.sewing red).regularEndpoints.apply_symm_apply t)).trans
        (((D.flatten m n hm hn).sewing red).regularEndpoints.apply_symm_apply _).symm))

/-- The actual incoming edge at every ordered binding side is preserved
(BHPW Figure 1, l.478–487, 616–620). -/
theorem flatten_outputEdgeBefore (red : Bool) (s : D.OpenContinuedBinding × FacetSide red) :
    D.flattenColoredEdgeEquiv m n hm hn red (D.outputEdgeBeforeEquiv red s) =
      (D.flatten m n hm hn).outputEdgeBeforeEquiv red s := by
  apply Subtype.ext
  exact congrArg (fun a => (⟨red, a⟩ : (D.flatten m n hm hn).outputWeb.Edge))
    ((D.flatten_regularEndpoints_inverse m n hm hn red (D.terminalSideEquiv red s)).trans
      (congrArg (((D.flatten m n hm hn).sewing red).regularEndpoints.symm)
        (D.flatten_terminalSideEquiv m n hm hn red s)))

/-- The inverse incoming-edge parametrization retains the same ordered
binding side (BHPW Figure 1, l.478–487, 616–620). -/
theorem flatten_outputEdgeBefore_symm (red : Bool)
    (e : {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red}) :
    (D.outputEdgeBeforeEquiv red).symm e =
      ((D.flatten m n hm hn).outputEdgeBeforeEquiv red).symm
        (D.flattenColoredEdgeEquiv m n hm hn red e) := by
  have h := D.flatten_outputEdgeBefore m n hm hn red ((D.outputEdgeBeforeEquiv red).symm e)
  simp only [Equiv.apply_symm_apply] at h
  exact (Equiv.eq_symm_apply _).mpr h.symm

/-- Ordered open binding sides and actual regular edges are transported
by the constructed incidence maps (BHPW Figure 1, l.478–487, 616–627). -/
def flattenOutputSegmentEquiv (red : Bool) :
    D.outputIntervals.Segment red ≃ (D.flatten m n hm hn).outputIntervals.Segment red :=
  Equiv.sumCongr (Equiv.refl _) (D.flattenColoredEdgeEquiv m n hm hn red)

/-- The actual output corner successor is conjugate under flattening
(BHPW Figure 1, l.478–487, 616–627). -/
theorem flatten_outputCorners_next (red : Bool) (a : D.outputIntervals.Segment red) :
    D.flattenOutputSegmentEquiv m n hm hn red ((D.outputCorners red).next a) =
      ((D.flatten m n hm hn).outputCorners red).next
        (D.flattenOutputSegmentEquiv m n hm hn red a) := by
  cases a with
  | inl s => exact congrArg Sum.inr (D.flatten_outputEdgeAfter m n hm hn red s)
  | inr e => exact congrArg Sum.inl (D.flatten_outputEdgeBefore_symm m n hm hn red e)

/-- Flattening constructs the complete actual output incidence
isomorphism, retaining cyclic flags, ordered binding endpoints and the
entire corner permutation (BHPW Figure 1, l.478–487, 616–627). -/
def flattenOutputIncidenceIso (h : D.Compatible) :
    WebPrefoam.IncidenceIso (D.webPrefoam h)
      ((D.flatten m n hm hn).webPrefoam (D.flatten_compatible m n hm hn h)) where
  web := D.flattenOutputWebIso m n hm hn
  red_edge := D.flattenOutputWebIso_redEdge m n hm hn
  red_circle := D.flattenOutputWebIso_redCircle m n hm hn
  interval := Equiv.refl _
  endpoint _ _ := rfl
  bindingCircle := Equiv.refl _
  next := D.flatten_outputCorners_next m n hm hn

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
