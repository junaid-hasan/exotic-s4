module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryRegularEndpoints
public import ExoticS4.Lib.Gl2.Blanchet.MarkedOriginalIntervals

/-!
# Initial intervals in the complementary output

The complete piece bijection preserves the property of being the first
piece of a maximal regular interval. It gives the original edge labels
of the second complementary output. Identifying the terminal end of the
same edge still requires cross-port adjacency
(BHPW l.478–487, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Original maximal regular intervals give actual initial intervals
in the second complementary sewing (BHPW l.616–627, 774). -/
def complementaryInitial :
    Initial (next F red (D.sewing red).circleLeft (D.sewing red).marksLeft)
        (IsRegular F red (D.sewing red).circleLeft (D.sewing red).marksLeft) ↪
      (D.complementaryMarkedSewing h H red).RegularInitial where
  toFun x := ⟨D.complementaryInputPieceEquiv h H red (.inl x.val),
    fun hx => x.property ((D.complementaryInputPiece_prev_regular_iff h H red x.val).mp hx)⟩
  inj' _ _ he := Subtype.ext (Sum.inl.inj
    ((D.complementaryInputPieceEquiv h H red).injective (congrArg Subtype.val he)))

/-- Every actual initial interval is recovered from the original
input; restored whole circles cannot create an interval end
(BHPW l.430–432, 616–627, 774). -/
theorem complementaryInitial_surjective : Function.Surjective (D.complementaryInitial h H red) := by
  rintro ⟨y, hy⟩
  obtain ⟨x | c, rfl⟩ := (D.complementaryInputPieceEquiv h H red).surjective y
  · exact ⟨⟨x, fun hx => hy ((D.complementaryInputPiece_prev_regular_iff h H red x).mpr hx)⟩,
      rfl⟩
  · have hp : (D.complementaryMarkedSewing h H red).remainingNext.symm
        (D.complementaryInputPieceEquiv h H red (.inr c)).val =
      (D.complementaryInputPieceEquiv h H red (.inr c)).val :=
        (Equiv.symm_apply_eq _).mpr (D.complementaryCircle_next h H red c).symm
    exact False.elim (hy ((congrArg (D.complementaryMarkedSewing h H red).IsRegular hp).mpr
      (D.complementaryInputPieceEquiv h H red (.inr c)).property))

/-- Initial maximal intervals of the actual second sewing correspond
bijectively to those of the original marked input
(BHPW l.616–627, 774). -/
def complementaryInitialEquiv :
    Initial (next F red (D.sewing red).circleLeft (D.sewing red).marksLeft)
        (IsRegular F red (D.sewing red).circleLeft (D.sewing red).marksLeft) ≃
      (D.complementaryMarkedSewing h H red).RegularInitial :=
  Equiv.ofBijective (D.complementaryInitial h H red)
    ⟨(D.complementaryInitial h H red).injective, D.complementaryInitial_surjective h H red⟩

/-- Original colored edges label all actual complementary output
edges by their initial marked pieces. Preservation of the terminal
endpoint of that same edge is not asserted here
(BHPW l.478–487, 616–627, 774). -/
def complementaryOutputEdgeEquiv : {e : W.Edge // W.redEdge e = red} ≃
    {e : (D.complementaryMarkedWebSewing h H).outputWeb.Edge //
      (D.complementaryMarkedWebSewing h H).outputWeb.redEdge e = red} :=
  (originalInitialEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft).trans
    ((D.complementaryInitialEquiv h H red).trans
      ((D.complementaryMarkedWebSewing h H).outputEdgeEquiv red).symm)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
