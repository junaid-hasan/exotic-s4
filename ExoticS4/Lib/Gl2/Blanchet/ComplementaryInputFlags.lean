module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryCompletedIntervals
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryMarkedVertices
public import ExoticS4.Lib.Gl2.Blanchet.MarkedExternalFlagPieces

/-!
# Original unsewn input flags in the complementary output

The first input's unsewn vertices occur on the closing side of the
second sewing. Retain their original cyclic slots through the first
output subdivision, arbitrary closing filling and actual coarsening
(BHPW l.478–487, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red b : Bool)
  (e : {e : {e : W.Edge // W.redEdge e = red} //
    W.toClosedWeb.incident (e.val, b) ∉ Set.range D.vertexLeft})

/-- The original first-input residual piece at an unsewn oriented
edge end (BHPW l.478–487, 616–627, 774). -/
def inputFlagResidual : D.InputResidual red :=
  ⟨flagPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft e.val b,
    fun hx => e.property ((D.selectedLeft_iff red
      (endpoint_flagPiece F red _ _ e.val b)).mp hx)⟩

/-- The closing residual piece reaches the same actual output-web
end as its original input flag (BHPW l.478–487, 616–627, 774). -/
theorem complementaryInputFlag_closingEndpoint :
    endpoint H red (D.complementaryClosingCircle h H red)
        (D.complementaryClosingCoarsenedMarks h H red)
        (D.complementaryClosingResidualEquiv h H red (D.inputFlagResidual red b e)).val b =
      some ((⟨red, D.regularEndEquiv red b (.inl e)⟩ : D.outputWeb.Edge), b) := by
  have hp : (D.retainedSubdivision h red).symm
      ((D.sewing red).residualLeft (D.inputFlagResidual red b e)) =
    flagPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
      ⟨⟨red, D.regularEndEquiv red b (.inl e)⟩, rfl⟩ b :=
    (Equiv.symm_apply_eq _).mpr (D.retainedSubdivision_externalEndPiece red h b (.inl e)).symm
  exact (coarsenedRetainedPiece_endpoint H red (D.subdivisionCircle red) (D.subdivisionMarks red)
    (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)
    (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red)
    (D.closingResidualEquiv h H red (D.inputFlagResidual red b e)) b).trans
      ((congrArg (fun x : RegularPiece (D.webPrefoam h) red
          (D.subdivisionCircle red) (D.subdivisionMarks red) =>
        endpoint H red (D.subdivisionCircle red) (D.subdivisionMarks red)
          (regularFillingEquiv (D.webPrefoam h) H red
            (D.subdivisionCircle red) (D.subdivisionMarks red) x) b) hp).trans
        ((regularFillingEquiv_endpoint (D.webPrefoam h) H red
          (D.subdivisionCircle red) (D.subdivisionMarks red) _ b).trans
            (endpoint_flagPiece (D.webPrefoam h) red _ _ _ b)))

/-- The first output's actual end still meets the original unsewn
input vertex (BHPW l.478–487, 616–627, 774). -/
theorem complementaryInputFlag_incident :
    D.outputWeb.toClosedWeb.incident (⟨red, D.regularEndEquiv red b (.inl e)⟩, b) =
      .inl ⟨W.toClosedWeb.incident (e.val, b), e.property⟩ :=
  D.outputIncident red b (.inl e)

/-- The actual closing-side external end of the second sewing
(BHPW l.478–487, 616–627, 774). -/
def complementaryInputExternalEnd :
    (D.complementaryMarkedWebSewing h H).ExternalEnd red b :=
  .inr ⟨⟨⟨red, D.regularEndEquiv red b (.inl e)⟩, rfl⟩,
    fun ⟨_, hv⟩ => Sum.inr_ne_inl (hv.trans (D.complementaryInputFlag_incident red b e))⟩

/-- The actual closing-side vertex retaining this original input end
(BHPW l.478–487, 616–627, 774). -/
def complementaryInputClosingVertex :
    {v : D.outputWeb.Vertex //
      v ∉ Set.range (D.complementaryMarkedWebSewing h H).vertexRight} :=
  ⟨.inl ⟨W.toClosedWeb.incident (e.val, b), e.property⟩,
    fun ⟨_, hv⟩ => Sum.inr_ne_inl hv⟩

/-- The second sewing retains the entire original cyclic slot of
an unsewn input flag (BHPW l.478–487, 616–627, 774). -/
theorem complementaryInput_externalFlag :
    (D.complementaryMarkedWebSewing h H).externalFlagEquiv.symm
        ⟨red, b, D.complementaryInputExternalEnd h H red b e⟩ =
      (.inr (D.complementaryInputClosingVertex h H red b e),
        (W.ends.symm (e.val, b)).2) := by
  have hs := (Equiv.symm_apply_eq D.outputWeb.ends).mpr
    (D.output_ends_external red b (.inl e)).symm
  exact Prod.ext (congrArg Sum.inr
    (Subtype.ext (D.complementaryInputFlag_incident red b e)))
      (congrArg (fun z : D.outputWeb.Vertex × Fin 3 => z.2) hs)

/-- The recovered vertex and cyclic slot are exactly those of the
original unsewn input end (BHPW l.478–487, 616–627, 774). -/
theorem complementaryInput_originalFlag :
    let f := (D.complementaryMarkedWebSewing h H).externalFlagEquiv.symm
      ⟨red, b, D.complementaryInputExternalEnd h H red b e⟩
    (D.complementaryOutputVertexEquiv h H f.1, f.2) = W.ends.symm (e.val, b) := by
  dsimp only
  rw [D.complementaryInput_externalFlag]
  change (W.toClosedWeb.incident (e.val, b), (W.ends.symm (e.val, b)).2) = _
  rw [TauCeti.ClosedWeb.incident_def]

/-- The actual second-sewing external piece is the recovered original
unsewn input flag piece (BHPW l.478–487, 616–627, 774). -/
theorem complementaryInput_externalPiece :
    (D.complementaryMarkedWebSewing h H).externalEndPiece red b
        (D.complementaryInputExternalEnd h H red b e) =
      D.complementaryInputPieceEquiv h H red (.inl (D.inputFlagResidual red b e).val) := by
  rw [D.complementaryInputPieceEquiv_residual]
  exact congrArg (D.complementaryMarkedSewing h H red).residualRight
    (Subtype.ext (eq_flagPiece H red (D.complementaryClosingCircle h H red)
      (D.complementaryClosingCoarsenedMarks h H red)
      ⟨⟨red, D.regularEndEquiv red b (.inl e)⟩, rfl⟩ b
      (D.complementaryInputFlag_closingEndpoint h H red b e)).symm)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
