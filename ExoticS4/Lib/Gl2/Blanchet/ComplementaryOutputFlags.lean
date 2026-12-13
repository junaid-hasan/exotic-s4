module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryCommonFlags
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryInputFlags

/-!
# All original cyclic flags in the complementary output

Every original oriented edge end recovers one actual external flag of
the second sewing, with its original vertex and unchanged cyclic slot.
The same flag piece lies at the corresponding end of the same recovered
maximal regular interval (BHPW l.478–487, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Every original oriented edge end recovers its actual complementary
external flag and its complete original cyclic incidence
(BHPW l.478–487, 616–627, 774). -/
theorem complementaryFlag_exists (e : {e : W.Edge // W.redEdge e = red}) (b : Bool) :
    ∃ f : (D.complementaryMarkedWebSewing h H).ExternalEnd red b,
      (D.complementaryMarkedWebSewing h H).externalEndPiece red b f =
        D.complementaryInputPieceEquiv h H red
          (.inl (flagPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft e b)) ∧
      (D.complementaryOutputVertexEquiv h H
          ((D.complementaryMarkedWebSewing h H).externalFlagEquiv.symm ⟨red, b, f⟩).1,
        ((D.complementaryMarkedWebSewing h H).externalFlagEquiv.symm ⟨red, b, f⟩).2) =
          W.ends.symm (e.val, b) := by
  by_cases hv : W.toClosedWeb.incident (e.val, b) ∈ Set.range D.vertexLeft
  · obtain ⟨v, hv⟩ := hv
    obtain ⟨k, hk⟩ := (W.toClosedWeb.incident_eq_iff (e.val, b) (D.vertexLeft v)).mp hv.symm
    have hc : (D.ends (v, k)).1 = red := (D.ends_color v k).trans
      ((W.red_ends (D.vertexLeft v) k).symm.trans
        ((congrArg (fun p : W.Edge × Bool => W.redEdge p.1) hk).trans e.property))
    have hp := endpoint_injective F red (D.sewing red).circleLeft (D.sewing red).marksLeft
      ((D.endpointLeft_flagAt red v k hc).trans (congrArg some hk))
      (endpoint_flagPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft e b)
    rcases hp with ⟨hp, rfl⟩
    exact ⟨D.complementaryCommonExternalEnd h H red v k hc,
      (D.complementaryCommon_externalPiece h H red v k hc).trans
        (congrArg (fun x => D.complementaryInputPieceEquiv h H red (.inl x)) hp),
      (D.complementaryCommon_originalFlag h H red v k hc).trans
        ((Equiv.eq_symm_apply W.ends).mpr hk)⟩
  · exact ⟨D.complementaryInputExternalEnd h H red b ⟨e, hv⟩,
      D.complementaryInput_externalPiece h H red b ⟨e, hv⟩,
      D.complementaryInput_originalFlag h H red b ⟨e, hv⟩⟩

/-- The actual regular edge at a recovered external flag is the one
labelled by the same original edge, for both of its oriented ends
(BHPW l.478–487, 616–627, 774). -/
theorem complementaryFlag_regularEnd
    (e : {e : W.Edge // W.redEdge e = red}) (b : Bool)
    (f : (D.complementaryMarkedWebSewing h H).ExternalEnd red b)
    (hf : (D.complementaryMarkedWebSewing h H).externalEndPiece red b f =
      D.complementaryInputPieceEquiv h H red
        (.inl (flagPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft e b))) :
    (D.complementaryMarkedWebSewing h H).regularEndEquiv red b f =
      D.complementaryInitialEquiv h H red
        (originalInitialEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft e) := by
  cases b
  · exact Subtype.ext
      (((D.complementaryMarkedWebSewing h H).regularEndEquiv_initial_piece red f).trans hf)
  · exact (D.complementaryMarkedSewing h H red).regularEndpoints.injective (Subtype.ext
      (((D.complementaryMarkedWebSewing h H).regularEndEquiv_terminal_piece red f).trans
        (hf.trans (D.complementaryRegularEndpoints_original h H red e).symm)))

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
