module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryCompletedIntervals
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryMarkedVertices
public import ExoticS4.Lib.Gl2.Blanchet.MarkedExternalFlagPieces

/-!
# Original common flags in the complementary output

The first sewing's common vertices become external vertices on the
reflected exterior of the second sewing. Their original selected
intervals retain the same cyclic slots and both endpoint directions
(BHPW l.478–487, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ComplementaryWeb

/-- The recovered selected vertex has its original included value
(BHPW l.478–487, 616–627). -/
theorem doubleComplement_symm_val {A B : Type} (f : A ↪ B) (a : A) :
    ((doubleComplement f).symm a).val = f a :=
  (doubleComplement_apply f ((doubleComplement f).symm a)).symm.trans
    (congrArg f ((doubleComplement f).apply_symm_apply a))

end ExoticS4.Gl2.Blanchet.ComplementaryWeb

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- The reflected exterior flag has the first input's original
induced direction at the same original cyclic slot
(BHPW l.478–487, 616–627, 774). -/
theorem complementaryCommon_reflectedEnd (v : D.Vertex) (k : Fin 3)
    (hc : (D.ends (v, k)).1 = red) :
    V.reverse.ends (D.vertexRight v, k) =
      ((V.ends (D.vertexRight v, k)).1, (D.flagAt red v k hc).2) := by
  have hr := (D.sewing red).endpointRight_color (D.endpointRight_flagAt red v k hc)
  change ((V.ends (D.vertexRight v, k)).1, !(V.ends (D.vertexRight v, k)).2) = _
  exact Prod.ext rfl (by simpa only [Bool.not_not] using congrArg Bool.not hr.2)

/-- The reflected original common end meets its original exterior
vertex (BHPW l.478–487, 616–627, 774). -/
theorem complementaryCommon_incident (v : D.Vertex) (k : Fin 3)
    (hc : (D.ends (v, k)).1 = red) :
    V.reverse.toClosedWeb.incident
        ((V.ends (D.vertexRight v, k)).1, (D.flagAt red v k hc).2) = D.vertexRight v :=
  (congrArg V.reverse.toClosedWeb.incident
    (D.complementaryCommon_reflectedEnd red v k hc).symm).trans
    (V.reverse.toClosedWeb.incident_ends (D.vertexRight v) k)

/-- The actual second-sewing external end associated to an original
common flag (BHPW l.478–487, 616–627, 774). -/
def complementaryCommonExternalEnd (v : D.Vertex) (k : Fin 3)
    (hc : (D.ends (v, k)).1 = red) :
    (D.complementaryMarkedWebSewing h H).ExternalEnd red (D.flagAt red v k hc).2 :=
  .inl ⟨⟨(V.ends (D.vertexRight v, k)).1,
      ((D.sewing red).endpointRight_color (D.endpointRight_flagAt red v k hc)).1⟩,
    fun ⟨w, hw⟩ => w.property ⟨v,
      (hw.trans (D.complementaryCommon_incident red v k hc)).symm⟩⟩

/-- Every original common cyclic slot is retained by the actual
external-flag bijection of the second sewing
(BHPW l.478–487, 616–627, 774). -/
theorem complementaryCommon_externalFlag (v : D.Vertex) (k : Fin 3)
    (hc : (D.ends (v, k)).1 = red) :
    (D.complementaryMarkedWebSewing h H).externalFlagEquiv.symm
        ⟨red, (D.flagAt red v k hc).2, D.complementaryCommonExternalEnd h H red v k hc⟩ =
      (.inl ((ComplementaryWeb.doubleComplement D.vertexRight).symm v), k) := by
  have hs := (Equiv.symm_apply_eq V.reverse.ends).mpr
    (D.complementaryCommon_reflectedEnd red v k hc).symm
  exact Prod.ext
    (congrArg Sum.inl (Subtype.ext ((D.complementaryCommon_incident red v k hc).trans
      (ComplementaryWeb.doubleComplement_symm_val D.vertexRight v).symm)))
    (congrArg (fun z : V.reverse.Vertex × Fin 3 => z.2) hs)

/-- The same recovered flag has its original first-input vertex and
unchanged cyclic slot (BHPW l.478–487, 616–627, 774). -/
theorem complementaryCommon_originalFlag (v : D.Vertex) (k : Fin 3)
    (hc : (D.ends (v, k)).1 = red) :
    let f := (D.complementaryMarkedWebSewing h H).externalFlagEquiv.symm
      ⟨red, (D.flagAt red v k hc).2, D.complementaryCommonExternalEnd h H red v k hc⟩
    (D.complementaryOutputVertexEquiv h H f.1, f.2) = (D.vertexLeft v, k) := by
  dsimp only
  rw [D.complementaryCommon_externalFlag]
  exact Prod.ext (congrArg D.vertexLeft
    ((ComplementaryWeb.doubleComplement D.vertexRight).apply_symm_apply v)) rfl

/-- The actual external piece is precisely the recovered original
selected interval at the same common cyclic slot
(BHPW l.478–487, 616–627, 774). -/
theorem complementaryCommon_externalPiece (v : D.Vertex) (k : Fin 3)
    (hc : (D.ends (v, k)).1 = red) :
    (D.complementaryMarkedWebSewing h H).externalEndPiece red (D.flagAt red v k hc).2
        (D.complementaryCommonExternalEnd h H red v k hc) =
      D.complementaryInputPieceEquiv h H red
        (.inl ((D.sewing red).intervalLeft (D.flagAt red v k hc).1)) := by
  have hp : endpoint G.reverse red (D.complementaryExteriorCircle red)
      (D.complementaryExteriorCoarsenedMarks red)
      (D.complementaryExteriorResidualEquiv red (.inl (D.flagAt red v k hc).1)).val
      (D.flagAt red v k hc).2 =
    some ((V.ends (D.vertexRight v, k)).1, (D.flagAt red v k hc).2) :=
    (D.complementaryExteriorResidual_endpoint red (D.flagAt red v k hc).1
      (D.flagAt red v k hc).2).trans
      ((congrArg (Option.map (fun e : V.Edge × Bool => (e.1, !e.2)))
        (D.endpointRight_flagAt red v k hc)).trans
          (congrArg some (D.complementaryCommon_reflectedEnd red v k hc)))
  rw [D.complementaryInputPieceEquiv_selected]
  exact congrArg (D.complementaryMarkedSewing h H red).residualLeft
    (Subtype.ext (eq_flagPiece G.reverse red (D.complementaryExteriorCircle red)
      (D.complementaryExteriorCoarsenedMarks red)
      ⟨(V.ends (D.vertexRight v, k)).1,
        ((D.sewing red).endpointRight_color (D.endpointRight_flagAt red v k hc)).1⟩
      (D.flagAt red v k hc).2 hp).symm)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
