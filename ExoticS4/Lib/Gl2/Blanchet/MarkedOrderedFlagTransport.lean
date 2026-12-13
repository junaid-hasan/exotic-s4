module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedExternalSubdivision

/-!
# Ordered trivalent flags under open subdivision transport

The marked piece at each actual output flag is the retained piece at
that same original flag. This retains the full cyclic position, rather
than only its color, direction or incident vertex
(BHPW Figure 1, l.478–487, (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- The actual original marked piece at an external oriented flag,
retained in the sewn boundary (BHPW Figure 1, l.478–487, 616–620). -/
def inputFlagPiece (b : Bool) (e : D.ExternalEnd red b) :
    RegularContinuation.Piece (D.sewing red).IsRegular :=
  match e with
  | .inl e => (D.sewing red).residualLeft
      ⟨flagPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft e.val b,
        fun hx => e.property ((D.selectedLeft_iff red
          (endpoint_flagPiece F red (D.sewing red).circleLeft
            (D.sewing red).marksLeft e.val b)).mp hx)⟩
  | .inr e => (D.sewing red).residualRight
      ⟨flagPiece G red (D.sewing red).circleRight (D.sewing red).marksRight e.val b,
        fun hx => e.property ((D.selectedRight_iff red
          (endpoint_flagPiece G red (D.sewing red).circleRight
            (D.sewing red).marksRight e.val b)).mp hx)⟩

/-- Outgoing external flag transport uses the same original first
piece (BHPW Figure 1, l.478–487, 616–620). -/
theorem regularEndEquiv_initial (e : D.ExternalEnd red false) :
    (D.regularEndEquiv red false e).val = D.inputFlagPiece red false e := by
  obtain ⟨s, rfl⟩ := (D.externalEndSideEquiv red false).surjective e
  simp only [regularEndEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases s with
  | inl s =>
    exact D.regularInitialEquiv_left red s.val
      (by simpa only [Bool.not_false, Bool.true_xor] using s.property)
  | inr s =>
    exact D.regularInitialEquiv_right red s.val
      (by simpa only [Bool.not_false, Bool.true_xor] using s.property)

/-- Incoming external flag transport uses the same original last piece
(BHPW Figure 1, l.478–487, 616–620). -/
theorem regularEndEquiv_terminal (e : D.ExternalEnd red true) :
    ((D.sewing red).regularEndpoints (D.regularEndEquiv red true e)).val =
      D.inputFlagPiece red true e := by
  obtain ⟨s, rfl⟩ := (D.externalEndSideEquiv red true).surjective e
  simp only [regularEndEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]
  cases s with
  | inl s =>
    exact D.regularTerminalEquiv_left red s.val
      (by simpa only [Bool.not_true, Bool.false_xor] using s.property)
  | inr s =>
    exact D.regularTerminalEquiv_right red s.val
      (by simpa only [Bool.not_true, Bool.false_xor] using s.property)

/-- Subdivision transport at each ordered output flag is the actual
original residual piece at that flag (BHPW l.478–487, 616–620). -/
theorem retainedSubdivision_flagPiece_input (h : D.Compatible) (b : Bool)
    (e : D.ExternalEnd red b) :
    D.retainedSubdivision h red
      (flagPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        ⟨⟨red, D.regularEndEquiv red b e⟩, rfl⟩ b) = D.inputFlagPiece red b e := by
  cases b <;> simpa only [D.retainedSubdivision_flagPiece, Bool.false_eq_true,
    ↓reduceIte] using (by first | exact D.regularEndEquiv_initial red e |
      exact D.regularEndEquiv_terminal red e)

/-- The transported original flag piece reaches precisely its actual
ordered output flag, including its cyclic position
(BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
theorem transported_inputFlagPiece_endpoint (h : D.Compatible) (b : Bool)
    (e : D.ExternalEnd red b) :
    endpoint (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        ((D.retainedSubdivision h red).symm (D.inputFlagPiece red b e)) b =
      some (D.outputWeb.ends (D.externalFlagEquiv.symm ⟨red, b, e⟩)) := by
  rw [← D.retainedSubdivision_flagPiece_input red h b e, Equiv.symm_apply_apply,
    endpoint_flagPiece, D.output_ends_external]

/-- A first-input residual trivalent endpoint is transported to its
same ordered external flag (BHPW Figure 1, l.478–487, 616–620). -/
theorem residualLeft_endpoint_flag (h : D.Compatible)
    (x : {x : RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft //
      x ∉ Set.range (D.sewing red).intervalLeft}) (b : Bool)
    (e : {e : {e : W.Edge // W.redEdge e = red} //
      W.toClosedWeb.incident (e.val, b) ∉ Set.range D.vertexLeft})
    (hx : endpoint F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val b =
      some (e.val.val, b)) :
    endpoint (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        ((D.retainedSubdivision h red).symm ((D.sewing red).residualLeft x)) b =
      some (D.outputWeb.ends (D.externalFlagEquiv.symm ⟨red, b, .inl e⟩)) := by
  have he := eq_flagPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft e.val b hx
  have hp : (D.sewing red).residualLeft x = D.inputFlagPiece red b (.inl e) :=
    congrArg (D.sewing red).residualLeft (Subtype.ext he)
  simpa only [hp] using D.transported_inputFlagPiece_endpoint red h b (.inl e)

/-- A second-input residual trivalent endpoint is transported to its
same ordered external flag (BHPW Figure 1, l.478–487, 616–620). -/
theorem residualRight_endpoint_flag (h : D.Compatible)
    (x : {x : RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight //
      x ∉ Set.range (D.sewing red).intervalRight}) (b : Bool)
    (e : {e : {e : V.Edge // V.redEdge e = red} //
      V.toClosedWeb.incident (e.val, b) ∉ Set.range D.vertexRight})
    (hx : endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight x.val b =
      some (e.val.val, b)) :
    endpoint (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        ((D.retainedSubdivision h red).symm ((D.sewing red).residualRight x)) b =
      some (D.outputWeb.ends (D.externalFlagEquiv.symm ⟨red, b, .inr e⟩)) := by
  have he := eq_flagPiece G red (D.sewing red).circleRight (D.sewing red).marksRight e.val b hx
  have hp : (D.sewing red).residualRight x = D.inputFlagPiece red b (.inr e) :=
    congrArg (D.sewing red).residualRight (Subtype.ext he)
  simpa only [hp] using D.transported_inputFlagPiece_endpoint red h b (.inr e)

/-- Transport keeps each original first-side cyclic flag at its actual
external vertex, in the same position `k` (BHPW l.478–487, 616–620). -/
theorem residualLeft_endpoint_ordered (h : D.Compatible)
    (x : {x : RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft //
      x ∉ Set.range (D.sewing red).intervalLeft})
    (v : {v : W.Vertex // v ∉ Set.range D.vertexLeft}) (k : Fin 3)
    (hx : endpoint F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val
      (W.ends (v.val, k)).2 = some (W.ends (v.val, k))) :
    endpoint (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
      ((D.retainedSubdivision h red).symm ((D.sewing red).residualLeft x))
      (W.ends (v.val, k)).2 = some (D.outputWeb.ends (.inl v, k)) := by
  let e : {e : {e : W.Edge // W.redEdge e = red} //
      W.toClosedWeb.incident (e.val, (W.ends (v.val, k)).2) ∉ Set.range D.vertexLeft} :=
    ⟨⟨(W.ends (v.val, k)).1, (endpoint_color F red _ _ hx).1⟩,
      by simpa only [Prod.mk.eta, W.toClosedWeb.incident_ends] using v.property⟩
  have he : D.externalFlagEquiv (.inl v, k) =
      ⟨red, (W.ends (v.val, k)).2, .inl e⟩ := D.forgetExternalEnd_injective rfl
  simpa only [← he, Equiv.symm_apply_apply] using
    D.residualLeft_endpoint_flag red h x (W.ends (v.val, k)).2 e hx

/-- Transport keeps each original second-side cyclic flag at its actual
external vertex, in the same position `k` (BHPW l.478–487, 616–620). -/
theorem residualRight_endpoint_ordered (h : D.Compatible)
    (x : {x : RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight //
      x ∉ Set.range (D.sewing red).intervalRight})
    (v : {v : V.Vertex // v ∉ Set.range D.vertexRight}) (k : Fin 3)
    (hx : endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight x.val
      (V.ends (v.val, k)).2 = some (V.ends (v.val, k))) :
    endpoint (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
      ((D.retainedSubdivision h red).symm ((D.sewing red).residualRight x))
      (V.ends (v.val, k)).2 = some (D.outputWeb.ends (.inr v, k)) := by
  let e : {e : {e : V.Edge // V.redEdge e = red} //
      V.toClosedWeb.incident (e.val, (V.ends (v.val, k)).2) ∉ Set.range D.vertexRight} :=
    ⟨⟨(V.ends (v.val, k)).1, (endpoint_color G red _ _ hx).1⟩,
      by simpa only [Prod.mk.eta, V.toClosedWeb.incident_ends] using v.property⟩
  have he : D.externalFlagEquiv (.inr v, k) =
      ⟨red, (V.ends (v.val, k)).2, .inr e⟩ := D.forgetExternalEnd_injective rfl
  simpa only [← he, Equiv.symm_apply_apply] using
    D.residualRight_endpoint_flag red h x (V.ends (v.val, k)).2 e hx

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
