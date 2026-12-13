module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedExternalEnds
public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingCycles

/-!
# The external web after marked regular continuation

The output edges are actual maximal regular intervals and its circles
are actual closed regular components. Its trivalent flags retain the
original cyclic orders; the second boundary is reflected
(BHPW Figure 1, l.458–487, (2.19)–(2.20), l.616–627;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- The actual external bicolored web after continuing through all
regular common boundary points (BHPW Figure 1, l.478–487, 616–627). -/
abbrev outputWeb : BicoloredWeb where
  Vertex := D.ExternalVertex
  Edge := Σ red, (D.sewing red).RegularInitial
  Circle := Σ red, (D.sewing red).RegularCircle
  ends := D.regularEnds
  orientation_one v := by
    cases v <;> simp
  orientation_two v := by
    cases v <;> simp
  redEdge e := e.1
  redCircle c := c.1
  red_ends v k := by cases v <;> simp

/-- The colored output edges are precisely the actual regular intervals
of that color (BHPW Figure 1, l.478–487, 616–620). -/
def outputEdgeEquiv (red : Bool) :
    {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red} ≃
      (D.sewing red).RegularInitial where
  toFun e := e.property ▸ e.val.2
  invFun e := ⟨⟨red, e⟩, rfl⟩
  left_inv e := by
    rcases e with ⟨⟨r, e⟩, h⟩
    change r = red at h
    subst r
    rfl
  right_inv _ := rfl

/-- The colored output circles are the actual vertex-free regular
components of that color (BHPW l.430–432, 616–620). -/
def outputCircleEquiv (red : Bool) : D.outputWeb.CircleOf red ≃ (D.sewing red).RegularCircle where
  toFun c := c.property ▸ c.val.2
  invFun c := ⟨⟨red, c⟩, rfl⟩
  left_inv c := by
    rcases c with ⟨⟨r, c⟩, h⟩
    change r = red at h
    subst r
    rfl
  right_inv _ := rfl

/-- External orientation is precisely the direction of the retained
odd flag, including reflection (BHPW Figure 1, l.478–487, 616–627). -/
theorem outputWeb_odd_orientation (v : D.ExternalVertex) :
    (D.outputWeb.ends (v, 0)).2 = D.externalOrientation v := by
  cases v with
  | inl v =>
    change (W.ends (v.val, 0)).2 = F.intervals.terminalAt v.val
    exact (F.intervals.terminalAt_eq_orientation v.val).symm
  | inr v =>
    change (!(V.ends (v.val, 0)).2) = (!G.intervals.terminalAt v.val)
    exact congrArg Bool.not (G.intervals.terminalAt_eq_orientation v.val).symm

/-- Actual continued intervals attach once to every output vertex with
the prescribed orientation (BHPW Figure 1, l.478–487, 616–627). -/
abbrev outputIntervals : BindingIntervals D.outputWeb where
  Interval := D.OpenContinuedBinding
  endpoint := D.intervalEndpoints
  orientation c b := by rw [D.outputWeb_odd_orientation, D.orientation_intervalEndpoints]

/-- The endpoint of an output regular interval reconstructs its actual
external original flag (BHPW Figure 1, l.478–487, 616–620). -/
theorem outputIncident (red b : Bool) (e : D.ExternalEnd red b) :
    D.outputWeb.toClosedWeb.incident (⟨red, D.regularEndEquiv red b e⟩, b) =
      (D.externalFlagEquiv.symm ⟨red, b, e⟩).1 := by
  have he : D.regularEnds (D.externalFlagEquiv.symm ⟨red, b, e⟩) =
      (⟨red, D.regularEndEquiv red b e⟩, b) := by
    simp only [regularEnds, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.sigmaCongrRight_apply, coloredEndEquiv, Equiv.coe_fn_mk]
  rw [TauCeti.ClosedWeb.incident_def]
  change (D.regularEnds.symm (⟨red, D.regularEndEquiv red b e⟩, b)).1 = _
  rw [← he, Equiv.symm_apply_apply]

/-- The adjacent external flag meets its original ordered binding
endpoint (BHPW Figure 1, l.478–487). -/
theorem externalFlag_vertex_side (red b : Bool) (x : D.ExternalOriginalSide red (!b)) :
    (D.externalFlagEquiv.symm ⟨red, b, D.externalEndSideEquiv red b x⟩).1 =
      D.originalSideEndpoint red (!b) x := by
  cases x with
  | inl s =>
    apply congrArg Sum.inl
    apply Subtype.ext
    change W.toClosedWeb.incident (((F.corners red).edgeAtEquiv (!b) s.val).val, b) = _
    simpa only [Bool.not_not] using (F.corners red).edgeAtEquiv_vertex (!b) s.val
  | inr s =>
    apply congrArg Sum.inr
    apply Subtype.ext
    change V.toClosedWeb.incident (((G.corners red).edgeAtEquiv b s.val).val, !b) = _
    simpa only [Bool.not_not] using (G.corners red).edgeAtEquiv_vertex b s.val

/-- The initial interface meets the actual outgoing external binding
endpoint (BHPW Figure 1, l.478–487, 616–620). -/
theorem outputIncident_initial (red : Bool) (x : D.ExternalOriginalSide red true) :
    D.outputWeb.toClosedWeb.incident (⟨red, D.regularInitialEquiv red x⟩, false) =
      D.originalSideEndpoint red true x := by
  have he := D.outputIncident red false (D.externalEndSideEquiv red false x)
  simp only [regularEndEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    D.externalFlag_vertex_side] at he
  exact he

/-- The terminal interface meets the actual incoming external binding
endpoint (BHPW Figure 1, l.478–487, 616–620). -/
theorem outputIncident_terminal (red : Bool) (x : D.ExternalOriginalSide red false) :
    D.outputWeb.toClosedWeb.incident
      (⟨red, (D.sewing red).regularEndpoints.symm (D.regularTerminalEquiv red x)⟩, true) =
      D.originalSideEndpoint red false x := by
  have he := D.outputIncident red true (D.externalEndSideEquiv red true x)
  simp only [regularEndEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    D.externalFlag_vertex_side] at he
  exact he

/-- The outgoing colored edge at an ordered continued binding side
(BHPW Figure 1, l.478–487). -/
def outputEdgeAfterEquiv (red : Bool) :
    (D.OpenContinuedBinding × FacetSide red) ≃
      {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red} :=
  (D.initialSideEquiv red).trans (D.outputEdgeEquiv red).symm

/-- The incoming colored edge at an ordered continued binding side
(BHPW Figure 1, l.478–487). -/
def outputEdgeBeforeEquiv (red : Bool) :
    (D.OpenContinuedBinding × FacetSide red) ≃
      {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red} :=
  (D.terminalSideEquiv red).trans
    ((D.sewing red).regularEndpoints.symm.trans (D.outputEdgeEquiv red).symm)

/-- Both continued-side corner bijections retain the prescribed output
binding endpoint (BHPW Figure 1, l.478–487, 616–627). -/
theorem outputEdgeAfter_vertex (red : Bool) (s : D.OpenContinuedBinding × FacetSide red) :
    D.outputWeb.toClosedWeb.incident ((D.outputEdgeAfterEquiv red s).val, false) =
      D.intervalEndpoints (s.1, !red) := by
  obtain ⟨x, rfl⟩ := D.externalSideAt_bijective red true |>.surjective s
  have hx := D.endpoint_externalSideAt red true x
  simp only [Bool.true_xor] at hx
  rw [hx]
  change D.outputWeb.toClosedWeb.incident
    (⟨red, (D.regularInitialEquiv red)
      ((D.externalSideEquiv red true).symm ((D.externalSideEquiv red true) x))⟩, false) = _
  rw [Equiv.symm_apply_apply]
  exact D.outputIncident_initial red x

/-- The incoming corner retains the actual initial binding endpoint
(BHPW Figure 1, l.478–487, 616–627). -/
theorem outputEdgeBefore_vertex (red : Bool) (s : D.OpenContinuedBinding × FacetSide red) :
    D.outputWeb.toClosedWeb.incident ((D.outputEdgeBeforeEquiv red s).val, true) =
      D.intervalEndpoints (s.1, red) := by
  obtain ⟨x, rfl⟩ := D.externalSideAt_bijective red false |>.surjective s
  have hx := D.endpoint_externalSideAt red false x
  simp only [Bool.false_xor] at hx
  rw [hx]
  change D.outputWeb.toClosedWeb.incident
    (⟨red, (D.sewing red).regularEndpoints.symm ((D.regularTerminalEquiv red)
      ((D.externalSideEquiv red false).symm ((D.externalSideEquiv red false) x)))⟩, true) = _
  rw [Equiv.symm_apply_apply]
  exact D.outputIncident_terminal red x

/-- The actual output corner permutation alternates continued ordered
binding sides and actual regular intervals
(BHPW Figure 1, l.478–487, 616–627). -/
def outputCorners (red : Bool) : FacetCorners D.outputWeb D.outputIntervals red where
  next := (Equiv.sumCongr (D.outputEdgeAfterEquiv red)
    (D.outputEdgeBeforeEquiv red).symm).trans (Equiv.sumComm _ _)
  junction a := by
    cases a with
    | inl s =>
      change D.outputWeb.toClosedWeb.incident ((D.outputEdgeAfterEquiv red s).val, false) =
        D.intervalEndpoints (s.1, true ^^ red)
      simpa only [Bool.true_xor] using D.outputEdgeAfter_vertex red s
    | inr e =>
      have he := D.outputEdgeBefore_vertex red ((D.outputEdgeBeforeEquiv red).symm e)
      rw [Equiv.apply_symm_apply] at he
      change D.intervalEndpoints
        (((D.outputEdgeBeforeEquiv red).symm e).1, false ^^ red) =
          D.outputWeb.toClosedWeb.incident (e.val, true)
      rw [Bool.false_xor]
      exact he.symm

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
