module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedOrderedFlagTransport
public import ExoticS4.Lib.Gl2.Blanchet.InducedClosedSewing

/-!
# Ordered blue sides at external open-web vertices

Compare the actual blue corner bijections with the original ordered
external sides. This is needed to inherit blue-side compatibility in an
induced open sewing (BHPW Figure 1, l.478–487, (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.FacetCorners

/-- Recover an ordered side from its outgoing edge (BHPW l.478–487). -/
@[simp] theorem edgeAfterEquiv_symm_edgeAfter {A : BicoloredWeb} {I : BindingIntervals A}
    {red : Bool} (C : FacetCorners A I red) (s : I.Interval × FacetSide red) :
    C.edgeAfterEquiv.symm (C.edgeAfter s) = s := C.edgeAfterEquiv.symm_apply_apply s

/-- Recover an ordered side from its incoming edge (BHPW l.478–487). -/
@[simp] theorem edgeBeforeEquiv_symm_edgeBefore {A : BicoloredWeb} {I : BindingIntervals A}
    {red : Bool} (C : FacetCorners A I red) (s : I.Interval × FacetSide red) :
    C.edgeBeforeEquiv.symm (C.edgeBefore s) = s := C.edgeBeforeEquiv.symm_apply_apply s

end ExoticS4.Gl2.Blanchet.FacetCorners

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

/-- Every blue flag has the direction opposite to the binding endpoint
(BHPW Figure 1, l.478–487). -/
theorem blueFlag_direction {A : BicoloredWeb} (P : WebPrefoam A) (v : A.Vertex) (k : Fin 3)
    (hc : A.redEdge (A.ends (v, k)).1 = false) :
    (A.ends (v, k)).2 = !P.intervals.terminalAt v := by
  fin_cases k <;> simp_all [A.red_ends, BindingIntervals.terminalAt_eq_orientation]

end ExoticS4.Gl2.Blanchet.WebPrefoam

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- The output outgoing corner is the constructed actual regular
interval (BHPW Figure 1, l.478–487, 616–620). -/
theorem outputCorners_edgeAfter (red : Bool) (s : D.OpenContinuedBinding × FacetSide red) :
    (D.outputCorners red).edgeAfter s = D.outputEdgeAfterEquiv red s :=
  Sum.inr_injective ((D.outputCorners red).next_edgeAfter s).symm

/-- The output incoming corner is the constructed actual regular
interval (BHPW Figure 1, l.478–487, 616–620). -/
theorem outputCorners_edgeBefore (red : Bool) (s : D.OpenContinuedBinding × FacetSide red) :
    (D.outputCorners red).edgeBefore s = D.outputEdgeBeforeEquiv red s := by
  exact Sum.inr_injective ((D.outputCorners red).next.injective
    (((D.outputCorners red).next_edgeBefore s).trans (by simp [outputCorners])))

/-- The actual blue edge at either continued binding endpoint is the
corresponding ordered corner (BHPW Figure 1, l.478–487, 616–620). -/
theorem webPrefoam_blueEdgeAt_endpoint (h : D.Compatible)
    (c : D.OpenContinuedBinding) (b : Bool) (s : Fin 2) :
    (D.webPrefoam h).blueEdgeAt (D.intervalEndpoints (c, b)) s =
      if b then D.outputEdgeAfterEquiv false (c, s)
      else D.outputEdgeBeforeEquiv false (c, s) := by
  erw [WebPrefoam.blueEdgeAt_endpoint]
  cases b <;> first | exact D.outputCorners_edgeBefore false _ |
    exact D.outputCorners_edgeAfter false _

/-- The continued-side equivalence uses the actual original side map
(BHPW Figure 1, l.478–487, 616–620). -/
@[simp] theorem externalSideEquiv_apply (red b : Bool)
    (x : D.ExternalOriginalSide red b) :
    D.externalSideEquiv red b x = D.externalSideAt red b x := rfl

/-- At each original external blue flag, the continued ordered side
selects its actual maximal regular interval
(BHPW Figure 1, l.478–487, 616–620). -/
theorem outputBlueSide_edge (b : Bool) (e : D.ExternalEnd false b) :
    (if !b then D.outputEdgeAfterEquiv false else D.outputEdgeBeforeEquiv false)
        (D.externalSideAt false (!b) ((D.externalEndSideEquiv false b).symm e)) =
      (D.outputEdgeEquiv false).symm (D.regularEndEquiv false b e) := by
  cases b
  all_goals simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    outputEdgeAfterEquiv, outputEdgeBeforeEquiv, initialSideEquiv, terminalSideEquiv,
    regularEndEquiv, Equiv.trans_apply]
  all_goals simp only [← D.externalSideEquiv_apply]
  · change (D.outputEdgeEquiv false).symm
      ((D.regularInitialEquiv false) ((D.externalSideEquiv false true).symm
        ((D.externalSideEquiv false true) ((D.externalEndSideEquiv false false).symm e)))) = _
    rw [Equiv.symm_apply_apply]
  · change (D.outputEdgeEquiv false).symm
      ((D.sewing false).regularEndpoints.symm ((D.regularTerminalEquiv false)
        ((D.externalSideEquiv false false).symm ((D.externalSideEquiv false false)
          ((D.externalEndSideEquiv false true).symm e))))) = _
    rw [Equiv.symm_apply_apply]

/-- The output blue edge at an original ordered side is the continued
edge of that side's original external flag
(BHPW Figure 1, l.478–487, 616–620). -/
theorem blueEdgeAt_externalSide (h : D.Compatible) (b : Bool) (e : D.ExternalEnd false b) :
    (D.webPrefoam h).blueEdgeAt
        (D.originalSideEndpoint false (!b) ((D.externalEndSideEquiv false b).symm e))
        (D.originalSideOrder false (!b) ((D.externalEndSideEquiv false b).symm e)) =
      (D.outputEdgeEquiv false).symm (D.regularEndEquiv false b e) := by
  have hv : D.intervalEndpoints
      ((D.externalSideAt false (!b) ((D.externalEndSideEquiv false b).symm e)).1, !b) =
        D.originalSideEndpoint false (!b) ((D.externalEndSideEquiv false b).symm e) :=
    by simpa only [Bool.xor_false] using
        D.endpoint_externalSideAt false (!b) ((D.externalEndSideEquiv false b).symm e)
  rw [← hv, D.webPrefoam_blueEdgeAt_endpoint]
  cases b <;> exact D.outputBlueSide_edge _ e

/-- The blue edge on an original first-input ordered side is an actual
external flag (BHPW Figure 1, l.478–487, 616–620). -/
def blueEndLeft (v : {v : W.Vertex // v ∉ Set.range D.vertexLeft}) (s : Fin 2) :
    D.ExternalEnd false (!F.intervals.terminalAt v.val) :=
  .inl ⟨F.blueEdgeAt v.val s, (F.blueEdgeAt_incident v.val s).symm ▸ v.property⟩

/-- The actual ordered output blue edge comes from the original ordered
first-input blue edge (BHPW Figure 1, l.478–487, 616–620). -/
theorem blueEdgeAt_left (h : D.Compatible)
    (v : {v : W.Vertex // v ∉ Set.range D.vertexLeft}) (s : Fin 2) :
    (D.webPrefoam h).blueEdgeAt (.inl v) s =
      (D.outputEdgeEquiv false).symm
        (D.regularEndEquiv false (!F.intervals.terminalAt v.val) (D.blueEndLeft v s)) := by
  have he := D.blueEdgeAt_externalSide h _ (D.blueEndLeft v s)
  by_cases ht : F.intervals.terminalAt v.val = false
  · have hv : F.intervals.endpoint (F.intervals.intervalAt v.val, false) = v.val :=
      by simpa only [ht] using F.intervals.endpoint_at v.val
    simpa [blueEndLeft, externalEndSideEquiv, FacetCorners.edgeAtEquiv,
      WebPrefoam.blueEdgeAt, ht, hv, originalSideEndpoint, originalSideOrder] using he
  · have ht' : F.intervals.terminalAt v.val = true := Bool.eq_true_of_not_eq_false ht
    have hv : F.intervals.endpoint (F.intervals.intervalAt v.val, true) = v.val :=
      by simpa only [ht'] using F.intervals.endpoint_at v.val
    simpa [blueEndLeft, externalEndSideEquiv, FacetCorners.edgeAtEquiv,
      WebPrefoam.blueEdgeAt, ht', hv, originalSideEndpoint, originalSideOrder] using he

/-- At each original first-input blue cyclic flag, the output ordered
blue side has exactly the same cyclic position
(BHPW Figure 1, l.478–487, 616–620). -/
theorem blueEdgeAt_left_flag (h : D.Compatible)
    (v : {v : W.Vertex // v ∉ Set.range D.vertexLeft}) (s : Fin 2) (k : Fin 3)
    (hc : W.redEdge (W.ends (v.val, k)).1 = false)
    (ha : (F.blueEdgeAt v.val s).val = (W.ends (v.val, k)).1) :
    ((D.webPrefoam h).blueEdgeAt (.inl v) s).val = (D.outputWeb.ends (.inl v, k)).1 := by
  have he : D.externalFlagEquiv (.inl v, k) =
      ⟨false, !F.intervals.terminalAt v.val, D.blueEndLeft v s⟩ :=
    D.forgetExternalEnd_injective (congrArg Sum.inl
      (Prod.ext ha.symm (F.blueFlag_direction v.val k hc)))
  rw [D.blueEdgeAt_left h]
  change (⟨false, D.regularEndEquiv false (!F.intervals.terminalAt v.val)
    (D.blueEndLeft v s)⟩ : D.outputWeb.Edge) = _
  simpa only [← he, Equiv.symm_apply_apply] using
    (congrArg Prod.fst (D.output_ends_external false _ (D.blueEndLeft v s))).symm

/-- The blue edge on an original second-input ordered side is an actual
external flag (BHPW Figure 1, l.478–487, 616–620). -/
def blueEndRight (v : {v : V.Vertex // v ∉ Set.range D.vertexRight}) (s : Fin 2) :
    D.ExternalEnd false (!G.intervals.terminalAt v.val) :=
  .inr ⟨G.blueEdgeAt v.val s, (G.blueEdgeAt_incident v.val s).symm ▸ v.property⟩

/-- The actual ordered output blue edge comes from the original ordered
second-input blue edge (BHPW Figure 1, l.478–487, 616–620). -/
theorem blueEdgeAt_right (h : D.Compatible)
    (v : {v : V.Vertex // v ∉ Set.range D.vertexRight}) (s : Fin 2) :
    (D.webPrefoam h).blueEdgeAt (.inr v) s =
      (D.outputEdgeEquiv false).symm
        (D.regularEndEquiv false (!G.intervals.terminalAt v.val) (D.blueEndRight v s)) := by
  have he := D.blueEdgeAt_externalSide h _ (D.blueEndRight v s)
  by_cases ht : G.intervals.terminalAt v.val = false
  · have hv : G.intervals.endpoint (G.intervals.intervalAt v.val, false) = v.val :=
      by simpa only [ht] using G.intervals.endpoint_at v.val
    simpa [blueEndRight, externalEndSideEquiv, FacetCorners.edgeAtEquiv,
      WebPrefoam.blueEdgeAt, ht, hv, originalSideEndpoint, originalSideOrder] using he
  · have ht' : G.intervals.terminalAt v.val = true := Bool.eq_true_of_not_eq_false ht
    have hv : G.intervals.endpoint (G.intervals.intervalAt v.val, true) = v.val :=
      by simpa only [ht'] using G.intervals.endpoint_at v.val
    simpa [blueEndRight, externalEndSideEquiv, FacetCorners.edgeAtEquiv,
      WebPrefoam.blueEdgeAt, ht', hv, originalSideEndpoint, originalSideOrder] using he

/-- At each original second-input blue cyclic flag, the output ordered
blue side has exactly the same cyclic position
(BHPW Figure 1, l.478–487, 616–620). -/
theorem blueEdgeAt_right_flag (h : D.Compatible)
    (v : {v : V.Vertex // v ∉ Set.range D.vertexRight}) (s : Fin 2) (k : Fin 3)
    (hc : V.redEdge (V.ends (v.val, k)).1 = false)
    (ha : (G.blueEdgeAt v.val s).val = (V.ends (v.val, k)).1) :
    ((D.webPrefoam h).blueEdgeAt (.inr v) s).val = (D.outputWeb.ends (.inr v, k)).1 := by
  have he : D.externalFlagEquiv (.inr v, k) =
      ⟨false, !G.intervals.terminalAt v.val, D.blueEndRight v s⟩ :=
    D.forgetExternalEnd_injective (congrArg Sum.inr
      (Prod.ext ha.symm (G.blueFlag_direction v.val k hc)))
  rw [D.blueEdgeAt_right h]
  change (⟨false, D.regularEndEquiv false (!G.intervals.terminalAt v.val)
    (D.blueEndRight v s)⟩ : D.outputWeb.Edge) = _
  simpa only [← he, Equiv.symm_apply_apply] using
    (congrArg Prod.fst (D.output_ends_external false _ (D.blueEndRight v s))).symm

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
