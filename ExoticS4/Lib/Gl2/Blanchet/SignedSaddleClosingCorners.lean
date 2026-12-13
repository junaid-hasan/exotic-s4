module

public import ExoticS4.Lib.Gl2.Blanchet.SignedSaddleBindings
public import ExoticS4.Lib.Gl2.Blanchet.SignedSaddleFacets

/-!
# Corner permutations of arbitrary compatible saddle closures

The interval classification of BHPW (2.10), l.514–523, also transports
the actual corner permutations, including both ordered blue sides.
This is required to compare the elementary closures of an arbitrary
prefoam in the exercise at BHPW l.774.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SignedSaddle

/-- The canonical matching of an arbitrary closing prefoam, determined
by its actual interval-return permutation (BHPW l.514–523). -/
def closingSaddle (G : WebPrefoam web) : Bool :=
  ((intervals false).closedNext G.intervals) false

private theorem adjacentEdge_initial (c i : Bool) (j : Fin 2) :
    adjacentEdge c (i, false) j = blueBefore c (i, j) := by decide +revert

private theorem adjacentEdge_terminal (s c i : Bool) (j : Fin 2) :
    adjacentEdge c ((intervals s).endpoint (i, true)) j = blueAfter s c (i, j) := by
  decide +revert

private theorem redEdge_initial (i : Bool) :
    web.redEdgeAt (i, false) = redAfter (i, ()) := by decide +revert

private theorem redEdge_terminal (s i : Bool) :
    web.redEdgeAt ((intervals s).endpoint (i, true)) = redBefore s (i, ()) := by
  decide +revert

/-- The normalized initial blue edge is the prescribed edge before
that ordered binding side (BHPW Figure 1, l.478–487, 514–523). -/
theorem closing_blueBefore (c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G) (i : Bool) (j : Fin 2) :
    (G.corners false).edgeBefore (closingIntervalEquiv G.intervals i, j) =
      blueBefore c (i, j) := by
  have hv := h (G.intervals.endpoint (closingIntervalEquiv G.intervals i, false)) j
  rw [foam_blueEdgeAt] at hv
  simp only [WebPrefoam.blueEdgeAt,
    G.intervals.intervalAt_endpoint (closingIntervalEquiv G.intervals i) false,
    G.intervals.terminalAt_endpoint (closingIntervalEquiv G.intervals i) false,
    Bool.false_eq_true, ite_false] at hv
  rw [closingIntervalEquiv_initial] at hv
  exact hv.symm.trans (adjacentEdge_initial c i j)

/-- The terminal blue edge is transported with the actual closing
matching, retaining the ordered side (BHPW l.478–487, 514–523). -/
theorem closing_blueAfter (c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G) (i : Bool) (j : Fin 2) :
    (G.corners false).edgeAfter (closingIntervalEquiv G.intervals i, j) =
      blueAfter (closingSaddle G) c (i, j) := by
  have hv := h (G.intervals.endpoint (closingIntervalEquiv G.intervals i, true)) j
  rw [foam_blueEdgeAt] at hv
  simp only [WebPrefoam.blueEdgeAt,
    G.intervals.intervalAt_endpoint (closingIntervalEquiv G.intervals i) true,
    G.intervals.terminalAt_endpoint (closingIntervalEquiv G.intervals i) true, ite_true] at hv
  rw [closingIntervalEquiv_endpoint] at hv
  exact hv.symm.trans (adjacentEdge_terminal _ c i j)

/-- The regular edge before a red binding side is uniquely determined
by its endpoint (BHPW Figure 1, l.478–487, 514–523). -/
theorem closing_redBefore (G : WebPrefoam web) (i : Bool) :
    (G.corners true).edgeBefore (closingIntervalEquiv G.intervals i, ()) =
      redBefore (closingSaddle G) (i, ()) := by
  have hv := (G.corners true).edgeBefore_vertex (closingIntervalEquiv G.intervals i, ())
  change web.toClosedWeb.incident
    (((G.corners true).edgeBefore (closingIntervalEquiv G.intervals i, ())).val, true) =
      G.intervals.endpoint (closingIntervalEquiv G.intervals i, true) at hv
  have he := congrArg web.redEdgeAt hv
  rw [web.redEdgeAt_incident, closingIntervalEquiv_endpoint] at he
  exact he.trans (redEdge_terminal _ i)

/-- The regular edge after a red binding side is fixed by its initial
endpoint (BHPW Figure 1, l.478–487, 514–523). -/
theorem closing_redAfter (G : WebPrefoam web) (i : Bool) :
    (G.corners true).edgeAfter (closingIntervalEquiv G.intervals i, ()) = redAfter (i, ()) := by
  have hv := (G.corners true).edgeAfter_vertex (closingIntervalEquiv G.intervals i, ())
  change web.toClosedWeb.incident
    (((G.corners true).edgeAfter (closingIntervalEquiv G.intervals i, ())).val, false) =
      G.intervals.endpoint (closingIntervalEquiv G.intervals i, false) at hv
  have he := congrArg web.redEdgeAt hv
  rw [web.redEdgeAt_incident, closingIntervalEquiv_initial] at he
  exact he.trans (redEdge_initial i)

/-- Relabel every binding interval while fixing the regular web edges
and every positive, negative or red side (BHPW l.458–487, 514–523). -/
def closingSegmentEquiv (G : WebPrefoam web) (red : Bool) :
    (intervals (closingSaddle G)).Segment red ≃ G.intervals.Segment red :=
  Equiv.sumCongr ((closingIntervalEquiv G.intervals).prodCongr (Equiv.refl _)) (Equiv.refl _)

/-- The interval bijection transports the complete actual corner
permutation, rather than only its endpoints or component count
(BHPW l.458–487, 514–523, 774). -/
theorem closingSegmentEquiv_next (c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G) (red : Bool)
    (a : (intervals (closingSaddle G)).Segment red) :
    (G.corners red).next (closingSegmentEquiv G red a) =
      closingSegmentEquiv G red ((corners (closingSaddle G) c red).next a) := by
  cases red with
  | false =>
    rcases a with ⟨i, j⟩ | e
    · change (G.corners false).next (.inl (closingIntervalEquiv G.intervals i, j)) = _
      rw [FacetCorners.next_edgeAfter, closing_blueAfter c G h]
      rfl
    · obtain ⟨⟨i, j⟩, rfl⟩ := (blueBefore c).surjective e
      change (G.corners false).next (.inr (blueBefore c (i, j))) = _
      conv_lhs => rw [← closing_blueBefore c G h]
      rw [FacetCorners.next_edgeBefore]
      change _ = closingSegmentEquiv G false
        (.inl ((blueBefore c).symm (blueBefore c (i, j))))
      rw [Equiv.symm_apply_apply]
      rfl
  | true =>
    rcases a with ⟨i, ⟨⟩⟩ | e
    · change (G.corners true).next (.inl (closingIntervalEquiv G.intervals i, ())) = _
      rw [FacetCorners.next_edgeAfter, closing_redAfter]
      rfl
    · obtain ⟨⟨i, ⟨⟩⟩, rfl⟩ := (redBefore (closingSaddle G)).surjective e
      change (G.corners true).next (.inr (redBefore (closingSaddle G) (i, ()))) = _
      conv_lhs => rw [← closing_redBefore G]
      rw [FacetCorners.next_edgeBefore]
      change _ = closingSegmentEquiv G true
        (.inl ((redBefore (closingSaddle G)).symm (redBefore (closingSaddle G) (i, ()))))
      rw [Equiv.symm_apply_apply]
      rfl

/-- The inverse relabeling also transports each complete corner step
(BHPW l.458–487, 514–523). -/
theorem closingSegmentEquiv_symm_next (c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G) (red : Bool)
    (a : G.intervals.Segment red) :
    (closingSegmentEquiv G red).symm ((G.corners red).next a) =
      (corners (closingSaddle G) c red).next ((closingSegmentEquiv G red).symm a) := by
  simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
    congrArg (closingSegmentEquiv G red).symm
      (closingSegmentEquiv_next c G h red ((closingSegmentEquiv G red).symm a))

/-- The interval classification transports the actual cut-boundary
circles of both colors, retaining the two ordered blue sides
(BHPW l.458–487, 514–523, 774). -/
def closingCircleEquiv (c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G) (red : Bool) :
    (corners (closingSaddle G) c red).Circle ≃ (G.corners red).Circle where
  toFun := BoundaryCycles.lift _ (fun a => ⟦closingSegmentEquiv G red a⟧) (fun a =>
    (congrArg (Quotient.mk _) (closingSegmentEquiv_next c G h red a).symm).trans
      ((G.corners red).circle_next (closingSegmentEquiv G red a)))
  invFun := BoundaryCycles.lift _ (fun a => ⟦(closingSegmentEquiv G red).symm a⟧) (fun a =>
    (congrArg (Quotient.mk _) (closingSegmentEquiv_symm_next c G h red a)).trans
      ((corners (closingSaddle G) c red).circle_next ((closingSegmentEquiv G red).symm a)))
  left_inv := by
    intro k
    induction k using Quotient.inductionOn with
    | h a =>
      change (⟦(closingSegmentEquiv G red).symm (closingSegmentEquiv G red a)⟧ :
        (corners (closingSaddle G) c red).Circle) = ⟦a⟧
      rw [Equiv.symm_apply_apply]
  right_inv := by
    intro k
    induction k using Quotient.inductionOn with
    | h a =>
      change (⟦closingSegmentEquiv G red ((closingSegmentEquiv G red).symm a)⟧ :
        (G.corners red).Circle) = ⟦a⟧
      rw [Equiv.apply_symm_apply]

/-- The original external elementary disk facets of an arbitrary
compatible closure have the canonical indices, obtained from their
actual corner cycles (BHPW l.458–487, 514–523, 728–747). -/
def closingDiskFacetEquiv (c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G) (red : Bool) :
    (G.corners red).Boundary Empty ≃ DiskIndex (closingSaddle G) red :=
  match red with
  | false => ((Equiv.emptySum _ _).trans (Equiv.emptySum _ _)).trans
      ((closingCircleEquiv c G h false).symm.trans (blueCircleEquiv (closingSaddle G) c))
  | true => ((Equiv.emptySum _ _).trans (Equiv.emptySum _ _)).trans
      ((closingCircleEquiv c G h true).symm.trans (redCircleEquiv (closingSaddle G)))

end ExoticS4.Gl2.Blanchet.SignedSaddle
