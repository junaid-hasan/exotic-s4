module

public import ExoticS4.Lib.Gl2.Blanchet.ClosedBindingCycles

/-!
# Boundary cycles meeting the external web

The cycles meeting open continued bindings are characterized by the presence
of an unsewn regular edge. Newly closed binding-side cycles are precisely
the remaining cycles (BHPW Figure 1, l.458–487, 597–627, 728–740;
F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace BicoloredWeb.Embedding

variable {W V : BicoloredWeb} (ι : W.Embedding V)

/-- A regular edge is selected precisely when either prescribed endpoint
is selected (BHPW l.393–403, 458–487, 597–627). -/
theorem incident_mem_range_iff (e : V.Edge) (b : Bool) :
    V.toClosedWeb.incident (e, b) ∈ Set.range ι.vertex ↔ e ∈ Set.range ι.edge := by
  obtain ⟨⟨v, k⟩, he⟩ := V.ends.surjective (e, b)
  have hv : V.toClosedWeb.incident (e, b) = v := he ▸ V.toClosedWeb.incident_ends v k
  simpa only [hv, he] using (ι.edge_mem_range_iff v k).symm

end BicoloredWeb.Embedding

namespace FacetCorners

variable {W V : BicoloredWeb} {I : BindingIntervals V} {red : Bool}
  (C : FacetCorners V I red) (ι : W.Embedding V)

/-- The regular edge after an external terminal binding corner is unsewn
(BHPW Figure 1, l.478–487, 597–627). -/
theorem edgeAfter_not_selected (i : I.Interval) (s : FacetSide red)
    (hn : I.endpoint (i, !red) ∉ Set.range ι.vertex) :
    (C.edgeAfter (i, s)).val ∉ Set.range ι.edge := by
  have hv : V.toClosedWeb.incident ((C.edgeAfter (i, s)).val, false) =
      I.endpoint (i, !red) := by
    simpa only [BindingIntervals.vertex, Bool.true_xor] using C.edgeAfter_vertex (i, s)
  exact fun he => hn (hv ▸ ((ι.incident_mem_range_iff _ false).mpr he))

/-- The regular edge before an external initial binding corner is unsewn
(BHPW Figure 1, l.478–487, 597–627). -/
theorem edgeBefore_not_selected (i : I.Interval) (s : FacetSide red)
    (hn : I.endpoint (i, red) ∉ Set.range ι.vertex) :
    (C.edgeBefore (i, s)).val ∉ Set.range ι.edge := by
  have hv : V.toClosedWeb.incident ((C.edgeBefore (i, s)).val, true) =
      I.endpoint (i, red) := by
    simpa only [BindingIntervals.vertex, Bool.false_xor] using C.edgeBefore_vertex (i, s)
  exact fun he => hn (hv ▸ ((ι.incident_mem_range_iff _ true).mpr he))

end FacetCorners

namespace PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.Embedding U)

/-- The reduced cut-boundary set is finite (BHPW l.458–487). -/
local instance externalBindingBoundaryFintype (red : Bool) :
    Fintype (BindingBoundary F G ι κ red) := Fintype.ofFinite _

/-- Recognize regular segment symbols retained on the external web
(BHPW l.458–487, 597–627). -/
def IsExternalRegular (red : Bool) :
    F.intervals.Segment red ⊕ G.intervals.Segment red → Prop
  | .inl (.inr e) => e.val ∉ Set.range ι.edge
  | .inr (.inr e) => e.val ∉ Set.range κ.edge
  | _ => False

/-- The cycle of the following first-side regular edge contains the
specified ordered binding side (BHPW Figure 1, l.478–487). -/
theorem segmentCycle_edgeAfter_left (h : Compatible F G ι κ) (red : Bool)
    (i : F.intervals.Interval) (s : FacetSide red) :
    segmentCycle F G ι κ red (.inl (.inr ((F.corners red).edgeAfter (i, s)))) =
      continuedCycle F G ι κ h red s (bindingClass F G ι κ (.inl i)) := by
  change segmentCycle F G ι κ red _ = segmentCycle F G ι κ red (.inl (.inl (i, s)))
  simpa only [next_binding_left, FacetCorners.next_edgeAfter] using
    (segmentCycle_next F G ι κ red (.inl (.inl (i, s))))

/-- After reflection, the preceding regular edge lies on the binding-side
cycle (BHPW Figure 1, l.478–487, 597–627). -/
theorem segmentCycle_edgeBefore_right (h : Compatible F G ι κ) (red : Bool)
    (i : G.intervals.Interval) (s : FacetSide red) :
    segmentCycle F G ι κ red (.inr (.inr ((G.corners red).edgeBefore (i, s)))) =
      continuedCycle F G ι κ h red s (bindingClass F G ι κ (.inr i)) := by
  have hn : (G.corners red).next.symm (.inl (i, s)) =
      .inr ((G.corners red).edgeBefore (i, s)) := by
    rw [← (G.corners red).next_edgeBefore (i, s), Equiv.symm_apply_apply]
  change segmentCycle F G ι κ red _ = segmentCycle F G ι κ red (.inr (.inl (i, s)))
  simpa only [next_binding_right, hn] using
    (segmentCycle_next F G ι κ red (.inr (.inl (i, s))))

/-- Every cycle meeting an open continued binding contains an actual
external regular edge, rather than only sewn subdivisions
(BHPW Figure 1, l.478–487, 597–627). -/
theorem openBindingCycle_has_external (h : Compatible F G ι κ) (red : Bool)
    (c : OpenContinuedBinding F G ι κ) (s : FacetSide red) :
    ∃ a, IsExternalRegular F G ι κ red a ∧
      segmentCycle F G ι κ red a = continuedCycle F G ι κ h red s c.val := by
  have hb := binding_intervalEndpoints F G ι κ c (!red)
  have ho := orientation_intervalEndpoints F G ι κ c (!red)
  rcases ha : intervalEndpoints F G ι κ (c, !red) with ⟨v, hv⟩ | ⟨v, hv⟩
  all_goals simp only [ha, externalOrientation, externalBinding,
    Sum.elim_inl, Sum.elim_inr] at hb ho
  · refine ⟨.inl (.inr ((F.corners red).edgeAfter (F.intervals.intervalAt v, s))), ?_, ?_⟩
    · exact (F.corners red).edgeAfter_not_selected ι _ s
        (by simpa only [← ho, BindingIntervals.endpoint_at] using hv)
    · exact (segmentCycle_edgeAfter_left F G ι κ h red _ s).trans
        (congrArg (continuedCycle F G ι κ h red s) hb)
  · have ho' : G.intervals.terminalAt v = red := by
      simpa only [Bool.not_not] using congrArg Bool.not ho
    refine ⟨.inr (.inr ((G.corners red).edgeBefore (G.intervals.intervalAt v, s))), ?_, ?_⟩
    · exact (G.corners red).edgeBefore_not_selected κ _ s
        (by simpa only [← ho', BindingIntervals.endpoint_at] using hv)
    · exact (segmentCycle_edgeBefore_right F G ι κ h red _ s).trans
        (congrArg (continuedCycle F G ι κ h red s) hb)

/-- An unsewn first-side regular edge lies on a cycle meeting an open
binding, as witnessed by its initial vertex (BHPW l.458–487, 597–627). -/
theorem external_left_has_openBinding (h : Compatible F G ι κ) (red : Bool)
    (e : {e : V.Edge // V.redEdge e = red}) (he : e.val ∉ Set.range ι.edge) :
    ∃ x : OpenContinuedBinding F G ι κ × FacetSide red,
      continuedCycle F G ι κ h red x.2 x.1.val = segmentCycle F G ι κ red (.inl (.inr e)) := by
  have hs : (F.corners red).edgeAfter ((F.corners red).sideBefore e) = e :=
    (F.corners red).edgeAfterEquiv.apply_symm_apply e
  have hj : V.toClosedWeb.incident (e.val, false) =
      F.intervals.endpoint (((F.corners red).sideBefore e).1, !red) := by
    simpa only [BindingIntervals.vertex, hs, Bool.true_xor] using
      (F.corners red).edgeAfter_vertex ((F.corners red).sideBefore e)
  have hv : F.intervals.endpoint (((F.corners red).sideBefore e).1, !red) ∉
      Set.range ι.vertex := fun hh => he ((ι.incident_mem_range_iff e.val false).mp (hj.symm ▸ hh))
  refine ⟨(openBindingAt F G ι κ (.inl ⟨_, hv⟩), ((F.corners red).sideBefore e).2), ?_⟩
  simpa only [hs, openBindingAt, externalBinding, Sum.elim_inl,
    BindingIntervals.intervalAt_endpoint, bindingClass] using
    (segmentCycle_edgeAfter_left F G ι κ h red
      ((F.corners red).sideBefore e).1 ((F.corners red).sideBefore e).2).symm

/-- An unsewn reflected regular edge lies on a cycle meeting an open
binding, as witnessed by its terminal vertex (BHPW l.458–487, 597–627). -/
theorem external_right_has_openBinding (h : Compatible F G ι κ) (red : Bool)
    (e : {e : U.Edge // U.redEdge e = red}) (he : e.val ∉ Set.range κ.edge) :
    ∃ x : OpenContinuedBinding F G ι κ × FacetSide red,
      continuedCycle F G ι κ h red x.2 x.1.val = segmentCycle F G ι κ red (.inr (.inr e)) := by
  have hs : (G.corners red).edgeBefore ((G.corners red).sideAfter e) = e :=
    (G.corners red).edgeBeforeEquiv.apply_symm_apply e
  have hj : U.toClosedWeb.incident (e.val, true) =
      G.intervals.endpoint (((G.corners red).sideAfter e).1, red) := by
    simpa only [BindingIntervals.vertex, hs, Bool.false_xor] using
      (G.corners red).edgeBefore_vertex ((G.corners red).sideAfter e)
  have hv : G.intervals.endpoint (((G.corners red).sideAfter e).1, red) ∉
      Set.range κ.vertex := fun hh => he ((κ.incident_mem_range_iff e.val true).mp (hj.symm ▸ hh))
  refine ⟨(openBindingAt F G ι κ (.inr ⟨_, hv⟩), ((G.corners red).sideAfter e).2), ?_⟩
  simpa only [hs, openBindingAt, externalBinding, Sum.elim_inr,
    BindingIntervals.intervalAt_endpoint, bindingClass] using
    (segmentCycle_edgeBefore_right F G ι κ h red
      ((G.corners red).sideAfter e).1 ((G.corners red).sideAfter e).2).symm

/-- A boundary cycle meets an open binding if and only if it contains
an unsewn regular edge of the external web (BHPW l.458–487, 597–627). -/
theorem openBindingCycle_iff_external (h : Compatible F G ι κ) (red : Bool)
    (c : BoundaryCycles (next F G ι κ red)) :
    (∃ x : OpenContinuedBinding F G ι κ × FacetSide red,
      continuedCycle F G ι κ h red x.2 x.1.val = c) ↔
      ∃ a, IsExternalRegular F G ι κ red a ∧ segmentCycle F G ι κ red a = c := by
  constructor
  · rintro ⟨⟨d, s⟩, rfl⟩
    exact openBindingCycle_has_external F G ι κ h red d s
  · rintro ⟨a, ha, rfl⟩
    rcases a with (s | e) | (s | e)
    · exact ha.elim
    · exact external_left_has_openBinding F G ι κ h red e ha
    · exact ha.elim
    · exact external_right_has_openBinding F G ι κ h red e ha

/-- Sewn boundary cycles containing an actual regular edge of the
external web (BHPW l.458–487, 597–627). -/
abbrev ExternalBoundaryCycle (red : Bool) :=
  {c : BoundaryCycles (next F G ι κ red) //
    ∃ a, IsExternalRegular F G ι κ red a ∧ segmentCycle F G ι κ red a = c}

/-- Geometric external cycles are precisely the cycles meeting open
continued bindings (BHPW l.458–487, 597–627). -/
def openBindingCycleEquivExternal (h : Compatible F G ι κ) (red : Bool) :
    OpenBindingCycle F G ι κ h red ≃ ExternalBoundaryCycle F G ι κ red :=
  Equiv.subtypeEquivRight (openBindingCycle_iff_external F G ι κ h red)

/-- Every new cut-boundary circle is uniquely either a newly closed
ordered binding side or a cycle containing an external regular edge.
This distinguishes closed sides from external cycles without choosing
cyclic representatives (BHPW Figure 1, l.478–487, 597–627, 728–740). -/
def externalCyclePartition (h : Compatible F G ι κ) (red : Bool) :
    (ClosedContinuedBinding F G ι κ × FacetSide red) ⊕ ExternalBoundaryCycle F G ι κ red ≃
      BoundaryCycles (next F G ι κ red) :=
  (Equiv.sumCongr (Equiv.refl _) (openBindingCycleEquivExternal F G ι κ h red).symm).trans
    (bindingCyclePartition F G ι κ h red)

/-- The same classification after suppressing all regular-segment symbols.
Only original interval-side subdivisions remain
(BHPW Figure 1, l.478–487, 597–627, 728–740). -/
def reducedExternalCyclePartition (h : Compatible F G ι κ) (red : Bool) :
    (ClosedContinuedBinding F G ι κ × FacetSide red) ⊕ ExternalBoundaryCycle F G ι κ red ≃
      BoundaryCycles (bindingNext F G ι κ red) :=
  (externalCyclePartition F G ι κ h red).trans (bindingCycleEquiv F G ι κ red)

/-- The closed summand is the actual prescribed binding-side cycle
(BHPW Figure 1, l.478–487, 728–740). -/
theorem reducedExternalCyclePartition_closed (h : Compatible F G ι κ) (red : Bool)
    (c : ClosedContinuedBinding F G ι κ) (s : FacetSide red) :
    reducedExternalCyclePartition F G ι κ h red (.inl (c, s)) =
      bindingCycleEquiv F G ι κ red (continuedCycle F G ι κ h red s c.val) := rfl

/-- The external summand retains its actual sewn boundary cycle
(BHPW l.458–487, 597–627). -/
theorem reducedExternalCyclePartition_external (h : Compatible F G ι κ) (red : Bool)
    (c : ExternalBoundaryCycle F G ι κ red) :
    reducedExternalCyclePartition F G ι κ h red (.inr c) =
      bindingCycleEquiv F G ι κ red c.val := rfl

/-- Each newly closed side has its prescribed actual facet attachment
under the classification (BHPW Figure 1, l.478–487, 728–740). -/
theorem bindingSurface_reducedExternalCyclePartition_closed (h : Compatible F G ι κ)
    (red : Bool) (c : ClosedContinuedBinding F G ι κ) (s : FacetSide red) :
    (bindingSurface F G ι κ red).boundary
      (.inr (reducedExternalCyclePartition F G ι κ h red (.inl (c, s)))) =
        continuedAttachment F G ι κ h red s c.val :=
  bindingSurface_continuedCycle F G ι κ h red s c.val

/-- Each external cycle retains its actual facet attachment under
classification and suppression (BHPW l.458–487, 597–627, 728–740). -/
theorem bindingSurface_reducedExternalCyclePartition_external (h : Compatible F G ι κ)
    (red : Bool) (c : ExternalBoundaryCycle F G ι κ red) :
    (bindingSurface F G ι κ red).boundary
      (.inr (reducedExternalCyclePartition F G ι κ h red (.inr c))) =
        boundary F G ι κ red (.inr c.val) := by
  change boundary F G ι κ red
    (.inr ((bindingCycleEquiv F G ι κ red).symm (bindingCycleEquiv F G ι κ red c.val))) = _
  simp only [Equiv.symm_apply_apply]

end PartialComposition

end ExoticS4.Gl2.Blanchet
