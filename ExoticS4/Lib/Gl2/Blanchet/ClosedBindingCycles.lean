module

public import ExoticS4.Lib.Gl2.Blanchet.PartialBoundaryCycles

/-!
# Newly closed binding sides

A newly closed binding has no external endpoint. Consequently every original
endpoint in that component is sewn. The ordered sides can therefore be
compared along actual boundary-permutation steps, rather than only through
facet attachments (BHPW Figure 1, l.458–487, 597–627, 728–740;
F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)

/-- A newly closed binding has no external vertex (BHPW l.458–487, 597–627). -/
theorem closedBinding_ne_external (c : ClosedContinuedBinding F G ι κ)
    (a : ExternalVertex ι κ) : externalBinding F G ι κ a ≠ c.val := by
  intro h
  exact (Nat.ne_of_gt (show 0 < externalEndpointCount F G ι κ c.val from
    Finite.card_pos_iff.mpr ⟨⟨a, h⟩⟩)) c.property

/-- Every endpoint of an original interval in a newly closed binding is sewn
(BHPW l.458–487, 597–627). -/
theorem closed_endpoint_selected_left (c : ClosedContinuedBinding F G ι κ)
    (i : F.intervals.Interval) (hi : bindingClass F G ι κ (.inl i) = c.val) (b : Bool) :
    F.intervals.endpoint (i, b) ∈ Set.range ι.vertex := by
  classical
  by_contra hn
  exact closedBinding_ne_external F G ι κ c (.inl ⟨_, hn⟩)
    (by simpa only [bindingClass, externalBinding, Sum.elim_inl,
      BindingIntervals.intervalAt_endpoint] using hi)

/-- Every endpoint of an original interval in a newly closed binding is sewn
(BHPW l.458–487, 597–627). -/
theorem closed_endpoint_selected_right (c : ClosedContinuedBinding F G ι κ)
    (i : G.intervals.Interval) (hi : bindingClass F G ι κ (.inr i) = c.val) (b : Bool) :
    G.intervals.endpoint (i, b) ∈ Set.range κ.vertex := by
  classical
  by_contra hn
  exact closedBinding_ne_external F G ι κ c (.inr ⟨_, hn⟩)
    (by simpa only [bindingClass, externalBinding, Sum.elim_inr,
      BindingIntervals.intervalAt_endpoint] using hi)

/-- At a common terminal corner the next two boundary steps reach the
same ordered binding side on the other prefoam (BHPW Figure 1, l.478–487). -/
theorem next_next_common_left (h : Compatible F G ι κ) (red : Bool)
    (v : W.Vertex) (s : FacetSide red)
    (ht : F.intervals.terminalAt (ι.vertex v) = !red) :
    next F G ι κ red (next F G ι κ red
      (.inl (.inl (F.intervals.intervalAt (ι.vertex v), s)))) =
      .inr (.inl (G.intervals.intervalAt (κ.vertex v), s)) := by
  cases red
  · obtain ⟨e, he, he'⟩ := h v s
    simp only [WebPrefoam.blueEdgeAt, terminalAt_common_right F G ι κ v, ht,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at he he'
    exact next_next_side_after F G ι κ false _ _ e he he'
  · cases s
    apply next_next_side_after F G ι κ true _ _ (W.redEdgeAt v)
    · simp only [FacetCorners.red_edgeAfter, ι.redEdgeAt]
      exact congrArg V.redEdgeAt (by simpa only [ht, Bool.not_true] using
        (F.intervals.endpoint_at (ι.vertex v)))
    · simp only [FacetCorners.red_edgeBefore]
      exact (congrArg U.redEdgeAt (by simpa only [terminalAt_common_right F G ι κ v,
        ht, Bool.not_true, Bool.not_false] using
          (G.intervals.endpoint_at (κ.vertex v)))).trans (κ.redEdgeAt v).symm

/-- At a common initial corner the next two boundary steps reach the
same ordered binding side on the other prefoam (BHPW Figure 1, l.478–487). -/
theorem next_next_common_right (h : Compatible F G ι κ) (red : Bool)
    (v : W.Vertex) (s : FacetSide red)
    (ht : F.intervals.terminalAt (ι.vertex v) = red) :
    next F G ι κ red (next F G ι κ red
      (.inr (.inl (G.intervals.intervalAt (κ.vertex v), s)))) =
      .inl (.inl (F.intervals.intervalAt (ι.vertex v), s)) := by
  cases red
  · obtain ⟨e, he, he'⟩ := h v s
    simp only [WebPrefoam.blueEdgeAt, terminalAt_common_right F G ι κ v, ht,
      Bool.false_eq_true, Bool.not_false, ite_false, ite_true] at he he'
    exact next_next_side_before F G ι κ false _ _ e he he'
  · cases s
    apply next_next_side_before F G ι κ true _ _ (W.redEdgeAt v)
    · simp only [FacetCorners.red_edgeBefore, ι.redEdgeAt]
      exact congrArg V.redEdgeAt (by simpa only [ht] using
        (F.intervals.endpoint_at (ι.vertex v)))
    · simp only [FacetCorners.red_edgeAfter]
      exact (congrArg U.redEdgeAt (by simpa only [terminalAt_common_right F G ι κ v,
        ht, Bool.not_true] using
          (G.intervals.endpoint_at (κ.vertex v)))).trans (κ.redEdgeAt v).symm

/-- Each marked original segment records its continued binding and its
ordered side (BHPW Figure 1, l.478–487). -/
def bindingSegmentSide (red : Bool) (a : BindingSegment F G red) :
    ContinuedBinding F G ι κ × FacetSide red :=
  match a with
  | ⟨.inl (.inl (i, s)), _⟩ => (bindingClass F G ι κ (.inl i), s)
  | ⟨.inr (.inl (j, s)), _⟩ => (bindingClass F G ι κ (.inr j), s)
  | ⟨.inl (.inr _), h⟩ => nomatch h
  | ⟨.inr (.inr _), h⟩ => nomatch h

/-- Two steps from an original interval in a newly closed binding cross
one common vertex to the other prefoam (BHPW l.458–487, 597–627). -/
theorem closed_next_next_left (h : Compatible F G ι κ) (red : Bool)
    (i : F.intervals.Interval) (s : FacetSide red)
    (hc : externalEndpointCount F G ι κ (bindingClass F G ι κ (.inl i)) = 0) :
    ∃ v : W.Vertex, F.intervals.intervalAt (ι.vertex v) = i ∧
      next F G ι κ red (next F G ι κ red (.inl (.inl (i, s)))) =
        .inr (.inl (G.intervals.intervalAt (κ.vertex v), s)) := by
  obtain ⟨v, hv⟩ := closed_endpoint_selected_left F G ι κ ⟨_, hc⟩ i rfl (!red)
  have hi : F.intervals.intervalAt (ι.vertex v) = i := by
    simp only [hv, BindingIntervals.intervalAt_endpoint]
  exact ⟨v, hi, by simpa only [hi] using (next_next_common_left F G ι κ h red v s
    (by simp only [hv, BindingIntervals.terminalAt_endpoint]))⟩

/-- Two steps from an original interval in a newly closed binding cross
one common vertex to the other prefoam (BHPW l.458–487, 597–627). -/
theorem closed_next_next_right (h : Compatible F G ι κ) (red : Bool)
    (i : G.intervals.Interval) (s : FacetSide red)
    (hc : externalEndpointCount F G ι κ (bindingClass F G ι κ (.inr i)) = 0) :
    ∃ v : W.Vertex, G.intervals.intervalAt (κ.vertex v) = i ∧
      next F G ι κ red (next F G ι κ red (.inr (.inl (i, s)))) =
        .inl (.inl (F.intervals.intervalAt (ι.vertex v), s)) := by
  obtain ⟨v, hv⟩ := closed_endpoint_selected_right F G ι κ ⟨_, hc⟩ i rfl (!red)
  have hi : G.intervals.intervalAt (κ.vertex v) = i := by
    simp only [hv, BindingIntervals.intervalAt_endpoint]
  exact ⟨v, hi, by simpa only [hi] using (next_next_common_right F G ι κ h red v s
    (by rw [terminalAt_common F G ι κ v, hv, BindingIntervals.terminalAt_endpoint, Bool.not_not]))⟩

/-- On a newly closed binding, the reduced successor preserves both the
actual binding component and the ordered side (BHPW Figure 1, l.478–487). -/
theorem bindingSegmentSide_next_closed (h : Compatible F G ι κ) (red : Bool)
    (a : BindingSegment F G red)
    (hc : externalEndpointCount F G ι κ (bindingSegmentSide F G ι κ red a).1 = 0) :
    bindingSegmentSide F G ι κ red (bindingNext F G ι κ red a) =
      bindingSegmentSide F G ι κ red a := by
  rcases a with ⟨((⟨i, s⟩ | e) | (⟨j, s⟩ | e)), ha⟩
  · obtain ⟨v, hi, hn⟩ := closed_next_next_left F G ι κ h red i s hc
    have heq : bindingNext F G ι κ red ⟨.inl (.inl (i, s)), ha⟩ =
        ⟨.inr (.inl (G.intervals.intervalAt (κ.vertex v), s)), rfl⟩ := Subtype.ext hn
    exact (congrArg (bindingSegmentSide F G ι κ red) heq).trans
      (Prod.ext (by simpa only [bindingSegmentSide, hi] using
        (bindingClass_common F G ι κ v).symm) rfl)
  · exact Bool.noConfusion ha
  · obtain ⟨v, hi, hn⟩ := closed_next_next_right F G ι κ h red j s hc
    have heq : bindingNext F G ι κ red ⟨.inr (.inl (j, s)), ha⟩ =
        ⟨.inl (.inl (F.intervals.intervalAt (ι.vertex v), s)), rfl⟩ := Subtype.ext hn
    exact (congrArg (bindingSegmentSide F G ι κ red) heq).trans
      (Prod.ext (by simpa only [bindingSegmentSide, hi] using (bindingClass_common F G ι κ v)) rfl)
  · exact Bool.noConfusion ha

/-- All segments on a closed binding-side cycle retain that binding and
that ordered side (BHPW Figure 1, l.478–487, 597–627). -/
theorem bindingSegmentSide_sameCycle_closed (h : Compatible F G ι κ) (red : Bool)
    (a b : BindingSegment F G red)
    (hc : externalEndpointCount F G ι κ (bindingSegmentSide F G ι κ red a).1 = 0)
    (hab : (bindingNext F G ι κ red).SameCycle a b) :
    bindingSegmentSide F G ι κ red a = bindingSegmentSide F G ι κ red b := by
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [pow_succ', Equiv.Perm.mul_apply] using ih.trans
      (bindingSegmentSide_next_closed F G ι κ h red _
        ((congrArg (fun x => externalEndpointCount F G ι κ x.1) ih).symm.trans hc)).symm

/-- Include an original interval side among the marked segments
(BHPW Figure 1, l.478–487). -/
def originalBindingSegment (red : Bool)
    (i : F.intervals.Interval ⊕ G.intervals.Interval) (s : FacetSide red) :
    BindingSegment F G red :=
  match i with
  | .inl i => ⟨.inl (.inl (i, s)), rfl⟩
  | .inr j => ⟨.inr (.inl (j, s)), rfl⟩

/-- The marked segment has the specified binding class and side
(BHPW Figure 1, l.478–487). -/
theorem bindingSegmentSide_original (red : Bool)
    (i : F.intervals.Interval ⊕ G.intervals.Interval) (s : FacetSide red) :
    bindingSegmentSide F G ι κ red (originalBindingSegment F G red i s) =
      (bindingClass F G ι κ i, s) := by
  cases i <;> rfl

/-- Suppression maps an original interval side to its marked-segment
cycle, preserving the actual boundary circle (BHPW l.458–487, 597–627). -/
theorem bindingCycleEquiv_original (h : Compatible F G ι κ) (red : Bool)
    (i : F.intervals.Interval ⊕ G.intervals.Interval) (s : FacetSide red) :
    bindingCycleEquiv F G ι κ red
      (continuedCycle F G ι κ h red s (bindingClass F G ι κ i)) =
      (⟦originalBindingSegment F G red i s⟧ : BoundaryCycles (bindingNext F G ι κ red)) := by
  cases i <;> rfl

/-- A newly closed side shares its boundary cycle only with the same
binding component and ordered side (BHPW Figure 1, l.478–487, 728–740). -/
theorem continuedCycle_eq_closed (h : Compatible F G ι κ) (red : Bool)
    (c : ClosedContinuedBinding F G ι κ) (d : ContinuedBinding F G ι κ)
    (s t : FacetSide red)
    (heq : continuedCycle F G ι κ h red s c.val = continuedCycle F G ι κ h red t d) :
    (c.val, s) = (d, t) := by
  obtain ⟨i, hi⟩ := Quot.exists_rep c.val
  obtain ⟨j, hj⟩ := Quot.exists_rep d
  have hcycle : (⟦originalBindingSegment F G red i s⟧ :
      BoundaryCycles (bindingNext F G ι κ red)) = ⟦originalBindingSegment F G red j t⟧ := by
    simpa only [← show bindingClass F G ι κ i = c.val from hi,
      ← show bindingClass F G ι κ j = d from hj, bindingCycleEquiv_original] using
      congrArg (bindingCycleEquiv F G ι κ red) heq
  have hside := bindingSegmentSide_sameCycle_closed F G ι κ h red
    (originalBindingSegment F G red i s) (originalBindingSegment F G red j t)
    (by simpa only [bindingSegmentSide_original, hi, bindingClass] using c.property)
    (Quotient.exact hcycle)
  simpa only [bindingSegmentSide_original, bindingClass, hi, hj] using hside

/-- Newly closed bindings contribute distinct actual boundary circles
on each prescribed ordered side (BHPW Figure 1, l.478–487, 728–740). -/
theorem closedContinuedCycle_injective (h : Compatible F G ι κ) (red : Bool) :
    Function.Injective (fun x : ClosedContinuedBinding F G ι κ × FacetSide red =>
      continuedCycle F G ι κ h red x.2 x.1.val) := by
  rintro ⟨c, s⟩ ⟨d, t⟩ heq
  exact Prod.ext
    (Subtype.ext (congrArg Prod.fst (continuedCycle_eq_closed F G ι κ h red c d.val s t heq)))
    (congrArg (fun x : ContinuedBinding F G ι κ × FacetSide red => x.2)
      (continuedCycle_eq_closed F G ι κ h red c d.val s t heq))

/-- No newly closed binding side lies on a boundary cycle meeting an
open continued binding (BHPW Figure 1, l.478–487, 597–627). -/
theorem closedContinuedCycle_ne_open (h : Compatible F G ι κ) (red : Bool)
    (c : ClosedContinuedBinding F G ι κ) (d : OpenContinuedBinding F G ι κ)
    (s t : FacetSide red) :
    continuedCycle F G ι κ h red s c.val ≠ continuedCycle F G ι κ h red t d.val := by
  intro heq
  have hc := (congrArg (fun x : ContinuedBinding F G ι κ × FacetSide red =>
    externalEndpointCount F G ι κ x.1) (continuedCycle_eq_closed F G ι κ h red c d.val s t heq))
  simp only [c.property, d.property, reduceCtorEq] at hc

/-- Boundary cycles meeting a continued binding with external endpoints.
Several open bindings may lie on one such cycle (BHPW l.458–487, 597–627). -/
abbrev OpenBindingCycle (h : Compatible F G ι κ) (red : Bool) :=
  {c : BoundaryCycles (next F G ι κ red) //
    ∃ x : OpenContinuedBinding F G ι κ × FacetSide red,
      continuedCycle F G ι κ h red x.2 x.1.val = c}

/-- The complement of the cycles meeting open bindings consists of
exactly one cycle for each newly closed ordered side
(BHPW Figure 1, l.478–487, 597–627, 728–740). -/
def closedBindingCycleEquiv (h : Compatible F G ι κ) (red : Bool) :
    ClosedContinuedBinding F G ι κ × FacetSide red ≃
      {c : BoundaryCycles (next F G ι κ red) //
        ¬∃ x : OpenContinuedBinding F G ι κ × FacetSide red,
          continuedCycle F G ι κ h red x.2 x.1.val = c} :=
  Equiv.ofBijective
    (fun x => ⟨continuedCycle F G ι κ h red x.2 x.1.val,
      fun ⟨y, hy⟩ => closedContinuedCycle_ne_open F G ι κ h red x.1 y.1 x.2 y.2 hy.symm⟩)
    (by
      constructor
      · exact fun _ _ heq => closedContinuedCycle_injective F G ι κ h red
          (congrArg Subtype.val heq)
      · intro c
        obtain ⟨⟨d, s⟩, hd⟩ := continuedCycle_surjective F G ι κ h red c.val
        rcases externalEndpointCount_eq_zero_or_two F G ι κ d with hz | ht
        · exact ⟨(⟨d, hz⟩, s), Subtype.ext hd⟩
        · exact (c.property ⟨(⟨d, ht⟩, s), hd⟩).elim)

open Classical in
/-- Separate newly closed binding sides from cycles meeting open bindings.
The latter may contain several open bindings, so their sides are not
identified injectively with cycles (BHPW Figure 1, l.478–487, 597–627). -/
def bindingCyclePartition (h : Compatible F G ι κ) (red : Bool) :
    (ClosedContinuedBinding F G ι κ × FacetSide red) ⊕ OpenBindingCycle F G ι κ h red ≃
      BoundaryCycles (next F G ι κ red) :=
  (Equiv.sumCongr (closedBindingCycleEquiv F G ι κ h red) (Equiv.refl _)).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun c =>
      ∃ x : OpenContinuedBinding F G ι κ × FacetSide red,
        continuedCycle F G ι κ h red x.2 x.1.val = c)))

/-- The first summand maps to the actual newly closed binding-side cycle
(BHPW Figure 1, l.478–487, 728–740). -/
theorem bindingCyclePartition_closed (h : Compatible F G ι κ) (red : Bool)
    (c : ClosedContinuedBinding F G ι κ) (s : FacetSide red) :
    bindingCyclePartition F G ι κ h red (.inl (c, s)) =
      continuedCycle F G ι κ h red s c.val := rfl

/-- The second summand retains its actual boundary cycle
(BHPW l.458–487, 597–627). -/
theorem bindingCyclePartition_open (h : Compatible F G ι κ) (red : Bool)
    (c : OpenBindingCycle F G ι κ h red) :
    bindingCyclePartition F G ι κ h red (.inr c) = c.val := rfl

/-- The closed summand retains the prescribed ordered facet attachment
(BHPW Figure 1, l.478–487, 728–740). -/
theorem boundary_bindingCyclePartition_closed (h : Compatible F G ι κ) (red : Bool)
    (c : ClosedContinuedBinding F G ι κ) (s : FacetSide red) :
    boundary F G ι κ red (.inr (bindingCyclePartition F G ι κ h red (.inl (c, s)))) =
      continuedAttachment F G ι κ h red s c.val :=
  boundary_continuedCycle F G ι κ h red s c.val

end ExoticS4.Gl2.Blanchet.PartialComposition
