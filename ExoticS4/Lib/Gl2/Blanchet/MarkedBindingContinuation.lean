module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedExternalInterface
public import ExoticS4.Lib.Gl2.Blanchet.PartialBoundaryCycles

/-!
# Ordered binding continuation after marked regular sewing

At a common trivalent flag, suppression joins the actual original
ordered binding sides. The common induced orientations are opposite; positive and
negative blue sides are compared using the given local compatibility
(BHPW Figure 1, l.458–487, (2.19)–(2.20), l.616–627;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)

/-- A step between actual nonregular binding pieces is retained when
regular pieces are contracted (BHPW Figure 1, l.478–487, 616–620). -/
theorem bindingNext_of_remainingNext {x y : D.BindingPiece}
    (h : D.remainingNext x.val = y.val) : D.bindingNext x = y := by
  apply (RegularContinuation.suppressionNext D.remainingNext
    D.IsRegular).trace_apply_of_apply_inl_eq_inl
  apply (RegularContinuation.suppressionPartition D.IsRegular).injective
  simp only [RegularContinuation.suppressionNext, Equiv.permCongr_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]
  simpa [RegularContinuation.suppressionPartition] using h

end ExoticS4.Gl2.Blanchet.MarkedSewing

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- At the initial end of a selected regular interval, opposite induced
binding corners continue into one another
(BHPW Figure 1, l.478–487, 616–627). -/
theorem remainingNext_common_after (a : (D.sewing red).Interval)
    (s : F.intervals.Interval × FacetSide red) (t : G.intervals.Interval × FacetSide red)
    (hl : (D.sewing red).endpointLeft a false = some (((F.corners red).edgeAfter s).val, false))
    (hr : (D.sewing red).endpointRight a false = some (((G.corners red).edgeBefore t).val, true)) :
    (D.sewing red).remainingNext ((D.sewing red).originalBindingPiece (.inl s)).val =
      ((D.sewing red).originalBindingPiece (.inr t)).val := by
  have hla := (endpoint_injective F red _ _ hl
    (endpoint_afterBinding F red (D.sewing red).circleLeft (D.sewing red).marksLeft s)).1
  have hra := (endpoint_injective G red _ _ hr
    (endpoint_beforeBinding G red (D.sewing red).circleRight (D.sewing red).marksRight t)).1
  have hb : (D.sewing red).portBeforeRemaining a false =
      ((D.sewing red).originalBindingPiece (.inl s)).val := by
    apply Subtype.ext
    change Sum.inl ((next F red _ _).symm ((D.sewing red).leftPiece a)) = _
    have hv := congrArg Subtype.val hla
    change (D.sewing red).leftPiece a = _ at hv
    rw [hv, ← next_bindingPiece, Equiv.symm_apply_apply]
    rfl
  have ha : (D.sewing red).portAfterRemaining a false =
      ((D.sewing red).originalBindingPiece (.inr t)).val := by
    apply Subtype.ext
    simp only [MarkedSewing.portAfterRemaining, MarkedSewing.portAfter_false]
    have hv := congrArg Subtype.val hra
    change (D.sewing red).rightPiece a = _ at hv
    rw [hv, next_beforeBinding]
    rfl
  rw [← hb, (D.sewing red).remainingNext_port, ha]

/-- At the terminal end of a selected regular interval, sewing
continues from the second binding side to the first
(BHPW Figure 1, l.478–487, 616–627). -/
theorem remainingNext_common_before (a : (D.sewing red).Interval)
    (s : F.intervals.Interval × FacetSide red) (t : G.intervals.Interval × FacetSide red)
    (hl : (D.sewing red).endpointLeft a true = some (((F.corners red).edgeBefore s).val, true))
    (hr : (D.sewing red).endpointRight a true = some (((G.corners red).edgeAfter t).val, false)) :
    (D.sewing red).remainingNext ((D.sewing red).originalBindingPiece (.inr t)).val =
      ((D.sewing red).originalBindingPiece (.inl s)).val := by
  have hla := (endpoint_injective F red _ _ hl
    (endpoint_beforeBinding F red (D.sewing red).circleLeft (D.sewing red).marksLeft s)).1
  have hra := (endpoint_injective G red _ _ hr
    (endpoint_afterBinding G red (D.sewing red).circleRight (D.sewing red).marksRight t)).1
  have hb : (D.sewing red).portBeforeRemaining a true =
      ((D.sewing red).originalBindingPiece (.inr t)).val := by
    apply Subtype.ext
    change Sum.inr ((next G red _ _).symm ((D.sewing red).rightPiece a)) = _
    have hv := congrArg Subtype.val hra
    change (D.sewing red).rightPiece a = _ at hv
    rw [hv, ← next_bindingPiece, Equiv.symm_apply_apply]
    rfl
  have ha : (D.sewing red).portAfterRemaining a true =
      ((D.sewing red).originalBindingPiece (.inl s)).val := by
    apply Subtype.ext
    simp only [MarkedSewing.portAfterRemaining, MarkedSewing.portAfter_true]
    have hv := congrArg Subtype.val hla
    change (D.sewing red).leftPiece a = _ at hv
    rw [hv, next_beforeBinding]
    rfl
  rw [← hb, (D.sewing red).remainingNext_port, ha]


/-- The orientation of each common flag is determined by its color and
the binding endpoint orientation (BHPW Figure 1, l.478–487). -/
theorem flagAt_orientation (v : D.Vertex) (k : Fin 3)
    (hc : (D.ends (v, k)).1 = red) :
    (D.flagAt red v k hc).2 = (F.intervals.terminalAt (D.vertexLeft v) ^^ !red) := by
  have he := ((D.sewing red).endpointLeft_color (D.endpointLeft_flagAt red v k hc)).2
  have ho := W.odd_orientation (W.ends (D.vertexLeft v, k))
  rw [W.toClosedWeb.incident_ends] at ho
  have hr := ((D.sewing red).endpointLeft_color (D.endpointLeft_flagAt red v k hc)).1
  rw [hr] at ho
  rw [← he, BindingIntervals.terminalAt_eq_orientation]
  cases red <;> simp_all

/-- At a common terminal binding endpoint, ordered side compatibility
identifies the actual suppressed successor on the opposite input
(BHPW Figure 1, l.478–487, 616–627). -/
theorem remainingNext_common_left (h : D.Compatible) (v : D.Vertex) (s : FacetSide red)
    (ht : F.intervals.terminalAt (D.vertexLeft v) = !red) :
    (D.sewing red).remainingNext ((D.sewing red).originalBindingPiece
      (.inl (F.intervals.intervalAt (D.vertexLeft v), s))).val =
    ((D.sewing red).originalBindingPiece
      (.inr (G.intervals.intervalAt (D.vertexRight v), s))).val := by
  have htr : G.intervals.terminalAt (D.vertexRight v) = red := by
    simpa only [Bool.not_not] using
      (D.terminalAt_common_right v).trans (congrArg Bool.not ht)
  have hk : ∃ k : Fin 3, (D.ends (v, k)).1 = red ∧
      ((F.corners red).edgeAfter (F.intervals.intervalAt (D.vertexLeft v), s)).val =
        (W.ends (D.vertexLeft v, k)).1 ∧
      ((G.corners red).edgeBefore (G.intervals.intervalAt (D.vertexRight v), s)).val =
        (V.ends (D.vertexRight v, k)).1 := by
    cases red
    · simpa only [WebPrefoam.blueEdgeAt, ht, htr, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte] using h v s
    · cases s
      refine ⟨0, D.ends_color v 0, ?_, ?_⟩
      · rw [FacetCorners.red_edgeAfter]
        rw [show F.intervals.endpoint (F.intervals.intervalAt (D.vertexLeft v), false) =
          D.vertexLeft v from by
            simpa only [ht, Bool.not_true] using F.intervals.endpoint_at (D.vertexLeft v)]
        rfl
      · rw [FacetCorners.red_edgeBefore]
        rw [show G.intervals.endpoint (G.intervals.intervalAt (D.vertexRight v), true) =
          D.vertexRight v from by
            simpa only [htr] using G.intervals.endpoint_at (D.vertexRight v)]
        rfl
  obtain ⟨k, hc, hl, hr⟩ := hk
  have hb : (D.flagAt red v k hc).2 = false := by
    rw [D.flagAt_orientation red v k hc, ht, Bool.xor_self]
  apply D.remainingNext_common_after red (D.flagAt red v k hc).1
  · have he := D.endpointLeft_flagAt red v k hc
    rw [hb] at he
    have ho := ((D.sewing red).endpointLeft_color he).2
    exact he.trans (congrArg some (Prod.ext hl.symm ho))
  · have he := D.endpointRight_flagAt red v k hc
    rw [hb] at he
    have ho := ((D.sewing red).endpointRight_color he).2
    exact he.trans (congrArg some (Prod.ext hr.symm ho))

/-- At a common initial binding endpoint, ordered side compatibility
identifies the actual suppressed successor on the opposite input
(BHPW Figure 1, l.478–487, 616–627). -/
theorem remainingNext_common_right (h : D.Compatible) (v : D.Vertex) (s : FacetSide red)
    (ht : F.intervals.terminalAt (D.vertexLeft v) = red) :
    (D.sewing red).remainingNext ((D.sewing red).originalBindingPiece
      (.inr (G.intervals.intervalAt (D.vertexRight v), s))).val =
    ((D.sewing red).originalBindingPiece
      (.inl (F.intervals.intervalAt (D.vertexLeft v), s))).val := by
  have htr : G.intervals.terminalAt (D.vertexRight v) = !red :=
    (D.terminalAt_common_right v).trans (congrArg Bool.not ht)
  have hk : ∃ k : Fin 3, (D.ends (v, k)).1 = red ∧
      ((F.corners red).edgeBefore (F.intervals.intervalAt (D.vertexLeft v), s)).val =
        (W.ends (D.vertexLeft v, k)).1 ∧
      ((G.corners red).edgeAfter (G.intervals.intervalAt (D.vertexRight v), s)).val =
        (V.ends (D.vertexRight v, k)).1 := by
    cases red
    · simpa only [WebPrefoam.blueEdgeAt, ht, htr, Bool.false_eq_true, Bool.not_false,
        ↓reduceIte] using h v s
    · cases s
      refine ⟨0, D.ends_color v 0, ?_, ?_⟩
      · rw [FacetCorners.red_edgeBefore]
        rw [show F.intervals.endpoint (F.intervals.intervalAt (D.vertexLeft v), true) =
          D.vertexLeft v from by simpa only [ht] using F.intervals.endpoint_at (D.vertexLeft v)]
        rfl
      · rw [FacetCorners.red_edgeAfter]
        rw [show G.intervals.endpoint (G.intervals.intervalAt (D.vertexRight v), false) =
          D.vertexRight v from by
            simpa only [htr, Bool.not_true] using G.intervals.endpoint_at (D.vertexRight v)]
        rfl
  obtain ⟨k, hc, hl, hr⟩ := hk
  have hb : (D.flagAt red v k hc).2 = true := by
    rw [D.flagAt_orientation red v k hc, ht]
    cases red <;> rfl
  apply D.remainingNext_common_before red (D.flagAt red v k hc).1
  · have he := D.endpointLeft_flagAt red v k hc
    rw [hb] at he
    have ho := ((D.sewing red).endpointLeft_color he).2
    exact he.trans (congrArg some (Prod.ext hl.symm ho))
  · have he := D.endpointRight_flagAt red v k hc
    rw [hb] at he
    have ho := ((D.sewing red).endpointRight_color he).2
    exact he.trans (congrArg some (Prod.ext hr.symm ho))


/-- Regular contraction retains the actual common-vertex continuation
of the first ordered binding side (BHPW Figure 1, l.478–487, 616–627). -/
theorem bindingNext_common_left (h : D.Compatible) (v : D.Vertex) (s : FacetSide red)
    (ht : F.intervals.terminalAt (D.vertexLeft v) = !red) :
    (D.sewing red).bindingNext ((D.sewing red).originalBindingPiece
      (.inl (F.intervals.intervalAt (D.vertexLeft v), s))) =
    (D.sewing red).originalBindingPiece
      (.inr (G.intervals.intervalAt (D.vertexRight v), s)) :=
  (D.sewing red).bindingNext_of_remainingNext (D.remainingNext_common_left red h v s ht)

/-- Regular contraction retains the second-side common-vertex continuation
(BHPW Figure 1, l.478–487, 616–627). -/
theorem bindingNext_common_right (h : D.Compatible) (v : D.Vertex) (s : FacetSide red)
    (ht : F.intervals.terminalAt (D.vertexLeft v) = red) :
    (D.sewing red).bindingNext ((D.sewing red).originalBindingPiece
      (.inr (G.intervals.intervalAt (D.vertexRight v), s))) =
    (D.sewing red).originalBindingPiece
      (.inl (F.intervals.intervalAt (D.vertexLeft v), s)) :=
  (D.sewing red).bindingNext_of_remainingNext (D.remainingNext_common_right red h v s ht)

/-- The contracted boundary circle of each original ordered side
(BHPW Figure 1, l.478–487, 616–620). -/
def originalSideCycle (s : (D.sewing red).OriginalSide) :
    BoundaryCycles (D.sewing red).bindingNext := ⟦(D.sewing red).originalBindingPiece s⟧

/-- At a common vertex the same ordered sides lie on the same actual
contracted cut-boundary circle (BHPW Figure 1, l.478–487, 616–627). -/
theorem originalSideCycle_common (h : D.Compatible) (v : D.Vertex) (s : FacetSide red) :
    D.originalSideCycle red (.inl (F.intervals.intervalAt (D.vertexLeft v), s)) =
      D.originalSideCycle red (.inr (G.intervals.intervalAt (D.vertexRight v), s)) := by
  classical
  by_cases ht : F.intervals.terminalAt (D.vertexLeft v) = !red
  · change (⟦(D.sewing red).originalBindingPiece _⟧ :
        BoundaryCycles (D.sewing red).bindingNext) = ⟦_⟧
    rw [← D.bindingNext_common_left red h v s ht]
    exact (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left)).symm
  · have ht' : F.intervals.terminalAt (D.vertexLeft v) = red := by
      cases red <;> cases he : F.intervals.terminalAt (D.vertexLeft v) <;> simp_all
    change (⟦(D.sewing red).originalBindingPiece _⟧ :
        BoundaryCycles (D.sewing red).bindingNext) = ⟦_⟧
    rw [← D.bindingNext_common_right red h v s ht']
    exact Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left)

/-- The actual boundary circle attached to each ordered continued
binding side, using the original interval quotient
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
def continuedCycle (h : D.Compatible) (s : FacetSide red) :
    D.ContinuedBinding → BoundaryCycles (D.sewing red).bindingNext :=
  Quot.lift
    (Sum.elim (fun i => D.originalSideCycle red (.inl (i, s)))
      (fun j => D.originalSideCycle red (.inr (j, s))))
    (fun _ _ ⟨v, ha, hb⟩ => ha ▸ hb ▸ D.originalSideCycle_common red h v s)

/-- The original first-side occurrence retains its continued circle
(BHPW Figure 1, l.478–487). -/
@[simp] theorem continuedCycle_left (h : D.Compatible) (s : FacetSide red)
    (i : F.intervals.Interval) :
    D.continuedCycle red h s (D.bindingClass (.inl i)) = D.originalSideCycle red (.inl (i, s))
      := rfl

/-- The original second-side occurrence retains its continued circle
(BHPW Figure 1, l.478–487). -/
@[simp] theorem continuedCycle_right (h : D.Compatible) (s : FacetSide red)
    (i : G.intervals.Interval) :
    D.continuedCycle red h s (D.bindingClass (.inr i)) = D.originalSideCycle red (.inr (i, s))
      := rfl

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
