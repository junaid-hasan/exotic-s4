module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedEdgeIntervalContraction
public import ExoticS4.Lib.Gl2.Blanchet.IntervalEndpointPositions

/-!
# Both original endpoints of coarsened edge intervals

Suppressing internal marks preserves whether each endpoint is an
original trivalent edge end or a regular marked point. The two original
oriented edge ends are retained separately
(BHPW Figure 1, l.478–487, (2.19), l.616–620, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation IntervalCommonRefinement

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)
  (e : {e : W.Edge // W.redEdge e = red})
  {S : Type} (K : WebPrefoam W) (selected : S ↪ W.CircleOf red)
  (m : Regular red selected → ℕ)
  (hm : m (.inl e) = edgeContractedMarks F red circle n R hR e)

/-- The initial endpoint of every coarsened actual edge interval is
exactly its original oriented endpoint (BHPW l.478–487, 616–620, 774). -/
theorem edgeMarkedSelectionOn_initial_endpoint (a : EdgeInterval F red circle n R e) :
    endpoint K red selected m
        (edgeMarkedSelectionOn F red circle n R hR e K selected m hm a) false =
      endpoint F red circle n ((regularPieceEquiv F red circle n).symm
        ⟨.inl e, edgeIntervalStart F red circle n R e a⟩) false := by
  change (if (pieceIndex (edgeContractedEndpoints F red circle n R hR e) (m (.inl e))
    ((edgeContractedMarks_card F red circle n R hR e).trans (congrArg (· + 2) hm.symm))
    (edgeContractedSelection F red circle n R hR e a)).val = 0 then some (e.val, false) else none) =
      (if (edgeIntervalStart F red circle n R e a).val = 0 then some (e.val, false) else none)
  simp only [pieceIndex_val_zero_iff _ _ _
    (zero_mem_edgeContractedEndpoints F red circle n R hR e)]
  rfl


/-- The terminal endpoint of every coarsened actual edge interval is
exactly its original oriented endpoint (BHPW l.478–487, 616–620, 774). -/
theorem edgeMarkedSelectionOn_terminal_endpoint (a : EdgeInterval F red circle n R e) :
    endpoint K red selected m (edgeMarkedSelectionOn F red circle n R hR e K selected m hm a) true =
      endpoint F red circle n ((regularPieceEquiv F red circle n).symm
        ⟨.inl e, edgeIntervalEnd F red circle n R hR e a⟩) true := by
  change (if (pieceIndex (edgeContractedEndpoints F red circle n R hR e) (m (.inl e))
    ((edgeContractedMarks_card F red circle n R hR e).trans (congrArg (· + 2) hm.symm))
    (edgeContractedSelection F red circle n R hR e a)).val = m (.inl e)
      then some (e.val, true) else none) =
    (if (edgeIntervalEnd F red circle n R hR e a).val = n (.inl e)
      then some (e.val, true) else none)
  simp only [pieceIndex_val_last_iff _ _ _ (n (.inl e) + 1)
    (last_mem_edgeContractedEndpoints F red circle n R hR e)
    (fun x hx => Nat.le_of_lt_succ (Finset.mem_range.mp ((mem_suppress _ _ _).mp hx).1))]
  change (if (edgeIntervalEnd F red circle n R hR e a).val + 1 = n (.inl e) + 1
    then some (e.val, true) else none) = _
  simp only [Nat.add_right_cancel_iff]

/-- The coarsened initial endpoint is the actual original interval's
initial endpoint, with no proposed original position
(BHPW l.478–487, 616–620, 774). -/
theorem edgeMarkedSelectionOn_initial_actual (a : EdgeInterval F red circle n R e) :
    endpoint K red selected m
        (edgeMarkedSelectionOn F red circle n R hR e K selected m hm a) false =
      endpoint F red circle n ⟨a.val.val.val, hR _ a.val.val.property⟩ false :=
  (edgeMarkedSelectionOn_initial_endpoint F red circle n R hR e K selected m hm a).trans
    (congrArg (fun x => endpoint F red circle n x false)
      (Subtype.ext (edgeIntervalStart_spec F red circle n R e a).symm))

/-- The coarsened terminal endpoint is the actual original interval's
terminal endpoint (BHPW l.478–487, 616–620, 774). -/
theorem edgeMarkedSelectionOn_terminal_actual (a : EdgeInterval F red circle n R e) :
    endpoint K red selected m (edgeMarkedSelectionOn F red circle n R hR e K selected m hm a) true =
      endpoint F red circle n
        ⟨(endpoints (next F red circle n) R a.val).val.val,
          hR _ (endpoints (next F red circle n) R a.val).val.property⟩ true :=
  (edgeMarkedSelectionOn_terminal_endpoint F red circle n R hR e K selected m hm a).trans
    (congrArg (fun x => endpoint F red circle n x true)
      (Subtype.ext (edgeIntervalEnd_spec F red circle n R hR e a).1.symm))

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
