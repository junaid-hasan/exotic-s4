module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCoarsenedSelections
public import ExoticS4.Lib.Gl2.Blanchet.MarkedEdgeCoarsenedEndpoints

/-!
# Both actual endpoints of every coarsened complementary interval

The complete interval selection preserves original trivalent endpoints
and regular ports. Circle intervals have two regular ports, including
when they originally crossed the chosen finite-position cut
(BHPW Figure 1, l.478–487, (2.19)–(2.20), l.616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)

/-- Both ends of an actual circle interval are regular ports; in
particular its initial end is not an original web vertex
(BHPW l.430–432, 478–487, 616–627). -/
theorem circleInterval_initial_endpoint (c : UnselectedCircle red circle)
    (a : CircleInterval F red circle n R c) :
    endpoint F red circle n ⟨a.val.val.val, hR _ a.val.val.property⟩ false = none := by
  obtain ⟨i, hi⟩ := a.property
  exact congrArg (fun x => endpoint F red circle n x false)
    (show (⟨a.val.val.val, hR _ a.val.val.property⟩ : RegularPiece F red circle n) =
      (regularPieceEquiv F red circle n).symm ⟨.inr c, i⟩ from Subtype.ext hi)

/-- The terminal end also remains a regular port on the same actual
original circle (BHPW l.430–432, 478–487, 616–627). -/
theorem circleInterval_terminal_endpoint (c : UnselectedCircle red circle)
    (a : CircleInterval F red circle n R c) :
    endpoint F red circle n
      ⟨(endpoints (next F red circle n) R a.val).val.val,
        hR _ (endpoints (next F red circle n) R a.val).val.property⟩ true = none := by
  obtain ⟨i, hi⟩ := a.property
  have hp := path_sameCycle (next F red circle n) R (endpoints_path _ _ a.val)
  obtain ⟨j, hj⟩ := sameCycle_circle_position F red circle n c i
    (endpoints (next F red circle n) R a.val).val.val
    (by simpa only [hi, regularPieceEquiv_symm_circle] using hp)
  exact congrArg (fun x => endpoint F red circle n x true)
    (show (⟨(endpoints (next F red circle n) R a.val).val.val,
      hR _ (endpoints (next F red circle n) R a.val).val.property⟩ : RegularPiece F red circle n) =
        (regularPieceEquiv F red circle n).symm ⟨.inr c, j⟩ from Subtype.ext hj)

variable {S : Type} (selected : S ↪ W.CircleOf red)
  (hwhole : Set.range selected = Set.range (wholeCircleSelection F red circle n R hR))

/-- Each component selection preserves its actual original initial
endpoint, including original vertices and regular ports
(BHPW l.478–487, 616–627, 774). -/
theorem coarsenedComponentSelection_initial_endpoint (r : Regular red circle)
    (a : ComponentInterval F red circle n R hR r) :
    endpoint F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (coarsenedComponentSelection F red circle n R hR selected hwhole r a) false =
      endpoint F red circle n ⟨a.val.val.val, hR _ a.val.val.property⟩ false := by
  cases r with
  | inl e =>
    exact edgeMarkedSelectionOn_initial_actual F red circle n R hR e F selected
      (coarsenedMarks F red circle n R hR selected hwhole) rfl
      (componentEdgeIntervalEquiv F red circle n R hR e a)
  | inr c =>
    exact (circleInterval_initial_endpoint F red circle n R hR c
      (componentCircleIntervalEquiv F red circle n R hR c a)).symm

/-- Each component selection preserves its actual original terminal
endpoint (BHPW l.478–487, 616–627, 774). -/
theorem coarsenedComponentSelection_terminal_endpoint (r : Regular red circle)
    (a : ComponentInterval F red circle n R hR r) :
    endpoint F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (coarsenedComponentSelection F red circle n R hR selected hwhole r a) true =
      endpoint F red circle n
        ⟨(endpoints (next F red circle n) R a.val).val.val,
          hR _ (endpoints (next F red circle n) R a.val).val.property⟩ true := by
  cases r with
  | inl e =>
    exact edgeMarkedSelectionOn_terminal_actual F red circle n R hR e F selected
      (coarsenedMarks F red circle n R hR selected hwhole) rfl
      (componentEdgeIntervalEquiv F red circle n R hR e a)
  | inr c =>
    exact (circleInterval_terminal_endpoint F red circle n R hR c
      (componentCircleIntervalEquiv F red circle n R hR c a)).symm

/-- Every selected maximal interval keeps its actual initial original
endpoint after all components have been coarsened
(BHPW l.478–487, 616–627, 774). -/
theorem coarsenedIntervalSelection_initial_endpoint (a : Initial (next F red circle n) R) :
    endpoint F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (coarsenedIntervalSelection F red circle n R hR selected hwhole a) false =
      endpoint F red circle n ⟨a.val.val, hR _ a.val.property⟩ false :=
  coarsenedComponentSelection_initial_endpoint F red circle n R hR selected hwhole _ _

/-- Every selected maximal interval keeps its actual terminal original
endpoint after all components have been coarsened
(BHPW l.478–487, 616–627, 774). -/
theorem coarsenedIntervalSelection_terminal_endpoint (a : Initial (next F red circle n) R) :
    endpoint F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (coarsenedIntervalSelection F red circle n R hR selected hwhole a) true =
      endpoint F red circle n
        ⟨(endpoints (next F red circle n) R a).val.val,
          hR _ (endpoints (next F red circle n) R a).val.property⟩ true :=
  coarsenedComponentSelection_terminal_endpoint F red circle n R hR selected hwhole _ _

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
