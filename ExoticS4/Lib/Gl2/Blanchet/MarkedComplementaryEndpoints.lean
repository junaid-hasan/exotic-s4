module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementarySelections
public import ExoticS4.Lib.Gl2.Blanchet.MarkedCoarsenedEndpoints

/-!
# Both actual endpoints in the complete complementary selections

The reflected exterior and arbitrary closing selections retain both
original trivalent endpoints and regular ports of every actual maximal
interval, with the same complete complementary interval index
(BHPW Figure 1, l.478–487, (2.19)–(2.20), l.616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- The actual coarsened exterior selection retains its original
reflected initial endpoint, including regular ports
(BHPW l.478–487, 621–627, 774). -/
theorem complementaryExteriorSelection_initial_endpoint (a : D.ComplementaryInterval red) :
    endpoint G.reverse red (D.complementaryExteriorCircle red)
        (D.complementaryExteriorCoarsenedMarks red) (D.complementaryExteriorSelection red a) false =
      endpoint G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
        ⟨(D.complementaryReverseIntervalEquiv red a).val.val,
          D.complementaryReverse_regular_support red _
            (D.complementaryReverseIntervalEquiv red a).val.property⟩ false :=
  coarsenedIntervalSelection_initial_endpoint G.reverse red (D.sewing red).circleRight
    (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
    (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
    (D.complementaryExteriorCircle_range red) _

/-- The actual coarsened exterior selection retains the actual
terminal endpoint obtained by maximal reflected continuation
(BHPW l.478–487, 621–627, 774). -/
theorem complementaryExteriorSelection_terminal_endpoint (a : D.ComplementaryInterval red) :
    endpoint G.reverse red (D.complementaryExteriorCircle red)
        (D.complementaryExteriorCoarsenedMarks red) (D.complementaryExteriorSelection red a) true =
      endpoint G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
        ⟨(endpoints (D.complementaryReverseNext red) (D.ComplementaryReverseRegular red)
          (D.complementaryReverseIntervalEquiv red a)).val.val,
          D.complementaryReverse_regular_support red _
            (endpoints (D.complementaryReverseNext red) (D.ComplementaryReverseRegular red)
              (D.complementaryReverseIntervalEquiv red a)).val.property⟩ true :=
  coarsenedIntervalSelection_terminal_endpoint G.reverse red (D.sewing red).circleRight
    (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
    (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
    (D.complementaryExteriorCircle_range red) _

/-- The actual coarsened arbitrary closing selection retains its
original initial endpoint, including regular ports
(BHPW l.478–487, 616–627, 774). -/
theorem complementaryClosingSelection_initial_endpoint (a : D.ComplementaryInterval red) :
    endpoint H red (D.complementaryClosingCircle h H red)
        (D.complementaryClosingCoarsenedMarks h H red) (D.complementaryClosingSelection h H red a)
        false =
      endpoint H red (D.subdivisionCircle red) (D.subdivisionMarks red)
        ⟨(D.complementaryTestIntervalEquiv h H red a).val.val,
          D.complementaryTest_regular h H red _
            (D.complementaryTestIntervalEquiv h H red a).val.property⟩ false :=
  coarsenedIntervalSelection_initial_endpoint H red (D.subdivisionCircle red)
    (D.subdivisionMarks red) (D.ComplementaryTestRegular h H red)
    (D.complementaryTest_regular h H red)
    (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red) _

/-- The actual coarsened arbitrary closing selection retains the
terminal endpoint of its actual maximal interval
(BHPW l.478–487, 616–627, 774). -/
theorem complementaryClosingSelection_terminal_endpoint (a : D.ComplementaryInterval red) :
    endpoint H red (D.complementaryClosingCircle h H red)
        (D.complementaryClosingCoarsenedMarks h H red) (D.complementaryClosingSelection h H red a)
        true =
      endpoint H red (D.subdivisionCircle red) (D.subdivisionMarks red)
        ⟨(endpoints (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)
          (D.complementaryTestIntervalEquiv h H red a)).val.val,
          D.complementaryTest_regular h H red _
            (endpoints (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)
              (D.complementaryTestIntervalEquiv h H red a)).val.property⟩ true :=
  coarsenedIntervalSelection_terminal_endpoint H red (D.subdivisionCircle red)
    (D.subdivisionMarks red) (D.ComplementaryTestRegular h H red)
    (D.complementaryTest_regular h H red)
    (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red) _

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
