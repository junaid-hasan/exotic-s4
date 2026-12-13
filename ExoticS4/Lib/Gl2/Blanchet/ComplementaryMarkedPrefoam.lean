module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryMarkedWeb
public import ExoticS4.Lib.Gl2.Blanchet.MarkedOrderedBlueTransport

/-!
# The complementary marked prefoam

The actual compatible closing test supplies ordered blue-side
compatibility. Assemble the complete complementary marked sewing into
its actual output prefoam, with the original genera, every binding
attachment and the summed blue dots (BHPW Figure 1, l.478–487,
l.597–627, 728–774; F l.1213–1219).

Identification of its output web with the original input web and the
closed evaluation comparison remain separate constructions.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible) (H : WebPrefoam D.outputWeb)
  (hH : (D.webPrefoam h).BlueCornersCompatible H)

include hH in
/-- Actual closing compatibility gives the ordered blue-side
compatibility of the complementary marked common web
(BHPW Figure 1, l.478–487, 616–627, 774). -/
theorem complementaryMarkedWebSewing_compatible :
    (D.complementaryMarkedWebSewing h H).Compatible := by
  intro v s
  obtain ⟨k, hk⟩ := (V.toClosedWeb.incident_eq_iff
    ((G.blueEdgeAt v.val s).val, !G.intervals.terminalAt v.val) v.val).mp
      (G.blueEdgeAt_incident v.val s)
  have hc : V.redEdge (V.ends (v.val, k)).1 = false :=
    (congrArg (fun x : V.Edge × Bool => V.redEdge x.1) hk).trans (G.blueEdgeAt v.val s).property
  refine ⟨k, hc, ?_, ?_⟩
  · exact (congrArg Subtype.val (G.reverse_blueEdgeAt v.val s)).trans
      (congrArg (fun x : V.Edge × Bool => x.1) hk).symm
  · exact (congrArg Subtype.val (hH (.inr v) s)).symm.trans
      (D.blueEdgeAt_right_flag h v s k hc (congrArg (fun x : V.Edge × Bool => x.1) hk).symm)

/-- The full complementary prefoam on its actual continued output
web. No proposed cut surface or genus is supplied
(BHPW l.478–487, 597–627, 728–774; F l.1213–1219). -/
def complementarySewnPrefoam : WebPrefoam (D.complementaryMarkedWebSewing h H).outputWeb :=
  (D.complementaryMarkedWebSewing h H).webPrefoam
    (D.complementaryMarkedWebSewing_compatible h H hH)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance complementarySewnSideFintype (red : Bool) : Fintype (FacetSide red) :=
  Fintype.ofFinite _
/-- Finite maximal complementary intervals (BHPW l.616–627). -/
local instance complementarySewnIntervalFintype (red : Bool) :
    Fintype (D.ComplementaryInterval red) := Fintype.ofFinite _
/-- Finite whole complementary circles (BHPW l.430–432, 616–627). -/
local instance complementarySewnCircleFintype (red : Bool) :
    Fintype (D.ComplementaryCircle red) := Fintype.ofFinite _
/-- Finite retained original exterior interfaces (BHPW l.616–627). -/
local instance complementarySewnExteriorInterfaceFintype (red : Bool) :
    Fintype {x // ¬ D.ComplementaryRegular red x} := Fintype.ofFinite _
/-- Finite retained closing interfaces (BHPW l.616–627). -/
local instance complementarySewnTestInterfaceFintype (red : Bool) :
    Fintype {x // ¬ D.ComplementaryTestRegular h H red x} := Fintype.ofFinite _
/-- Finite actual marked exterior segments (BHPW l.616–627). -/
local instance complementarySewnLeftFintype (red : Bool) :
    Fintype (Segment G.reverse red (D.complementaryMarkedSewing h H red).circleLeft
      (D.complementaryMarkedSewing h H red).marksLeft) := Fintype.ofFinite _
/-- Finite actual marked closing segments (BHPW l.616–627). -/
local instance complementarySewnRightFintype (red : Bool) :
    Fintype (Segment H red (D.complementaryMarkedSewing h H red).circleRight
      (D.complementaryMarkedSewing h H red).marksRight) := Fintype.ofFinite _
/-- Actual output prefoam boundary indexing (BHPW l.478–487, 616–627). -/
local instance complementarySewnOutputBoundaryFintype (red : Bool) :
    Fintype (((D.complementarySewnPrefoam h H hH).corners red).Boundary
      (D.complementarySewnPrefoam h H hH).BindingCircle) :=
  ((D.complementarySewnPrefoam h H hH).corners red).instFintypeBoundaryOfFinite _

/-- The actual complementary prefoam has exactly the connected facets
already identified in the contracted complementary sewing
(BHPW l.478–487, 597–627, 728–740). -/
def complementarySewnFacetEquiv (red : Bool) :
    ((D.complementarySewnPrefoam h H hH).surface red).Component ≃
      (D.complementaryCutSurface h H red).Component :=
  D.complementaryMarkedFacetEquiv h H red

/-- The actual complementary prefoam retains the genera of its actual
marked cut-surface sewing (BHPW l.597–627, 728–740). -/
theorem complementarySewnPrefoam_genus (red : Bool)
    (K : (D.complementaryMarkedSewing h H red).Facet) :
    ((D.complementarySewnPrefoam h H hH).surface red).genus K =
      (D.complementaryMarkedSewing h H red).sewnSurface.genus K := rfl

/-- Its componentwise Euler characteristic agrees with the contracted
complementary presentation. This does not infer a genus comparison
without comparing the remaining boundary counts (BHPW l.597–627, 728–740). -/
theorem complementarySewnPrefoam_eulerChar (red : Bool)
    (K : (D.complementaryMarkedSewing h H red).Facet) :
    ((D.complementarySewnPrefoam h H hH).surface red).toNilPreFoam.eulerChar K =
      (D.complementaryCutSurface h H red).toNilPreFoam.eulerChar
        (D.complementarySewnFacetEquiv h H hH red K) :=
  ((D.complementaryMarkedWebSewing h H).outputSurface_eulerChar red
    (D.complementaryMarkedWebSewing_compatible h H hH) K).trans
      (D.complementaryMarkedSewing_eulerChar h H red K)

/-- The actual blue-dot decorations agree component by component with
the contracted complementary presentation (BHPW l.458–464, 728–740). -/
theorem complementarySewnPrefoam_dots
    (K : (D.complementaryMarkedSewing h H false).Facet) :
    (D.complementarySewnPrefoam h H hH).dots K =
      D.complementaryCutDots h H (D.complementarySewnFacetEquiv h H hH false K) :=
  D.complementaryMarkedSewing_dots h H K

/-- All original exterior and closing-test dots survive, including
facets disjoint from every sewn interval or circle (BHPW l.458–464, 728–740). -/
theorem complementarySewnPrefoam_sum_dots :
    ∑ K, (D.complementarySewnPrefoam h H hH).dots K = ∑ a, G.dots a + ∑ b, H.dots b :=
  (D.complementaryMarkedSewing h H false).sum_dots

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
