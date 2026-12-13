module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedRegularCircles
public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryReverse

/-!
# Actual original whole-circle selections for complementary sewing

Select the maximal complementary circles as actual vertex-free circles
of the original exterior and the arbitrary actual closing prefoam.
The whole circles selected by the first sewing are retained outside this
selection, and all actual facet attachments are preserved
(BHPW l.430–432, 597–627, 728–774; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Every exterior whole complementary component is an actual
original regular circle, disjoint from the first whole-circle sewing
(BHPW l.430–432, 616–627, 774). -/
def complementaryOriginalCircle : D.ComplementaryCircle red ↪
    UnselectedCircle red (D.sewing red).circleRight :=
  regularCircleEmbedding G red (D.sewing red).circleRight (D.sewing red).marksRight
    (D.ComplementaryRegular red) (fun _ hx => hx.1)

/-- The actual exterior whole-circle selection for complementary
sewing; reflection preserves these original circle indices
(BHPW l.430–432, 621–627, 774). -/
def complementaryExteriorCircle : D.ComplementaryCircle red ↪ V.CircleOf red :=
  (D.complementaryOriginalCircle red).trans (Function.Embedding.subtype _)

/-- Complementary whole circles and the first sewing's whole circles
are disjoint as actual original web circles (BHPW l.616–627, 774). -/
theorem complementaryExteriorCircle_disjoint :
    Disjoint (Set.range (D.complementaryExteriorCircle red))
      (Set.range (D.sewing red).circleRight) := by
  apply Set.disjoint_left.mpr
  rintro c ⟨a, rfl⟩ hc
  exact (D.complementaryOriginalCircle red a).property hc

/-- Retain every first-sewing whole circle as an unselected regular
circle in the actual complementary marking (BHPW l.616–627, 774). -/
def complementaryRetainedOriginalCircle : (D.sewing red).Circle ↪
    UnselectedCircle red (D.complementaryExteriorCircle red) where
  toFun c := ⟨(D.sewing red).circleRight c, fun hc =>
    Set.disjoint_left.mp (D.complementaryExteriorCircle_disjoint red) hc ⟨c, rfl⟩⟩
  inj' _ _ hc := (D.sewing red).circleRight.injective (congrArg Subtype.val hc)

/-- Every actual complementary closing-test piece is regular,
independently of the closing prefoam's bindings (BHPW l.616–627, 774). -/
theorem complementaryTest_regular
    (x : Segment H red (D.subdivisionCircle red) (D.subdivisionMarks red))
    (hx : D.ComplementaryTestRegular h H red x) :
    IsRegular H red (D.subdivisionCircle red) (D.subdivisionMarks red) x :=
  hx.elim (fun a ha => ha ▸ (D.complementaryTestPiece h H red a).property)

/-- Each closing-test whole complementary component selects its actual
original regular circle (BHPW l.430–432, 616–627, 774). -/
def complementaryTestOriginalCircle : D.ComplementaryCircle red ↪
    UnselectedCircle red (D.subdivisionCircle red) :=
  (D.complementaryTestCircleEquiv h H red).toEmbedding.trans
    (regularCircleEmbedding H red (D.subdivisionCircle red) (D.subdivisionMarks red)
      (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red))

/-- The actual whole-circle selection in an arbitrary actual closing
prefoam on the output web (BHPW l.430–432, 616–627, 774). -/
def complementaryClosingCircle : D.ComplementaryCircle red ↪ D.outputWeb.CircleOf red :=
  (D.complementaryTestOriginalCircle h H red).trans (Function.Embedding.subtype _)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance complementaryCircleSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original exterior corner segments (BHPW l.616–627). -/
local instance complementaryCircleExteriorFintype :
    Fintype (G.intervals.Segment red) := Fintype.ofFinite _
/-- Finite actual closing-test corner segments (BHPW l.616–627). -/
local instance complementaryCircleTestFintype :
    Fintype (H.intervals.Segment red) := Fintype.ofFinite _

/-- Use the reflected prefoam's actual boundary indexing
(BHPW l.478–487, 621–627). -/
local instance complementaryCircleReverseBoundaryFintype :
    Fintype ((G.reverse.corners red).Boundary G.reverse.BindingCircle) :=
  (G.reverse.corners red).instFintypeBoundaryOfFinite G.reverse.BindingCircle
/-- Use the actual closing prefoam's boundary indexing
(BHPW l.478–487, 616–627). -/
local instance complementaryCircleTestBoundaryFintype :
    Fintype ((H.corners red).Boundary H.BindingCircle) :=
  (H.corners red).instFintypeBoundaryOfFinite H.BindingCircle

/-- The constructed complementary cut surface's whole-circle
attachment is exactly the attachment in the actual reflected prefoam
(BHPW l.478–487, 621–627, 728–740). -/
theorem complementaryExteriorCircle_facet (c : D.ComplementaryCircle red) :
    (D.complementaryLeftSurface red).boundary (.inr (.inl c)) =
      (G.reverse.surface red).boundary
        (.inr (.inl (D.complementaryExteriorCircle red c))) := by
  change (D.complementaryLeftSurface red).boundary (.inr (.inl c)) =
    (G.surface red).boundary (.inr (.inl (D.complementaryOriginalCircle red c).val))
  induction c using Quotient.inductionOn with
  | h u =>
    exact (D.complementaryLeftSurface_circle red u).trans
      (by simpa only [circleBoundary_mk, complementaryOriginalCircle, surface,
        complementaryLeftSurface, reverseContractedSurface, contractedSurface,
        complementaryLeftOriginal, FacetSurface.reindexBoundary] using
        (regularCircleEmbedding_facet G red (D.sewing red).circleRight
          (D.sewing red).marksRight (D.ComplementaryRegular red) (fun _ hx => hx.1) ⟦u⟧))

/-- The constructed complementary closing-test cut surface has the
actual original whole-circle attachment (BHPW l.478–487, 616–627, 728–740). -/
theorem complementaryClosingCircle_facet (c : D.ComplementaryCircle red) :
    (D.complementaryRightSurface h H red).boundary (.inr (.inl c)) =
      (H.surface red).boundary (.inr (.inl (D.complementaryClosingCircle h H red c))) := by
  obtain ⟨d, rfl⟩ := (D.complementaryTestCircleEquiv h H red).symm.surjective c
  induction d using Quotient.inductionOn with
  | h u =>
    exact (D.complementaryRightSurface_circle h H red u).trans
      (by simpa only [complementaryClosingCircle, complementaryTestOriginalCircle,
        Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply,
        Function.Embedding.subtype_apply, circleBoundary_mk, surface,
        complementaryRightSurface, contractedSurface, complementaryRightOriginal,
        FacetSurface.reindexBoundary] using
        (regularCircleEmbedding_facet H red (D.subdivisionCircle red)
          (D.subdivisionMarks red) (D.ComplementaryTestRegular h H red)
          (D.complementaryTest_regular h H red) ⟦u⟧))

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
