module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryCircles
public import ExoticS4.Lib.Gl2.Blanchet.MarkedBoundaryCoarsening

/-!
# Complete whole-circle support for complementary boundary coarsening

The actual exterior and closing whole-circle selections are exactly all
whole components of their actual complementary supports. In particular
all other circles admit the constructed unselected cuts
(BHPW l.430–432, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Whole-circle complementary support is unchanged by actual marked
reflection, with every original position retained
(BHPW (2.20), l.621–627, 774). -/
theorem complementaryReverseCircle_support_iff
    (c : UnselectedCircle red (D.sewing red).circleRight) :
    (∀ i : Fin ((D.sewing red).marksRight (.inr c) + 1),
      D.ComplementaryReverseRegular red ⟨.inr c, i⟩) ↔
      ∀ i : Fin ((D.sewing red).marksRight (.inr c) + 1),
        D.ComplementaryRegular red ⟨.inr c, i⟩ := by
  constructor
  · intro hs i
    simpa only [ComplementaryReverseRegular,
      reverseSegment_symm_circle G red (D.sewing red).circleRight (D.sewing red).marksRight c i.rev,
      Fin.rev_rev] using hs i.rev
  · intro hs i
    simpa only [ComplementaryReverseRegular,
      reverseSegment_symm_circle G red (D.sewing red).circleRight (D.sewing red).marksRight c i]
      using hs i.rev

/-- The whole circles already selected on the actual reflected
exterior are exactly its whole complementary components
(BHPW l.430–432, 621–627, 774). -/
theorem complementaryExteriorCircle_range :
    Set.range (D.complementaryExteriorCircle red) =
      Set.range (wholeCircleSelection G.reverse red (D.sewing red).circleRight
        (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
        (D.complementaryReverse_regular_support red)) := by
  ext c
  constructor
  · rintro ⟨a, rfl⟩
    apply (mem_wholeCircleSelection_iff G.reverse red (D.sewing red).circleRight
      (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
      (D.complementaryReverse_regular_support red) (D.complementaryOriginalCircle red a)).mpr
    exact (mem_regularCircleEmbedding_iff G.reverse red (D.sewing red).circleRight
      (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
      (D.complementaryReverse_regular_support red) (D.complementaryOriginalCircle red a)).mpr
      ((D.complementaryReverseCircle_support_iff red _).mpr
        (regularCircleEmbedding_support G red (D.sewing red).circleRight
          (D.sewing red).marksRight (D.ComplementaryRegular red) (fun _ hx => hx.1) a))
  · rintro ⟨a, rfl⟩
    apply (mem_wholeCircleSelection_iff G red (D.sewing red).circleRight
      (D.sewing red).marksRight (D.ComplementaryRegular red) (fun _ hx => hx.1)
      (regularCircleEmbedding G.reverse red (D.sewing red).circleRight
        (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
        (D.complementaryReverse_regular_support red) a)).mpr
    exact (mem_regularCircleEmbedding_iff G red (D.sewing red).circleRight
      (D.sewing red).marksRight (D.ComplementaryRegular red) (fun _ hx => hx.1) _).mpr
      ((D.complementaryReverseCircle_support_iff red _).mp
        (regularCircleEmbedding_support G.reverse red (D.sewing red).circleRight
          (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
          (D.complementaryReverse_regular_support red) a))

/-- The actual closing selection contains exactly all whole components
of its complementary support, for arbitrary closing bindings and genera
(BHPW l.430–432, 616–627, 774). -/
theorem complementaryClosingCircle_range :
    Set.range (D.complementaryClosingCircle h H red) =
      Set.range (wholeCircleSelection H red (D.subdivisionCircle red) (D.subdivisionMarks red)
        (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)) := by
  ext c
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨D.complementaryTestCircleEquiv h H red a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(D.complementaryTestCircleEquiv h H red).symm a,
      congrArg (wholeCircleSelection H red (D.subdivisionCircle red) (D.subdivisionMarks red)
        (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red))
        ((D.complementaryTestCircleEquiv h H red).apply_symm_apply a)⟩

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
