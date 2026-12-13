module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCircleCutPositions

/-!
# Actual complementary interval contraction on original circles

Choose cuts from the proved noncomplementary support, suppress internal
marks and select the actual maximal intervals as single pieces. Both
cyclic endpoints and original circle attachments are retained
(BHPW l.430–432, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)
  (c : UnselectedCircle red circle)
  (hc : c ∉ Set.range (regularCircleEmbedding F red circle n R hR))

/-- A maximal interval cannot lie on a whole complementary circle
(BHPW l.430–432, 616–627, 774). -/
theorem circleInterval_not_whole (a : CircleInterval F red circle n R c) :
    c ∉ Set.range (regularCircleEmbedding F red circle n R hR) := by
  rintro ⟨u, hu⟩
  subst c
  let b := (circleIntervalEquiv F red circle n R
    (regularCircleEmbedding F red circle n R hR u) 0).symm a
  exact b.property (regularCircleEmbedding_support F red circle n R hR u _)

/-- The actual selected pieces after rotating the constructed cut
(BHPW l.616–627, 774). -/
def CircleCutSupport :=
  RotatedCircleSupport F red circle n R c (circleCut F red circle n R hR c hc)

/-- The actual constructed cut is unselected; no cut condition is
assumed (BHPW l.616–627, 774). -/
theorem circleCutSupport_zero : ¬ CircleCutSupport F red circle n R hR c hc 0 := by
  simpa [CircleCutSupport, RotatedCircleSupport, rotatedCirclePosition, finCycle_apply] using
    circleCut_not_selected F red circle n R hR c hc

/-- Actual marking count after contracting every maximal complementary
interval on this original circle (BHPW l.616–627, 774). -/
def circleContractedMarks : ℕ :=
  CutCircle.contractedMarks (CircleCutSupport F red circle n R hR c hc)

variable {S : Type} (K : WebPrefoam W) (selected : S ↪ W.CircleOf red)
  (m : Regular red selected → ℕ) (d : UnselectedCircle red selected)
  (hm : m (.inr d) = circleContractedMarks F red circle n R hR c hc)

/-- Every actual maximal interval on this original circle becomes a
single actual piece in the new marking (BHPW l.616–627, 774). -/
def circleMarkedSelectionOn : CircleInterval F red circle n R c ↪ RegularPiece K red selected m :=
  ((circleIntervalEquiv F red circle n R c
    (circleCut F red circle n R hR c hc)).symm.toEmbedding).trans
    (CutCircle.markedSelectionOn (CircleCutSupport F red circle n R hR c hc)
      (circleCutSupport_zero F red circle n R hR c hc) K red selected m d hm)

/-- The actual marked circle selections are separated, including
cyclic wraparound, with the cut constructed from the original support
(BHPW l.616–627, 774). -/
theorem circleMarkedSelectionOn_separated (a b : CircleInterval F red circle n R c) :
    next K red selected m
        (circleMarkedSelectionOn F red circle n R hR c hc K selected m d hm a).val ≠
      (circleMarkedSelectionOn F red circle n R hR c hc K selected m d hm b).val :=
  CutCircle.markedSelectionOn_separated (CircleCutSupport F red circle n R hR c hc)
    (circleCutSupport_zero F red circle n R hR c hc) K red selected m d hm _ _

/-- Original circles have no trivalent endpoint or selected regular
port at either end of the coarsened interval (BHPW l.430–432, 616–627). -/
theorem circleMarkedSelectionOn_endpoint (a : CircleInterval F red circle n R c) (b : Bool) :
    endpoint K red selected m
      (circleMarkedSelectionOn F red circle n R hR c hc K selected m d hm a) b = none := rfl

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
