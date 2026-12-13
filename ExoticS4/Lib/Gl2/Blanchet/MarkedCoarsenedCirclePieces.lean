module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCircleIntervalContraction
public import ExoticS4.Lib.Gl2.Blanchet.SuppressedIntervalPieces
public import ExoticS4.Lib.Gl2.Blanchet.OrderedIntervalPieces

/-!
# Every actual coarsened piece of an original circle

With the cut constructed from the actual unselected support, classify
every coarsened original-circle piece. The classification keeps every
maximal selected interval and every original untouched unit piece
(BHPW l.430–432, (2.19), l.616–620, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation IntervalCommonRefinement

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)
  (c : UnselectedCircle red circle)
  (hc : c ∉ Set.range (regularCircleEmbedding F red circle n R hR))

/-- Original positions outside all selected maximal intervals, in
the circle coordinates with the constructed unselected cut
(BHPW l.430–432, 616–620, 774). -/
abbrev CircleRetainedPosition :=
  RetainedPosition (n (.inr c))
    (CutCircle.intervalEndpoints (CircleCutSupport F red circle n R hR c hc))

variable {S : Type} (K : WebPrefoam W) (selected : S ↪ W.CircleOf red)
  (m : Regular red selected → ℕ) (d : UnselectedCircle red selected)
  (hm : m (.inr d) = circleContractedMarks F red circle n R hR c hc)

/-- Every actual coarsened circle position, retaining the original
maximal-interval labels and all untouched original positions
(BHPW l.430–432, 616–620, 774). -/
def circleCoarsenedPositionEquiv :
    CircleInterval F red circle n R c ⊕ CircleRetainedPosition F red circle n R hR c hc ≃
      Fin (m (.inr d) + 1) :=
  (Equiv.sumCongr (circleIntervalEquiv F red circle n R c
    (circleCut F red circle n R hR c hc)).symm (Equiv.refl _)).trans
    ((suppressedPieceEquiv (n (.inr c))
      (CutCircle.intervalEndpoints (CircleCutSupport F red circle n R hR c hc))
      (CutCircle.intervalEndpoints_mem _) (CutCircle.intervalEndpoints_lt _
        (circleCutSupport_zero F red circle n R hR c hc))
      (CutCircle.intervalEndpoints_disjoint _
        (circleCutSupport_zero F red circle n R hR c hc))).trans
      (pieceEquiv (CutCircle.contractedEndpoints (CircleCutSupport F red circle n R hR c hc))
        (m (.inr d)) ((CutCircle.contractedMarks_card _).trans (congrArg (· + 2) hm.symm))))

/-- Every untouched original unit piece is an actual piece of the
coarsened marked circle (BHPW l.430–432, 616–620, 774). -/
def circleRetainedSelectionOn : CircleRetainedPosition F red circle n R hR c hc ↪
    RegularPiece K red selected m :=
  (retainedPiece (n (.inr c))
    (CutCircle.intervalEndpoints (CircleCutSupport F red circle n R hR c hc))).trans
      (pieceEmbedding K red selected m (.inr d)
        (CutCircle.contractedEndpoints (CircleCutSupport F red circle n R hR c hc))
        ((CutCircle.contractedMarks_card _).trans (congrArg (· + 2) hm.symm)))

/-- The complete equivalence retains the previously constructed
actual selected circle intervals (BHPW l.616–620, 774). -/
theorem circleCoarsenedPositionEquiv_interval (a : CircleInterval F red circle n R c) :
    regularPieceEquiv K red selected m
      (circleMarkedSelectionOn F red circle n R hR c hc K selected m d hm a) =
      ⟨.inr d, circleCoarsenedPositionEquiv F red circle n R hR c hc selected m d hm (.inl a)⟩ :=
  pieceEmbedding_position K red selected m (.inr d)
    (CutCircle.contractedEndpoints (CircleCutSupport F red circle n R hR c hc))
    ((CutCircle.contractedMarks_card _).trans (congrArg (· + 2) hm.symm)) _

/-- Untouched original circle pieces retain their actual coarsened
finite positions (BHPW l.430–432, 616–620, 774). -/
theorem circleCoarsenedPositionEquiv_retained
    (a : CircleRetainedPosition F red circle n R hR c hc) :
    regularPieceEquiv K red selected m
      (circleRetainedSelectionOn F red circle n R hR c hc K selected m d hm a) =
      ⟨.inr d, circleCoarsenedPositionEquiv F red circle n R hR c hc selected m d hm (.inr a)⟩ :=
  pieceEmbedding_position K red selected m (.inr d)
    (CutCircle.contractedEndpoints (CircleCutSupport F red circle n R hR c hc))
    ((CutCircle.contractedMarks_card _).trans (congrArg (· + 2) hm.symm)) _

/-- Every actual coarsened circle piece occurs exactly in the
selected-interval or untouched-piece family (BHPW l.430–432, 616–620, 774). -/
theorem circleCoarsenedPiece_cases (i : Fin (m (.inr d) + 1)) :
    (∃ a, circleMarkedSelectionOn F red circle n R hR c hc K selected m d hm a =
      (regularPieceEquiv K red selected m).symm ⟨.inr d, i⟩) ∨
    ∃ a, circleRetainedSelectionOn F red circle n R hR c hc K selected m d hm a =
      (regularPieceEquiv K red selected m).symm ⟨.inr d, i⟩ := by
  obtain ⟨a | a, ha⟩ :=
    (circleCoarsenedPositionEquiv F red circle n R hR c hc selected m d hm).surjective i
  · exact .inl ⟨a, (Equiv.eq_symm_apply _).mpr
      ((circleCoarsenedPositionEquiv_interval F red circle n R hR c hc K selected m d hm a).trans
        (congrArg (fun j => (⟨.inr d, j⟩ : (r : Regular red selected) × Fin (m r + 1))) ha))⟩
  · exact .inr ⟨a, (Equiv.eq_symm_apply _).mpr
      ((circleCoarsenedPositionEquiv_retained F red circle n R hR c hc K selected m d hm a).trans
        (congrArg (fun j => (⟨.inr d, j⟩ : (r : Regular red selected) × Fin (m r + 1))) ha))⟩

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
