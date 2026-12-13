module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedEdgeIntervalContraction
public import ExoticS4.Lib.Gl2.Blanchet.SuppressedIntervalPieces
public import ExoticS4.Lib.Gl2.Blanchet.OrderedIntervalPieces

/-!
# Every actual coarsened piece of an original edge

The complete coarsened marking contains exactly one piece per selected
maximal interval and every untouched original unit piece. This includes
all remaining pieces rather than only the selected attachments
(BHPW (2.19), l.616–620, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation IntervalCommonRefinement

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)
  (e : {e : W.Edge // W.redEdge e = red})

/-- Original edge positions outside the support of every selected
maximal interval (BHPW l.616–620, 774). -/
abbrev EdgeRetainedPosition :=
  RetainedPosition (n (.inl e)) (edgeIntervalEndpoints F red circle n R hR e)

variable {S : Type} (K : WebPrefoam W) (selected : S ↪ W.CircleOf red)
  (m : Regular red selected → ℕ)
  (hm : m (.inl e) = edgeContractedMarks F red circle n R hR e)

/-- Every actual coarsened edge position, with both the original
maximal-interval labels and all untouched original positions
(BHPW l.616–620, 774). -/
def edgeCoarsenedPositionEquiv :
    EdgeInterval F red circle n R e ⊕ EdgeRetainedPosition F red circle n R hR e ≃
      Fin (m (.inl e) + 1) :=
  (suppressedPieceEquiv (n (.inl e)) (edgeIntervalEndpoints F red circle n R hR e)
    (edgeIntervalEndpoints_mem F red circle n R hR e)
    (edgeIntervalEndpoints_lt F red circle n R hR e)
    (edgeIntervalEndpoints_disjoint F red circle n R hR e)).trans
      (pieceEquiv (edgeContractedEndpoints F red circle n R hR e) (m (.inl e))
        ((edgeContractedMarks_card F red circle n R hR e).trans (congrArg (· + 2) hm.symm)))

/-- Include every untouched original unit piece in the actual
coarsened marked edge (BHPW l.616–620, 774). -/
def edgeRetainedSelectionOn : EdgeRetainedPosition F red circle n R hR e ↪
    RegularPiece K red selected m :=
  (retainedPiece (n (.inl e)) (edgeIntervalEndpoints F red circle n R hR e)).trans
    (pieceEmbedding K red selected m (.inl e) (edgeContractedEndpoints F red circle n R hR e)
      ((edgeContractedMarks_card F red circle n R hR e).trans (congrArg (· + 2) hm.symm)))

/-- The complete position equivalence sends each selected interval
to its previously constructed actual marked selection
(BHPW l.616–620, 774). -/
theorem edgeCoarsenedPositionEquiv_interval (a : EdgeInterval F red circle n R e) :
    regularPieceEquiv K red selected m
      (edgeMarkedSelectionOn F red circle n R hR e K selected m hm a) =
      ⟨.inl e, edgeCoarsenedPositionEquiv F red circle n R hR e selected m hm (.inl a)⟩ :=
  pieceEmbedding_position K red selected m (.inl e) (edgeContractedEndpoints F red circle n R hR e)
    ((edgeContractedMarks_card F red circle n R hR e).trans (congrArg (· + 2) hm.symm)) _

/-- It also retains each unselected original unit-piece label at its
actual finite coarsened position (BHPW l.616–620, 774). -/
theorem edgeCoarsenedPositionEquiv_retained (a : EdgeRetainedPosition F red circle n R hR e) :
    regularPieceEquiv K red selected m
      (edgeRetainedSelectionOn F red circle n R hR e K selected m hm a) =
      ⟨.inl e, edgeCoarsenedPositionEquiv F red circle n R hR e selected m hm (.inr a)⟩ :=
  pieceEmbedding_position K red selected m (.inl e) (edgeContractedEndpoints F red circle n R hR e)
    ((edgeContractedMarks_card F red circle n R hR e).trans (congrArg (· + 2) hm.symm)) _

/-- Every actual marked coarsened edge piece is either the selected
whole maximal interval or an untouched original unit piece. No remaining
regular piece is omitted (BHPW l.616–620, 774). -/
theorem edgeCoarsenedPiece_cases (i : Fin (m (.inl e) + 1)) :
    (∃ a, edgeMarkedSelectionOn F red circle n R hR e K selected m hm a =
      (regularPieceEquiv K red selected m).symm ⟨.inl e, i⟩) ∨
    ∃ a, edgeRetainedSelectionOn F red circle n R hR e K selected m hm a =
      (regularPieceEquiv K red selected m).symm ⟨.inl e, i⟩ := by
  obtain ⟨a | a, ha⟩ :=
    (edgeCoarsenedPositionEquiv F red circle n R hR e selected m hm).surjective i
  · exact .inl ⟨a, (Equiv.eq_symm_apply _).mpr
      ((edgeCoarsenedPositionEquiv_interval F red circle n R hR e K selected m hm a).trans
        (congrArg (fun j => (⟨.inl e, j⟩ : (r : Regular red selected) × Fin (m r + 1))) ha))⟩
  · exact .inr ⟨a, (Equiv.eq_symm_apply _).mpr
      ((edgeCoarsenedPositionEquiv_retained F red circle n R hR e K selected m hm a).trans
        (congrArg (fun j => (⟨.inl e, j⟩ : (r : Regular red selected) × Fin (m r + 1))) ha))⟩

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
