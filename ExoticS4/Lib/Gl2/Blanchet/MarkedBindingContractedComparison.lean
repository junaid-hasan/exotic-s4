module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedEdgeContractedComparison
public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingInterface

/-!
# Binding transitions in the complementary boundary comparison

Retain every original binding-side piece. Compare both transitions at
an original edge, from its preceding binding side and to its following
binding side, in the full contraction and actual coarsening
(BHPW Figure 1, l.478–487, (2.19), l.616–620, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance bindingComparisonSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.616–620). -/
local instance bindingComparisonCornerFintype : Fintype (F.intervals.Segment red) :=
  Fintype.ofFinite _
/-- Finite remaining circles (BHPW l.430–432, 616–620). -/
local instance bindingComparisonCircleFintype : Fintype (UnselectedCircle red circle) :=
  Fintype.ofFinite _

/-- The preceding binding side is followed by the original first
edge piece independently of the marking (BHPW l.478–487, 616–620). -/
theorem bindingPiece_before_next (e : {e : W.Edge // W.redEdge e = red}) :
    next F red circle n (bindingPiece F red circle n ((F.corners red).sideBefore e)) =
      ((regularPieceEquiv F red circle n).symm ⟨.inl e, 0⟩).val :=
  (RegularSubdivision.next_last (baseNext F red circle) (count F red circle n)
    (.inl (.inl ((F.corners red).sideBefore e)))).trans
      (congrArg (RegularSubdivision.first (count F red circle n))
        (congrArg Sum.inl ((F.corners red).next_sideBefore e)))

/-- The original final edge piece is followed by its actual ordered
binding side independently of marking (BHPW l.478–487, 616–620). -/
theorem edge_last_next_bindingPiece (e : {e : W.Edge // W.redEdge e = red}) :
    next F red circle n
        ((regularPieceEquiv F red circle n).symm ⟨.inl e, Fin.last (n (.inl e))⟩).val =
      bindingPiece F red circle n ((F.corners red).sideAfter e) :=
  (RegularSubdivision.next_last (baseNext F red circle) (count F red circle n)
    (.inl (.inr e))).trans
      (congrArg (RegularSubdivision.first (count F red circle n))
        (congrArg Sum.inl ((F.corners red).next_sideAfter e)))

/-- The preceding binding side detects precisely the first edge piece
(BHPW l.478–487, 616–620, 774). -/
theorem bindingPiece_before_next_iff (e : {e : W.Edge // W.redEdge e = red})
    (i : Fin (n (.inl e) + 1)) :
    next F red circle n (bindingPiece F red circle n ((F.corners red).sideBefore e)) =
      ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val ↔ i.val = 0 := by
  rw [bindingPiece_before_next]
  constructor
  · intro he
    exact (congrArg (fun x : Segment F red circle n => x.2.val) he).symm
  · intro hi
    exact congrArg (fun i => ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val)
      (Fin.ext hi).symm

/-- The following binding side detects precisely the last edge piece
(BHPW l.478–487, 616–620, 774). -/
theorem edge_next_bindingPiece_after_iff (e : {e : W.Edge // W.redEdge e = red})
    (i : Fin (n (.inl e) + 1)) :
    next F red circle n ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val =
      bindingPiece F red circle n ((F.corners red).sideAfter e) ↔ i.val = n (.inl e) := by
  rw [← edge_last_next_bindingPiece, (next F red circle n).injective.eq_iff]
  constructor
  · intro he
    exact congrArg (fun x : Segment F red circle n => x.2.val) he
  · intro hi
    exact congrArg (fun i => ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val)
      (Fin.ext hi)

variable (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)

include hR in
/-- No original binding side is in the selected regular support
(BHPW Figure 1, l.478–487, 616–620). -/
theorem bindingPiece_not_selected (s : F.intervals.Interval × FacetSide red) :
    ¬ R (bindingPiece F red circle n s) := fun hs => hR _ hs

/-- The original ordered binding-side piece in the contracted boundary
(BHPW Figure 1, l.478–487, 616–620). -/
def contractedBindingPiece (s : F.intervals.Interval × FacetSide red) :
    ContractedSegment (next F red circle n) R :=
  contractedInterface (next F red circle n) R
    ⟨bindingPiece F red circle n s, bindingPiece_not_selected F red circle n R hR s⟩

/-- The full original contraction retains the transition from a
binding side to the first original edge piece (BHPW l.478–487, 616–620, 774). -/
theorem contractedBindingPiece_before_adjacent (e : {e : W.Edge // W.redEdge e = red})
    (x : EdgePieceLabel F red circle n R e) :
    contractedNext (next F red circle n) R
        (contractedBindingPiece F red circle n R hR ((F.corners red).sideBefore e)) =
      edgeContractedOriginalEmbedding F red circle n R e x ↔
        (edgePieceStart F red circle n R e x).val = 0 := by
  change contractedNext (next F red circle n) R
    (contractedPieceEquiv (next F red circle n) R (.inr _)) =
    contractedPieceEquiv (next F red circle n) R
      (edgeOriginalLabelEmbedding F red circle n R e x) ↔ _
  rw [contractedPieceEquiv_adjacent, edgeOriginalLabelEmbedding_start]
  exact bindingPiece_before_next_iff F red circle n e _

/-- The full original contraction retains the transition from the
last original edge piece to its binding side (BHPW l.478–487, 616–620, 774). -/
theorem contractedBindingPiece_after_adjacent (e : {e : W.Edge // W.redEdge e = red})
    (x : EdgePieceLabel F red circle n R e) :
    contractedNext (next F red circle n) R
        (edgeContractedOriginalEmbedding F red circle n R e x) =
      contractedBindingPiece F red circle n R hR ((F.corners red).sideAfter e) ↔
        (edgePieceEnd F red circle n R hR e x).val = n (.inl e) := by
  change contractedNext (next F red circle n) R
    (contractedPieceEquiv (next F red circle n) R
      (edgeOriginalLabelEmbedding F red circle n R e x)) =
    contractedPieceEquiv (next F red circle n) R (.inr _) ↔ _
  rw [contractedPieceEquiv_adjacent, edgeOriginalLabelEmbedding_end]
  exact edge_next_bindingPiece_after_iff F red circle n e _

variable {S : Type} (selected : S ↪ W.CircleOf red) (m : Regular red selected → ℕ)
  (e : {e : W.Edge // W.redEdge e = red})
  (hm : m (.inl e) = edgeContractedMarks F red circle n R hR e)

/-- Both boundary presentations have the identical binding-to-edge
transition on every coarsened edge piece (BHPW l.478–487, 616–620, 774). -/
theorem bindingComparison_before (x : EdgePieceLabel F red circle n R e) :
    contractedNext (next F red circle n) R
        (contractedBindingPiece F red circle n R hR ((F.corners red).sideBefore e)) =
      edgeContractedOriginalEmbedding F red circle n R e x ↔
    next F red selected m (bindingPiece F red selected m ((F.corners red).sideBefore e)) =
      (edgeContractedPieceOn F red circle n R hR e F selected m hm x).val :=
  (contractedBindingPiece_before_adjacent F red circle n R hR e x).trans
    ((bindingPiece_before_next_iff F red selected m e _).trans
      (edgePiecePositionEquiv_zero_iff F red circle n R hR e selected m hm x)).symm

/-- Both boundary presentations have the identical edge-to-binding
transition on every coarsened edge piece (BHPW l.478–487, 616–620, 774). -/
theorem bindingComparison_after (x : EdgePieceLabel F red circle n R e) :
    contractedNext (next F red circle n) R
        (edgeContractedOriginalEmbedding F red circle n R e x) =
      contractedBindingPiece F red circle n R hR ((F.corners red).sideAfter e) ↔
    next F red selected m (edgeContractedPieceOn F red circle n R hR e F selected m hm x).val =
      bindingPiece F red selected m ((F.corners red).sideAfter e) :=
  (contractedBindingPiece_after_adjacent F red circle n R hR e x).trans
    ((edge_next_bindingPiece_after_iff F red selected m e _).trans
      (edgePiecePositionEquiv_last_iff F red circle n R hR e selected m hm x)).symm

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
