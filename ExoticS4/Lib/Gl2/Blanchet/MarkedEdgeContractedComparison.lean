module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedEdgePieceComparison
public import ExoticS4.Lib.Gl2.Blanchet.ContractedBoundaryPieces

/-!
# Original edges in the full contracted boundary

Compare all selected maximal intervals and retained original pieces of
an edge in the full original contraction and the actual coarsened marking.
Both comparisons use the same original labels and endpoints
(BHPW l.478–487, 616–620, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)
  (e : {e : W.Edge // W.redEdge e = red})

/-- Every original untouched edge piece retains its actual global
interface label (BHPW l.616–620, 774). -/
def edgeOriginalRetainedEmbedding :
    {i : Fin (n (.inl e) + 1) // ¬ R ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val} ↪
      {x : Segment F red circle n // ¬ R x} where
  toFun i := ⟨((regularPieceEquiv F red circle n).symm ⟨.inl e, i.val⟩).val, i.property⟩
  inj' _ _ he := Subtype.ext (Fin.ext (congrArg
    (fun x : Segment F red circle n => x.2.val) (congrArg Subtype.val he)))

/-- All edge-piece labels in the global contracted-piece classification
(BHPW l.616–620, 774). -/
def edgeOriginalLabelEmbedding : EdgePieceLabel F red circle n R e ↪
    Initial (next F red circle n) R ⊕ {x : Segment F red circle n // ¬ R x} :=
  Function.Embedding.sumMap (Function.Embedding.subtype _)
    (edgeOriginalRetainedEmbedding F red circle n R e)

/-- Original initial occurrences in the full boundary are the actual
initial edge pieces (BHPW l.478–487, 616–620, 774). -/
theorem edgeOriginalLabelEmbedding_start (x : EdgePieceLabel F red circle n R e) :
    contractedPieceStart (next F red circle n) R (edgeOriginalLabelEmbedding F red circle n R e x) =
      ((regularPieceEquiv F red circle n).symm ⟨.inl e,
        edgePieceStart F red circle n R e x⟩).val := by
  cases x with
  | inl a => exact edgeIntervalStart_spec F red circle n R e a
  | inr i => rfl

/-- Original terminal occurrences in the full boundary are the actual
terminal edge pieces (BHPW l.478–487, 616–620, 774). -/
theorem edgeOriginalLabelEmbedding_end (x : EdgePieceLabel F red circle n R e) :
    contractedPieceEnd (next F red circle n) R (edgeOriginalLabelEmbedding F red circle n R e x) =
      ((regularPieceEquiv F red circle n).symm ⟨.inl e,
        edgePieceEnd F red circle n R hR e x⟩).val := by
  cases x with
  | inl a => exact (edgeIntervalEnd_spec F red circle n R hR e a).1
  | inr i => rfl

/-- The whole edge part of the actual original contracted boundary
(BHPW l.478–487, 616–620, 774). -/
def edgeContractedOriginalEmbedding : EdgePieceLabel F red circle n R e ↪
    ContractedSegment (next F red circle n) R :=
  (edgeOriginalLabelEmbedding F red circle n R e).trans
    (contractedPieceEquiv (next F red circle n) R).toEmbedding

/-- The complete original contracted successor compares precisely the
original terminal and initial positions on this edge
(BHPW l.478–487, 616–620, 774). -/
theorem edgeContractedOriginalEmbedding_adjacent (x y : EdgePieceLabel F red circle n R e) :
    contractedNext (next F red circle n) R
        (edgeContractedOriginalEmbedding F red circle n R e x) =
      edgeContractedOriginalEmbedding F red circle n R e y ↔
        (edgePieceEnd F red circle n R hR e x).val + 1 =
          (edgePieceStart F red circle n R e y).val := by
  change contractedNext (next F red circle n) R
    (contractedPieceEquiv (next F red circle n) R
      (edgeOriginalLabelEmbedding F red circle n R e x)) =
    contractedPieceEquiv (next F red circle n) R
      (edgeOriginalLabelEmbedding F red circle n R e y) ↔ _
  rw [contractedPieceEquiv_adjacent, edgeOriginalLabelEmbedding_end,
    edgeOriginalLabelEmbedding_start]
  exact edge_next_position_iff red e F circle n _ _

variable {S : Type} (K : WebPrefoam W) (selected : S ↪ W.CircleOf red)
  (m : Regular red selected → ℕ)
  (hm : m (.inl e) = edgeContractedMarks F red circle n R hR e)

/-- The whole actual coarsened edge and the full original contracted
boundary have exactly the same adjacency on all their original labels
(BHPW l.478–487, 616–620, 774). -/
theorem edgeContractedOriginalEmbedding_actual (x y : EdgePieceLabel F red circle n R e) :
    contractedNext (next F red circle n) R
        (edgeContractedOriginalEmbedding F red circle n R e x) =
      edgeContractedOriginalEmbedding F red circle n R e y ↔
    next K red selected m (edgeContractedPieceOn F red circle n R hR e K selected m hm x).val =
      (edgeContractedPieceOn F red circle n R hR e K selected m hm y).val :=
  (edgeContractedOriginalEmbedding_adjacent F red circle n R hR e x y).trans
    (edgeContractedPieceOn_adjacent F red circle n R hR e K selected m hm x y).symm

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
