module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedRetainedCircleSupport
public import ExoticS4.Lib.Gl2.Blanchet.RegularContractionEmbedding

/-!
# Original circle components in the full contracted boundary

The constructed original circle comparison uses its actual inclusion in
the complete contracted boundary, not an independent cyclic permutation.
Both the original inclusion and the actual coarsened marked occurrence
commute with successors (BHPW l.430–432, 616–627, 774).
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

/-- The original circle's actual rotated pieces in the full original
marked boundary (BHPW l.430–432, 616–627, 774). -/
def circleCutSegmentEmbedding : Fin (n (.inr c) + 1) ↪ Segment F red circle n :=
  (rotatedCirclePosition F red circle n c (circleCut F red circle n R hR c hc)).trans
    (Function.Embedding.subtype _)

/-- The actual original circle component in the full contracted
boundary, including its original selected and unselected labels
(BHPW l.430–432, 616–627, 774). -/
def circleContractedOriginalEmbedding :
    ContractedSegment (finRotate (n (.inr c) + 1))
      (CircleCutSupport F red circle n R hR c hc) ↪
        ContractedSegment (next F red circle n) R :=
  contractionEmbedding (finRotate (n (.inr c) + 1)) (next F red circle n)
    (CircleCutSupport F red circle n R hR c hc) R
    (circleCutSegmentEmbedding F red circle n R hR c hc)
    (fun i => (rotatedCirclePosition_next F red circle n c
      (circleCut F red circle n R hR c hc) i).symm) (fun _ => Iff.rfl)

/-- The inclusion commutes with the full original contracted successor
at every piece, including cyclic wraparound (BHPW l.430–432, 616–627, 774). -/
theorem circleContractedOriginalEmbedding_next
    (z : ContractedSegment (finRotate (n (.inr c) + 1))
      (CircleCutSupport F red circle n R hR c hc)) :
    contractedNext (next F red circle n) R
        (circleContractedOriginalEmbedding F red circle n R hR c hc z) =
      circleContractedOriginalEmbedding F red circle n R hR c hc
        (contractedNext (finRotate (n (.inr c) + 1))
          (CircleCutSupport F red circle n R hR c hc) z) :=
  contractionEmbedding_next _ _ _ _ _ _ _ z

/-- Every selected circle interval has its original global interval
label in the full contracted permutation (BHPW l.616–627, 774). -/
theorem circleContractedOriginalEmbedding_selection
    (a : Initial (finRotate (n (.inr c) + 1)) (CircleCutSupport F red circle n R hR c hc)) :
    circleContractedOriginalEmbedding F red circle n R hR c hc
        (contractedSelection (finRotate (n (.inr c) + 1))
          (CircleCutSupport F red circle n R hR c hc) a) =
      contractedSelection (next F red circle n) R
        (circleInitialEmbedding F red circle n R c (circleCut F red circle n R hR c hc) a) :=
  contractionEmbedding_selection _ _ _ _ _ _ _ a

/-- Original retained circle pieces have their actual original labels
in the full contracted permutation (BHPW l.616–627, 774). -/
theorem circleContractedOriginalEmbedding_interface
    (i : {i : Fin (n (.inr c) + 1) // ¬ CircleCutSupport F red circle n R hR c hc i}) :
    circleContractedOriginalEmbedding F red circle n R hR c hc
        (contractedInterface (finRotate (n (.inr c) + 1))
          (CircleCutSupport F red circle n R hR c hc) i) =
      contractedInterface (next F red circle n) R
        ⟨circleCutSegmentEmbedding F red circle n R hR c hc i.val, i.property⟩ :=
  contractionEmbedding_interface _ _ _ _ _ _ _ i

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
