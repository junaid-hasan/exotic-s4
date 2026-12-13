module

public import ExoticS4.Lib.Gl2.Blanchet.CoarsenedRegularEndpoints
public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlagPieces

/-!
# Restoring all original whole circles to a marked boundary

Use the proved coarsening comparison with empty support to restore all
whole circles as single regular pieces. No original marked interval is
contracted. The result is an actual marking of the original boundary
with no whole-circle selection (BHPW l.430–432, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)

/-- No whole circle is contained in empty support
(BHPW l.430–432, 616–627, 774). -/
theorem emptySupport_circle_isEmpty :
    IsEmpty (Circle (next F red circle n) (fun _ => False)) := by
  refine ⟨fun c => ?_⟩
  induction c using Quotient.inductionOn with
  | h u => exact u.val.property

/-- Select no whole circles in the completed actual marking
(BHPW l.430–432, 616–627, 774). -/
def completedCircle : Empty ↪ W.CircleOf red := Function.Embedding.ofIsEmpty

/-- The empty whole-circle selection is precisely that of empty
regular support (BHPW l.430–432, 616–627, 774). -/
theorem completedCircle_range : Set.range (completedCircle (W := W) red) =
    Set.range (wholeCircleSelection F red circle n (fun _ => False) (fun _ h => h.elim)) := by
  exact Set.ext (fun _ => ⟨fun ⟨e, _⟩ => e.elim,
    fun ⟨u, _⟩ => False.elim ((emptySupport_circle_isEmpty F red circle n).false u)⟩)

/-- Restore every old whole circle while retaining the complete
original marking on all other regular components
(BHPW l.430–432, 616–627, 774). -/
def completedMarks :=
  coarsenedMarks F red circle n (fun _ => False) (fun _ h => h.elim)
    (completedCircle (W := W) red) (completedCircle_range F red circle n)

/-- The actual completed boundary contains exactly all original marked
regular pieces and all restored old whole circles
(BHPW l.430–432, 616–627, 774). -/
def completedPieceEquiv : RegularPiece F red circle n ⊕ C ≃
    RegularPiece F red (completedCircle (W := W) red) (completedMarks F red circle n) :=
  (Equiv.sumCongr (Equiv.subtypeUnivEquiv (fun _ => not_false)).symm (Equiv.refl _)).trans
    ((coarsenedResidualEquiv F red circle n (fun _ => False) (fun _ h => h.elim)
      (completedCircle (W := W) red) (completedCircle_range F red circle n)).trans
        (Equiv.subtypeUnivEquiv (fun _ ⟨a, _⟩ => a.val.property)))

/-- The original regular-piece summand uses its unchanged retained
interface in the completed marking (BHPW l.616–627, 774). -/
@[simp] theorem completedPieceEquiv_original (x : RegularPiece F red circle n) :
    completedPieceEquiv F red circle n (.inl x) =
      coarsenedRetainedPiece F red circle n (fun _ => False) (fun _ h => h.elim)
        (completedCircle (W := W) red) (completedCircle_range F red circle n) ⟨x, not_false⟩ := rfl

/-- Restored whole circles keep their original labels as single actual
completed pieces (BHPW l.430–432, 616–627, 774). -/
@[simp] theorem completedPieceEquiv_circle (c : C) :
    completedPieceEquiv F red circle n (.inr c) =
      coarsenedRestoredPiece F red circle n (fun _ => False) (fun _ h => h.elim)
        (completedCircle (W := W) red) (completedCircle_range F red circle n) c := rfl

/-- Original regular adjacency is preserved and reflected by actual
completion of the marked boundary (BHPW l.616–627, 774). -/
theorem completedPieceEquiv_adjacency (x y : RegularPiece F red circle n) :
    next F red (completedCircle (W := W) red) (completedMarks F red circle n)
        (completedPieceEquiv F red circle n (.inl x)).val =
      (completedPieceEquiv F red circle n (.inl y)).val ↔
        next F red circle n x.val = y.val :=
  coarsenedRetainedPiece_adjacency F red circle n (fun _ => False) (fun _ h => h.elim)
    (completedCircle (W := W) red) (completedCircle_range F red circle n) _ _

/-- Every restored whole circle is fixed by actual completed
continuation (BHPW l.430–432, 616–627, 774). -/
theorem completedPieceEquiv_circle_next (c : C) :
    next F red (completedCircle (W := W) red) (completedMarks F red circle n)
        (completedPieceEquiv F red circle n (.inr c)).val =
      (completedPieceEquiv F red circle n (.inr c)).val :=
  coarsenedRestoredPiece_next F red circle n (fun _ => False) (fun _ h => h.elim)
    (completedCircle (W := W) red) (completedCircle_range F red circle n) c

/-- The maximal regular circles of the completed actual original
boundary are exactly all original vertex-free circles
(BHPW l.430–432, 616–627, 774). -/
def completedRegularCircleEquiv :
    Circle (next F red (completedCircle (W := W) red) (completedMarks F red circle n))
        (IsRegular F red (completedCircle (W := W) red) (completedMarks F red circle n)) ≃
      W.CircleOf red :=
  Equiv.ofBijective
    (wholeCircleSelection F red (completedCircle (W := W) red) (completedMarks F red circle n)
      (IsRegular F red (completedCircle (W := W) red)
        (completedMarks F red circle n)) (fun _ h => h))
    ⟨(wholeCircleSelection F red (completedCircle (W := W) red) (completedMarks F red circle n)
      (IsRegular F red (completedCircle (W := W) red) (completedMarks F red circle n))
      (fun _ h => h)).injective,
      fun c => (mem_regularCircleEmbedding_of_support F red (completedCircle (W := W) red)
        (completedMarks F red circle n)
        (IsRegular F red (completedCircle (W := W) red) (completedMarks F red circle n))
        (fun _ h => h) ⟨c, fun ⟨e, _⟩ => e.elim⟩ (fun _ => trivial)).elim
          (fun u hu => ⟨u, congrArg Subtype.val hu⟩)⟩

/-- Completion retains the exact original oriented edge endpoint,
including its original edge label (BHPW l.478–487, 616–627, 774). -/
theorem completedPieceEquiv_flagPiece (e : {e : W.Edge // W.redEdge e = red}) (b : Bool) :
    completedPieceEquiv F red circle n (.inl (flagPiece F red circle n e b)) =
      flagPiece F red (completedCircle (W := W) red) (completedMarks F red circle n) e b :=
  eq_flagPiece F red (completedCircle (W := W) red) (completedMarks F red circle n) e b
    ((coarsenedRetainedPiece_endpoint F red circle n (fun _ => False) (fun _ h => h.elim)
      (completedCircle (W := W) red) (completedCircle_range F red circle n)
      ⟨flagPiece F red circle n e b, not_false⟩ b).trans
        (endpoint_flagPiece F red circle n e b))

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
