module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedRetainedEdgeSupport
public import ExoticS4.Lib.Gl2.Blanchet.OrderedCyclicPieces

/-!
# Complete ordered edge-piece comparison

Retain the actual selected maximal intervals and every unselected
original piece. The complete coarsened order is measured by their original
initial and terminal positions (BHPW l.478–487, 616–620, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation IntervalCommonRefinement

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)
  (e : {e : W.Edge // W.redEdge e = red})

/-- All coarsened edge-piece labels, retaining the actual complement
of the original support (BHPW l.616–620, 774). -/
abbrev EdgePieceLabel := EdgeInterval F red circle n R e ⊕
  {i : Fin (n (.inl e) + 1) // ¬ R ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val}

/-- The first original piece of a coarsened edge piece
(BHPW l.616–620, 774). -/
def edgePieceStart : EdgePieceLabel F red circle n R e → Fin (n (.inl e) + 1) :=
  Sum.elim (edgeIntervalStart F red circle n R e) Subtype.val

/-- The last original piece of a coarsened edge piece
(BHPW l.616–620, 774). -/
def edgePieceEnd : EdgePieceLabel F red circle n R e → Fin (n (.inl e) + 1) :=
  Sum.elim (edgeIntervalEnd F red circle n R hR e) Subtype.val

/-- The complete labelled coarsened pieces with their actual original
closed endpoints (BHPW l.616–620, 774). -/
def edgeClosedPieceEquiv : EdgePieceLabel F red circle n R e ≃
    IntervalCommonRefinement.Piece (edgeContractedEndpoints F red circle n R hR e) :=
  (Equiv.sumCongr (Equiv.refl _) (edgeRetainedPositionEquiv F red circle n R hR e).symm).trans
    (suppressedPieceEquiv (n (.inl e)) (edgeIntervalEndpoints F red circle n R hR e)
      (edgeIntervalEndpoints_mem F red circle n R hR e)
      (edgeIntervalEndpoints_lt F red circle n R hR e)
      (edgeIntervalEndpoints_disjoint F red circle n R hR e))

/-- Every selected and unselected piece retains its original initial
endpoint (BHPW l.616–620, 774). -/
@[simp] theorem edgeClosedPieceEquiv_start (x : EdgePieceLabel F red circle n R e) :
    (edgeClosedPieceEquiv F red circle n R hR e x).val.1 =
      (edgePieceStart F red circle n R e x).val := by
  cases x <;> rfl

/-- Every selected and unselected piece retains its original terminal
endpoint (BHPW l.616–620, 774). -/
@[simp] theorem edgeClosedPieceEquiv_end (x : EdgePieceLabel F red circle n R e) :
    (edgeClosedPieceEquiv F red circle n R hR e x).val.2 =
      (edgePieceEnd F red circle n R hR e x).val + 1 := by
  cases x <;> rfl

variable {S : Type} (K : WebPrefoam W) (selected : S ↪ W.CircleOf red)
  (m : Regular red selected → ℕ)
  (hm : m (.inl e) = edgeContractedMarks F red circle n R hR e)

/-- All coarsened positions on the original edge, with each original
label retained (BHPW l.616–620, 774). -/
def edgePiecePositionEquiv : EdgePieceLabel F red circle n R e ≃ Fin (m (.inl e) + 1) :=
  (edgeClosedPieceEquiv F red circle n R hR e).trans
    (pieceEquiv (edgeContractedEndpoints F red circle n R hR e) (m (.inl e))
      ((edgeContractedMarks_card F red circle n R hR e).trans (congrArg (· + 2) hm.symm)))

/-- The initial actual coarsened position is precisely the piece
containing the original initial endpoint (BHPW l.478–487, 616–620, 774). -/
theorem edgePiecePositionEquiv_zero_iff (x : EdgePieceLabel F red circle n R e) :
    (edgePiecePositionEquiv F red circle n R hR e selected m hm x).val = 0 ↔
      (edgePieceStart F red circle n R e x).val = 0 := by
  exact (pieceIndex_val_zero_iff _ _
    ((edgeContractedMarks_card F red circle n R hR e).trans (congrArg (· + 2) hm.symm))
    (zero_mem_edgeContractedEndpoints F red circle n R hR e)
    (edgeClosedPieceEquiv F red circle n R hR e x)).trans
      (congrArg (· = 0) (edgeClosedPieceEquiv_start F red circle n R hR e x)).to_iff

/-- The terminal actual position is precisely the piece containing
the original terminal endpoint (BHPW l.478–487, 616–620, 774). -/
theorem edgePiecePositionEquiv_last_iff (x : EdgePieceLabel F red circle n R e) :
    (edgePiecePositionEquiv F red circle n R hR e selected m hm x).val = m (.inl e) ↔
      (edgePieceEnd F red circle n R hR e x).val = n (.inl e) := by
  have hp := pieceIndex_val_last_iff (edgeContractedEndpoints F red circle n R hR e)
    (m (.inl e))
    ((edgeContractedMarks_card F red circle n R hR e).trans (congrArg (· + 2) hm.symm))
    (n (.inl e) + 1) (last_mem_edgeContractedEndpoints F red circle n R hR e)
    (fun a ha => Nat.le_of_lt_succ
      (Finset.mem_range.mp ((mem_suppress _ _ _).mp ha).1))
    (edgeClosedPieceEquiv F red circle n R hR e x)
  simpa only [edgePiecePositionEquiv, Equiv.trans_apply, pieceEquiv, Equiv.coe_fn_mk,
    edgeClosedPieceEquiv_end, Nat.add_right_cancel_iff] using hp

/-- Complete consecutive-position comparison on an edge includes both
selected intervals and every untouched original piece
(BHPW l.616–620, 774). -/
theorem edgePiecePositionEquiv_adjacent (x y : EdgePieceLabel F red circle n R e) :
    (edgePiecePositionEquiv F red circle n R hR e selected m hm x).val + 1 =
        (edgePiecePositionEquiv F red circle n R hR e selected m hm y).val ↔
      (edgePieceEnd F red circle n R hR e x).val + 1 =
        (edgePieceStart F red circle n R e y).val := by
  exact (piecePosition_succ_iff (edgeClosedPieceEquiv F red circle n R hR e x)
    (edgeClosedPieceEquiv F red circle n R hR e y)).trans
      ((congrArg₂ Eq (edgeClosedPieceEquiv_end F red circle n R hR e x)
        (edgeClosedPieceEquiv_start F red circle n R hR e y)).to_iff)

/-- All labelled pieces are actual marked pieces on the original
edge (BHPW l.478–487, 616–620, 774). -/
def edgeContractedPieceOn : EdgePieceLabel F red circle n R e ↪ RegularPiece K red selected m :=
  (edgePiecePositionEquiv F red circle n R hR e selected m hm).toEmbedding.trans
    ((Function.Embedding.sigmaMk (.inl e)).trans
      (regularPieceEquiv K red selected m).symm.toEmbedding)

/-- The selected labels are precisely the previously constructed
actual interval selections (BHPW l.616–620, 774). -/
theorem edgeContractedPieceOn_interval (a : EdgeInterval F red circle n R e) :
    edgeContractedPieceOn F red circle n R hR e K selected m hm (.inl a) =
      edgeMarkedSelectionOn F red circle n R hR e K selected m hm a := rfl

/-- The retained labels are precisely the untouched original unit
pieces in the actual coarsening (BHPW l.616–620, 774). -/
theorem edgeContractedPieceOn_retained (i : EdgeRetainedPosition F red circle n R hR e) :
    edgeContractedPieceOn F red circle n R hR e K selected m hm
        (.inr (edgeRetainedPositionEquiv F red circle n R hR e i)) =
      edgeRetainedSelectionOn F red circle n R hR e K selected m hm i := rfl

/-- Two actual regular positions on the same original edge are
consecutive exactly when their finite positions differ by one
(BHPW l.478–487, 616–620, 774). -/
theorem edge_next_position_iff (i j : Fin (m (.inl e) + 1)) :
    next K red selected m ((regularPieceEquiv K red selected m).symm ⟨.inl e, i⟩).val =
      ((regularPieceEquiv K red selected m).symm ⟨.inl e, j⟩).val ↔ i.val + 1 = j.val := by
  constructor
  · intro he
    obtain ⟨k, hk, hik⟩ := edge_regular_successor K red selected m e i _ he
    have hkj : k = j := Fin.ext (congrArg
      (fun z : (r : Regular red selected) × Fin (m r + 1) => z.2.val)
      ((regularPieceEquiv K red selected m).symm.injective hk.symm))
    exact hik.trans (congrArg Fin.val hkj)
  · intro he
    have hi : i.val < m (.inl e) := by have hj := j.isLt; omega
    exact (next_position K red selected m (.inl e) i hi).trans
      (congrArg (fun k => ((regularPieceEquiv K red selected m).symm ⟨.inl e, k⟩).val)
        (Fin.ext he))

/-- The complete actual coarsened edge successor retains the original
terminal-to-initial adjacency (BHPW l.478–487, 616–620, 774). -/
theorem edgeContractedPieceOn_adjacent (x y : EdgePieceLabel F red circle n R e) :
    next K red selected m (edgeContractedPieceOn F red circle n R hR e K selected m hm x).val =
        (edgeContractedPieceOn F red circle n R hR e K selected m hm y).val ↔
      (edgePieceEnd F red circle n R hR e x).val + 1 =
        (edgePieceStart F red circle n R e y).val :=
  (edge_next_position_iff red e K selected m _ _).trans
    (edgePiecePositionEquiv_adjacent F red circle n R hR e selected m hm x y)

/-- Every coarsened piece retains its original initial trivalent
endpoint or regular port (BHPW l.478–487, 616–620, 774). -/
theorem edgeContractedPieceOn_endpoint_false (x : EdgePieceLabel F red circle n R e) :
    endpoint K red selected m (edgeContractedPieceOn F red circle n R hR e K selected m hm x)
        false =
      endpoint F red circle n ((regularPieceEquiv F red circle n).symm
        ⟨.inl e, edgePieceStart F red circle n R e x⟩) false := by
  change (if (edgePiecePositionEquiv F red circle n R hR e selected m hm x).val = 0 then
    some (e.val, false) else none) =
      if (edgePieceStart F red circle n R e x).val = 0 then some (e.val, false) else none
  simp only [edgePiecePositionEquiv_zero_iff F red circle n R hR e selected m hm x]

/-- Every coarsened piece retains its original terminal trivalent
endpoint or regular port (BHPW l.478–487, 616–620, 774). -/
theorem edgeContractedPieceOn_endpoint_true (x : EdgePieceLabel F red circle n R e) :
    endpoint K red selected m (edgeContractedPieceOn F red circle n R hR e K selected m hm x)
        true =
      endpoint F red circle n ((regularPieceEquiv F red circle n).symm
        ⟨.inl e, edgePieceEnd F red circle n R hR e x⟩) true := by
  change (if (edgePiecePositionEquiv F red circle n R hR e selected m hm x).val = m (.inl e) then
    some (e.val, true) else none) =
      if (edgePieceEnd F red circle n R hR e x).val = n (.inl e) then some (e.val, true) else none
  simp only [edgePiecePositionEquiv_last_iff F red circle n R hR e selected m hm x]

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
