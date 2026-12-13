module

public import ExoticS4.Lib.Gl2.Blanchet.IntervalRefinementExtremes
public import ExoticS4.Lib.Gl2.Blanchet.MarkedComponentSubdivision

/-!
# Original endpoint incidence under changes of marked subdivisions

A selected closed interval meets an original trivalent endpoint exactly
when its corresponding endpoint is an extreme of the original regular
edge. Extra interior marks do not affect this incidence
(BHPW Figure 1, l.478–487, (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open IntervalCommonRefinement

variable {α : Type} [LinearOrder α] {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)

/-- Original edge endpoints are exactly the extreme finite positions
(BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
theorem endpoint_at_position (e : {e : W.Edge // W.redEdge e = red})
    (i : Fin (n (.inl e) + 1)) (b : Bool) :
    endpoint F red circle n ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩) b =
      if i = (if b then Fin.last (n (.inl e)) else 0) then some (e.val, b) else none := by
  cases b <;> simp only [regularPieceEquiv_symm_edge, endpoint,
    Bool.false_eq_true, ↓reduceIte, Fin.ext_iff, Fin.val_last, Fin.val_zero]

/-- Endpoint values give the exact original incidence, with the full edge
label and induced direction retained (BHPW l.478–487, 616–620). -/
theorem endpoint_pieceEmbedding (r : Regular red circle) (s : Finset α)
    (hn : s.card = n r + 2) (lo hi : α) (hs : Extremes s lo hi) (x : Piece s) (b : Bool) :
    endpoint F red circle n (pieceEmbedding F red circle n r s hn x) b =
      match r with
      | .inl e => if (if b then x.val.2 = hi else x.val.1 = lo) then some (e.val, b) else none
      | .inr _ => none := by
  cases r with
  | inl e =>
    change endpoint F red circle n
      ((regularPieceEquiv F red circle n).symm
        ⟨.inl e, pieceIndex s (n (.inl e)) hn x⟩) b = _
    rw [endpoint_at_position]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, pieceIndex_zero_iff,
      pieceIndex_last_iff, firstEndpoint_eq hs, lastEndpoint_eq hs]
  | inr c => rfl

/-- Re-marking a closed interval with the same endpoints and the same
original component preserves both original trivalent endpoint incidences
(BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
theorem endpoint_pieceEmbedding_eq (m : Regular red circle → ℕ)
    (r : Regular red circle) (s t : Finset α)
    (hn : s.card = n r + 2) (hm : t.card = m r + 2)
    (lo hi : α) (hs : Extremes s lo hi) (ht : Extremes t lo hi)
    (x : Piece s) (y : Piece t) (hxy : x.val = y.val) (b : Bool) :
    endpoint F red circle n (pieceEmbedding F red circle n r s hn x) b =
      endpoint F red circle m (pieceEmbedding F red circle m r t hm y) b := by
  rw [endpoint_pieceEmbedding F red circle n r s hn lo hi hs x b,
    endpoint_pieceEmbedding F red circle m r t hm lo hi ht y b, hxy]
  cases r <;> rfl

variable [Fintype C]

/-- Actual finite marked positions (BHPW l.616–620). -/
local instance endpointTransportSegmentFintype :
    Fintype (Segment F red circle n) := Fintype.ofFinite _

/-- Actual finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance endpointTransportSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _

/-- Actual finite original corner segments (BHPW l.616–620). -/
local instance endpointTransportCornerFintype :
    Fintype (F.intervals.Segment red) := Fintype.ofFinite _

/-- The original cut facet attached to each regular component, including
unselected vertex-free circles (BHPW l.458–487, 616–620). -/
def componentFacet : Regular red circle → (F.surface red).Component
  | .inl e => F.segmentFacet red (.inr e)
  | .inr c => (F.surface red).boundary (.inr (.inl c.val))

/-- Every finite position of an original regular component has its
original cut-facet attachment (BHPW l.458–487, 616–620). -/
theorem attachment_at_position (r : Regular red circle) (i : Fin (n r + 1)) :
    (surface F red circle n).boundary
      (.inr (.inr ⟦((regularPieceEquiv F red circle n).symm ⟨r, i⟩).val⟧)) =
      componentFacet F red circle r := by
  cases r with
  | inl e => exact surface_boundary_segment F red circle n (.inr e) i
  | inr c => exact surface_boundary_circle_piece F red circle n c i

/-- Forgetting regular marked positions retains the actual attached
original cut facet (BHPW l.458–487, 616–620). -/
theorem attachment_regularPiece (x : RegularPiece F red circle n) :
    (surface F red circle n).boundary (.inr (.inr ⟦x.val⟧)) =
      componentFacet F red circle (regularPieceEquiv F red circle n x).1 := by
  simpa only [Sigma.eta, Equiv.symm_apply_apply] using attachment_at_position F red circle n
    (regularPieceEquiv F red circle n x).1 (regularPieceEquiv F red circle n x).2

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
