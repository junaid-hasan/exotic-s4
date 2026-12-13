module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedEndpointSubdivision

/-!
# Exact selected positions in independently specified refined markings

Transport the computed flattened counts to the specified target counts.
The first flattened occurrence of each surviving interval is exactly its
closed piece in the target endpoint set, with its original label
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open IntervalCommonRefinement

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red)
  {n m : Regular red circle → ℕ}

/-- Regular-component coordinates retain the actual occurrence index
(BHPW (2.19), l.616–620). -/
theorem regularPieceEquiv_position (x : RegularPiece F red circle n) :
    (regularPieceEquiv F red circle n x).2.val = x.val.2.val := by
  rcases x with ⟨⟨(s | e) | c, i⟩, h⟩ <;> first | exact False.elim h | rfl

/-- Transport actual regular occurrences through an equality of marking
counts (BHPW (2.19), l.616–620). -/
def markingPieceEquiv (h : n = m) : RegularPiece F red circle n ≃
    RegularPiece F red circle m := by
  subst m
  exact Equiv.refl _

/-- Count transport leaves the component unchanged (BHPW l.616–620). -/
@[simp] theorem markingPieceEquiv_component (h : n = m) (x : RegularPiece F red circle n) :
    (regularPieceEquiv F red circle m (markingPieceEquiv F red circle h x)).1 =
      (regularPieceEquiv F red circle n x).1 := by
  subst m
  rfl

/-- Count transport leaves the oriented finite position unchanged
(BHPW (2.19), l.616–620). -/
@[simp] theorem markingPieceEquiv_position (h : n = m) (x : RegularPiece F red circle n) :
    (markingPieceEquiv F red circle h x).val.2.val = x.val.2.val := by
  subst m
  rfl

variable {α : Type} [LinearOrder α] (n m : Regular red circle → ℕ)
  (s t : Regular red circle → Finset α)
  (hn : ∀ r, (s r).card = n r + 2) (hm : ∀ r, (t r).card = m r + 2)
  (h : ∀ r, s r ⊆ t r) (lo hi : Regular red circle → α)
  (hs : ∀ r, Extremes (s r) (lo r) (hi r)) (ht : ∀ r, Extremes (t r) (lo r) (hi r))

/-- Embed each old regular piece by its first extra piece, now in the
independently specified target marking (BHPW l.616–620). -/
def endpointRefinementPiece : RegularPiece F red circle n ↪ RegularPiece F red circle m :=
  (firstFlattenPiece F red circle n (endpointExtra F red circle n m s t hn hm h)).trans
    (markingPieceEquiv F red circle
      (flattenMarks_endpointExtra F red circle n m s t hn hm h lo hi hs ht)).toEmbedding

/-- The exact target index is the actual included initial endpoint index
(BHPW (2.19), l.616–620). -/
theorem endpointRefinementPiece_position (r : Regular red circle) (i : Fin (n r + 1)) :
    (endpointRefinementPiece F red circle n m s t hn hm h lo hi hs ht
      ((regularPieceEquiv F red circle n).symm ⟨r, i⟩)).val.2.val =
        (refinementEndpoint (hn r) (hm r) (h r) i.castSucc).val :=
  (markingPieceEquiv_position F red circle _ _).trans
    (firstFlattenPiece_endpointExtra_position F red circle n m s t hn hm h lo hi hs ht r i)

/-- Every actual original regular component is retained (BHPW l.616–620). -/
theorem endpointRefinementPiece_component (x : RegularPiece F red circle n) :
    (regularPieceEquiv F red circle m
      (endpointRefinementPiece F red circle n m s t hn hm h lo hi hs ht x)).1 =
      (regularPieceEquiv F red circle n x).1 :=
  (markingPieceEquiv_component F red circle _ _).trans
    (firstFlattenPiece_component F red circle n _ x)

/-- Every selected closed interval that survives is exactly its target
piece, rather than merely a piece on the same component
(BHPW (2.19), l.616–620). -/
theorem endpointRefinementPiece_selected (r : Regular red circle) (x : Piece (s r))
    (hc : Consecutive (t r) x.val.1 x.val.2) :
    endpointRefinementPiece F red circle n m s t hn hm h lo hi hs ht
      (pieceEmbedding F red circle n r (s r) (hn r) x) =
        pieceEmbedding F red circle m r (t r) (hm r) ⟨x.val, hc⟩ := by
  apply (regularPieceEquiv F red circle m).injective
  have hcomponent : (regularPieceEquiv F red circle m
      (endpointRefinementPiece F red circle n m s t hn hm h lo hi hs ht
        (pieceEmbedding F red circle n r (s r) (hn r) x))).1 = r := by
    simpa only [pieceEmbedding_position] using
      endpointRefinementPiece_component F red circle n m s t hn hm h lo hi hs ht
        (pieceEmbedding F red circle n r (s r) (hn r) x)
  rw [pieceEmbedding_position]
  refine Sigma.ext hcomponent ?_
  apply (Fin.heq_ext_iff (congrArg (fun r => m r + 1) hcomponent)).mpr
  rw [regularPieceEquiv_position]
  have hp := endpointRefinementPiece_position F red circle n m s t hn hm h lo hi hs ht r
    (pieceIndex (s r) (n r) (hn r) x)
  exact hp.trans (refinementEndpoint_pieceIndex (hn r) (hm r) (h r) x hc)

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
