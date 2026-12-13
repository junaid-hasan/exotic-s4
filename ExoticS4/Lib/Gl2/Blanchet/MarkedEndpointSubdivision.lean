module

public import ExoticS4.Lib.Gl2.Blanchet.EndpointRefinementSubdivision
public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlattenSelections
public import ExoticS4.Lib.Gl2.Blanchet.MarkedComponentSubdivision

/-!
# Computed endpoint refinements on actual prefoam boundaries

Apply the endpoint-gap counts on every regular edge and unselected
circle. The actual flattened marking has the prescribed refined count,
and its selected pieces have the exact refined endpoint indices
(BHPW Figure 1, l.478–487, (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open IntervalCommonRefinement

variable {α : Type} [LinearOrder α] {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n m : Regular red circle → ℕ)
  (s t : Regular red circle → Finset α)
  (hn : ∀ r, (s r).card = n r + 2) (hm : ∀ r, (t r).card = m r + 2)
  (h : ∀ r, s r ⊆ t r)

/-- Actual extra counts on all original regular pieces, computed from
ordered endpoint inclusions (BHPW (2.19), l.616–620). -/
def endpointExtra (x : RegularPiece F red circle n) : ℕ :=
  let y := regularPieceEquiv F red circle n x
  refinementExtra (hn y.1) (hm y.1) (h y.1) y.2

/-- Each component's extra counts are precisely the computed endpoint
gaps (BHPW (2.19), l.616–620). -/
@[simp] theorem endpointExtra_component (r : Regular red circle) (i : Fin (n r + 1)) :
    endpointExtra F red circle n m s t hn hm h
      ((regularPieceEquiv F red circle n).symm ⟨r, i⟩) =
        refinementExtra (hn r) (hm r) (h r) i := by
  cases r <;> rfl

variable (lo hi : Regular red circle → α)
  (hs : ∀ r, Extremes (s r) (lo r) (hi r)) (ht : ∀ r, Extremes (t r) (lo r) (hi r))

include hs ht in
/-- The computed actual flattened marking equals the prescribed marking
on every component, with independently chosen counts (BHPW l.616–620). -/
theorem flattenMarks_endpointExtra :
    flattenMarks F red circle n (endpointExtra F red circle n m s t hn hm h) = m := by
  funext r
  simp only [flattenMarks, endpointExtra_component]
  exact refinementExtra_count (hn r) (hm r) (h r) (hs r) (ht r)

include hs ht in
/-- The first extra piece has exactly the included original endpoint
position in the prescribed refined subdivision (BHPW l.616–620). -/
theorem firstFlattenPiece_endpointExtra_position (r : Regular red circle)
    (i : Fin (n r + 1)) :
    (firstFlattenPiece F red circle n (endpointExtra F red circle n m s t hn hm h)
      ((regularPieceEquiv F red circle n).symm ⟨r, i⟩)).val.2.val =
        (refinementEndpoint (hn r) (hm r) (h r) i.castSucc).val := by
  rw [firstFlattenPiece_position, RegularSubdivision.flattenPosition_val]
  cases r with
  | inl e =>
    change (∑ k : Fin i.val,
      (refinementExtra (hn (.inl e)) (hm (.inl e)) (h (.inl e))
        (Fin.castLE i.isLt.le k) + 1)) + 0 = _
    simpa only [Nat.add_zero, refinementExtra, Fin.castSucc, Fin.castAdd, Fin.castLE] using
      FiniteRefinementSubdivision.sum_gaps
      (refinementEndpoint (hn (.inl e)) (hm (.inl e)) (h (.inl e)))
      (refinementEndpoint_first (hn (.inl e)) (hm (.inl e)) (h (.inl e))
        (hs (.inl e)) (ht (.inl e))) i.val i.isLt.le
  | inr c =>
    change (∑ k : Fin i.val,
      (refinementExtra (hn (.inr c)) (hm (.inr c)) (h (.inr c))
        (Fin.castLE i.isLt.le k) + 1)) + 0 = _
    simpa only [Nat.add_zero, refinementExtra, Fin.castSucc, Fin.castAdd, Fin.castLE] using
      FiniteRefinementSubdivision.sum_gaps
      (refinementEndpoint (hn (.inr c)) (hm (.inr c)) (h (.inr c)))
      (refinementEndpoint_first (hn (.inr c)) (hm (.inr c)) (h (.inr c))
        (hs (.inr c)) (ht (.inr c))) i.val i.isLt.le

/-- A selected original closed interval receives no extra mark whenever
its two endpoint values remain consecutive in the target subdivision
(BHPW (2.19), l.616–620). -/
theorem endpointExtra_zero (r : Regular red circle) (x : Piece (s r))
    (hc : Consecutive (t r) x.val.1 x.val.2) :
    endpointExtra F red circle n m s t hn hm h
      (pieceEmbedding F red circle n r (s r) (hn r) x) = 0 := by
  rw [show pieceEmbedding F red circle n r (s r) (hn r) x =
    (regularPieceEquiv F red circle n).symm ⟨r, pieceIndex (s r) (n r) (hn r) x⟩ from rfl,
    endpointExtra_component]
  apply refinementExtra_zero
  have he := congrArg Subtype.val (pieceAt_pieceIndex (s r) (n r) (hn r) x)
  have ha := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  change (s r).orderEmbOfFin (hn r) (pieceIndex (s r) (n r) (hn r) x).castSucc = x.val.1 at ha
  change (s r).orderEmbOfFin (hn r) (pieceIndex (s r) (n r) (hn r) x).succ = x.val.2 at hb
  simpa only [ha, hb] using hc

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
