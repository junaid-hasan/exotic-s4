module

public import ExoticS4.Lib.Gl2.Blanchet.FiniteRefinementSubdivision
public import ExoticS4.Lib.Gl2.Blanchet.IntervalRefinementExtremes

/-!
# Actual extra subdivisions of ordered endpoint sets

An inclusion of endpoint sets with the same extremes is realized by
computed extra counts on the original pieces. Concatenation recovers
the refined indices, including every selected interval that survives
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.IntervalCommonRefinement

variable {α : Type} [LinearOrder α] {s t : Finset α} {n m : ℕ}

/-- Include the ordered endpoint indices, retaining the independently
specified original and refined counts (BHPW (2.19), l.616–620). -/
def refinementEndpoint (hn : s.card = n + 2) (hm : t.card = m + 2) (h : s ⊆ t) :
    Fin (n + 2) ↪o Fin (m + 2) :=
  (Fin.castOrderIso hn.symm).toOrderEmbedding.trans
    ((endpointInclusion h).trans (Fin.castOrderIso hm).toOrderEmbedding)

/-- Inclusion preserves each actual endpoint value (BHPW l.616–620). -/
theorem refinementEndpoint_value (hn : s.card = n + 2) (hm : t.card = m + 2)
    (h : s ⊆ t) (i : Fin (n + 2)) :
    t.orderEmbOfFin hm (refinementEndpoint hn hm h i) = s.orderEmbOfFin hn i := by
  calc
    t.orderEmbOfFin hm (refinementEndpoint hn hm h i) =
        t.orderEmbOfFin rfl (endpointInclusion h ((finCongr hn.symm) i)) :=
      (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff).mpr rfl
    _ = s.orderEmbOfFin rfl ((finCongr hn.symm) i) := endpointInclusion_value h _
    _ = s.orderEmbOfFin hn i := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff).mpr rfl

/-- The included endpoint's index is its actual refined ordered position
(BHPW (2.19), l.616–620). -/
theorem refinementEndpoint_position (hn : s.card = n + 2) (hm : t.card = m + 2)
    (h : s ⊆ t) (i : Fin (n + 2)) :
    (position t ⟨s.orderEmbOfFin hn i, h (s.orderEmbOfFin_mem hn i)⟩).val =
      (refinementEndpoint hn hm h i).val := by
  have hp := position_orderEmb t hm (refinementEndpoint hn hm h i)
  simpa only [refinementEndpoint_value] using hp

/-- The common original initial endpoint has refined index zero
(BHPW (2.19), l.616–620). -/
theorem refinementEndpoint_first (hn : s.card = n + 2) (hm : t.card = m + 2)
    (h : s ⊆ t) {a b : α} (hs : Extremes s a b) (ht : Extremes t a b) :
    refinementEndpoint hn hm h 0 = 0 := by
  apply (t.orderEmbOfFin hm).injective
  rw [refinementEndpoint_value, firstEndpoint_eq hs, firstEndpoint_eq ht]

/-- The common original terminal endpoint has the final refined index
(BHPW (2.19), l.616–620). -/
theorem refinementEndpoint_last (hn : s.card = n + 2) (hm : t.card = m + 2)
    (h : s ⊆ t) {a b : α} (hs : Extremes s a b) (ht : Extremes t a b) :
    refinementEndpoint hn hm h (Fin.last (n + 1)) = Fin.last (m + 1) := by
  apply (t.orderEmbOfFin hm).injective
  rw [refinementEndpoint_value, lastEndpoint_eq hs, lastEndpoint_eq ht]

/-- Construct the extra interior marking count of each original piece
from its actual refined endpoint indices (BHPW l.616–620). -/
def refinementExtra (hn : s.card = n + 2) (hm : t.card = m + 2) (h : s ⊆ t) :
    Fin (n + 1) → ℕ := FiniteRefinementSubdivision.extra (refinementEndpoint hn hm h)

/-- The computed extra subdivision has exactly the refined marking count;
no equality of independent marking counts is assumed (BHPW l.616–620). -/
theorem refinementExtra_count (hn : s.card = n + 2) (hm : t.card = m + 2)
    (h : s ⊆ t) {a b : α} (hs : Extremes s a b) (ht : Extremes t a b) :
    RegularSubdivision.flattenCount (fun _ : Unit => n)
      (fun x => refinementExtra hn hm h x.2) () = m :=
  FiniteRefinementSubdivision.flattenCount _ (refinementEndpoint_first hn hm h hs ht)
    (refinementEndpoint_last hn hm h hs ht)

/-- Concatenating the computed extra pieces recovers their precise
positions in the refined endpoint set (BHPW (2.19), l.616–620). -/
theorem refinementExtra_position (hn : s.card = n + 2) (hm : t.card = m + 2)
    (h : s ⊆ t) {a b : α} (hs : Extremes s a b) (ht : Extremes t a b)
    (i : Fin (n + 1)) (j : Fin (refinementExtra hn hm h i + 1)) :
    (RegularSubdivision.flattenPosition (fun _ : Unit => n)
      (fun x => refinementExtra hn hm h x.2) () ⟨i, j⟩).val =
        (refinementEndpoint hn hm h i.castSucc).val + j.val :=
  FiniteRefinementSubdivision.flattenPosition _ (refinementEndpoint_first hn hm h hs ht) i j

/-- Every selected interval that survives as a single refined piece
receives zero extra marks (BHPW (2.19), l.616–620). -/
theorem refinementExtra_zero (hn : s.card = n + 2) (hm : t.card = m + 2)
    (h : s ⊆ t) (i : Fin (n + 1))
    (hc : Consecutive t (s.orderEmbOfFin hn i.castSucc) (s.orderEmbOfFin hn i.succ)) :
    refinementExtra hn hm h i = 0 := by
  apply (FiniteRefinementSubdivision.extra_zero_iff _ i).mpr
  have hp := position_succ hc
  rw [refinementEndpoint_position hn hm h i.castSucc,
    refinementEndpoint_position hn hm h i.succ] at hp
  exact hp.symm

/-- An interval that survives keeps exactly the included initial
endpoint index, with both original endpoint values (BHPW l.616–620). -/
theorem refinementEndpoint_pieceIndex (hn : s.card = n + 2) (hm : t.card = m + 2)
    (h : s ⊆ t) (x : Piece s) (hc : Consecutive t x.val.1 x.val.2) :
    (refinementEndpoint hn hm h (pieceIndex s n hn x).castSucc).val =
      (pieceIndex t m hm ⟨x.val, hc⟩).val := by
  rw [← refinementEndpoint_position]
  have ha := congrArg (fun y : Piece s => y.val.1) (pieceAt_pieceIndex s n hn x)
  change s.orderEmbOfFin hn (pieceIndex s n hn x).castSucc = x.val.1 at ha
  simp only [ha, pieceIndex_val, piecePosition]
  rfl

end ExoticS4.Gl2.Blanchet.IntervalCommonRefinement
