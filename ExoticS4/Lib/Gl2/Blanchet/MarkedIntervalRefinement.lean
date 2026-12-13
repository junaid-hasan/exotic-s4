module

public import ExoticS4.Lib.Gl2.Blanchet.ProtectedIntervalRefinement
public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionPositions

/-!
# Ordered endpoint subdivisions as actual marked regular selections

The consecutive intervals of a finite endpoint set give actual marked
pieces of an original regular component. Separation follows from the
original closed endpoints; on circles the initial piece at the chosen cut is required to be
unselected (BHPW (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.IntervalCommonRefinement

variable {α : Type} [LinearOrder α]

/-- Reindex closed pieces by the actual number of marked regular
positions (BHPW (2.19), l.616–620). -/
def pieceIndex (s : Finset α) (n : ℕ) (hn : s.card = n + 2) : Piece s ↪ Fin (n + 1) :=
  (piecePosition s).trans (finCongr (show s.card - 1 = n + 1 by omega)).toEmbedding

/-- Finite reindexing preserves each actual oriented position
(BHPW l.616–620). -/
@[simp] theorem pieceIndex_val (s : Finset α) (n : ℕ) (hn : s.card = n + 2) (x : Piece s) :
    (pieceIndex s n hn x).val = (piecePosition s x).val := rfl

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red)
  (n : WebPrefoam.MarkedBoundary.Regular red circle → ℕ)

open WebPrefoam.MarkedBoundary

/-- Consecutive closed intervals give actual marked regular pieces,
with their original component and oriented position
(BHPW (2.19), l.616–620). -/
def pieceEmbedding (r : Regular red circle) (s : Finset α) (hn : s.card = n r + 2) :
    Piece s ↪ RegularPiece F red circle n :=
  (pieceIndex s (n r) hn).trans ((Function.Embedding.sigmaMk r).trans
    (regularPieceEquiv F red circle n).symm.toEmbedding)

/-- The actual component and finite position are retained
(BHPW (2.19), l.616–620). -/
@[simp] theorem pieceEmbedding_position (r : Regular red circle) (s : Finset α)
    (hn : s.card = n r + 2) (x : Piece s) :
    regularPieceEquiv F red circle n (pieceEmbedding F red circle n r s hn x) =
      ⟨r, pieceIndex s (n r) hn x⟩ := (regularPieceEquiv F red circle n).apply_symm_apply _

/-- Original closed-endpoint separation suffices for separation of
actual marked pieces. For a circle, its chosen initial piece is unselected (BHPW l.616–620). -/
theorem pieceEmbedding_separated (r : Regular red circle) (s : Finset α)
    (hn : s.card = n r + 2) {I : Type} (ι : I ↪ Piece s)
    (hsep : ∀ a b, (ι a).val.2 ≠ (ι b).val.1)
    (hcut : ∀ c, r = .inr c → ∀ i, (pieceIndex s (n r) hn (ι i)).val ≠ 0) (a b : I) :
    next F red circle n (pieceEmbedding F red circle n r s hn (ι a)).val ≠
      (pieceEmbedding F red circle n r s hn (ι b)).val := by
  intro he
  by_cases hi : (pieceIndex s (n r) hn (ι a)).val < n r
  · have hp := next_position F red circle n r (pieceIndex s (n r) hn (ι a)) hi
    have hpidx : (pieceIndex s (n r) hn (ι a)).val + 1 =
        (pieceIndex s (n r) hn (ι b)).val :=
      congrArg (fun z : (r : Regular red circle) × Fin (n r + 1) => z.2.val)
        ((regularPieceEquiv F red circle n).symm.injective (Subtype.ext (hp.symm.trans he)))
    exact hsep a b ((piecePosition_succ_iff (ι a) (ι b)).mp hpidx)
  · have hlast : pieceIndex s (n r) hn (ι a) = Fin.last (n r) := Fin.ext (by
      have hj := (pieceIndex s (n r) hn (ι a)).isLt
      simp only [Fin.val_last]
      omega)
    change next F red circle n ((regularPieceEquiv F red circle n).symm
      ⟨r, pieceIndex s (n r) hn (ι a)⟩).val = _ at he
    rw [hlast] at he
    cases r with
    | inl e =>
      exact next_edge_last_not_regular F red circle n e
        (he.symm ▸ (pieceEmbedding F red circle n (.inl e) s hn (ι b)).property)
    | inr c =>
      have hz : (⟨.inr c, pieceIndex s (n (.inr c)) hn (ι b)⟩ :
          (r : Regular red circle) × Fin (n r + 1)) = ⟨.inr c, 0⟩ :=
        (regularPieceEquiv F red circle n).symm.injective
          (Subtype.ext (he.symm.trans (next_circle_last F red circle n c)))
      exact hcut c rfl b (congrArg
        (fun z : (r : Regular red circle) × Fin (n r + 1) => z.2.val) hz)

/-- Construct both original selected families as actual marked pieces
in the endpoint common subdivision, after suppressing interior marks
(BHPW (2.19), l.616–620). -/
def commonMarkedSelection (r : Regular red circle) {I J : Type} {s t : Finset α}
    (ι : I ↪ Piece s) (κ : J ↪ Piece t)
    (hdisj : ∀ i j, i ≠ j →
      (joint ι κ i).2 < (joint ι κ j).1 ∨ (joint ι κ j).2 < (joint ι κ i).1)
    (hn : (commonSuppressed ι κ).card = n r + 2) :
    I ⊕ J ↪ RegularPiece F red circle n :=
  (commonSelection ι κ hdisj).trans
    (pieceEmbedding F red circle n r (commonSuppressed ι κ) hn)

/-- The constructed joint actual marked selection is separated, with
only the original endpoint disjointness and circle-cut condition supplied
(BHPW (2.19), l.616–620). -/
theorem commonMarkedSelection_separated (r : Regular red circle) {I J : Type} {s t : Finset α}
    (ι : I ↪ Piece s) (κ : J ↪ Piece t)
    (hdisj : ∀ i j, i ≠ j →
      (joint ι κ i).2 < (joint ι κ j).1 ∨ (joint ι κ j).2 < (joint ι κ i).1)
    (hn : (commonSuppressed ι κ).card = n r + 2)
    (hcut : ∀ c, r = .inr c → ∀ i,
      (pieceIndex (commonSuppressed ι κ) (n r) hn (commonSelection ι κ hdisj i)).val ≠ 0)
    (a b : I ⊕ J) :
    next F red circle n (commonMarkedSelection F red circle n r ι κ hdisj hn a).val ≠
      (commonMarkedSelection F red circle n r ι κ hdisj hn b).val :=
  pieceEmbedding_separated F red circle n r (commonSuppressed ι κ) hn
    (commonSelection ι κ hdisj) (commonSelection_separated ι κ hdisj) hcut a b

end ExoticS4.Gl2.Blanchet.IntervalCommonRefinement
