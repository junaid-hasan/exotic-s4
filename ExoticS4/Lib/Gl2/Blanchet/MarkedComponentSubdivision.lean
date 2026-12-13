module

public import ExoticS4.Lib.Gl2.Blanchet.OrderedIntervalPieces

/-!
# Endpoint subdivisions on the entire regular boundary

Assemble the closed pieces of all regular components into the actual
marked boundary, retaining their component, oriented endpoints and
successor separation (BHPW (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {α : Type}

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)

/-- Successive regular pieces lie on the same original regular component.
At an original trivalent endpoint continuation meets a binding side
(BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
theorem next_regular_component (r t : Regular red circle)
    (i : Fin (n r + 1)) (j : Fin (n t + 1))
    (he : next F red circle n ((regularPieceEquiv F red circle n).symm ⟨r, i⟩).val =
      ((regularPieceEquiv F red circle n).symm ⟨t, j⟩).val) : r = t := by
  by_cases hi : i.val < n r
  · exact congrArg Sigma.fst ((regularPieceEquiv F red circle n).symm.injective
      (Subtype.ext ((next_position F red circle n r i hi).symm.trans he)))
  · have hilast : i = Fin.last (n r) := Fin.ext (by simp only [Fin.val_last]; omega)
    subst i
    cases r with
    | inl e => exact False.elim (next_edge_last_not_regular F red circle n e
        (he.symm ▸ ((regularPieceEquiv F red circle n).symm ⟨t, j⟩).property))
    | inr c => exact congrArg Sigma.fst ((regularPieceEquiv F red circle n).symm.injective
        (Subtype.ext ((next_circle_last F red circle n c).symm.trans he)))

open IntervalCommonRefinement

variable [LinearOrder α]

/-- All ordered endpoint pieces on all components are exactly the actual
marked regular pieces (BHPW (2.19), l.616–620). -/
def endpointPieceEquiv (s : Regular red circle → Finset α)
    (hn : ∀ r, (s r).card = n r + 2) :
    ((r : Regular red circle) × Piece (s r)) ≃ RegularPiece F red circle n :=
  (Equiv.sigmaCongrRight (fun r => pieceEquiv (s r) (n r) (hn r))).trans
    (regularPieceEquiv F red circle n).symm

/-- Original closed-endpoint separation suffices for separation of
actual marked pieces. The cyclic condition
excludes a selected terminal piece followed by a selected initial piece
(BHPW l.616–620). -/
theorem pieceEmbedding_separated_of_no_wrap (r : Regular red circle) (s : Finset α)
    (hn : s.card = n r + 2) {I : Type} (ι : I ↪ Piece s)
    (hsep : ∀ a b, (ι a).val.2 ≠ (ι b).val.1)
    (hwrap : ∀ c, r = .inr c → ∀ a b,
      pieceIndex s (n r) hn (ι a) = Fin.last (n r) →
      pieceIndex s (n r) hn (ι b) ≠ 0) (a b : I) :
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
      exact hwrap c rfl a b hlast (Fin.ext (congrArg
        (fun z : (r : Regular red circle) × Fin (n r + 1) => z.2.val) hz))


/-- Assemble independent interval families on every original regular
component into one embedding in the actual marked boundary
(BHPW (2.19), l.616–620). -/
def endpointSelection (s : Regular red circle → Finset α)
    (hn : ∀ r, (s r).card = n r + 2) {I : Regular red circle → Type}
    (ι : ∀ r, I r ↪ Piece (s r)) :
    ((r : Regular red circle) × I r) ↪ RegularPiece F red circle n :=
  (Function.Embedding.sigmaMap (Function.Embedding.refl _) ι).trans
    (endpointPieceEquiv F red circle n s hn).toEmbedding

/-- Global endpoint selection retains its original regular component
(BHPW (2.19), l.616–620). -/
@[simp] theorem endpointSelection_component (s : Regular red circle → Finset α)
    (hn : ∀ r, (s r).card = n r + 2) {I : Regular red circle → Type}
    (ι : ∀ r, I r ↪ Piece (s r)) (x : (r : Regular red circle) × I r) :
    (regularPieceEquiv F red circle n (endpointSelection F red circle n s hn ι x)).1 = x.1 :=
  congrArg Sigma.fst ((regularPieceEquiv F red circle n).apply_symm_apply _)

/-- Global separation follows from original closed-endpoint separation
on each component and the cyclic endpoint condition on circles
(BHPW (2.19), l.616–620). -/
theorem endpointSelection_separated (s : Regular red circle → Finset α)
    (hn : ∀ r, (s r).card = n r + 2) {I : Regular red circle → Type}
    (ι : ∀ r, I r ↪ Piece (s r))
    (hsep : ∀ r a b, (ι r a).val.2 ≠ (ι r b).val.1)
    (hwrap : ∀ c a b,
      pieceIndex (s (.inr c)) (n (.inr c)) (hn (.inr c)) (ι (.inr c) a) =
        Fin.last (n (.inr c)) →
      pieceIndex (s (.inr c)) (n (.inr c)) (hn (.inr c)) (ι (.inr c) b) ≠ 0)
    (a b : (r : Regular red circle) × I r) :
    next F red circle n (endpointSelection F red circle n s hn ι a).val ≠
      (endpointSelection F red circle n s hn ι b).val := by
  rcases a with ⟨r, a⟩
  rcases b with ⟨t, b⟩
  intro he
  have hrt := next_regular_component F red circle n r t
    (pieceIndex (s r) (n r) (hn r) (ι r a))
    (pieceIndex (s t) (n t) (hn t) (ι t b)) he
  subst t
  exact pieceEmbedding_separated_of_no_wrap F red circle n r (s r) (hn r) (ι r)
    (hsep r) (fun c hr => hr ▸ hwrap c) a b he

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
