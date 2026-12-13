module

public import ExoticS4.Lib.Gl2.Blanchet.GlobalMarkedRefinement

/-!
# Ordered endpoint presentations of existing marked selections

Any existing marked selection can be expressed componentwise using
arbitrary ordered endpoint sets of its original cardinalities. The
bijection retains every original interval label and its actual marked
occurrence (BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open IntervalCommonRefinement

variable {α : Type} [LinearOrder α] {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (s : Regular red circle → Finset α) (hn : ∀ r, (s r).card = n r + 2)
  {L : Type} (ι : L ↪ RegularPiece F red circle n)

/-- Express an original selected occurrence by its component and the two
actual consecutive endpoint values (BHPW (2.19), l.616–620). -/
def selectedEndpoints : L ↪ ((r : Regular red circle) × Piece (s r)) :=
  ι.trans (endpointPieceEquiv F red circle n s hn).symm.toEmbedding

/-- Selected closed pieces on a specified original regular component
(BHPW (2.19), l.616–620). -/
abbrev ComponentSelection (r : Regular red circle) :=
  {p : Piece (s r) // (⟨r, p⟩ : (r : Regular red circle) × Piece (s r)) ∈
    Set.range (selectedEndpoints F red circle n s hn ι)}

/-- Select exactly the original pieces on each regular component
(BHPW (2.19), l.616–620). -/
def componentSelection (r : Regular red circle) :
    ComponentSelection F red circle n s hn ι r ↪ Piece (s r) :=
  Function.Embedding.subtype _

/-- Componentwise presentation is a bijective reindexing of the original
interval labels, rather than a new family of intervals
(BHPW (2.19), l.616–620). -/
def componentSelectionEquiv :
    ((r : Regular red circle) × ComponentSelection F red circle n s hn ι r) ≃ L :=
  ({ toFun := fun ⟨r, ⟨p, hp⟩⟩ => ⟨⟨r, p⟩, hp⟩
     invFun := fun ⟨⟨r, p⟩, hp⟩ => ⟨r, ⟨p, hp⟩⟩
     left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
     right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl } :
    ((r : Regular red circle) × ComponentSelection F red circle n s hn ι r) ≃
      Set.range (selectedEndpoints F red circle n s hn ι)).trans
    (Equiv.ofInjective (selectedEndpoints F red circle n s hn ι)
      (selectedEndpoints F red circle n s hn ι).injective).symm

/-- Returning the componentwise endpoint presentation to the actual marked
boundary recovers the exact original selected occurrence
(BHPW (2.19), l.616–620). -/
theorem endpointSelection_original
    (x : (r : Regular red circle) × ComponentSelection F red circle n s hn ι r) :
    endpointSelection F red circle n s hn (componentSelection F red circle n s hn ι) x =
      ι (componentSelectionEquiv F red circle n s hn ι x) := by
  apply (endpointPieceEquiv F red circle n s hn).symm.injective
  rw [show endpointSelection F red circle n s hn
    (componentSelection F red circle n s hn ι) x =
    endpointPieceEquiv F red circle n s hn ⟨x.1, x.2.val⟩ from rfl, Equiv.symm_apply_apply]
  exact (congrArg Subtype.val ((Equiv.ofInjective
    (selectedEndpoints F red circle n s hn ι)
    (selectedEndpoints F red circle n s hn ι).injective).apply_symm_apply
      ⟨⟨x.1, x.2.val⟩, x.2.property⟩)).symm

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
