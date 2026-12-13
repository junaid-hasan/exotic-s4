module

public import ExoticS4.Lib.Gl2.Blanchet.ProtectedIntervalRefinement

/-!
# Every piece of a suppressed interval subdivision

Classify all coarsened pieces, including the unselected original pieces.
A coarsened piece is either one whole selected maximal interval or one
untouched original unit piece. This is needed to compare the complete
actual boundary permutations, beyond the selected interval attachments
(BHPW (2.19), l.616–620, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.IntervalCommonRefinement

variable {I : Type} (n : ℕ) (ι : I ↪ ℕ × ℕ)
  (hmem : ∀ i, (ι i).1 ∈ Finset.range (n + 2) ∧ (ι i).2 ∈ Finset.range (n + 2))
  (hlt : ∀ i, (ι i).1 < (ι i).2)
  (hdisj : ∀ i j, i ≠ j → (ι i).2 < (ι j).1 ∨ (ι j).2 < (ι i).1)

/-- Original unit pieces outside every selected closed interval
(BHPW l.616–620, 774). -/
abbrev RetainedPosition := {k : Fin (n + 1) // ∀ i, ¬ ((ι i).1 ≤ k.val ∧ k.val < (ι i).2)}

/-- An untouched unit piece retains both actual original endpoints
in the suppressed subdivision (BHPW l.616–620, 774). -/
theorem retainedPosition_consecutive (k : RetainedPosition n ι) :
    Consecutive (suppress (Finset.range (n + 2)) ι) k.val.val (k.val.val + 1) := by
  grind [Consecutive, mem_suppress]

/-- Embed every untouched original unit piece in the actual coarsened
closed pieces (BHPW l.616–620, 774). -/
def retainedPiece : RetainedPosition n ι ↪ Piece (suppress (Finset.range (n + 2)) ι) where
  toFun k := ⟨(k.val.val, k.val.val + 1), retainedPosition_consecutive n ι k⟩
  inj' _ _ he := Subtype.ext (Fin.ext (congrArg (fun x => x.val.1) he))

/-- A coarsened piece beginning inside a selected interval is that
entire selected interval, with both endpoints retained
(BHPW l.616–620, 774). -/
theorem piece_eq_selected_of_covers (x : Piece (suppress (Finset.range (n + 2)) ι))
    (i : I) (hi : (ι i).1 ≤ x.val.1 ∧ x.val.1 < (ι i).2) :
    x = suppressedSelection (Finset.range (n + 2)) ι hmem hlt hdisj i := by
  apply piece_fst_injective
  change x.val.1 = (ι i).1
  have hr := ((mem_suppress (Finset.range (n + 2)) ι x.val.1).mp x.property.1).2 i
  omega

/-- Every coarsened piece starts at an actual original unit-piece
position (BHPW l.616–620, 774). -/
theorem suppressedPiece_start_lt (x : Piece (suppress (Finset.range (n + 2)) ι)) :
    x.val.1 < n + 1 := by
  grind [Consecutive, mem_suppress]

/-- Untouched unit pieces and selected whole intervals are disjoint
in the actual coarsened subdivision (BHPW l.616–620, 774). -/
theorem retainedPiece_ne_selected (k : RetainedPosition n ι) (i : I) :
    retainedPiece n ι k ≠ suppressedSelection (Finset.range (n + 2)) ι hmem hlt hdisj i := by
  intro he
  have hp := congrArg (fun x : Piece (suppress (Finset.range (n + 2)) ι) => x.val) he
  change (k.val.val, k.val.val + 1) = ι i at hp
  exact k.property i (hp ▸ ⟨le_rfl, Nat.lt_succ_self _⟩)

/-- The classification includes every coarsened piece, without
assuming surjectivity of a proposed contraction (BHPW l.616–620, 774). -/
theorem suppressedPiece_cases (x : Piece (suppress (Finset.range (n + 2)) ι)) :
    (∃ i, suppressedSelection (Finset.range (n + 2)) ι hmem hlt hdisj i = x) ∨
      ∃ k, retainedPiece n ι k = x := by
  by_cases h : ∃ i, (ι i).1 ≤ x.val.1 ∧ x.val.1 < (ι i).2
  · exact h.elim (fun i hi =>
      .inl ⟨i, (piece_eq_selected_of_covers n ι hmem hlt hdisj x i hi).symm⟩)
  · exact .inr ⟨⟨⟨x.val.1, suppressedPiece_start_lt n ι x⟩, not_exists.mp h⟩,
      piece_fst_injective _ rfl⟩

/-- All actual coarsened pieces, with the original selected interval
labels and every original untouched unit-piece label retained
(BHPW l.616–620, 774). -/
def suppressedPieceEquiv : I ⊕ RetainedPosition n ι ≃
    Piece (suppress (Finset.range (n + 2)) ι) :=
  Equiv.ofBijective
    (Sum.elim (suppressedSelection (Finset.range (n + 2)) ι hmem hlt hdisj) (retainedPiece n ι))
    ⟨by
      rintro (i | k) (j | l) he
      · exact congrArg Sum.inl
          ((suppressedSelection (Finset.range (n + 2)) ι hmem hlt hdisj).injective he)
      · exact False.elim (retainedPiece_ne_selected n ι hmem hlt hdisj l i he.symm)
      · exact False.elim (retainedPiece_ne_selected n ι hmem hlt hdisj k j he)
      · exact congrArg Sum.inr ((retainedPiece n ι).injective he),
      fun x => (suppressedPiece_cases n ι hmem hlt hdisj x).elim
        (fun ⟨i, hi⟩ => ⟨.inl i, hi⟩) (fun ⟨k, hk⟩ => ⟨.inr k, hk⟩)⟩

/-- Both original endpoints of every piece in the complete
coarsening classification (BHPW l.616–620, 774). -/
@[simp] theorem suppressedPieceEquiv_endpoints (x : I ⊕ RetainedPosition n ι) :
    (suppressedPieceEquiv n ι hmem hlt hdisj x).val =
      Sum.elim ι (fun k : RetainedPosition n ι => (k.val.val, k.val.val + 1)) x := by
  cases x <;> rfl

/-- The complete classification retains oriented adjacency at every
coarsened piece, including unselected pieces (BHPW l.616–620, 774). -/
theorem suppressedPieceEquiv_adjacent (x y : I ⊕ RetainedPosition n ι) :
    (piecePosition _ (suppressedPieceEquiv n ι hmem hlt hdisj x)).val + 1 =
        (piecePosition _ (suppressedPieceEquiv n ι hmem hlt hdisj y)).val ↔
      (Sum.elim ι (fun k : RetainedPosition n ι => (k.val.val, k.val.val + 1)) x).2 =
        (Sum.elim ι (fun k : RetainedPosition n ι => (k.val.val, k.val.val + 1)) y).1 := by
  rw [piecePosition_succ_iff, suppressedPieceEquiv_endpoints, suppressedPieceEquiv_endpoints]

end ExoticS4.Gl2.Blanchet.IntervalCommonRefinement
