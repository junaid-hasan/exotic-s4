module

public import ExoticS4.Lib.Gl2.Blanchet.RegularPiecePartition
public import ExoticS4.Lib.Gl2.Blanchet.BoundaryCycleSubdivision

/-!
# Subdivision transport through regular continuation

The actual retained regular pieces are bijective with finite oriented
positions on the maximal output intervals and circles. Both interfaces,
every internal successor, and every constant boundary label are retained
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X : Type} [Finite X] (p : Equiv.Perm X) (R : X → Prop)

/-- Marked points needed to retain all original pieces on a maximal
regular interval (BHPW (2.19), l.616–620). -/
def edgeMarks (a : Initial p R) : ℕ := intervalLength p R a - 1

/-- Marked points needed to retain all original pieces on a regular
circle (BHPW (2.19), l.616–620). -/
def circleMarks (c : Circle p R) : ℕ :=
  BoundaryCycles.length (suppressionNext p R).traceLoopPerm c - 1

/-- Subdivision of an interval has exactly its original number of
retained pieces (BHPW (2.19), l.616–620). -/
@[simp] theorem edgeMarks_add_one (a : Initial p R) :
    edgeMarks p R a + 1 = intervalLength p R a :=
  Nat.sub_add_cancel (intervalLength_pos p R a)

/-- Subdivision of a circle has exactly its original number of pieces
(BHPW (2.19), l.616–620). -/
@[simp] theorem circleMarks_add_one (c : Circle p R) :
    circleMarks p R c + 1 = BoundaryCycles.length (suppressionNext p R).traceLoopPerm c :=
  Nat.sub_add_cancel (BoundaryCycles.length_pos (suppressionNext p R).traceLoopPerm c)

/-- Identify an interval's marked positions with its actual first-exit
positions (BHPW (2.19), l.616–620). -/
def edgePosition (a : Initial p R) :
    Fin (edgeMarks p R a + 1) ≃ Fin (intervalLength p R a) :=
  finCongr (edgeMarks_add_one p R a)

/-- Identify a circle's marked positions with its minimal-period
positions (BHPW (2.19), l.616–620). -/
def circlePosition (c : Circle p R) :
    Fin (circleMarks p R c + 1) ≃
      Fin (BoundaryCycles.length (suppressionNext p R).traceLoopPerm c) :=
  finCongr (circleMarks_add_one p R c)

/-- The constructed oriented subdivision bijection onto all retained
regular pieces, including every closed regular component
(BHPW (2.19), l.616–620). -/
def subdivision :
    (((a : Initial p R) × Fin (edgeMarks p R a + 1)) ⊕
      ((c : Circle p R) × Fin (circleMarks p R c + 1))) ≃ Piece R :=
  (Equiv.sumCongr (Equiv.sigmaCongrRight (edgePosition p R))
    ((Equiv.sigmaCongrRight (circlePosition p R)).trans
      (BoundaryCycles.subdivision (suppressionNext p R).traceLoopPerm))).trans
    (piecePartition p R)

/-- Interval transport is the actual oriented successor enumeration
(BHPW (2.19), l.616–620). -/
@[simp] theorem subdivision_interval (a : Initial p R) (i : Fin (edgeMarks p R a + 1)) :
    subdivision p R (.inl ⟨a, i⟩) = intervalPiece p R a (edgePosition p R a i) := rfl

/-- Circle transport is the actual closed regular successor enumeration
(BHPW (2.19), l.616–620). -/
@[simp] theorem subdivision_circle (c : Circle p R) (i : Fin (circleMarks p R c + 1)) :
    subdivision p R (.inr ⟨c, i⟩) =
      (BoundaryCycles.piece (suppressionNext p R).traceLoopPerm c
        (circlePosition p R c i)).val := rfl

/-- The initial interface remains the actual first regular piece
(BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
theorem subdivision_initial (a : Initial p R) :
    subdivision p R (.inl ⟨a, 0⟩) = a.val := rfl

/-- The terminal interface remains the actual terminal regular piece
(BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
theorem subdivision_terminal (a : Initial p R) :
    subdivision p R (.inl ⟨a, Fin.last (edgeMarks p R a)⟩) = (endpoints p R a).val :=
  intervalPiece_last p R a

/-- Every internal interval step follows the actual successor before
regular contraction (BHPW (2.19), l.616–620). -/
theorem subdivision_interval_succ (a : Initial p R) (i : Fin (edgeMarks p R a + 1))
    (hi : i.val < edgeMarks p R a) :
    (subdivision p R (.inl ⟨a, ⟨i.val + 1, by omega⟩⟩)).val =
      p (subdivision p R (.inl ⟨a, i⟩)).val :=
  Function.iterate_succ_apply' p i.val a.val.val

/-- Every internal circle step follows its actual oriented successor
(BHPW (2.19), l.616–620). -/
theorem subdivision_circle_succ (c : Circle p R) (i : Fin (circleMarks p R c + 1))
    (hi : i.val < circleMarks p R c) :
    (subdivision p R (.inr ⟨c, ⟨i.val + 1, by omega⟩⟩)).val =
      p (subdivision p R (.inr ⟨c, i⟩)).val := by
  exact (congrArg (fun u : (suppressionNext p R).traceLoop => u.val.val)
    (BoundaryCycles.piece_succ (suppressionNext p R).traceLoopPerm c i.val
      (by rw [← circleMarks_add_one p R c]; omega))).trans (loop_next p R _).symm

/-- The circle's final position is followed by its chosen initial
position, so transport preserves the entire oriented cycle
(BHPW (2.19), l.616–620). -/
theorem subdivision_circle_last (c : Circle p R) :
    p (subdivision p R (.inr ⟨c, Fin.last (circleMarks p R c)⟩)).val =
      (subdivision p R (.inr ⟨c, 0⟩)).val := by
  exact (loop_next p R _).trans
    (congrArg (fun u : (suppressionNext p R).traceLoop => u.val.val)
      (BoundaryCycles.piece_last (suppressionNext p R).traceLoopPerm c))

/-- Every constant boundary label is preserved throughout an interval,
in particular the actual sewn facet attachment
(BHPW l.458–487, 616–620, 728–740). -/
theorem subdivision_interval_preserves {M : Type*} (l : X → M)
    (hl : ∀ x, l (p x) = l x) (a : Initial p R) (i : Fin (edgeMarks p R a + 1)) :
    l (subdivision p R (.inl ⟨a, i⟩)).val = l a.val.val :=
  intervalPiece_preserves p R l hl a i.val (edgePosition p R a i).isLt

/-- Every constant boundary label is preserved throughout a circle,
with the actual circle attachment rather than an assumed label
(BHPW l.458–487, 616–620, 728–740). -/
theorem subdivision_circle_preserves {M : Type*} (l : X → M)
    (hl : ∀ x, l (p x) = l x) (c : Circle p R) (i : Fin (circleMarks p R c + 1)) :
    l (subdivision p R (.inr ⟨c, i⟩)).val = circleAttachment p R l hl c :=
  (circleAttachment_mk p R l hl _).symm.trans
    (congrArg (circleAttachment p R l hl)
      (BoundaryCycles.piece_class (suppressionNext p R).traceLoopPerm c (circlePosition p R c i)))

end ExoticS4.Gl2.Blanchet.RegularContinuation
