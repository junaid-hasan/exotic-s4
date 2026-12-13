module

public import ExoticS4.Lib.Gl2.Blanchet.ContractedBoundaryOccurrences
public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentTransport

/-!
# Contracted boundaries under successor conjugacy

A bijection preserving the actual original successor and selected
support induces a bijection of all contracted pieces and preserves
successor, initial and terminal occurrences (BHPW l.616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X Y : Type} [Finite X] [Finite Y]
  (p : Equiv.Perm X) (q : Equiv.Perm Y) (R : X → Prop) (S : Y → Prop)
  (f : X ≃ Y) (hf : ∀ x, f (p x) = q (f x)) (hs : ∀ x, R x ↔ S (f x))

omit [Finite X] [Finite Y] in
include hf in
/-- Original adjacency is preserved and reflected by a successor
conjugacy (BHPW l.616–627, 774). -/
theorem conjugacy_adjacency (x y : Piece R) :
    p x.val = y.val ↔ q ((f.subtypeEquiv hs) x).val = ((f.subtypeEquiv hs) y).val :=
  f.injective.eq_iff.symm.trans (congrArg (· = f y.val) (hf x.val)).to_iff

/-- The complete contracted boundary bijection induced by the actual
original successor conjugacy (BHPW l.616–627, 774). -/
def contractionEquiv : ContractedSegment p R ≃ ContractedSegment q S :=
  (contractedPieceEquiv p R).symm.trans
    ((Equiv.sumCongr
      (initialEquiv p q R S (f.subtypeEquiv hs) (conjugacy_adjacency p q R S f hf hs))
      (f.subtypeEquiv (fun x => not_congr (hs x)))).trans (contractedPieceEquiv q S))

omit [Finite X] [Finite Y] in
/-- This equivalence uses the previously constructed invariant
inclusion, retaining every original piece label (BHPW l.616–627, 774). -/
theorem contractionEquiv_eq_embedding (z : ContractedSegment p R) :
    contractionEquiv p q R S f hf hs z =
      contractionEmbedding p q R S f.toEmbedding hf hs z := by
  obtain ⟨x, rfl⟩ := (contractedPieceEquiv p R).surjective z
  simp only [contractionEquiv, contractionEmbedding, Equiv.trans_apply,
    Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  cases x <;> rfl

/-- Contraction of the original conjugacy retains every successor
(BHPW l.616–627, 774). -/
theorem contractionEquiv_next (z : ContractedSegment p R) :
    contractionEquiv p q R S f hf hs (contractedNext p R z) =
      contractedNext q S (contractionEquiv p q R S f hf hs z) := by
  simp only [contractionEquiv_eq_embedding, contractionEmbedding_next]

omit [Finite X] [Finite Y] in
/-- The original initial occurrence is transported by the same
original bijection (BHPW l.616–627, 774). -/
theorem contractionEquiv_start (z : ContractedSegment p R) :
    contractedStart q S (contractionEquiv p q R S f hf hs z) =
      f (contractedStart p R z) := by
  simp only [contractionEquiv_eq_embedding, contractionEmbedding_start, Equiv.toEmbedding_apply]

omit [Finite X] [Finite Y] in
/-- Every selected maximal interval keeps its actual transported
initial piece (BHPW l.616–627, 774). -/
theorem contractionEquiv_selection (a : Initial p R) :
    contractionEquiv p q R S f hf hs (contractedSelection p R a) =
      contractedSelection q S
        (initialEquiv p q R S (f.subtypeEquiv hs) (conjugacy_adjacency p q R S f hf hs) a) := by
  simp only [contractionEquiv, ← contractedPieceEquiv_interval, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]

end ExoticS4.Gl2.Blanchet.RegularContinuation
