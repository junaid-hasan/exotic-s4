module

public import ExoticS4.Lib.Gl2.Blanchet.ContractedBoundaryPieces

/-!
# Contracting an invariant part of a boundary permutation

An injective inclusion preserving the original successor and the
selected support preserves the contracted successor. This compares
original circle components with the complete boundary permutation
(BHPW l.430–432, 616–620, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X Y : Type} [Finite X] [Finite Y]
  (p : Equiv.Perm X) (q : Equiv.Perm Y) (R : X → Prop) (S : Y → Prop)
  (f : X ↪ Y) (hf : ∀ x, f (p x) = q (f x)) (hs : ∀ x, R x ↔ S (f x))

omit [Finite X] [Finite Y] in
include hf in
/-- The original predecessor is retained by an invariant inclusion
(BHPW l.616–620, 774). -/
theorem embedding_prev (x : X) : q.symm (f x) = f (p.symm x) :=
  (Equiv.symm_apply_eq _).mpr ((congrArg f (p.apply_symm_apply x)).symm.trans
    (hf (p.symm x)))

/-- Initial pieces of maximal intervals retain their actual
nonselected predecessors (BHPW l.616–620, 774). -/
def embeddedInitial : Initial p R ↪ Initial q S where
  toFun a := ⟨⟨f a.val.val, (hs _).mp a.val.property⟩,
    (embedding_prev p q f hf a.val.val).symm ▸
      (fun h => a.property ((hs _).mpr h))⟩
  inj' _ _ he := Subtype.ext (Subtype.ext (f.injective
    (congrArg (fun a => a.val.val) he)))

/-- Terminal pieces retain their actual nonselected successors
(BHPW l.616–620, 774). -/
def embeddedTerminal : Terminal p R ↪ Terminal q S where
  toFun a := ⟨⟨f a.val.val, (hs _).mp a.val.property⟩,
    (hf a.val.val) ▸ (fun h => a.property ((hs _).mpr h))⟩
  inj' _ _ he := Subtype.ext (Subtype.ext (f.injective
    (congrArg (fun a => a.val.val) he)))

omit [Finite X] [Finite Y] in
include hf in
/-- Every selected path remains an actual selected path in the full
boundary (BHPW l.616–620, 774). -/
theorem embedded_path {x y : Piece R} (hp : Path p R x y) :
    Path q S ⟨f x.val, (hs _).mp x.property⟩ ⟨f y.val, (hs _).mp y.property⟩ :=
  hp.lift (fun x => (⟨f x.val, (hs _).mp x.property⟩ : Piece S))
    (fun x _y hxy => (hf x.val).symm.trans (congrArg f hxy))

/-- Continuing to the actual terminal piece commutes with the invariant
inclusion (BHPW l.616–620, 774). -/
theorem embeddedInitial_endpoints (a : Initial p R) :
    endpoints q S (embeddedInitial p q R S f hf hs a) =
      embeddedTerminal p q R S f hf hs (endpoints p R a) :=
  terminal_path_unique q S _ _ (embedded_path p q R S f hf hs (endpoints_path p R a))

/-- Every unselected original piece is retained by the inclusion
(BHPW l.616–620, 774). -/
def embeddedInterface : {x : X // ¬ R x} ↪ {y : Y // ¬ S y} where
  toFun x := ⟨f x.val, fun h => x.property ((hs _).mpr h)⟩
  inj' _ _ he := Subtype.ext (f.injective (congrArg Subtype.val he))

/-- Selected interval labels and unselected original labels both
retain their actual inclusions (BHPW l.616–620, 774). -/
def embeddedPiece : Initial p R ⊕ {x : X // ¬ R x} ↪
    Initial q S ⊕ {y : Y // ¬ S y} :=
  Function.Embedding.sumMap (embeddedInitial p q R S f hf hs) (embeddedInterface R S f hs)

omit [Finite X] [Finite Y] in
/-- The first original occurrence is unchanged by contraction in the
invariant part (BHPW l.616–620, 774). -/
@[simp] theorem embeddedPiece_start (z : Initial p R ⊕ {x : X // ¬ R x}) :
    contractedPieceStart q S (embeddedPiece p q R S f hf hs z) =
      f (contractedPieceStart p R z) := by
  cases z <;> rfl

/-- The last original occurrence is unchanged as well; this uses the
actual maximal-interval continuation (BHPW l.616–620, 774). -/
@[simp] theorem embeddedPiece_end (z : Initial p R ⊕ {x : X // ¬ R x}) :
    contractedPieceEnd q S (embeddedPiece p q R S f hf hs z) =
      f (contractedPieceEnd p R z) := by
  cases z with
  | inl a => exact congrArg (fun t => t.val.val) (embeddedInitial_endpoints p q R S f hf hs a)
  | inr x => rfl

/-- The complete inclusion after contraction retains each selected
interval and each unselected original piece (BHPW l.616–620, 774). -/
def contractionEmbedding : ContractedSegment p R ↪ ContractedSegment q S :=
  (contractedPieceEquiv p R).symm.toEmbedding.trans
    ((embeddedPiece p q R S f hf hs).trans (contractedPieceEquiv q S).toEmbedding)

omit [Finite X] [Finite Y] in
/-- Inclusion retains the actual selected maximal interval label
(BHPW l.616–620, 774). -/
@[simp] theorem contractionEmbedding_selection (a : Initial p R) :
    contractionEmbedding p q R S f hf hs (contractedSelection p R a) =
      contractedSelection q S (embeddedInitial p q R S f hf hs a) := by
  change contractedPieceEquiv q S (embeddedPiece p q R S f hf hs
    ((contractedPieceEquiv p R).symm (contractedPieceEquiv p R (.inl a)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Finite X] [Finite Y] in
/-- Inclusion retains the original unselected interface label
(BHPW l.616–620, 774). -/
@[simp] theorem contractionEmbedding_interface (x : {x : X // ¬ R x}) :
    contractionEmbedding p q R S f hf hs (contractedInterface p R x) =
      contractedInterface q S (embeddedInterface R S f hs x) := by
  change contractedPieceEquiv q S (embeddedPiece p q R S f hf hs
    ((contractedPieceEquiv p R).symm (contractedPieceEquiv p R (.inr x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The entire invariant contracted boundary commutes with the full
contracted successor (BHPW l.430–432, 616–620, 774). -/
theorem contractionEmbedding_next (z : ContractedSegment p R) :
    contractedNext q S (contractionEmbedding p q R S f hf hs z) =
      contractionEmbedding p q R S f hf hs (contractedNext p R z) := by
  let x := (contractedPieceEquiv p R).symm z
  let y := (contractedPieceEquiv p R).symm (contractedNext p R z)
  have hxy : p (contractedPieceEnd p R x) = contractedPieceStart p R y :=
    (contractedPieceEquiv_adjacent p R x y).mp (by simp only [x, y, Equiv.apply_symm_apply])
  change contractedNext q S (contractedPieceEquiv q S (embeddedPiece p q R S f hf hs x)) =
    contractedPieceEquiv q S (embeddedPiece p q R S f hf hs y)
  apply (contractedPieceEquiv_adjacent q S _ _).mpr
  rw [embeddedPiece_end, embeddedPiece_start, ← hf, hxy]

end ExoticS4.Gl2.Blanchet.RegularContinuation
