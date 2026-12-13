module

public import ExoticS4.Lib.Gl2.Blanchet.SimultaneousSewingBoundary
public import ExoticS4.Lib.Gl2.Blanchet.BoundarySuppressionExiting

/-!
# Suppression of jointly separated sewing intervals

In one original marking, each selected closed interval has a successor
outside both sewing families. Thus every sewn symbol exits to an unsewn
piece, and suppressing the sewn symbols loses no cut-boundary circle
(BHPW (2.18)–(2.19), l.597–620; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SimultaneousSewing

variable {X Y Z E D : Type} [Fintype E] [Fintype D]
  (p : Equiv.Perm X) (q : Equiv.Perm Y) (r : Equiv.Perm Z)
  (i : E ↪ X) (j : E ↪ Y) (k : D ↪ Y) (l : D ↪ Z)

/-- The first common interval exits its first occurrence on the
original middle boundary (BHPW l.597–620). -/
theorem leftNext_first_left (e : E) :
    PartialSewing.leftAssociatedNext p q r i j k l (.inl (.inl (i e))) =
      .inl (.inr (q (j e))) := by
  simp only [PartialSewing.leftAssociatedNext, PartialSewing.next,
    Equiv.trans_apply, PartialSewing.exchange_unselected_left _ _ _
      (show (Sum.inl (i e) : X ⊕ Y) ∉ Set.range (k.trans Function.Embedding.inr) from
        fun ⟨d, hd⟩ => Sum.inr_ne_inl hd),
    Equiv.sumCongr_apply, Sum.map_inl, PartialSewing.exchange_left, Sum.map_inr]

/-- The other occurrence of the first interval exits on its original
first input (BHPW l.597–620). -/
theorem leftNext_first_middle (hd : Disjoint (Set.range j) (Set.range k)) (e : E) :
    PartialSewing.leftAssociatedNext p q r i j k l (.inl (.inr (j e))) =
      .inl (.inl (p (i e))) := by
  simp only [PartialSewing.leftAssociatedNext, PartialSewing.next,
    Equiv.trans_apply, PartialSewing.exchange_unselected_left _ _ _
      (show (Sum.inr (j e) : X ⊕ Y) ∉ Set.range (k.trans Function.Embedding.inr) from
        fun ⟨d, he⟩ => Set.disjoint_left.mp hd ⟨e, rfl⟩ ⟨d, Sum.inr.inj he⟩),
    Equiv.sumCongr_apply, Sum.map_inl, PartialSewing.exchange_right]

/-- The second selected interval exits from the original middle input
onto the third input (BHPW l.597–620). -/
theorem leftNext_second_middle (d : D) :
    PartialSewing.leftAssociatedNext p q r i j k l (.inl (.inr (k d))) =
      .inr (r (l d)) := by
  simpa only [PartialSewing.leftAssociatedNext, PartialSewing.next,
    Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Function.Embedding.trans_apply, Function.Embedding.inr_apply] using
    congrArg (fun a => (Equiv.sumCongr (PartialSewing.next p q i j) r) a)
      (PartialSewing.exchange_left (k.trans Function.Embedding.inr) l d)

/-- The other occurrence of the second interval exits on the original
middle input, outside the first family (BHPW l.597–620). -/
theorem leftNext_second_right (hd : Disjoint (Set.range j) (Set.range k)) (d : D) :
    PartialSewing.leftAssociatedNext p q r i j k l (.inr (l d)) =
      .inl (.inr (q (k d))) := by
  simp only [PartialSewing.leftAssociatedNext, PartialSewing.next,
    Equiv.trans_apply, PartialSewing.exchange_right,
    Function.Embedding.trans_apply, Function.Embedding.inr_apply,
    Equiv.sumCongr_apply, Sum.map_inl, PartialSewing.exchange_unselected_right i j (k d)
      (fun ⟨e, he⟩ => Set.disjoint_left.mp hd ⟨e, he⟩ ⟨d, rfl⟩), Sum.map_inr]

/-- Joint separation in the original boundaries makes every sewing
symbol exit in one step to an actual retained piece. No assertion about
suppressed cycles is supplied as a hypothesis (BHPW l.597–620). -/
theorem leftNext_exits (hd : Disjoint (Set.range j) (Set.range k))
    (hX : ∀ e, p (i e) ∉ Set.range i)
    (hY : ∀ y, y ∈ Set.range j ∨ y ∈ Set.range k →
      q y ∉ Set.range j ∧ q y ∉ Set.range k)
    (hZ : ∀ d, r (l d) ∉ Set.range l)
    (a : (X ⊕ Y) ⊕ Z) (ha : ¬ LeftRemaining i j k l a) :
    LeftRemaining i j k l (PartialSewing.leftAssociatedNext p q r i j k l a) := by
  rcases a with ((x | y) | z)
  · obtain ⟨e, rfl⟩ := Classical.not_not.mp ha
    simpa only [leftNext_first_left, LeftRemaining, Sum.elim_inl, Sum.elim_inr] using
      hY (j e) (Or.inl ⟨e, rfl⟩)
  · rcases (not_and_or.mp ha).imp Classical.not_not.mp Classical.not_not.mp with
      ⟨e, rfl⟩ | ⟨d, rfl⟩
    · simpa only [leftNext_first_middle p q r i j k l hd, LeftRemaining,
        Sum.elim_inl] using hX e
    · simpa only [leftNext_second_middle, LeftRemaining, Sum.elim_inr] using hZ d
  · obtain ⟨d, rfl⟩ := Classical.not_not.mp ha
    simpa only [leftNext_second_right p q r i j k l hd, LeftRemaining,
      Sum.elim_inl, Sum.elim_inr] using hY (k d) (Or.inr ⟨d, rfl⟩)

/-- The other bracketing has the same exit property, by the proved
original-segment conjugacy (BHPW l.597–620). -/
theorem rightNext_exits (hd : Disjoint (Set.range j) (Set.range k))
    (hX : ∀ e, p (i e) ∉ Set.range i)
    (hY : ∀ y, y ∈ Set.range j ∨ y ∈ Set.range k →
      q y ∉ Set.range j ∧ q y ∉ Set.range k)
    (hZ : ∀ d, r (l d) ∉ Set.range l)
    (a : X ⊕ (Y ⊕ Z)) (ha : ¬ RightRemaining i j k l a) :
    RightRemaining i j k l (PartialSewing.rightAssociatedNext p q r i j k l a) := by
  obtain ⟨x, rfl⟩ := (Equiv.sumAssoc X Y Z).surjective a
  simpa only [PartialSewing.next_assoc p q r i j k l hd] using
    (remaining_assoc i j k l (PartialSewing.leftAssociatedNext p q r i j k l x)).mp
      (leftNext_exits p q r i j k l hd hX hY hZ x
        (fun hx => ha ((remaining_assoc i j k l x).mp hx)))

variable [Finite X] [Finite Y] [Finite Z]
  (hd : Disjoint (Set.range j) (Set.range k))
  (hX : ∀ e, p (i e) ∉ Set.range i)
  (hY : ∀ y, y ∈ Set.range j ∨ y ∈ Set.range k →
    q y ∉ Set.range j ∧ q y ∉ Set.range k)
  (hZ : ∀ d, r (l d) ∉ Set.range l)

/-- All actual cut-boundary circles in the first bracketing survive
suppression of the two jointly separated interval families
(BHPW l.597–620). -/
def leftSuppressionEquiv :
    BoundaryCycles (PartialSewing.leftAssociatedNext p q r i j k l) ≃
      BoundaryCycles (leftNext p q r i j k l) :=
  BoundarySuppression.circleEquivOfExiting _ _
    (leftNext_exits p q r i j k l hd hX hY hZ)

/-- The same holds for all actual cut-boundary circles in the second
bracketing (BHPW l.597–620). -/
def rightSuppressionEquiv :
    BoundaryCycles (PartialSewing.rightAssociatedNext p q r i j k l) ≃
      BoundaryCycles (rightNext p q r i j k l) :=
  BoundarySuppression.circleEquivOfExiting _ _
    (rightNext_exits p q r i j k l hd hX hY hZ)

/-- Retaining the same original segment commutes with reassociation
and with suppression of both interval families (BHPW l.597–620). -/
theorem suppression_assoc
    (c : BoundaryCycles (PartialSewing.leftAssociatedNext p q r i j k l)) :
    remainingCircleEquiv p q r i j k l hd (leftSuppressionEquiv p q r i j k l hd hX hY hZ c) =
      rightSuppressionEquiv p q r i j k l hd hX hY hZ
        (PartialSewing.assocCircleEquiv p q r i j k l hd c) := by
  obtain ⟨a, rfl⟩ := BoundarySuppression.exists_retained_representative
    (PartialSewing.leftAssociatedNext p q r i j k l) (LeftRemaining i j k l)
    (leftNext_exits p q r i j k l hd hX hY hZ) c
  change remainingCircleEquiv p q r i j k l hd
    (BoundarySuppression.circleEquivOfExiting _ _
      (leftNext_exits p q r i j k l hd hX hY hZ) ⟦a.val⟧) =
    BoundarySuppression.circleEquivOfExiting _ _
      (rightNext_exits p q r i j k l hd hX hY hZ) ⟦(remainingEquiv i j k l a).val⟧
  simp only [BoundarySuppression.circleEquivOfExiting_mk]; rfl

/-- Expanding a retained circle also commutes with reassociation.
Thus the actual original cut-boundary attachment can be transported in
either order (BHPW l.597–620). -/
theorem suppression_assoc_symm (c : BoundaryCycles (leftNext p q r i j k l)) :
    PartialSewing.assocCircleEquiv p q r i j k l hd
      ((leftSuppressionEquiv p q r i j k l hd hX hY hZ).symm c) =
        (rightSuppressionEquiv p q r i j k l hd hX hY hZ).symm
          (remainingCircleEquiv p q r i j k l hd c) :=
  (Equiv.eq_symm_apply _).mpr
    ((suppression_assoc p q r i j k l hd hX hY hZ
      ((leftSuppressionEquiv p q r i j k l hd hX hY hZ).symm c)).symm.trans
        (congrArg (remainingCircleEquiv p q r i j k l hd)
          ((leftSuppressionEquiv p q r i j k l hd hX hY hZ).apply_symm_apply c)))

end ExoticS4.Gl2.Blanchet.SimultaneousSewing
