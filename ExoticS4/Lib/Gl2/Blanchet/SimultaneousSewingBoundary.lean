module

public import ExoticS4.Lib.Gl2.Blanchet.PartialSewingAssociativity
public import ExoticS4.Lib.Gl2.Blanchet.BoundarySuppressionTransport

/-!
# Remaining boundaries in a simultaneous sewing marking

Remove precisely the four original occurrences of the two common interval
families. Reassociation conjugates the actual remaining successors, and
therefore preserves maximal regular intervals, their oriented endpoints
and closed regular components. All maps are constructed on the original
segments (BHPW l.597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SimultaneousSewing

variable {X Y Z E D : Type} [Finite X] [Finite Y] [Finite Z]
  [Fintype E] [Fintype D]
  (p : Equiv.Perm X) (q : Equiv.Perm Y) (r : Equiv.Perm Z)
  (i : E ↪ X) (j : E ↪ Y) (k : D ↪ Y) (l : D ↪ Z)

/-- Remaining occurrences in the first bracketing: precisely the
original segments outside both sewing families (BHPW l.597–620). -/
def LeftRemaining : (X ⊕ Y) ⊕ Z → Prop :=
  Sum.elim (Sum.elim (fun x => x ∉ Set.range i)
    (fun y => y ∉ Set.range j ∧ y ∉ Set.range k)) (fun z => z ∉ Set.range l)

/-- The same actual remaining occurrences in the second bracketing
(BHPW l.597–620). -/
def RightRemaining : X ⊕ (Y ⊕ Z) → Prop :=
  Sum.elim (fun x => x ∉ Set.range i)
    (Sum.elim (fun y => y ∉ Set.range j ∧ y ∉ Set.range k) (fun z => z ∉ Set.range l))

omit [Finite X] [Finite Y] [Finite Z] [Fintype E] [Fintype D] in
/-- The retained-support equality is proved from the original interval
selections, with no proposed remaining-segment map as input
(BHPW l.597–620). -/
theorem remaining_assoc (x : (X ⊕ Y) ⊕ Z) :
    LeftRemaining i j k l x ↔ RightRemaining i j k l (Equiv.sumAssoc X Y Z x) := by
  rcases x with ((x | y) | z) <;> rfl

/-- The actual first-return successor after suppressing all sewing
symbols in the first bracketing (BHPW l.597–620). -/
abbrev leftNext := BoundarySuppression.next
  (PartialSewing.leftAssociatedNext p q r i j k l) (LeftRemaining i j k l)

/-- The actual first-return successor in the second bracketing
(BHPW l.597–620). -/
abbrev rightNext := BoundarySuppression.next
  (PartialSewing.rightAssociatedNext p q r i j k l) (RightRemaining i j k l)

/-- Retain the same original unsewn occurrences under reassociation
(BHPW l.597–620). -/
def remainingEquiv :
    {x // LeftRemaining i j k l x} ≃ {y // RightRemaining i j k l y} :=
  BoundarySuppression.retainedEquiv _ _ (Equiv.sumAssoc X Y Z) (remaining_assoc i j k l)

/-- The two actual remaining successors agree after reassociation;
finite continuation through sewing symbols is computed, not assumed
(BHPW l.597–620). -/
theorem remaining_next (hd : Disjoint (Set.range j) (Set.range k))
    (x : {x // LeftRemaining i j k l x}) :
    remainingEquiv i j k l (leftNext p q r i j k l x) =
      rightNext p q r i j k l (remainingEquiv i j k l x) :=
  BoundarySuppression.next_transport _ _ _ _ (Equiv.sumAssoc X Y Z)
    (PartialSewing.next_assoc p q r i j k l hd) (remaining_assoc i j k l) x

/-- The actual cut-boundary cycles meeting unsewn pieces correspond
after removal of the sewing symbols (BHPW l.597–620). -/
def remainingCircleEquiv (hd : Disjoint (Set.range j) (Set.range k)) :
    BoundaryCycles (leftNext p q r i j k l) ≃ BoundaryCycles (rightNext p q r i j k l) :=
  BoundaryCycles.congr _ _ (remainingEquiv i j k l) (remaining_next p q r i j k l hd)

variable (RX : X → Prop) (RY : Y → Prop) (RZ : Z → Prop)

/-- Regularity of an actual remaining original segment in the first
bracketing (BHPW Figure 1, l.478–487, 597–620). -/
def LeftRegular (x : {x // LeftRemaining i j k l x}) : Prop :=
  Sum.elim (Sum.elim RX RY) RZ x.val

/-- Regularity in the second bracketing is defined on the same
original three boundaries (BHPW l.478–487, 597–620). -/
def RightRegular (x : {x // RightRemaining i j k l x}) : Prop :=
  Sum.elim RX (Sum.elim RY RZ) x.val

omit [Finite X] [Finite Y] [Finite Z] [Fintype E] [Fintype D] in
/-- Reassociation preserves each regular occurrence and every binding
occurrence separately (BHPW l.478–487, 597–620). -/
theorem remaining_regular (x : {x // LeftRemaining i j k l x}) :
    LeftRegular i j k l RX RY RZ x ↔
      RightRegular i j k l RX RY RZ (remainingEquiv i j k l x) := by
  rcases x with ⟨((x | y) | z), hx⟩ <;> rfl

/-- The constructed bijection on regular remaining pieces
(BHPW l.597–620). -/
def regularPieceEquiv : RegularContinuation.Piece (LeftRegular i j k l RX RY RZ) ≃
    RegularContinuation.Piece (RightRegular i j k l RX RY RZ) :=
  (remainingEquiv i j k l).subtypeEquiv (remaining_regular i j k l RX RY RZ)

/-- Oriented regular adjacency is preserved and reflected by the actual
piece map (BHPW l.597–620). -/
theorem regular_adjacency (hd : Disjoint (Set.range j) (Set.range k))
    (x y : RegularContinuation.Piece (LeftRegular i j k l RX RY RZ)) :
    leftNext p q r i j k l x.val = y.val ↔
      rightNext p q r i j k l (regularPieceEquiv i j k l RX RY RZ x).val =
        (regularPieceEquiv i j k l RX RY RZ y).val := by
  rw [← (remainingEquiv i j k l).injective.eq_iff,
    remaining_next p q r i j k l hd]
  rfl

/-- The maximal regular intervals correspond by their actual initial
interfaces (BHPW l.597–620). -/
def initialEquiv (hd : Disjoint (Set.range j) (Set.range k)) :
    RegularContinuation.Initial (leftNext p q r i j k l) (LeftRegular i j k l RX RY RZ) ≃
      RegularContinuation.Initial (rightNext p q r i j k l) (RightRegular i j k l RX RY RZ) :=
  RegularContinuation.initialEquiv _ _ _ _ (regularPieceEquiv i j k l RX RY RZ)
    (regular_adjacency p q r i j k l RX RY RZ hd)

/-- Their actual terminal interfaces correspond as well
(BHPW l.597–620). -/
def terminalEquiv (hd : Disjoint (Set.range j) (Set.range k)) :
    RegularContinuation.Terminal (leftNext p q r i j k l) (LeftRegular i j k l RX RY RZ) ≃
      RegularContinuation.Terminal (rightNext p q r i j k l) (RightRegular i j k l RX RY RZ) :=
  RegularContinuation.terminalEquiv _ _ _ _ (regularPieceEquiv i j k l RX RY RZ)
    (regular_adjacency p q r i j k l RX RY RZ hd)

/-- The constructed maximal-interval maps retain the actual oriented
endpoint permutation (BHPW l.597–620). -/
theorem endpoints_assoc (hd : Disjoint (Set.range j) (Set.range k))
    (x : RegularContinuation.Initial (leftNext p q r i j k l) (LeftRegular i j k l RX RY RZ)) :
    terminalEquiv p q r i j k l RX RY RZ hd
      (RegularContinuation.endpoints _ _ x) =
        RegularContinuation.endpoints _ _ (initialEquiv p q r i j k l RX RY RZ hd x) :=
  RegularContinuation.endpoints_transport _ _ _ _ (regularPieceEquiv i j k l RX RY RZ)
    (regular_adjacency p q r i j k l RX RY RZ hd) x

/-- Every actual closed regular component is retained, including those
with no trivalent vertex or retained binding side (BHPW l.430–432, 597–620). -/
def regularCircleEquiv (hd : Disjoint (Set.range j) (Set.range k)) :
    RegularContinuation.Circle (leftNext p q r i j k l) (LeftRegular i j k l RX RY RZ) ≃
      RegularContinuation.Circle (rightNext p q r i j k l) (RightRegular i j k l RX RY RZ) :=
  RegularContinuation.componentCircleEquiv _ _ _ _ (regularPieceEquiv i j k l RX RY RZ)
    (regular_adjacency p q r i j k l RX RY RZ hd)

end ExoticS4.Gl2.Blanchet.SimultaneousSewing
