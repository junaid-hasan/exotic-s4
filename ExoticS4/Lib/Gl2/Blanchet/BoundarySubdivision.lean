module

public import ExoticS4.Lib.Gl2.Blanchet.CornerCycles

/-!
# Suppressing alternating boundary subdivisions

An alternating finite boundary permutation has exactly the same boundary
circles as its two-step permutation on the marked segments. The comparison
is an explicit equivalence of cycles and retains every invariant attachment.
This removes subdivision symbols without choosing cyclic representatives
(BHPW Figure 1, l.458–487, 597–627; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BoundarySubdivision

variable {A : Type} [Finite A] (p : Equiv.Perm A) (marked : A → Bool)
  (h : ∀ a, marked (p a) = !marked a)

/-- Two boundary steps give the boundary permutation on the marked
segments (BHPW Figure 1, l.458–487, 597–627). -/
def next : Equiv.Perm {a // marked a = true} :=
  (p * p).subtypePerm (fun a => by simp only [Equiv.Perm.mul_apply, h, Bool.not_not])

/-- Project a subdivision to the following marked segment
(BHPW l.458–487, 597–627). -/
def projection (a : A) : {a // marked a = true} :=
  if ha : marked a = true then ⟨a, ha⟩
  else ⟨p a, by cases hm : marked a <;> simp_all⟩

omit [Finite A] in
/-- Projecting one boundary step does not change the marked boundary
circle (BHPW l.458–487, 597–627). -/
theorem projection_next (a : A) :
    (⟦projection p marked h (p a)⟧ : BoundaryCycles (next p marked h)) =
      ⟦projection p marked h a⟧ := by
  cases ha : marked a
  all_goals simp only [projection, h, ha, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceDIte]
  exact Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left
    (f := next p marked h) (x := ⟨a, ha⟩))

/-- Collapse alternating subdivision segments on the actual boundary
circles (BHPW l.458–487, 597–627). -/
def toMarked : BoundaryCycles p → BoundaryCycles (next p marked h) :=
  BoundaryCycles.lift p (fun a => ⟦projection p marked h a⟧) (projection_next p marked h)

/-- Insert marked segments into the original subdivided circles
(BHPW l.458–487, 597–627). -/
def fromMarked : BoundaryCycles (next p marked h) → BoundaryCycles p :=
  BoundaryCycles.lift (next p marked h) (fun a => ⟦a.val⟧) (fun a =>
    (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (f := p) (x := p a.val))).trans
      (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (f := p) (x := a.val))))

/-- Suppressing alternating subdivisions gives an explicit equivalence
of boundary circles, without choosing a cyclic normal form
(BHPW l.458–487, 597–627; F l.1213–1219). -/
def circleEquiv : BoundaryCycles p ≃ BoundaryCycles (next p marked h) where
  toFun := toMarked p marked h
  invFun := fromMarked p marked h
  left_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | h a =>
      change (⟦(projection p marked h a).val⟧ : BoundaryCycles p) = ⟦a⟧
      by_cases ha : marked a = true
      all_goals simp only [projection, ha, Bool.false_eq_true, ↓reduceDIte]
      exact Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (x := a))
  right_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | h a =>
      change (⟦projection p marked h a.val⟧ : BoundaryCycles (next p marked h)) = ⟦a⟧
      simp only [projection, a.property, ↓reduceDIte]

/-- An invariant attachment on the marked boundary circles
(BHPW l.458–487, 597–627, 728–740). -/
def attachment {M : Type} (l : A → M) (hl : ∀ a, l (p a) = l a) :
    BoundaryCycles (next p marked h) → M :=
  BoundaryCycles.lift (next p marked h) (fun a => l a.val)
    (fun a => (hl (p a.val)).trans (hl a.val))

/-- Suppression retains the actual attachment of every boundary circle
(BHPW l.458–487, 597–627, 728–740). -/
theorem attachment_circleEquiv {M : Type} (l : A → M) (hl : ∀ a, l (p a) = l a)
    (c : BoundaryCycles p) :
    attachment p marked h l hl (circleEquiv p marked h c) = BoundaryCycles.lift p l hl c := by
  induction c using Quotient.inductionOn with
  | h a =>
    change l (projection p marked h a).val = l a
    unfold projection
    split_ifs <;> simp only [hl]

end ExoticS4.Gl2.Blanchet.BoundarySubdivision
