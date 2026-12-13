module

public import ExoticS4.Lib.Gl2.Blanchet.BlueFacetAttachments

/-!
# Regular-edge permutations of cut-boundary circles

A boundary circle alternating regular edges and binding sides can be
traversed two segments at a time. Its cycles are exactly the cycles of
the resulting permutation of regular edges. This identifies actual
cut-boundary circles, including their facet attachments, for the genus
calculation with binding intervals (BHPW Figure 1, l.458–487,
(2.18), l.597–613; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace BoundaryCycles

/-- A function constant under one boundary step descends to the boundary
circles (BHPW l.458–487). -/
def lift {A X : Type} [Finite A] (p : Equiv.Perm A) (f : A → X)
    (h : ∀ a, f (p a) = f a) : BoundaryCycles p → X :=
  Quotient.lift f (by
    intro a b hab
    obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
    clear hab
    symm
    induction n with
    | zero => rfl
    | succ n ih =>
      simpa only [pow_succ', Equiv.Perm.mul_apply] using (h ((p ^ n) a)).trans ih)

end BoundaryCycles

namespace FacetCorners

variable {W : BicoloredWeb} {I : BindingIntervals W} {red : Bool}
  (C : FacetCorners W I red)

/-- Alternation gives a binding side after every edge (BHPW l.458–487). -/
theorem exists_sideAfter (e : {e : W.Edge // W.redEdge e = red}) :
    ∃ s : I.Interval × FacetSide red, C.next (.inr e) = .inl s := by
  have h := C.next_alternates (.inr e)
  cases hn : C.next (.inr e) with
  | inl s => exact ⟨s, rfl⟩
  | inr _ => simp [hn] at h

/-- Alternation gives a binding side before every edge (BHPW l.458–487). -/
theorem exists_sideBefore (e : {e : W.Edge // W.redEdge e = red}) :
    ∃ s : I.Interval × FacetSide red, C.next.symm (.inr e) = .inl s := by
  have h := C.next_alternates (C.next.symm (.inr e))
  simp only [Equiv.apply_symm_apply, Sum.isLeft_inr] at h
  cases hn : C.next.symm (.inr e) with
  | inl s => exact ⟨s, rfl⟩
  | inr _ => simp [hn] at h

/-- The binding side following a regular edge (BHPW Figure 1, l.478–487). -/
def sideAfter (e : {e : W.Edge // W.redEdge e = red}) : I.Interval × FacetSide red :=
  (exists_sideAfter C e).choose

/-- The binding side preceding a regular edge (BHPW Figure 1, l.478–487). -/
def sideBefore (e : {e : W.Edge // W.redEdge e = red}) : I.Interval × FacetSide red :=
  (exists_sideBefore C e).choose

/-- The chosen binding side is the actual next boundary segment
(BHPW Figure 1, l.478–487). -/
theorem next_sideAfter (e : {e : W.Edge // W.redEdge e = red}) :
    C.next (.inr e) = .inl (C.sideAfter e) := (exists_sideAfter C e).choose_spec

/-- The chosen preceding binding side leads to the given regular edge
(BHPW Figure 1, l.478–487). -/
theorem next_sideBefore (e : {e : W.Edge // W.redEdge e = red}) :
    C.next (.inl (C.sideBefore e)) = .inr e :=
  (congrArg C.next (exists_sideBefore C e).choose_spec).symm.trans
    (C.next.apply_symm_apply _)

/-- Regular edges correspond bijectively to their preceding binding
sides. No side or edge is omitted (BHPW Figure 1, l.478–487). -/
def edgeAfterEquiv : (I.Interval × FacetSide red) ≃ {e : W.Edge // W.redEdge e = red} where
  toFun := C.edgeAfter
  invFun := C.sideBefore
  left_inv s := Sum.inl_injective
    (C.next.injective ((C.next_sideBefore (C.edgeAfter s)).trans (C.next_edgeAfter s).symm))
  right_inv e := Sum.inr_injective
    ((C.next_edgeAfter (C.sideBefore e)).symm.trans (C.next_sideBefore e))

/-- Regular edges also correspond bijectively to their following
binding sides (BHPW Figure 1, l.478–487). -/
def edgeBeforeEquiv : (I.Interval × FacetSide red) ≃ {e : W.Edge // W.redEdge e = red} where
  toFun := C.edgeBefore
  invFun := C.sideAfter
  left_inv s := Sum.inl_injective
    ((C.next_sideAfter (C.edgeBefore s)).symm.trans (C.next_edgeBefore s))
  right_inv e := Sum.inr_injective
    (C.next.injective ((C.next_edgeBefore (C.sideAfter e)).trans (C.next_sideAfter e).symm))

/-- Traverse a regular edge, its following binding side, and arrive at
the next regular edge of the same cut-boundary circle
(BHPW Figure 1, l.478–487). -/
def regularNext : Equiv.Perm {e : W.Edge // W.redEdge e = red} :=
  C.edgeBeforeEquiv.symm.trans C.edgeAfterEquiv

/-- One regular-edge step is exactly two original boundary steps
(BHPW l.458–487). -/
theorem next_next_regular (e : {e : W.Edge // W.redEdge e = red}) :
    C.next (C.next (.inr e)) = .inr (C.regularNext e) := by
  rw [C.next_sideAfter, C.next_edgeAfter]
  rfl

/-- Project a binding side to its next regular edge (BHPW l.458–487). -/
def regularProjection : I.Segment red → {e : W.Edge // W.redEdge e = red} :=
  Sum.elim C.edgeAfter id

/-- Projection of one boundary step preserves the regular-edge cycle
(BHPW l.458–487). -/
theorem projection_next (a : I.Segment red) :
    (⟦regularProjection C (C.next a)⟧ : BoundaryCycles C.regularNext) =
      ⟦regularProjection C a⟧ := by
  cases a with
  | inl s => rw [C.next_edgeAfter]; rfl
  | inr e =>
    rw [C.next_sideAfter]
    exact Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (f := C.regularNext) (x := e))

/-- Compress alternating segments to regular edges on the actual
boundary circles (BHPW l.458–487; F l.1213–1219). -/
def circleToRegular : C.Circle → BoundaryCycles C.regularNext :=
  BoundaryCycles.lift C.next (fun a => ⟦regularProjection C a⟧) (projection_next C)

/-- A regular-edge cycle gives its original alternating boundary
circle (BHPW l.458–487; F l.1213–1219). -/
def regularToCircle : BoundaryCycles C.regularNext → C.Circle :=
  BoundaryCycles.lift C.regularNext (fun e => ⟦Sum.inr e⟧) (fun e => by
    rw [← C.next_next_regular]
    exact (C.circle_next (C.next (.inr e))).trans (C.circle_next (.inr e)))

/-- Alternating cut-boundary circles are exactly the cycles of the
regular-edge permutation. This includes loops and multiple edges, with
no assumption on the genera or the attached facet components
(BHPW Figure 1, l.458–487; F l.1213–1219). -/
def circleEquivRegular : C.Circle ≃ BoundaryCycles C.regularNext where
  toFun := C.circleToRegular
  invFun := C.regularToCircle
  left_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | h a =>
      cases a with
      | inl s =>
        exact (congrArg (Quotient.mk _) (C.next_edgeAfter s)).symm.trans
          (C.circle_next (.inl s))
      | inr e => rfl
  right_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | h e => rfl

end FacetCorners

end ExoticS4.Gl2.Blanchet
