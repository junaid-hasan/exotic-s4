module

public import ExoticS4.Lib.Gl2.Blanchet.BoundarySuppressionExiting

/-!
# Successive suppression in the original boundary

Two successive first-return operations retain exactly the original
intersection of their supports. This compares their actual successors
without an intermediate marking hypothesis (BHPW l.597–620;
F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BoundarySuppression

variable {X : Type} (R S : X → Prop)

/-- The same retained occurrence, with two equivalent subtype indices
(BHPW l.597–620). -/
def intersectionEquiv : {x // R x ∧ S x} ≃ {x : {x // R x} // S x.val} where
  toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Partition the boundary remaining after the first suppression by
the second original retained support (BHPW l.597–620). -/
def intermediatePartition :
    {x // R x ∧ S x} ⊕ {x // R x ∧ ¬ S x} ≃ {x // R x} :=
  (Equiv.sumCongr (intersectionEquiv R S) (intersectionEquiv R (fun x => ¬ S x))).trans
    (partition (fun x : {x // R x} => S x.val))

/-- Split the original boundary into the final retained pieces, the
pieces suppressed second, and the pieces suppressed first
(BHPW l.597–620). -/
def successivePartition :
    ({x // R x ∧ S x} ⊕ {x // R x ∧ ¬ S x}) ⊕ {x // ¬ R x} ≃ X :=
  (Equiv.sumCongr (intermediatePartition R S) (Equiv.refl _)).trans (partition R)

open Classical in
/-- The two discarded families are exactly the complement of the
final original retained support (BHPW l.597–620). -/
def discardedEquiv :
    {x // R x ∧ ¬ S x} ⊕ {x // ¬ R x} ≃ {x // ¬ (R x ∧ S x)} where
  toFun
    | .inl x => ⟨x.val, fun hx => x.property.2 hx.2⟩
    | .inr x => ⟨x.val, fun hx => x.property hx.1⟩
  invFun x := if hx : R x.val then
    .inl ⟨x.val, hx, fun hs => x.property ⟨hx, hs⟩⟩ else .inr ⟨x.val, hx⟩
  left_inv x := by
    cases x with
    | inl x => simp only [dite_eq_left x.property.1]
    | inr x => simp only [dite_eq_right x.property]
  right_inv x := by
    dsimp only
    split_ifs <;> rfl

variable (p : Equiv.Perm X)

/-- The original successor expressed in the three actual support classes
(BHPW l.597–620). -/
abbrev successivePermutation := (successivePartition R S).symm.permCongr p

/-- The first split is precisely the original first suppression,
with its retained occurrences partitioned further (BHPW l.597–620). -/
theorem successive_split (x :
    ({x // R x ∧ S x} ⊕ {x // R x ∧ ¬ S x}) ⊕ {x // ¬ R x}) :
    (Equiv.sumCongr (intermediatePartition R S) (Equiv.refl _))
      (successivePermutation R S p x) =
        splitNext p R ((Equiv.sumCongr (intermediatePartition R S) (Equiv.refl _)) x) := by
  apply (partition R).injective
  simp only [successivePermutation, successivePartition, splitNext, Equiv.permCongr_apply,
    Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

variable [Finite X]

/-- The first actual first-return permutation is expressed on the
original retained pieces (BHPW l.597–620). -/
theorem firstTrace_transport (x : {x // R x ∧ S x} ⊕ {x // R x ∧ ¬ S x}) :
    intermediatePartition R S ((successivePermutation R S p).trace x) =
      next p R (intermediatePartition R S x) :=
  BoundaryTrace.trace_transport (successivePermutation R S p) (splitNext p R)
    (intermediatePartition R S) (Equiv.refl _) (successive_split R S p) x

/-- The second split is the actual second retained-support restriction
of the first-return successor (BHPW l.597–620). -/
theorem intermediate_split (x : {x // R x ∧ S x} ⊕ {x // R x ∧ ¬ S x}) :
    (Equiv.sumCongr (intersectionEquiv R S) (intersectionEquiv R (fun x => ¬ S x)))
      ((successivePermutation R S p).trace x) =
        splitNext (next p R) (fun x : {x // R x} => S x.val)
          ((Equiv.sumCongr (intersectionEquiv R S) (intersectionEquiv R (fun x => ¬ S x))) x) := by
  apply (partition (fun x : {x // R x} => S x.val)).injective
  simpa only [intermediatePartition, splitNext, Equiv.trans_apply,
    Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using
    firstTrace_transport R S p x

/-- Two actual first returns retain exactly the doubly retained
original segment, with its nested subtype index (BHPW l.597–620). -/
theorem secondTrace_transport (a : {x // R x ∧ S x}) :
    intersectionEquiv R S ((successivePermutation R S p).trace.trace a) =
      next (next p R) (fun x : {x // R x} => S x.val) (intersectionEquiv R S a) :=
  BoundaryTrace.trace_transport (successivePermutation R S p).trace
    (splitNext (next p R) (fun x : {x // R x} => S x.val))
    (intersectionEquiv R S) (intersectionEquiv R (fun x => ¬ S x))
    (intermediate_split R S p) a

omit [Finite X] in
/-- The simultaneous partition retains precisely the same original
occurrences, including each discarded family separately
(BHPW l.597–620). -/
theorem simultaneous_partition
    (x : {x // R x ∧ S x} ⊕ ({x // R x ∧ ¬ S x} ⊕ {x // ¬ R x})) :
    partition (fun x => R x ∧ S x) ((Equiv.sumCongr (Equiv.refl _) (discardedEquiv R S)) x) =
      successivePartition R S ((Equiv.sumAssoc _ _ _).symm x) := by
  rcases x with a | (u | v) <;> rfl

omit [Finite X] in
/-- Reassociation of the three original support classes is the actual
simultaneous retained/complement split (BHPW l.597–620). -/
theorem simultaneous_split
    (x : {x // R x ∧ S x} ⊕ ({x // R x ∧ ¬ S x} ⊕ {x // ¬ R x})) :
    (Equiv.sumCongr (Equiv.refl _) (discardedEquiv R S))
      (BindingContinuation.reassociate (successivePermutation R S p) x) =
        splitNext p (fun x => R x ∧ S x)
          ((Equiv.sumCongr (Equiv.refl _) (discardedEquiv R S)) x) := by
  apply (partition (fun x => R x ∧ S x)).injective
  simp only [simultaneous_partition, splitNext, Equiv.permCongr_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]
  simp only [BindingContinuation.reassociate, successivePermutation, Equiv.permCongr_apply,
    Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.symm_symm]

/-- Simultaneous first return is the actual successor on the original
intersection support (BHPW l.597–620). -/
theorem simultaneousTrace_eq (a : {x // R x ∧ S x}) :
    (BindingContinuation.reassociate (successivePermutation R S p)).trace a =
      next p (fun x => R x ∧ S x) a :=
  BoundaryTrace.trace_transport
    (BindingContinuation.reassociate (successivePermutation R S p))
    (splitNext p (fun x => R x ∧ S x)) (Equiv.refl _) (discardedEquiv R S)
    (simultaneous_split R S p) a

/-- Successive suppression equals suppression of the intersection of
the two original retained supports, with its explicit original-segment
bijection. No intermediate first-return comparison is assumed
(BHPW l.597–620; F l.1213–1219). -/
theorem next_intersection (a : {x // R x ∧ S x}) :
    intersectionEquiv R S (next p (fun x => R x ∧ S x) a) =
      next (next p R) (fun x : {x // R x} => S x.val) (intersectionEquiv R S a) :=
  (congrArg (intersectionEquiv R S)
    ((congrArg (fun f : Equiv.Perm {x // R x ∧ S x} => f a)
      (BindingContinuation.trace_trace (successivePermutation R S p))).trans
      (simultaneousTrace_eq R S p a))).symm.trans (secondTrace_transport R S p a)

/-- The actual remaining boundary cycles agree under successive and
simultaneous first return (BHPW l.597–620). -/
def intersectionCircleEquiv : BoundaryCycles (next p (fun x => R x ∧ S x)) ≃
    BoundaryCycles (next (next p R) (fun x : {x // R x} => S x.val)) :=
  BoundaryCycles.congr _ _ (intersectionEquiv R S) (next_intersection R S p)

/-- Each final retained original segment represents its same cycle in
both suppression orders (BHPW l.597–620). -/
@[simp] theorem intersectionCircleEquiv_mk (a : {x // R x ∧ S x}) :
    intersectionCircleEquiv R S p ⟦a⟧ = ⟦intersectionEquiv R S a⟧ := rfl

/-- A second exchange on first-retained pieces followed by the second
suppression is the actual simultaneous first return for the extended
original exchange and intersection support (BHPW l.597–620). -/
theorem next_intersection_retainedExchange (b : Equiv.Perm {x // R x})
    (a : {x // R x ∧ S x}) :
    intersectionEquiv R S
      (next ((retainedExchange R b).trans p) (fun x => R x ∧ S x) a) =
        next (b.trans (next p R)) (fun x : {x // R x} => S x.val)
          (intersectionEquiv R S a) := by
  simpa only [next_retainedExchange] using
    next_intersection R S ((retainedExchange R b).trans p) a

end ExoticS4.Gl2.Blanchet.BoundarySuppression
