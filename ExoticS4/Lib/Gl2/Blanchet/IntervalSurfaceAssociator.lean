module

public import ExoticS4.Lib.Gl2.Blanchet.IntervalSewingSurface
public import ExoticS4.Lib.Gl2.Blanchet.PartialSewingAssociativity
public import ExoticS4.Lib.Gl2.Blanchet.FacetSumAssociativity

/-!
# Associativity of interval-sewn cut surfaces

The original middle boundary has one simultaneous marking for the two
disjoint sewing families. Both successive surfaces are constructed by
unconditional partial sewing. Their oriented boundary circles and original
facet classes are compared directly (BHPW l.597–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.IntervalSewing

variable {X Y Z E D B C A : Type} [Finite X] [Finite Y] [Finite Z]
  [Fintype E] [Fintype D] [Fintype B] [Fintype C] [Fintype A]
  {p : Equiv.Perm X} {q : Equiv.Perm Y} {r : Equiv.Perm Z}
  (i : E ↪ X) (j : E ↪ Y) (k : D ↪ Y) (l : D ↪ Z)
  (S : FacetSurface (B ⊕ BoundaryCycles p))
  (T : FacetSurface (C ⊕ BoundaryCycles q))
  (U : FacetSurface (A ⊕ BoundaryCycles r))

/-- The actual cut surface obtained by sewing the first pair first
(BHPW l.597–620). -/
abbrev leftSurface : FacetSurface (((B ⊕ C) ⊕ A) ⊕
    BoundaryCycles (PartialSewing.leftAssociatedNext p q r i j k l)) :=
  surface (k.trans Function.Embedding.inr) l (surface i j S T) U

/-- The actual cut surface obtained by sewing the second pair first
(BHPW l.597–620). -/
abbrev rightSurface : FacetSurface ((B ⊕ (C ⊕ A)) ⊕
    BoundaryCycles (PartialSewing.rightAssociatedNext p q r i j k l)) :=
  surface i (j.trans Function.Embedding.inl) S (surface k l T U)

/-- The actual iterated facet quotient is reassociated by retaining every
original facet, including those disjoint from both sewings
(BHPW l.597–620). -/
def assocFacetEquiv :
    (leftSurface i j k l S T U).Component ≃ (rightSurface i j k l S T U).Component :=
  FacetGraph.assoc (attachment S ∘ i) (attachment T ∘ j)
    (attachment T ∘ k) (attachment U ∘ l)

/-- Original first-input facets have the same final component under
reassociation (BHPW l.597–620). -/
@[simp] theorem assocFacetEquiv_left (a : S.Component) :
    assocFacetEquiv i j k l S T U
      (component (k.trans Function.Embedding.inr) l (surface i j S T) U
        (.inl (component i j S T (.inl a)))) =
      component i (j.trans Function.Embedding.inl) S (surface k l T U) (.inl a) := rfl

/-- Original middle-input facets retain their component in both orders
(BHPW l.597–620). -/
@[simp] theorem assocFacetEquiv_middle (a : T.Component) :
    assocFacetEquiv i j k l S T U
      (component (k.trans Function.Embedding.inr) l (surface i j S T) U
        (.inl (component i j S T (.inr a)))) =
      component i (j.trans Function.Embedding.inl) S (surface k l T U)
        (.inr (component k l T U (.inl a))) := rfl

/-- Original last-input facets retain their component in both orders
(BHPW l.597–620). -/
@[simp] theorem assocFacetEquiv_right (a : U.Component) :
    assocFacetEquiv i j k l S T U
      (component (k.trans Function.Embedding.inr) l (surface i j S T) U (.inr a)) =
      component i (j.trans Function.Embedding.inl) S (surface k l T U)
        (.inr (component k l T U (.inr a))) := rfl

/-- The two actual remaining boundaries agree: old boundary circles
are reassociated and sewn cut-boundary circles use the proved successor
conjugacy (BHPW l.597–620). -/
def assocBoundaryEquiv (hd : Disjoint (Set.range j) (Set.range k)) :
    (((B ⊕ C) ⊕ A) ⊕ BoundaryCycles (PartialSewing.leftAssociatedNext p q r i j k l)) ≃
      ((B ⊕ (C ⊕ A)) ⊕ BoundaryCycles (PartialSewing.rightAssociatedNext p q r i j k l)) :=
  Equiv.sumCongr (Equiv.sumAssoc B C A) (PartialSewing.assocCircleEquiv p q r i j k l hd)

/-- Every actual cut-boundary attachment agrees with the facet
associator, including every original marked segment and external circle
(BHPW l.597–620). -/
theorem assoc_boundary (hd : Disjoint (Set.range j) (Set.range k))
    (b : ((B ⊕ C) ⊕ A) ⊕
      BoundaryCycles (PartialSewing.leftAssociatedNext p q r i j k l)) :
    assocFacetEquiv i j k l S T U ((leftSurface i j k l S T U).boundary b) =
      (rightSurface i j k l S T U).boundary (assocBoundaryEquiv i j k l hd b) := by
  rcases b with ((b | c) | a) | c
  · rfl
  · rfl
  · rfl
  · induction c using Quotient.inductionOn with
    | h a => rcases a with ((x | y) | z) <;> rfl

/-- Consequently the number of actual boundary circles on each
connected surface agrees; it is not an input to the construction
(BHPW l.597–620). -/
theorem assoc_boundaryCount (hd : Disjoint (Set.range j) (Set.range k))
    (K : (leftSurface i j k l S T U).Component) :
    (leftSurface i j k l S T U).boundaryCount K =
      (rightSurface i j k l S T U).boundaryCount (assocFacetEquiv i j k l S T U K) := by
  apply Nat.card_congr (Equiv.subtypeEquiv (assocBoundaryEquiv i j k l hd) ?_)
  intro b
  rw [← assoc_boundary i j k l S T U hd]
  exact (assocFacetEquiv i j k l S T U).injective.eq_iff.symm

/-- Every original additive decoration has the same sum on corresponding
connected sewn facets, in particular blue dots (BHPW l.458–464, 597–620). -/
theorem assoc_sum {M : Type} [AddCommMonoid M]
    (f : S.Component → M) (g : T.Component → M) (h : U.Component → M)
    (K : (leftSurface i j k l S T U).Component) :
    sum (k.trans Function.Embedding.inr) l (surface i j S T) U
      (sum i j S T f g) h K =
      sum i (j.trans Function.Embedding.inl) S (surface k l T U)
        f (sum k l T U g h) (assocFacetEquiv i j k l S T U K) := by
  exact FiberSum.reassociate (component i j S T)
    (component (k.trans Function.Embedding.inr) l (surface i j S T) U)
    (component k l T U)
    (component i (j.trans Function.Embedding.inl) S (surface k l T U))
    (assocFacetEquiv i j k l S T U) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) f g h K

end ExoticS4.Gl2.Blanchet.IntervalSewing
