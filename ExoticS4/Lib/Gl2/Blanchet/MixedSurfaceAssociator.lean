module

public import ExoticS4.Lib.Gl2.Blanchet.MixedSewingSurface

/-!
# Associativity with prescribed interval and whole-circle sewings

The middle original boundary carries two disjoint interval selections and
two separately indexed whole-circle selections. Both actual successive
surfaces remove those circle indices and retain all other boundaries
(BHPW l.597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MixedSewing

/-- Exchange the positions of the two specified whole-circle families
without changing any of their labels (BHPW l.597–620). -/
def swapLast {B C D : Type} : (B ⊕ C) ⊕ D ≃ (B ⊕ D) ⊕ C where
  toFun
    | .inl (.inl b) => .inl (.inl b)
    | .inl (.inr c) => .inr c
    | .inr d => .inl (.inr d)
  invFun
    | .inl (.inl b) => .inl (.inl b)
    | .inl (.inr d) => .inr d
    | .inr c => .inl (.inr c)
  left_inv x := by rcases x with (b | c) | d <;> rfl
  right_inv x := by rcases x with (b | d) | c <;> rfl

/-- Regroup remaining external circles before the next sewing
(BHPW l.597–620). -/
abbrev associateExternal {A B C X : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype X] {p : Equiv.Perm X}
    (S : FacetSurface ((A ⊕ (B ⊕ C)) ⊕ BoundaryCycles p)) :
    FacetSurface (((A ⊕ B) ⊕ C) ⊕ BoundaryCycles p) where
  Component := S.Component
  fintypeComponent := S.fintypeComponent
  genus := S.genus
  boundary b := S.boundary ((Equiv.sumCongr (Equiv.sumAssoc A B C) (Equiv.refl _)) b)

/-- Expose the other prescribed whole-circle family for the next
sewing, retaining each original circle (BHPW l.597–620). -/
abbrev swapExternal {A B C X : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype X] {p : Equiv.Perm X}
    (S : FacetSurface (((A ⊕ B) ⊕ C) ⊕ BoundaryCycles p)) :
    FacetSurface (((A ⊕ C) ⊕ B) ⊕ BoundaryCycles p) where
  Component := S.Component
  fintypeComponent := S.fintypeComponent
  genus := S.genus
  boundary b := S.boundary ((Equiv.sumCongr swapLast (Equiv.refl _)) b)

variable {X Y Z E D B M A C N : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype E] [Fintype D]
  [Fintype B] [Fintype M] [Fintype A] [Fintype C] [Fintype N]
  {p : Equiv.Perm X} {q : Equiv.Perm Y} {r : Equiv.Perm Z}
  (i : E ↪ X) (j : E ↪ Y) (k : D ↪ Y) (l : D ↪ Z)
  (S : FacetSurface ((B ⊕ C) ⊕ BoundaryCycles p))
  (T : FacetSurface (((M ⊕ C) ⊕ N) ⊕ BoundaryCycles q))
  (U : FacetSurface ((A ⊕ N) ⊕ BoundaryCycles r))

/-- First sew the first interval and whole-circle families
(BHPW l.597–620). -/
abbrev leftFirst := surface i j S (swapExternal T)

/-- First sew the second interval and whole-circle families
(BHPW l.597–620). -/
abbrev rightFirst := surface k l T U

/-- The actual left-associated cut surface removes both prescribed
whole-circle families and retains the computed boundary cycles
(BHPW l.597–620). -/
abbrev leftSurface :=
  surface (k.trans Function.Embedding.inr) l (associateExternal (leftFirst i j S T)) U

/-- The actual right-associated cut surface removes the same prescribed
whole-circle families (BHPW l.597–620). -/
abbrev rightSurface :=
  surface i (j.trans Function.Embedding.inl) S (swapExternal (rightFirst k l T U))

/-- Express the first actual iterated facet quotient on the original
interval and circle attachments (BHPW l.597–620). -/
def leftNormalization : (leftSurface i j k l S T U).Component ≃
    FacetGraph.LeftAssociated (PartialSewing.leftFacet i (input S))
      (PartialSewing.rightFacet j (input (swapExternal T)))
      (PartialSewing.leftFacet k (input T)) (PartialSewing.rightFacet l (input U)) :=
  FacetGraph.relabel (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (fun e => by cases e <;> rfl) (fun e => by cases e <;> rfl)

/-- Express the other actual iterated facet quotient on the same
original interval and circle attachments (BHPW l.597–620). -/
def rightNormalization : (rightSurface i j k l S T U).Component ≃
    FacetGraph.RightAssociated (PartialSewing.leftFacet i (input S))
      (PartialSewing.rightFacet j (input (swapExternal T)))
      (PartialSewing.leftFacet k (input T)) (PartialSewing.rightFacet l (input U)) :=
  FacetGraph.relabel (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (fun e => by cases e <;> rfl) (fun e => by cases e <;> rfl)

/-- Reassociation of the actual facet quotients includes all interval
and whole-circle identifications, retaining isolated original facets
(BHPW l.597–620). -/
def assocFacetEquiv :
    (leftSurface i j k l S T U).Component ≃ (rightSurface i j k l S T U).Component :=
  (leftNormalization i j k l S T U).trans
    ((FacetGraph.assoc (PartialSewing.leftFacet i (input S))
      (PartialSewing.rightFacet j (input (swapExternal T)))
      (PartialSewing.leftFacet k (input T)) (PartialSewing.rightFacet l (input U))).trans
        (rightNormalization i j k l S T U).symm)

/-- Class map in the second sewing of the left bracketing
(BHPW l.597–620). -/
abbrev leftComponent := component (k.trans Function.Embedding.inr) l
  (associateExternal (leftFirst i j S T)) U

/-- Class map in the second sewing of the right bracketing
(BHPW l.597–620). -/
abbrev rightComponent := component i (j.trans Function.Embedding.inl)
  S (swapExternal (rightFirst k l T U))

/-- The facet associator fixes the class of each original first facet,
including facets disjoint from both sewing families (BHPW l.597–620). -/
@[simp] theorem assocFacetEquiv_left (a : S.Component) :
    assocFacetEquiv i j k l S T U
      (leftComponent i j k l S T U (.inl (component i j S (swapExternal T) (.inl a)))) =
        rightComponent i j k l S T U (.inl a) := rfl

/-- The original middle facets retain their classes under reassociation
(BHPW l.597–620). -/
@[simp] theorem assocFacetEquiv_middle (a : T.Component) :
    assocFacetEquiv i j k l S T U
      (leftComponent i j k l S T U (.inl (component i j S (swapExternal T) (.inr a)))) =
        rightComponent i j k l S T U (.inr (component k l T U (.inl a))) := rfl

/-- The original last facets retain their classes under reassociation
(BHPW l.597–620). -/
@[simp] theorem assocFacetEquiv_right (a : U.Component) :
    assocFacetEquiv i j k l S T U (leftComponent i j k l S T U (.inr a)) =
      rightComponent i j k l S T U (.inr (component k l T U (.inr a))) := rfl

/-- All actual remaining boundary circles correspond. Both prescribed
whole-circle families have already been removed, and every original
unsewn circle remains (BHPW l.597–620). -/
def assocBoundaryEquiv (hd : Disjoint (Set.range j) (Set.range k)) :
    (((B ⊕ M) ⊕ A) ⊕ BoundaryCycles (PartialSewing.leftAssociatedNext p q r i j k l)) ≃
      ((B ⊕ (M ⊕ A)) ⊕ BoundaryCycles (PartialSewing.rightAssociatedNext p q r i j k l)) :=
  Equiv.sumCongr (Equiv.sumAssoc B M A) (PartialSewing.assocCircleEquiv p q r i j k l hd)

/-- Every actual remaining boundary attachment is preserved by the
constructed facet and boundary equivalences (BHPW l.597–620). -/
theorem assoc_boundary (hd : Disjoint (Set.range j) (Set.range k))
    (b : ((B ⊕ M) ⊕ A) ⊕
      BoundaryCycles (PartialSewing.leftAssociatedNext p q r i j k l)) :
    assocFacetEquiv i j k l S T U ((leftSurface i j k l S T U).boundary b) =
      (rightSurface i j k l S T U).boundary (assocBoundaryEquiv i j k l hd b) := by
  rcases b with ((b | m) | a) | c
  · rfl
  · rfl
  · rfl
  · induction c using Quotient.inductionOn with
    | h a => rcases a with ((x | y) | z) <;> rfl

/-- The actual remaining boundary counts agree componentwise. Circle
removal and cut-boundary traversal are both accounted for
(BHPW l.597–620). -/
theorem assoc_boundaryCount (hd : Disjoint (Set.range j) (Set.range k))
    (K : (leftSurface i j k l S T U).Component) :
    (leftSurface i j k l S T U).boundaryCount K =
      (rightSurface i j k l S T U).boundaryCount (assocFacetEquiv i j k l S T U K) :=
  Nat.card_congr (Equiv.subtypeEquiv (assocBoundaryEquiv i j k l hd) (fun b =>
    (assocFacetEquiv i j k l S T U).injective.eq_iff.symm.trans
      (Iff.of_eq (congrArg (fun t => t = assocFacetEquiv i j k l S T U K)
        (assoc_boundary i j k l S T U hd b)))))

/-- Original additive decorations, including blue dots, have the same
sum on the actual corresponding mixed-sewn facets
(BHPW l.458–464, 597–620). -/
theorem assoc_sum {V : Type} [AddCommMonoid V]
    (f : S.Component → V) (g : T.Component → V) (h : U.Component → V)
    (K : (leftSurface i j k l S T U).Component) :
    sum (k.trans Function.Embedding.inr) l (associateExternal (leftFirst i j S T)) U
      (sum i j S (swapExternal T) f g) h K =
      sum i (j.trans Function.Embedding.inl) S (swapExternal (rightFirst k l T U))
        f (sum k l T U g h) (assocFacetEquiv i j k l S T U K) :=
  FiberSum.reassociate (component i j S (swapExternal T))
    (leftComponent i j k l S T U) (component k l T U) (rightComponent i j k l S T U)
    (assocFacetEquiv i j k l S T U) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) f g h K

end ExoticS4.Gl2.Blanchet.MixedSewing
