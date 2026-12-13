module

public import ExoticS4.Lib.Gl2.Blanchet.MixedSurfaceEulerAssociativity
public import ExoticS4.Lib.Gl2.Blanchet.SimultaneousSewingSeparation

/-!
# The mixed cut-surface associator after interval suppression

Jointly separated selected intervals have no entirely suppressed boundary
cycles. The actual mixed-sewn cut surfaces can therefore be indexed by
precisely their retained boundary circles. Their associator preserves the
original attachments, genera and additive decorations (BHPW l.597–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MixedSewing

variable {X Y Z E D B M A C N : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype E] [Fintype D]
  [Fintype B] [Fintype M] [Fintype A] [Fintype C] [Fintype N]
  {p : Equiv.Perm X} {q : Equiv.Perm Y} {r : Equiv.Perm Z}
  (i : E ↪ X) (j : E ↪ Y) (k : D ↪ Y) (l : D ↪ Z)
  (S : FacetSurface ((B ⊕ C) ⊕ BoundaryCycles p))
  (T : FacetSurface (((M ⊕ C) ⊕ N) ⊕ BoundaryCycles q))
  (U : FacetSurface ((A ⊕ N) ⊕ BoundaryCycles r))
  (hd : Disjoint (Set.range j) (Set.range k))
  (hX : ∀ e, p (i e) ∉ Set.range i)
  (hY : ∀ y, y ∈ Set.range j ∨ y ∈ Set.range k →
    q y ∉ Set.range j ∧ q y ∉ Set.range k)
  (hZ : ∀ d, r (l d) ∉ Set.range l)

/-- The actual left-associated mixed-sewn surface, with precisely the
sewing symbols suppressed. Every boundary circle survives
(BHPW l.597–620). -/
abbrev leftReducedSurface := (leftSurface i j k l S T U).reindexBoundary
  (Equiv.sumCongr (Equiv.refl _)
    (SimultaneousSewing.leftSuppressionEquiv p q r i j k l hd hX hY hZ).symm)

/-- The actual right-associated mixed-sewn surface after the same
original symbols are suppressed (BHPW l.597–620). -/
abbrev rightReducedSurface := (rightSurface i j k l S T U).reindexBoundary
  (Equiv.sumCongr (Equiv.refl _)
    (SimultaneousSewing.rightSuppressionEquiv p q r i j k l hd hX hY hZ).symm)

/-- The actual remaining boundaries correspond by retaining each
original external circle and each remaining oriented segment
(BHPW l.597–620). -/
def reducedBoundaryEquiv :
    (((B ⊕ M) ⊕ A) ⊕ BoundaryCycles (SimultaneousSewing.leftNext p q r i j k l)) ≃
      ((B ⊕ (M ⊕ A)) ⊕ BoundaryCycles (SimultaneousSewing.rightNext p q r i j k l)) :=
  Equiv.sumCongr (Equiv.sumAssoc B M A)
    (SimultaneousSewing.remainingCircleEquiv p q r i j k l hd)

/-- Every boundary attachment survives both circle removal and interval
suppression, and agrees with the actual facet associator
(BHPW l.597–620). -/
theorem reduced_assoc_boundary
    (b : ((B ⊕ M) ⊕ A) ⊕ BoundaryCycles (SimultaneousSewing.leftNext p q r i j k l)) :
    assocFacetEquiv i j k l S T U
      ((leftReducedSurface i j k l S T U hd hX hY hZ).boundary b) =
        (rightReducedSurface i j k l S T U hd hX hY hZ).boundary
          (reducedBoundaryEquiv i j k l hd b) := by
  rcases b with ((b | m) | a) | c
  · rfl
  · rfl
  · rfl
  · exact (assoc_boundary i j k l S T U hd
      (.inr ((SimultaneousSewing.leftSuppressionEquiv p q r i j k l hd hX hY hZ).symm c))).trans
        (congrArg (fun d => (rightSurface i j k l S T U).boundary (.inr d))
          (SimultaneousSewing.suppression_assoc_symm p q r i j k l hd hX hY hZ c))

/-- The mixed-sewing associator on all actual remaining cut-boundary
circles after the sewn symbols are suppressed. Its genus equality and
boundary attachment comparison are proved from original data
(BHPW l.597–620; F l.1213–1219, 1272–1283). -/
def reducedSurfaceAssociator :
    (leftReducedSurface i j k l S T U hd hX hY hZ).toNilPreFoam.Iso
      (((rightReducedSurface i j k l S T U hd hX hY hZ).reindexBoundary
        (reducedBoundaryEquiv i j k l hd)).toNilPreFoam) where
  component := assocFacetEquiv i j k l S T U
  surface_component K := congrArg TauCeti.SurfaceType.orientable
    (assoc_genus i j k l S T U hd K).symm
  component_eq b := (reduced_assoc_boundary i j k l S T U hd hX hY hZ b).symm
  twist_eq _ _ := rfl

/-- Every additive facet decoration, including blue dots, is preserved
by the same reduced cut-surface isomorphism (BHPW l.458–464, 597–620). -/
theorem reducedSurfaceAssociator_sum {V : Type} [AddCommMonoid V]
    (f : S.Component → V) (g : T.Component → V) (h : U.Component → V)
    (K : (leftReducedSurface i j k l S T U hd hX hY hZ).Component) :
    sum (k.trans Function.Embedding.inr) l (associateExternal (leftFirst i j S T)) U
      (sum i j S (swapExternal T) f g) h K =
      sum i (j.trans Function.Embedding.inl) S (swapExternal (rightFirst k l T U))
        f (sum k l T U g h)
        ((reducedSurfaceAssociator i j k l S T U hd hX hY hZ).component K) :=
  assoc_sum i j k l S T U f g h K

end ExoticS4.Gl2.Blanchet.MixedSewing
