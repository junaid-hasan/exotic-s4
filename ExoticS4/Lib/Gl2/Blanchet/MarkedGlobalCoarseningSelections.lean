module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCoarsenedSuccessors

/-!
# Selected intervals in the global coarsening comparison

The global bijection carries every selected maximal interval to the
previously constructed actual complementary interval selection
(BHPW l.616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)
  {S : Type} (selected : S ↪ W.CircleOf red)
  (hwhole : Set.range selected = Set.range (wholeCircleSelection F red circle n R hR))

/-- The componentwise global comparison retains each already
constructed actual maximal-interval selection (BHPW l.616–627, 774). -/
theorem coarsenedFamilyIntervalOn_actual (r : Regular red circle)
    (a : ComponentInterval F red circle n R hR r) :
    coarsenedFamilyActual F red circle n R hR selected hwhole
        (coarsenedFamilyIntervalOn F red circle n R hR r a) =
      (coarsenedComponentSelection F red circle n R hR selected hwhole r a).val := by
  cases r with
  | inl e => rfl
  | inr c =>
    exact (congrArg Subtype.val
      (circleContractedEmbeddingOn_selection F red circle n R hR c _ F selected _ _ _ _)).trans
        (congrArg (fun b => (coarsenedCircleSelection F red circle n R hR selected hwhole
          c (circleInterval_not_whole F red circle n R hR c
            (componentCircleIntervalEquiv F red circle n R hR c a)) b).val)
              ((circleIntervalEquiv F red circle n R c _).apply_symm_apply _))

/-- The global bijection carries each original maximal interval to
its actual coarsened marked selection (BHPW l.616–627, 774). -/
@[simp] theorem globalCoarseningEquiv_selection (a : Initial (next F red circle n) R) :
    globalCoarseningEquiv F red circle n R hR selected hwhole
        (.inl (contractedSelection (next F red circle n) R a)) =
      (coarsenedIntervalSelection F red circle n R hR selected hwhole a).val := by
  exact ((congrArg (fun z => globalCoarseningEquiv F red circle n R hR selected hwhole (.inl z))
    (coarsenedFamilyIntervalOn_original F red circle n R hR _ ⟨a, rfl⟩)).symm.trans
      (globalCoarseningEquiv_family F red circle n R hR selected hwhole _)).trans
        (coarsenedFamilyIntervalOn_actual F red circle n R hR selected hwhole _ ⟨a, rfl⟩)

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
