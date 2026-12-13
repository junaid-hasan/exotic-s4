module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedIntervalComponents

/-!
# Complete separated selections in coarsened actual markings

Combine every original edge and circle family. The indexing is the
entire actual family of maximal complementary intervals. Injectivity and
separation across different components follow from actual regular
adjacency, without component-separation assumptions
(BHPW l.430–432, 616–627, 774).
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

/-- Select all actual intervals on an original circle. The existence
of each interval proves that the circle is not a whole complementary
component (BHPW l.430–432, 616–627, 774). -/
def coarsenedCircleIntervalSelection (c : UnselectedCircle red circle) :
    CircleInterval F red circle n R c ↪
      RegularPiece F red selected (coarsenedMarks F red circle n R hR selected hwhole) where
  toFun a := coarsenedCircleSelection F red circle n R hR selected hwhole c
    (circleInterval_not_whole F red circle n R hR c a) a
  inj' a _ he := (coarsenedCircleSelection F red circle n R hR selected hwhole c
    (circleInterval_not_whole F red circle n R hR c a)).injective he

/-- Each original regular component contributes its entire actual
interval family in the same new marking (BHPW l.616–627, 774). -/
def coarsenedComponentSelection (r : Regular red circle) :
    ComponentInterval F red circle n R hR r ↪
      RegularPiece F red selected (coarsenedMarks F red circle n R hR selected hwhole) :=
  match r with
  | .inl e => (componentEdgeIntervalEquiv F red circle n R hR e).toEmbedding.trans
      (coarsenedEdgeSelection F red circle n R hR selected hwhole e)
  | .inr c => (componentCircleIntervalEquiv F red circle n R hR c).toEmbedding.trans
      (coarsenedCircleIntervalSelection F red circle n R hR selected hwhole c)

/-- Every selected coarsened interval retains its actual original edge
or original vertex-free circle (BHPW l.430–432, 616–627, 774). -/
theorem coarsenedComponentSelection_original (r : Regular red circle)
    (a : ComponentInterval F red circle n R hR r) :
    originalRegular red selected
        (regularPieceEquiv F red selected (coarsenedMarks F red circle n R hR selected hwhole)
          (coarsenedComponentSelection F red circle n R hR selected hwhole r a)).1 =
      originalRegular red circle r := by
  cases r <;> rfl

/-- Actual interval selections on any one original component are
separated, including the last-to-first step on circles
(BHPW l.616–627, 774). -/
theorem coarsenedComponentSelection_separated (r : Regular red circle)
    (a b : ComponentInterval F red circle n R hR r) :
    next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (coarsenedComponentSelection F red circle n R hR selected hwhole r a).val ≠
      (coarsenedComponentSelection F red circle n R hR selected hwhole r b).val := by
  cases r with
  | inl e => exact coarsenedEdgeSelection_separated F red circle n R hR selected hwhole e _ _
  | inr c =>
    exact coarsenedCircleSelection_separated F red circle n R hR selected hwhole c
      (circleInterval_not_whole F red circle n R hR c
        (componentCircleIntervalEquiv F red circle n R hR c a)) _ _

/-- Combine every component family into one actual embedding;
different original edges and circles cannot be identified
(BHPW l.430–432, 616–627, 774). -/
def coarsenedFamilySelection :
    ((r : Regular red circle) × ComponentInterval F red circle n R hR r) ↪
      RegularPiece F red selected (coarsenedMarks F red circle n R hR selected hwhole) where
  toFun x := coarsenedComponentSelection F red circle n R hR selected hwhole x.1 x.2
  inj' := by
    rintro ⟨r, a⟩ ⟨s, b⟩ he
    have hr : r = s := (originalRegular red circle).injective
      ((coarsenedComponentSelection_original F red circle n R hR selected hwhole r a).symm.trans
        ((congrArg (fun x => originalRegular red selected (regularPieceEquiv F red selected
          (coarsenedMarks F red circle n R hR selected hwhole) x).1) he).trans
          (coarsenedComponentSelection_original F red circle n R hR selected hwhole s b)))
    subst s
    exact congrArg (Sigma.mk r)
      ((coarsenedComponentSelection F red circle n R hR selected hwhole r).injective he)

/-- All original component families are separated from one another
for the actual coarsened boundary successor (BHPW l.616–627, 774). -/
theorem coarsenedFamilySelection_separated
    (x y : (r : Regular red circle) × ComponentInterval F red circle n R hR r) :
    next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (coarsenedFamilySelection F red circle n R hR selected hwhole x).val ≠
      (coarsenedFamilySelection F red circle n R hR selected hwhole y).val := by
  rcases x with ⟨r, a⟩
  rcases y with ⟨s, b⟩
  intro he
  have hr : r = s := (originalRegular red circle).injective
    ((coarsenedComponentSelection_original F red circle n R hR selected hwhole r a).symm.trans
      ((congrArg (originalRegular red selected)
        (regular_successor_component F red selected
          (coarsenedMarks F red circle n R hR selected hwhole) _ _ he)).trans
          (coarsenedComponentSelection_original F red circle n R hR selected hwhole s b)))
  subst s
  exact coarsenedComponentSelection_separated F red circle n R hR selected hwhole r a b he

/-- The full actual maximal-interval family, selected in the coarsened
original marked boundary. This includes intervals on original circles
and on original edges with a common indexing (BHPW l.616–627, 774). -/
def coarsenedIntervalSelection : Initial (next F red circle n) R ↪
    RegularPiece F red selected (coarsenedMarks F red circle n R hR selected hwhole) :=
  (intervalComponentEquiv F red circle n R hR).symm.toEmbedding.trans
    (coarsenedFamilySelection F red circle n R hR selected hwhole)

/-- Coarsening retains the actual original regular component of every
maximal interval (BHPW l.430–432, 616–627, 774). -/
theorem coarsenedIntervalSelection_original (a : Initial (next F red circle n) R) :
    originalRegular red selected
        (regularPieceEquiv F red selected (coarsenedMarks F red circle n R hR selected hwhole)
          (coarsenedIntervalSelection F red circle n R hR selected hwhole a)).1 =
      originalRegular red circle (intervalComponent F red circle n R hR a) :=
  coarsenedComponentSelection_original F red circle n R hR selected hwhole _ _

/-- The complete actual maximal-interval selection is separated,
without a new cut or separation hypothesis (BHPW l.616–627, 774). -/
theorem coarsenedIntervalSelection_separated (a b : Initial (next F red circle n) R) :
    next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (coarsenedIntervalSelection F red circle n R hR selected hwhole a).val ≠
      (coarsenedIntervalSelection F red circle n R hR selected hwhole b).val :=
  coarsenedFamilySelection_separated F red circle n R hR selected hwhole _ _

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
