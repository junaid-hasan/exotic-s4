module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCircleIntervalContraction
public import ExoticS4.Lib.Gl2.Blanchet.MarkedEdgeIntervalContraction
public import ExoticS4.Lib.Gl2.Blanchet.MarkedCircleReplacement

/-!
# Coarsened markings on the actual complementary boundary

Suppress internal marks of maximal complementary intervals on every
original edge and partially selected circle. Select exactly the whole
complementary circles, restoring old whole-circle sewing components with
one unselected piece (BHPW l.430–432, 616–627, 774).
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

include hwhole in
/-- A remaining original circle outside the old whole-circle family
is not a whole complementary component (BHPW l.430–432, 616–627, 774). -/
theorem remainingCircle_not_whole (c : UnselectedCircle red selected)
    (hc : c.val ∉ Set.range circle) :
    (⟨c.val, hc⟩ : UnselectedCircle red circle) ∉
      Set.range (regularCircleEmbedding F red circle n R hR) :=
  fun hw => c.property ((Set.ext_iff.mp hwhole c.val).mpr
    ((mem_wholeCircleSelection_iff F red circle n R hR ⟨c.val, hc⟩).mpr hw))

/-- A partially selected original circle remains an actual regular
circle after selecting the whole complementary components
(BHPW l.430–432, 616–627, 774). -/
def coarsenedCircle (c : UnselectedCircle red circle)
    (hc : c ∉ Set.range (regularCircleEmbedding F red circle n R hR)) :
    UnselectedCircle red selected :=
  ⟨c.val, fun hs => hc ((mem_wholeCircleSelection_iff F red circle n R hR c).mp
    ((Set.ext_iff.mp hwhole c.val).mp hs))⟩

open Classical in
/-- Actual marking counts after contracting every maximal interval.
Old selected whole circles return with zero inserted marks
(BHPW l.430–432, 616–627, 774). -/
def coarsenedMarks : Regular red selected → ℕ
  | .inl e => edgeContractedMarks F red circle n R hR e
  | .inr c => if hc : c.val ∈ Set.range circle then 0 else
      circleContractedMarks F red circle n R hR ⟨c.val, hc⟩
        (remainingCircle_not_whole F red circle n R hR selected hwhole c hc)

include hwhole in
/-- A remaining original circle has exactly its constructed marking
count, with the cut derived from its actual support
(BHPW l.616–627, 774). -/
theorem coarsenedMarks_circle (c : UnselectedCircle red circle)
    (hc : c ∉ Set.range (regularCircleEmbedding F red circle n R hR)) :
    coarsenedMarks F red circle n R hR selected hwhole
        (.inr (coarsenedCircle F red circle n R hR selected hwhole c hc)) =
      circleContractedMarks F red circle n R hR c hc := by
  exact dite_eq_right c.property

/-- Actual coarsened selection for every original-circle interval
(BHPW l.616–627, 774). -/
def coarsenedCircleSelection (c : UnselectedCircle red circle)
    (hc : c ∉ Set.range (regularCircleEmbedding F red circle n R hR)) :
    CircleInterval F red circle n R c ↪
      RegularPiece F red selected (coarsenedMarks F red circle n R hR selected hwhole) :=
  circleMarkedSelectionOn F red circle n R hR c hc F selected
    (coarsenedMarks F red circle n R hR selected hwhole)
    (coarsenedCircle F red circle n R hR selected hwhole c hc)
    (coarsenedMarks_circle F red circle n R hR selected hwhole c hc)

/-- Actual separation on the complete new marking, including cyclic
wraparound on each original circle (BHPW l.616–627, 774). -/
theorem coarsenedCircleSelection_separated (c : UnselectedCircle red circle)
    (hc : c ∉ Set.range (regularCircleEmbedding F red circle n R hR))
    (a b : CircleInterval F red circle n R c) :
    next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (coarsenedCircleSelection F red circle n R hR selected hwhole c hc a).val ≠
      (coarsenedCircleSelection F red circle n R hR selected hwhole c hc b).val :=
  circleMarkedSelectionOn_separated F red circle n R hR c hc F selected
    (coarsenedMarks F red circle n R hR selected hwhole)
    (coarsenedCircle F red circle n R hR selected hwhole c hc)
    (coarsenedMarks_circle F red circle n R hR selected hwhole c hc) a b

/-- Actual coarsened selection for every original-edge interval,
in the same marking as the coarsened circle selections
(BHPW l.616–627, 774). -/
def coarsenedEdgeSelection (e : {e : W.Edge // W.redEdge e = red}) :
    EdgeInterval F red circle n R e ↪
      RegularPiece F red selected (coarsenedMarks F red circle n R hR selected hwhole) :=
  edgeMarkedSelectionOn F red circle n R hR e F selected
    (coarsenedMarks F red circle n R hR selected hwhole) rfl

/-- The actual original-edge selections remain separated when all
circle markings have also been coarsened (BHPW l.616–627, 774). -/
theorem coarsenedEdgeSelection_separated (e : {e : W.Edge // W.redEdge e = red})
    (a b : EdgeInterval F red circle n R e) :
    next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (coarsenedEdgeSelection F red circle n R hR selected hwhole e a).val ≠
      (coarsenedEdgeSelection F red circle n R hR selected hwhole e b).val :=
  edgeMarkedSelectionOn_separated F red circle n R hR e F selected
    (coarsenedMarks F red circle n R hR selected hwhole) rfl a b

include hwhole in
/-- The whole complementary-circle selection is disjoint from the old
whole-circle sewing family (BHPW l.430–432, 616–627, 774). -/
theorem coarsenedCircle_disjoint : Disjoint (Set.range selected) (Set.range circle) := by
  apply Set.disjoint_left.mpr
  intro x hx hold
  obtain ⟨u, hu⟩ := (Set.ext_iff.mp hwhole x).mp hx
  exact (regularCircleEmbedding F red circle n R hR u).property
    (show (wholeCircleSelection F red circle n R hR u) ∈ Set.range circle from hu.symm ▸ hold)

/-- Every restored original whole circle receives zero inserted marks
in the fully coarsened marking (BHPW l.430–432, 616–627, 774). -/
theorem coarsenedMarks_restored (c : C) :
    coarsenedMarks F red circle n R hR selected hwhole
      (.inr (replacedCircle red circle selected
        (coarsenedCircle_disjoint F red circle n R hR selected hwhole) c)) = 0 :=
  dite_eq_left ⟨c, rfl⟩

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance coarsenedSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.616–627). -/
local instance coarsenedCornerFintype : Fintype (F.intervals.Segment red) := Fintype.ofFinite _
/-- Finite remaining original circles (BHPW l.430–432, 616–627). -/
local instance coarsenedCircleFintype : Fintype (UnselectedCircle red selected) :=
  Fintype.ofFinite _

/-- Each old whole-circle sewing component returns as one actual
unselected regular piece (BHPW l.430–432, 616–627, 774). -/
def coarsenedRestoredPiece : C ↪
    RegularPiece F red selected (coarsenedMarks F red circle n R hR selected hwhole) where
  toFun c := (regularPieceEquiv F red selected
    (coarsenedMarks F red circle n R hR selected hwhole)).symm
      ⟨.inr (replacedCircle red circle selected
        (coarsenedCircle_disjoint F red circle n R hR selected hwhole) c), 0⟩
  inj' _ _ he := (replacedCircle red circle selected
    (coarsenedCircle_disjoint F red circle n R hR selected hwhole)).injective
    (Sum.inr.inj (congrArg (fun x => (regularPieceEquiv F red selected
      (coarsenedMarks F red circle n R hR selected hwhole) x).1) he))

/-- Every restored whole circle is fixed by the actual coarsened
boundary successor (BHPW l.430–432, 616–627, 774). -/
theorem coarsenedRestoredPiece_next (c : C) :
    next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (coarsenedRestoredPiece F red circle n R hR selected hwhole c).val =
      (coarsenedRestoredPiece F red circle n R hR selected hwhole c).val := by
  have hl : (Fin.last (coarsenedMarks F red circle n R hR selected hwhole
      (.inr (replacedCircle red circle selected
        (coarsenedCircle_disjoint F red circle n R hR selected hwhole) c))) :
      Fin (coarsenedMarks F red circle n R hR selected hwhole
        (.inr (replacedCircle red circle selected
          (coarsenedCircle_disjoint F red circle n R hR selected hwhole) c)) + 1)) = 0 :=
    Fin.ext (coarsenedMarks_restored F red circle n R hR selected hwhole c)
  exact (congrArg (fun i => next F red selected
    (coarsenedMarks F red circle n R hR selected hwhole)
    ((regularPieceEquiv F red selected
      (coarsenedMarks F red circle n R hR selected hwhole)).symm
      ⟨.inr (replacedCircle red circle selected
        (coarsenedCircle_disjoint F red circle n R hR selected hwhole) c), i⟩).val) hl.symm).trans
    (next_circle_last F red selected (coarsenedMarks F red circle n R hR selected hwhole)
      (replacedCircle red circle selected
        (coarsenedCircle_disjoint F red circle n R hR selected hwhole) c))

/-- Restored whole circles have no trivalent endpoint or selected
regular port (BHPW l.430–432, 616–627, 774). -/
theorem coarsenedRestoredPiece_endpoint (c : C) (b : Bool) :
    endpoint F red selected (coarsenedMarks F red circle n R hR selected hwhole)
      (coarsenedRestoredPiece F red circle n R hR selected hwhole c) b = none := rfl

variable [Fintype S]

/-- Coarsening the intervals keeps the original circle's actual facet
attachment (BHPW l.478–487, 616–627, 728–740). -/
theorem coarsenedCircleSelection_facet (c : UnselectedCircle red circle)
    (hc : c ∉ Set.range (regularCircleEmbedding F red circle n R hR))
    (a : CircleInterval F red circle n R c) :
    (surface F red selected (coarsenedMarks F red circle n R hR selected hwhole)).boundary
        (.inr (.inr ⟦(coarsenedCircleSelection F red circle n R hR selected hwhole c hc a).val⟧)) =
      (F.surface red).boundary (.inr (.inl c.val)) :=
  surface_boundary_circle_piece F red selected (coarsenedMarks F red circle n R hR selected hwhole)
    (coarsenedCircle F red circle n R hR selected hwhole c hc) _

/-- Every restored whole circle retains its original facet attachment
in the fully coarsened marking (BHPW l.478–487, 616–627, 728–740). -/
theorem coarsenedRestoredPiece_facet (c : C) :
    (surface F red selected (coarsenedMarks F red circle n R hR selected hwhole)).boundary
        (.inr (.inr ⟦(coarsenedRestoredPiece F red circle n R hR selected hwhole c).val⟧)) =
      (F.surface red).boundary (.inr (.inl (circle c))) :=
  surface_boundary_circle_piece F red selected (coarsenedMarks F red circle n R hR selected hwhole)
    (replacedCircle red circle selected
      (coarsenedCircle_disjoint F red circle n R hR selected hwhole) c) 0

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
