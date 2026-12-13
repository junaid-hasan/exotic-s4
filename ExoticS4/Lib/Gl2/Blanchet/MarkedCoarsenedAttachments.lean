module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCoarsenedSelections

/-!
# Actual facet attachments of all coarsened complementary intervals

The complete interval selection preserves every original facet
attachment, on edges and circles alike. This compares actual marked
surfaces before identifying their boundary permutations with contracted
presentations (BHPW l.478–487, 616–627, 728–740, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance coarsenedAttachmentSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.616–627). -/
local instance coarsenedAttachmentCornerFintype : Fintype (F.intervals.Segment red) :=
  Fintype.ofFinite _
/-- Actual original prefoam boundary indexing (BHPW l.478–487, 616–627). -/
local instance coarsenedAttachmentBoundaryFintype :
    Fintype ((F.corners red).Boundary F.BindingCircle) :=
  (F.corners red).instFintypeBoundaryOfFinite F.BindingCircle

/-- Original facet attached to a regular edge or vertex-free circle
(BHPW l.430–432, 478–487, 616–627). -/
def originalRegularFacet :
    {e : W.Edge // W.redEdge e = red} ⊕ W.CircleOf red → (F.surface red).Component
  | .inl e => (F.surface red).boundary (.inr (.inr ⟦Sum.inr e⟧))
  | .inr c => (F.surface red).boundary (.inr (.inl c))

variable {C : Type} [Fintype C] (circle : C ↪ W.CircleOf red)
  (n : Regular red circle → ℕ)

/-- Finite remaining original circles (BHPW l.430–432, 616–627). -/
local instance coarsenedAttachmentCircleFintype : Fintype (UnselectedCircle red circle) :=
  Fintype.ofFinite _

/-- Every actual marked regular piece has the facet attachment of its
original regular component (BHPW l.478–487, 616–627, 728–740). -/
theorem regularPiece_facet (x : RegularPiece F red circle n) :
    (surface F red circle n).boundary (.inr (.inr ⟦x.val⟧)) =
      originalRegularFacet F red
        (originalRegular red circle (regularPieceEquiv F red circle n x).1) := by
  rcases (regularPieceEquiv F red circle n).symm.surjective x with ⟨⟨r, i⟩, rfl⟩
  cases r with
  | inl e => exact surface_boundary_segment F red circle n (.inr e) i
  | inr c => exact surface_boundary_circle_piece F red circle n c i

variable (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)
  {S : Type} [Fintype S] (selected : S ↪ W.CircleOf red)
  (hwhole : Set.range selected = Set.range (wholeCircleSelection F red circle n R hR))

/-- Finite actual coarsened remaining circles (BHPW l.430–432, 616–627). -/
local instance coarsenedAttachmentSelectedFintype : Fintype (UnselectedCircle red selected) :=
  Fintype.ofFinite _

/-- The complete actual coarsened selection retains the facet of
every original maximal interval (BHPW l.478–487, 616–627, 728–740, 774). -/
theorem coarsenedIntervalSelection_facet (a : Initial (next F red circle n) R) :
    (surface F red selected (coarsenedMarks F red circle n R hR selected hwhole)).boundary
        (.inr (.inr ⟦(coarsenedIntervalSelection F red circle n R hR selected hwhole a).val⟧)) =
      (surface F red circle n).boundary (.inr (.inr ⟦a.val.val⟧)) :=
  (regularPiece_facet F red selected (coarsenedMarks F red circle n R hR selected hwhole) _).trans
    ((congrArg (originalRegularFacet F red)
      (coarsenedIntervalSelection_original F red circle n R hR selected hwhole a)).trans
        (regularPiece_facet F red circle n ⟨a.val.val, hR a.val.val a.val.property⟩).symm)

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
