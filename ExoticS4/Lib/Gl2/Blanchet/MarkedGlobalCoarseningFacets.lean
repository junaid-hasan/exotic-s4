module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedGlobalCoarseningSelections
public import ExoticS4.Lib.Gl2.Blanchet.MarkedCoarsenedAttachments

/-!
# Facet attachments in the global coarsening comparison

The complete piece bijection preserves original facets, including all
untouched binding-side pieces and restored old whole circles
(BHPW l.478–487, 616–627, 728–740, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)

/-- Finite ordered binding sides (BHPW l.478–487). -/
local instance globalFacetSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite corner segments (BHPW l.616–627). -/
local instance globalFacetCornerFintype : Fintype (F.intervals.Segment red) := Fintype.ofFinite _

/-- Original facet attached to any corner segment or original regular
circle (BHPW l.478–487, 616–627, 728–740). -/
def originalBaseFacet : F.intervals.Segment red ⊕ W.CircleOf red → (F.surface red).Component
  | .inl s => (F.surface red).boundary (.inr (.inr ⟦s⟧))
  | .inr c => (F.surface red).boundary (.inr (.inl c))

variable {C : Type} [Fintype C] (circle : C ↪ W.CircleOf red)
  (n : Regular red circle → ℕ)

/-- Finite remaining original circles (BHPW l.430–432, 616–627). -/
local instance globalFacetCircleFintype : Fintype (UnselectedCircle red circle) :=
  Fintype.ofFinite _

/-- Any marked piece keeps the original facet of its original component
(BHPW l.478–487, 616–627, 728–740). -/
theorem surface_boundary_original (x : Segment F red circle n) :
    (surface F red circle n).boundary (.inr (.inr ⟦x⟧)) =
      originalBaseFacet F red (Sum.map id Subtype.val x.1) := by
  rcases x with ⟨((s | e) | c), i⟩ <;>
    first | exact surface_boundary_segment F red circle n _ i |
      exact surface_boundary_circle_piece F red circle n c i

variable (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)
  {S : Type} [Fintype S] (selected : S ↪ W.CircleOf red)
  (hwhole : Set.range selected = Set.range (wholeCircleSelection F red circle n R hR))

/-- Finite actual coarsened circles (BHPW l.430–432, 616–627). -/
local instance globalFacetSelectedFintype : Fintype (UnselectedCircle red selected) :=
  Fintype.ofFinite _

/-- Every original contracted component family has its original facet
in the actual coarsened marking (BHPW l.478–487, 616–627, 728–740, 774). -/
theorem coarsenedFamilyActual_facet (x : CoarsenedPieceFamily F red circle n R hR) :
    (surface F red selected (coarsenedMarks F red circle n R hR selected hwhole)).boundary
        (.inr (.inr ⟦coarsenedFamilyActual F red circle n R hR selected hwhole x⟧)) =
      (surface F red circle n).boundary
        (.inr (.inr ⟦contractedStart (next F red circle n) R
          (coarsenedFamilyOriginal F red circle n R hR x)⟧)) := by
  rw [surface_boundary_original, surface_boundary_original,
    coarsenedFamilyOriginal_base]
  rcases x with s | (⟨e, a⟩ | ⟨c, a⟩)
  · rfl
  · rfl
  · rfl

/-- The global bijection preserves the original facet on every
contracted piece (BHPW l.478–487, 616–627, 728–740, 774). -/
theorem globalCoarseningEquiv_facet (z : ContractedSegment (next F red circle n) R) :
    (surface F red selected (coarsenedMarks F red circle n R hR selected hwhole)).boundary
        (.inr (.inr ⟦globalCoarseningEquiv F red circle n R hR selected hwhole (.inl z)⟧)) =
      (surface F red circle n).boundary
        (.inr (.inr ⟦contractedStart (next F red circle n) R z⟧)) := by
  obtain ⟨x, rfl⟩ := coarsenedFamilyOriginal_surjective F red circle n R hR z
  simpa only [globalCoarseningEquiv_family] using
    coarsenedFamilyActual_facet F red circle n R hR selected hwhole x

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
