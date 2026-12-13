module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedUntouchedCircles

/-!
# Actual facet attachments of untouched circles

The untouched circle construction preserves the original cut-facet
attachment through the sewn facet quotient
(BHPW (2.19), l.616–620, (2.23), l.728–740; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)

/-- Ordered sides are finite (BHPW Figure 1, l.478–487). -/
local instance untouchedAttachmentSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- First-input corners are finite (BHPW l.616–620). -/
local instance untouchedAttachmentLeftFintype : Fintype (F.intervals.Segment red) :=
  Fintype.ofFinite _
/-- Second-input corners are finite (BHPW l.616–620). -/
local instance untouchedAttachmentRightFintype : Fintype (G.intervals.Segment red) :=
  Fintype.ofFinite _

/-- A retained first-input regular piece attaches to the actual sewn
image of its original marked cut facet (BHPW l.616–620, 728–740). -/
theorem residualLeft_facet
    (x : {x : RegularPiece F red D.circleLeft D.marksLeft // x ∉ Set.range D.intervalLeft}) :
    D.remainingFacet (D.residualLeft x).val = D.facetClass
      (.inl (D.leftSurface.boundary (.inr (.inr ⟦x.val.val⟧)))) := by
  rw [remainingFacet, D.remainingSurface_boundary]
  rfl

/-- A retained second-input piece has the corresponding sewn facet
attachment (BHPW l.616–620, 728–740). -/
theorem residualRight_facet
    (x : {x : RegularPiece G red D.circleRight D.marksRight // x ∉ Set.range D.intervalRight}) :
    D.remainingFacet (D.residualRight x).val = D.facetClass
      (.inr (D.rightSurface.boundary (.inr (.inr ⟦x.val.val⟧)))) := by
  rw [remainingFacet, D.remainingSurface_boundary]
  rfl

/-- The untouched circle families are finite (BHPW l.616–620). -/
local instance untouchedAttachmentLeftCircleFintype : Fintype D.UntouchedLeftCircle :=
  Fintype.ofFinite _
/-- The second untouched circle family is finite (BHPW l.616–620). -/
local instance untouchedAttachmentRightCircleFintype : Fintype D.UntouchedRightCircle :=
  Fintype.ofFinite _

/-- Each untouched original circle retains its actual original
cut-facet attachment in the sewn facet quotient (BHPW l.616–620, 728–740). -/
def untouchedFacet : D.UntouchedLeftCircle ⊕ D.UntouchedRightCircle → D.Facet :=
  Sum.elim
    (fun c => D.facetClass (.inl ((F.surface red).boundary (.inr (.inl c.val.val)))))
    (fun c => D.facetClass (.inr ((G.surface red).boundary (.inr (.inl c.val.val)))))

/-- Every marked piece of an untouched circle has its prescribed
original sewn facet attachment (BHPW l.616–620, 728–740). -/
theorem untouchedPiece_facet (x : D.UntouchedPiece) :
    D.remainingFacet (D.untouchedPiece x).val =
      D.untouchedFacet (D.untouchedCycleEquiv ⟦x⟧) := by
  simp only [untouchedCycleEquiv, Equiv.trans_apply]
  cases x with
  | inl x =>
    simp only [Equiv.Perm.sameCycleQuotientSumCongrEquiv_mk_inl,
      Equiv.sumCongr_apply, Sum.map_inl, circlePieceCycles_mk]
    exact (D.residualLeft_facet _).trans
      (congrArg (D.facetClass ∘ Sum.inl)
        (surface_boundary_circle_piece F red D.circleLeft D.marksLeft x.1.val x.2))
  | inr x =>
    simp only [Equiv.Perm.sameCycleQuotientSumCongrEquiv_mk_inr,
      Equiv.sumCongr_apply, Sum.map_inr, circlePieceCycles_mk]
    exact (D.residualRight_facet _).trans
      (congrArg (D.facetClass ∘ Sum.inr)
        (surface_boundary_circle_piece G red D.circleRight D.marksRight x.1.val x.2))

/-- Whole-circle transport preserves the actual regular-circle facet
attachment. No attachment comparison is assumed (BHPW l.616–620, 728–740). -/
theorem untouchedCircles_facet (c : D.UntouchedLeftCircle ⊕ D.UntouchedRightCircle) :
    D.regularCircleFacet (D.untouchedCircles c) = D.untouchedFacet c := by
  have he := RegularContinuation.embeddedCircles_attachment D.untouchedNext D.remainingNext
    D.IsRegular D.untouchedPiece D.untouchedPiece_next D.remainingFacet D.remainingFacet_next
    (D.untouchedCycleEquiv.symm c)
  refine he.trans ?_
  generalize hc : D.untouchedCycleEquiv.symm c = d
  have hc' : D.untouchedCycleEquiv d = c := ((Equiv.symm_apply_eq _).mp hc).symm
  rw [← hc']
  induction d using Quotient.inductionOn with
  | h x => exact D.untouchedPiece_facet x

end ExoticS4.Gl2.Blanchet.MarkedSewing
