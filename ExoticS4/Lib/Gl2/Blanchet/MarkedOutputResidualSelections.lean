module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedResidualCircleDisjointness

/-!
# Simultaneous interval and whole-circle selections on an open composite

Transport original retained intervals, remove the chosen untouched whole
circles, and retain actual separation and facet attachments. No output
interval embedding or output separation is assumed
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- Original retained intervals give actual output marked intervals
after removing the selected untouched whole circles
(BHPW (2.19), l.616–620). -/
def outputResidualSelection (h : D.Compatible) (red : Bool) {T I : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (ι : I ↪ RegularContinuation.Piece (D.sewing red).IsRegular)
    (hι : ∀ i, D.AvoidsUntouched red κ (ι i)) :
    I ↪ RegularPiece (D.webPrefoam h) red (D.outputCircleSelection red κ)
      (D.outputCircleMarks red κ) :=
  restrictedSelection (D.webPrefoam h) red (D.subdivisionCircle red)
    (D.outputCircleSelection red κ) (D.subdivisionCircle_subset red κ) (D.subdivisionMarks red)
    (D.transportSelection h red ι) (fun i => D.retainedSubdivision_avoids h red κ _ (by
      simpa only [transportSelection, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using hι i))

/-- Simultaneous whole-circle and interval transport preserves interval
separation in the actual restricted output marking
(BHPW (2.19), l.616–620). -/
theorem outputResidualSelection_separated (h : D.Compatible) (red : Bool) {T I : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (ι : I ↪ RegularContinuation.Piece (D.sewing red).IsRegular)
    (hι : ∀ i, D.AvoidsUntouched red κ (ι i))
    (hsep : ∀ a b, (D.sewing red).remainingNext (ι a).val ≠ (ι b).val) (a b : I) :
    next (D.webPrefoam h) red (D.outputCircleSelection red κ) (D.outputCircleMarks red κ)
      (D.outputResidualSelection h red κ ι hι a).val ≠
        (D.outputResidualSelection h red κ ι hι b).val :=
  restrictedSelection_separated (D.webPrefoam h) red (D.subdivisionCircle red)
    (D.outputCircleSelection red κ) (D.subdivisionCircle_subset red κ) (D.subdivisionMarks red)
    (D.transportSelection h red ι) _ (D.transportSelection_separated h red ι hsep) a b

/-- Removing selected whole circles leaves each transported interval's
actual output trivalent endpoint or regular port unchanged
(BHPW l.478–487, 616–620). -/
theorem outputResidualSelection_endpoint (h : D.Compatible) (red : Bool) {T I : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (ι : I ↪ RegularContinuation.Piece (D.sewing red).IsRegular)
    (hι : ∀ i, D.AvoidsUntouched red κ (ι i)) (i : I) (b : Bool) :
    endpoint (D.webPrefoam h) red (D.outputCircleSelection red κ) (D.outputCircleMarks red κ)
        (D.outputResidualSelection h red κ ι hι i) b =
      endpoint (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        (D.transportSelection h red ι i) b :=
  restrictedSelection_endpoint (D.webPrefoam h) red (D.subdivisionCircle red)
    (D.outputCircleSelection red κ) (D.subdivisionCircle_subset red κ) (D.subdivisionMarks red)
    (D.transportSelection h red ι) _ i b

/-- Output ordered sides are finite (BHPW Figure 1, l.478–487). -/
local instance outputResidualSideFintype (red : Bool) : Fintype (FacetSide red) :=
  Fintype.ofFinite _
/-- Output corners are finite (BHPW l.616–620). -/
local instance outputResidualCornerFintype (h : D.Compatible) (red : Bool) :
    Fintype ((D.webPrefoam h).intervals.Segment red) := Fintype.ofFinite _
/-- Output regular circles are finite (BHPW l.616–620). -/
local instance outputResidualCircleFintype (red : Bool) {T : Type}
    (κ : T ↪ D.outputWeb.CircleOf red) : Fintype (UnselectedCircle red κ) := Fintype.ofFinite _

/-- The actual restricted output interval attaches to its original
retained sewn facet (BHPW l.616–620, 728–740). -/
theorem outputResidualSelection_facet (h : D.Compatible) (red : Bool) {T I : Type} [Fintype T]
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (ι : I ↪ RegularContinuation.Piece (D.sewing red).IsRegular)
    (hι : ∀ i, D.AvoidsUntouched red κ (ι i)) (i : I) :
    (surface (D.webPrefoam h) red (D.outputCircleSelection red κ)
      (D.outputCircleMarks red κ)).boundary
        (.inr (.inr ⟦(D.outputResidualSelection h red κ ι hι i).val⟧)) =
      (D.sewing red).remainingFacet (ι i).val := by
  have he := restrictedSelection_facet (D.webPrefoam h) red (D.subdivisionCircle red)
    (D.outputCircleSelection red κ) (D.subdivisionCircle_subset red κ) (D.subdivisionMarks red)
    (D.transportSelection h red ι) (fun j => D.retainedSubdivision_avoids h red κ _ (by
      simpa only [transportSelection, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using hι j)) i
  refine he.trans ((D.retainedSubdivision_facet h red _).symm.trans ?_)
  exact congrArg (fun x => (D.sewing red).remainingFacet x.val)
    ((D.retainedSubdivision h red).apply_symm_apply (ι i))

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
