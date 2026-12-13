module

public import ExoticS4.Lib.Gl2.Blanchet.EndpointRefinementData
public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlattenPrefoam

/-!
# Full open output prefoams under specified endpoint refinements

Construct the extra counts on both inputs and in both colors from actual
endpoint locations. Whenever the original selected intervals survive,
the full output prefoam isomorphism follows from flattening. The computed
markings and selected target occurrences are identified exactly
(BHPW Figure 1, l.478–487, (2.19), l.597–620, 728–740;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {α : Type} [LinearOrder α] {W V : BicoloredWeb}
  {F : WebPrefoam W} {G : WebPrefoam V} (D : MarkedWebSewing F G)
  (L : (red : Bool) → EndpointRefinement α red (D.sewing red).circleLeft
    (D.sewing red).marksLeft)
  (R : (red : Bool) → EndpointRefinement α red (D.sewing red).circleRight
    (D.sewing red).marksRight)
  (hL : ∀ red i, (L red).Preserves F ((D.sewing red).intervalLeft i))
  (hR : ∀ red i, (R red).Preserves G ((D.sewing red).intervalRight i))

/-- The actual marked common-web sewing after the specified endpoint
refinements, including both input boundaries and both colors
(BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
def endpointRefine : MarkedWebSewing F G :=
  D.flatten (fun red => (L red).extra F) (fun red => (R red).extra G)
    (fun red i => (L red).extra_zero F _ (hL red i))
    (fun red i => (R red).extra_zero G _ (hR red i))

/-- The first input's computed marking is exactly the target endpoint
count in each color (BHPW (2.19), l.616–620). -/
theorem endpointRefine_marksLeft (red : Bool) :
    ((D.endpointRefine L R hL hR).sewing red).marksLeft = (L red).marks :=
  (L red).flattenMarks_extra F

/-- The second input's marking is also independently computed from its
actual target endpoint set (BHPW (2.19), l.616–620). -/
theorem endpointRefine_marksRight (red : Bool) :
    ((D.endpointRefine L R hL hR).sewing red).marksRight = (R red).marks :=
  (R red).flattenMarks_extra G

/-- Each selected first-input occurrence is exactly its target endpoint
piece, retaining its original interval label (BHPW l.616–620). -/
theorem endpointRefine_intervalLeft (red : Bool) (i : (D.sewing red).Interval) :
    markingPieceEquiv F red (D.sewing red).circleLeft
      (D.endpointRefine_marksLeft L R hL hR red)
      (((D.endpointRefine L R hL hR).sewing red).intervalLeft i) =
        (L red).targetPiece F ((D.sewing red).intervalLeft i) (hL red i) :=
  (L red).firstFlattenPiece_targetPiece F _ (hL red i)

/-- Each selected second-input occurrence has its exact prescribed
target piece, with the original sewing label (BHPW l.601–603, 616–620). -/
theorem endpointRefine_intervalRight (red : Bool) (i : (D.sewing red).Interval) :
    markingPieceEquiv G red (D.sewing red).circleRight
      (D.endpointRefine_marksRight L R hL hR red)
      (((D.endpointRefine L R hL hR).sewing red).intervalRight i) =
        (R red).targetPiece G ((D.sewing red).intervalRight i) (hR red i) :=
  (R red).firstFlattenPiece_targetPiece G _ (hR red i)

/-- Ordered blue-side compatibility is retained by the actual endpoint
refinement (BHPW Figure 1, l.478–487). -/
theorem endpointRefine_compatible (h : D.Compatible) :
    (D.endpointRefine L R hL hR).Compatible :=
  D.flatten_compatible _ _ _ _ h

/-- Specified endpoint refinements preserve the entire actual open output
prefoam: oriented flags and cyclic slots, ordered binding sides, all
cut-facet attachments, independently computed genera and blue dots
(BHPW Figure 1, l.478–487, 597–620, 728–740). -/
def endpointRefineWebPrefoamIso (h : D.Compatible) :
    WebPrefoam.Iso (D.webPrefoam h)
      ((D.endpointRefine L R hL hR).webPrefoam
        (D.endpointRefine_compatible L R hL hR h)) :=
  D.flattenWebPrefoamIso _ _ _ _ h

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
