module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCircleCutShift
public import ExoticS4.Lib.Gl2.Blanchet.MarkedRemarkingFacets
public import ExoticS4.Lib.Gl2.Blanchet.PartialSewingRelabeling

/-!
# Actual sewing after changing regular circle cuts

Changing the chosen initial piece of a marked regular circle changes
neither the specified closed sewing intervals nor the sewn boundary
permutation up to conjugacy. The connected facets, original attachments
and componentwise Euler characteristic are retained
(BHPW l.597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red) (k : UnselectedCircle red D.circleLeft → ℕ)

/-- The new selected occurrences under an independent cut shift on
each first-side regular circle (BHPW l.616–620). -/
def cutShiftIntervals : D.Interval ↪ RegularPiece F red D.circleLeft D.marksLeft :=
  D.intervalLeft.trans (circleCutShiftPiece F red D.circleLeft D.marksLeft k).toEmbedding

/-- Actual cut shifts retain disjointness of the original closed
selected intervals, including cyclic last-to-first continuation
(BHPW l.616–620). -/
theorem cutShiftIntervals_separated (a b : D.Interval) :
    next F red D.circleLeft D.marksLeft (D.cutShiftIntervals k a).val ≠
      (D.cutShiftIntervals k b).val := by
  intro h
  exact D.separatedLeft a b ((circleCutShift F red D.circleLeft D.marksLeft k).injective
    ((circleCutShift_next F red D.circleLeft D.marksLeft k (D.intervalLeft a).val).trans h))

/-- The actual first-side re-cut sewing, retaining every original
whole circle and both original selected interval labels (BHPW l.616–620). -/
def shiftCircleCuts : MarkedSewing F G red :=
  D.remarkLeft D.marksLeft (D.cutShiftIntervals k) (D.cutShiftIntervals_separated k)

/-- The original regular component of each selected interval is unchanged
(BHPW l.616–620). -/
theorem shiftCircleCuts_component (i : D.Interval) :
    (regularPieceEquiv F red D.circleLeft D.marksLeft
      (D.cutShiftIntervals k i)).1 =
      (regularPieceEquiv F red D.circleLeft D.marksLeft (D.intervalLeft i)).1 :=
  circleCutShiftPiece_component F red D.circleLeft D.marksLeft k (D.intervalLeft i)

/-- Every original first-side endpoint label is retained after a circle
cut shift (BHPW Figure 1, l.478–487, l.616–620). -/
theorem shiftCircleCuts_endpoint (i : D.Interval) (b : Bool) :
    (D.shiftCircleCuts k).endpointLeft i b = D.endpointLeft i b :=
  circleCutShiftPiece_endpoint F red D.circleLeft D.marksLeft k (D.intervalLeft i) b

/-- The actual connected-facet bijection for the re-cut sewing
(BHPW l.597–620). -/
def shiftCircleCutsFacetEquiv : D.Facet ≃ (D.shiftCircleCuts k).Facet :=
  D.remarkLeftFacetEquiv D.marksLeft (D.cutShiftIntervals k)
    (D.cutShiftIntervals_separated k) (D.shiftCircleCuts_component k)

/-- Every original facet has its original class in the re-cut sewing
(BHPW l.597–620). -/
@[simp] theorem shiftCircleCutsFacetEquiv_class
    (v : (F.surface red).Component ⊕ (G.surface red).Component) :
    D.shiftCircleCutsFacetEquiv k (D.facetClass v) =
      (D.shiftCircleCuts k).facetClass v :=
  D.remarkLeftFacetEquiv_class D.marksLeft (D.cutShiftIntervals k)
    (D.cutShiftIntervals_separated k) (D.shiftCircleCuts_component k) v

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance circleCutSewingFintype1 : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite first-side marked pieces (BHPW l.616–620). -/
local instance circleCutSewingFintype2 : Fintype (Segment F red D.circleLeft D.marksLeft) :=
  Fintype.ofFinite _
/-- Finite second-side marked pieces (BHPW l.616–620). -/
local instance circleCutSewingFintype3 : Fintype (Segment G red D.circleRight D.marksRight) :=
  Fintype.ofFinite _

/-- Circle cut shifts preserve the exact componentwise Euler characteristic
of the actual sewn surface (BHPW l.597–620). -/
theorem shiftCircleCuts_eulerChar (K : D.Facet) :
    D.sewnSurface.toNilPreFoam.eulerChar K =
      (D.shiftCircleCuts k).sewnSurface.toNilPreFoam.eulerChar
        (D.shiftCircleCutsFacetEquiv k K) :=
  D.remarkLeft_eulerChar D.marksLeft (D.cutShiftIntervals k)
    (D.cutShiftIntervals_separated k) (D.shiftCircleCuts_component k) K

/-- The interval embedding in the re-cut sewing is the actual original
embedding followed by the cut shift (BHPW l.616–620). -/
theorem shiftCircleCuts_leftPiece : (D.shiftCircleCuts k).leftPiece =
    D.leftPiece.trans (circleCutShift F red D.circleLeft D.marksLeft k).toEmbedding := by
  ext1 i
  rfl

/-- Changing circle cuts conjugates the actual sewn boundary permutation
(BHPW l.597–620). -/
theorem shiftCircleCuts_next
    (x : Segment F red D.circleLeft D.marksLeft ⊕
      Segment G red D.circleRight D.marksRight) :
    (Equiv.sumCongr (circleCutShift F red D.circleLeft D.marksLeft k) (Equiv.refl _))
      (D.sewnNext x) = (D.shiftCircleCuts k).sewnNext
        ((Equiv.sumCongr (circleCutShift F red D.circleLeft D.marksLeft k) (Equiv.refl _)) x) := by
  convert PartialSewing.next_relabel D.leftPiece D.rightPiece
      (circleCutShift F red D.circleLeft D.marksLeft k) (Equiv.refl _)
      (next F red D.circleLeft D.marksLeft) (next G red D.circleRight D.marksRight)
      (next F red D.circleLeft D.marksLeft) (next G red D.circleRight D.marksRight)
      (circleCutShift_next F red D.circleLeft D.marksLeft k) (fun _ => rfl) x using 1
  simp only [sewnNext, D.shiftCircleCuts_leftPiece k, Equiv.refl_toEmbedding,
    Function.Embedding.trans_refl]
  rfl

end ExoticS4.Gl2.Blanchet.MarkedSewing
