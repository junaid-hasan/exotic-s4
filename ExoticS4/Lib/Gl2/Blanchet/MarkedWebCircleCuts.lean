module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCircleCutSurfaces

/-!
# Changing first-side circle cuts in a common open-web sewing

The re-cut interval embeddings retain all original trivalent flags,
their cyclic slots, regular ports and ordered blue-side compatibility.
This constructs a full marked-web sewing; comparison of its maximal
regular output intervals and circles remains separate
(BHPW Figure 1, l.478–487, l.597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)
  (k : (red : Bool) → UnselectedCircle red (D.sewing red).circleLeft → ℕ)

/-- The actual open-web sewing after changing first-side circle cuts
independently on every regular circle of both colors (BHPW l.597–620). -/
def shiftCircleCuts : MarkedWebSewing F G :=
  D.remarkLeft (fun red => (D.sewing red).marksLeft)
    (fun red => (D.sewing red).cutShiftIntervals (k red))
    (fun red => (D.sewing red).cutShiftIntervals_separated (k red))
    (fun red => (D.sewing red).shiftCircleCuts_endpoint (k red))

/-- Ordered blue sides and every common cyclic flag remain compatible
after re-cutting, without an additional incidence hypothesis
(BHPW Figure 1, l.478–487, l.616–620). -/
theorem shiftCircleCuts_compatible (h : D.Compatible) : (D.shiftCircleCuts k).Compatible := h

/-- The original binding continuation is identical after changing only
regular circle cuts (BHPW Figure 1, l.478–487, l.616–620). -/
def shiftCircleCutsBindingEquiv : D.ContinuedBinding ≃ (D.shiftCircleCuts k).ContinuedBinding :=
  Equiv.refl _

/-- Every original binding interval retains its actual continued component
under a change of regular circle cuts (BHPW Figure 1, l.478–487, l.616–620). -/
@[simp] theorem shiftCircleCutsBindingEquiv_class
    (i : F.intervals.Interval ⊕ G.intervals.Interval) :
    D.shiftCircleCutsBindingEquiv k (D.bindingClass i) =
      (D.shiftCircleCuts k).bindingClass i := rfl

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
