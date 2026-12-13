module

public import ExoticS4.Lib.Gl2.Blanchet.BindingIntervalStates

/-!
# Contracting internal circular bindings before interval sewing

A boundary state retains the interval matching and corner cycles, while
contracting every internal circular binding by its ordered Blanchet pairing.
Thus internal binding circles are absent from both the boundary state
indices and its elementary interval-sewing matrix
(BHPW l.458–487, 728–747; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra

namespace WebCutBoundary

variable {W : BicoloredWeb}

/-- The cut boundary visible after contracting internal circular
bindings. Binding intervals and their actual corner cycles remain
(BHPW l.458–487, 728–747). -/
abbrev external (B : WebCutBoundary W) : WebCutBoundary W where
  intervals := B.intervals
  BindingCircle := Empty
  corners := B.corners

/-- Restrict a blue basis assignment to the external circles and corner
cycles. There are no internal binding indices left
(BHPW l.458–487, 728–747). -/
def externalIndex (B : WebCutBoundary W) (i : B.BlueIndex) : B.external.BlueIndex :=
  Sum.elim (fun b => b.1.elim) (fun b => i (.inr b))

/-- The ordered contraction of all original circular bindings, retaining
both blue sides (BHPW Figure 1, l.478–487, (2.23), l.728–747). -/
def bindingWeight (R : Type*) [CommRing R] (B : WebCutBoundary W)
    (i : B.BlueIndex) : Coeff R :=
  ∏ s : B.BindingCircle,
    seam R (RankTwo.basis R (i (.inl (s, (0 : Fin 2)))))
      (RankTwo.basis R (i (.inl (s, (1 : Fin 2))))) 1

variable (R : Type*) [CommRing R]

/-- Contract the internal circular bindings in a tensor state. This
linear map uses no closing prefoam and no interval sewing evaluation
(BHPW (2.23), l.728–747). -/
def contractCircularBindings (B : WebCutBoundary W) :
    B.State R →ₗ[Coeff R] B.external.State R :=
  Finsupp.lift _ _ _ fun i =>
    Finsupp.single (B.externalIndex i) (B.bindingWeight R i)

/-- On each tensor basis vector, the actual binding pairing supplies
the coefficient of the restricted external assignment
(BHPW (2.23), l.728–747). -/
@[simp] theorem contractCircularBindings_single (B : WebCutBoundary W)
    (i : B.BlueIndex) (a : Coeff R) :
    B.contractCircularBindings R (Finsupp.single i a) =
      Finsupp.single (B.externalIndex i) (a * B.bindingWeight R i) := by
  simp [contractCircularBindings, Finsupp.lift_apply, Finsupp.sum_single_index,
    Finsupp.smul_single, smul_eq_mul]

/-- With no internal circles, restriction preserves the whole assignment
(BHPW l.458–487, 728–747). -/
@[simp] theorem externalIndex_external (B : WebCutBoundary W)
    (i : B.external.BlueIndex) : B.external.externalIndex i = i := by
  funext b
  rcases b with ⟨b, s⟩ | b
  · exact b.elim
  · rfl

/-- There is no binding coefficient to insert when every internal
circle has already been contracted (BHPW l.728–747). -/
@[simp] theorem bindingWeight_external (B : WebCutBoundary W)
    (i : B.external.BlueIndex) : B.external.bindingWeight R i = 1 := by
  simp [bindingWeight]

/-- Internal circular bindings do not change the ordered corner
compatibility needed for interval sewing (BHPW Figure 1, l.478–487). -/
theorem compatible_external_iff (B C : WebCutBoundary W) :
    B.external.Compatible C.external ↔ B.Compatible C := Iff.rfl

end WebCutBoundary

namespace WebPrefoam

variable {W : BicoloredWeb} (R : Type*) [CommRing R]

/-- The independently assigned boundary state contracts the circular
bindings of the cut state. Its indices contain only vertex-free external
blue circles and blue corner cycles. The red surface state and all
internal binding signs are included in its coefficients
(BHPW l.458–487, 710–714, 728–747). -/
def boundaryState (F : WebPrefoam W) :
    (WebCutBoundary.ofPrefoam F).external.State R :=
  (WebCutBoundary.ofPrefoam F).contractCircularBindings R (cutState R F)

/-- Elementary interval prefoams without internal circular bindings
have precisely the independent boundary basis states
(BHPW l.458–487, 710–747). -/
@[simp] theorem boundaryState_elementary (B : WebCutBoundary W)
    (i : B.external.BlueIndex) :
    boundaryState R (B.external.elementary i) = Finsupp.single i 1 := by
  change B.external.contractCircularBindings R (cutState R (B.external.elementary i)) = _
  rw [cutState_elementary, WebCutBoundary.contractCircularBindings_single]
  simp

/-- The interval sewing matrix on boundary states contains no internal
circular binding of either original piece. Both original sets have
already been contracted in their respective boundary states
(BHPW l.458–487, 597–627, 728–747). -/
def boundaryStatePairing (F G : WebPrefoam W) (h : F.BlueCornersCompatible G) :
    (WebCutBoundary.ofPrefoam F).external.State R →ₗ[Coeff R]
      (WebCutBoundary.ofPrefoam G).external.State R →ₗ[Coeff R] Coeff R :=
  WebCutBoundary.pairing R
    ((WebCutBoundary.compatible_external_iff _ _).mpr
      ((cutBoundary_compatible_iff F G).mpr h))

/-- Independently evaluated elementary boundary states pair to the
actual closed interval sewing, after all circular bindings have been
removed from the boundary incidence
(BHPW l.458–487, 597–627, 728–747). -/
theorem closedWebComposite_elementary_eval_boundaryPairing
    {B C : WebCutBoundary W} (h : B.external.Compatible C.external)
    (i : B.external.BlueIndex) (j : C.external.BlueIndex) :
    ((B.external.elementary i).closedWebComposite (C.external.elementary j)
      (WebCutBoundary.compatible_elementary h i j)).eval R =
      boundaryStatePairing R (B.external.elementary i) (C.external.elementary j)
        (WebCutBoundary.compatible_elementary h i j)
        (boundaryState R (B.external.elementary i))
        (boundaryState R (C.external.elementary j)) := by
  simp [boundaryStatePairing]

end WebPrefoam
end ExoticS4.Gl2.Blanchet
