module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlattenOutputCorners

/-!
# Full output prefoam invariance under flattening

The actual output incidence isomorphism preserves every cut-facet
attachment, the independently computed genera and the blue dots.
This completes the extra-subdivision flattening comparison; arbitrary
independent endpoint refinements remain a separate construction
(BHPW Figure 1, l.478–487, 597–620, 728–740;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)
  (m : (red : Bool) → RegularPiece F red (D.sewing red).circleLeft
    (D.sewing red).marksLeft → ℕ)
  (n : (red : Bool) → RegularPiece G red (D.sewing red).circleRight
    (D.sewing red).marksRight → ℕ)
  (hm : ∀ red i, m red ((D.sewing red).intervalLeft i) = 0)
  (hn : ∀ red i, n red ((D.sewing red).intervalRight i) = 0)

/-- Every output corner cycle meets an actual ordered open binding
side (BHPW Figure 1, l.478–487, 616–627). -/
theorem outputCornerCircle_exists_side (red : Bool) (c : (D.outputCorners red).Circle) :
    ∃ s : D.OpenContinuedBinding × FacetSide red, c = ⟦Sum.inl s⟧ := by
  induction c using Quotient.inductionOn with
  | h a =>
    cases a with
    | inl s => exact ⟨s, rfl⟩
    | inr e => exact ⟨(D.outputEdgeBeforeEquiv red).symm e,
        ((D.outputCorners red).circle_next (.inr e)).symm⟩

/-- The incidence comparison's actual colored-circle map is the
constructed maximal regular component comparison (BHPW l.430–432, 616–620). -/
theorem flatten_outputCircleEquiv (h : D.Compatible) (red : Bool) (c : D.outputWeb.CircleOf red) :
    (D.flatten m n hm hn).outputCircleEquiv red
      ((D.flattenOutputIncidenceIso m n hm hn h).circle red c) =
    ((D.sewing red).flattenRegularCircleEquiv (m red) (n red) (hm red) (hn red)).symm
      (D.outputCircleEquiv red c) := by
  rcases c with ⟨⟨r, c⟩, hr⟩
  cases hr
  rfl

/-- The output prefoam uses its actual finite boundary indexing
(BHPW l.478–487, 616–627). -/
local instance flattenFullPrefoamBoundaryFintype (E : MarkedWebSewing F G)
    (h : E.Compatible) (red : Bool) :
    Fintype (((E.webPrefoam h).corners red).Boundary (E.webPrefoam h).BindingCircle) :=
  ((E.webPrefoam h).corners red).instFintypeBoundaryOfFinite _

/-- The output surface uses its actual finite boundary indexing
(BHPW l.478–487, 616–627). -/
local instance flattenFullOutputBoundaryFintype (E : MarkedWebSewing F G) (red : Bool) :
    Fintype ((E.outputCorners red).Boundary E.CompositeBindingCircle) :=
  (E.outputCorners red).instFintypeBoundaryOfFinite _

/-- Every actual output cut-boundary attachment is retained by the
constructed full incidence isomorphism (BHPW l.478–487, 616–627, 728–740). -/
theorem flatten_outputAttachment (h : D.Compatible) (red : Bool)
    (b : ((D.webPrefoam h).corners red).Boundary (D.webPrefoam h).BindingCircle) :
    (D.sewing red).flattenFacetEquiv (m red) (n red) (hm red) (hn red)
      (((D.webPrefoam h).surface red).boundary b) =
    ((D.flatten m n hm hn).outputSurface red (D.flatten_compatible m n hm hn h)).boundary
      ((D.flattenOutputIncidenceIso m n hm hn h).boundary red b) := by
  rcases b with ⟨b, s⟩ | c | c
  · rcases b with b | b | c
    · exact (D.sewing red).flattenFacetEquiv_class (m red) (n red) (hm red) (hn red) _
    · exact (D.sewing red).flattenFacetEquiv_class (m red) (n red) (hm red) (hn red) _
    · exact (congrArg ((D.sewing red).flattenFacetEquiv (m red) (n red) (hm red) (hn red))
        (D.outputSurface_bindingClosed h red c s)).trans
        ((D.flatten_continuedAttachment m n hm hn h red s c.val).trans
          ((D.flatten m n hm hn).outputSurface_bindingClosed
            (D.flatten_compatible m n hm hn h) red c s).symm)
  · have hr := (D.sewing red).flatten_regularCircleFacet (m red) (n red) (hm red) (hn red)
      (((D.sewing red).flattenRegularCircleEquiv (m red) (n red) (hm red) (hn red)).symm
        (D.outputCircleEquiv red c))
    simp only [Equiv.apply_symm_apply] at hr
    exact (congrArg ((D.sewing red).flattenFacetEquiv (m red) (n red) (hm red) (hn red))
      (D.outputSurface_regularCircle h red c)).trans
      (hr.trans ((congrArg (((D.flatten m n hm hn).sewing red).regularCircleFacet)
        (D.flatten_outputCircleEquiv m n hm hn h red c)).symm.trans
          ((D.flatten m n hm hn).outputSurface_regularCircle
            (D.flatten_compatible m n hm hn h) red
            ((D.flattenOutputIncidenceIso m n hm hn h).circle red c)).symm))
  · obtain ⟨⟨c, s⟩, rfl⟩ := D.outputCornerCircle_exists_side red c
    exact D.flatten_outputSurface_cornerSide m n hm hn h red c s

/-- Extra regular subdivision followed by flattening gives a full
isomorphism of the actual open output prefoams, retaining cyclic flags,
ordered sides, every cut-facet attachment, genera and blue dots
(BHPW Figure 1, l.478–487, 597–620, 728–740). -/
def flattenWebPrefoamIso (h : D.Compatible) :
    WebPrefoam.Iso (D.webPrefoam h)
      ((D.flatten m n hm hn).webPrefoam (D.flatten_compatible m n hm hn h)) where
  toIncidenceIso := D.flattenOutputIncidenceIso m n hm hn h
  facet red := (D.sewing red).flattenFacetEquiv (m red) (n red) (hm red) (hn red)
  attachment := D.flatten_outputAttachment m n hm hn h
  genus := D.flatten_webPrefoam_genus m n hm hn h
  dots := D.flatten_webPrefoam_dots m n hm hn h

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
