module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlattenSurfaces
public import ExoticS4.Lib.Gl2.Blanchet.MarkedWebPrefoam

/-!
# Common open-web flags and binding incidence after flattening

Flattening both colors on both inputs retains all common cyclic flags,
regular ports, oriented binding endpoints and continued ordered sides.
The attached sewn facets are compared by the constructed component
bijection (BHPW Figure 1, l.478–487, (2.19), l.597–620;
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

/-- Construct the actual common open-web sewing in both flattened
input markings, with all original cyclic flags and regular ports
(BHPW Figure 1, l.478–487, l.597–620). -/
def flatten : MarkedWebSewing F G where
  sewing red := (D.sewing red).flatten (m red) (n red) (hm red) (hn red)
  Vertex := D.Vertex
  vertexLeft := D.vertexLeft
  vertexRight := D.vertexRight
  ends := D.ends
  ends_left v k := (firstFlattenPiece_endpoint F _ _ _ _ _ (hm _ _) _).trans (D.ends_left v k)
  ends_right v k := (firstFlattenPiece_endpoint G _ _ _ _ _ (hn _ _) _).trans (D.ends_right v k)
  ports_left p hp := (firstFlattenPiece_endpoint F _ _ _ _ _ (hm _ _) _).trans (D.ports_left p hp)
  ports_right p hp := (firstFlattenPiece_endpoint G _ _ _ _ _ (hn _ _) _).trans (D.ports_right p hp)

/-- Common regular boundary ports retain their exact original labels
(BHPW (2.19), l.616–620). -/
def flattenPortEquiv : D.Port ≃ (D.flatten m n hm hn).Port := Equiv.refl _

/-- Original continued bindings retain their exact components and
oriented endpoints (BHPW Figure 1, l.478–487, l.597–620). -/
def flattenBindingEquiv : D.ContinuedBinding ≃ (D.flatten m n hm hn).ContinuedBinding :=
  Equiv.refl _

/-- Each original binding interval retains its actual continued
component (BHPW Figure 1, l.478–487, l.597–620). -/
@[simp] theorem flattenBindingEquiv_class (i : F.intervals.Interval ⊕ G.intervals.Interval) :
    D.flattenBindingEquiv m n hm hn (D.bindingClass i) =
      (D.flatten m n hm hn).bindingClass i := rfl

/-- The original common cyclic slots retain ordered blue-side
compatibility after flattening (BHPW Figure 1, l.478–487). -/
theorem flatten_compatible (h : D.Compatible) : (D.flatten m n hm hn).Compatible := h

/-- Every continued binding side keeps its actual sewn facet attachment,
including the order of both blue sides (BHPW Figure 1, l.478–487). -/
theorem flatten_continuedAttachment (h : D.Compatible) (red : Bool) (s : FacetSide red)
    (c : D.ContinuedBinding) :
    (D.sewing red).flattenFacetEquiv (m red) (n red) (hm red) (hn red)
      (D.continuedAttachment h red s c) =
      (D.flatten m n hm hn).continuedAttachment (D.flatten_compatible m n hm hn h) red s
        (D.flattenBindingEquiv m n hm hn c) := by
  induction c using Quot.inductionOn with
  | h i =>
    cases i <;> exact (D.sewing red).flattenFacetEquiv_class (m red) (n red) (hm red) (hn red) _

/-- Every old or continued ordered binding side retains its attached
sewn facet under flattening (BHPW Figure 1, l.478–487, l.597–620). -/
theorem flatten_bindingAttachment (h : D.Compatible) (red : Bool)
    (b : D.Binding × FacetSide red) :
    (D.sewing red).flattenFacetEquiv (m red) (n red) (hm red) (hn red)
      (D.bindingAttachment h red b) =
      (D.flatten m n hm hn).bindingAttachment (D.flatten_compatible m n hm hn h) red b := by
  rcases b with ⟨b | b | c, s⟩
  · exact (D.sewing red).flattenFacetEquiv_class (m red) (n red) (hm red) (hn red) _
  · exact (D.sewing red).flattenFacetEquiv_class (m red) (n red) (hm red) (hn red) _
  · exact D.flatten_continuedAttachment m n hm hn h red s c

/-- Use the actual output boundary indexing (BHPW l.478–487, l.616–627). -/
local instance flattenWebOutputBoundaryFintype (E : MarkedWebSewing F G) (red : Bool) :
    Fintype ((E.outputCorners red).Boundary E.CompositeBindingCircle) :=
  (E.outputCorners red).instFintypeBoundaryOfFinite _

/-- Use the constructed prefoam's actual boundary indexing
(BHPW l.478–487, l.616–627). -/
local instance flattenWebPrefoamBoundaryFintype (E : MarkedWebSewing F G)
    (h : E.Compatible) (red : Bool) :
    Fintype (((E.webPrefoam h).corners red).Boundary (E.webPrefoam h).BindingCircle) :=
  ((E.webPrefoam h).corners red).instFintypeBoundaryOfFinite _

/-- Every actual output corner at an ordered continued interval side
retains its attached facet. This compares actual corner-circle classes,
without assuming a corner-cycle bijection (BHPW l.478–487, l.616–627). -/
theorem flatten_outputSurface_cornerSide (h : D.Compatible) (red : Bool)
    (c : D.OpenContinuedBinding) (s : FacetSide red) :
    (D.sewing red).flattenFacetEquiv (m red) (n red) (hm red) (hn red)
      ((D.outputSurface red h).boundary (.inr (.inr ⟦Sum.inl (c, s)⟧))) =
      ((D.flatten m n hm hn).outputSurface red (D.flatten_compatible m n hm hn h)).boundary
        (.inr (.inr ⟦Sum.inl (c, s)⟧)) :=
  (congrArg ((D.sewing red).flattenFacetEquiv (m red) (n red) (hm red) (hn red))
    (D.outputSurface_cornerSide h red c s)).trans
      ((D.flatten_continuedAttachment m n hm hn h red s c.val).trans
        ((D.flatten m n hm hn).outputSurface_cornerSide
          (D.flatten_compatible m n hm hn h) red c s).symm)

/-- Every independently constructed output facet genus agrees after
flattening both input markings (BHPW l.597–620). -/
theorem flatten_webPrefoam_genus (h : D.Compatible) (red : Bool)
    (K : (D.sewing red).Facet) :
    ((D.webPrefoam h).surface red).genus K =
      (((D.flatten m n hm hn).webPrefoam (D.flatten_compatible m n hm hn h)).surface red).genus
        ((D.sewing red).flattenFacetEquiv (m red) (n red) (hm red) (hn red) K) :=
  (D.sewing red).flatten_genus (m red) (n red) (hm red) (hn red) K

/-- Every actual output blue-facet dot count agrees after flattening
both input markings (BHPW l.458–464, l.597–620). -/
theorem flatten_webPrefoam_dots (h : D.Compatible) (K : (D.sewing false).Facet) :
    (D.webPrefoam h).dots K =
      ((D.flatten m n hm hn).webPrefoam (D.flatten_compatible m n hm hn h)).dots
        ((D.sewing false).flattenFacetEquiv (m false) (n false) (hm false) (hn false) K) :=
  (D.sewing false).flatten_dots (m false) (n false) (hm false) (hn false) K

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
