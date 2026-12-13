module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedOutputWeb
public import ExoticS4.Lib.Gl2.Blanchet.AlternatingBoundaryCycles

/-!
# Full output corner comparison for marked open-web sewing

The actual output corners are compared with the sewn cut-boundary
circles, including every new regular circle and every ordered side of
a newly closed binding. Reindexing retains the same actual sewn facets
(BHPW Figure 1, l.478–487, 597–627, 728–740; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- Finite ordered sides (BHPW Figure 1, l.478–487). -/
local instance outputSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite first marked boundary (BHPW l.616–620). -/
local instance outputLeftFintype : Fintype (WebPrefoam.MarkedBoundary.Segment F red
    (D.sewing red).circleLeft (D.sewing red).marksLeft) := Fintype.ofFinite _
/-- Finite second marked boundary (BHPW l.616–620). -/
local instance outputRightFintype : Fintype (WebPrefoam.MarkedBoundary.Segment G red
    (D.sewing red).circleRight (D.sewing red).marksRight) := Fintype.ofFinite _
/-- Finite regular boundary circles (BHPW l.616–620). -/
local instance outputRegularBoundaryFintype : Fintype (D.sewing red).RegularBoundary :=
  Fintype.ofFinite _

/-- The two-step output corner permutation follows the actual regular
intervals between continued ordered sides (BHPW l.478–487, 616–620). -/
theorem outputSideNext_eq :
    AlternatingBoundary.sideNext (D.outputEdgeAfterEquiv red)
      (D.outputEdgeBeforeEquiv red).symm = D.regularSideEndpoints red := by
  apply Equiv.ext
  intro s
  simp only [AlternatingBoundary.sideNext, outputEdgeAfterEquiv,
    outputEdgeBeforeEquiv, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply, regularSideEndpoints, Equiv.trans_apply]

/-- The actual alternating output corner circles are exactly the
cycles of actual continued regular intervals between ordered sides
(BHPW Figure 1, l.478–487, 616–620). -/
def outputCornerCycleEquiv :
    (D.outputCorners red).Circle ≃ BoundaryCycles (D.regularSideEndpoints red) :=
  (AlternatingBoundary.circleEquiv (D.outputEdgeAfterEquiv red)
    (D.outputEdgeBeforeEquiv red).symm).trans
      (Quotient.congr (Equiv.refl _) (fun _ _ => by rw [D.outputSideNext_eq]; rfl))

/-- Each output binding side represents its actual continued-side
cycle (BHPW Figure 1, l.478–487). -/
@[simp] theorem outputCornerCycleEquiv_side (s : D.OpenContinuedBinding × FacetSide red) :
    D.outputCornerCycleEquiv red ⟦Sum.inl s⟧ = ⟦s⟧ := rfl

/-- Circular continued bindings are finite (BHPW l.478–487, 728–740). -/
local instance outputBindingCircleFintype : Fintype D.CompositeBindingCircle := Fintype.ofFinite _
/-- Use the boundary indexing of the output prefoam itself
(BHPW l.478–487, 616–620). -/
local instance outputBoundaryFintype :
    Fintype ((D.outputCorners red).Boundary D.CompositeBindingCircle) :=
  (D.outputCorners red).instFintypeBoundaryOfFinite D.CompositeBindingCircle

/-- All actual output boundary circles, regrouped into old ordered
circular bindings, contracted binding cycles, and regular circles
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
def outputBoundaryPartition :
    (D.outputCorners red).Boundary D.CompositeBindingCircle ≃
      ((F.BindingCircle × FacetSide red) ⊕ (G.BindingCircle × FacetSide red)) ⊕
        (D.ContractedBoundaryCycle red ⊕ (D.sewing red).RegularCircle) where
  toFun x := match x with
    | .inl (.inl b, s) => .inl (.inl (b, s))
    | .inl (.inr (.inl b), s) => .inl (.inr (b, s))
    | .inl (.inr (.inr c), s) => .inr (.inl (.inl (c, s)))
    | .inr (.inl c) => .inr (.inr (D.outputCircleEquiv red c))
    | .inr (.inr c) => .inr (.inl (.inr (D.outputCornerCycleEquiv red c)))
  invFun x := match x with
    | .inl (.inl (b, s)) => .inl (.inl b, s)
    | .inl (.inr (b, s)) => .inl (.inr (.inl b), s)
    | .inr (.inl (.inl (c, s))) => .inl (.inr (.inr c), s)
    | .inr (.inr c) => .inr (.inl ((D.outputCircleEquiv red).symm c))
    | .inr (.inl (.inr c)) => .inr (.inr ((D.outputCornerCycleEquiv red).symm c))
  left_inv x := by
    rcases x with ⟨(b | b | c), s⟩ | (c | c)
    all_goals simp only [Equiv.symm_apply_apply]
  right_inv x := by
    rcases x with (⟨b, s⟩ | ⟨b, s⟩) | ((⟨c, s⟩ | c) | c)
    all_goals simp only [Equiv.apply_symm_apply]

/-- The full output boundary comparison retains all actual cut-boundary
circles, including closed bindings and regular circles. Only local
ordered blue-side compatibility is required
(BHPW Figure 1, l.478–487, 597–627, 728–740; F l.1213–1219). -/
def outputBoundaryEquiv (h : D.Compatible) :
    (D.outputCorners red).Boundary D.CompositeBindingCircle ≃ (D.sewing red).RegularBoundary :=
  (D.outputBoundaryPartition red).trans
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr (D.bindingCycleEquiv red h).symm (Equiv.refl _)))

/-- The actual sewn cut surface with its output web and binding
boundary circles, retaining connected facets and genera
(BHPW Figure 1, l.478–487, 597–627, 728–740). -/
def outputSurface (h : D.Compatible) :
    FacetSurface ((D.outputCorners red).Boundary D.CompositeBindingCircle) :=
  (D.sewing red).regularSurface.reindexBoundary (D.outputBoundaryEquiv red h)

/-- Every actual sewn facet genus is retained by the full output
comparison (BHPW (2.18)–(2.19), l.597–620). -/
@[simp] theorem outputSurface_genus (h : D.Compatible) (K : (D.sewing red).Facet) :
    (D.outputSurface red h).genus K = (D.sewing red).sewnSurface.genus K := rfl

/-- The output counts exactly the boundary circles of each actual sewn
facet (BHPW l.478–487, 597–627, 728–740). -/
theorem outputSurface_boundaryCount (h : D.Compatible) (K : (D.sewing red).Facet) :
    (D.outputSurface red h).boundaryCount K = (D.sewing red).sewnSurface.boundaryCount K :=
  ((D.sewing red).regularSurface.reindexBoundary_boundaryCount
    (D.outputBoundaryEquiv red h) K).trans ((D.sewing red).regularSurface_boundaryCount K)

/-- The full output comparison preserves the exact componentwise Euler
characteristic of the constructed sewn surfaces (BHPW l.597–620). -/
theorem outputSurface_eulerChar (h : D.Compatible) (K : (D.sewing red).Facet) :
    (D.outputSurface red h).toNilPreFoam.eulerChar K =
      (D.sewing red).sewnSurface.toNilPreFoam.eulerChar K :=
  ((D.sewing red).regularSurface.reindexBoundary_eulerChar
    (D.outputBoundaryEquiv red h) K).trans ((D.sewing red).regularSurface_eulerChar K)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
