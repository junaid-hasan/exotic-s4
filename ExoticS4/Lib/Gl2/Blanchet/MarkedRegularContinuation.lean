module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedWebBindings
public import ExoticS4.Lib.Gl2.Blanchet.RegularContraction

/-!
# Regular continuation in sewn marked foam boundaries

Continue the actual unselected regular pieces of the sewn cut boundary.
Finite trace constructs oriented interval endpoints and retains regular
circles with no trivalent vertices. Suppression gives a proved bijection
of cut-boundary circles, preserving actual sewn facets, genera and dots.
The remaining boundary permutation is on the original ordered binding
sides; identifying its contraction with continued bindings is separate
(BHPW Figure 1, l.458–487, (2.18)–(2.20), l.597–627,
(2.23), l.728–740; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance regularContinuationSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite first-side marked segments (BHPW (2.19), l.616–620). -/
local instance regularContinuationLeftFintype :
    Fintype (Segment F red D.circleLeft D.marksLeft) := Fintype.ofFinite _
/-- Finite second-side marked segments (BHPW (2.19), l.616–620). -/
local instance regularContinuationRightFintype :
    Fintype (Segment G red D.circleRight D.marksRight) := Fintype.ofFinite _

/-- Regularity of an actual retained segment is inherited from its
original marked occurrence. Ordered binding sides are excluded
(BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
def IsRegular (x : D.RemainingSegment) : Prop :=
  Sum.elim (WebPrefoam.MarkedBoundary.IsRegular F red D.circleLeft D.marksLeft)
    (WebPrefoam.MarkedBoundary.IsRegular G red D.circleRight D.marksRight) x.val

/-- The first piece of each maximal oriented regular path in the actual
sewn boundary (BHPW (2.19), l.616–620). -/
abbrev RegularInitial := RegularContinuation.Initial D.remainingNext D.IsRegular

/-- The last piece of each maximal oriented regular path
(BHPW (2.19), l.616–620). -/
abbrev RegularTerminal := RegularContinuation.Terminal D.remainingNext D.IsRegular

/-- Interior pieces of oriented regular paths, including pieces at
suppressed boundary points (BHPW (2.19), l.616–620). -/
abbrev RegularInterior := RegularContinuation.Interior D.remainingNext D.IsRegular

/-- Every maximal regular path has a unique initial and terminal piece;
no termination hypothesis is supplied. Reflection of the second surface
is already part of `remainingNext` (BHPW (2.19)–(2.20), l.616–627). -/
def regularEndpoints : D.RegularInitial ≃ D.RegularTerminal :=
  RegularContinuation.endpoints D.remainingNext D.IsRegular

/-- Actual regular circles, including old circles and new circles
formed through the common boundary points (BHPW l.430–432, 616–620). -/
abbrev RegularCircle := RegularContinuation.Circle D.remainingNext D.IsRegular

/-- Original ordered binding-side pieces after regular contraction
(BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
abbrev BindingPiece := {x : D.RemainingSegment // ¬ D.IsRegular x}

/-- The boundary permutation after contracting maximal regular paths.
It retains original ordered binding sides rather than identifying them
with proposed continued sides (BHPW Figure 1, l.478–487, 616–620). -/
abbrev bindingNext := (RegularContinuation.suppressionNext D.remainingNext D.IsRegular).trace

/-- Every actual cut-boundary circle is either a circle meeting binding
sides after regular contraction or an actual regular circle. No regular
circle is discarded at the common boundary points
(BHPW l.458–487, 616–620, 728–740; F l.1213–1219). -/
def regularBoundaryEquiv : BoundaryCycles D.sewnNext ≃
    BoundaryCycles D.bindingNext ⊕ D.RegularCircle :=
  D.remainingCircleEquiv.trans
    (RegularContinuation.boundaryEquiv D.remainingNext D.IsRegular)

/-- Cut boundaries after regular contraction, with all old circular
binding sides retained separately (BHPW l.458–487, 616–620, 728–740). -/
abbrev RegularBoundary :=
  ((F.BindingCircle × FacetSide red) ⊕ (G.BindingCircle × FacetSide red)) ⊕
    (BoundaryCycles D.bindingNext ⊕ D.RegularCircle)

/-- The contracted cut-boundary circles are finite (BHPW l.616–620). -/
local instance : Fintype D.RegularBoundary := Fintype.ofFinite _

/-- The actual cut-boundary contraction passes over each continued
regular interval to its following binding side. Its endpoint bijection
is therefore compatible with the sewn boundary permutation
(BHPW Figure 1, l.458–487, 616–620, 728–740; F l.1213–1219). -/
theorem regularEndpoints_bindingNext (a : D.RegularInitial) :
    D.bindingNext (RegularContinuation.before D.remainingNext D.IsRegular a) =
      RegularContinuation.after D.remainingNext D.IsRegular (D.regularEndpoints a) :=
  RegularContinuation.bindingNext_before D.remainingNext D.IsRegular a

/-- The actual sewn cut surface after regular contraction, with its
connected facets and constructed genera unchanged
(BHPW (2.18)–(2.19), l.597–620). -/
def regularSurface : FacetSurface D.RegularBoundary :=
  D.sewnSurface.reindexBoundary (Equiv.sumCongr (Equiv.refl _) D.regularBoundaryEquiv.symm)

/-- Regular contraction retains every actual sewn facet genus
(BHPW (2.18)–(2.19), l.597–620). -/
@[simp] theorem regularSurface_genus (K : D.Facet) :
    D.regularSurface.genus K = D.sewnSurface.genus K := rfl

/-- Regular contraction preserves the exact componentwise boundary count,
including every newly closed regular circle (BHPW l.597–620, 728–740). -/
theorem regularSurface_boundaryCount (K : D.Facet) :
    D.regularSurface.boundaryCount K = D.sewnSurface.boundaryCount K :=
  D.sewnSurface.reindexBoundary_boundaryCount
    (Equiv.sumCongr (Equiv.refl _) D.regularBoundaryEquiv.symm) K

/-- Regular contraction preserves the exact sewn Euler characteristic
(BHPW (2.18)–(2.19), l.597–620). -/
theorem regularSurface_eulerChar (K : D.Facet) :
    D.regularSurface.toNilPreFoam.eulerChar K = D.sewnSurface.toNilPreFoam.eulerChar K :=
  D.sewnSurface.reindexBoundary_eulerChar
    (Equiv.sumCongr (Equiv.refl _) D.regularBoundaryEquiv.symm) K

/-- The actual sewn facet of a retained piece, used to attach continued
regular intervals and circles (BHPW l.458–487, 616–620, 728–740). -/
def remainingFacet (x : D.RemainingSegment) : D.Facet :=
  D.remainingSurface.boundary (.inr ⟦x⟧)

/-- Every retained boundary step stays on its actual sewn facet
(BHPW l.458–487, 616–620, 728–740). -/
theorem remainingFacet_next (x : D.RemainingSegment) :
    D.remainingFacet (D.remainingNext x) = D.remainingFacet x :=
  congrArg (fun c => D.remainingSurface.boundary (.inr c))
    (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (f := D.remainingNext) (x := x)))

/-- Every continued regular interval follows only oriented unselected
regular pieces through the common boundary points
(BHPW (2.19), l.616–620; F l.1213–1219). -/
theorem regularEndpoints_path (a : D.RegularInitial) :
    RegularContinuation.Path D.remainingNext D.IsRegular a.val (D.regularEndpoints a).val :=
  RegularContinuation.endpoints_path D.remainingNext D.IsRegular a

/-- The two ends of each continued regular interval have the same
actual sewn facet attachment (BHPW l.458–487, 616–620, 728–740). -/
theorem regularEndpoints_facet (a : D.RegularInitial) :
    D.remainingFacet (D.regularEndpoints a).val.val = D.remainingFacet a.val.val :=
  RegularContinuation.endpoints_preserves D.remainingNext D.IsRegular
    D.remainingFacet D.remainingFacet_next a

/-- The actual attachment of each closed regular component
(BHPW l.430–432, 616–620, 728–740). -/
def regularCircleFacet : D.RegularCircle → D.Facet :=
  RegularContinuation.circleAttachment D.remainingNext D.IsRegular
    D.remainingFacet D.remainingFacet_next

/-- A retained binding-side piece represents its actual contracted
cut-boundary circle (BHPW Figure 1, l.478–487, 616–620). -/
@[simp] theorem regularBoundaryEquiv_binding (x : D.BindingPiece) :
    D.regularBoundaryEquiv ⟦x.val.val⟧ = .inl ⟦x⟧ := by
  simp [regularBoundaryEquiv]

/-- A closed regular piece represents its actual vertex-free regular
circle after sewing (BHPW l.430–432, 616–620). -/
@[simp] theorem regularBoundaryEquiv_loop
    (u : (RegularContinuation.suppressionNext D.remainingNext D.IsRegular).traceLoop) :
    D.regularBoundaryEquiv ⟦u.val.val.val⟧ = .inr ⟦u⟧ := by
  simp [regularBoundaryEquiv]

/-- Every contracted binding-side boundary keeps its original actual
sewn facet (BHPW Figure 1, l.478–487, 616–620, 728–740). -/
theorem regularSurface_boundary_binding (x : D.BindingPiece) :
    D.regularSurface.boundary (.inr (.inl ⟦x⟧)) = D.remainingFacet x.val := by
  change D.sewnSurface.boundary (.inr (D.regularBoundaryEquiv.symm (.inl ⟦x⟧))) = _
  rw [show D.regularBoundaryEquiv.symm (.inl ⟦x⟧) = ⟦x.val.val⟧ from
    (Equiv.symm_apply_eq _).mpr (D.regularBoundaryEquiv_binding x).symm]
  exact (D.remainingSurface_boundary x.val).symm

/-- The regular circle attachment uses each actual regular piece
(BHPW l.430–432, 616–620, 728–740). -/
@[simp] theorem regularCircleFacet_mk
    (u : (RegularContinuation.suppressionNext D.remainingNext D.IsRegular).traceLoop) :
    D.regularCircleFacet ⟦u⟧ = D.remainingFacet u.val.val :=
  RegularContinuation.circleAttachment_mk _ _ _ _ _

/-- The actual sewn surface attaches each regular circle to the facet
computed from its regular pieces (BHPW l.430–432, 616–620, 728–740). -/
theorem regularSurface_boundary_circle (c : D.RegularCircle) :
    D.regularSurface.boundary (.inr (.inr c)) = D.regularCircleFacet c := by
  induction c using Quotient.inductionOn with
  | h u =>
    change D.sewnSurface.boundary (.inr (D.regularBoundaryEquiv.symm (.inr ⟦u⟧))) = _
    rw [show D.regularBoundaryEquiv.symm (.inr ⟦u⟧) = ⟦u.val.val.val⟧ from
      (Equiv.symm_apply_eq _).mpr (D.regularBoundaryEquiv_loop u).symm]
    exact (D.remainingSurface_boundary u.val.val).symm.trans
      (D.regularCircleFacet_mk u).symm

/-- Old first-side circular bindings and their ordered attachments
survive regular contraction (BHPW Figure 1, l.478–487, 728–740). -/
theorem regularSurface_boundary_left (b : F.BindingCircle) (s : FacetSide red) :
    D.regularSurface.boundary (.inl (.inl (b, s))) =
      D.facetClass (.inl ((F.surface red).boundary (.inl (b, s)))) := rfl

/-- Old second-side circular bindings and their ordered attachments
survive regular contraction (BHPW Figure 1, l.478–487, 728–740). -/
theorem regularSurface_boundary_right (b : G.BindingCircle) (s : FacetSide red) :
    D.regularSurface.boundary (.inl (.inr (b, s))) =
      D.facetClass (.inr ((G.surface red).boundary (.inl (b, s)))) := rfl

end ExoticS4.Gl2.Blanchet.MarkedSewing
