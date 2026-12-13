module

public import ExoticS4.Lib.Gl2.Blanchet.WholeWebSewingStates

/-!
# Independent cut states in partial-boundary sewing

Compare the actual output of partial sewing with the bilinear collar
contraction before closing its remaining boundary. All old and newly
formed binding intervals and circles remain in the output cut boundary
(BHPW l.458–487, 597–627, 710–747; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

/-- Original boundary segments are finite (BHPW l.458–487). -/
local instance {A : BicoloredWeb} (H : WebPrefoam A) (red : Bool) :
    Fintype (H.intervals.Segment red) := Fintype.ofFinite _
/-- Retained regular circles and circular binding sides are finite
(BHPW l.458–487). -/
local instance {A Z : BicoloredWeb} (H : WebPrefoam A) (e : Z.Embedding A) (red : Bool) :
    Fintype (H.UnsewnCircle e red) := Fintype.ofFinite _

namespace WebPrefoam

variable {W V : BicoloredWeb} (F : WebPrefoam V) (ι : W.Embedding V)
  (R : Type*) [CommRing R]

/-- Reorder the independently assigned cut-state indices for the
selected partial sewing (BHPW l.597–627, 710–747). -/
def partialCutStateMap : (WebCutBoundary.ofPrefoam F).State R →ₗ[Coeff R]
    CircleState R (F.UnsewnCircle ι false ⊕ (W.CircleOf false ⊕ (F.corners false).Circle)) :=
  LinearMap.pi fun a => Finsupp.lapply (a ∘ (F.partialBoundaryEquiv ι false).symm)

/-- Reordering preserves all independent surface coefficients
(BHPW l.710–747). -/
theorem partialCutStateMap_cutState :
    F.partialCutStateMap ι R (cutState R F) =
      (F.surface true).redState R • (F.partialCutSurface ι false).blueState R F.dots := by
  funext a
  change (F.surface true).redState R *
    (F.surface false).blueState R F.dots (a ∘ (F.partialBoundaryEquiv ι false).symm) = _
  exact congrArg ((F.surface true).redState R * ·)
    (FacetSurface.blueState_reindexBoundary R (F.surface false)
      (F.partialBoundaryEquiv ι false) F.dots a).symm

end WebPrefoam

namespace PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)

/-- Identify the actual output cut boundary with the full interval-sewn
boundary before suppressing regular subdivision symbols
(BHPW l.458–487, 597–627, 728–747). -/
def sewnBoundaryEquiv (h : Compatible F G ι κ) (red : Bool) :
    ((webPrefoam F G ι κ h).corners red).Boundary
      (webPrefoam F G ι κ h).BindingCircle ≃ Boundary F G ι κ red :=
  (compositeBoundaryEquiv F G ι κ h red).trans (bindingBoundaryEquiv F G ι κ red).symm

/-- The actual output blue surface is the interval-sewn surface with
its actual output boundary labels (BHPW l.597–627, 728–747). -/
theorem webPrefoam_blue_eq (h : Compatible F G ι κ) :
    (webPrefoam F G ι κ h).surface false =
      (PartialSewing.sew (F.partialEdge ι false) (G.partialEdge κ false)
        (F.partialCutSurface ι false) (G.partialCutSurface κ false)).reindexBoundary
          (sewnBoundaryEquiv F G ι κ h false) := by
  rfl

/-- The actual output red surface retains the same cut-boundary
identification (BHPW l.597–627, 710–747). -/
theorem webPrefoam_red_eq (h : Compatible F G ι κ) :
    (webPrefoam F G ι κ h).surface true =
      (PartialSewing.sew (F.partialEdge ι true) (G.partialEdge κ true)
        (F.partialCutSurface ι true) (G.partialCutSurface κ true)).reindexBoundary
          (sewnBoundaryEquiv F G ι κ h true) := by
  rfl

/-- The first input tensor basis is finite (BHPW l.710–747). -/
local instance : Fintype (WebCutBoundary.ofPrefoam F).BlueIndex :=
  WebCutBoundary.instFintypeBlueIndex _
/-- The second input tensor basis is finite (BHPW l.710–747). -/
local instance : Fintype (WebCutBoundary.ofPrefoam G).BlueIndex :=
  WebCutBoundary.instFintypeBlueIndex _

variable (R : Type*) [CommRing R]

/-- The original independently assigned blue state is contracted by the
actual interval collar, with all remaining boundary indices retained
(BHPW l.597–627, 710–747). -/
theorem webPrefoam_blueState (h : Compatible F G ι κ)
    (k : (WebCutBoundary.ofPrefoam (webPrefoam F G ι κ h)).BlueIndex) :
    ((webPrefoam F G ι κ h).surface false).blueState R (dots F G ι κ) k =
      PartialSewing.intervalBluePairing (F.partialEdge ι false) (G.partialEdge κ false) R
        (k ∘ (sewnBoundaryEquiv F G ι κ h false).symm)
        ((F.partialCutSurface ι false).blueState R F.dots)
        ((G.partialCutSurface κ false).blueState R G.dots) :=
  (FacetSurface.blueState_reindexBoundary R
    (PartialSewing.sew (F.partialEdge ι false) (G.partialEdge κ false)
      (F.partialCutSurface ι false) (G.partialCutSurface κ false))
      (sewnBoundaryEquiv F G ι κ h false) (dots F G ι κ) k).trans
    (PartialSewing.intervalBluePairing_states (F.partialEdge ι false) (G.partialEdge κ false)
      (F.partialCutSurface ι false) (G.partialCutSurface κ false) R F.dots G.dots _).symm

/-- The red sewing coefficient depends only on the selected intervals,
circles and corner permutations (BHPW l.597–627, 710–747). -/
def diskRedState : Coeff R :=
  (PartialSewing.diskSewing (p := (F.corners true).next) (q := (G.corners true).next)
    (B := F.UnsewnCircle ι true) (D := G.UnsewnCircle κ true) (C := W.CircleOf true)
    (F.partialEdge ι true) (G.partialEdge κ true)).redState R

/-- The actual open red surface state factors into the two original
red states and the elementary sewing coefficient (BHPW l.710–747). -/
theorem webPrefoam_redState (h : Compatible F G ι κ) :
    ((webPrefoam F G ι κ h).surface true).redState R =
      (F.surface true).redState R * (G.surface true).redState R * diskRedState F G ι κ R := by
  refine (FacetSurface.redState_reindexBoundary R
    (PartialSewing.sew (F.partialEdge ι true) (G.partialEdge κ true)
      (F.partialCutSurface ι true) (G.partialCutSurface κ true))
      (sewnBoundaryEquiv F G ι κ h true)).trans ?_
  rw [PartialSewing.redState_eq_mul_diskSewing]
  simp only [WebPrefoam.partialCutSurface, FacetSurface.redState_reindexBoundary, diskRedState]

/-- Bilinear collar contraction for one actual remaining output
cut-boundary coefficient. It depends on boundary incidence alone;
original facet genera and dots enter through the two input states
(BHPW l.597–627, 710–747). -/
def cutCoefficientPairing (h : Compatible F G ι κ)
    (k : (WebCutBoundary.ofPrefoam (webPrefoam F G ι κ h)).BlueIndex) :
    (WebCutBoundary.ofPrefoam F).State R →ₗ[Coeff R]
      (WebCutBoundary.ofPrefoam G).State R →ₗ[Coeff R] Coeff R :=
  diskRedState F G ι κ R •
    (PartialSewing.intervalBluePairing (F.partialEdge ι false) (G.partialEdge κ false) R
      (k ∘ (sewnBoundaryEquiv F G ι κ h false).symm)).compl₁₂
        (F.partialCutStateMap ι R) (G.partialCutStateMap κ R)

/-- The actual open composite cut state is the independent bilinear
collar contraction, with every remaining boundary coefficient retained
(BHPW l.597–627, 710–747; F l.1213–1219). -/
theorem webPrefoam_cutState (h : Compatible F G ι κ)
    (k : (WebCutBoundary.ofPrefoam (webPrefoam F G ι κ h)).BlueIndex) :
    WebPrefoam.cutState R (webPrefoam F G ι κ h) k =
      cutCoefficientPairing F G ι κ R h k
        (WebPrefoam.cutState R F) (WebPrefoam.cutState R G) := by
  simp only [cutCoefficientPairing, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
    WebPrefoam.partialCutStateMap_cutState, map_smul, smul_eq_mul]
  rw [WebPrefoam.cutState_apply, webPrefoam_redState]
  erw [webPrefoam_blueState]
  ring

/-- The actual open composite has a finite tensor-basis expansion in
its two independently assigned input cut states. Every output boundary
index is retained (BHPW l.710–747; F l.1213–1219). -/
theorem webPrefoam_cutState_eq_sum (h : Compatible F G ι κ)
    (k : (WebCutBoundary.ofPrefoam (webPrefoam F G ι κ h)).BlueIndex) :
    WebPrefoam.cutState R (webPrefoam F G ι κ h) k =
      ∑ a : (WebCutBoundary.ofPrefoam F).BlueIndex,
        ∑ b : (WebCutBoundary.ofPrefoam G).BlueIndex,
          cutCoefficientPairing F G ι κ R h k
            (Finsupp.single a (WebPrefoam.cutState R F a))
            (Finsupp.single b (WebPrefoam.cutState R G b)) := by
  rw [webPrefoam_cutState]
  conv_lhs => rw [← Finsupp.univ_sum_single (WebPrefoam.cutState R F),
    ← Finsupp.univ_sum_single (WebPrefoam.cutState R G)]
  simp only [map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]

end PartialComposition

end ExoticS4.Gl2.Blanchet
