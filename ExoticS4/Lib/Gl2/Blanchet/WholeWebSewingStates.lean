module

public import ExoticS4.Lib.Gl2.Blanchet.IntervalSewingStates
public import ExoticS4.Lib.Gl2.Blanchet.BindingIntervalBoundaryState

/-!
# Frobenius states in whole-web sewing

Transport the general interval-surface comparison through the actual
boundary equivalences used by `closedWebComposite`
(BHPW l.458–487, 597–627, 710–714, 728–747; F l.1213–1219).
-/

@[expose] public noncomputable section


namespace ExoticS4.Gl2.Blanchet.FacetSurface

/-- Relabeling boundary circles transports the independent blue
coefficient function by the inverse boundary bijection
(BHPW l.710–714, 728–747). -/
theorem blueState_reindexBoundary (R : Type*) [CommRing R]
    {A B : Type} [Fintype A] [Fintype B] (S : FacetSurface B) (e : A ≃ B)
    (d : S.Component → ℕ) (i : A → Fin 2) :
    (S.reindexBoundary e).blueState R d i = S.blueState R d (i ∘ e.symm) := by
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using
    (blueState_congr R (S := S.reindexBoundary e) (T := S) e (Equiv.refl _)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (i ∘ e.symm))


end ExoticS4.Gl2.Blanchet.FacetSurface

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

open TauCeti.CircleAlgebra

variable {W : BicoloredWeb} (F G : WebPrefoam W)

/-- The original cut-boundary segments form a finite type
(BHPW l.458–487). -/
local instance (P : WebPrefoam W) (red : Bool) : Fintype (P.intervals.Segment red) :=
  Fintype.ofFinite _
/-- The circles unsewn before the selected regular intervals and circles
form a finite type (BHPW l.458–487). -/
local instance (P : WebPrefoam W) (red : Bool) :
    Fintype (P.UnsewnCircle (.refl W) red) := Fintype.ofFinite _

/-- The actual boundary bijection from closed ordered binding sides to
the computed interval-sewing boundary circles, with every original and
new binding retained (BHPW Figure 1, l.478–487, 597–627, 728–747). -/
def wholeSewnBoundaryEquiv (h : F.BlueCornersCompatible G) (red : Bool) :
    (F.closedWebComposite G h).Binding × FacetSide red ≃
      PartialComposition.Boundary F G.reverse (.refl W) (.refl W.reverse) red :=
  ((PartialComposition.webPrefoam F G.reverse (.refl W) (.refl W.reverse)
    ((PartialComposition.compatible_whole_iff F G).mpr h)).emptyBoundaryEquiv red).symm.trans
      ((PartialComposition.compositeBoundaryEquiv F G.reverse (.refl W) (.refl W.reverse)
        ((PartialComposition.compatible_whole_iff F G).mpr h) red).trans
          (PartialComposition.bindingBoundaryEquiv F G.reverse (.refl W) (.refl
            W.reverse) red).symm)

/-- The closed blue surface is the general interval-sewn surface with
its actual ordered binding sides as boundary labels
(BHPW l.458–487, 597–627, 728–747). -/
theorem closedWebComposite_blue_eq (h : F.BlueCornersCompatible G) :
    (F.closedWebComposite G h).blue =
      (PartialSewing.sew (F.partialEdge (.refl W) false) (G.reverse.partialEdge (.refl
        W.reverse) false)
        (F.partialCutSurface (.refl W) false) (G.reverse.partialCutSurface (.refl
          W.reverse) false)).reindexBoundary
        (F.wholeSewnBoundaryEquiv G h false) := by
  rfl

/-- The analogous red surface retains its actual closed binding
boundary labels (BHPW l.710–714, 728–747). -/
theorem closedWebComposite_red_eq (h : F.BlueCornersCompatible G) :
    (F.closedWebComposite G h).red =
      (PartialSewing.sew (F.partialEdge (.refl W) true) (G.reverse.partialEdge (.refl
        W.reverse) true)
        (F.partialCutSurface (.refl W) true) (G.reverse.partialCutSurface (.refl
          W.reverse) true)).reindexBoundary
        ((Equiv.prodPUnit _).symm.trans (F.wholeSewnBoundaryEquiv G h true)) := by
  rfl

/-- Boundary circles of one original cut surface, reordered for whole
web sewing (BHPW l.458–487, 597–627). -/
abbrev WholeCutBoundary (red : Bool) :=
  F.UnsewnCircle (.refl W) red ⊕ (W.CircleOf red ⊕ (F.corners red).Circle)

variable (R : Type*) [CommRing R]

/-- Reorder only the blue boundary indices of the independent cut
state. No surface genus, dot or closed evaluation enters this linear
map (BHPW l.710–714, 728–747). -/
def wholeCutStateMap : (WebCutBoundary.ofPrefoam F).State R →ₗ[Coeff R]
    CircleState R (F.WholeCutBoundary false) :=
  LinearMap.pi fun a => Finsupp.lapply (a ∘ (F.partialBoundaryEquiv (.refl W) false).symm)

/-- Reordering the original cut-surface boundary preserves every blue
coefficient (BHPW l.710–714, 728–747). -/
theorem partialCutSurface_blueState (a : F.WholeCutBoundary false → Fin 2) :
    (F.surface false).blueState R F.dots (a ∘ (F.partialBoundaryEquiv (.refl W) false).symm) =
      (F.partialCutSurface (.refl W) false).blueState R F.dots a :=
  FacetSurface.blueState_congr R (S := F.surface false)
    (T := F.partialCutSurface (.refl W) false) (F.partialBoundaryEquiv (.refl W) false).symm
    (Equiv.refl _) (fun b => (congrArg (F.surface false).boundary
      ((F.partialBoundaryEquiv (.refl W) false).apply_symm_apply b)).symm)
    (fun _ => rfl) (fun _ => rfl) a

/-- The reordered independent cut state has its original red scalar
and its actual reordered blue surface coefficients
(BHPW l.710–714, 728–747). -/
theorem wholeCutStateMap_cutState :
    F.wholeCutStateMap R (cutState R F) =
      (F.surface true).redState R • (F.partialCutSurface (.refl W) false).blueState R F.dots := by
  funext a
  change cutState R F (a ∘ (F.partialBoundaryEquiv (.refl W) false).symm) = _
  rw [cutState_apply, partialCutSurface_blueState]
  rfl

/-- Reflection identifies every actual cut-boundary circle with its
original circle (BHPW (2.20), l.621–627). -/
def reverseBoundaryEquiv (red : Bool) :
    (F.reverse.corners red).Boundary F.BindingCircle ≃
      (F.corners red).Boundary F.BindingCircle :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.refl _) (F.corners red).reverseCircleEquiv)

/-- Original cut-circle labels on the reflected and reordered surface
(BHPW (2.20), l.621–627). -/
def reflectedPartialBoundaryEquiv (red : Bool) :
    F.reverse.WholeCutBoundary red ≃ (F.corners red).Boundary F.BindingCircle :=
  (F.reverse.partialBoundaryEquiv (.refl W.reverse) red).trans (F.reverseBoundaryEquiv red)

/-- The reflected input state uses the actual reversed boundary labels
(BHPW (2.20), l.621–627). -/
def wholeReflectedCutStateMap : (WebCutBoundary.ofPrefoam F).State R →ₗ[Coeff R]
    CircleState R (F.reverse.WholeCutBoundary false) :=
  LinearMap.pi fun a => Finsupp.lapply
    (a ∘ (F.reverse.partialBoundaryEquiv (.refl W.reverse) false).symm ∘
      (F.reverseBoundaryEquiv false).symm)

/-- The reflection adapter retains the independent original coefficients
(BHPW (2.20), l.621–627). -/
theorem wholeReflectedCutStateMap_cutState :
    F.wholeReflectedCutStateMap R (cutState R F) =
      (F.surface true).redState R •
        (F.reverse.partialCutSurface (.refl W.reverse) false).blueState R F.dots := by
  funext a
  change cutState R F (a ∘ (F.reverse.partialBoundaryEquiv (.refl W.reverse) false).symm ∘
    (F.reverseBoundaryEquiv false).symm) = _
  rw [cutState_apply]
  change (F.surface true).redState R * _ = (F.surface true).redState R * _
  let e := (F.reverseBoundaryEquiv false).symm.trans
    (F.reverse.partialBoundaryEquiv (.refl W.reverse) false).symm
  exact congrArg ((F.surface true).redState R * ·)
    (FacetSurface.blueState_congr R (S := F.surface false)
      (T := F.reverse.partialCutSurface (.refl W.reverse) false) e (Equiv.refl _)
      (fun z => congrArg (F.surface false).boundary (e.symm_apply_apply z).symm)
      (fun _ => rfl) (fun _ => rfl) a)

/-- The red coefficient of the elementary interval sewing, independent
of all original facet components and genera (BHPW l.710–714, 728–747). -/
def wholeDiskRedState : Coeff R :=
  (PartialSewing.diskSewing (p := (F.corners true).next) (q := (G.corners true).next.symm)
    (B := F.UnsewnCircle (.refl W) true) (D := G.reverse.UnsewnCircle (.refl W.reverse) true)
    (C := W.CircleOf true) (F.partialEdge (.refl W) true) (G.reverse.partialEdge (.refl
      W.reverse) true)).redState R

/-- The actual closed red surface factors into the original red states
and the elementary sewing coefficient (BHPW l.710–714, 728–747). -/
theorem closedWebComposite_redState (h : F.BlueCornersCompatible G) :
    (F.closedWebComposite G h).red.redState R =
      (F.surface true).redState R * (G.surface true).redState R * F.wholeDiskRedState G R := by
  rw [closedWebComposite_red_eq, FacetSurface.redState_reindexBoundary,
    PartialSewing.redState_eq_mul_diskSewing]
  simp only [partialCutSurface, FacetSurface.redState_reindexBoundary]
  rfl

/-- The actual closed blue state is the bilinear collar pairing of the
original reordered blue surface states, with all dots retained
(BHPW l.458–487, 597–627, 728–747). -/
theorem closedWebComposite_blueState (h : F.BlueCornersCompatible G)
    (k : (F.closedWebComposite G h).Binding × Fin 2 → Fin 2) :
    (F.closedWebComposite G h).blue.blueState R (F.closedWebComposite G h).dots k =
      PartialSewing.intervalBluePairing (F.partialEdge (.refl W) false)
        (G.reverse.partialEdge (.refl W.reverse) false) R (k ∘ (F.wholeSewnBoundaryEquiv
          G h false).symm)
        ((F.partialCutSurface (.refl W) false).blueState R F.dots)
        ((G.reverse.partialCutSurface (.refl W.reverse) false).blueState R G.dots) :=
  (FacetSurface.blueState_reindexBoundary R
    (PartialSewing.sew (F.partialEdge (.refl W) false) (G.reverse.partialEdge (.refl
      W.reverse) false)
      (F.partialCutSurface (.refl W) false) (G.reverse.partialCutSurface (.refl W.reverse) false))
    (F.wholeSewnBoundaryEquiv G h false)
    (PartialSewing.facetSum (F.partialEdge (.refl W) false) (G.reverse.partialEdge (.refl
      W.reverse) false)
      (F.partialCutSurface (.refl W) false) (G.reverse.partialCutSurface (.refl W.reverse) false)
      F.dots G.dots) k).trans
    (PartialSewing.intervalBluePairing_states (F.partialEdge (.refl W) false)
      (G.reverse.partialEdge (.refl W.reverse) false) (F.partialCutSurface (.refl W) false)
      (G.reverse.partialCutSurface (.refl W.reverse) false) R F.dots G.dots
      (k ∘ (F.wholeSewnBoundaryEquiv G h false).symm)).symm

open Classical in
/-- The finite bilinear contraction on independent cut states obtained
from the collar construction and the actual ordered closed bindings
(BHPW l.458–487, 597–627, 728–747). -/
def closedCutPairing (h : F.BlueCornersCompatible G) :
    (WebCutBoundary.ofPrefoam F).State R →ₗ[Coeff R]
      (WebCutBoundary.ofPrefoam G).State R →ₗ[Coeff R] Coeff R :=
  ∑ k : (F.closedWebComposite G h).Binding × Fin 2 → Fin 2,
    (F.wholeDiskRedState G R * ∏ s, seam R (RankTwo.basis R (k (s, 0)))
      (RankTwo.basis R (k (s, 1))) 1) •
        (PartialSewing.intervalBluePairing (F.partialEdge (.refl W) false)
          (G.reverse.partialEdge (.refl W.reverse) false) R (k ∘
            (F.wholeSewnBoundaryEquiv G h false).symm)).compl₁₂
            (F.wholeCutStateMap R) (G.wholeReflectedCutStateMap R)

/-- General closed interval-sewing evaluation is the bilinear collar
contraction of the independently assigned cut states. This comparison
retains every original genus and dot and every ordered old or new
binding (BHPW l.458–487, 597–627, 728–747; F l.1213–1219). -/
theorem closedWebComposite_eval_closedCutPairing (h : F.BlueCornersCompatible G) :
    (F.closedWebComposite G h).eval R =
      F.closedCutPairing G R h (cutState R F) (cutState R G) := by
  classical
  simp only [closedCutPairing, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.compl₁₂_apply, wholeCutStateMap_cutState, map_smul, smul_eq_mul]
  rw [G.wholeReflectedCutStateMap_cutState R]
  simp only [map_smul, smul_eq_mul]
  rw [ClosedPrefoam.eval, closedWebComposite_redState]
  simp_rw [closedWebComposite_blueState]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The actual ordered binding-to-boundary correspondence is unchanged
by replacing facet surfaces with elementary disks
(BHPW Figure 1, l.478–487, 597–627, 728–747). -/
theorem wholeSewnBoundaryEquiv_elementary (h : F.BlueCornersCompatible G)
    (a : (WebCutBoundary.ofPrefoam F).BlueIndex)
    (b : (WebCutBoundary.ofPrefoam G).BlueIndex) (red : Bool) :
    F.wholeSewnBoundaryEquiv G h red =
      ((WebCutBoundary.ofPrefoam F).elementary a).wholeSewnBoundaryEquiv
        ((WebCutBoundary.ofPrefoam G).elementary b) h red := by
  apply Equiv.ext
  intro z
  rcases z with ⟨s | s | s, side⟩
  · rfl
  · rfl
  · rfl

/-- Replacing the original facets by decorated disks leaves the collar
contraction itself unchanged. Original surface data enter only through
the two cut states (BHPW l.458–487, 728–747). -/
theorem closedCutPairing_elementary (h : F.BlueCornersCompatible G)
    (a : (WebCutBoundary.ofPrefoam F).BlueIndex)
    (b : (WebCutBoundary.ofPrefoam G).BlueIndex) :
    F.closedCutPairing G R h =
      ((WebCutBoundary.ofPrefoam F).elementary a).closedCutPairing
        ((WebCutBoundary.ofPrefoam G).elementary b) R h := by
  classical
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  simp only [closedCutPairing, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply]
  refine Finset.sum_congr (Finset.ext fun z =>
    ⟨fun _ => Finset.mem_univ z, fun _ => Finset.mem_univ z⟩) fun k _ => ?_
  refine congrArg₂ (fun c v : Coeff R => c • v) ?_ ?_
  · refine congrArg₂ (· * ·) rfl ?_
    exact Finset.prod_congr (Finset.ext fun z =>
      ⟨fun _ => Finset.mem_univ z, fun _ => Finset.mem_univ z⟩) fun _ _ => rfl
  · refine congrArg (fun l => PartialSewing.intervalBluePairing
      (F.partialEdge (.refl W) false) (G.reverse.partialEdge (.refl W.reverse) false) R l
      (F.wholeCutStateMap R x) (G.wholeReflectedCutStateMap R y)) ?_
    exact congrArg (fun e => k ∘ e.symm)
      (F.wholeSewnBoundaryEquiv_elementary G h a b false)

/-- The collar contraction has exactly the independently defined
matrix of actual elementary interval sewings
(BHPW l.458–487, 597–627, 728–747). -/
theorem closedCutPairing_eq_pairing (h : F.BlueCornersCompatible G) :
    F.closedCutPairing G R h = WebCutBoundary.pairing R (B := WebCutBoundary.ofPrefoam F)
      (C := WebCutBoundary.ofPrefoam G) h := by
  change (WebCutBoundary.ofPrefoam F).Compatible (WebCutBoundary.ofPrefoam G) at h
  refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
  change F.closedCutPairing G R h (Finsupp.single a 1) =
    WebCutBoundary.pairing R (B := WebCutBoundary.ofPrefoam F)
      (C := WebCutBoundary.ofPrefoam G) h (Finsupp.single a 1)
  refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
  change F.closedCutPairing G R h (Finsupp.single a 1) (Finsupp.single b 1) =
    WebCutBoundary.pairing R (B := WebCutBoundary.ofPrefoam F)
      (C := WebCutBoundary.ofPrefoam G) h (Finsupp.single a 1) (Finsupp.single b 1)
  rw [WebCutBoundary.pairing_single, one_mul, one_mul]
  have he := closedWebComposite_eval_closedCutPairing
    ((WebCutBoundary.ofPrefoam F).elementary a) ((WebCutBoundary.ofPrefoam G).elementary b) R h
  simp only [cutState_elementary] at he
  exact (congrArg (fun L => L (Finsupp.single a 1) (Finsupp.single b 1))
    (F.closedCutPairing_elementary G R h a b)).trans he.symm

/-- General interval sewing is compatible with the independently
assigned cut-state pairing on actual elementary disk sewings
(BHPW l.458–487, 597–627, 728–747; F l.1213–1219). -/
theorem closedWebComposite_eval_pairing (h : F.BlueCornersCompatible G) :
    (F.closedWebComposite G h).eval R =
      WebCutBoundary.pairing R (B := WebCutBoundary.ofPrefoam F)
        (C := WebCutBoundary.ofPrefoam G) h (cutState R F) (cutState R G) :=
  (F.closedWebComposite_eval_closedCutPairing G R h).trans
    (congrArg (fun L => L (cutState R F) (cutState R G)) (F.closedCutPairing_eq_pairing G R h))

end ExoticS4.Gl2.Blanchet.WebPrefoam
