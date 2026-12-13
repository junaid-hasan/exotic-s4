module

public import ExoticS4.Lib.Gl2.Blanchet.WholeWebGluing
public import ExoticS4.Lib.Gl2.Blanchet.ThetaPrefoam
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Independent cut states for binding intervals

The state retains the oriented binding intervals, circular bindings and
corner cycles. Its coefficients are assigned by the two Frobenius theories
to the original cut surfaces. The sewing matrix is evaluated on elementary
disk facets, independently of the original facet components, genera and
dots (BHPW l.458–487, 710–714, 728–747; F l.1213–1219).

These states have a separate summand for each cut-boundary incidence.
They are not a presentation of the state space of the boundary web.
Compatibility of their sewing pairing with arbitrary cut surfaces is a
further assertion, not part of their definition.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra
open scoped QuadraticAlgebra

variable (R : Type*) [CommRing R]

/-- The basis decoration on one blue disk has the expected coefficient
in the circle basis (BHPW l.710–714, 728–747). -/
theorem blueDisk_basis_coefficient (i j : Fin 2) :
    blueTrace R (RankTwo.x R ^ i.val * blueDual R j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [blueTrace, RankTwo.sphereTrace_apply, e_def, QuadraticAlgebra.im_mul,
      blueDual_zero, blueDual_one, pow_succ]

namespace ThetaPrefoam

/-- Independent blue disk facets form the tensor circle basis
(BHPW l.710–714, 728–747). -/
theorem diskFacets_blueState {A : Type} [Fintype A] (i j : A → Fin 2) :
    (diskFacets A).blueState R (fun a => (i a).val) j = if i = j then 1 else 0 := by
  classical
  have hd : (diskFacets A).blueState R (fun a => (i a).val) j =
      ∏ b, blueTrace R (RankTwo.x R ^ (i b).val * blueDual R (j b)) := by
    dsimp only [FacetSurface.blueState, diskFacets]
    simp only [blueStateCoefficient, pow_zero, one_mul]
    refine Finset.prod_congr rfl fun K _ => ?_
    let : Unique {b : A // id b = K} :=
      ⟨⟨⟨K, rfl⟩⟩, fun b => Subtype.ext b.property⟩
    simp only [Fintype.prod_unique]
    rfl
  rw [hd]
  simp only [blueDisk_basis_coefficient]
  by_cases h : i = j
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨b, hb⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)

/-- Every red disk has coefficient one, including an empty family of
disks (BHPW l.710–714, 728–747). -/
@[simp] theorem diskFacets_redState {A : Type} [Fintype A] :
    (diskFacets A).redState R = 1 := by
  classical
  simp [FacetSurface.redState, redStateCoefficient, FacetSurface.boundaryCount, diskFacets]

end ThetaPrefoam

/-- Cut-boundary data retained before evaluating the facet surfaces.
The corner cycles may each contain several binding intervals
(BHPW Figure 1, l.458–487, 728–747). -/
structure WebCutBoundary (W : BicoloredWeb) where
  /-- Oriented binding intervals with their actual web endpoints. -/
  intervals : BindingIntervals W
  /-- Internal circular bindings. -/
  BindingCircle : Type
  /-- The set of circular bindings is finite. -/
  [fintypeBindingCircle : Fintype BindingCircle]
  /-- The actual boundary permutations on both colors. -/
  corners : (red : Bool) → FacetCorners W intervals red

attribute [instance] WebCutBoundary.fintypeBindingCircle

namespace WebCutBoundary

variable {W : BicoloredWeb}

variable {R}

/-- Extract only the cut-boundary incidence, discarding the facet
components, their genera and dots (BHPW l.458–487, 728–747). -/
abbrev ofPrefoam (F : WebPrefoam W) : WebCutBoundary W where
  intervals := F.intervals
  BindingCircle := F.BindingCircle
  corners := F.corners

/-- A basis index is assigned to every whole blue cut-boundary circle,
including corner circles. It is not assigned to individual regular edges
(BHPW l.710–714, 728–747). -/
abbrev BlueIndex (B : WebCutBoundary W) :=
  (B.corners false).Boundary B.BindingCircle → Fin 2

open Classical in
instance (B : WebCutBoundary W) : Fintype B.BlueIndex :=
  inferInstanceAs (Fintype ((B.corners false).Boundary B.BindingCircle → Fin 2))

/-- The independent tensor coefficients in the blue circle basis. The
red circle algebra has rank one (BHPW l.710–714, 728–747). -/
abbrev State (R : Type*) [CommRing R] (B : WebCutBoundary W) :=
  B.BlueIndex →₀ Coeff R

/-- The elementary prefoam has a separate disk for every cut-boundary
circle. The blue disks carry the indicated basis decorations `1` or `x`;
the red disks are undotted. No original facet component or genus enters
this construction (BHPW l.458–487, 710–714, 728–747). -/
abbrev elementary (B : WebCutBoundary W) (i : B.BlueIndex) : WebPrefoam W where
  intervals := B.intervals
  BindingCircle := B.BindingCircle
  corners := B.corners
  surface red := ThetaPrefoam.diskFacets ((B.corners red).Boundary B.BindingCircle)
  dots b := (i b).val

/-- Elementary replacement retains exactly the original cut boundary
(BHPW l.458–487, 728–747). -/
@[simp] theorem ofPrefoam_elementary (B : WebCutBoundary W) (i : B.BlueIndex) :
    ofPrefoam (B.elementary i) = B := by cases B; rfl

/-- Matching blue sides is a condition on the boundary data alone,
checked on elementary disks (BHPW Figure 1, l.478–487). -/
def Compatible (B C : WebCutBoundary W) : Prop :=
  (B.elementary (fun _ => 0)).BlueCornersCompatible (C.elementary (fun _ => 0))

/-- Every basis decoration has the same ordered corner compatibility
(BHPW Figure 1, l.478–487). -/
theorem compatible_elementary {B C : WebCutBoundary W} (h : B.Compatible C)
    (i : B.BlueIndex) (j : C.BlueIndex) :
    (B.elementary i).BlueCornersCompatible (C.elementary j) := h

variable (R)

/-- The independent sewing matrix is the closed evaluation of the
actual elementary interval sewing. The matrix depends only on the cut
boundary data; input genera, facet attachments and decorations enter
through the two state vectors (BHPW l.458–487, 597–627, 728–747). -/
def pairing {B C : WebCutBoundary W} (h : B.Compatible C) :
    B.State R →ₗ[Coeff R] C.State R →ₗ[Coeff R] Coeff R :=
  Finsupp.lift _ _ _ fun i => Finsupp.lift _ _ _ fun j =>
    ((B.elementary i).closedWebComposite (C.elementary j)
      (compatible_elementary h i j)).eval R

/-- On basis vectors the sewing pairing is the actual elementary
closed gluing, with all interval Euler corrections retained
(BHPW l.597–627, 728–747). -/
@[simp] theorem pairing_single {B C : WebCutBoundary W} (h : B.Compatible C)
    (i : B.BlueIndex) (j : C.BlueIndex) (a b : Coeff R) :
    pairing R h (Finsupp.single i a) (Finsupp.single j b) =
      a * b * ((B.elementary i).closedWebComposite (C.elementary j)
        (compatible_elementary h i j)).eval R := by
  simp [pairing, Finsupp.lift_apply, Finsupp.sum_single_index, mul_assoc]

end WebCutBoundary

namespace WebPrefoam

variable {W : BicoloredWeb}

/-- The independently assigned state is the tensor state of the cut
blue and red surfaces. No closed gluing evaluation occurs in its
coefficients (BHPW l.710–714, 728–747). -/
def cutState (F : WebPrefoam W) : (WebCutBoundary.ofPrefoam F).State R :=
  Finsupp.equivFunOnFinite.symm (fun i =>
    (F.surface true).redState R * (F.surface false).blueState R F.dots i)

/-- Coefficients retain every original blue genus, dot, boundary
attachment and red facet (BHPW l.710–714, 728–747). -/
@[simp] theorem cutState_apply (F : WebPrefoam W)
    (i : (WebCutBoundary.ofPrefoam F).BlueIndex) :
    cutState R F i =
      (F.surface true).redState R * (F.surface false).blueState R F.dots i := by
  simp [cutState]

/-- Elementary prefoams evaluate to the independent tensor basis, rather
than a class defined by its closed gluing tests (BHPW l.710–747). -/
@[simp] theorem cutState_elementary (B : WebCutBoundary W) (i : B.BlueIndex) :
    cutState R (B.elementary i) = Finsupp.single i 1 := by
  classical
  apply Finsupp.ext
  intro j
  change B.BlueIndex at j
  have hr : ((B.elementary i).surface true).redState R = 1 :=
    ThetaPrefoam.diskFacets_redState R
  have hb := ThetaPrefoam.diskFacets_blueState R i j
  rw [cutState_apply, hr, hb, one_mul]
  simp only [Finsupp.single_apply]

open Classical in
/-- Every independent cut state is the finite linear combination of
elementary disk states with its original surface coefficients. This is
an identity of independently assigned states, not yet a replacement
identity inside arbitrary interval closures (BHPW l.710–747). -/
theorem cutState_eq_sum_elementary (F : WebPrefoam W) :
    cutState R F = ∑ i : (WebCutBoundary.ofPrefoam F).BlueIndex,
      ((F.surface true).redState R * (F.surface false).blueState R F.dots i) •
        cutState R ((WebCutBoundary.ofPrefoam F).elementary i) := by
  simp only [cutState_elementary, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Finsupp.equivFunOnFinite_symm_eq_sum _

/-- For every elementary pair, the independent states and the sewing
matrix recover the actual interval gluing evaluation
(BHPW l.458–487, 597–627, 728–747). -/
theorem closedWebComposite_elementary_eval_pairing {B C : WebCutBoundary W}
    (h : B.Compatible C) (i : B.BlueIndex) (j : C.BlueIndex) :
    ((B.elementary i).closedWebComposite (C.elementary j)
      (WebCutBoundary.compatible_elementary h i j)).eval R =
      WebCutBoundary.pairing R h (cutState R (B.elementary i))
        (cutState R (C.elementary j)) := by
  simp

open Classical in
/-- Pairing arbitrary independent states is the finite contraction with
the elementary interval-sewing matrix. This does not assert equality
with the original non-elementary closed composite
(BHPW l.458–487, 597–627, 728–747). -/
theorem pairing_cutState_eq_sum (F G : WebPrefoam W)
    (h : (WebCutBoundary.ofPrefoam F).Compatible (WebCutBoundary.ofPrefoam G)) :
    WebCutBoundary.pairing R h (cutState R F) (cutState R G) =
      ∑ i : (WebCutBoundary.ofPrefoam F).BlueIndex,
        ∑ j : (WebCutBoundary.ofPrefoam G).BlueIndex,
          ((F.surface true).redState R * (F.surface false).blueState R F.dots i) *
          ((G.surface true).redState R * (G.surface false).blueState R G.dots j) *
          (((WebCutBoundary.ofPrefoam F).elementary i).closedWebComposite
            ((WebCutBoundary.ofPrefoam G).elementary j)
            (WebCutBoundary.compatible_elementary h i j)).eval R := by
  rw [cutState_eq_sum_elementary R F, cutState_eq_sum_elementary R G]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    cutState_elementary, WebCutBoundary.pairing_single, one_mul, smul_eq_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  congr 1
  funext i
  congr 1
  funext j
  ring

/-- Original corner compatibility is exactly compatibility of the
independent cut-boundary summands (BHPW Figure 1, l.478–487). -/
theorem cutBoundary_compatible_iff (F G : WebPrefoam W) :
    (WebCutBoundary.ofPrefoam F).Compatible (WebCutBoundary.ofPrefoam G) ↔
      F.BlueCornersCompatible G := Iff.rfl

end WebPrefoam
end ExoticS4.Gl2.Blanchet
