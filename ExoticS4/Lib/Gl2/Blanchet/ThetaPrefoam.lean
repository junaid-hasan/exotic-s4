module

public import ExoticS4.Lib.Gl2.Blanchet.WebPrefoam
import Mathlib.Tactic.FinCases

/-!
# A prefoam with one interval binding

Three disks attached along an interval bound a theta web: two blue disks
and one red disk. The boundary of each disk consists of one binding side
and one regular web edge. This is the local incidence of BHPW Figure 1,
l.458–487, rather than a circular binding. It supplies a nonclosed example
of the model needed for F l.1213–1219.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace ThetaPrefoam

instance : Fintype BicoloredWeb.theta.Edge := inferInstanceAs (Fintype (Fin 3))
instance : Fintype (FacetSide false) := inferInstanceAs (Fintype (Fin 2))

/-- The two blue boundary walks of the theta prefoam. Each swap joins
one binding side to the corresponding blue edge
(BHPW Figure 1, l.458–487). -/
def blueNext : Equiv.Perm ((Unit × Fin 2) ⊕ {e : Fin 3 // decide (e = 0) = false}) :=
  Equiv.swap (.inl ((), (0 : Fin 2))) (.inr ⟨(1 : Fin 3), rfl⟩) *
    Equiv.swap (.inl ((), (1 : Fin 2))) (.inr ⟨(2 : Fin 3), rfl⟩)

/-- The boundary walk of the red disk, with the binding orientation
reversed (BHPW Figure 1, l.478–487). -/
def redNext : Equiv.Perm ((Unit × Unit) ⊕ {e : Fin 3 // decide (e = 0) = true}) :=
  Equiv.swap (.inl ((), ())) (.inr ⟨(0 : Fin 3), rfl⟩)

@[simp] theorem blueNext_side_zero :
    blueNext (.inl ((), 0)) = .inr ⟨1, rfl⟩ := by decide

@[simp] theorem blueNext_side_one :
    blueNext (.inl ((), 1)) = .inr ⟨2, rfl⟩ := by decide

@[simp] theorem blueNext_edge_one (h : decide ((1 : Fin 3) = 0) = false) :
    blueNext (.inr ⟨1, h⟩) = .inl ((), 0) := by decide +revert

@[simp] theorem blueNext_edge_two (h : decide ((2 : Fin 3) = 0) = false) :
    blueNext (.inr ⟨2, h⟩) = .inl ((), 1) := by decide +revert

@[simp] theorem redNext_side :
    redNext (.inl ((), ())) = .inr ⟨0, rfl⟩ := by decide

@[simp] theorem redNext_edge (h : decide ((0 : Fin 3) = 0) = true) :
    redNext (.inr ⟨0, h⟩) = .inl ((), ()) := by decide +revert

/-- The blue walks meet at their prescribed theta-web vertices
(BHPW Figure 1, l.458–487). -/
def blueCorners : FacetCorners BicoloredWeb.theta BindingIntervals.theta false where
  next := blueNext
  junction := by
    rintro (⟨⟨⟩, s⟩ | ⟨e, he⟩)
    all_goals first | fin_cases s | fin_cases e
    all_goals first
      | exact Bool.noConfusion he
      | exact ((congrArg
          (fun a => BindingIntervals.theta.vertex false a false) blueNext_side_zero).trans
          (by simp! [BindingIntervals.vertex, BindingIntervals.theta, BicoloredWeb.theta,
            TauCeti.ClosedWeb.incident_def, TauCeti.ClosedWeb.theta]))
      | simp! [blueNext, redNext, Equiv.swap_apply_def, FacetSide,
          BindingIntervals.vertex, BindingIntervals.theta, BicoloredWeb.theta,
          TauCeti.ClosedWeb.incident_def, TauCeti.ClosedWeb.theta]

/-- The red walk meets at its prescribed theta-web vertices
(BHPW Figure 1, l.478–487). -/
def redCorners : FacetCorners BicoloredWeb.theta BindingIntervals.theta true where
  next := redNext
  junction := by
    rintro (⟨⟨⟩, ⟨⟩⟩ | ⟨e, he⟩)
    all_goals try fin_cases e
    all_goals first
      | exact Bool.noConfusion he
      | simp! [blueNext, redNext, Equiv.swap_apply_def, FacetSide,
          BindingIntervals.vertex, BindingIntervals.theta, BicoloredWeb.theta,
          TauCeti.ClosedWeb.incident_def, TauCeti.ClosedWeb.theta]

/-- The two colors of cut-boundary incidence in the theta prefoam
(BHPW Figure 1, l.458–487). -/
def corners : (red : Bool) → FacetCorners BicoloredWeb.theta BindingIntervals.theta red
  | false => blueCorners
  | true => redCorners

/-- A disk for each boundary circle of a prescribed finite boundary set
(BHPW §2.5, l.730–747). -/
def diskFacets (B : Type) [Fintype B] : FacetSurface B where
  Component := B
  genus _ := 0
  boundary := id

/-- Each disk has exactly one boundary circle
(BHPW §2.5, l.730–747). -/
@[simp] theorem diskFacets_boundaryCount (B : Type) [Fintype B] (b : B) :
    (diskFacets B).boundaryCount b = 1 := by
  simp [FacetSurface.boundaryCount, diskFacets]

/-- The cut disks attached to the interval binding, with no dots and no
circular bindings (BHPW Figure 1, l.458–487; F l.1213–1219). -/
def foam : WebPrefoam BicoloredWeb.theta where
  intervals := BindingIntervals.theta
  BindingCircle := Empty
  corners := corners
  surface red := @diskFacets ((corners red).Boundary Empty)
    ((corners red).instFintypeBoundaryOfFinite Empty)
  dots _ := 0


end ThetaPrefoam

end ExoticS4.Gl2.Blanchet
