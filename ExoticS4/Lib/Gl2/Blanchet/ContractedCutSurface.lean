module

public import ExoticS4.Lib.Gl2.Blanchet.RegularIntervalContraction
public import ExoticS4.Lib.Gl2.Blanchet.CircleGluing

/-!
# Cut surfaces with maximal regular intervals contracted

Change the cut-boundary presentation by suppressing internal regular marks
and separating whole regular circles. All connected facets, their original
genera and all boundary attachments are retained (BHPW l.616–627, 728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BoundaryCycles

/-- Reversing oriented traversal retains the actual cut circle and all
its segment labels (BHPW (2.20), l.621–627). -/
def inverseEquiv {A : Type} (p : Equiv.Perm A) : BoundaryCycles p.symm ≃ BoundaryCycles p where
  toFun := Quotient.map id (fun _ _ h => h.of_inv)
  invFun := Quotient.map id (fun _ _ h => h.inv)
  left_inv := Quotient.ind (fun _ => rfl)
  right_inv := Quotient.ind (fun _ => rfl)

end ExoticS4.Gl2.Blanchet.BoundaryCycles

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X B : Type} [Finite X] [Fintype B] (p : Equiv.Perm X) (R : X → Prop)

/-- Finite retained interfaces (BHPW l.616–620). -/
local instance contractedSurfaceInterfaceFintype : Fintype {x : X // ¬ R x} := Fintype.ofFinite _
/-- Finite original cut circles (BHPW l.616–620). -/
local instance contractedSurfaceOriginalFintype : Fintype (BoundaryCycles p) := Fintype.ofFinite _
/-- Finite contracted cut circles (BHPW l.616–620). -/
local instance contractedSurfaceCycleFintype :
    Fintype (BoundaryCycles (contractedNext p R)) := Fintype.ofFinite _
/-- Finite whole regular circles (BHPW l.430–432, 616–620). -/
local instance contractedSurfaceCircleFintype : Fintype (Circle p R) := Fintype.ofFinite _

/-- Put whole regular circles before the contracted cut circles, as
required by partial surface sewing (BHPW (2.19), l.616–620). -/
def contractedBoundaryEquiv :
    B ⊕ (Circle p R ⊕ BoundaryCycles (contractedNext p R)) ≃ B ⊕ BoundaryCycles p :=
  Equiv.sumCongr (Equiv.refl B)
    ((Equiv.sumComm _ _).trans (contractionBoundaryEquiv p R).symm)

variable (S : FacetSurface (B ⊕ BoundaryCycles p))

/-- The same actual cut surface with one symbol per maximal selected
regular interval and separate whole circles (BHPW l.616–627, 728–774). -/
def contractedSurface :
    FacetSurface (B ⊕ (Circle p R ⊕ BoundaryCycles (contractedNext p R))) :=
  S.reindexBoundary (contractedBoundaryEquiv p R)

/-- Suppressing marks changes no connected facet genus (BHPW l.616–620). -/
@[simp] theorem contractedSurface_genus (K : S.Component) :
    (contractedSurface p R S).genus K = S.genus K := rfl

/-- All actual facet boundary circles are retained (BHPW l.616–620). -/
theorem contractedSurface_boundaryCount (K : S.Component) :
    (contractedSurface p R S).boundaryCount K = S.boundaryCount K :=
  S.reindexBoundary_boundaryCount (contractedBoundaryEquiv p R) K

/-- The componentwise Euler characteristic retains the original genus
and every actual boundary circle (BHPW l.616–620, 728–740). -/
theorem contractedSurface_eulerChar (K : S.Component) :
    (contractedSurface p R S).toNilPreFoam.eulerChar K = S.toNilPreFoam.eulerChar K :=
  S.reindexBoundary_eulerChar (contractedBoundaryEquiv p R) K

/-- Retained boundary circles keep their original attachment
(BHPW Figure 1, l.478–487, 616–620). -/
@[simp] theorem contractedSurface_retained (b : B) :
    (contractedSurface p R S).boundary (.inl b) = S.boundary (.inl b) := rfl

/-- The contracted interval attaches to the original facet containing
its initial original regular piece (BHPW l.616–620, 728–740). -/
theorem contractedSurface_interval (a : Initial p R) :
    (contractedSurface p R S).boundary (.inr (.inr ⟦contractedSelection p R a⟧)) =
      S.boundary (.inr ⟦a.val.val⟧) :=
  congrArg (fun c => S.boundary (.inr c))
    ((Equiv.symm_apply_eq (contractionBoundaryEquiv p R)).mpr
      (contractionBoundaryEquiv_initial p R a).symm)

/-- Every whole circle attaches to its actual original cut facet,
including circles with no retained interface (BHPW l.430–432, 616–620). -/
theorem contractedSurface_circle (u : (suppressionNext p R).traceLoop) :
    (contractedSurface p R S).boundary (.inr (.inl ⟦u⟧)) =
      S.boundary (.inr ⟦u.val.val⟧) :=
  congrArg (fun c => S.boundary (.inr c))
    ((Equiv.symm_apply_eq (contractionBoundaryEquiv p R)).mpr
      (contractionBoundaryEquiv_loop p R u).symm)

/-- Finite reflected contracted cut circles (BHPW l.621–627). -/
local instance contractedSurfaceReverseFintype :
    Fintype (BoundaryCycles (contractedNext p R).symm) := Fintype.ofFinite _

/-- Reflect the contracted cut boundary. Actual facets, ordered sides
and their genera are retained (BHPW (2.20), l.621–627). -/
def reverseContractedSurface :
    FacetSurface (B ⊕ (Circle p R ⊕ BoundaryCycles (contractedNext p R).symm)) :=
  (contractedSurface p R S).reindexBoundary
    (Equiv.sumCongr (Equiv.refl B)
      (Equiv.sumCongr (Equiv.refl _) (BoundaryCycles.inverseEquiv (contractedNext p R))))

/-- Reflection and suppression of internal marks change no original
facet genus (BHPW l.616–627). -/
@[simp] theorem reverseContractedSurface_genus (K : S.Component) :
    (reverseContractedSurface p R S).genus K = S.genus K := rfl

/-- Reflection retains componentwise Euler characteristic and all
original genera (BHPW l.616–627, 728–740). -/
theorem reverseContractedSurface_eulerChar (K : S.Component) :
    (reverseContractedSurface p R S).toNilPreFoam.eulerChar K = S.toNilPreFoam.eulerChar K :=
  ((contractedSurface p R S).reindexBoundary_eulerChar
    (Equiv.sumCongr (Equiv.refl B)
      (Equiv.sumCongr (Equiv.refl _) (BoundaryCycles.inverseEquiv (contractedNext p R)))) K).trans
        (contractedSurface_eulerChar p R S K)

/-- A reflected contracted interval keeps its actual original facet
attachment (BHPW Figure 1, l.478–487, 616–627). -/
theorem reverseContractedSurface_interval (a : Initial p R) :
    (reverseContractedSurface p R S).boundary (.inr (.inr ⟦contractedSelection p R a⟧)) =
      S.boundary (.inr ⟦a.val.val⟧) :=
  contractedSurface_interval p R S a

/-- Reflection retains every whole complementary-circle attachment
(BHPW l.430–432, 616–627). -/
theorem reverseContractedSurface_circle (u : (suppressionNext p R).traceLoop) :
    (reverseContractedSurface p R S).boundary (.inr (.inl ⟦u⟧)) =
      S.boundary (.inr ⟦u.val.val⟧) :=
  contractedSurface_circle p R S u

end ExoticS4.Gl2.Blanchet.RegularContinuation
