module

public import ExoticS4.Lib.Gl2.Blanchet.CircleMembrane
public import TauCeti.KnotTheory.Foam.NilPreFoam.Basic

/-!
# Closed prefoams and their Blanchet evaluation

A closed prefoam is specified by its oriented blue and red facet surfaces cut
along the bindings. Each binding has one positive blue boundary circle, one
negative blue boundary circle and one red boundary circle. Both blue boundary
orientations agree along a binding, and the red boundary orientation is opposite.
The genera and the
attachment of boundary circles determine the cut surfaces up to oriented
diffeomorphism. Dots lie on blue components. This is the surface description of
BHPW (2.23), l.702–747, with the ordered bindings of Figure 1, l.450–479.

We define its finite TQFT contraction on TauCeti's equivariant circle algebra.
The underlying cut surfaces are also represented by TauCeti's `NilPreFoam`,
with orientable components and their induced boundary parametrizations. No
embedding, quotient by embedded foam relations, or open foam composition is
included in these data. Those comparisons remain necessary for F l.1213–1219
and the signed movie functor invoked at l.1272–1283.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra
open scoped QuadraticAlgebra TensorProduct

/-- A finite union of oriented facet surfaces with the indicated parametrized
boundary circles. The boundary parametrizations agree with the induced
orientations (BHPW §2.5, l.730–736; F l.1213–1219). -/
structure FacetSurface (B : Type) [Fintype B] where
  /-- Connected facet surfaces. -/
  Component : Type
  /-- There are finitely many connected surfaces. -/
  [fintypeComponent : Fintype Component]
  /-- Genus of each connected oriented surface. -/
  genus : Component → ℕ
  /-- The connected surface containing each boundary circle. -/
  boundary : B → Component

attribute [instance] FacetSurface.fintypeComponent

namespace FacetSurface

variable {B : Type} [Fintype B] (S : FacetSurface B)

/-- The cut surface in TauCeti's unoriented surface representation, with the
orientation-induced boundary parametrizations retained (BHPW §2.5,
l.730–736; F l.1213–1219). -/
def toNilPreFoam : TauCeti.NilPreFoam B where
  Component := S.Component
  surface K := .orientable (S.genus K)
  isAdmissible_surface K := TauCeti.SurfaceType.isAdmissible_orientable (S.genus K)
  component := S.boundary
  twist _ _ := false
  twist_eq_false_of_component_ne _ _ _ := rfl
  twist_eq_false_of_not_isOrientable _ _ _ := rfl
  twist_trans _ _ _ _ _ := rfl

/-- The number of boundary circles on a connected facet surface
(BHPW §2.5, l.730–736; F l.1213–1219). -/
def boundaryCount (K : S.Component) : ℕ := Nat.card {b // S.boundary b = K}

/-- The adapter retains the Euler characteristic of the actual cut-surface
topological type (BHPW (2.11), l.525–530; F l.1213–1219). -/
theorem toNilPreFoam_eulerChar (K : S.Component) :
    S.toNilPreFoam.eulerChar K = 2 - 2 * S.genus K - S.boundaryCount K := by
  simp [TauCeti.NilPreFoam.eulerChar_def, toNilPreFoam, boundaryCount,
    TauCeti.SurfaceType.eulerChar_orientable]

/-- An oriented connected surface has a unique nonnegative genus with
the specified Euler characteristic and boundary count precisely under
these two arithmetic conditions (BHPW l.458–487, 728–740). -/
theorem existsUnique_genus_iff (χ : ℤ) (b : ℕ) :
    (∃! g : ℕ, χ = 2 - 2 * (g : ℤ) - b) ↔ χ + b ≤ 2 ∧ Even (χ + b) := by
  constructor
  · rintro ⟨g, hg, _⟩
    exact ⟨by omega, ⟨1 - (g : ℤ), by omega⟩⟩
  · rintro ⟨hle, n, hn⟩
    refine ⟨(1 - n).toNat, ?_, ?_⟩
    · omega
    · omega

end FacetSurface

variable (R : Type*) [CommRing R]

/-- The blue handle element `2x-e₁`, used for the genus of a blue facet
(BHPW §2.5, l.710–714; F l.1213–1219). -/
def blueHandle : Blue R := 2 * RankTwo.x R - e 0

/-- The blue handle element is multiplication after the actual Frobenius
coproduct (BHPW §2.5, l.710–714; F l.1213–1219). -/
theorem blueHandle_eq_mul_comul :
    LinearMap.mul' (Coeff R) (Blue R) (blueComul R 1) = blueHandle R := by
  simp [blueComul_apply, blueHandle]
  ring

/-- The blue trace-dual basis used to extract the coefficients of the
surface state in the circle basis `(1,x)` (BHPW (2.23), l.730–747;
F l.1213–1219). -/
def blueDual (i : Fin 2) : Blue R :=
  LinearMap.traceDualBasis (R := RankTwoCoefficients R) (A := RankTwo R)
    (RankTwo.sphereTrace R 1) (RankTwo.basis R) i

/-- The first trace-dual vector retains the equivariant correction
(BHPW §2.5, l.710–714; F l.1213–1219). -/
@[simp] theorem blueDual_zero : blueDual R 0 = RankTwo.x R - e 0 := by
  simp [blueDual]

/-- The second trace-dual vector is the undotted cup
(BHPW §2.5, l.710–714; F l.1213–1219). -/
@[simp] theorem blueDual_one : blueDual R 1 = 1 := by
  simp [blueDual]

/-- Coefficient of a connected genus-`g` blue surface with `d` dots, with
all boundary circles outgoing, in the tensor circle basis. Multiplication
by the handle element accounts for genus, and pairing with trace-dual
vectors extracts the boundary coefficient (BHPW §2.5, l.702–747;
F l.1213–1219). -/
def blueStateCoefficient (g d : ℕ) {B : Type} [Fintype B] (i : B → Fin 2) : Coeff R :=
  blueTrace R (blueHandle R ^ g * RankTwo.x R ^ d * ∏ b, blueDual R (i b))

/-- The connected red surface state. Its handle and coproduct both have
factor `-1`, and its counit is `-1`. The exponent agrees with `g+b-1`
modulo two and also applies at `b=0` (BHPW §2.5, l.710–714;
F l.1213–1219). -/
def redStateCoefficient (g b : ℕ) : Coeff R := (-1) ^ (g + b + 1)

namespace FacetSurface

variable {B : Type} [Fintype B] (S : FacetSurface B)

open Classical in
/-- The blue state coefficient is the product of the connected facet states
(BHPW §2.5, l.730–747; F l.1213–1219). -/
def blueState (dots : S.Component → ℕ) (i : B → Fin 2) : Coeff R :=
  ∏ K : S.Component, blueStateCoefficient R (S.genus K) (dots K)
    (fun b : {b // S.boundary b = K} => i b.val)

/-- The red surface state in its rank-one boundary state space
(BHPW §2.5, l.710–714, 730–747; F l.1213–1219). -/
def redState : Coeff R :=
  ∏ K : S.Component, redStateCoefficient R (S.genus K) (S.boundaryCount K)

end FacetSurface

/-- A closed abstract prefoam, given by its cut oriented facet surfaces and
the ordered boundary attachments at each binding. In the blue boundary pair,
`0` is positive and `1` negative. No embedding in a ball is asserted
(BHPW Figure 1, l.450–479, (2.23), l.730–747; F l.1213–1219). -/
structure ClosedPrefoam where
  /-- The binding circles. -/
  Binding : Type
  /-- There are finitely many bindings. -/
  [fintypeBinding : Fintype Binding]
  /-- The blue facet surfaces with their positive and negative boundary attachments. -/
  blue : FacetSurface (Binding × Fin 2)
  /-- The red facet surfaces and their boundary attachments. -/
  red : FacetSurface Binding
  /-- The number of dots on each blue component. -/
  dots : blue.Component → ℕ

attribute [instance] ClosedPrefoam.fintypeBinding

namespace FacetSurface

/-- A connected oriented surface with genus `g` and prescribed boundary
circles (BHPW §2.5, l.730–736; F l.1213–1219). -/
def connected (B : Type) [Fintype B] (g : ℕ) : FacetSurface B where
  Component := Unit
  genus _ := g
  boundary _ := ()

/-- The empty facet surface, when there are no boundary circles
(BHPW §2.5, l.730–736; F l.1213–1219). -/
def empty (B : Type) [Fintype B] [IsEmpty B] : FacetSurface B where
  Component := Empty
  genus := Empty.elim
  boundary := isEmptyElim

end FacetSurface

namespace ClosedPrefoam

/-- A closed blue genus-`g` surface with `d` dots and no red facets
(BHPW §2.5, l.702–714; F l.1213–1219). -/
def closedBlue (g d : ℕ) : ClosedPrefoam where
  Binding := Empty
  blue := FacetSurface.connected _ g
  red := FacetSurface.empty _
  dots _ := d

/-- A closed red genus-`g` surface with no blue facets
(BHPW §2.5, l.710–714; F l.1213–1219). -/
def closedRed (g : ℕ) : ClosedPrefoam where
  Binding := Empty
  blue := FacetSurface.empty _
  red := FacetSurface.connected _ g
  dots := Empty.elim

open Classical in
/-- The finite Blanchet contraction of the cut surface states, using the
ordered binding evaluation of (2.23). The red state space has rank one,
so its scalar factors out of the sum over blue boundary basis indices
(BHPW l.730–747; F l.1213–1219, 1272–1283). This is an evaluation of
prefoam data, not yet an invariant of the embedded foam-relation quotient. -/
def eval (F : ClosedPrefoam) : Coeff R :=
  F.red.redState R * ∑ i : (F.Binding × Fin 2) → Fin 2,
    F.blue.blueState R F.dots i * ∏ s : F.Binding,
      seam R (RankTwo.basis R (i (s, 0))) (RankTwo.basis R (i (s, 1))) 1

/-- The contraction on a closed blue surface is its Frobenius trace with
one handle factor per genus and one `x` per dot (BHPW §2.5, l.702–714;
F l.1213–1219). -/
theorem eval_closedBlue (g d : ℕ) :
    eval R (closedBlue g d) = blueTrace R (blueHandle R ^ g * RankTwo.x R ^ d) := by
  classical
  dsimp only [eval, closedBlue, FacetSurface.blueState, FacetSurface.redState,
    FacetSurface.connected, FacetSurface.empty, blueStateCoefficient]
  simp

/-- A closed red genus-`g` surface evaluates to `(-1)^(g+1)`
(BHPW §2.5, l.710–714; F l.1213–1219). -/
theorem eval_closedRed (g : ℕ) : eval R (closedRed g) = (-1) ^ (g + 1) := by
  dsimp only [eval, closedRed, FacetSurface.blueState, FacetSurface.redState,
    FacetSurface.connected, FacetSurface.empty, redStateCoefficient,
    FacetSurface.boundaryCount]
  simp

/-- The undotted blue sphere evaluates to zero in the general contraction
(BHPW (2.6), l.490–496; F l.1213–1219). -/
@[simp] theorem eval_blueSphere : eval R (closedBlue 0 0) = 0 := by
  simp [eval_closedBlue, blueTrace]

/-- The once-dotted blue sphere evaluates to one
(BHPW (2.6), l.490–496; F l.1213–1219). -/
@[simp] theorem eval_dottedBlueSphere : eval R (closedBlue 0 1) = 1 := by
  simp [eval_closedBlue, blueTrace]

/-- The red sphere evaluates to minus one
(BHPW (2.6), l.490–496; F l.1213–1219). -/
@[simp] theorem eval_redSphere : eval R (closedRed 0) = -1 := by
  simp [eval_closedRed]

end ClosedPrefoam

/-- Expanding the two blue surface states in the circle basis and then
contracting at one binding gives the original Blanchet contraction. This
is the one-binding instance of (2.23), including arbitrary red state
(BHPW l.730–761; F l.1213–1219). -/
theorem seam_stateCoefficients (a b : Blue R) (c : Coeff R) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      blueTrace R (a * blueDual R i) * blueTrace R (b * blueDual R j) *
        seam R (RankTwo.basis R i) (RankTwo.basis R j) c) = seam R a b c := by
  simp only [Fin.sum_univ_two]
  simp [seam_coordinates, blueTrace, RankTwo.sphereTrace_apply,
    blueDual_zero, blueDual_one, RankTwo.basis_zero, RankTwo.basis_one, e_def,
    QuadraticAlgebra.im_mul]
  ring

/-- Boundary reindexing does not change a connected surface coefficient.
This concerns the circle basis indices, not a geometric signed recut
(BHPW (2.23), l.730–747; F l.1213–1219). -/
theorem blueStateCoefficient_reindex (g d : ℕ) {B C : Type} [Fintype B] [Fintype C]
    (e : B ≃ C) (i : C → Fin 2) :
    blueStateCoefficient R g d (i ∘ e) = blueStateCoefficient R g d i :=
  congrArg (fun p : Blue R => blueTrace R (blueHandle R ^ g * RankTwo.x R ^ d * p))
    (e.prod_comp (fun b => blueDual R (i b)))

end ExoticS4.Gl2.Blanchet
