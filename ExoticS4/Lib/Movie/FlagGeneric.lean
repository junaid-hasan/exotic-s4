/-
Projection–height flags and their exceptional configurations (F l.587–601).
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Exceptional configurations for a fixed projection–height flag

The parameter is isotopy time. Height is the final retained coordinate of the
projection. No further height is imposed on still diagrams. The numbering is
Bar-Natan Figures 11–13, compared with Carter–Rieger–Saito Figures 12–14.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter
open scoped Manifold ContDiff Topology

/-- Euclidean coordinates in a surface source chart. -/
abbrev FlagSourcePlane := ℝ × ℝ
/-- Two still coordinates and the movie height. -/
abbrev FlagProjectionSpace := ℝ × (ℝ × ℝ)
/-- The projected coordinates and the over/under depth. -/
abbrev FlagAmbientSpace := FlagProjectionSpace × ℝ

/-- The actual space-time family on a boundaryless continuation of a surface piece.
`core` specifies the compact piece on which exceptional configurations are counted
(F l.587–601). -/
structure FlagFamily (M : Type*) [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] where
  /-- The jointly smooth family of embeddings in the fixed ball coordinates. -/
  embed : ℝ → M → FlagAmbientSpace
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, FlagSourcePlane))
    𝓘(ℝ, FlagAmbientSpace) ∞ (fun q : ℝ × M => embed q.1 q.2)
  embedding : ∀ s, Topology.IsEmbedding (embed s)
  immersion : ∀ s p, Injective (mfderiv 𝓘(ℝ, FlagSourcePlane)
    𝓘(ℝ, FlagAmbientSpace) (embed s) p)
  /-- The compact source piece on which to count events. -/
  core : Set M
  compact_core : IsCompact core

namespace FlagFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- First map of the flag, discarding the over/under depth coordinate. -/
def projection (A : FlagFamily M) (s : ℝ) (p : M) : FlagProjectionSpace :=
  (A.embed s p).1

/-- The movie height keeps the third projected coordinate. -/
def height (A : FlagFamily M) (s : ℝ) (p : M) : ℝ :=
  (A.projection s p).2.2

/-- Singularity of the projection on a fixed time slice. -/
def IsBranch (A : FlagFamily M) (s : ℝ) (p : M) : Prop :=
  ¬ Injective (mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagProjectionSpace)
    (A.projection s) p)

/-- Criticality of movie height on a fixed time slice. -/
def IsHeightCritical (A : FlagFamily M) (s : ℝ) (p : M) : Prop :=
  mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ) (A.height s) p = 0

/-- The two spatial Jacobian minors using physical movie height, in the
fixed source chart about p. At a height-regular point they cut out the
rank-one projection locus (F l.587–601, S3-01d). -/
def heightProjectionMinors (A : FlagFamily M) (s : ℝ) (p : M)
    (w : FlagSourcePlane) : FlagSourcePlane :=
  let L := fderiv ℝ (fun u => A.projection s ((chartAt FlagSourcePlane p).symm u)) w
  let a := L (1, 0)
  let b := L (0, 1)
  (a.2.2 * b.1 - b.2.2 * a.1, a.2.2 * b.2.1 - b.2.2 * a.2.1)

/-- Fixed-time Whitney transversality of the projected branch in a
height-regular chart. This is a test on the actual projection, before
taking the zero set of its divided equation (F l.587–601, S3-01d). -/
def IsTransverseHeightBranch (A : FlagFamily M) (s : ℝ) (p : M) : Prop :=
  Surjective (fderiv ℝ (A.heightProjectionMinors s p) (chartAt FlagSourcePlane p p))

/-- At an MM1/2 fold, the two physical minors cut out a regular curve in
space-time. Outer time must be allowed to vary (F l.587–601). -/
def IsRegularFamilyBranch (A : FlagFamily M) (s : ℝ) (p : M) : Prop :=
  Surjective (fderiv ℝ (fun z : ℝ × FlagSourcePlane => A.heightProjectionMinors z.1 p z.2)
    (s, chartAt FlagSourcePlane p p))

/-- Ordered distinct-source multisheet incidence. Sheet order is forgotten in
`ExceptionalPoint.sources`. -/
def multiple (A : FlagFamily M) (k : ℕ) : Set (ℝ × (Fin k → M)) :=
  {q | Injective q.2 ∧ ∀ i j, A.projection q.1 (q.2 i) = A.projection q.1 (q.2 j)}

/-- The actual distinct-multisheet difference map in standard source charts.
The zeroth sheet is used as the comparison sheet (F l.599–601). -/
def multipleDifference (A : FlagFamily M) {k : ℕ} (x : Fin (k + 1) → M)
    (z : ℝ × (Fin (k + 1) → FlagSourcePlane)) : Fin k → FlagProjectionSpace :=
  fun i =>
    A.projection z.1 ((chartAt FlagSourcePlane (x i.succ)).symm (z.2 i.succ)) -
      A.projection z.1 ((chartAt FlagSourcePlane (x 0)).symm (z.2 0))

/-- Transversality to zero at a distinct-source incidence, with derivatives
in family time and all source variables. -/
def IsRegularMultiple (A : FlagFamily M) {k : ℕ} (q : A.multiple (k + 1)) : Prop :=
  Surjective (fderiv ℝ (A.multipleDifference q.val.2)
    (q.val.1, fun i => chartAt FlagSourcePlane (q.val.2 i) (q.val.2 i)))

/-- Projection incidence has full rank in the source coordinates with outer
time fixed. A stationary endpoint must supply this rank without help from
outer-time motion (F l.587–601). -/
def IsRegularMultipleAtTime (A : FlagFamily M) {k : ℕ} (s : ℝ) (x : Fin (k + 1) → M) :
    Prop :=
  Surjective (fderiv ℝ (fun z => A.multipleDifference x (s, z))
    (fun i => chartAt FlagSourcePlane (x i) (x i)))

/-- At an MM10 quadruple, fixed-time rank permits the triple to unfold as a
graph over outer time (F l.599–601, Bar-Natan Fig. 12). -/
abbrev IsRegularTripleAtTime (A : FlagFamily M) (s : ℝ) (x : Fin 3 → M) : Prop :=
  A.IsRegularMultipleAtTime s x

/-- A coinciding pair cuts a transverse planar crossing at a prescribed movie
height. Together the projection difference and the first sheet's height
have full rank in the four source directions with outer time fixed
(F l.599–601, Bar-Natan Fig. 12). -/
def IsTransverseStillPair (A : FlagFamily M) (s : ℝ) (x : Fin 2 → M) : Prop :=
  Surjective (fderiv ℝ (fun z : Fin 2 → FlagSourcePlane =>
    (A.multipleDifference x (s, z), A.height s ((chartAt FlagSourcePlane (x 0)).symm (z 0))))
    (fun i => chartAt FlagSourcePlane (x i) (x i)))

end FlagFamily

/-- Geometric exceptional types in Bar-Natan's numbering. Signs of crossings,
depth order, normal framings and left/right directions belong to the model
variants. -/
inductive ExceptionalKind
  | branchConfluenceElliptic
  | branchConfluenceHyperbolic
  | doubleConfluenceElliptic
  | doubleConfluenceHyperbolic
  | tripleConfluence
  | tripleAtDoubleExtremum
  | horizontalBranch
  | branchThroughSheet
  | doubleHeightCusp
  | quadruple
  | heightBirthDeath
  | branchAtHeightExtremum
  | branchAtHeightSaddle
  | sheetAtHeightExtremum
  | sheetAtHeightSaddle
  | distantExchange
  deriving DecidableEq

/-- The correspondence with the local moves of Bar-Natan Figures 11–13. -/
def ExceptionalKind.movieMove : ExceptionalKind → Option ℕ
  | .branchConfluenceElliptic => some 1
  | .branchConfluenceHyperbolic => some 2
  | .doubleConfluenceElliptic => some 3
  | .doubleConfluenceHyperbolic => some 4
  | .tripleConfluence => some 5
  | .tripleAtDoubleExtremum => some 6
  | .horizontalBranch => some 7
  | .branchThroughSheet => some 8
  | .doubleHeightCusp => some 9
  | .quadruple => some 10
  | .heightBirthDeath => some 11
  | .branchAtHeightExtremum => some 12
  | .branchAtHeightSaddle => some 13
  | .sheetAtHeightExtremum => some 14
  | .sheetAtHeightSaddle => some 15
  | .distantExchange => none

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- A smooth immersed parameterization of the actual incidence stratum.
`locus` lives in the full configuration space, before compact-core restriction. -/
structure FlagStratumChart {k : ℕ} (locus : Set (ℝ × (Fin k → M))) (q : locus)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- A chart onto an open part of the actual incidence set. -/
  chart : OpenPartialHomeomorph E locus
  zero_mem : 0 ∈ chart.source
  centered : chart 0 = q
  smooth : ContDiffAt ℝ ∞ (fun v : E =>
    ((chart v).val.1, fun i => chartAt FlagSourcePlane (q.val.2 i) ((chart v).val.2 i))) 0
  immersion : Injective (fderiv ℝ (fun v : E =>
    ((chart v).val.1, fun i => chartAt FlagSourcePlane (q.val.2 i) ((chart v).val.2 i))) 0)

namespace FlagStratumChart

variable {k : ℕ} {locus : Set (ℝ × (Fin k → M))} {q : locus}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Isotopy time restricted to a configuration stratum. -/
def time (c : FlagStratumChart locus q E) (v : E) : ℝ :=
  (c.chart v).val.1

/-- The actual restricted sheet height in configuration coordinates. -/
def height (c : FlagStratumChart locus q E) (A : FlagFamily M) (i : Fin k) (v : E) : ℝ :=
  A.height (c.time v) ((c.chart v).val.2 i)

end FlagStratumChart

/-- Coordinates on the resolved double incidence near a branch point. These
functions are smooth across `ξ=0` and read time and height on unordered pairs
for `ξ>0`. They are used through their germ at zero (S8 §§3, 5.1). -/
structure ReducedBranchFlag where
  /-- Isotopy time as a smooth function of the unordered coordinates. -/
  time : FlagSourcePlane → ℝ
  /-- Movie height as a smooth function of the unordered coordinates. -/
  height : FlagSourcePlane → ℝ
  smooth_time : ContDiffAt ℝ ∞ time 0
  smooth_height : ContDiffAt ℝ ∞ height 0

namespace ReducedBranchFlag

/-- Determinant of the restricted flag in the squared half-separation coordinate. -/
def jacobian (c : ReducedBranchFlag) (z : FlagSourcePlane) : ℝ :=
  fderiv ℝ c.time z (1, 0) * fderiv ℝ c.height z (0, 1) -
  fderiv ℝ c.time z (0, 1) * fderiv ℝ c.height z (1, 0)

/-- The MM7 condition. In time-normalized coordinates the inward derivative
is the fourth signed height derivative divided by 12 (S8 l.136, corrected). -/
def IsHorizontal (c : ReducedBranchFlag) : Prop :=
  fderiv ℝ c.time 0 (1, 0) ≠ 0 ∧ c.jacobian 0 = 0 ∧
    fderiv ℝ c.jacobian 0 (1, 0) ≠ 0 ∧
    fderiv ℝ c.jacobian 0 (-(fderiv ℝ c.time 0 (0, 1)), fderiv ℝ c.time 0 (1, 0)) ≠ 0

/-- A boundary branch fold with a regular reduced flag (MM1/2). -/
def IsBranchFold (c : ReducedBranchFlag) : Prop :=
  fderiv ℝ c.time 0 (1, 0) = 0 ∧
    deriv (fun σ => fderiv ℝ c.time (σ, 0) (1, 0)) 0 ≠ 0 ∧ c.jacobian 0 ≠ 0

end ReducedBranchFlag

/-- The equations distinguishing a cusp of double-point height (MM9) from
a confluence of the double locus (MM3/4). The coordinate `r` is a coordinate
along a fixed-time double curve. -/
def IsDoubleHeightCusp (h : FlagSourcePlane → ℝ) : Prop :=
  deriv (fun r => h (0, r)) 0 = 0 ∧
    iteratedDeriv 2 (fun r => h (0, r)) 0 = 0 ∧
    iteratedDeriv 3 (fun r => h (0, r)) 0 ≠ 0 ∧
    deriv (fun σ => deriv (fun r => h (σ, r)) 0) 0 ≠ 0

/-- A located candidate for the local model calculation. The full exceptional
point below pairs this geometric support with its membership in the analytic
event set. -/
structure FlagConfiguration (A : FlagFamily M) where
  /-- The isotopy time of the candidate. -/
  parameter : ℝ
  /-- The common movie height of the participating sources. -/
  height : ℝ
  /-- The finite set of participating source points. -/
  sources : Finset M
  support_nonempty : sources.Nonempty
  in_core : (sources : Set M) ⊆ A.core
  height_eq : ∀ p ∈ sources, A.height parameter p = height

/-- Coordinates witnessing that the reduced flag comes from the actual closure
of the distinct double locus, including the signed double cover (S8 §3). -/
structure FlagBranchChart (A : FlagFamily M) (s : ℝ) (p : M) where
  on_diagonal : (s, fun _ : Fin 2 => p) ∈ closure (A.multiple 2)
  /-- The ordered-pair chart on the closure of the distinct double locus. -/
  signed : FlagStratumChart (closure (A.multiple 2)) ⟨(s, fun _ => p), on_diagonal⟩
    FlagSourcePlane
  /-- The reduced time and height read from the signed chart. -/
  reduced : ReducedBranchFlag
  realizes : ∀ᶠ z : FlagSourcePlane in 𝓝 0,
    signed.time z = reduced.time (z.1, z.2 ^ 2) ∧
    signed.height A 0 z = reduced.height (z.1, z.2 ^ 2)
  boundary : ∀ᶠ z : FlagSourcePlane in 𝓝 0,
    ((signed.chart z).val.2 0 = (signed.chart z).val.2 1 ↔ z.2 = 0)
  interchange : ∀ᶠ z : FlagSourcePlane in 𝓝 0,
    ∀ i j : Fin 2, i ≠ j → (signed.chart (z.1, -z.2)).val.2 i = (signed.chart z).val.2 j

namespace FlagBranchChart

variable {A : FlagFamily M} {s : ℝ} {p : M}

/-- Partial-diagonal projection equation with coordinates `((σ, v), ξ)`.
Here `v` is the centered source coordinate of the separate sheet and `γ`
represents the common projection of the resolved pair (S8 l.158). -/
def sheetIncidence (b : FlagBranchChart A s p) (q : M) (γ : FlagSourcePlane → FlagProjectionSpace)
    (z : (ℝ × FlagSourcePlane) × ℝ) : FlagProjectionSpace :=
  let w := (z.1.1, z.2)
  let source := chartAt FlagSourcePlane q
  γ w - A.projection (b.reduced.time w) (source.symm (source q + z.1.2))

/-- The MM8 incidence test (S8 l.158). The boundary derivative in `(σ, v)`
is invertible. In addition, the implicit triple curve has nonzero time
derivative in the inward `ξ` coordinate. These are independent conditions. -/
def IsTransverseSheet (b : FlagBranchChart A s p) (q : M) : Prop :=
  ∃ γ : FlagSourcePlane → FlagProjectionSpace,
    ContDiffAt ℝ ∞ γ 0 ∧
    (∀ᶠ z : FlagSourcePlane in 𝓝 0,
      γ (z.1, z.2 ^ 2) = A.projection (b.signed.time z) ((b.signed.chart z).val.2 0)) ∧
    let I := b.sheetIncidence q γ
    ∃ L : (ℝ × FlagSourcePlane) ≃L[ℝ] FlagProjectionSpace,
      fderiv ℝ (fun x => I (x, 0)) 0 = (L : _ →L[ℝ] _) ∧
      let v := L.symm (-(fderiv ℝ I 0 (0, 1)))
      fderiv ℝ b.reduced.time 0 (v.1, 1) ≠ 0

end FlagBranchChart

/-- Coordinates on the distinct double incidence with time as first coordinate. -/
structure FlagDoubleTimeChart (A : FlagFamily M) (q : A.multiple 2) where
  /-- Coordinates of the actual two-sheet locus based at the given point. -/
  chart : FlagStratumChart (A.multiple 2) q FlagSourcePlane
  time_eq : ∀ᶠ z : FlagSourcePlane in 𝓝 0, chart.time z = q.val.1 + z.1

/-- Smooth chart restriction of the actual movie height at a source point. -/
def FlagFamily.heightInChart (A : FlagFamily M) (p : M) (s : ℝ)
    (x : FlagSourcePlane) : ℝ :=
  A.height s ((chartAt FlagSourcePlane p).symm x)

/-- Hessian evaluated twice on a direction. -/
def flagHessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) : ℝ :=
  iteratedFDeriv ℝ 2 f x ![v, v]

/-- The five actual MM14/15 equations. The first source is the critical one.
Spatial differentiation of its height holds outer time fixed (F l.599–601). -/
def FlagFamily.morseSheetEquation (A : FlagFamily M) (x : Fin 2 → M)
    (z : ℝ × (Fin 2 → FlagSourcePlane)) :
    (Fin 1 → FlagProjectionSpace) × (FlagSourcePlane →L[ℝ] ℝ) :=
  (A.multipleDifference x z, fderiv ℝ (A.heightInChart (x 0) z.1) (z.2 0))

/-- Full rank of the mixed incidence and height-gradient equations
(F l.599–601). This passage condition suffices for off-diagonal isolation. -/
def FlagFamily.IsRegularMorseSheetPassage (A : FlagFamily M) (s : ℝ) (x : Fin 2 → M) : Prop :=
  Surjective (fderiv ℝ (A.morseSheetEquation x)
    (s, fun i => chartAt FlagSourcePlane (x i) (x i)))

/-- A transverse Morse–sheet passage with Morse restricted double height
(F l.599–601, MM14/15). At a critical first sheet the Hessian of height on
the double curve is its source Hessian on the first tangent component. -/
structure FlagFamily.MorseSheetRegular (A : FlagFamily M) (s : ℝ) (x : Fin 2 → M) : Prop where
  /-- Outer time unfolds the incidence of the moving critical point with the other sheet. -/
  passage : A.IsRegularMorseSheetPassage s x
  /-- The fixed-time projection differences define a regular double curve. -/
  fixed_time : A.IsRegularMultipleAtTime s x
  /-- The tangent line of the double curve misses the null cone of the source Hessian. -/
  tangent_hessian : let z := fun i => chartAt FlagSourcePlane (x i) (x i)
    ∀ v : Fin 2 → FlagSourcePlane, v ≠ 0 →
      fderiv ℝ (fun w => A.multipleDifference x (s, w)) z v = 0 →
      flagHessian (A.heightInChart (x 0) s) (z 0) (v 0) ≠ 0

/-- At a critical projection branch the spatial kernel avoids the null cone
of the spatial height Hessian (F l.599–601, MM12/13). Expressing the test
using pure source directions in spacetime keeps time fixed in both jets. -/
def FlagFamily.MorseBranchKernelRegular (A : FlagFamily M) (s : ℝ) (p : M) : Prop :=
  let P (z : ℝ × FlagSourcePlane) := A.projection z.1 ((chartAt FlagSourcePlane p).symm z.2)
  let H (z : ℝ × FlagSourcePlane) := A.heightInChart p z.1 z.2
  let a := (s, chartAt FlagSourcePlane p p)
  ∀ v : FlagSourcePlane, ‖v‖ = 1 → fderiv ℝ P a (0, v) = 0 →
    iteratedFDeriv ℝ 2 H a (fun _ => (0, v)) ≠ 0

/-- At a critical branch retain the planar Jacobian, one pivot/height
Jacobian, and both components of the source height gradient. The pivot is
one of the physical still coordinates (F l.587–601, MM12/13). -/
def FlagFamily.morseBranchMinors (A : FlagFamily M) (p : M) (useY : Bool)
    (s : ℝ) (w : FlagSourcePlane) : FlagSourcePlane × FlagSourcePlane :=
  let D := fderiv ℝ (fun u => A.projection s ((chartAt FlagSourcePlane p).symm u)) w
  let a := D (1, 0)
  let b := D (0, 1)
  let α := if useY then a.2.1 else a.1
  let β := if useY then b.2.1 else b.1
  ((a.1 * b.2.1 - b.1 * a.2.1, α * b.2.2 - β * a.2.2), (a.2.2, b.2.2))

/-- Ordinary Whitney rank on the time slice, transverse passage of the
Morse point across the branch, and a non-null depth direction. The three
tests refer to the original flag (F l.599–601, MM12/13). -/
def FlagFamily.MorseBranchRegular (A : FlagFamily M) (s : ℝ) (p : M) : Prop :=
  A.MorseBranchKernelRegular s p ∧ ∃ useY : Bool,
    let J := A.morseBranchMinors p useY
    let x := chartAt FlagSourcePlane p p
    Surjective (fderiv ℝ (fun w => (J s w).1) x) ∧
    Surjective (fderiv ℝ (fun z : ℝ × FlagSourcePlane =>
      ((J z.1 z.2).1.1, (J z.1 z.2).2)) (s, x))

/-- A definite real Hessian. -/
def FlagDefinite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) : Prop :=
  (∀ v ≠ 0, 0 < flagHessian f x v) ∨ (∀ v ≠ 0, flagHessian f x v < 0)

/-- An indefinite Hessian on a real surface. -/
def FlagIndefinite (f : FlagSourcePlane → ℝ) (x : FlagSourcePlane) : Prop :=
  (∃ v, flagHessian f x v < 0) ∧ ∃ v, 0 < flagHessian f x v

/-- The cubic and unfolding tests for a birth–death of source height (MM11). -/
def FlagFamily.IsHeightBirthDeath (A : FlagFamily M) (s : ℝ) (p : M) : Prop :=
  let f := A.heightInChart p
  let x := chartAt FlagSourcePlane p p
  A.IsHeightCritical s p ∧
    ∃ v w : FlagSourcePlane,
      (∀ u, iteratedFDeriv ℝ 2 (f s) x ![v, u] = 0) ∧
      flagHessian (f s) x w ≠ 0 ∧
      iteratedFDeriv ℝ 3 (f s) x ![v, v, v] ≠ 0 ∧
      deriv (fun t => fderiv ℝ (f t) x v) s ≠ 0

namespace FlagConfiguration

/-- This ordered configuration lists exactly the sources of the event. -/
def lists {A : FlagFamily M} (c : FlagConfiguration A) {k : ℕ} (x : Fin k → M) : Prop :=
  (c.sources : Set M) = range x ∧ Injective x

/-- The ordinary singleton event is Morse or a regular branch endpoint. -/
def regularSingle {A : FlagFamily M} (s : ℝ) (p : M) : Prop :=
  (A.IsHeightCritical s p ∧ ¬A.IsBranch s p ∧
    let f := A.heightInChart p s
    let x := chartAt FlagSourcePlane p p
    FlagDefinite f x ∨ FlagIndefinite f x) ∨
  (A.IsBranch s p ∧ ¬A.IsHeightCritical s p ∧
    ∃ b : FlagBranchChart A s p,
      fderiv ℝ b.reduced.time 0 (1, 0) ≠ 0 ∧ b.reduced.jacobian 0 ≠ 0)

/-- Fiberwise criticality and the Morse Hessian in centered time/double coordinates. -/
def IsMorseDoubleHeight (H : FlagSourcePlane → ℝ) : Prop :=
  deriv (fun r => H (0, r)) 0 = 0 ∧ iteratedDeriv 2 (fun r => H (0, r)) 0 ≠ 0

/-- The derivative of the fixed-time height slope along the triple track.
F l.578–601 use generic movie changes. At MM6 this derivative tests passage
through the R2 locus in the double surface (S3-01). -/
def CrossesDoubleExtremum (H : FlagSourcePlane → ℝ) (r : ℝ → ℝ) : Prop :=
  deriv (fun u => deriv (fun x => H (u, x)) (r u)) 0 ≠ 0

/-- A regular R2 event occurs on a smooth time fiber and is a nondegenerate
critical point of the height on that fiber. -/
def regularDouble {A : FlagFamily M} (q : A.multiple 2) : Prop :=
  (∀ i, ¬A.IsBranch q.val.1 (q.val.2 i) ∧ ¬A.IsHeightCritical q.val.1 (q.val.2 i)) ∧
  ∃ d : FlagDoubleTimeChart A q,
    IsMorseDoubleHeight (d.chart.height A 0)

/-- At an ordinary MM8, the resolved internal double is regular in time
and has nonhorizontal height. On the pair consisting of the branch source
and the separate source, fixed-time incidence is regular and restricted
height is Morse. Fixed-time Whitney transversality tests the raw projection
before odd division (F l.587–601, S3-01d). -/
def ordinaryMixedPassage {A : FlagFamily M} (s : ℝ) (p q : M) : Prop :=
  (¬A.IsHeightCritical s p ∧ ¬A.IsHeightCritical s q) ∧
  A.IsTransverseHeightBranch s p ∧
  (∃ b : FlagBranchChart A s p, b.IsTransverseSheet q ∧
    fderiv ℝ b.reduced.time 0 (1, 0) ≠ 0 ∧ b.reduced.jacobian 0 ≠ 0) ∧
  ∃ d : A.multiple 2, d.val = (s, ![p, q]) ∧ A.IsRegularMultipleAtTime s ![p, q] ∧
    ∃ D : FlagDoubleTimeChart A d, IsMorseDoubleHeight (D.chart.height A 0)

/-- A triple crosses the critical locus on its selected pair (F l.578–601,
Bar-Natan Fig. 12). Both charts use elapsed outer time. The fixed injection
identifies the same two actual sources throughout the triple germ. -/
def mm6Passage {A : FlagFamily M} (q : A.multiple 3) : Prop :=
  A.IsRegularTripleAtTime q.val.1 q.val.2 ∧
  (∀ i, ¬A.IsBranch q.val.1 (q.val.2 i) ∧ ¬A.IsHeightCritical q.val.1 (q.val.2 i)) ∧
  ∃ pick : Fin 2 ↪ Fin 3,
    let d : A.multiple 2 := ⟨(q.val.1, q.val.2 ∘ pick),
      q.property.1.comp pick.injective, fun i j => q.property.2 (pick i) (pick j)⟩
    ∃ D : FlagDoubleTimeChart A d, ∃ T : FlagStratumChart (A.multiple 3) q ℝ,
      ∃ r : ℝ → ℝ, r 0 = 0 ∧ ContDiffAt ℝ ∞ r 0 ∧
        (∀ᶠ u in 𝓝 0, T.time u = q.val.1 + u ∧
          (D.chart.chart (u, r u)).val.2 = (T.chart u).val.2 ∘ pick) ∧
        IsMorseDoubleHeight (D.chart.height A 0) ∧ CrossesDoubleExtremum (D.chart.height A 0) r ∧
        ∀ pair : Fin 2 ↪ Fin 3, range pair ≠ range pick →
          A.IsTransverseStillPair q.val.1 (q.val.2 ∘ pair)

/-- The incidence-only part of MM6 used before S3-01b (F l.578–601).
It locates a triple containing a regular R2, with no condition on its motion. -/
def containsDoubleExtremum {A : FlagFamily M} (q : A.multiple 3) : Prop :=
  ∃ d : A.multiple 2, d.val.1 = q.val.1 ∧ range d.val.2 ⊆ range q.val.2 ∧ regularDouble d

/-- Recover the original incidence witness from a transverse MM6 (F l.578–601). -/
theorem mm6Passage.containsDoubleExtremum {A : FlagFamily M} {q : A.multiple 3}
    (h : mm6Passage q) : containsDoubleExtremum q :=
  let ⟨_, sheets, pick, D, _, _, _, _, _, morse, _⟩ := h
  ⟨_, rfl, range_comp_subset_range (pick : Fin 2 → Fin 3) q.val.2,
    (fun i => sheets (pick i)), D, morse⟩

/-- A usual elementary event, with actual participating source points. -/
def IsOrdinary {A : FlagFamily M} (c : FlagConfiguration A) : Prop :=
  (∃ p, (c.sources : Set M) = {p} ∧ regularSingle (A := A) c.parameter p) ∨
  (∃ q : A.multiple 2, q.val.1 = c.parameter ∧ c.lists q.val.2 ∧ regularDouble q) ∨
  (∃ q : A.multiple 3, q.val.1 = c.parameter ∧ c.lists q.val.2 ∧
    (∀ i, ¬A.IsBranch q.val.1 (q.val.2 i) ∧ ¬A.IsHeightCritical q.val.1 (q.val.2 i)) ∧
    ∃ d : FlagStratumChart (A.multiple 3) q ℝ, deriv d.time 0 ≠ 0)

/-- A branch event with a specified reduced Jacobian condition. -/
def branchKind {A : FlagFamily M} (c : FlagConfiguration A)
    (condition : ReducedBranchFlag → Prop) : Prop :=
  ∃ p, (c.sources : Set M) = {p} ∧ A.IsBranch c.parameter p ∧
    ¬A.IsHeightCritical c.parameter p ∧
    ∃ b : FlagBranchChart A c.parameter p, condition b.reduced

/-- The raw branch equations and their actual reduced boundary fold at MM1/2
(F l.587–601). The sign distinguishes the two real confluences. -/
def branchConfluence {A : FlagFamily M} (c : FlagConfiguration A)
    (sign : ℝ → Prop) : Prop :=
  ∃ p, (c.sources : Set M) = {p} ∧ A.IsBranch c.parameter p ∧
    ¬A.IsHeightCritical c.parameter p ∧ A.IsRegularFamilyBranch c.parameter p ∧
    ∃ b : FlagBranchChart A c.parameter p, b.reduced.IsBranchFold ∧
      sign (deriv (fun σ => fderiv ℝ b.reduced.time (σ, 0) (1, 0)) 0 *
        fderiv ℝ b.reduced.time 0 (0, 1))

/-- A Morse critical point of time on the double locus, with regular height
and non-null constant-height tangent (F l.587–601, MM3/4). -/
def doubleConfluence {A : FlagFamily M} (c : FlagConfiguration A)
    (condition : (FlagSourcePlane → ℝ) → Prop) : Prop :=
  ∃ q : A.multiple 2, q.val.1 = c.parameter ∧ c.lists q.val.2 ∧ A.IsRegularMultiple q ∧
    (∀ i, ¬A.IsBranch c.parameter (q.val.2 i) ∧ ¬A.IsHeightCritical c.parameter (q.val.2 i)) ∧
    ∃ d : FlagStratumChart (A.multiple 2) q FlagSourcePlane,
      fderiv ℝ d.time 0 = 0 ∧ fderiv ℝ (d.height A 0) 0 ≠ 0 ∧ condition d.time ∧
        ∀ v ≠ 0, fderiv ℝ (d.height A 0) 0 v = 0 → flagHessian d.time 0 v ≠ 0

/-- The source Morse point either lies at a branch or projects onto another sheet. -/
def mixedMorse {A : FlagFamily M} (c : FlagConfiguration A) (branch : Bool)
    (condition : (FlagSourcePlane → ℝ) → FlagSourcePlane → Prop) : Prop :=
  ∃ p, A.IsHeightCritical c.parameter p ∧
    condition (A.heightInChart p c.parameter) (chartAt FlagSourcePlane p p) ∧
    if branch then (c.sources : Set M) = {p} ∧ A.IsBranch c.parameter p ∧
      A.MorseBranchRegular c.parameter p
    else ∃ q, (c.sources : Set M) = {p, q} ∧ p ≠ q ∧
      A.projection c.parameter p = A.projection c.parameter q ∧
      ¬A.IsBranch c.parameter p ∧ ¬A.IsBranch c.parameter q ∧
      ¬A.IsHeightCritical c.parameter q ∧ A.MorseSheetRegular c.parameter ![p, q]

/-- Membership in the analytic exceptional set, with geometric incidence
and chart tests. The predicates describe the participating germs, before the
normal-form and movie-identity theorems (F l.599–601). -/
def IsExceptional {A : FlagFamily M} (c : FlagConfiguration A) : ExceptionalKind → Prop
  | .branchConfluenceElliptic => c.branchConfluence (0 < ·)
  | .branchConfluenceHyperbolic => c.branchConfluence (· < 0)
  | .doubleConfluenceElliptic => c.doubleConfluence fun t => FlagDefinite t 0
  | .doubleConfluenceHyperbolic => c.doubleConfluence fun t => FlagIndefinite t 0
  | .tripleConfluence =>
      ∃ q : A.multiple 3, q.val.1 = c.parameter ∧ c.lists q.val.2 ∧ A.IsRegularMultiple q ∧
        (∀ pair : Fin 2 ↪ Fin 3, A.IsTransverseStillPair q.val.1 (q.val.2 ∘ pair)) ∧
        ∃ d : FlagStratumChart (A.multiple 3) q ℝ,
          deriv d.time 0 = 0 ∧ iteratedDeriv 2 d.time 0 ≠ 0 ∧ deriv (d.height A 0) 0 ≠ 0
  | .tripleAtDoubleExtremum =>
      ∃ q : A.multiple 3, q.val.1 = c.parameter ∧ c.lists q.val.2 ∧ mm6Passage q
  | .horizontalBranch => c.branchKind ReducedBranchFlag.IsHorizontal ∧
      ∀ p ∈ c.sources, A.IsTransverseHeightBranch c.parameter p
  | .branchThroughSheet =>
      ∃ p q, (c.sources : Set M) = {p, q} ∧ p ≠ q ∧
        A.projection c.parameter p = A.projection c.parameter q ∧
        A.IsBranch c.parameter p ∧ ¬A.IsBranch c.parameter q ∧
        ordinaryMixedPassage (A := A) c.parameter p q
  | .doubleHeightCusp =>
      ∃ q : A.multiple 2, q.val.1 = c.parameter ∧ c.lists q.val.2 ∧
        (∀ i, ¬A.IsBranch c.parameter (q.val.2 i) ∧ ¬A.IsHeightCritical c.parameter (q.val.2 i)) ∧
        ∃ d : FlagDoubleTimeChart A q, IsDoubleHeightCusp (d.chart.height A 0)
  | .quadruple =>
      ∃ q : A.multiple 4, q.val.1 = c.parameter ∧ c.lists q.val.2 ∧ A.IsRegularMultiple q
  | .heightBirthDeath =>
      ∃ p, (c.sources : Set M) = {p} ∧ A.IsHeightBirthDeath c.parameter p ∧
        ¬A.IsBranch c.parameter p
  | .branchAtHeightExtremum => c.mixedMorse true FlagDefinite
  | .branchAtHeightSaddle => c.mixedMorse true FlagIndefinite
  | .sheetAtHeightExtremum => c.mixedMorse false FlagDefinite
  | .sheetAtHeightSaddle => c.mixedMorse false FlagIndefinite
  | .distantExchange =>
      ∃ a b : ℝ → FlagConfiguration A,
        (∀ᶠ s in 𝓝 c.parameter,
          (a s).parameter = s ∧ (b s).parameter = s ∧ (a s).IsOrdinary ∧ (b s).IsOrdinary) ∧
        Disjoint ((a c.parameter).sources : Set M) ((b c.parameter).sources : Set M) ∧
        (c.sources : Set M) = ((a c.parameter).sources : Set M) ∪
          ((b c.parameter).sources : Set M) ∧
        (∀ p ∈ (a c.parameter).sources, ∀ q ∈ (b c.parameter).sources,
          A.projection c.parameter p ≠ A.projection c.parameter q) ∧
        DifferentiableAt ℝ (fun s => (a s).height) c.parameter ∧
        DifferentiableAt ℝ (fun s => (b s).height) c.parameter ∧
        deriv (fun s => (a s).height) c.parameter ≠ deriv (fun s => (b s).height) c.parameter

end FlagConfiguration

/-- A located point of the exceptional set, with the actual sources of its
germ. Distant exchanges have two disjoint groups of source points. -/
structure ExceptionalPoint (A : FlagFamily M) extends FlagConfiguration A where
  active : parameter ∈ Ioo (0 : ℝ) 1
  /-- The analytic event type, independent of its oriented and framed variants. -/
  kind : ExceptionalKind
  incidence : toFlagConfiguration.IsExceptional kind

/-- An outer time with no exceptional configurations on the compact source
core. An ordinary Morse, branch, R2 or R3 event in movie height is allowed. -/
def FlagFamily.IsNonexceptional (A : FlagFamily M) (s : ℝ) : Prop :=
  ∀ q : ExceptionalPoint A, q.parameter ≠ s

/-- The incidence tests a regular reading uses on a fixed outer-time slice
(F l.587–601). The double strata have regular time coordinates, and their
height has only ordinary critical points. Their charts live in the actual
distinct-source incidence set. -/
structure RegularFlagSlice (A : FlagFamily M) (s : ℝ) : Prop where
  single : ∀ p ∈ A.core, A.IsBranch s p ∨ A.IsHeightCritical s p →
    FlagConfiguration.regularSingle (A := A) s p
  isolated_height_critical : ∀ p ∈ A.core, A.IsHeightCritical s p →
    ∀ᶠ q in 𝓝 p, A.IsHeightCritical s q → q = p
  double : ∀ q : A.multiple 2, q.val.1 = s → (∀ i, q.val.2 i ∈ A.core) →
    (∀ i, ¬ A.IsBranch s (q.val.2 i) ∧ ¬ A.IsHeightCritical s (q.val.2 i)) ∧
    ∃ d : FlagDoubleTimeChart A q,
      deriv (fun r => d.chart.height A 0 (0, r)) 0 ≠ 0 ∨
        iteratedDeriv 2 (fun r => d.chart.height A 0 (0, r)) 0 ≠ 0
  triple : ∀ q : A.multiple 3, q.val.1 = s → (∀ i, q.val.2 i ∈ A.core) →
    (∀ i, ¬ A.IsBranch s (q.val.2 i) ∧ ¬ A.IsHeightCritical s (q.val.2 i)) ∧
    ∃ d : FlagStratumChart (A.multiple 3) q ℝ, deriv d.time 0 ≠ 0
  /-- Ordinary double and triple configurations are transverse at fixed outer time. -/
  regular_multiple_at_time : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ q : A.multiple (k + 1),
    q.val.1 = s → (∀ i, q.val.2 i ∈ A.core) → A.IsRegularMultipleAtTime s q.val.2
  no_quadruple : ∀ q : A.multiple 4, q.val.1 = s → ¬ ∀ i, q.val.2 i ∈ A.core
  distinct_heights : ∀ c d : FlagConfiguration A,
    c.parameter = s → d.parameter = s → c.IsOrdinary → d.IsOrdinary →
    c.height = d.height → c.sources = d.sources

/-- Away from ordinary branch events, the projection is immersive on the
core of an ordinary slice (F l.587–601). -/
theorem RegularFlagSlice.projection_immersive_of_no_regularSingle
    {A : FlagFamily M} {s : ℝ} (h : RegularFlagSlice A s)
    {p : M} (hp : p ∈ A.core) (he : ¬ FlagConfiguration.regularSingle (A := A) s p) :
    Injective (mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagProjectionSpace)
      (A.projection s) p) :=
  not_not.mp fun hb => he (h.single p hp (.inl hb))

/-- The analytic interface for model classification (F l.599–601).
Each chart is on an actual incidence stratum of the family. After resolving
the interior branches of the two movies, `BranchEnd.Transverse.perturbation`
constructs a relative family satisfying these conditions (F l.587–601). -/
structure FlagGeneric (A : FlagFamily M) : Prop where
  ordinary_slice : ∀ s ∈ Icc (0 : ℝ) 1, A.IsNonexceptional s → RegularFlagSlice A s
  branch_charts : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ A.core, A.IsBranch s p →
    Nonempty (FlagBranchChart A s p)
  double_charts : ∀ q : A.multiple 2, q.val.1 ∈ Icc (0 : ℝ) 1 →
    (∀ i, q.val.2 i ∈ A.core) → Nonempty (FlagStratumChart (A.multiple 2) q FlagSourcePlane)
  triple_charts : ∀ q : A.multiple 3, q.val.1 ∈ Icc (0 : ℝ) 1 →
    (∀ i, q.val.2 i ∈ A.core) → Nonempty (FlagStratumChart (A.multiple 3) q ℝ)
  regular_multiple : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ q : A.multiple (k + 1),
    q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) → A.IsRegularMultiple q
  /-- All four triples participating in a quadruple are regular with outer time fixed. -/
  quadruple_triple_regular : ∀ q : A.multiple 4, q.val.1 ∈ Icc (0 : ℝ) 1 →
    (∀ i, q.val.2 i ∈ A.core) → ∀ i : Fin 3 ↪ Fin 4,
    A.IsRegularTripleAtTime q.val.1 (q.val.2 ∘ i)
  /-- Every participating pair gives a transverse planar crossing at the quadruple height. -/
  quadruple_still_transverse : ∀ q : A.multiple 4, q.val.1 ∈ Icc (0 : ℝ) 1 →
    (∀ i, q.val.2 i ∈ A.core) → ∀ i : Fin 2 ↪ Fin 4,
    A.IsTransverseStillPair q.val.1 (q.val.2 ∘ i)
  no_quintuple : ∀ q : A.multiple 5, q.val.1 ∈ Icc (0 : ℝ) 1 → ¬∀ i, q.val.2 i ∈ A.core
  branch_nondegenerate : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ A.core,
    ∀ b : FlagBranchChart A s p,
      (fderiv ℝ b.reduced.time 0 (1, 0) ≠ 0 ∧ b.reduced.jacobian 0 ≠ 0) ∨
        b.reduced.IsBranchFold ∨ b.reduced.IsHorizontal
  /-- Test every counted branch/separate coincidence, including candidates that
  would fail the ordinary-branch or mixed Morse minors (F l.587–601). -/
  branch_through_sheet_nondegenerate : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ A.core, ∀ q ∈ A.core,
    p ≠ q → A.IsBranch s p → ¬A.IsBranch s q → A.projection s p = A.projection s q →
    FlagConfiguration.ordinaryMixedPassage (A := A) s p q
  /-- Every triple containing an R2 on the counted core has transverse MM6 passage
  (F l.578–601). This retains the incidence-only candidates in the genericity test. -/
  mm6_passage : ∀ q : A.multiple 3, q.val.1 ∈ Icc (0 : ℝ) 1 →
    (∀ i, q.val.2 i ∈ A.core) → FlagConfiguration.containsDoubleExtremum q →
      FlagConfiguration.mm6Passage q
  /-- Test the raw projection minors at every counted reduced boundary fold
  (F l.587–601), even if the physical incidence is nontransverse. -/
  branch_fold_rank : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ A.core, ∀ b : FlagBranchChart A s p,
    b.reduced.IsBranchFold → A.IsRegularFamilyBranch s p
  /-- A fold of triple time must retain three crossing still pairs (F l.599–601). -/
  triple_fold_pairs : ∀ q : A.multiple 3, q.val.1 ∈ Icc (0 : ℝ) 1 →
    (∀ i, q.val.2 i ∈ A.core) → ∀ d : FlagStratumChart (A.multiple 3) q ℝ,
    deriv d.time 0 = 0 → ∀ pair : Fin 2 ↪ Fin 3,
      A.IsTransverseStillPair q.val.1 (q.val.2 ∘ pair)
  /-- A scalar birth–death on the counted core has immersive projection
  (F l.587–601, MM11). -/
  birth_death_immersed : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ A.core,
    A.IsHeightBirthDeath s p → ¬A.IsBranch s p
  /-- A height-critical projection branch on the counted core has ordinary
  MM12/13 rank, also at candidates failing the tests (F l.599–601). -/
  morse_branch_regular : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ A.core,
    A.IsHeightCritical s p → A.IsBranch s p → A.MorseBranchRegular s p
  /-- Horizontal resolved events require Whitney rank before odd division
  (F l.599–601, MM7). -/
  horizontal_branch_regular : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ A.core,
    ¬A.IsHeightCritical s p → ∀ b : FlagBranchChart A s p,
      b.reduced.IsHorizontal → A.IsTransverseHeightBranch s p
  /-- At a mixed height critical point the actual double height is Morse,
  including when the critical sheet is a saddle (F l.599–601, MM14/15). -/
  morse_sheet_regular : ∀ q : A.multiple 2, q.val.1 ∈ Icc (0 : ℝ) 1 →
    (∀ i, q.val.2 i ∈ A.core) → A.IsHeightCritical q.val.1 (q.val.2 0) →
    A.MorseSheetRegular q.val.1 q.val.2
  /-- At a double confluence the Hessian of outer time on its stratum is
  nonzero along the constant-height tangent (F l.599–601, MM3/4). -/
  confluence_height_tangent : ∀ q : A.multiple 2, q.val.1 ∈ Icc (0 : ℝ) 1 →
    (∀ i, q.val.2 i ∈ A.core) →
    ∀ d : FlagStratumChart (A.multiple 2) q FlagSourcePlane, fderiv ℝ d.time 0 = 0 →
    ∀ v : FlagSourcePlane, v ≠ 0 → fderiv ℝ (d.height A 0) 0 v = 0 →
      flagHessian d.time 0 v ≠ 0
  finite_exceptional : (univ : Set (ExceptionalPoint A)).Finite
  separated_exceptional_times : Injective (fun q : ExceptionalPoint A => q.parameter)

end ExoticS4.Movie
