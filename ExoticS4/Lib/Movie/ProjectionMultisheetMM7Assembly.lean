/-
Unified pure-library assembly for smooth projection double-point perturbations,
configuration diagonals, Hadamard divided differences, Whitney branch charts,
reduced and framed MM7 height normalization, split branch graphs, projection
atlas adapters, distinct and relative multisheet incidence, and crossing and
tangency/R2-fold readings (GM.3; Paper F l.587–601, 1298–1319; Bar-Natan
Fig. 12; S8 §§2–5).
-/
module

public import ExoticS4.Lib.Movie.ProjectionDoublePoints
public import ExoticS4.Lib.Movie.ProjectionDiagonal
public import ExoticS4.Lib.Movie.ProjectionDividedDifference
public import ExoticS4.Lib.Movie.ProjectionBranch
public import ExoticS4.Lib.Movie.ProjectionMM7Normalization
public import ExoticS4.Lib.Movie.ProjectionMM7FramedNormalization
public import ExoticS4.Lib.Movie.ProjectionMM7SplitGraph
public import ExoticS4.Lib.Movie.ProjectionAtlasAdapters
public import ExoticS4.Lib.Movie.ProjectionMultisheet
public import ExoticS4.Lib.Movie.ProjectionRelativeMultisheet
public import ExoticS4.Lib.Movie.ProjectionCrossingReading
public import ExoticS4.Lib.Movie.ProjectionTangencyReading

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection Multisheet & MM7 Normalization Unifying Assembly

This pure-library assembly unifies twelve `ExoticS4.Lib.Movie.Projection*`
leaves into five cohesive geometric, analytic, and differential-topological
packages covering smooth projection perturbations, branch-point resolutions,
framed MM7 normalization, multisheet incidence, and local still/fold readings
(Paper F l.587–601, 1298–1319; Bar-Natan Fig. 12; S8 §§2–5):

1. **Section 1 — Projection Double Points, Diagonal, Divided Difference &
   Branch Charts:**
   Unifies `ProjectionDoublePoints`, `ProjectionDiagonal`,
   `ProjectionDividedDifference`, and `ProjectionBranch`. Bundles supported
   double-sheet perturbations with shared stationary parameter end collars and
   full framed-germ transport, proves diagonal immersion exclusion for perturbed
   families, computes the exact Hadamard divided differences of both the
   standard Whitney branch projection and arbitrary even `HeightGraph` branch
   models, and packages chart-transported branch resolutions and finite height
   fibers.

2. **Section 2 — Projection MM7 Normalization, Framed Normalization & Split
   Graphs:**
   Unifies `ProjectionMM7Normalization`, `ProjectionMM7FramedNormalization`,
   and `ProjectionMM7SplitGraph`. Packages the reduced MM7 chart with its
   induced R2 fold locus and unique boundary exceptional point, proves evenness
   and resolved closure for `framedModelHeight`, establishes the additive
   1-parameter shear group on split branch graphs, and composes split-graph
   factorization, lateral shearing, reduced MM7 normalization, and compactly
   supported framed ambient diffeotopies into a combined normal-form construction.

3. **Section 3 — Projection Atlas Adapters, Multisheet & Relative Multisheet
   Incidence:**
   Unifies `ProjectionAtlasAdapters`, `ProjectionMultisheet`, and
   `ProjectionRelativeMultisheet`. Establishes local-germ invariance for
   multisheet differences and lifts polynomial multisheet perturbations from
   global smooth maps to open-domain chart restrictions and standard manifold
   atlases, packages `SupportedMultisheetPerturbation` with simultaneous `C^5`,
   Lipschitz, collar, and framed-germ certificates, wires T8 product-crossing
   collars directly into relative multisheet transversality, and records the
   5-sheet regular-multiplicity ceiling alongside the parallel-ribbon negative
   control.

4. **Section 4 — Crossing Readings & Tangency/R2-Fold Readings Package:**
   Unifies `ProjectionCrossingReading` and `ProjectionTangencyReading`.
   Packages certified transverse still-pair crossing readings with canonical
   over/under indices, orientation-flip sign laws, spacetime incidence rank,
   and simultaneous neighborhood certificates, together with `C^n` R2 tangency
   fold readings featuring the birth/death Morse index dichotomy, symmetric
   branch height equality, and depth-order compatibility with nearby crossing
   readings.

5. **Section 5 — Combined Projection Multisheet & MM7 Normalization Assembly:**
   Combines twelve modules into bundled suites and synthesis theorems covering smooth projection
   perturbations, branch and framed MM7 normalization, multisheet and relative atlas
   transversality, and local crossing and tangency evaluations.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Movie.ProjectionMultisheetMM7Assembly

open ContinuousLinearMap Filter Function Set TauCeti
open ExoticS4.Movie
open scoped ContDiff Manifold NNReal Topology

/-! ### Section 1: Projection Double Points, Diagonal, Divided Difference & Branch Charts -/

section DoubleDiagonalBranch

variable {X V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Bundled double-sheet perturbation package in `E4`, pairing a
`SupportedDoubleSheetPerturbation` with an explicit open stationary collar
around both parameter endpoints `0` and `1` (F l.599–601). -/
structure DoubleSheetFramedPerturbationPackage
    (π : E4 →L[ℝ] W) (e e₁ : ℝ × X → E4)
    (Q : Set (ℝ × (X × X))) (U : Set E4) where
  /-- The underlying supported double-sheet perturbation. -/
  perturbation : SupportedDoubleSheetPerturbation π e e₁ Q U
  /-- Open parameter collar around both endpoints `0` and `1`. -/
  endCollar : Set ℝ
  /-- The end collar is open in `ℝ`. -/
  isOpen_endCollar : IsOpen endCollar
  /-- Parameter `0` lies in the stationary end collar. -/
  zero_mem_endCollar : (0 : ℝ) ∈ endCollar
  /-- Parameter `1` lies in the stationary end collar. -/
  one_mem_endCollar : (1 : ℝ) ∈ endCollar
  /-- The ambient displacement vanishes identically on the end collar. -/
  stationary_on_endCollar : ∀ s ∈ endCollar, ∀ y : E4,
    perturbation.displacement (s, y) = 0

namespace DoubleSheetFramedPerturbationPackage

variable {π : E4 →L[ℝ] W} {e e₁ : ℝ × X → E4}
  {Q : Set (ℝ × (X × X))} {U : Set E4}

/-- Promote any `SupportedDoubleSheetPerturbation` in `E4` to a
`DoubleSheetFramedPerturbationPackage` by extracting its compact-support
stationary parameter end collars (F l.599–601). -/
def ofPerturbation (P : SupportedDoubleSheetPerturbation π e e₁ Q U) :
    DoubleSheetFramedPerturbationPackage π e e₁ Q U :=
  let h := P.parameter_end_collars
  { perturbation := P
    endCollar := Classical.choose h
    isOpen_endCollar := (Classical.choose_spec h).1
    zero_mem_endCollar := (Classical.choose_spec h).2.1
    one_mem_endCollar := (Classical.choose_spec h).2.2.1
    stationary_on_endCollar := (Classical.choose_spec h).2.2.2 }

/-- The ambient diffeomorphism at parameter `s` induced by the package. -/
def diffeomorph (pkg : DoubleSheetFramedPerturbationPackage π e e₁ Q U)
    (s : ℝ) : E4 ≃ₘ^∞⟮𝓘(ℝ, E4), 𝓘(ℝ, E4)⟯ E4 :=
  pkg.perturbation.diffeomorph s

/-- On the stationary end collar, the ambient diffeomorphism is the identity at
every point of `E4` (F l.599–601). -/
theorem diffeomorph_eq_id_on_endCollar
    (pkg : DoubleSheetFramedPerturbationPackage π e e₁ Q U)
    {s : ℝ} (hs : s ∈ pkg.endCollar) (y : E4) :
    pkg.diffeomorph s y = y := by
  simp [diffeomorph, pkg.stationary_on_endCollar s hs y]

/-- On the stationary end collar, the full transported framing defining
function agrees identically with `S.f` on all of `E4` (F l.596–601). -/
theorem defining_germ_on_endCollar
    (pkg : DoubleSheetFramedPerturbationPackage π e e₁ Q U)
    (S : SurfaceData E4) {s : ℝ} (hs : s ∈ pkg.endCollar) (y : E4) :
    (S.map (pkg.diffeomorph s).toEquiv).f y = S.f y := by
  have h := pkg.perturbation.defining_germ_slice S s y
  simpa [diffeomorph, pkg.stationary_on_endCollar s hs y] using h

/-- Outside the allowed open region `U`, the full transported defining function
agrees with `S.f` for every parameter `s` (F l.596–601). -/
theorem defining_germ_outside
    (pkg : DoubleSheetFramedPerturbationPackage π e e₁ Q U)
    (S : SurfaceData E4) (s : ℝ) {y : E4} (hy : y ∉ U) :
    (S.map (pkg.diffeomorph s).toEquiv).f y = S.f y :=
  pkg.perturbation.defining_germ_outside S s hy

/-- Full framed-surface transport at every time slice `s` (F l.596–601). -/
theorem framed_slice
    (pkg : DoubleSheetFramedPerturbationPackage π e e₁ Q U)
    {S : SurfaceData E4} {hole : Set E4} (hS : IsFramedSurface S hole) (s : ℝ) :
    IsFramedSurface (S.map (pkg.diffeomorph s).toEquiv)
      (pkg.diffeomorph s '' hole) :=
  pkg.perturbation.framed_slice hS s

/-- Extract a compactly supported relative framed diffeotopy realizing the
time-`s` perturbation with exact carrier and defining-germ transport
(F l.596–601). -/
theorem exists_relativeFramedSlice
    (pkg : DoubleSheetFramedPerturbationPackage π e e₁ Q U)
    {S : SurfaceData E4} {hole : Set E4} (hS : IsFramedSurface S hole)
    (hcarrier : IsCompact S.carrier) (hU : IsOpen U) (s : ℝ) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4, ∃ K : Set E4, IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∉ U, Φ (t, x) = x) ∧
      IsFramedSurface (S.map Φ.final.toEquiv) (Φ.final '' hole) ∧
      (S.map Φ.final.toEquiv).carrier =
        (fun x => x + pkg.perturbation.displacement (s, x)) '' S.carrier ∧
      (∀ x, (S.map Φ.final.toEquiv).f (Φ.final x) = S.f x) ∧
      ∀ x ∉ U, (S.map Φ.final.toEquiv).f x = S.f x :=
  pkg.perturbation.exists_relativeFramedSlice hS hcarrier hU s

/-- Construct a `DoubleSheetFramedPerturbationPackage` from two separated
compact tracks of an actual smooth embedded family in `E4`, preserving the
embedding of the entire source manifold at every parameter (F l.599–601). -/
theorem exists_of_embeddedFamily
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ W]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    (A : ℝ → M → E4)
    (hA : ∀ s, Manifold.IsSmoothEmbedding I 𝓘(ℝ, E4) ∞ (A s))
    (c₀ c₁ : X → M)
    (he₀ : ContDiff ℝ ∞ (fun z : ℝ × X => A z.1 (c₀ z.2)))
    (he₁ : ContDiff ℝ ∞ (fun z : ℝ × X => A z.1 (c₁ z.2)))
    (π : E4 →L[ℝ] W) (lift : W →L[ℝ] E4) (hlift : ∀ w, π (lift w) = w)
    {U : Set E4} {K₀ K₁ O₀ O₁ : Set (ℝ × E4)}
    (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hO₀ : IsOpen O₀) (hO₁ : IsOpen O₁) (hdisj : Disjoint O₀ O₁)
    (h₀ : K₀ ⊆ O₀) (h₁ : K₁ ⊆ O₁) (hO : O₀ ∪ O₁ ⊆ Ioo 0 1 ×ˢ U)
    {Q : Set (ℝ × (X × X))}
    (htrack₀ : ∀ z ∈ Q, (z.1, A z.1 (c₀ z.2.1)) ∈ K₀)
    (htrack₁ : ∀ z ∈ Q, (z.1, A z.1 (c₁ z.2.2)) ∈ K₁) :
    ∃ pkg : DoubleSheetFramedPerturbationPackage π
        (fun z : ℝ × X => A z.1 (c₀ z.2))
        (fun z : ℝ × X => A z.1 (c₁ z.2)) Q U,
      ∀ s, Manifold.IsSmoothEmbedding I 𝓘(ℝ, E4) ∞
        (fun x => A s x + pkg.perturbation.displacement (s, A s x)) := by
  obtain ⟨P, hEmb⟩ := exists_supportedDoubleSheetPerturbation_embeddedFamily A hA
    c₀ c₁ he₀ he₁ π lift hlift hK₀ hK₁ hO₀ hO₁ hdisj h₀ h₁ hO htrack₀ htrack₁
  exact ⟨ofPerturbation P, hEmb⟩

end DoubleSheetFramedPerturbationPackage

/-- Every chart of a `SupportedProjectionAtlasPerturbation` induces the exact
same time-indexed ambient diffeomorphism (F l.599–601). -/
theorem SupportedProjectionAtlasPerturbation.diffeomorph_chart_eq
    {ι : Type*} [CompleteSpace V]
    {π : V →L[ℝ] W} {e e₁ : ι → ℝ × X → V}
    {Q : ι → Set (ℝ × (X × X))} {U : Set V}
    (P : SupportedProjectionAtlasPerturbation π e e₁ Q U)
    (i j : ι) (s : ℝ) (y : V) :
    (P.chart i).diffeomorph s y = (P.chart j).diffeomorph s y := by
  simp [SupportedProjectionAtlasPerturbation.chart]

/-- A single open stationary collar around both endpoints `0` and `1` works
simultaneously for all charts of a `SupportedProjectionAtlasPerturbation`
(F l.599–601). -/
theorem SupportedProjectionAtlasPerturbation.shared_parameter_end_collars
    {ι : Type*} [Nonempty ι]
    {π : V →L[ℝ] W} {e e₁ : ι → ℝ × X → V}
    {Q : ι → Set (ℝ × (X × X))} {U : Set V}
    (P : SupportedProjectionAtlasPerturbation π e e₁ Q U) :
    ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧
      ∀ s ∈ T, ∀ y : V, P.displacement (s, y) = 0 :=
  (P.chart (Classical.choice inferInstance)).parameter_end_collars

/-- Promote any chart `i` of a `SupportedProjectionAtlasPerturbation` in `E4`
to a `DoubleSheetFramedPerturbationPackage` sharing the common ambient
displacement (F l.599–601). -/
def SupportedProjectionAtlasPerturbation.toFramedPackage
    {ι : Type*} {π : E4 →L[ℝ] W} {e e₁ : ι → ℝ × X → E4}
    {Q : ι → Set (ℝ × (X × X))} {U : Set E4}
    (P : SupportedProjectionAtlasPerturbation π e e₁ Q U) (i : ι) :
    DoubleSheetFramedPerturbationPackage π (e i) (e₁ i) (Q i) U :=
  DoubleSheetFramedPerturbationPackage.ofPerturbation (P.chart i)

/-- Combining `ProjectionDoublePoints` and `ProjectionDiagonal`: if a
perturbed sheet projection `z ↦ π (e z + P.displacement (z.1, e z))` has
injective spatial derivative at `q`, then off-diagonal perturbed double points
cannot accumulate at the diagonal `(q.1, (q.2, q.2))` (F l.599–601). -/
theorem SupportedDoubleSheetPerturbation.notMem_closure_perturbedDoublePoints_of_immersion
    [FiniteDimensional ℝ X]
    {π : V →L[ℝ] W} {e e₁ : ℝ × X → V} {Q : Set (ℝ × (X × X))} {U : Set V}
    (P : SupportedDoubleSheetPerturbation π e e₁ Q U)
    (he : ContDiff ℝ ∞ e) (q : ℝ × X)
    (hinj : Injective (fderiv ℝ
      (fun x => π (e (q.1, x) + P.displacement (q.1, e (q.1, x)))) q.2)) :
    (q.1, (q.2, q.2)) ∉ closure
      {z : ℝ × (X × X) | z.2.1 ≠ z.2.2 ∧
        π (e (z.1, z.2.1) + P.displacement (z.1, e (z.1, z.2.1))) =
          π (e (z.1, z.2.2) + P.displacement (z.1, e (z.1, z.2.2)))} :=
  notMem_closure_doublePoints_of_immersion (π.contDiff.comp (P.smooth_perturbed he)) q hinj

/-- On the protected exterior `Uᶜ`, a supported double-sheet perturbation leaves
the projected sheet difference literally identical to the unperturbed difference
(F l.599–601). -/
theorem SupportedDoubleSheetPerturbation.sheetDifference_eq_unperturbed_outside
    {π : V →L[ℝ] W} {e e₁ : ℝ × X → V} {Q : Set (ℝ × (X × X))} {U : Set V}
    (P : SupportedDoubleSheetPerturbation π e e₁ Q U) (z : ℝ × (X × X))
    (h₀ : e (z.1, z.2.1) ∉ U) (h₁ : e₁ (z.1, z.2.2) ∉ U) :
    sheetDifference π e e₁ P.displacement z =
      π (e (z.1, z.2.1)) - π (e₁ (z.1, z.2.2)) := by
  simp [sheetDifference, P.displacement_eq_zero_outside z.1 h₀,
    P.displacement_eq_zero_outside z.1 h₁]

/-- At any inactive parameter `s ∉ Ioo 0 1`, a supported double-sheet
perturbation leaves the projected sheet difference equal to the unperturbed
difference (F l.599–601). -/
theorem SupportedDoubleSheetPerturbation.sheetDifference_eq_unperturbed_parameter
    {π : V →L[ℝ] W} {e e₁ : ℝ × X → V} {Q : Set (ℝ × (X × X))} {U : Set V}
    (P : SupportedDoubleSheetPerturbation π e e₁ Q U) {z : ℝ × (X × X)}
    (hs : z.1 ∉ Ioo (0 : ℝ) 1) :
    sheetDifference π e e₁ P.displacement z =
      π (e (z.1, z.2.1)) - π (e₁ (z.1, z.2.2)) := by
  simp [sheetDifference, P.displacement_eq_zero_parameter hs]

/-! #### Cross-leaf bridge: Divided differences, Whitney branch, and `HeightGraph` -/

/-- Remaining two coordinates of the standard Whitney branch projection
`(x, y) ↦ (x, y², x * y)` in the `ProjectionDividedDifference` format,
retaining passive outer time `s` (GM.3, F l.599–601). -/
def whitneyRemaining (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  (z.2 ^ 2, z.1.2 * z.2)

/-- Joint smoothness of `whitneyRemaining`. -/
theorem smooth_whitneyRemaining : ContDiff ℝ ∞ whitneyRemaining := by
  unfold whitneyRemaining
  fun_prop

/-- Exact identification between `ProjectionDividedDifference.normalizedProjection`
of `whitneyRemaining` and `ProjectionBranch.projection` (F l.599–601). -/
theorem normalizedProjection_whitneyRemaining (s : ℝ) (p : ℝ × ℝ) :
    ProjectionDividedDifference.normalizedProjection whitneyRemaining s p =
      ProjectionBranch.projection p :=
  rfl

/-- Exact identification between `ProjectionDividedDifference.normalizedLift` of
`whitneyRemaining` and `ProjectionBranch.lift` (F l.599–601). -/
theorem normalizedLift_whitneyRemaining (s : ℝ) (p : ℝ × ℝ) :
    ProjectionDividedDifference.normalizedLift whitneyRemaining s p =
      ProjectionBranch.lift p :=
  rfl

/-- Exact computation of the centered difference of the Whitney branch model:
`centeredDifference whitneyRemaining (((s, x), m), u) = (2 * u) • (2 * m, x)`. -/
theorem centeredDifference_whitneyRemaining (s x m u : ℝ) :
    ProjectionDividedDifference.centeredDifference whitneyRemaining (((s, x), m), u) =
      (2 * u) • ((2 * m, x) : ℝ × ℝ) := by
  ext <;> simp [ProjectionDividedDifference.centeredDifference, whitneyRemaining] <;> ring

/-- Exact closed-form evaluation of the smooth Hadamard divided difference of
the Whitney branch projection on all of space-time, including the source
diagonal `u = 0` (GM.3, F l.599–601). -/
theorem dividedDifference_whitneyRemaining (s x m u : ℝ) :
    ProjectionDividedDifference.dividedDifference whitneyRemaining (((s, x), m), u) =
      (2 * m, x) := by
  by_cases hu : u = 0
  · subst hu
    rw [ProjectionDividedDifference.dividedDifference_diagonal]
    have hD : HasDerivAt (fun y : ℝ => whitneyRemaining ((s, x), y)) (2 * m, x) m := by
      convert ((hasDerivAt_id m).pow 2).prodMk ((hasDerivAt_id m).const_mul x) using 1
      · rfl
      · ext <;> simp
    have hslice := fderiv_slice_right
      (smooth_whitneyRemaining.differentiable (by simp) ((s, x), m))
    have hval := congrArg (fun L : ℝ →L[ℝ] (ℝ × ℝ) => L 1) (hslice.symm.trans hD.hasFDerivAt.fderiv)
    simpa using hval
  · apply smul_right_injective (ℝ × ℝ) (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hu)
    dsimp only
    rw [← ProjectionDividedDifference.centeredDifference_eq smooth_whitneyRemaining (s, x) m u,
      centeredDifference_whitneyRemaining]

/-- The Whitney branch divided difference vanishes precisely at `(x, m) = (0, 0)`,
independently of outer time `s` and half-secant `u` (F l.599–601). -/
theorem dividedDifference_whitneyRemaining_eq_zero_iff (s x m u : ℝ) :
    ProjectionDividedDifference.dividedDifference whitneyRemaining (((s, x), m), u) = 0 ↔
      x = 0 ∧ m = 0 := by
  rw [dividedDifference_whitneyRemaining, Prod.ext_iff]
  simp [and_comm]

/-- Cross-leaf characterization of off-diagonal Whitney double points via the
smooth Hadamard divided difference: for `u ≠ 0`, opposite points
`(x, m ± u)` form a `ProjectionBranch.doublePoints` configuration if and only
if the Whitney divided difference vanishes (F l.599–601). -/
theorem whitney_dividedDifference_iff_mem_doublePoints (s x m u : ℝ) (hu : u ≠ 0) :
    ProjectionDividedDifference.dividedDifference whitneyRemaining (((s, x), m), u) = 0 ↔
      (s, ((x, m + u), (x, m - u))) ∈ ProjectionBranch.doublePoints := by
  rw [← ProjectionDividedDifference.normalizedProjection_eq_iff smooth_whitneyRemaining s x m u hu,
    normalizedProjection_whitneyRemaining, normalizedProjection_whitneyRemaining]
  constructor
  · intro h
    refine ⟨?_, h⟩
    intro heq
    have h2 : m + u = m - u := congrArg Prod.snd heq
    exact hu (by linarith)
  · exact fun h => h.2

/-- Cross-leaf equivalence on the Whitney diagonal: vanishing of the diagonal
divided difference, singular-diagonal closure membership, and rank drop of
`ProjectionBranch.projection` are all equivalent (F l.599–601). -/
theorem whitney_diagonal_divisor_iff_closure_and_rank_drop (s : ℝ) (p : ℝ × ℝ) :
    ProjectionDividedDifference.dividedDifference whitneyRemaining (((s, p.1), p.2), 0) = 0 ↔
      (s, (p, p)) ∈ closure ProjectionBranch.doublePoints ∧
      ¬ Injective (fderiv ℝ ProjectionBranch.projection p) := by
  have h1 := ProjectionBranch.diagonal_mem_closure_iff s p
  have h2 := ProjectionBranch.diagonal_mem_closure_iff_rank_drop s p
  rw [dividedDifference_whitneyRemaining_eq_zero_iff, ← h2, h1, and_self, Prod.ext_iff]

/-- Cross-leaf bridge between `ProjectionDividedDifference` and
`ProjectionDiagonal`: for any smooth remaining projection `g : ℝ × ℝ → W`,
nonvanishing of the diagonal divided difference at `q` forces local immersion
and therefore excludes off-diagonal double-point accumulation at `(s, (q, q))`
(GM.3, F l.599–601). -/
theorem notMem_closure_doublePoints_of_dividedDifference_ne_zero
    [CompleteSpace W]
    {g : ℝ × ℝ → W} (hg : ContDiff ℝ ∞ g) (s : ℝ) (q : ℝ × ℝ)
    (hdiv : ProjectionDividedDifference.dividedDifference g (q, 0) ≠ 0) :
    (s, (q, q)) ∉ closure
      {z : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) | z.2.1 ≠ z.2.2 ∧
        (z.2.1.1, g z.2.1) = (z.2.2.1, g z.2.2)} := by
  have hinj : Injective (fderiv ℝ (fun r : ℝ × ℝ => (r.1, g r)) q) :=
    (ProjectionDividedDifference.injective_fderiv_projection_iff hg q).mpr hdiv
  have hsmooth : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => (z.2.1, g z.2)) :=
    contDiff_snd.fst.prodMk (hg.comp contDiff_snd)
  simpa using notMem_closure_doublePoints_of_immersion hsmooth (s, q) hinj

/-- Remaining coordinates of a `HeightGraph` branch projection
`(t, y) ↦ ((t - q (s, y)) * y, y², t)` cast into `ProjectionDividedDifference`
form with `t` as the retained first source coordinate (F l.596–601). -/
def heightGraphRemaining (q : ℝ × ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  ((z.1.2 - q (z.1.1, z.2)) * z.2, z.2 ^ 2)

/-- Smoothness of `heightGraphRemaining q` whenever the double-curve height `q`
is smooth. -/
theorem smooth_heightGraphRemaining {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (heightGraphRemaining q) := by
  unfold heightGraphRemaining
  fun_prop

/-- For any even smooth branch height `q`, the centered difference of
`heightGraphRemaining q` at midpoint `m = 0` factors explicitly through
`(t - q (s, u), 0)` (F l.596–601). -/
theorem centeredDifference_heightGraphRemaining_zero
    {q : ℝ × ℝ → ℝ} (heven : ∀ s y, q (s, -y) = q (s, y)) (s t u : ℝ) :
    ProjectionDividedDifference.centeredDifference (heightGraphRemaining q) (((s, t), 0), u) =
      (2 * u) • ((t - q (s, u), 0) : ℝ × ℝ) := by
  ext
  · simp only [ProjectionDividedDifference.centeredDifference, heightGraphRemaining,
      heven s u, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, zero_add, zero_sub]
    ring
  · simp [ProjectionDividedDifference.centeredDifference, heightGraphRemaining]

/-- Exact closed-form evaluation of the Hadamard divided difference of an even
smooth `HeightGraph` model along the symmetry locus `m = 0`, including on the
diagonal `u = 0` (F l.596–601). -/
theorem dividedDifference_heightGraphRemaining_zero
    {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (heven : ∀ s y, q (s, -y) = q (s, y)) (s t u : ℝ) :
    ProjectionDividedDifference.dividedDifference (heightGraphRemaining q) (((s, t), 0), u) =
      (t - q (s, u), 0) := by
  by_cases hu : u = 0
  · subst hu
    rw [ProjectionDividedDifference.dividedDifference_diagonal]
    have hqslice : DifferentiableAt ℝ (fun y : ℝ => q (s, y)) 0 :=
      (hq.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0
    have hsub : HasDerivAt (fun y : ℝ => t - q (s, y)) (0 - deriv (fun y => q (s, y)) 0) 0 :=
      (hasDerivAt_const (0 : ℝ) t).sub hqslice.hasDerivAt
    have h1 : HasDerivAt (fun y : ℝ => (t - q (s, y)) * y) (t - q (s, 0)) 0 := by
      convert hsub.mul (hasDerivAt_id (0 : ℝ)) using 1
      · rfl
      · simp
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) 0 0 := by
      convert (hasDerivAt_id (0 : ℝ)).pow 2 using 1
      · rfl
      · simp
    have hD : HasDerivAt (fun y : ℝ => heightGraphRemaining q ((s, t), y))
        (t - q (s, 0), 0) 0 := h1.prodMk h2
    have hslice := fderiv_slice_right
      ((smooth_heightGraphRemaining hq).differentiable (by simp) ((s, t), 0))
    have hval := congrArg (fun L : ℝ →L[ℝ] (ℝ × ℝ) => L 1) (hslice.symm.trans hD.hasFDerivAt.fderiv)
    simpa using hval
  · apply smul_right_injective (ℝ × ℝ) (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hu)
    dsimp only
    rw [← ProjectionDividedDifference.centeredDifference_eq
        (smooth_heightGraphRemaining hq) (s, t) 0 u,
      centeredDifference_heightGraphRemaining_zero heven]

/-- Cross-leaf characterization: for any even smooth branch height `q`, the
`m = 0` zero locus of `dividedDifference (heightGraphRemaining q)` is
identical to the compactified `HeightGraph` double-point sheet
`closure (HeightGraph.doublePoints q)` (F l.596–601). -/
theorem dividedDifference_heightGraphRemaining_eq_zero_iff_closure
    {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (heven : ∀ s y, q (s, -y) = q (s, y)) (s t u : ℝ) :
    ProjectionDividedDifference.dividedDifference (heightGraphRemaining q) (((s, t), 0), u) = 0 ↔
      (s, ((t, u), (t, -u))) ∈ closure (ProjectionBranch.HeightGraph.doublePoints q) := by
  rw [dividedDifference_heightGraphRemaining_zero hq heven, Prod.ext_iff,
    ProjectionBranch.HeightGraph.closure_doublePoints hq.continuous heven]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_eq_zero, and_true, mem_range]
  constructor
  · intro ht
    exact ⟨(s, u), by simp [ProjectionBranch.HeightGraph.resolve, ht]⟩
  · rintro ⟨⟨s', u'⟩, h⟩
    have hs : s' = s := congrArg Prod.fst h
    have hu : u' = u := congrArg (fun z : ProjectionBranch.Configuration => z.2.1.2) h
    have ht : q (s', u') = t := congrArg (fun z : ProjectionBranch.Configuration => z.2.1.1) h
    subst hs; subst hu; exact ht.symm

/-- Specialized to the standard MM7 height `q (s, y) = y⁴ - s y²`, the
`m = 0` divided difference equals `(t - (u⁴ - s u²), 0)` (S8 §2.3). -/
theorem dividedDifference_mm7_zero (s t u : ℝ) :
    ProjectionDividedDifference.dividedDifference
        (heightGraphRemaining ProjectionBranch.MM7.height) (((s, t), 0), u) =
      (t - (u ^ 4 - s * u ^ 2), 0) := by
  rw [dividedDifference_heightGraphRemaining_zero
    ProjectionBranch.MM7.smooth_height ProjectionBranch.MM7.even_height]
  rfl

/-- In any Whitney branch chart `B s (projection (c p))` with injective
parameter-dependent target maps `B s`, no three distinct source points share a
projected image (F l.587–601). -/
theorem no_triple_in_branchChart {M Y : Type*} [TopologicalSpace M]
    (c : M ≃ₜ ℝ × ℝ) (B : ℝ → (ℝ × (ℝ × ℝ)) → Y) (hB : ∀ s, Injective (B s))
    (s : ℝ) {p q r : M} (hpq : p ≠ q)
    (hq : B s (ProjectionBranch.projection (c p)) = B s (ProjectionBranch.projection (c q)))
    (hr : B s (ProjectionBranch.projection (c p)) = B s (ProjectionBranch.projection (c r))) :
    r = p ∨ r = q := by
  have hcpq : c p ≠ c q := fun h => hpq (c.injective h)
  have h := ProjectionBranch.no_triple (c p) (c q) (c r) hcpq (hB s hq) (hB s hr)
  exact h.imp (fun h' => c.injective h') (fun h' => c.injective h')

/-- Unified local branch-model package for an even smooth branch height `q`,
combining its smooth embedded 4D lift, injective differential, ordered normal
submersion tube, closed resolved double-point sheet, and exact Hadamard
divided-difference characterization (F l.587–601). -/
structure HeightGraphBranchPackage (q : ℝ × ℝ → ℝ) : Prop where
  /-- Joint smoothness of the double-curve height. -/
  smooth : ContDiff ℝ ∞ q
  /-- Sheet-interchange symmetry of the double-curve height. -/
  even : ∀ s y, q (s, -y) = q (s, y)

namespace HeightGraphBranchPackage

variable {q : ℝ × ℝ → ℝ}

/-- Every lifted slice is a smooth topological embedding with injective
differential everywhere, including at the projected branch point. -/
theorem lift_embedding_and_immersion (pkg : HeightGraphBranchPackage q) (s : ℝ) :
    ContDiff ℝ ∞ (ProjectionBranch.HeightGraph.lift q s) ∧
      Topology.IsEmbedding (ProjectionBranch.HeightGraph.lift q s) ∧
      ∀ p, Injective (fderiv ℝ (ProjectionBranch.HeightGraph.lift q s) p) :=
  ⟨ProjectionBranch.HeightGraph.smooth_lift_slice pkg.smooth s,
    ProjectionBranch.HeightGraph.isEmbedding_lift pkg.smooth s,
    ProjectionBranch.HeightGraph.injective_fderiv_lift pkg.smooth s⟩

/-- Full ordered normal submersion and zero-locus identification from
`FramedBranchModels` (F l.596–598). -/
theorem normal_submersion_and_zero_locus (pkg : HeightGraphBranchPackage q)
    (s : ℝ) (z : ProjectionBranch.HeightGraph.Ambient) :
    ContDiff ℝ ∞ (ProjectionBranch.HeightGraph.normal q s) ∧
      Surjective (fderiv ℝ (ProjectionBranch.HeightGraph.normal q s) z) ∧
      (ProjectionBranch.HeightGraph.normal q s z = 0 ↔
        z ∈ range (ProjectionBranch.HeightGraph.lift q s)) :=
  ⟨ProjectionBranch.HeightGraph.smooth_normal pkg.smooth s,
    ProjectionBranch.HeightGraph.surjective_fderiv_normal pkg.smooth s z,
    ProjectionBranch.HeightGraph.normal_eq_zero_iff pkg.smooth s z⟩

/-- Closed embedded resolution of the distinct double-point locus together with
its exact Hadamard divided-difference equation (F l.596–601). -/
theorem resolved_closure_and_divisor (pkg : HeightGraphBranchPackage q)
    (s t u : ℝ) :
    Topology.IsClosedEmbedding (ProjectionBranch.HeightGraph.resolve q) ∧
      closure (ProjectionBranch.HeightGraph.doublePoints q) =
        range (ProjectionBranch.HeightGraph.resolve q) ∧
      (ProjectionDividedDifference.dividedDifference (heightGraphRemaining q)
          (((s, t), 0), u) = 0 ↔
        (s, ((t, u), (t, -u))) ∈ closure (ProjectionBranch.HeightGraph.doublePoints q)) :=
  ⟨ProjectionBranch.HeightGraph.isClosedEmbedding_resolve pkg.smooth.continuous,
    ProjectionBranch.HeightGraph.closure_doublePoints pkg.smooth.continuous pkg.even,
    dividedDifference_heightGraphRemaining_eq_zero_iff_closure pkg.smooth pkg.even s t u⟩

/-- Canonical `HeightGraphBranchPackage` for the standard MM7 height model
`q (s, y) = y⁴ - s y²` (S8 §2.3). -/
theorem mm7 : HeightGraphBranchPackage ProjectionBranch.MM7.height where
  smooth := ProjectionBranch.MM7.smooth_height
  even := ProjectionBranch.MM7.even_height

end HeightGraphBranchPackage

end DoubleDiagonalBranch

/-! ### Section 2: Projection MM7 Normalization, Framed Normalization & Split Graphs -/

section MM7NormalizationAndSplitGraph

open ProjectionBranch
open ProjectionBranch.MM7

/-- Bundled reduced MM7 height normalization chart produced by
`ProjectionMM7Normalization.exists_reduced_height_chart` together with its
boundary-preserving, inward-derivative, and polynomial normal-form equations
(F l.599–601; S8 §5.1). -/
structure ReducedMM7ChartPackage (h : ℝ × ℝ → ℝ) where
  /-- The smooth local coordinate equivalence on the reduced `(s, ξ)` plane. -/
  chart : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)
  /-- Outer parameter reparametrization `σ` depending only on `s`. -/
  paramMap : ℝ → ℝ
  /-- Sign `ε ∈ {1, -1}` of the reduced MM7 normal form. -/
  sign : ℝ
  /-- Origin lies in the chart source. -/
  zero_mem_source : (0 : ℝ × ℝ) ∈ chart.source
  /-- Chart fixes the origin. -/
  map_zero : chart 0 = 0
  /-- Local smoothness of `chart` near the origin. -/
  smooth_chart : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ ∞ chart z
  /-- Local smoothness of `chart.symm` near the origin. -/
  smooth_symm : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ ∞ chart.symm z
  /-- First coordinate is the pure outer reparametrization `σ`. -/
  fst_eq : ∀ z, (chart z).1 = paramMap z.1
  /-- Boundary `ξ = 0` is preserved identically. -/
  boundary_eq : ∀ s, (chart (s, 0)).2 = 0
  /-- Inward vertical derivative at the origin is strictly positive. -/
  inward_deriv_pos : 0 < deriv (fun ξ => (chart (0, ξ)).2) 0
  /-- The sign is `±1`. -/
  sign_eq : sign = 1 ∨ sign = -1
  /-- Exact reduced MM7 polynomial normal form near the origin. -/
  normal_form : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
    h z - h (z.1, 0) = sign * reducedHeight (chart z)

namespace ReducedMM7ChartPackage

/-- Construct a `ReducedMM7ChartPackage` from the nondegenerate MM7 boundary
jet hypotheses (F l.599–601; S8 §5.1). -/
theorem exists_of_jet {h : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : W ∈ 𝓝 (0 : ℝ × ℝ)) (hsmooth : ContDiffOn ℝ ∞ h W)
    (hcrit : fderiv ℝ (fun v => h (0, v)) 0 = 0)
    (hH : (fderiv ℝ (fderiv ℝ (fun v => h (0, v))) 0).IsInvertible)
    (hmix : deriv (fun s => deriv (fun ξ => h (s, ξ)) 0) 0 ≠ 0) :
    Nonempty (ReducedMM7ChartPackage h) := by
  obtain ⟨e, σ, ε, h0, he0, hs, hsi, hfst, hb, hpos, hε, hnf⟩ :=
    exists_reduced_height_chart hW hsmooth hcrit hH hmix
  exact ⟨⟨e, σ, ε, h0, he0, hs, hsi, hfst, hb, hpos, hε, hnf⟩⟩

variable {h : ℝ × ℝ → ℝ} (pkg : ReducedMM7ChartPackage h)

/-- The outer reparametrization fixes `0`. -/
@[simp] theorem paramMap_zero : pkg.paramMap 0 = 0 := by
  simpa [pkg.map_zero] using (pkg.fst_eq 0).symm

/-- The normal-form sign is nonzero. -/
theorem sign_ne_zero : pkg.sign ≠ 0 := by
  rcases pkg.sign_eq with hs | hs <;> rw [hs] <;> norm_num

/-- Along the reduced boundary `ξ = 0`, the reduced MM7 polynomial vanishes. -/
theorem reducedHeight_on_boundary (s : ℝ) :
    reducedHeight (pkg.chart (s, 0)) = 0 := by
  simp [reducedHeight, pkg.boundary_eq s]

/-- Cross-leaf characterization of the off-diagonal R2 curve inside a reduced
MM7 chart: a point in the interior half-plane `0 < (chart z).2` satisfies
`reducedJacobian (chart z) = 0` iff `0 < paramMap z.1` and
`(chart z).2 = paramMap z.1 / 2` (F l.599–601; S8 §2.3, §5.1). -/
theorem r2_locus_iff (z : ℝ × ℝ) :
    0 < (pkg.chart z).2 ∧ reducedJacobian (pkg.chart z) = 0 ↔
      0 < pkg.paramMap z.1 ∧ (pkg.chart z).2 = pkg.paramMap z.1 / 2 := by
  have h := MM7.r2_iff (pkg.chart z).1 (pkg.chart z).2
  rw [Prod.mk.eta] at h
  rw [h, pkg.fst_eq z]

/-- Cross-leaf uniqueness of the boundary exceptional point inside the reduced
MM7 chart: the only point in `chart.source` on `ξ = 0` with vanishing reduced
Jacobian is the origin `(0, 0)` (F l.599–601; S8 §2.3, §5.1). -/
theorem boundary_exceptional_unique {z : ℝ × ℝ} (hz : z ∈ pkg.chart.source)
    (hb : z.2 = 0) (hJ : reducedJacobian (pkg.chart z) = 0) :
    z = 0 := by
  have hcb : (pkg.chart z).2 = 0 := by
    have : z = (z.1, 0) := Prod.ext rfl hb
    rw [this, pkg.boundary_eq]
  have hmem : pkg.chart z ∈ {w : ℝ × ℝ | w.2 = 0 ∧ reducedJacobian w = 0} :=
    ⟨hcb, hJ⟩
  rw [MM7.boundary_exceptional_eq_singleton, mem_singleton_iff] at hmem
  have h0 : pkg.chart z = pkg.chart 0 := hmem.trans pkg.map_zero.symm
  exact pkg.chart.injOn hz pkg.zero_mem_source h0

/-- No interior R2 cusp can occur at any chart point: the inward derivative of
`reducedJacobian` is identically two (S8 §2.3, §5.1). -/
theorem no_r2_cusp (z : ℝ × ℝ) :
    ¬ (reducedJacobian (pkg.chart z) = 0 ∧
      deriv (fun η => reducedJacobian ((pkg.chart z).1, η)) (pkg.chart z).2 = 0) :=
  MM7.no_r2_cusp (pkg.chart z).1 (pkg.chart z).2

/-- On the central fibre `s = 0`, sufficiently small positive boundary depths
`ξ > 0` remain strictly positive in the normalized reduced chart. -/
theorem eventually_inward_pos_at_zero :
    ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 < (pkg.chart (0, ξ)).2 := by
  let g : ℝ → ℝ := fun ξ => (pkg.chart (0, ξ)).2
  have hg0 : g 0 = 0 := pkg.boundary_eq 0
  have hsmooth : ContDiffAt ℝ ∞ g 0 := by
    have h0 := pkg.smooth_chart.self_of_nhds
    exact (h0.comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)).snd
  have hd : HasDerivAt g (deriv g 0) 0 :=
    (hsmooth.differentiableAt (by simp)).hasDerivAt
  have htend : Tendsto (fun ξ => ξ⁻¹ * g ξ) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
    simpa [hg0, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x (hx : 0 < x) => ne_of_gt hx
  have hpos : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 < ξ⁻¹ * g ξ :=
    (htend.mono_left (nhdsWithin_mono 0 hsub)).eventually (lt_mem_nhds pkg.inward_deriv_pos)
  filter_upwards [hpos, self_mem_nhdsWithin] with ξ hq (hξ : 0 < ξ)
  have hmul : 0 < ξ * (ξ⁻¹ * g ξ) := mul_pos hξ hq
  simpa [mul_inv_cancel_left₀ hξ.ne'] using hmul

end ReducedMM7ChartPackage

/-- Evenness of `framedModelHeight` under depth sign reversal `y ↦ -y`
(F l.596–601). -/
theorem even_framedModelHeight (σ : ℝ → ℝ) (ε κ d s y : ℝ) :
    framedModelHeight σ ε κ d (s, -y) = framedModelHeight σ ε κ d (s, y) := by
  simp only [framedModelHeight, mul_neg]
  rw [MM7.even_height]

/-- Joint smoothness of `framedModelHeight` whenever the outer time
reparametrization `σ` is smooth (F l.596–601). -/
theorem smooth_framedModelHeight {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (ε κ d : ℝ) :
    ContDiff ℝ ∞ (framedModelHeight σ ε κ d) := by
  unfold framedModelHeight
  exact (contDiff_const.mul contDiff_fst).add
    (contDiff_const.mul (MM7.smooth_height.comp
      ((hσ.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))))

/-- Every globally smooth `framedModelHeight` defines a canonical
`HeightGraphBranchPackage`, inheriting smooth embedded lifts, normal submersion
tubes, closed resolved double-point sheets, and exact divided differences
(F l.596–601). -/
theorem HeightGraphBranchPackage.ofFramedModel {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (ε κ d : ℝ) : HeightGraphBranchPackage (framedModelHeight σ ε κ d) where
  smooth := smooth_framedModelHeight hσ ε κ d
  even := even_framedModelHeight σ ε κ d

/-- The ordered normal map of a `HeightGraph` vanishes identically along its
lifted sheet, with no smoothness hypothesis on `q`. -/
@[simp] theorem heightGraph_normal_lift (q : ℝ × ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) :
    HeightGraph.normal q s (HeightGraph.lift q s p) = 0 := by
  simp [HeightGraph.normal, HeightGraph.lift, HeightGraph.projection]

/-- Exact lift-transport identity for `framedChart`: whenever `target` agrees
with the shifted height `q - shift` at the rescaled depth, `framedChart` sends
`HeightGraph.lift q s (t, y)` directly to
`HeightGraph.lift target s (t - shift s, y * scale (s, y²))` (F l.596–601). -/
theorem framedChart_lift_eq (q target scale : ℝ × ℝ → ℝ) (shift : ℝ → ℝ)
    (s : ℝ) (p : ℝ × ℝ)
    (h : target (s, p.2 * scale (s, p.2 ^ 2)) = q (s, p.2) - shift s) :
    framedChart q scale shift s (HeightGraph.lift q s p) =
      HeightGraph.lift target s (p.1 - shift s, p.2 * scale (s, p.2 ^ 2)) := by
  simp only [framedChart, HeightGraph.lift, HeightGraph.projection, h, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring, trivial⟩, trivial⟩

/-- On an even branch height `q`, `framedChart` preserves the projected double
curve: opposite lifted sheets `(q (s, y), y)` and `(q (s, y), -y)` map to the
same 3D projection point with opposite rescaled depths (F l.596–601). -/
theorem framedChart_preserves_double_projection {q : ℝ × ℝ → ℝ}
    (heven : ∀ s y, q (s, -y) = q (s, y)) (scale : ℝ × ℝ → ℝ) (shift : ℝ → ℝ)
    (s y : ℝ) :
    (framedChart q scale shift s (HeightGraph.lift q s (q (s, y), y))).1 =
      (framedChart q scale shift s (HeightGraph.lift q s (q (s, y), -y))).1 ∧
    (framedChart q scale shift s (HeightGraph.lift q s (q (s, y), -y))).2 =
      -(framedChart q scale shift s (HeightGraph.lift q s (q (s, y), y))).2 := by
  simp only [framedChart, HeightGraph.lift, HeightGraph.projection, heven s y,
    sub_self, zero_mul, add_zero, neg_sq]
  exact ⟨trivial, by ring⟩

/-- Bundled framed MM7 ambient normalization package produced by
`ProjectionMM7FramedNormalization.exists_supported_framed_normalization`,
packaging the time reparametrization, height shift, sign, depth scale, and
compactly supported ambient diffeotopy constructor (F l.596–601). -/
structure FramedMM7NormalizationPackage (h : ℝ × ℝ → ℝ) where
  /-- Outer time reparametrization `σ`. -/
  paramMap : ℝ → ℝ
  /-- Higher-order height translation `shift`. -/
  shift : ℝ → ℝ
  /-- Sign `ε ∈ {1, -1}` of the MM7 model. -/
  sign : ℝ
  /-- Positive constant depth scale `κ`. -/
  kappa : ℝ
  /-- Local depth scaling factor `scale` near `0`. -/
  scale : ℝ × ℝ → ℝ
  /-- Outer reparametrization fixes `0`. -/
  paramMap_zero : paramMap 0 = 0
  /-- Local smoothness of `paramMap` near `0`. -/
  smooth_paramMap : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ paramMap s
  /-- Nonvanishing outer-time derivative at `0`. -/
  deriv_paramMap_ne_zero : deriv paramMap 0 ≠ 0
  /-- Sign is `±1`. -/
  sign_eq : sign = 1 ∨ sign = -1
  /-- Strict positivity of `kappa`. -/
  kappa_pos : 0 < kappa
  /-- Global smoothness of `shift`. -/
  smooth_shift : ContDiff ℝ ∞ shift
  /-- Local smoothness and positivity of `scale` near `0`. -/
  scale_smooth_pos : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ ∞ scale z ∧ 0 < scale z
  /-- Compactly supported ambient diffeotopy realizing `framedChart` and
  pulling back the full ordered normal framing of `framedModelHeight` inside
  any prescribed neighborhood `U ∈ 𝓝 0`. -/
  exists_diffeotopy : ∀ U ∈ 𝓝 (0 : ℝ × HeightGraph.Ambient),
    ∃ (Φ : Diffeotopy 𝓘(ℝ, ℝ × HeightGraph.Ambient) ∞ (ℝ × HeightGraph.Ambient))
      (K : Set (ℝ × HeightGraph.Ambient)),
      IsCompact K ∧ K ⊆ U ∧ (∀ t, EqOn (fun z => Φ (t, z)) id Kᶜ) ∧
      (∀ t z, (Φ (t, z)).1 = z.1) ∧
      ∀ᶠ z : ℝ × HeightGraph.Ambient in 𝓝 0,
        let q := fun p : ℝ × ℝ => h (p.1, p.2 ^ 2)
        let target := framedModelHeight paramMap sign kappa (deriv (fun s => h (s, 0)) 0)
        Φ.final z = (z.1, framedChart q scale shift z.1 z.2) ∧
          HeightGraph.normal target z.1 (Φ.final z).2 = HeightGraph.normal q z.1 z.2

namespace FramedMM7NormalizationPackage

/-- Construct a `FramedMM7NormalizationPackage` from a globally smooth reduced
height satisfying the centered MM7 jet conditions (F l.596–601). -/
theorem exists_of_jet {h : ℝ × ℝ → ℝ}
    (hsmooth : ContDiff ℝ ∞ h) (hcenter : h 0 = 0)
    (hcrit : fderiv ℝ (fun v => h (0, v)) 0 = 0)
    (hH : (fderiv ℝ (fderiv ℝ (fun v => h (0, v))) 0).IsInvertible)
    (hmix : deriv (fun s => deriv (fun ξ => h (s, ξ)) 0) 0 ≠ 0) :
    Nonempty (FramedMM7NormalizationPackage h) := by
  obtain ⟨σ, shift, ε, κ, scale, hσ0, hσ, hσD, hε, hκ, hsh, hsc, hdiff⟩ :=
    exists_supported_framed_normalization hsmooth hcenter hcrit hH hmix
  exact ⟨⟨σ, shift, ε, κ, scale, hσ0, hσ, hσD, hε, hκ, hsh, hsc, hdiff⟩⟩

variable {h : ℝ × ℝ → ℝ} (pkg : FramedMM7NormalizationPackage h)

/-- The squared-depth source branch height `q (s, y) = h (s, y²)`. -/
def squaredHeight (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  h (p.1, p.2 ^ 2)

/-- The rescaled signed MM7 target branch height. -/
def targetHeight (pkg : FramedMM7NormalizationPackage h) (p : ℝ × ℝ) : ℝ :=
  framedModelHeight pkg.paramMap pkg.sign pkg.kappa (deriv (fun s => h (s, 0)) 0) p

/-- The squared-depth height `q (s, y) = h (s, y²)` is even in `y`. -/
theorem even_squaredHeight (h : ℝ × ℝ → ℝ) (s y : ℝ) :
    squaredHeight h (s, -y) = squaredHeight h (s, y) := by
  simp [squaredHeight]

/-- Smoothness of the squared-depth height whenever `h` is smooth. -/
theorem smooth_squaredHeight {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (squaredHeight h) :=
  hh.comp (contDiff_fst.prodMk (contDiff_snd.pow 2))

/-- The squared-depth height yields a `HeightGraphBranchPackage`. -/
theorem sourceBranchPackage {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    HeightGraphBranchPackage (squaredHeight h) where
  smooth := smooth_squaredHeight hh
  even := even_squaredHeight h

/-- The target MM7 height is even under depth reflection `y ↦ -y`. -/
theorem even_targetHeight (s y : ℝ) :
    pkg.targetHeight (s, -y) = pkg.targetHeight (s, y) :=
  even_framedModelHeight pkg.paramMap pkg.sign pkg.kappa (deriv (fun s => h (s, 0)) 0) s y

/-- Near the origin, the compactly supported framed normalization diffeotopy
pulls back the full ordered normal framing AND identifies the zero locus of
`HeightGraph.normal target` with the original lifted sheet
`range (HeightGraph.lift (squaredHeight h) z.1)` (F l.596–601). -/
theorem exists_diffeotopy_normal_and_sheet (hh : ContDiff ℝ ∞ h)
    {U : Set (ℝ × HeightGraph.Ambient)} (hU : U ∈ 𝓝 0) :
    ∃ (Φ : Diffeotopy 𝓘(ℝ, ℝ × HeightGraph.Ambient) ∞ (ℝ × HeightGraph.Ambient))
      (K : Set (ℝ × HeightGraph.Ambient)),
      IsCompact K ∧ K ⊆ U ∧ (∀ t, EqOn (fun z => Φ (t, z)) id Kᶜ) ∧
      (∀ t z, (Φ (t, z)).1 = z.1) ∧
      ∀ᶠ z : ℝ × HeightGraph.Ambient in 𝓝 0,
        Φ.final z = (z.1, framedChart (squaredHeight h) pkg.scale pkg.shift z.1 z.2) ∧
        HeightGraph.normal pkg.targetHeight z.1 (Φ.final z).2 =
          HeightGraph.normal (squaredHeight h) z.1 z.2 ∧
        (HeightGraph.normal pkg.targetHeight z.1 (Φ.final z).2 = 0 ↔
          z.2 ∈ range (HeightGraph.lift (squaredHeight h) z.1)) := by
  obtain ⟨Φ, K, hK, hKU, hfix, htime, hnear⟩ := pkg.exists_diffeotopy U hU
  refine ⟨Φ, K, hK, hKU, hfix, htime, hnear.mono fun z hz => ?_⟩
  refine ⟨hz.1, hz.2, ?_⟩
  have hnorm : HeightGraph.normal pkg.targetHeight z.1 (Φ.final z).2 =
      HeightGraph.normal (squaredHeight h) z.1 z.2 := hz.2
  rw [hnorm]
  exact HeightGraph.normal_eq_zero_iff (smooth_squaredHeight hh) z.1 z.2

end FramedMM7NormalizationPackage

/-! #### Cross-leaf bridge: Split branch graphs to framed MM7 normalization -/

/-- The zero lateral shear is the identity on ambient space. -/
@[simp] theorem splitGraph_shear_zero (A B : SplitGraph.Base → ℝ)
    (h : ℝ × ℝ → ℝ) (s : ℝ) (z : HeightGraph.Ambient) :
    SplitGraph.shear 0 A B h s z = z := by
  simp [SplitGraph.shear]

/-- Additive 1-parameter group law for the split-graph lateral shear:
composing shears of parameters `v₁` and `v₂` adds their parameters
(F l.596–601). -/
theorem splitGraph_shear_comp (v₁ v₂ : ℝ) (A B : SplitGraph.Base → ℝ)
    (h : ℝ × ℝ → ℝ) (s : ℝ) (z : HeightGraph.Ambient) :
    SplitGraph.shear v₁ A B h s (SplitGraph.shear v₂ A B h s z) =
      SplitGraph.shear (v₁ + v₂) A B h s z := by
  simp only [SplitGraph.shear, Prod.mk.injEq]
  refine ⟨⟨by ring, trivial⟩, trivial⟩

/-- At each fixed shear parameter `v` and outer time `s`, the lateral shear
defines a smooth global ambient diffeomorphism of `HeightGraph.Ambient`
whenever `A`, `B`, and `h` are smooth (F l.596–601). -/
def splitGraphShearDiffeomorph (v : ℝ) {A B : SplitGraph.Base → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (s : ℝ) :
    HeightGraph.Ambient ≃ₘ[ℝ] HeightGraph.Ambient where
  toEquiv :=
    { toFun := SplitGraph.shear v A B h s
      invFun := SplitGraph.shear (-v) A B h s
      left_inv := SplitGraph.shear_inverse v A B h s
      right_inv := fun z => by
        simpa using SplitGraph.shear_inverse (-v) A B h s z }
  contMDiff_toFun := contMDiff_iff_contDiff.mpr (contDiff_iff_contDiffAt.mpr fun z =>
    (SplitGraph.smoothAt_shear hA hB (v, s, z) hh.contDiffAt).comp z
      (f := fun w : HeightGraph.Ambient => (v, s, w))
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)))
  contMDiff_invFun := contMDiff_iff_contDiff.mpr (contDiff_iff_contDiffAt.mpr fun z =>
    (SplitGraph.smoothAt_shear hA hB (-v, s, z) hh.contDiffAt).comp z
      (f := fun w : HeightGraph.Ambient => (-v, s, w))
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)))

/-- The split-graph ordered normal map vanishes identically along
`SplitGraph.lift A B s`. -/
@[simp] theorem splitGraph_normal_lift (A B : SplitGraph.Base → ℝ)
    (s : ℝ) (p : ℝ × ℝ) :
    SplitGraph.normal A B s (SplitGraph.lift A B s p) = 0 := by
  simp [SplitGraph.normal, SplitGraph.lift]

/-- Exact zero-locus identification for `SplitGraph.normal A B s`: a point
`z : HeightGraph.Ambient` satisfies `SplitGraph.normal A B s z = 0` iff it lies
on the lifted split graph `range (SplitGraph.lift A B s)` (F l.596–601). -/
theorem splitGraph_normal_eq_zero_iff (A B : SplitGraph.Base → ℝ) (s : ℝ)
    (z : HeightGraph.Ambient) :
    SplitGraph.normal A B s z = 0 ↔ z ∈ range (SplitGraph.lift A B s) := by
  let h0 : ℝ × ℝ → ℝ := fun _ => 0
  have hh0 : ContDiff ℝ ∞ h0 := contDiff_const
  let q0 : ℝ × ℝ → ℝ := fun p => h0 (p.1, p.2 ^ 2)
  have hq0 : ContDiff ℝ ∞ q0 := contDiff_const
  rw [← SplitGraph.shear_normal A B h0 s z, HeightGraph.normal_eq_zero_iff hq0 s]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    have h1 := congrArg (SplitGraph.shear (-1) A B h0 s) hp
    rw [← SplitGraph.shear_lift A B h0 s p, SplitGraph.shear_inverse,
      SplitGraph.shear_inverse] at h1
    exact h1
  · rintro ⟨p, rfl⟩
    exact ⟨p, (SplitGraph.shear_lift A B h0 s p).symm⟩

/-- Cross-leaf submersion theorem: for any smooth split graph `(A, B)`, the
ordered normal map `SplitGraph.normal A B s` is a submersion at every point of
ambient space, proved by transporting `HeightGraph.surjective_fderiv_normal`
across the smooth lateral shear diffeomorphism (F l.596–601). -/
theorem splitGraph_surjective_fderiv_normal {A B : SplitGraph.Base → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (s : ℝ)
    (z : HeightGraph.Ambient) :
    Surjective (fderiv ℝ (SplitGraph.normal A B s) z) := by
  let h0 : ℝ × ℝ → ℝ := fun _ => 0
  have hh0 : ContDiff ℝ ∞ h0 := contDiff_const
  let q0 : ℝ × ℝ → ℝ := fun p => h0 (p.1, p.2 ^ 2)
  have hq0 : ContDiff ℝ ∞ q0 := contDiff_const
  let φ := splitGraphShearDiffeomorph 1 hA hB hh0 s
  have hcomp : SplitGraph.normal A B s = (HeightGraph.normal q0 s) ∘ φ :=
    funext fun w => (SplitGraph.shear_normal A B h0 s w).symm
  have hφ : ContDiff ℝ ∞ (⇑φ) := φ.contMDiff.contDiff
  have hφinv : ContDiff ℝ ∞ (⇑φ.symm) := φ.symm.contMDiff.contDiff
  have hD : fderiv ℝ (SplitGraph.normal A B s) z =
      (fderiv ℝ (HeightGraph.normal q0 s) (φ z)).comp (fderiv ℝ (⇑φ) z) := by
    rw [hcomp]
    exact ((HeightGraph.smooth_normal hq0 s).differentiable (by simp) (φ z)).hasFDerivAt.comp z
      (hφ.differentiable (by simp) z).hasFDerivAt |>.fderiv
  have hφsurj : Surjective (fderiv ℝ (⇑φ) z) := by
    have hid := (hφ.differentiable (by simp) (φ.symm (φ z))).hasFDerivAt.comp (φ z)
      (hφinv.differentiable (by simp) (φ z)).hasFDerivAt
    have hcompid : (⇑φ) ∘ (⇑φ.symm) = id := funext φ.apply_symm_apply
    rw [hcompid, φ.symm_apply_apply] at hid
    intro v
    exact ⟨fderiv ℝ (⇑φ.symm) (φ z) v,
      congrArg (fun L : HeightGraph.Ambient →L[ℝ] HeightGraph.Ambient => L v)
        (hid.unique (hasFDerivAt_id (φ z)))⟩
  rw [hD]
  exact (HeightGraph.surjective_fderiv_normal hq0 s (φ z)).comp hφsurj

/-- Bundled split-graph factorization package produced by
`SplitGraph.exists_height_factor`, pairing the smooth reduced height `h` with
the nonvanishing Hadamard division unit `SplitGraph.factor B h` (F l.596–601). -/
structure SplitGraphFactorPackage (A B : SplitGraph.Base → ℝ) where
  /-- Constructed smooth reduced double-curve height `h (s, ξ)`. -/
  height : ℝ × ℝ → ℝ
  /-- Height vanishes at the central branch point `(0, 0)`. -/
  height_zero : height 0 = 0
  /-- Global smoothness of the reduced height. -/
  smooth_height : ContDiff ℝ ∞ height
  /-- Local smoothness, nonvanishing, and exact Hadamard factorization of `B`
  near the origin. -/
  eventually_factor : ∀ᶠ z : SplitGraph.Base in 𝓝 0,
    ContDiffAt ℝ ∞ (SplitGraph.factor B height) z ∧
    SplitGraph.factor B height z ≠ 0 ∧
    B z = (z.1 - height z.2) * SplitGraph.factor B height z

namespace SplitGraphFactorPackage

/-- Construct a `SplitGraphFactorPackage` from a smooth odd coefficient `B`
vanishing at `0` with nonzero height derivative `fderiv ℝ B 0 (1, 0) ≠ 0`
(F l.596–601). -/
theorem exists_of_transverse {A B : SplitGraph.Base → ℝ}
    (hB : ContDiff ℝ ∞ B) (h0 : B 0 = 0)
    (htrans : fderiv ℝ B 0 (1, 0) ≠ 0) :
    Nonempty (SplitGraphFactorPackage A B) := by
  obtain ⟨h, hh0, hhs, hfac⟩ := SplitGraph.exists_height_factor hB h0 htrans
  exact ⟨⟨h, hh0, hhs, hfac⟩⟩

variable {A B : SplitGraph.Base → ℝ} (pkg : SplitGraphFactorPackage A B)

/-- The squared-depth branch height `q (s, u) = height (s, u²)`. -/
def squaredHeight (pkg : SplitGraphFactorPackage A B) (p : ℝ × ℝ) : ℝ :=
  pkg.height (p.1, p.2 ^ 2)

/-- The squared-depth branch height is smooth and even, yielding a
`HeightGraphBranchPackage`. -/
theorem toBranchPackage (pkg : SplitGraphFactorPackage A B) :
    HeightGraphBranchPackage pkg.squaredHeight where
  smooth := pkg.smooth_height.comp (contDiff_fst.prodMk (contDiff_snd.pow 2))
  even := fun _ _ => by simp [squaredHeight]

/-- On the germ where `SplitGraph.factor B pkg.height` is a unit, the actual
split-graph double points coincide with opposite signed pairs `(t, ±u)` lying
on `t = pkg.height (s, u²)` (F l.596–601). -/
theorem projected_double_iff_near_zero (s t u v : ℝ) (hne : u ≠ v)
    (hunit : SplitGraph.factor B pkg.height (t, s, u ^ 2) ≠ 0)
    (hfac : B (t, s, u ^ 2) =
      (t - pkg.height (s, u ^ 2)) * SplitGraph.factor B pkg.height (t, s, u ^ 2)) :
    (SplitGraph.lift A B s (t, u)).1 = (SplitGraph.lift A B s (t, v)).1 ↔
      v = -u ∧ t = pkg.height (s, u ^ 2) := by
  rw [SplitGraph.projected_double_iff A B s t u v hne, hfac, mul_eq_zero,
    or_iff_left hunit, sub_eq_zero]

/-- Smooth global shear diffeomorphism from the split graph `(A, B)` to the
height graph `pkg.squaredHeight` at parameter `v` and outer time `s`. -/
def shearDiffeomorph (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (v s : ℝ) : HeightGraph.Ambient ≃ₘ[ℝ] HeightGraph.Ambient :=
  splitGraphShearDiffeomorph v hA hB pkg.smooth_height s

/-- At `v = 1`, the shear pulls back the full ordered `HeightGraph` normal map
to `SplitGraph.normal A B s` and maps `SplitGraph.lift A B s` onto
`HeightGraph.lift pkg.squaredHeight s` (F l.596–601). -/
theorem shear_normal_and_lift (s : ℝ) (z : HeightGraph.Ambient) (p : ℝ × ℝ) :
    HeightGraph.normal pkg.squaredHeight s (SplitGraph.shear 1 A B pkg.height s z) =
      SplitGraph.normal A B s z ∧
    SplitGraph.shear 1 A B pkg.height s (SplitGraph.lift A B s p) =
      HeightGraph.lift pkg.squaredHeight s p :=
  ⟨SplitGraph.shear_normal A B pkg.height s z,
    SplitGraph.shear_lift A B pkg.height s p⟩

/-- Whenever `SplitGraph.factor B pkg.height (t, s, u²)` is positive and
`B (pkg.height (s, u²), s, u²) = 0`, every stage `v ∈ [0, 1]` of the shear
descends to a strictly increasing planar comparison on the lateral coordinate
(F l.596–601). -/
theorem monotone_planar_stage (hB : ContDiff ℝ ∞ B) (s t u : ℝ)
    (hroot : B (pkg.height (s, u ^ 2), s, u ^ 2) = 0)
    (hp : 0 < SplitGraph.factor B pkg.height (t, s, u ^ 2))
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    let z : SplitGraph.Base := (t, s, u ^ 2)
    let F := fun x => (1 - v) * x + v * SplitGraph.planar A B pkg.height z x
    StrictMono F ∧
      F (SplitGraph.lateral A B s t u) =
        (SplitGraph.shear v A B pkg.height s (SplitGraph.lift A B s (t, u))).1.1 :=
  SplitGraph.boundary_comparison hB pkg.height s t u hroot hp hv

end SplitGraphFactorPackage

/-- Section 2 combined normalization structure: given a split branch graph `(A, B)`, packages its
reduced-height factorization (`SplitGraphFactorPackage`), its reduced MM7 height chart
(`ReducedMM7ChartPackage`), and its compactly supported framed ambient normalization
(`FramedMM7NormalizationPackage`) (F l.596–601; Bar-Natan Fig. 12; S8 §5.1). -/
structure SplitGraphToFramedMM7Pipeline (A B : SplitGraph.Base → ℝ) where
  /-- Step 1: Hadamard factorization of the odd split-graph coefficient `B`. -/
  factorPkg : SplitGraphFactorPackage A B
  /-- Step 2: Reduced MM7 coordinate chart for `factorPkg.height`. -/
  reducedPkg : ReducedMM7ChartPackage factorPkg.height
  /-- Step 3: Compactly supported framed ambient normalization of
  `factorPkg.height`. -/
  framedPkg : FramedMM7NormalizationPackage factorPkg.height

namespace SplitGraphToFramedMM7Pipeline

/-- Construction of `SplitGraphToFramedMM7Pipeline` given a smooth split graph `(A, B)` whose
constructed reduced height satisfies the MM7 critical, Hessian, and mixed-derivative
nondegeneracy conditions (`hB`, `h0`, `htrans`, `hmm7`; F l.596–601). -/
theorem exists_of_splitGraph_mm7_jet {A B : SplitGraph.Base → ℝ}
    (hB : ContDiff ℝ ∞ B) (h0 : B 0 = 0)
    (htrans : fderiv ℝ B 0 (1, 0) ≠ 0)
    (hmm7 : ∀ h : ℝ × ℝ → ℝ, h 0 = 0 → ContDiff ℝ ∞ h →
      (∀ᶠ z : SplitGraph.Base in 𝓝 0,
        B z = (z.1 - h z.2) * SplitGraph.factor B h z) →
      fderiv ℝ (fun v => h (0, v)) 0 = 0 ∧
      (fderiv ℝ (fderiv ℝ (fun v => h (0, v))) 0).IsInvertible ∧
      deriv (fun s => deriv (fun ξ => h (s, ξ)) 0) 0 ≠ 0) :
    Nonempty (SplitGraphToFramedMM7Pipeline A B) := by
  obtain ⟨fPkg⟩ := SplitGraphFactorPackage.exists_of_transverse (A := A) hB h0 htrans
  obtain ⟨hcrit, hH, hmix⟩ := hmm7 fPkg.height fPkg.height_zero fPkg.smooth_height
    (fPkg.eventually_factor.mono fun _ hz => hz.2.2)
  obtain ⟨rPkg⟩ := ReducedMM7ChartPackage.exists_of_jet (W := univ) (by simp)
    fPkg.smooth_height.contDiffOn hcrit hH hmix
  obtain ⟨frPkg⟩ := FramedMM7NormalizationPackage.exists_of_jet
    fPkg.smooth_height fPkg.height_zero hcrit hH hmix
  exact ⟨⟨fPkg, rPkg, frPkg⟩⟩

variable {A B : SplitGraph.Base → ℝ} (pipe : SplitGraphToFramedMM7Pipeline A B)

/-- Pullback of the ordered normal framing from the normalized MM7 model back to the original
split graph `SplitGraph.normal A B`, given `pipe : SplitGraphToFramedMM7Pipeline A B`,
smoothness `hA, hB`, `hA0 : A 0 = 0`, and `hU : U ∈ 𝓝 0`, composing the lateral shear
`SplitGraph.shear 1` with the compactly supported framed diffeotopy `Φ` (F l.596–601). -/
theorem exists_composed_normal_pullback
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hA0 : A 0 = 0)
    {U : Set (ℝ × HeightGraph.Ambient)} (hU : U ∈ 𝓝 0) :
    ∃ (Φ : Diffeotopy 𝓘(ℝ, ℝ × HeightGraph.Ambient) ∞ (ℝ × HeightGraph.Ambient))
      (K : Set (ℝ × HeightGraph.Ambient)),
      IsCompact K ∧ K ⊆ U ∧ (∀ t, EqOn (fun z => Φ (t, z)) id Kᶜ) ∧
      (∀ t z, (Φ (t, z)).1 = z.1) ∧
      ∀ᶠ z : ℝ × HeightGraph.Ambient in 𝓝 0,
        let w := (z.1, SplitGraph.shear 1 A B pipe.factorPkg.height z.1 z.2)
        HeightGraph.normal pipe.framedPkg.targetHeight z.1 (Φ.final w).2 =
          SplitGraph.normal A B z.1 z.2 ∧
        (HeightGraph.normal pipe.framedPkg.targetHeight z.1 (Φ.final w).2 = 0 ↔
          z.2 ∈ range (SplitGraph.lift A B z.1)) := by
  obtain ⟨Φ, K, hK, hKU, hfix, htime, hnear⟩ := pipe.framedPkg.exists_diffeotopy U hU
  let S : ℝ × HeightGraph.Ambient → ℝ × HeightGraph.Ambient :=
    fun z => (z.1, SplitGraph.shear 1 A B pipe.factorPkg.height z.1 z.2)
  have hScont : ContinuousAt S 0 := by
    have hsh := (SplitGraph.smoothAt_shear hA hB (1, 0, (0 : HeightGraph.Ambient))
      (by simpa using pipe.factorPkg.smooth_height.contDiffAt)).continuousAt
    have hcomp : ContinuousAt (fun z : ℝ × HeightGraph.Ambient =>
        ((1 : ℝ), z.1, z.2)) 0 :=
      continuousAt_const.prodMk (continuousAt_fst.prodMk continuousAt_snd)
    exact continuousAt_fst.prodMk (hsh.comp hcomp)
  have hS0 : S 0 = 0 := by
    have hlat0 : SplitGraph.lateral A B 0 0 0 = 0 := by
      have hA0' : A (0, 0, 0) = 0 := hA0
      simp [SplitGraph.lateral, hA0']
    ext <;> simp [S, SplitGraph.shear, hlat0]
  have hnearS := hScont.eventually (show ∀ᶠ w in 𝓝 (S 0),
    Φ.final w = (w.1, framedChart
      (FramedMM7NormalizationPackage.squaredHeight pipe.factorPkg.height)
      pipe.framedPkg.scale pipe.framedPkg.shift w.1 w.2) ∧
    HeightGraph.normal pipe.framedPkg.targetHeight w.1 (Φ.final w).2 =
      HeightGraph.normal (FramedMM7NormalizationPackage.squaredHeight pipe.factorPkg.height)
        w.1 w.2 from hS0.symm ▸ hnear)
  refine ⟨Φ, K, hK, hKU, hfix, htime, hnearS.mono fun z hz => ?_⟩
  have hnorm : HeightGraph.normal pipe.framedPkg.targetHeight z.1 (Φ.final (S z)).2 =
      SplitGraph.normal A B z.1 z.2 := by
    have h1 := hz.2
    change HeightGraph.normal pipe.framedPkg.targetHeight z.1 (Φ.final (S z)).2 =
      HeightGraph.normal (fun p => pipe.factorPkg.height (p.1, p.2 ^ 2)) z.1
        (SplitGraph.shear 1 A B pipe.factorPkg.height z.1 z.2) at h1
    exact h1.trans (SplitGraph.shear_normal A B pipe.factorPkg.height z.1 z.2)
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  exact splitGraph_normal_eq_zero_iff A B z.1 z.2

end SplitGraphToFramedMM7Pipeline

end MM7NormalizationAndSplitGraph

/-! ### Section 3: Projection Atlas Adapters, Multisheet & Relative Multisheet Incidence -/

section AtlasAndMultisheet

variable {X V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The constructed right inverse `projectionLift π hπ` is injective on `W`
(F l.599–601). -/
theorem projectionLift_injective [FiniteDimensional ℝ W]
    (π : V →L[ℝ] W) (hπ : Surjective π) :
    Injective (projectionLift π hπ) :=
  (projectionLift_rightInverse π hπ).injective

/-- The projection-lift composition `(projectionLift π hπ).comp π` is
idempotent on `V` (F l.599–601). -/
theorem projectionLift_comp_idempotent [FiniteDimensional ℝ W]
    (π : V →L[ℝ] W) (hπ : Surjective π) (v : V) :
    projectionLift π hπ (π (projectionLift π hπ (π v))) =
      projectionLift π hπ (π v) := by
  rw [projectionLift_rightInverse π hπ]

omit [NormedSpace ℝ X] in
/-- Cross-leaf germ lemma: local source-coordinate agreement on all `k + 1`
sheets preserves the full multisheet difference map near `q`, including all
derivatives (bridging `ProjectionAtlasAdapters` into `ProjectionMultisheet`,
F l.599–601). -/
theorem multisheetDifference_eventuallyEq {k : ℕ}
    (π : V →L[ℝ] W) {e f : Fin (k + 1) → ℝ × X → V}
    (u : ℝ × V → V) (q : ℝ × (Fin (k + 1) → X))
    (h : ∀ j : Fin (k + 1), e j =ᶠ[𝓝 (q.1, q.2 j)] f j) :
    multisheetDifference π e u =ᶠ[𝓝 q] multisheetDifference π f u := by
  have hall : ∀ᶠ z : ℝ × (Fin (k + 1) → X) in 𝓝 q,
      ∀ j : Fin (k + 1), e j (z.1, z.2 j) = f j (z.1, z.2 j) := by
    refine eventually_all.mpr fun j => ?_
    have hcont : Continuous (fun z : ℝ × (Fin (k + 1) → X) => (z.1, z.2 j)) :=
      continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)
    exact (h j).comp_tendsto hcont.continuousAt
  exact hall.mono fun z hz => funext fun i => by
    simp only [multisheetDifference, hz i.succ, hz 0]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Direct bridge between `ProjectionDoublePoints.sheetDifference` and
`ProjectionMultisheet.multisheetDifference`: for `k = 1`, the zeroth component
of `multisheetDifference π e u (s, x)` equals
`sheetDifference π (e 1) (e 0) u (s, (x 1, x 0))` (F l.599–601). -/
theorem multisheetDifference_one_eq_sheetDifference
    (π : V →L[ℝ] W) (e : Fin 2 → ℝ × X → V) (u : ℝ × V → V)
    (s : ℝ) (x : Fin 2 → X) :
    multisheetDifference π e u (s, x) 0 =
      sheetDifference π (e 1) (e 0) u (s, (x 1, x 0)) :=
  rfl

/-- Bundled multisheet perturbation package capturing the full output of
`ProjectionMultisheet` and `ProjectionRelativeMultisheet`—including joint
smoothness, compact support inside `Ioo 0 1 ×ˢ U`, strictly subunit Lipschitz
bound below `ε`, uniform `C^5` derivative bound below `ε`, and multisheet
transversality across a countable atlas (F l.587–601). -/
structure SupportedMultisheetPerturbation {ι : Type*}
    (k : ι → ℕ) (π : V →L[ℝ] W)
    (e : ∀ i, Fin (k i + 1) → ℝ × X → V)
    (Q : ∀ i, Set (ℝ × (Fin (k i + 1) → X)))
    (U : Set V) (ε : ℝ≥0) where
  /-- Common jointly smooth ambient displacement on `ℝ × V`. -/
  displacement : ℝ × V → V
  /-- Joint smoothness in movie time and ambient space. -/
  smooth : ContDiff ℝ ∞ displacement
  /-- Compact space-time support. -/
  compact : HasCompactSupport displacement
  /-- Support contained in the active open region `Ioo 0 1 ×ˢ U`. -/
  support : tsupport displacement ⊆ Ioo 0 1 ×ˢ U
  /-- Uniform space-time Lipschitz constant. -/
  bound : ℝ≥0
  /-- Strictly below `min ε 1`. -/
  bound_lt : bound < min ε 1
  /-- Global space-time Lipschitz bound. -/
  lipschitz : LipschitzWith bound displacement
  /-- Simultaneous uniform `C^5` bound on all iterated derivatives up to order 5. -/
  c5_bound : ∀ n ≤ 5, ∀ z, ‖iteratedFDeriv ℝ n displacement z‖ < ε
  /-- Multisheet projection-difference transversality at every zero in `Q i`. -/
  transverse : ∀ i q, q ∈ Q i → multisheetDifference π (e i) displacement q = 0 →
    Surjective (fderiv ℝ (multisheetDifference π (e i) displacement) q)

namespace SupportedMultisheetPerturbation

variable {ι : Type*} {k : ι → ℕ} {π : V →L[ℝ] W}
  {e : ∀ i, Fin (k i + 1) → ℝ × X → V}
  {Q : ∀ i, Set (ℝ × (Fin (k i + 1) → X))}
  {U : Set V} {ε : ℝ≥0}

/-- The Lipschitz constant is strictly smaller than `1`. -/
theorem small (P : SupportedMultisheetPerturbation k π e Q U ε) :
    P.bound < 1 :=
  P.bound_lt.trans_le (min_le_right ε 1)

/-- The Lipschitz constant is strictly smaller than the budget `ε`. -/
theorem bound_lt_budget (P : SupportedMultisheetPerturbation k π e Q U ε) :
    P.bound < ε :=
  P.bound_lt.trans_le (min_le_left ε 1)

/-- View the common ambient displacement as a `SupportedDoubleSheetPerturbation`
on the empty core so all diffeomorphism, collar, embedding, and framed-germ
adapters of `ProjectionDoublePoints` apply uniformly (F l.599–601). -/
def asAmbientAdapter (P : SupportedMultisheetPerturbation k π e Q U ε) :
    SupportedDoubleSheetPerturbation π (fun _ : ℝ × X => (0 : V))
      (fun _ : ℝ × X => (0 : V)) ∅ U where
  displacement := P.displacement
  smooth := P.smooth
  compact := P.compact
  support := P.support
  bound := P.bound
  lipschitz := P.lipschitz
  small := P.small
  transverse := fun _ h => h.elim

/-- Open stationary parameter end collar around `0` and `1` on which the
multisheet ambient displacement vanishes identically (F l.599–601). -/
theorem parameter_end_collars (P : SupportedMultisheetPerturbation k π e Q U ε) :
    ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧
      ∀ s ∈ T, ∀ y : V, P.displacement (s, y) = 0 :=
  P.asAmbientAdapter.parameter_end_collars

/-- Smooth time-indexed ambient diffeomorphism induced by the multisheet
perturbation at parameter `s` (F l.599–601). -/
def diffeomorph [CompleteSpace V] (P : SupportedMultisheetPerturbation k π e Q U ε)
    (s : ℝ) : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V :=
  P.asAmbientAdapter.diffeomorph s

/-- Literal displacement formula for `P.diffeomorph s`. -/
@[simp] theorem diffeomorph_apply [CompleteSpace V]
    (P : SupportedMultisheetPerturbation k π e Q U ε) (s : ℝ) (y : V) :
    P.diffeomorph s y = y + P.displacement (s, y) :=
  P.asAmbientAdapter.diffeomorph_apply s y

/-- The multisheet ambient diffeomorphism fixes the protected exterior `Uᶜ` at
every parameter `s` (F l.599–601). -/
theorem diffeomorph_eq_outside [CompleteSpace V]
    (P : SupportedMultisheetPerturbation k π e Q U ε) (s : ℝ) {y : V} (hy : y ∉ U) :
    P.diffeomorph s y = y :=
  P.asAmbientAdapter.diffeomorph_eq_outside s hy

/-- At every inactive parameter `s ∉ Ioo 0 1`, the multisheet ambient
diffeomorphism is the identity (F l.599–601). -/
theorem diffeomorph_eq_parameter [CompleteSpace V]
    (P : SupportedMultisheetPerturbation k π e Q U ε)
    {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) (y : V) :
    P.diffeomorph s y = y :=
  P.asAmbientAdapter.diffeomorph_eq_parameter hs y

/-- The multisheet perturbation preserves any smooth embedded source manifold
`f : M → V` at every parameter `s` (F l.599–601). -/
theorem embedded_map [CompleteSpace V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    (P : SupportedMultisheetPerturbation k π e Q U ε)
    {f : M → V} (hf : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f) (s : ℝ) :
    Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞
      (fun x => f x + P.displacement (s, f x)) :=
  P.asAmbientAdapter.embedded_map hf s

/-- Full framed-surface transport in `E4` for a multisheet perturbation
(F l.596–601). -/
theorem framed_slice {π4 : E4 →L[ℝ] W}
    {e4 : ∀ i, Fin (k i + 1) → ℝ × X → E4} {U4 : Set E4}
    (P : SupportedMultisheetPerturbation k π4 e4 Q U4 ε)
    {S : SurfaceData E4} {hole : Set E4} (hS : IsFramedSurface S hole) (s : ℝ) :
    IsFramedSurface (S.map (P.diffeomorph s).toEquiv) (P.diffeomorph s '' hole) :=
  P.asAmbientAdapter.framed_slice hS s

/-- Outside `U4`, the full transported defining function of a framed surface in
`E4` is fixed pointwise by the multisheet perturbation (F l.596–601). -/
theorem defining_germ_outside {π4 : E4 →L[ℝ] W}
    {e4 : ∀ i, Fin (k i + 1) → ℝ × X → E4} {U4 : Set E4}
    (P : SupportedMultisheetPerturbation k π4 e4 Q U4 ε)
    (S : SurfaceData E4) (s : ℝ) {y : E4} (hy : y ∉ U4) :
    (S.map (P.diffeomorph s).toEquiv).f y = S.f y :=
  P.asAmbientAdapter.defining_germ_outside S s hy

/-- Local-germ transport for `SupportedMultisheetPerturbation`: reuse the exact
same ambient displacement on original open-domain chart restrictions `f i j`
whose germs agree with `e i j` at every point of `Q i` (bridging
`ProjectionAtlasAdapters` into `ProjectionMultisheet`, F l.599–601). -/
def congr {f : ∀ i, Fin (k i + 1) → ℝ × X → V}
    (P : SupportedMultisheetPerturbation k π e Q U ε)
    (h : ∀ i q, q ∈ Q i → ∀ j, e i j =ᶠ[𝓝 (q.1, q.2 j)] f i j) :
    SupportedMultisheetPerturbation k π f Q U ε where
  displacement := P.displacement
  smooth := P.smooth
  compact := P.compact
  support := P.support
  bound := P.bound
  bound_lt := P.bound_lt
  lipschitz := P.lipschitz
  c5_bound := P.c5_bound
  transverse := fun i q hq hzero =>
    let heq := multisheetDifference_eventuallyEq π P.displacement q (h i q hq)
    (heq.fderiv_eq (𝕜 := ℝ)) ▸ P.transverse i q hq (heq.self_of_nhds.trans hzero)

/-- Construct a `SupportedMultisheetPerturbation` from globally smooth sheet
families via `ProjectionMultisheet.exists_supportedProjectionMultisheetPerturbation`
(F l.599–601). -/
theorem exists_of_global [Countable ι]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {degree : ℕ} (hk : ∀ i, k i ≤ degree) (hπ : Surjective π)
    (he : ∀ i j, ContDiff ℝ ∞ (e i j))
    (hU : IsOpen U) {K : Set (ℝ × V)} (hK : IsCompact K)
    (hKU : K ⊆ Ioo 0 1 ×ˢ U)
    (htrack : ∀ i q, q ∈ Q i → ∀ j, (q.1, e i j (q.1, q.2 j)) ∈ K)
    (hdistinct : ∀ i q, q ∈ Q i → Injective (fun j => e i j (q.1, q.2 j)))
    (hε : 0 < ε) :
    Nonempty (SupportedMultisheetPerturbation k π e Q U ε) := by
  obtain ⟨u, hu, huC, huS, ⟨L, hL, huL⟩, hu5, hreg⟩ :=
    exists_supportedProjectionMultisheetPerturbation k hk π hπ e he hU hK hKU Q
      htrack hdistinct hε
  exact ⟨⟨u, hu, huC, huS, L, hL, huL, hu5, hreg⟩⟩

/-- Cross-leaf open-domain multisheet perturbation theorem: combines
`ProjectionAtlasAdapters.exists_contDiff_extension_near_compact`,
`ProjectionMultisheet.exists_supportedProjectionMultisheetPerturbation`, and
`SupportedMultisheetPerturbation.congr` to construct one arbitrarily small
`C^5`-controlled ambient perturbation directly for countably many open-domain
smooth chart restrictions (F l.599–601). -/
theorem exists_of_open [Countable ι]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {degree : ℕ} (hk : ∀ i, k i ≤ degree) (hπ : Surjective π)
    (O C : ∀ i, Fin (k i + 1) → Set (ℝ × X))
    (he : ∀ i j, ContDiffOn ℝ ∞ (e i j) (O i j))
    (hO : ∀ i j, IsOpen (O i j))
    (hC : ∀ i j, IsCompact (C i j))
    (hCO : ∀ i j, C i j ⊆ O i j)
    (hU : IsOpen U) {K : Set (ℝ × V)} (hK : IsCompact K)
    (hKU : K ⊆ Ioo 0 1 ×ˢ U)
    (hsource : ∀ i q, q ∈ Q i → ∀ j, (q.1, q.2 j) ∈ C i j)
    (htrack : ∀ i q, q ∈ Q i → ∀ j, (q.1, e i j (q.1, q.2 j)) ∈ K)
    (hdistinct : ∀ i q, q ∈ Q i → Injective (fun j => e i j (q.1, q.2 j)))
    (hε : 0 < ε) :
    Nonempty (SupportedMultisheetPerturbation k π e Q U ε) := by
  choose g hg _ heq using fun i j =>
    exists_contDiff_extension_near_compact (he i j) (hO i j) (hC i j) (hCO i j)
  have hval : ∀ i q, q ∈ Q i → ∀ j, g i j (q.1, q.2 j) = e i j (q.1, q.2 j) :=
    fun i q hq j => (heq i j _ (hsource i q hq j)).self_of_nhds
  obtain ⟨P⟩ := exists_of_global (e := g) (Q := Q) (U := U) (ε := ε) hk hπ hg hU hK hKU
    (fun i q hq j => (hval i q hq j).symm ▸ htrack i q hq j)
    (fun i q hq j₁ j₂ h => hdistinct i q hq
      ((hval i q hq j₁).symm.trans (h.trans (hval i q hq j₂)))) hε
  exact ⟨P.congr (fun i q hq j => heq i j _ (hsource i q hq j))⟩

/-- Cross-leaf manifold-atlas multisheet perturbation theorem: combines
`ProjectionAtlasAdapters.contDiffOn_family_chart` with `exists_of_open` to
construct a single arbitrarily small `C^5`- and Lipschitz-controlled ambient
perturbation directly on the standard manifold atlas of a jointly smooth
embedded family `A : ℝ → M → V`, preserving the smooth embedding of the entire
manifold `M` at every parameter `s` (F l.599–601). -/
theorem exists_of_manifold_charts [Countable ι]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {degree : ℕ} (hk : ∀ i, k i ≤ degree)
    {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold 𝓘(ℝ, X) ∞ M]
    (A : ℝ → M → V)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, X)) 𝓘(ℝ, V) ∞
      (fun z : ℝ × M => A z.1 z.2))
    (hEmb : ∀ s, Manifold.IsSmoothEmbedding 𝓘(ℝ, X) 𝓘(ℝ, V) ∞ (A s))
    (p : ∀ i, Fin (k i + 1) → M) (hπ : Surjective π)
    (C : ∀ i, Fin (k i + 1) → Set (ℝ × X))
    (hC : ∀ i j, IsCompact (C i j))
    (hCO : ∀ i j, C i j ⊆ univ ×ˢ (chartAt X (p i j)).target)
    (hU : IsOpen U) {K : Set (ℝ × V)} (hK : IsCompact K)
    (hKU : K ⊆ Ioo 0 1 ×ˢ U)
    (hsource : ∀ i q, q ∈ Q i → ∀ j, (q.1, q.2 j) ∈ C i j)
    (htrack : ∀ i q, q ∈ Q i → ∀ j,
      (q.1, A q.1 ((chartAt X (p i j)).symm (q.2 j))) ∈ K)
    (hdistinct : ∀ i q, q ∈ Q i →
      Injective (fun j => (chartAt X (p i j)).symm (q.2 j)))
    (hε : 0 < ε) :
    ∃ P : SupportedMultisheetPerturbation k π
        (fun i j z => A z.1 ((chartAt X (p i j)).symm z.2)) Q U ε,
      ∀ s, Manifold.IsSmoothEmbedding 𝓘(ℝ, X) 𝓘(ℝ, V) ∞
        (fun x => A s x + P.displacement (s, A s x)) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨P⟩ := exists_of_open (k := k) (π := π)
    (e := fun i j (z : ℝ × X) => A z.1 ((chartAt X (p i j)).symm z.2))
    (Q := Q) (U := U) (ε := ε) hk hπ
    (fun i j => univ ×ˢ (chartAt X (p i j)).target) C
    (fun i j => contDiffOn_family_chart hA (p i j))
    (fun i j => isOpen_univ.prod (chartAt X (p i j)).open_target)
    hC hCO hU hK hKU hsource htrack
    (fun i q hq => ((hEmb q.1).isEmbedding.injective).comp (hdistinct i q hq)) hε
  exact ⟨P, fun s => P.embedded_map (hEmb s) s⟩

/-- Construct a `SupportedMultisheetPerturbation` for mixed active and
protected configurations via
`ProjectionRelativeMultisheet.exists_supportedProjectionMultisheetPerturbation_of_protected`
(F l.587–601; S8 l.140–144). -/
theorem exists_of_protected [Countable ι]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {degree : ℕ} (hk : ∀ i, k i ≤ degree) (hπ : Surjective π)
    (he : ∀ i j, ContDiff ℝ ∞ (e i j))
    {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) (hb₀ : ∀ z, 0 ≤ b z)
    (hbC : HasCompactSupport b) (hbS : tsupport b ⊆ Ioo 0 1 ×ˢ U)
    (hdistinct : ∀ i q, q ∈ Q i → Injective (fun j => e i j (q.1, q.2 j)))
    (hanchor : ∀ i q, q ∈ Q i → ∀ j : Fin (k i),
      b (q.1, e i j.succ (q.1, q.2 j.succ)) = 0 → b (q.1, e i 0 (q.1, q.2 0)) = 0)
    (hprotected : ∀ i q, q ∈ Q i →
      (∀ j : Fin (k i), b (q.1, e i j.succ (q.1, q.2 j.succ)) = 0 →
        multisheetDifference π (e i) 0 q j = 0) →
      ∀ w : Fin (k i) → W, ∃ v : ℝ × (Fin (k i + 1) → X),
        ∀ j : Fin (k i), b (q.1, e i j.succ (q.1, q.2 j.succ)) = 0 →
          fderiv ℝ (multisheetDifference π (e i) 0) q v j = w j)
    (hε : 0 < ε) :
    Nonempty (SupportedMultisheetPerturbation k π e Q U ε) := by
  obtain ⟨u, hu, huC, huS, ⟨L, hL, huL⟩, hu5, _, hreg⟩ :=
    exists_supportedProjectionMultisheetPerturbation_of_protected k hk π hπ e he
      hb hb₀ hbC hbS Q hdistinct hanchor hprotected hε
  exact ⟨⟨u, hu, huC, huS, L, hL, huL, hu5, hreg⟩⟩

end SupportedMultisheetPerturbation

/-- Cross-leaf relative T8 product-collar perturbation theorem: wires
`ProjectionRelativeMultisheet.protectedRows_surjective_of_productCrossings`
directly into `SupportedMultisheetPerturbation.exists_of_protected` for the
canonical flag projection `π₀ = fst : FlagAmbientSpace →L[ℝ] FlagProjectionSpace`
(F l.587–601, T8). -/
theorem exists_relativeProductCollarPerturbation {ι : Type*} [Countable ι]
    {degree : ℕ} (k : ι → ℕ) (hk : ∀ i, k i ≤ degree)
    (e : ∀ i, Fin (k i + 1) → ℝ × FlagSourcePlane → FlagAmbientSpace)
    (he : ∀ i j, ContDiff ℝ ∞ (e i j))
    {U : Set FlagAmbientSpace} {b : ℝ × FlagAmbientSpace → ℝ}
    (hb : ContDiff ℝ ∞ b) (hb₀ : ∀ z, 0 ≤ b z)
    (hbC : HasCompactSupport b) (hbS : tsupport b ⊆ Ioo 0 1 ×ˢ U)
    (Q : ∀ i, Set (ℝ × (Fin (k i + 1) → FlagSourcePlane)))
    (hdistinct : ∀ i q, q ∈ Q i → Injective (fun j => e i j (q.1, q.2 j)))
    (hanchor : ∀ i q, q ∈ Q i → ∀ j : Fin (k i),
      b (q.1, e i j.succ (q.1, q.2 j.succ)) = 0 → b (q.1, e i 0 (q.1, q.2 0)) = 0)
    (hUnique : ∀ i q, q ∈ Q i → ∀ j₁ j₂ : Fin (k i),
      b (q.1, e i j₁.succ (q.1, q.2 j₁.succ)) = 0 →
      b (q.1, e i j₂.succ (q.1, q.2 j₂.succ)) = 0 → j₁ = j₂)
    (hCrossing : ∀ i q, q ∈ Q i → ∀ j : Fin (k i),
      b (q.1, e i j.succ (q.1, q.2 j.succ)) = 0 →
      ∃ (c₀ c₁ : ℝ → FlagSourcePlane) (a₀ a₁ : FlagSourcePlane),
        ((fun x => (e i 0 (q.1, x)).1) =ᶠ[𝓝 (q.2 0)]
          fun y => ((c₀ y.1).1, (c₀ y.1).2, y.2)) ∧
        ((fun x => (e i j.succ (q.1, x)).1) =ᶠ[𝓝 (q.2 j.succ)]
          fun y => ((c₁ y.1).1, (c₁ y.1).2, y.2)) ∧
        HasDerivAt (fun t => (c₀ t).1) a₀.1 (q.2 0).1 ∧
        HasDerivAt (fun t => (c₀ t).2) a₀.2 (q.2 0).1 ∧
        HasDerivAt (fun t => (c₁ t).1) a₁.1 (q.2 j.succ).1 ∧
        HasDerivAt (fun t => (c₁ t).2) a₁.2 (q.2 j.succ).1 ∧
        a₀.1 * a₁.2 - a₀.2 * a₁.1 ≠ 0)
    {ε : ℝ≥0} (hε : 0 < ε) :
    Nonempty (SupportedMultisheetPerturbation k
      (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ) e Q U ε) := by
  have hπ : Surjective (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ) :=
    fun w => ⟨(w, 0), rfl⟩
  exact SupportedMultisheetPerturbation.exists_of_protected hk hπ he hb hb₀ hbC hbS
    hdistinct hanchor
    (fun i q hq _ w => protectedRows_surjective_of_productCrossings (he i) q
      (hUnique i q hq) (hCrossing i q hq) w) hε

/-- Dimension-ceiling corollary of `FlagFamily.not_isRegularMultiple_of_four_le`:
if every `(k + 1)`-tuple incidence with `4 ≤ k` (i.e., five or more distinct
sheets) is regular, then the `(k + 1)`-tuple incidence set is empty
(F l.599–601; Astra GM.3 step 2a). -/
theorem FlagFamily.multiple_eq_empty_of_all_regular_of_four_le
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    (A : FlagFamily M) {k : ℕ} (hk : 4 ≤ k)
    (hreg : ∀ q : A.multiple (k + 1), A.IsRegularMultiple q) :
    A.multiple (k + 1) = ∅ := by
  ext z
  simp only [mem_empty_iff_false, iff_false]
  intro hz
  exact FlagFamily.not_isRegularMultiple_of_four_le A hk ⟨z, hz⟩ (hreg ⟨z, hz⟩)

/-- Summary control theorem combining the 5-sheet regular-multiplicity ceiling
from `ProjectionMultisheet` with the parallel depth-displaced ribbon negative
control from `ProjectionRelativeMultisheet` (F l.589–601). -/
theorem multisheet_ceiling_and_ribbon_control
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    (A : FlagFamily M) :
    (∀ {k : ℕ}, 4 ≤ k → ∀ q : A.multiple (k + 1), ¬ A.IsRegularMultiple q) ∧
    (Injective (fun j => parallelProductRibbon j 0) ∧
      multisheetDifference (k := 1) (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ)
        parallelProductRibbon 0 0 = 0 ∧
      ¬ Surjective (fderiv ℝ
        (multisheetDifference (k := 1) (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ)
          parallelProductRibbon 0) 0)) :=
  ⟨fun hk q => FlagFamily.not_isRegularMultiple_of_four_le A hk q,
    parallelProductRibbon_nonregular⟩

end AtlasAndMultisheet

/-! ### Section 4: Crossing Readings & Tangency/R2-Fold Readings Package -/

section CrossingAndTangencyReadings

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Fixed-outer-time still-pair transversality implies fixed-outer-time
double-point regularity (by projecting off the height coordinate)
(F l.587–601). -/
theorem FlagFamily.IsTransverseStillPair.isRegularMultipleAtTime
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {s : ℝ} {x : Fin 2 → M}
    (h : A.IsTransverseStillPair s x) :
    A.IsRegularMultipleAtTime s x := by
  let c := FlagFamily.sourceChartCenter x
  have hpair : DifferentiableAt ℝ (fun w => A.pairValues x (s, w)) c :=
    ((A.contDiffAt_pairValues s x).differentiableAt (by simp)).comp c
      (hasFDerivAt_prodMk_right s c).differentiableAt
  have hcomp : fderiv ℝ (fun w => A.multipleDifference x (s, w)) c =
      (ContinuousLinearMap.fst ℝ (Fin 1 → FlagProjectionSpace) ℝ).comp
        (fderiv ℝ (fun w => A.pairValues x (s, w)) c) :=
    ((ContinuousLinearMap.fst ℝ (Fin 1 → FlagProjectionSpace) ℝ).hasFDerivAt.comp c
      hpair.hasFDerivAt).fderiv
  have hsurj : Surjective (ContinuousLinearMap.fst ℝ (Fin 1 → FlagProjectionSpace) ℝ) :=
    fun w => ⟨(w, 0), rfl⟩
  change Surjective (fderiv ℝ (fun w => A.multipleDifference x (s, w)) c)
  rw [hcomp]
  exact hsurj.comp h

/-- Fixed-outer-time still-pair transversality implies full spacetime
double-point regularity `A.IsRegularMultiple q` (F l.587–601). -/
theorem FlagFamily.IsTransverseStillPair.isRegularMultiple
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {q : A.multiple 2}
    (h : A.IsTransverseStillPair q.val.1 q.val.2) :
    A.IsRegularMultiple q :=
  FlagFamily.IsRegularMultipleAtTime.isRegularMultiple
    (FlagFamily.IsTransverseStillPair.isRegularMultipleAtTime h)

/-- Bundled certified still-crossing reading, pairing a
`FlagFamily.StillCrossingReading A q` with its fixed-time still-pair
transversality witness and chosen source-chart orientations (F l.587–601). -/
structure CertifiedStillCrossingReading [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) (q : A.multiple 2) where
  /-- Local implicit crossing reading in physical outer time and movie height. -/
  reading : A.StillCrossingReading q
  /-- Fixed-time still-pair transversality certificate at `q`. -/
  transverse : A.IsTransverseStillPair q.val.1 q.val.2
  /-- Source-chart orientation signs for the two strands. -/
  positiveChart : Fin 2 → Bool

namespace CertifiedStillCrossingReading

variable [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
  {A : FlagFamily M} {q : A.multiple 2}

/-- Construct a `CertifiedStillCrossingReading` for any transverse still pair
and any choice of source-chart orientations (F l.587–601). -/
theorem exists_of_transverse (A : FlagFamily M) (q : A.multiple 2)
    (h : A.IsTransverseStillPair q.val.1 q.val.2) (o : Fin 2 → Bool) :
    ∃ C : CertifiedStillCrossingReading A q, C.positiveChart = o := by
  obtain ⟨R⟩ := A.exists_stillCrossingReading q h
  exact ⟨⟨R, h, o⟩, rfl⟩

/-- Physical `(outer time, movie height)` coordinates of the central crossing. -/
def centerPoint (_C : CertifiedStillCrossingReading A q) : ℝ × ℝ :=
  (q.val.1, A.height q.val.1 (q.val.2 0))

/-- The two strands at the crossing have strictly distinct depths. -/
theorem depth_ne (_C : CertifiedStillCrossingReading A q) :
    A.depth q.val.1 (q.val.2 0) ≠ A.depth q.val.1 (q.val.2 1) :=
  (A.injective_depth_of_multiple q).ne Fin.zero_ne_one

/-- Canonical index of the over-strand (larger ambient depth). -/
def overpassIndex (_C : CertifiedStillCrossingReading A q) : Fin 2 :=
  if A.depth q.val.1 (q.val.2 1) < A.depth q.val.1 (q.val.2 0) then 0 else 1

/-- Canonical index of the under-strand (smaller ambient depth). -/
def underpassIndex (_C : CertifiedStillCrossingReading A q) : Fin 2 :=
  if A.depth q.val.1 (q.val.2 1) < A.depth q.val.1 (q.val.2 0) then 1 else 0

/-- The over-strand and under-strand indices are distinct. -/
theorem overpass_ne_underpass (C : CertifiedStillCrossingReading A q) :
    C.overpassIndex ≠ C.underpassIndex := by
  unfold overpassIndex underpassIndex
  split_ifs <;> decide

/-- Strict depth separation between the canonical under-strand and
over-strand at the central crossing (F l.587–601). -/
theorem depth_underpass_lt_overpass (C : CertifiedStillCrossingReading A q) :
    A.depth q.val.1 (q.val.2 C.underpassIndex) <
      A.depth q.val.1 (q.val.2 C.overpassIndex) := by
  unfold overpassIndex underpassIndex
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (not_lt.mp h) C.depth_ne

private theorem planarDet_neg_left (a b : FlagSourcePlane) :
    ExceptionalQuadruple.planarDet (-a) b = -ExceptionalQuadruple.planarDet a b := by
  simp only [ExceptionalQuadruple.planarDet, Prod.fst_neg, Prod.snd_neg]
  ring

private theorem planarDet_neg_right (a b : FlagSourcePlane) :
    ExceptionalQuadruple.planarDet a (-b) = -ExceptionalQuadruple.planarDet a b := by
  simp only [ExceptionalQuadruple.planarDet, Prod.fst_neg, Prod.snd_neg]
  ring

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- Flipping the orientation of strand `0` negates the signed crossing
determinant (F l.587–601). -/
theorem crossingDet_flip_zero (R : A.StillCrossingReading q)
    (o : Fin 2 → Bool) (z : ℝ × ℝ) :
    R.crossingDet (fun i => if i = 0 then !o 0 else o i) z =
      -R.crossingDet o z := by
  have h0 : R.tangent (fun i => if i = 0 then !o 0 else o i) z 0 = -R.tangent o z 0 := by
    simp only [FlagFamily.StillCrossingReading.tangent, ite_true]
    by_cases ho : o 0 = true <;> simp [ho]
  have h1 : R.tangent (fun i => if i = 0 then !o 0 else o i) z 1 = R.tangent o z 1 := by
    simp only [FlagFamily.StillCrossingReading.tangent, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  simp only [FlagFamily.StillCrossingReading.crossingDet, h0, h1]
  by_cases hd : A.depth z.1 (R.sources z 1) < A.depth z.1 (R.sources z 0)
  · simp only [hd, ite_true, planarDet_neg_left]
  · simp only [hd, ite_false, planarDet_neg_right]

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- Flipping the orientation of strand `1` negates the signed crossing
determinant (F l.587–601). -/
theorem crossingDet_flip_one (R : A.StillCrossingReading q)
    (o : Fin 2 → Bool) (z : ℝ × ℝ) :
    R.crossingDet (fun i => if i = 1 then !o 1 else o i) z =
      -R.crossingDet o z := by
  have h0 : R.tangent (fun i => if i = 1 then !o 1 else o i) z 0 = R.tangent o z 0 := by
    simp only [FlagFamily.StillCrossingReading.tangent, show (0 : Fin 2) ≠ 1 by decide, ite_false]
  have h1 : R.tangent (fun i => if i = 1 then !o 1 else o i) z 1 = -R.tangent o z 1 := by
    simp only [FlagFamily.StillCrossingReading.tangent, ite_true]
    by_cases ho : o 1 = true <;> simp [ho]
  simp only [FlagFamily.StillCrossingReading.crossingDet, h0, h1]
  by_cases hd : A.depth z.1 (R.sources z 1) < A.depth z.1 (R.sources z 0)
  · simp only [hd, ite_true, planarDet_neg_right]
  · simp only [hd, ite_false, planarDet_neg_left]

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- Simultaneously flipping both strand orientations preserves the signed
crossing determinant (F l.587–601). -/
theorem crossingDet_flip_both (R : A.StillCrossingReading q)
    (o : Fin 2 → Bool) (z : ℝ × ℝ) :
    R.crossingDet (fun i => !o i) z = R.crossingDet o z := by
  have h0 : R.tangent (fun i => !o i) z 0 = -R.tangent o z 0 := by
    simp only [FlagFamily.StillCrossingReading.tangent]
    by_cases ho : o 0 = true <;> simp [ho]
  have h1 : R.tangent (fun i => !o i) z 1 = -R.tangent o z 1 := by
    simp only [FlagFamily.StillCrossingReading.tangent]
    by_cases ho : o 1 = true <;> simp [ho]
  simp only [FlagFamily.StillCrossingReading.crossingDet, h0, h1]
  by_cases hd : A.depth z.1 (R.sources z 1) < A.depth z.1 (R.sources z 0)
  · simp only [hd, ite_true, planarDet_neg_left, planarDet_neg_right, neg_neg]
  · simp only [hd, ite_false, planarDet_neg_left, planarDet_neg_right, neg_neg]

/-- Full simultaneous neighborhood certificate for a certified still crossing:
near `(q.val.1, A.height q.val.1 (q.val.2 0))`, the lifted pair stays in
`A.multiple 2`, realizes exact movie height `z.2`, preserves the strict
under-strand/over-strand depth order, has nonzero crossing determinant, and
maintains locally constant positive/negative crossing sign (F l.587–601). -/
theorem eventually_full_certificate (C : CertifiedStillCrossingReading A q) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 C.centerPoint,
      (z.1, C.reading.sources z) ∈ A.multiple 2 ∧
      (∀ i, A.height z.1 (C.reading.sources z i) = z.2) ∧
      A.depth z.1 (C.reading.sources z C.underpassIndex) <
        A.depth z.1 (C.reading.sources z C.overpassIndex) ∧
      (∀ i j, A.depth z.1 (C.reading.sources z i) < A.depth z.1 (C.reading.sources z j) ↔
        A.depth q.val.1 (q.val.2 i) < A.depth q.val.1 (q.val.2 j)) ∧
      (0 < C.reading.crossingDet C.positiveChart z ↔
        0 < C.reading.crossingDet C.positiveChart C.centerPoint) ∧
      C.reading.crossingDet C.positiveChart z ≠ 0 := by
  filter_upwards [C.reading.eventually_reads,
    C.reading.eventually_sign C.transverse C.positiveChart] with z hread hsign
  exact ⟨hread.1, hread.2.1, (hread.2.2 C.underpassIndex C.overpassIndex).mpr
    C.depth_underpass_lt_overpass, hread.2.2, hsign.1, hsign.2⟩

/-- Every certified still crossing is spacetime-regular in `A.multiple 2`. -/
theorem isRegularMultiple (C : CertifiedStillCrossingReading A q) :
    A.IsRegularMultiple q :=
  FlagFamily.IsTransverseStillPair.isRegularMultiple C.transverse

end CertifiedStillCrossingReading

/-- Explicit evaluation of `morseQuadratic 0` on the one-dimensional Euclidean
space `EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ))`: it is strictly a square,
nonnegative everywhere, and vanishes iff `y = 0` (F l.587–601). -/
theorem morseQuadratic_zero_finrank_one
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ))) :
    0 ≤ morseQuadratic 0 y ∧ (morseQuadratic 0 y = 0 ↔ y = 0) := by
  let : Unique (Fin (Module.finrank ℝ ℝ)) := by
    simpa only [Module.finrank_self] using (inferInstance : Unique (Fin 1))
  have hval : morseQuadratic 0 y = y default ^ 2 := by
    simp [morseQuadratic]
  rw [hval]
  refine ⟨sq_nonneg _, ?_⟩
  constructor
  · intro h
    ext i
    rw [Subsingleton.elim i default]
    exact sq_eq_zero_iff.mp h
  · intro hy
    simp [hy]

/-- Explicit evaluation of `morseQuadratic 1` on the one-dimensional Euclidean
space `EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ))`: it is strictly the
negation of a square, nonpositive everywhere, and vanishes iff `y = 0`
(F l.587–601). -/
theorem morseQuadratic_one_finrank_one
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ))) :
    morseQuadratic 1 y ≤ 0 ∧ (morseQuadratic 1 y = 0 ↔ y = 0) := by
  let : Unique (Fin (Module.finrank ℝ ℝ)) := by
    simpa only [Module.finrank_self] using (inferInstance : Unique (Fin 1))
  have hval : morseQuadratic 1 y = -(y default ^ 2) := by
    have hlt : (default : Fin (Module.finrank ℝ ℝ)).val < 1 := by
      have h0 : (default : Fin (Module.finrank ℝ ℝ)).val < Module.finrank ℝ ℝ :=
        (default : Fin (Module.finrank ℝ ℝ)).isLt
      simpa only [Module.finrank_self] using h0
    have h0 : (default : Fin (Module.finrank ℝ ℝ)).val = 0 := Nat.lt_one_iff.mp hlt
    simp [morseQuadratic, h0]
  rw [hval]
  refine ⟨neg_nonpos.mpr (sq_nonneg _), ?_⟩
  constructor
  · intro h
    ext i
    rw [Subsingleton.elim i default]
    exact sq_eq_zero_iff.mp (neg_eq_zero.mp h)
  · intro hy
    simp [hy]

/-- Evenness of `morseQuadratic` under sign reversal `y ↦ -y` in every
dimension and for every Morse index (F l.587–601). -/
theorem morseQuadratic_neg {d : ℕ} (index : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    morseQuadratic index (-y) = morseQuadratic index y := by
  simp [morseQuadratic]

/-- Bundled `C^n` R2 tangency/fold reading package produced by
`ProjectionTangencyReading.FlagDoubleTimeChart.exists_fold`, storing the Morse
index `≤ 1`, critical height section, `C^n` diffeomorphism chart, elapsed-time
and quadratic height equations, and depth-order preservation across both
branches of the fold (F l.587–601). -/
structure DoubleFoldReadingPackage {A : FlagFamily M} {q : A.multiple 2}
    (d : FlagDoubleTimeChart A q) (n : ℕ) where
  /-- Morse index (`0` for a birth/minimum, `1` for a death/maximum). -/
  index : ℕ
  /-- Critical fold section `c : ℝ → ℝ` parametrized by elapsed outer time. -/
  criticalSection : ℝ → ℝ
  /-- `C^n` fold chart splitting elapsed outer time and signed quadratic fibre. -/
  foldChart : OpenPartialHomeomorph FlagSourcePlane
    (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ)))
  /-- One-dimensional Morse index bound `index ≤ 1`. -/
  index_le_one : index ≤ 1
  /-- Critical section passes through `0` at elapsed time `0`. -/
  criticalSection_zero : criticalSection 0 = 0
  /-- Origin lies in the fold chart source. -/
  zero_mem_source : (0 : FlagSourcePlane) ∈ foldChart.source
  /-- Fold chart fixes the origin. -/
  foldChart_zero : foldChart 0 = (0, 0)
  /-- `C^n` regularity of the forward fold chart. -/
  smooth_foldChart : ContDiffOn ℝ n foldChart foldChart.source
  /-- `C^n` regularity of the inverse fold chart. -/
  smooth_foldChart_symm : ContDiffOn ℝ n foldChart.symm foldChart.target
  /-- First coordinate of `foldChart` equals elapsed outer time. -/
  time_eq : ∀ z ∈ foldChart.source, d.chart.time z = q.val.1 + (foldChart z).1
  /-- Exact signed quadratic height decomposition on `foldChart.source`. -/
  height_eq : ∀ z ∈ foldChart.source,
    d.chart.height A 0 z =
      d.chart.height A 0 (z.1, criticalSection z.1) +
        morseQuadratic index (foldChart z).2
  /-- Every point in `foldChart.source` maps into the actual double locus. -/
  mem_multiple : ∀ z ∈ foldChart.source, (d.chart.chart z).val ∈ A.multiple 2
  /-- Both branches preserve the exact strict over/under depth order of `q`. -/
  depth_order : ∀ z ∈ foldChart.source, ∀ i j,
    A.depth (d.chart.time z) ((d.chart.chart z).val.2 i) <
      A.depth (d.chart.time z) ((d.chart.chart z).val.2 j) ↔
    A.depth q.val.1 (q.val.2 i) < A.depth q.val.1 (q.val.2 j)

namespace DoubleFoldReadingPackage

variable {A : FlagFamily M} {q : A.multiple 2} {d : FlagDoubleTimeChart A q}

/-- Construct a `DoubleFoldReadingPackage` of any positive finite
differentiability order `n ≠ 0` at a nondegenerate height critical point on
the double-point stratum (F l.587–601). -/
theorem exists_of_nondegenerate [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (d : FlagDoubleTimeChart A q) (n : ℕ) (hn : n ≠ 0)
    (hcrit : deriv (fun r => d.chart.height A 0 (0, r)) 0 = 0)
    (hfold : iteratedDeriv 2 (fun r => d.chart.height A 0 (0, r)) 0 ≠ 0) :
    Nonempty (DoubleFoldReadingPackage d n) := by
  obtain ⟨k, c, K, hk, hc0, h0, hK0, hKs, hKi, hall⟩ :=
    d.exists_fold n hn hcrit hfold
  exact ⟨⟨k, c, K, hk, hc0, h0, hK0, hKs, hKi,
    fun z hz => (hall z hz).1,
    fun z hz => (hall z hz).2.1,
    fun z hz => (hall z hz).2.2.1,
    fun z hz => (hall z hz).2.2.2⟩⟩

/-- Birth/death Morse dichotomy for a `DoubleFoldReadingPackage`: either
`index = 0` (every nearby fold point has height `≥` the critical fold height,
with equality iff `(foldChart z).2 = 0`), or `index = 1` (every nearby fold
point has height `≤` the critical fold height, with equality iff
`(foldChart z).2 = 0`) (F l.587–601). -/
theorem height_birth_or_death {n : ℕ} (F : DoubleFoldReadingPackage d n) :
    (F.index = 0 ∧ ∀ z ∈ F.foldChart.source,
      d.chart.height A 0 (z.1, F.criticalSection z.1) ≤ d.chart.height A 0 z ∧
      (d.chart.height A 0 z = d.chart.height A 0 (z.1, F.criticalSection z.1) ↔
        (F.foldChart z).2 = 0)) ∨
    (F.index = 1 ∧ ∀ z ∈ F.foldChart.source,
      d.chart.height A 0 z ≤ d.chart.height A 0 (z.1, F.criticalSection z.1) ∧
      (d.chart.height A 0 z = d.chart.height A 0 (z.1, F.criticalSection z.1) ↔
        (F.foldChart z).2 = 0)) := by
  have hk : F.index = 0 ∨ F.index = 1 := by have := F.index_le_one; omega
  rcases hk with h0 | h1
  · left
    refine ⟨h0, fun z hz => ?_⟩
    have hh := F.height_eq z hz
    rw [h0] at hh
    obtain ⟨hge, heq⟩ := morseQuadratic_zero_finrank_one (F.foldChart z).2
    refine ⟨by linarith, ?_⟩
    rw [hh]
    constructor
    · intro h
      exact heq.mp (by linarith)
    · intro h
      rw [heq.mpr h, add_zero]
  · right
    refine ⟨h1, fun z hz => ?_⟩
    have hh := F.height_eq z hz
    rw [h1] at hh
    obtain ⟨hle, heq⟩ := morseQuadratic_one_finrank_one (F.foldChart z).2
    refine ⟨by linarith, ?_⟩
    rw [hh]
    constructor
    · intro h
      exact heq.mp (by linarith)
    · intro h
      rw [heq.mpr h, add_zero]

/-- Opposite branches of an R2 fold share the exact same outer time, the exact
same movie height, membership in `A.multiple 2`, and the exact same strict
over/under depth order as the central tangency `q` (F l.587–601). -/
theorem symmetric_branches {n : ℕ} (F : DoubleFoldReadingPackage d n)
    {z₁ z₂ : FlagSourcePlane} (hz₁ : z₁ ∈ F.foldChart.source)
    (hz₂ : z₂ ∈ F.foldChart.source)
    (htime : z₁.1 = z₂.1)
    (hfirst : (F.foldChart z₁).1 = (F.foldChart z₂).1)
    (hopp : (F.foldChart z₂).2 = -(F.foldChart z₁).2) :
    d.chart.time z₁ = d.chart.time z₂ ∧
    d.chart.height A 0 z₁ = d.chart.height A 0 z₂ ∧
    (d.chart.chart z₁).val ∈ A.multiple 2 ∧
    (d.chart.chart z₂).val ∈ A.multiple 2 ∧
    ∀ i j,
      A.depth (d.chart.time z₁) ((d.chart.chart z₁).val.2 i) <
        A.depth (d.chart.time z₁) ((d.chart.chart z₁).val.2 j) ↔
      A.depth (d.chart.time z₂) ((d.chart.chart z₂).val.2 i) <
        A.depth (d.chart.time z₂) ((d.chart.chart z₂).val.2 j) := by
  refine ⟨?_, ?_, F.mem_multiple z₁ hz₁, F.mem_multiple z₂ hz₂, fun i j => ?_⟩
  · rw [F.time_eq z₁ hz₁, F.time_eq z₂ hz₂, hfirst]
  · rw [F.height_eq z₁ hz₁, F.height_eq z₂ hz₂, htime, hopp, morseQuadratic_neg]
  · exact (F.depth_order z₁ hz₁ i j).trans (F.depth_order z₂ hz₂ i j).symm

/-- Cross-leaf bridge between `ProjectionTangencyReading` and
`ProjectionCrossingReading`: at any point `z ∈ F.foldChart.source` where the
double-point pair `d.chart.chart z` is a transverse still pair, there exists a
`CertifiedStillCrossingReading` at `d.chart.chart z` whose over/under depth
order agrees identically with the central fold's depth order at `q`
(F l.587–601). -/
theorem exists_compatible_crossingReading [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {n : ℕ} (F : DoubleFoldReadingPackage d n)
    {z : FlagSourcePlane} (hz : z ∈ F.foldChart.source)
    (htrans : A.IsTransverseStillPair (d.chart.time z) ((d.chart.chart z).val.2))
    (o : Fin 2 → Bool) :
    ∃ C : CertifiedStillCrossingReading A (d.chart.chart z),
      C.positiveChart = o ∧
      ∀ i j,
        A.depth (d.chart.chart z).val.1 ((d.chart.chart z).val.2 i) <
          A.depth (d.chart.chart z).val.1 ((d.chart.chart z).val.2 j) ↔
        A.depth q.val.1 (q.val.2 i) < A.depth q.val.1 (q.val.2 j) := by
  obtain ⟨C, hCo⟩ := CertifiedStillCrossingReading.exists_of_transverse A (d.chart.chart z) htrans o
  exact ⟨C, hCo, F.depth_order z hz⟩

end DoubleFoldReadingPackage

end CrossingAndTangencyReadings

/-! ### Section 5: Master Projection Multisheet & MM7 Normalization Assembly -/

section MasterAssembly

open ProjectionBranch
open ProjectionBranch.MM7

/-- Master Suite 1 — Smooth Double-Point, Diagonal, Divided-Difference &
Whitney/MM7 Branch Geometry: unifies `ProjectionDoublePoints`,
`ProjectionDiagonal`, `ProjectionDividedDifference`, and `ProjectionBranch`
into a single theorem certifying the exact Whitney and MM7 Hadamard divided
differences, singular-diagonal closure = rank-drop locus, no-triple and finite
height-slice control, and arbitrarily-close MM7 R2 points (F l.587–601). -/
theorem master_double_diagonal_branch_synthesis (s x m u t : ℝ) :
    (ProjectionDividedDifference.dividedDifference whitneyRemaining (((s, x), m), u) =
      (2 * m, x)) ∧
    (ProjectionDividedDifference.dividedDifference whitneyRemaining (((s, x), m), 0) = 0 ↔
      (s, ((x, m), (x, m))) ∈ closure ProjectionBranch.doublePoints ∧
      ¬ Injective (fderiv ℝ ProjectionBranch.projection (x, m))) ∧
    ({z : ProjectionBranch.Configuration |
        z ∈ closure ProjectionBranch.doublePoints ∧ z.1 = s ∧
        ProjectionBranch.height z.2.1 = t}.Finite) ∧
    (ProjectionDividedDifference.dividedDifference
        (heightGraphRemaining ProjectionBranch.MM7.height) (((s, t), 0), u) =
      (t - (u ^ 4 - s * u ^ 2), 0)) ∧
    (closure (HeightGraph.doublePoints MM7.height) =
      range (HeightGraph.resolve MM7.height)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ s₀ y₀ : ℝ, 0 < s₀ ∧ y₀ ≠ 0 ∧ MM7.reducedJacobian (s₀, y₀ ^ 2) = 0 ∧
        (s₀, ((MM7.height (s₀, y₀), y₀), (MM7.height (s₀, y₀), -y₀))) ∈
          HeightGraph.doublePoints MM7.height ∧
        dist (MM7.height (s₀, y₀), y₀) (MM7.height (s₀, y₀), -y₀) < ε) :=
  ⟨dividedDifference_whitneyRemaining s x m u,
    whitney_diagonal_divisor_iff_closure_and_rank_drop s (x, m),
    ProjectionBranch.finite_slice s t,
    dividedDifference_mm7_zero s t u,
    MM7.closure_doublePoints,
    fun _ hε => MM7.r2_arbitrarily_close hε⟩

/-- Suite 2 — Split-Graph to Framed MM7 Normalization: combines `ProjectionMM7SplitGraph`,
`ProjectionMM7Normalization`, `ProjectionMM7FramedNormalization`, `ProjectionBranch`, and
`ProjectionDividedDifference`, constructing from a smooth split graph `(A, B)` with transverse
height derivative and MM7 reduced-height jet:
1. the smooth reduced height `h` and Hadamard unit `SplitGraph.factor B h`,
2. the reduced MM7 chart with its exact R2 locus and unique boundary
   exceptional point,
3. the smooth global shear diffeomorphism group with normal submersion, and
4. a compactly supported framed ambient diffeotopy inside any prescribed
   neighborhood `U ∈ 𝓝 0` pulling back the full ordered normal framing of
   `framedModelHeight` to `SplitGraph.normal A B` (F l.596–601). -/
theorem master_splitGraph_to_framedMM7_synthesis {A B : SplitGraph.Base → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (htrans : fderiv ℝ B 0 (1, 0) ≠ 0)
    (hmm7 : ∀ h : ℝ × ℝ → ℝ, h 0 = 0 → ContDiff ℝ ∞ h →
      (∀ᶠ z : SplitGraph.Base in 𝓝 0,
        B z = (z.1 - h z.2) * SplitGraph.factor B h z) →
      fderiv ℝ (fun v => h (0, v)) 0 = 0 ∧
      (fderiv ℝ (fderiv ℝ (fun v => h (0, v))) 0).IsInvertible ∧
      deriv (fun s => deriv (fun ξ => h (s, ξ)) 0) 0 ≠ 0) :
    ∃ pipe : SplitGraphToFramedMM7Pipeline A B,
      (∀ s z, Surjective (fderiv ℝ (SplitGraph.normal A B s) z)) ∧
      (∀ z : ℝ × ℝ,
        0 < (pipe.reducedPkg.chart z).2 ∧
          MM7.reducedJacobian (pipe.reducedPkg.chart z) = 0 ↔
        0 < pipe.reducedPkg.paramMap z.1 ∧
          (pipe.reducedPkg.chart z).2 = pipe.reducedPkg.paramMap z.1 / 2) ∧
      (∀ U ∈ 𝓝 (0 : ℝ × HeightGraph.Ambient),
        ∃ (Φ : Diffeotopy 𝓘(ℝ, ℝ × HeightGraph.Ambient) ∞ (ℝ × HeightGraph.Ambient))
          (K : Set (ℝ × HeightGraph.Ambient)),
          IsCompact K ∧ K ⊆ U ∧ (∀ t, EqOn (fun z => Φ (t, z)) id Kᶜ) ∧
          (∀ t z, (Φ (t, z)).1 = z.1) ∧
          ∀ᶠ z : ℝ × HeightGraph.Ambient in 𝓝 0,
            let w := (z.1, SplitGraph.shear 1 A B pipe.factorPkg.height z.1 z.2)
            HeightGraph.normal pipe.framedPkg.targetHeight z.1 (Φ.final w).2 =
              SplitGraph.normal A B z.1 z.2 ∧
            (HeightGraph.normal pipe.framedPkg.targetHeight z.1 (Φ.final w).2 = 0 ↔
              z.2 ∈ range (SplitGraph.lift A B z.1))) := by
  obtain ⟨pipe⟩ := SplitGraphToFramedMM7Pipeline.exists_of_splitGraph_mm7_jet hB hB0 htrans hmm7
  exact ⟨pipe,
    fun s z => splitGraph_surjective_fderiv_normal hA hB s z,
    fun z => pipe.reducedPkg.r2_locus_iff z,
    fun U hU => pipe.exists_composed_normal_pullback hA hB hA0 hU⟩

/-- Master Suite 3 — Manifold-Atlas Multisheet Perturbation & 5-Sheet Ceiling:
unifies `ProjectionDoublePoints`, `ProjectionDiagonal`,
`ProjectionAtlasAdapters`, `ProjectionMultisheet`, and
`ProjectionRelativeMultisheet` for a jointly smooth embedded family
`A : ℝ → M → V` and surjective projection `π : V →L[ℝ] W`, producing a single
degree-4 multisheet perturbation on the standard manifold atlas with
simultaneous `C^5` and subunit Lipschitz bounds, open stationary parameter end
collars, whole-manifold embedding preservation, and exterior preservation
(F l.587–601). -/
theorem master_multisheet_atlas_synthesis
    {ι X V W M : Type*} [Countable ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M]
    (k : ι → ℕ) (hk : ∀ i, k i ≤ 4)
    (A : ℝ → M → V)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, X)) 𝓘(ℝ, V) ∞
      (fun z : ℝ × M => A z.1 z.2))
    (hEmb : ∀ s, Manifold.IsSmoothEmbedding 𝓘(ℝ, X) 𝓘(ℝ, V) ∞ (A s))
    (p : ∀ i, Fin (k i + 1) → M)
    (π : V →L[ℝ] W) (hπ : Surjective π)
    (C : ∀ i, Fin (k i + 1) → Set (ℝ × X))
    (hC : ∀ i j, IsCompact (C i j))
    (hCO : ∀ i j, C i j ⊆ univ ×ˢ (chartAt X (p i j)).target)
    {U : Set V} (hU : IsOpen U) {K : Set (ℝ × V)} (hK : IsCompact K)
    (hKU : K ⊆ Ioo 0 1 ×ˢ U)
    (Q : ∀ i, Set (ℝ × (Fin (k i + 1) → X)))
    (hsource : ∀ i q, q ∈ Q i → ∀ j, (q.1, q.2 j) ∈ C i j)
    (htrack : ∀ i q, q ∈ Q i → ∀ j,
      (q.1, A q.1 ((chartAt X (p i j)).symm (q.2 j))) ∈ K)
    (hdistinct : ∀ i q, q ∈ Q i →
      Injective (fun j => (chartAt X (p i j)).symm (q.2 j)))
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ P : SupportedMultisheetPerturbation k π
        (fun i j z => A z.1 ((chartAt X (p i j)).symm z.2)) Q U ε,
      (∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧
        ∀ s ∈ T, ∀ y : V, P.displacement (s, y) = 0) ∧
      (∀ s, Manifold.IsSmoothEmbedding 𝓘(ℝ, X) 𝓘(ℝ, V) ∞
        (fun x => A s x + P.displacement (s, A s x))) := by
  obtain ⟨P, hEmb'⟩ := SupportedMultisheetPerturbation.exists_of_manifold_charts
    (degree := 4) hk A hA hEmb p hπ C hC hCO hU hK hKU hsource htrack hdistinct hε
  exact ⟨P, P.parameter_end_collars, hEmb'⟩

/-- Master Suite 4 — Unified Still-Crossing & R2-Tangency Reading Synthesis:
unifies `ProjectionCrossingReading`, `ProjectionTangencyReading`, and the
5-sheet ceiling of `ProjectionMultisheet` on any smooth `FlagFamily M`
(F l.587–601). -/
theorem master_crossing_and_tangency_reading_synthesis
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) :
    (∀ {k : ℕ}, 4 ≤ k → ∀ q : A.multiple (k + 1), ¬ A.IsRegularMultiple q) ∧
    (∀ (q : A.multiple 2), A.IsTransverseStillPair q.val.1 q.val.2 →
      ∀ o : Fin 2 → Bool,
        ∃ C : CertifiedStillCrossingReading A q,
          C.positiveChart = o ∧
          A.IsRegularMultiple q ∧
          A.depth q.val.1 (q.val.2 C.underpassIndex) <
            A.depth q.val.1 (q.val.2 C.overpassIndex) ∧
          (∀ᶠ z : ℝ × ℝ in 𝓝 C.centerPoint,
            (z.1, C.reading.sources z) ∈ A.multiple 2 ∧
            (∀ i, A.height z.1 (C.reading.sources z i) = z.2) ∧
            (0 < C.reading.crossingDet C.positiveChart z ↔
              0 < C.reading.crossingDet C.positiveChart C.centerPoint) ∧
            C.reading.crossingDet C.positiveChart z ≠ 0)) ∧
    (∀ (q : A.multiple 2) (d : FlagDoubleTimeChart A q) (n : ℕ), n ≠ 0 →
      deriv (fun r => d.chart.height A 0 (0, r)) 0 = 0 →
      iteratedDeriv 2 (fun r => d.chart.height A 0 (0, r)) 0 ≠ 0 →
      ∃ F : DoubleFoldReadingPackage d n,
        (F.index = 0 ∨ F.index = 1) ∧
        ∀ z ∈ F.foldChart.source,
          A.IsTransverseStillPair (d.chart.time z) (d.chart.chart z).val.2 →
          ∀ o : Fin 2 → Bool,
            ∃ C : CertifiedStillCrossingReading A (d.chart.chart z),
              C.positiveChart = o ∧
              ∀ i j,
                A.depth (d.chart.chart z).val.1 ((d.chart.chart z).val.2 i) <
                  A.depth (d.chart.chart z).val.1 ((d.chart.chart z).val.2 j) ↔
                A.depth q.val.1 (q.val.2 i) < A.depth q.val.1 (q.val.2 j)) := by
  refine ⟨fun hk q => FlagFamily.not_isRegularMultiple_of_four_le A hk q, ?_, ?_⟩
  · intro q htrans o
    obtain ⟨C, hCo⟩ := CertifiedStillCrossingReading.exists_of_transverse A q htrans o
    refine ⟨C, hCo, C.isRegularMultiple, C.depth_underpass_lt_overpass, ?_⟩
    exact C.eventually_full_certificate.mono fun z hz =>
      ⟨hz.1, hz.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2⟩
  · intro q d n hn hcrit hfold
    obtain ⟨F⟩ := DoubleFoldReadingPackage.exists_of_nondegenerate d n hn hcrit hfold
    have hidx : F.index = 0 ∨ F.index = 1 := by have := F.index_le_one; omega
    exact ⟨F, hidx, fun z hz htrans o => F.exists_compatible_crossingReading hz htrans o⟩

/-- Top-level master bundle unifying all twelve `ExoticS4.Lib.Movie.Projection*`
leaves for a smooth `FlagFamily M`: packages the Whitney/MM7 divided-difference
and branch closure invariants, the 5-sheet regular-multiplicity ceiling and
parallel-ribbon negative control, and the universal still-crossing and R2-fold
reading interfaces (GM.3; Paper F l.587–601, 1298–1319; S8 §§2–5). -/
structure MasterProjectionMultisheetMM7Bundle
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) : Prop where
  /-- Exact Whitney and MM7 Hadamard divided differences and branch closure. -/
  branch_and_mm7 : ∀ s x m u t : ℝ,
    ProjectionDividedDifference.dividedDifference whitneyRemaining (((s, x), m), u) =
      (2 * m, x) ∧
    ProjectionDividedDifference.dividedDifference
        (heightGraphRemaining ProjectionBranch.MM7.height) (((s, t), 0), u) =
      (t - (u ^ 4 - s * u ^ 2), 0) ∧
    closure (HeightGraph.doublePoints MM7.height) =
      range (HeightGraph.resolve MM7.height)
  /-- Five-or-more sheet incidence can never be regular in `A`. -/
  five_sheet_ceiling : ∀ {k : ℕ}, 4 ≤ k → ∀ q : A.multiple (k + 1), ¬ A.IsRegularMultiple q
  /-- Parallel depth-displaced ribbons exhibit a nonregular protected double zero. -/
  parallel_ribbon_control :
    Injective (fun j => parallelProductRibbon j 0) ∧
    multisheetDifference (k := 1) (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ)
      parallelProductRibbon 0 0 = 0 ∧
    ¬ Surjective (fderiv ℝ
      (multisheetDifference (k := 1) (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ)
        parallelProductRibbon 0) 0)
  /-- Every transverse still pair in `A` admits a certified crossing reading
  with spacetime regularity and locally constant sign for any orientation `o`. -/
  crossing_readings : ∀ (q : A.multiple 2), A.IsTransverseStillPair q.val.1 q.val.2 →
    ∀ o : Fin 2 → Bool, ∃ C : CertifiedStillCrossingReading A q, C.positiveChart = o
  /-- Every nondegenerate height fold on `A.multiple 2` admits a `C^n`
  `DoubleFoldReadingPackage` for every `n ≠ 0`. -/
  tangency_fold_readings : ∀ (q : A.multiple 2) (d : FlagDoubleTimeChart A q) (n : ℕ),
    n ≠ 0 →
    deriv (fun r => d.chart.height A 0 (0, r)) 0 = 0 →
    iteratedDeriv 2 (fun r => d.chart.height A 0 (0, r)) 0 ≠ 0 →
    Nonempty (DoubleFoldReadingPackage d n)

/-- Combined summary theorem: given any smooth `FlagFamily M`, constructs
`MasterProjectionMultisheetMM7Bundle A` (F l.587–601). -/
theorem master_projection_multisheet_mm7_unification
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) :
    MasterProjectionMultisheetMM7Bundle A where
  branch_and_mm7 := fun s x m u t =>
    ⟨dividedDifference_whitneyRemaining s x m u,
      dividedDifference_mm7_zero s t u,
      MM7.closure_doublePoints⟩
  five_sheet_ceiling := fun hk q => FlagFamily.not_isRegularMultiple_of_four_le A hk q
  parallel_ribbon_control := parallelProductRibbon_nonregular
  crossing_readings := fun q htrans o =>
    CertifiedStillCrossingReading.exists_of_transverse A q htrans o
  tangency_fold_readings := fun _q d n hn hcrit hfold =>
    DoubleFoldReadingPackage.exists_of_nondegenerate d n hn hcrit hfold

end MasterAssembly

end ExoticS4.Lib.Movie.ProjectionMultisheetMM7Assembly


