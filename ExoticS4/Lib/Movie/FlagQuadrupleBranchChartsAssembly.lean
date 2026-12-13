/-
Unified pure-library assembly for projection–height flag genericity, adapted
branch source charts, diagonal excision finiteness, squared half-separation
descent, branch reduction, mixed MM8 triple curves, implicit signed branch
charts, mixed graph density, Morse–sheet passage isolation, fixed-time
multisheet charts, common braid axes, centered braid source charts, quadruple
side cuts, supported tangent graph deformations, and affine MM10 tangent
catalogue models (Paper F l.578–601; Bar-Natan Figs. 11–13; S8 §§3, 5; T4).
-/
module

public import ExoticS4.Lib.Movie.FlagGeneric
public import ExoticS4.Lib.Movie.FlagAdaptedSource
public import ExoticS4.Lib.Movie.FlagDiagonalFiniteness
public import ExoticS4.Lib.Movie.FlagSquaredSeparation
public import ExoticS4.Lib.Movie.FlagBranchReduction
public import ExoticS4.Lib.Movie.FlagMixedBranch
public import ExoticS4.Lib.Movie.FlagImplicitBranch
public import ExoticS4.Lib.Movie.FlagMixedGraphDensity
public import ExoticS4.Lib.Movie.FlagQuadrupleCharts
public import ExoticS4.Lib.Movie.FlagMorseSheet
public import ExoticS4.Lib.Movie.FlagQuadrupleAxis
public import ExoticS4.Lib.Movie.FlagQuadrupleCuts
public import ExoticS4.Lib.Movie.FlagQuadrupleGraphDeformation
public import ExoticS4.Lib.Movie.FlagQuadrupleTangentModel
public import ExoticS4.Lib.Movie.FlagBraidSourceCharts

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flag Quadruple & Branch Charts Unifying Assembly

This pure-library assembly unifies fifteen `ExoticS4.Lib.Movie.Flag*` leaves
into five cohesive geometric, analytic, and differential-topological packages
covering projection–height flags, branch resolutions, Morse–sheet passages,
and MM10 quadruple normalizations (Paper F l.578–601; Bar-Natan Figs. 11–13;
S8 §§3, 5; T4):

1. **Section 1 — Flag Genericity, Exceptional Taxonomy, Adapted Branch Sources
   & Diagonal Excision:**
   Unifies `FlagGeneric`, `FlagAdaptedSource`, and `FlagDiagonalFiniteness`.
   Establishes the combinatorial classification of the sixteen `ExceptionalKind`
   types (MM1–MM15 plus `distantExchange`), functoriality of `FlagFamily.multiple`,
   nonexceptional slice density under `FlagGeneric`, linear-equivalence and
   smooth adapted branch source packages (both general and height-depth graphs),
   collision-implies-branch lifting into `FlagGeneric`, and the B0/B1/B2
   diagonal excision suite for `ReducedBranchFlag`.

2. **Section 2 — Squared Separation, Implicit Signed Branch Charts, Branch
   Reduction & Mixed MM8 Triple Curves:**
   Unifies `FlagSquaredSeparation`, `FlagImplicitBranch`, `FlagBranchReduction`,
   and `FlagMixedBranch`. Packages smooth half-space descent and Seeley
   extension for even germs, exact diagonal inward derivative formulas, shear
   perturbation of separate-sheet slopes, `SignedZeroChart` resolution and
   persistent divided-difference regularity, simultaneous reduction of signed
   branch charts with projection extensions, and the MM8 partial-diagonal triple curve
   construction given `FlagGeneric`.

3. **Section 3 — Morse–Sheet Passages, Mixed Graph Density & Fixed-Time
   Multisheet Charts:**
   Unifies `FlagMorseSheet`, `FlagMixedGraphDensity`, and `FlagQuadrupleCharts`.
   Establishes the additive group action of `MixedGraph.tiltHeight`, exact
   jet prescription, existence of arbitrarily small generic tilt perturbations
   giving simultaneous 5-equation surjectivity and non-vanishing double-curve
   Hessians, global compactness-based finiteness and closedness of
   `FlagFamily.morseSheetIncidence`, and fixed-time multisheet / triple graph
   charts on regular and stationary slices.

4. **Section 4 — Quadruple Braid Axis, Centered Open Source Charts, Side Cuts,
   Supported Tangent Deformations & Affine MM10 Catalogue Models:**
   Unifies `FlagQuadrupleAxis`, `FlagBraidSourceCharts`, `FlagQuadrupleCuts`,
   `FlagQuadrupleGraphDeformation`, and `FlagQuadrupleTangentModel`. Establishes
   algebraic invertibility of `unpackBraid` and `heightAxis`, simultaneous
   centered open manifold charts for all four quadruple sheets, two-sided
   interleaved 5-cut R3 level sequences, compactly supported tangent graph
   deformations preserving all physical over/under depth orders, and the
   positive-chamber affine MM10 `ModelChart` normalizations.

5. **Section 5 — Master Flag Quadruple & Branch Charts Unifying Assembly:**
   Combines fifteen modules into bundled suites (`BranchLocalSuite`, `MorseSheetSuite`,
   `QuadrupleCompleteSuite`, `MasterFlagQuadrupleBranchChartsBundle`) and combined theorems
   given `FlagGeneric A` covering branch collisions, MM8 triple curves, Morse–sheet
   isolation & density, and MM10 quadruple geometry.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Movie.FlagQuadrupleBranchChartsAssembly

open ContinuousLinearMap Filter Function Set TauCeti
open ExoticS4.Movie
open scoped ContDiff Manifold Topology

/-! ### Section 1: Flag Genericity, Exceptional Taxonomy, Adapted Sources & Diagonal Excision -/

section GenericAdaptedExcision

/-! #### 1.1 Exceptional-kind taxonomy and Bar-Natan movie-move indexing -/

/-- Whether an exceptional kind corresponds to a local Bar-Natan movie move
MM1–MM15 (as opposed to a global `distantExchange`). -/
def isLocalMovieMove (k : ExceptionalKind) : Bool :=
  k.movieMove.isSome

/-- Coarse geometric grouping of the sixteen `ExceptionalKind` strata into
branch moves, pure multisheet moves, height/Morse moves, and global exchange. -/
inductive ExceptionalStratumGroup
  | branch
  | multisheet
  | heightMorse
  | globalExchange
  deriving DecidableEq

/-- Assign each `ExceptionalKind` to its coarse geometric stratum group. -/
def exceptionalGroup : ExceptionalKind → ExceptionalStratumGroup
  | .branchConfluenceElliptic => .branch
  | .branchConfluenceHyperbolic => .branch
  | .horizontalBranch => .branch
  | .branchThroughSheet => .branch
  | .branchAtHeightExtremum => .branch
  | .branchAtHeightSaddle => .branch
  | .doubleConfluenceElliptic => .multisheet
  | .doubleConfluenceHyperbolic => .multisheet
  | .tripleConfluence => .multisheet
  | .tripleAtDoubleExtremum => .multisheet
  | .quadruple => .multisheet
  | .doubleHeightCusp => .heightMorse
  | .heightBirthDeath => .heightMorse
  | .sheetAtHeightExtremum => .heightMorse
  | .sheetAtHeightSaddle => .heightMorse
  | .distantExchange => .globalExchange

/-- `distantExchange` is the unique exceptional kind without a local movie-move
number. -/
theorem movieMove_eq_none_iff (k : ExceptionalKind) :
    k.movieMove = none ↔ k = .distantExchange := by
  cases k <;> simp [ExceptionalKind.movieMove]

/-- Every local movie move receives an index in `{1, ..., 15}`. -/
theorem movieMove_bounds {k : ExceptionalKind} {n : ℕ} (h : k.movieMove = some n) :
    1 ≤ n ∧ n ≤ 15 := by
  cases k <;> simp only [ExceptionalKind.movieMove, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> omega

/-- `ExceptionalKind.movieMove` is injective across all sixteen exceptional
kinds (both on local moves MM1–MM15 and on `distantExchange`). -/
theorem movieMove_injective : Injective ExceptionalKind.movieMove := by
  intro a b hab
  cases a <;> cases b <;> simp [ExceptionalKind.movieMove] at hab ⊢

/-- Every integer `n` with `1 ≤ n ≤ 15` is realized by a unique local
`ExceptionalKind`. -/
theorem existsUnique_exceptionalKind_of_movieMove {n : ℕ} (h1 : 1 ≤ n) (h15 : n ≤ 15) :
    ∃! k : ExceptionalKind, k.movieMove = some n := by
  have hex : ∃ k : ExceptionalKind, k.movieMove = some n := by
    interval_cases n
    · exact ⟨.branchConfluenceElliptic, rfl⟩
    · exact ⟨.branchConfluenceHyperbolic, rfl⟩
    · exact ⟨.doubleConfluenceElliptic, rfl⟩
    · exact ⟨.doubleConfluenceHyperbolic, rfl⟩
    · exact ⟨.tripleConfluence, rfl⟩
    · exact ⟨.tripleAtDoubleExtremum, rfl⟩
    · exact ⟨.horizontalBranch, rfl⟩
    · exact ⟨.branchThroughSheet, rfl⟩
    · exact ⟨.doubleHeightCusp, rfl⟩
    · exact ⟨.quadruple, rfl⟩
    · exact ⟨.heightBirthDeath, rfl⟩
    · exact ⟨.branchAtHeightExtremum, rfl⟩
    · exact ⟨.branchAtHeightSaddle, rfl⟩
    · exact ⟨.sheetAtHeightExtremum, rfl⟩
    · exact ⟨.sheetAtHeightSaddle, rfl⟩
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, hk, fun k' hk' => movieMove_injective (hk'.trans hk.symm)⟩

/-- Local movie moves are precisely those not in the `globalExchange` group. -/
theorem isLocalMovieMove_iff_group_ne (k : ExceptionalKind) :
    isLocalMovieMove k = true ↔ exceptionalGroup k ≠ .globalExchange := by
  cases k <;> simp [isLocalMovieMove, ExceptionalKind.movieMove, exceptionalGroup]

/-- The quadruple move is uniquely indexed as Bar-Natan movie move MM10. -/
theorem quadruple_movieMove_iff (k : ExceptionalKind) :
    k.movieMove = some 10 ↔ k = .quadruple :=
  ⟨fun h => movieMove_injective h, fun h => h ▸ rfl⟩

/-- The branch-through-sheet move is uniquely indexed as MM8. -/
theorem branchThroughSheet_movieMove_iff (k : ExceptionalKind) :
    k.movieMove = some 8 ↔ k = .branchThroughSheet :=
  ⟨fun h => movieMove_injective h, fun h => h ▸ rfl⟩

/-- The horizontal-branch move is uniquely indexed as MM7. -/
theorem horizontalBranch_movieMove_iff (k : ExceptionalKind) :
    k.movieMove = some 7 ↔ k = .horizontalBranch :=
  ⟨fun h => movieMove_injective h, fun h => h ▸ rfl⟩

/-! #### 1.2 Multisheet functoriality, `FlagGeneric` slices & nonexceptional density -/

section MultisheetAndSlices

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Pulling back a `k`-sheet incidence along an injection `e : Fin m ↪ Fin k`
yields an `m`-sheet incidence at the same outer time. -/
def multiplePullback (A : FlagFamily M) {m k : ℕ} (e : Fin m ↪ Fin k)
    (q : A.multiple k) : A.multiple m :=
  ⟨(q.val.1, q.val.2 ∘ e), q.property.1.comp e.injective,
    fun i j => q.property.2 (e i) (e j)⟩

/-- The outer time of a pulled-back incidence equals the original outer time. -/
@[simp] theorem multiplePullback_time (A : FlagFamily M) {m k : ℕ} (e : Fin m ↪ Fin k)
    (q : A.multiple k) : (multiplePullback A e q).val.1 = q.val.1 := rfl

/-- The source tuple of a pulled-back incidence is `q.val.2 ∘ e`. -/
@[simp] theorem multiplePullback_sources (A : FlagFamily M) {m k : ℕ} (e : Fin m ↪ Fin k)
    (q : A.multiple k) : (multiplePullback A e q).val.2 = q.val.2 ∘ e := rfl

/-- If all sources of `q : A.multiple k` lie in `A.core`, then all sources of
any pullback `multiplePullback A e q` also lie in `A.core`. -/
theorem multiplePullback_mem_core (A : FlagFamily M) {m k : ℕ} (e : Fin m ↪ Fin k)
    {q : A.multiple k} (hc : ∀ i, q.val.2 i ∈ A.core) :
    ∀ i, (multiplePullback A e q).val.2 i ∈ A.core :=
  fun i => hc (e i)

/-- Reindexing a `k`-sheet incidence by a permutation `σ : Equiv.Perm (Fin k)`
yields an equivalence on `A.multiple k`. -/
def multiplePermEquiv (A : FlagFamily M) {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    A.multiple k ≃ A.multiple k where
  toFun := multiplePullback A σ.toEmbedding
  invFun := multiplePullback A σ.symm.toEmbedding
  left_inv q := Subtype.ext (Prod.ext rfl (by ext i; simp [multiplePullback]))
  right_inv q := Subtype.ext (Prod.ext rfl (by ext i; simp [multiplePullback]))

/-- All sheets of an incidence `q : A.multiple k` share the same movie height. -/
theorem multiple_height_eq (A : FlagFamily M) {k : ℕ} (q : A.multiple k) (i j : Fin k) :
    A.height q.val.1 (q.val.2 i) = A.height q.val.1 (q.val.2 j) :=
  congrArg (fun p : FlagProjectionSpace => p.2.2) (q.property.2 i j)

/-- Distinct sheets of an incidence `q : A.multiple k` have distinct over/under
depths because `A.embed s` is an embedding and projections coincide. -/
theorem multiple_depth_ne (A : FlagFamily M) {k : ℕ} (q : A.multiple k)
    {i j : Fin k} (hij : i ≠ j) :
    (A.embed q.val.1 (q.val.2 i)).2 ≠ (A.embed q.val.1 (q.val.2 j)).2 := by
  intro hdepth
  exact hij (q.property.1 ((A.embedding q.val.1).injective
    (Prod.ext (q.property.2 i j) hdepth)))

/-- Under `FlagGeneric A`, the set of exceptional outer times is finite. -/
theorem finite_exceptional_times {A : FlagFamily M} (hA : FlagGeneric A) :
    (range (fun q : ExceptionalPoint A => q.parameter)).Finite := by
  rw [← Set.image_univ]
  exact hA.finite_exceptional.image _

/-- Every nonempty open interval `Ioo a b` contains a nonexceptional outer time
under `FlagGeneric A`. -/
theorem exists_nonexceptional_in_Ioo {A : FlagFamily M} (hA : FlagGeneric A)
    {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Ioo a b, A.IsNonexceptional s := by
  have hInf : (Ioo a b).Infinite := Set.Ioo_infinite hab
  have hDiff : (Ioo a b \ range (fun q : ExceptionalPoint A => q.parameter)).Nonempty :=
    (hInf.sdiff (finite_exceptional_times hA)).nonempty
  obtain ⟨s, hsIoo, hsNot⟩ := hDiff
  refine ⟨s, hsIoo, fun q hq => hsNot ⟨q, hq⟩⟩

/-- Every nonempty open subinterval of `Icc 0 1` contains an outer time whose
slice satisfies `RegularFlagSlice A s`. -/
theorem exists_regularFlagSlice_in_Ioo {A : FlagFamily M} (hA : FlagGeneric A)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ s ∈ Ioo a b, RegularFlagSlice A s := by
  obtain ⟨s, hs, hnon⟩ := exists_nonexceptional_in_Ioo hA hab
  exact ⟨s, hs, hA.ordinary_slice s ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩ hnon⟩

/-- On a `RegularFlagSlice A s`, any point of `A.core` participating in a
2-sheet or 3-sheet incidence has immersive projection and noncritical height. -/
theorem regularFlagSlice_double_sheets_regular {A : FlagFamily M} {s : ℝ}
    (h : RegularFlagSlice A s) {q : A.multiple 2} (hq : q.val.1 = s)
    (hc : ∀ i, q.val.2 i ∈ A.core) (i : Fin 2) :
    Injective (mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagProjectionSpace)
      (A.projection s) (q.val.2 i)) ∧ ¬ A.IsHeightCritical s (q.val.2 i) := by
  have hpair := (h.double q hq hc).1 i
  exact ⟨not_not.mp hpair.1, hpair.2⟩

/-- On a `RegularFlagSlice A s`, every 3-sheet incidence on `A.core` has
immersive projection and noncritical height on all three sheets, together with
a 1D stratum chart with nonzero time derivative. -/
theorem regularFlagSlice_triple_sheets_regular {A : FlagFamily M} {s : ℝ}
    (h : RegularFlagSlice A s) {q : A.multiple 3} (hq : q.val.1 = s)
    (hc : ∀ i, q.val.2 i ∈ A.core) :
    (∀ i, Injective (mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagProjectionSpace)
        (A.projection s) (q.val.2 i)) ∧ ¬ A.IsHeightCritical s (q.val.2 i)) ∧
      ∃ d : FlagStratumChart (A.multiple 3) q ℝ, deriv d.time 0 ≠ 0 := by
  obtain ⟨hsh, hd⟩ := h.triple q hq hc
  exact ⟨fun i => ⟨not_not.mp (hsh i).1, (hsh i).2⟩, hd⟩

/-- Under `FlagGeneric A`, any `k`-sheet incidence with `5 ≤ k` on `[0, 1]`
cannot have all sources in `A.core` (extending `no_quintuple` to all `k ≥ 5`). -/
theorem no_multiple_of_five_le {A : FlagFamily M} (hA : FlagGeneric A)
    {k : ℕ} (hk : 5 ≤ k) (q : A.multiple k) (hs : q.val.1 ∈ Icc (0 : ℝ) 1) :
    ¬ ∀ i, q.val.2 i ∈ A.core := by
  intro hc
  let e : Fin 5 ↪ Fin k := Fin.castLEEmb hk
  exact hA.no_quintuple (multiplePullback A e q) hs (multiplePullback_mem_core A e hc)

/-- Under `FlagGeneric A`, any nonexceptional time `s ∈ [0, 1]` excludes all
`k`-sheet incidences on `A.core` for every `k ≥ 4`. -/
theorem no_multiple_of_four_le_on_nonexceptional {A : FlagFamily M} (hA : FlagGeneric A)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hnon : A.IsNonexceptional s)
    {k : ℕ} (hk : 4 ≤ k) (q : A.multiple k) (hqs : q.val.1 = s) :
    ¬ ∀ i, q.val.2 i ∈ A.core := by
  intro hc
  let e : Fin 4 ↪ Fin k := Fin.castLEEmb hk
  exact (hA.ordinary_slice s hs hnon).no_quadruple (multiplePullback A e q) hqs
    (multiplePullback_mem_core A e hc)

/-- A `FlagConfiguration` that `lists` an ordered `k`-tuple has cardinality `k`. -/
theorem flagConfiguration_lists_card {A : FlagFamily M} {c : FlagConfiguration A}
    {k : ℕ} {x : Fin k → M} (h : c.lists x) : c.sources.card = k := by
  have h1 : (c.sources : Set M).ncard = k := by
    rw [h.1, Set.ncard_range_of_injective h.2, Nat.card_eq_fintype_card, Fintype.card_fin]
  simpa only [Set.ncard_coe_finset] using h1

end MultisheetAndSlices

/-! #### 1.3 Linear & smooth adapted branch source packages (`FlagAdaptedSource`) -/

/-- At a singular projection of an immersed source plane, pairing a regular
projected scalar functional with omitted depth yields a continuous linear
automorphism of `FlagSourcePlane` (S8 §3). -/
def branchSourceCoordinatesEquiv
    (L : FlagSourcePlane →L[ℝ] FlagAmbientSpace)
    (read : FlagProjectionSpace →L[ℝ] ℝ) (hL : Injective L)
    (hP : ¬ Injective ((fst ℝ FlagProjectionSpace ℝ).comp L))
    (hread : read.comp ((fst ℝ FlagProjectionSpace ℝ).comp L) ≠ 0) :
    FlagSourcePlane ≃L[ℝ] FlagSourcePlane := by
  let Q : FlagSourcePlane →L[ℝ] FlagSourcePlane :=
    (read.comp ((fst ℝ FlagProjectionSpace ℝ).comp L)).prod
      ((snd ℝ FlagProjectionSpace ℝ).comp L)
  have hInj : Injective Q := injective_branchSourceCoordinates L read hL hP hread
  exact (Q.toLinearMap.linearEquivOfInjective hInj rfl).toContinuousLinearEquiv

/-- Explicit evaluation formula for `branchSourceCoordinatesEquiv`. -/
@[simp] theorem branchSourceCoordinatesEquiv_apply
    (L : FlagSourcePlane →L[ℝ] FlagAmbientSpace)
    (read : FlagProjectionSpace →L[ℝ] ℝ) (hL : Injective L)
    (hP : ¬ Injective ((fst ℝ FlagProjectionSpace ℝ).comp L))
    (hread : read.comp ((fst ℝ FlagProjectionSpace ℝ).comp L) ≠ 0)
    (v : FlagSourcePlane) :
    branchSourceCoordinatesEquiv L read hL hP hread v =
      (read (L v).1, (L v).2) := rfl

/-- Bundled adapted source chart at a projection branch `(s, p)` using an
automatically chosen regular projected scalar functional `read` and the omitted
depth coordinate (Paper F l.587–601; S8 §3). -/
structure AdaptedBranchSourcePackage
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    (A : FlagFamily M) (s : ℝ) (p : M) where
  /-- Regular projected scalar linear functional at `(s, p)`. -/
  read : FlagProjectionSpace →L[ℝ] ℝ
  /-- Nonvanishing spatial derivative of `read ∘ A.projection s` at `p`. -/
  regular_read : mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ)
    (fun q => read (A.projection s q)) p ≠ 0
  /-- Time-preserving adapted source chart sending `(s, u)` to `(s, read(P), depth)`. -/
  chart : OpenPartialHomeomorph (ℝ × FlagSourcePlane) (ℝ × FlagSourcePlane)
  /-- Base point lies in the adapted chart domain. -/
  center_mem : (s, chartAt FlagSourcePlane p p) ∈ chart.source
  /-- Adapted chart domain lies inside the original manifold chart target. -/
  source_subset : chart.source ⊆ (univ : Set ℝ) ×ˢ (chartAt FlagSourcePlane p).target
  /-- Smooth inverse of the adapted source chart on its target. -/
  smooth_inv : ContDiffOn ℝ ∞ chart.symm chart.target
  /-- Inverse preserves time and recovers both `read ∘ projection` and depth. -/
  inv_identities : ∀ z ∈ chart.target,
    (chart.symm z).1 = z.1 ∧
    read (A.projection z.1 ((chartAt FlagSourcePlane p).symm (chart.symm z).2)) = z.2.1 ∧
    (A.embed z.1 ((chartAt FlagSourcePlane p).symm (chart.symm z).2)).2 = z.2.2

/-- Every projection branch `(s, p)` of a smooth `FlagFamily M` (even if
height-critical!) admits an `AdaptedBranchSourcePackage`. -/
theorem AdaptedBranchSourcePackage.exists_of_branch
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) {s : ℝ} {p : M} (hBranch : A.IsBranch s p) :
    Nonempty (AdaptedBranchSourcePackage A s p) := by
  obtain ⟨read, hread⟩ := A.exists_regularProjectedCoordinate s p
  obtain ⟨C, hmem, hsub, hinv, hid⟩ := A.exists_branchSourceChart hBranch read hread
  exact ⟨⟨read, hread, C, hmem, hsub, hinv, hid⟩⟩

/-- Bundled height–depth adapted branch graph at a height-regular branch `(s, p)`:
packages the time-preserving adapted source chart and a globally smooth spatial
graph representative `f : (ℝ × ℝ) × ℝ → ℝ × ℝ` in the exact argument order of
the Hadamard divided difference (Paper F l.587–601; T4). -/
structure HeightDepthBranchGraphPackage
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    (A : FlagFamily M) (s : ℝ) (p : M) where
  /-- Time-preserving adapted source chart using actual height and depth. -/
  chart : OpenPartialHomeomorph (ℝ × FlagSourcePlane) (ℝ × FlagSourcePlane)
  /-- Globally smooth spatial graph representative `(s, height, depth) ↦ (x, y)`. -/
  spatialGraph : (ℝ × ℝ) × ℝ → ℝ × ℝ
  /-- Base point lies in the adapted chart domain. -/
  center_mem : (s, chartAt FlagSourcePlane p p) ∈ chart.source
  /-- Adapted chart domain lies inside the original manifold chart target. -/
  source_subset : chart.source ⊆ (univ : Set ℝ) ×ˢ (chartAt FlagSourcePlane p).target
  /-- Smooth inverse of the adapted chart. -/
  smooth_inv : ContDiffOn ℝ ∞ chart.symm chart.target
  /-- Global `C^∞` smoothness of the spatial graph representative. -/
  smooth_graph : ContDiff ℝ ∞ spatialGraph
  /-- Local germ identity expressing the ambient embedding via `spatialGraph`. -/
  germ_embed : ∀ᶠ z in 𝓝 (chart (s, chartAt FlagSourcePlane p p)),
    (chart.symm z).1 = z.1 ∧
    A.embed z.1 ((chartAt FlagSourcePlane p).symm (chart.symm z).2) =
      (((spatialGraph ((z.1, z.2.1), z.2.2)).1,
        (spatialGraph ((z.1, z.2.1), z.2.2)).2, z.2.1), z.2.2)

/-- Every height-regular projection branch admits a `HeightDepthBranchGraphPackage`. -/
theorem HeightDepthBranchGraphPackage.exists_of_regularHeightBranch
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) {s : ℝ} {p : M}
    (hBranch : A.IsBranch s p) (hHeight : ¬ A.IsHeightCritical s p) :
    Nonempty (HeightDepthBranchGraphPackage A s p) := by
  obtain ⟨C, f, hmem, hsub, hinv, hf, hgerm⟩ :=
    A.exists_heightDepthBranchGraph hBranch hHeight
  exact ⟨⟨C, f, hmem, hsub, hinv, hf, hgerm⟩⟩

/-- At the base point of a `HeightDepthBranchGraphPackage`, the spatial graph
recovers the actual planar projection coordinates `(x, y)` of `A.embed s p`. -/
theorem HeightDepthBranchGraphPackage.spatialGraph_at_center
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {A : FlagFamily M} {s : ℝ} {p : M}
    (P : HeightDepthBranchGraphPackage A s p) :
    let b := P.chart (s, chartAt FlagSourcePlane p p)
    A.embed s p =
      (((P.spatialGraph ((b.1, b.2.1), b.2.2)).1,
        (P.spatialGraph ((b.1, b.2.1), b.2.2)).2, b.2.1), b.2.2) := by
  dsimp only
  have hself := P.germ_embed.self_of_nhds
  have hleft := P.chart.left_inv P.center_mem
  have h1 : (P.chart (s, chartAt FlagSourcePlane p p)).1 = s := by
    have hfst := congrArg Prod.fst hleft
    exact hself.1.symm.trans hfst
  have h2 : (P.chart.symm (P.chart (s, chartAt FlagSourcePlane p p))).2 =
      chartAt FlagSourcePlane p p := congrArg Prod.snd hleft
  have h3 := hself.2
  rw [h2, (chartAt FlagSourcePlane p).left_inv (mem_chart_source _ _)] at h3
  simpa only [h1] using h3

/-- Cross-leaf collision theorem: any colliding limit point in the closure of
`A.multiple k` must be a projection branch and therefore automatically carries
an `AdaptedBranchSourcePackage` (unifying `FlagGeneric` and `FlagAdaptedSource`). -/
theorem collision_implies_adaptedBranchSource
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) {k : ℕ} {q : ℝ × (Fin k → M)}
    (hq : q ∈ closure (A.multiple k)) {i j : Fin k} (hij : i ≠ j)
    (hcol : q.2 i = q.2 j) :
    A.IsBranch q.1 (q.2 i) ∧ Nonempty (AdaptedBranchSourcePackage A q.1 (q.2 i)) := by
  have hb : A.IsBranch q.1 (q.2 i) :=
    A.isBranch_of_mem_closure_multiple_of_collision hq hij hcol
  exact ⟨hb, AdaptedBranchSourcePackage.exists_of_branch A hb⟩

/-! #### 1.4 Diagonal excision & `ReducedBranchFlag` isolation (`FlagDiagonalFiniteness`) -/

/-- Shifting `ReducedBranchFlag.time` and `ReducedBranchFlag.height` by constants
preserves smoothness and all differential invariants. -/
def shiftReducedBranchFlag (b : ReducedBranchFlag) (t₀ h₀ : ℝ) : ReducedBranchFlag where
  time z := b.time z + t₀
  height z := b.height z + h₀
  smooth_time := b.smooth_time.add contDiffAt_const
  smooth_height := b.smooth_height.add contDiffAt_const

/-- Constant shifts leave `fderiv ℝ b.time` unchanged everywhere. -/
theorem fderiv_shiftReducedBranchFlag_time (b : ReducedBranchFlag) (t₀ h₀ : ℝ)
    (z : FlagSourcePlane) :
    fderiv ℝ (shiftReducedBranchFlag b t₀ h₀).time z = fderiv ℝ b.time z := by
  change fderiv ℝ (fun w => b.time w + t₀) z = fderiv ℝ b.time z
  exact fderiv_add_const t₀

/-- Constant shifts leave `fderiv ℝ b.height` unchanged everywhere. -/
theorem fderiv_shiftReducedBranchFlag_height (b : ReducedBranchFlag) (t₀ h₀ : ℝ)
    (z : FlagSourcePlane) :
    fderiv ℝ (shiftReducedBranchFlag b t₀ h₀).height z = fderiv ℝ b.height z := by
  change fderiv ℝ (fun w => b.height w + h₀) z = fderiv ℝ b.height z
  exact fderiv_add_const h₀

/-- Constant shifts preserve the reduced Jacobian identically. -/
theorem jacobian_shiftReducedBranchFlag (b : ReducedBranchFlag) (t₀ h₀ : ℝ)
    (z : FlagSourcePlane) :
    (shiftReducedBranchFlag b t₀ h₀).jacobian z = b.jacobian z := by
  simp only [ReducedBranchFlag.jacobian, fderiv_shiftReducedBranchFlag_time,
    fderiv_shiftReducedBranchFlag_height]

/-- Constant shifts preserve `timeLeafDirection` identically. -/
theorem timeLeafDirection_shiftReducedBranchFlag (b : ReducedBranchFlag) (t₀ h₀ : ℝ)
    (z : FlagSourcePlane) :
    (shiftReducedBranchFlag b t₀ h₀).timeLeafDirection z = b.timeLeafDirection z := by
  simp only [ReducedBranchFlag.timeLeafDirection, fderiv_shiftReducedBranchFlag_time]

/-- Constant shifts preserve `IsHorizontal`, `IsBranchFold`, and `diagonalExceptions`. -/
theorem shiftReducedBranchFlag_invariants (b : ReducedBranchFlag) (t₀ h₀ : ℝ) :
    ((shiftReducedBranchFlag b t₀ h₀).IsHorizontal ↔ b.IsHorizontal) ∧
    ((shiftReducedBranchFlag b t₀ h₀).IsBranchFold ↔ b.IsBranchFold) ∧
    (shiftReducedBranchFlag b t₀ h₀).diagonalExceptions = b.diagonalExceptions := by
  have hj : (shiftReducedBranchFlag b t₀ h₀).jacobian = b.jacobian :=
    funext (jacobian_shiftReducedBranchFlag b t₀ h₀)
  have ht : ∀ z, fderiv ℝ (shiftReducedBranchFlag b t₀ h₀).time z = fderiv ℝ b.time z :=
    fderiv_shiftReducedBranchFlag_time b t₀ h₀
  refine ⟨?_, ?_, ?_⟩
  · simp only [ReducedBranchFlag.IsHorizontal, hj, ht]
  · simp only [ReducedBranchFlag.IsBranchFold, hj, ht]
  · ext z
    simp only [ReducedBranchFlag.diagonalExceptions, mem_ofPred_eq, hj, ht,
      timeLeafDirection_shiftReducedBranchFlag]

/-- The time-leaf tangent vector `b.timeLeafDirection z` is always annihilated
by the time differential `fderiv ℝ b.time z`. -/
theorem fderiv_time_timeLeafDirection (b : ReducedBranchFlag) (z : FlagSourcePlane) :
    fderiv ℝ b.time z (b.timeLeafDirection z) = 0 := by
  have hdecomp : b.timeLeafDirection z =
      (-(fderiv ℝ b.time z (0, 1))) • ((1, 0) : FlagSourcePlane) +
      (fderiv ℝ b.time z (1, 0)) • ((0, 1) : FlagSourcePlane) := by
    ext <;> simp [ReducedBranchFlag.timeLeafDirection]
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Evaluating `fderiv ℝ b.height z` along `b.timeLeafDirection z` recovers the
reduced Jacobian `b.jacobian z` (showing that `b.jacobian z = 0` is precisely
tangency of the fixed-time leaf to a level set of reduced height). -/
theorem fderiv_height_timeLeafDirection (b : ReducedBranchFlag) (z : FlagSourcePlane) :
    fderiv ℝ b.height z (b.timeLeafDirection z) = b.jacobian z := by
  have hdecomp : b.timeLeafDirection z =
      (-(fderiv ℝ b.time z (0, 1))) • ((1, 0) : FlagSourcePlane) +
      (fderiv ℝ b.time z (1, 0)) • ((0, 1) : FlagSourcePlane) := by
    ext <;> simp [ReducedBranchFlag.timeLeafDirection]
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ReducedBranchFlag.jacobian]
  ring

/-- The three nondegenerate reduced-branch regimes B0 (regular), B1 (branch
fold), and B2 (horizontal branch) are pairwise mutually exclusive. -/
theorem reducedBranch_regimes_disjoint (b : ReducedBranchFlag) :
    ¬ ((fderiv ℝ b.time 0 (1, 0) ≠ 0 ∧ b.jacobian 0 ≠ 0) ∧ b.IsBranchFold) ∧
    ¬ ((fderiv ℝ b.time 0 (1, 0) ≠ 0 ∧ b.jacobian 0 ≠ 0) ∧ b.IsHorizontal) ∧
    ¬ (b.IsBranchFold ∧ b.IsHorizontal) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨ht, _⟩, hfold⟩
    exact ht hfold.1
  · rintro ⟨⟨_, hj⟩, hhor⟩
    exact hj hhor.2.1
  · rintro ⟨hfold, hhor⟩
    exact hhor.1 hfold.1

/-- Bundled local exception-excision certificate for a `ReducedBranchFlag` in
any of the B0/B1/B2 regimes (S8 §5.1). -/
structure BranchExceptionExcisionPackage (b : ReducedBranchFlag) : Prop where
  /-- Smoothness of the reduced Jacobian germ at the origin. -/
  smooth_jac : ContDiffAt ℝ ∞ b.jacobian 0
  /-- Every nearby exception in `b.diagonalExceptions` must be the origin. -/
  eventually_eq_origin : ∀ᶠ z in 𝓝 0, z ∈ b.diagonalExceptions → z = 0
  /-- Local subsingleton neighborhood witnessing the diagonal-excision input. -/
  local_subsingleton : ∃ U ∈ 𝓝 0, (b.diagonalExceptions ∩ U).Subsingleton

/-- Any `ReducedBranchFlag` satisfying the B0/B1/B2 trichotomy admits a
`BranchExceptionExcisionPackage`. -/
theorem BranchExceptionExcisionPackage.of_nondegenerate (b : ReducedBranchFlag)
    (h : (fderiv ℝ b.time 0 (1, 0) ≠ 0 ∧ b.jacobian 0 ≠ 0) ∨
      b.IsBranchFold ∨ b.IsHorizontal) :
    BranchExceptionExcisionPackage b where
  smooth_jac := b.smooth_jacobian
  eventually_eq_origin :=
    h.elim
      (fun hr => (b.eventually_notMem_diagonalExceptions_of_regular hr.1 hr.2).mono
        fun _ hn hm => (hn hm).elim)
      (fun he => he.elim b.eventually_diagonalExceptions_eq_origin_of_fold
        b.eventually_diagonalExceptions_eq_origin_of_horizontal)
  local_subsingleton := b.exists_nhds_subsingleton_diagonalExceptions h

/-- Under `FlagGeneric A`, every branch chart `(s, p)` on `[0, 1] × A.core`
automatically carries a `BranchExceptionExcisionPackage` on its reduced flag. -/
theorem FlagGeneric.branchExceptionExcision
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {A : FlagFamily M} (hA : FlagGeneric A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {p : M} (hp : p ∈ A.core) (b : FlagBranchChart A s p) :
    BranchExceptionExcisionPackage b.reduced :=
  BranchExceptionExcisionPackage.of_nondegenerate b.reduced
    (hA.branch_nondegenerate s hs p hp b)

/-- Compact excision suite: stability of diagonal-excision finiteness under
subsets, closed-core restriction, and finite unions (S8 Theorem 5.1). -/
theorem finite_of_diagonal_excision_subset
    {X : Type*} [TopologicalSpace X] {K D C E E' : Set X}
    (hK : IsCompact K) (hEK : E ⊆ K) (hE'E : E' ⊆ E)
    (hD : IsClosed D) (hC : IsClosed C) (hclosed : E \ D = C ∩ (K \ D))
    (hdiagonal : ∀ x ∈ K ∩ D, ∃ U ∈ 𝓝 x, (E ∩ U).Finite)
    (hisolated : ∀ x ∈ E \ D, ∃ U ∈ 𝓝 x, (E ∩ U).Subsingleton) :
    E'.Finite :=
  (finite_of_diagonal_excision hK hEK hD hC hclosed hdiagonal hisolated).subset hE'E

/-- Compact local-finiteness upgrade: if `E ⊆ K` with `K` compact and every
point of `K` has a neighborhood in which `E` is subsingleton, then `E` is finite. -/
theorem finite_of_locally_subsingleton_on_compact
    {X : Type*} [TopologicalSpace X] {K E : Set X}
    (hK : IsCompact K) (hEK : E ⊆ K)
    (h : ∀ x ∈ K, ∃ U ∈ 𝓝 x, (E ∩ U).Subsingleton) :
    E.Finite :=
  finite_of_locally_finite_on_compact hK hEK fun x hx =>
    let ⟨U, hU, hsub⟩ := h x hx
    ⟨U, hU, hsub.finite⟩

end GenericAdaptedExcision

/-! ### Section 2: Squared Separation, Implicit Signed Branch Charts, Branch Reduction & MM8 -/

section SquaredSeparationImplicitReductionMixed

/-! #### 2.1 Squared half-separation descent, Seeley extension & shear slopes -/

section SquaredSeparation

universe u

variable {P W : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] in
/-- Evaluating `squareSeparation g` on the diagonal `ξ = 0` recovers `g (p, 0)`. -/
@[simp] theorem squareSeparation_zero_snd (g : P × ℝ → W) (p : P) :
    squareSeparation g (p, 0) = g (p, 0) := by
  simp [squareSeparation]

omit [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedSpace ℝ W] [CompleteSpace W] in
/-- `squareSeparation` is additive in the signed function `g`. -/
theorem squareSeparation_add (g₁ g₂ : P × ℝ → W) (z : P × ℝ) :
    squareSeparation (fun q => g₁ q + g₂ q) z =
      squareSeparation g₁ z + squareSeparation g₂ z := rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] in
/-- `squareSeparation` commutes with scalar multiplication. -/
theorem squareSeparation_smul {α : Type*} [SMul α W] (c : α) (g : P × ℝ → W) (z : P × ℝ) :
    squareSeparation (fun q => c • g q) z = c • squareSeparation g z := rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] in
/-- `squareSeparation` of a constant function is the same constant. -/
@[simp] theorem squareSeparation_const (c : W) (z : P × ℝ) :
    squareSeparation (fun _ : P × ℝ => c) z = c := rfl

/-- Along pure parameter directions `(v, 0)` on the diagonal `ξ = 0`,
`squareSeparationDifferential g (p, 0)` agrees with `fderiv ℝ g (p, 0)`. -/
theorem squareSeparationDifferential_apply_tangent (g : P × ℝ → W) (p v : P) :
    squareSeparationDifferential g (p, 0) (v, 0) = fderiv ℝ g (p, 0) (v, 0) := by
  rw [squareSeparationDifferential_apply_zero]
  simp

/-- Along the inward normal direction `(0, 1)` on the diagonal `ξ = 0`,
`squareSeparationDifferential g (p, 0)` is one-half the second normal derivative
of `g` at `(p, 0)`. -/
theorem squareSeparationDifferential_apply_normal (g : P × ℝ → W) (p : P) :
    squareSeparationDifferential g (p, 0) (0, 1) =
      (1 / 2 : ℝ) • fderiv ℝ (fun z => fderiv ℝ g z (0, 1)) (p, 0) (0, 1) := by
  rw [squareSeparationDifferential_apply_zero, Prod.mk_zero_zero, map_zero, zero_add]

/-- Any smooth extension `F` of `squareSeparation g` across the half-space
boundary has its full diagonal differential uniquely determined by the
tangential first derivative and half the normal second derivative of `g`. -/
theorem fderiv_squareSeparation_extension_diagonal {g F : P × ℝ → W}
    (hg : ContDiff ℝ ∞ g) (hEven : ∀ p u, g (p, -u) = g (p, u))
    (p v : P) (r : ℝ) (hF : DifferentiableAt ℝ F (p, 0))
    (hEq : EqOn F (squareSeparation g) (univ ×ˢ Ici 0)) :
    fderiv ℝ F (p, 0) (v, r) =
      fderiv ℝ g (p, 0) (v, 0) +
        (r / 2) • fderiv ℝ (fun z => fderiv ℝ g z (0, 1)) (p, 0) (0, 1) := by
  have hfd := fderiv_squareSeparation_extension hg hEven (z := (p, 0)) le_rfl hF hEq
  rw [hfd, squareSeparation_zero_snd, squareSeparationDifferential_apply_zero]

/-- Bundled smooth squared-separation extension for a globally smooth even map
`g : P × ℝ → W`, combining half-space `C^∞` regularity, Seeley extension,
pullback recovery, and exact diagonal differential determination (S8 §§3, 5). -/
structure SquaredSeparationExtensionPackage (g : P × ℝ → W) where
  /-- Global `C^∞` Seeley extension across the squared-separation boundary. -/
  extension : P × ℝ → W
  /-- Global smoothness of the extension. -/
  smooth_extension : ContDiff ℝ ∞ extension
  /-- Agreement with `squareSeparation g` on the closed physical half-space. -/
  eqOn_halfSpace : EqOn extension (squareSeparation g) (univ ×ˢ Ici 0)
  /-- Pullback by `(p, u) ↦ (p, u ^ 2)` recovers `g (p, u)` everywhere. -/
  pullback_eq : ∀ p u, extension (p, u ^ 2) = g (p, u)
  /-- Exact differential of `extension` on the closed physical half-space. -/
  fderiv_halfSpace : ∀ z : P × ℝ, 0 ≤ z.2 →
    fderiv ℝ extension z = squareSeparation (squareSeparationDifferential g) z
  /-- Exact diagonal differential in tangential and inward normal directions. -/
  fderiv_diagonal : ∀ (p v : P) (r : ℝ),
    fderiv ℝ extension (p, 0) (v, r) =
      fderiv ℝ g (p, 0) (v, 0) +
        (r / 2) • fderiv ℝ (fun z => fderiv ℝ g z (0, 1)) (p, 0) (0, 1)

/-- Every globally smooth even function `g : P × ℝ → W` canonically admits a
`SquaredSeparationExtensionPackage`. -/
theorem SquaredSeparationExtensionPackage.exists_of_even {g : P × ℝ → W}
    (hg : ContDiff ℝ ∞ g) (hEven : ∀ p u, g (p, -u) = g (p, u)) :
    Nonempty (SquaredSeparationExtensionPackage g) := by
  have hHalf : ContDiffOn ℝ ∞ (squareSeparation g) (univ ×ˢ Ici 0) :=
    contDiffOn_squareSeparation hg hEven
  obtain ⟨F, hF, hEq⟩ := exists_contDiff_eqOn_nonnegativeSeparation hHalf
  refine ⟨⟨F, hF, hEq, ?_, ?_, ?_⟩⟩
  · intro p u
    exact (hEq (x := (p, u ^ 2)) ⟨mem_univ _, sq_nonneg u⟩).trans
      (squareSeparation_sq hEven p u)
  · intro z hz
    exact fderiv_squareSeparation_extension hg hEven hz (hF.differentiable (by simp) z) hEq
  · intro p v r
    exact fderiv_squareSeparation_extension_diagonal hg hEven p v r
      (hF.differentiable (by simp) (p, 0)) hEq

/-- Bundled local smooth squared-separation descent for an even smooth germ on
an open neighborhood of `(p, 0)` (S8 §§3, 5). -/
structure EvenGermDescentPackage (g : P × ℝ → W) (p : P) where
  /-- Half-space `C^∞` representative agreeing after pullback near `(p, 0)`. -/
  halfSpaceMap : P × ℝ → W
  /-- Global `C^∞` extension agreeing after pullback near `(p, 0)`. -/
  smoothExtension : P × ℝ → W
  /-- Half-space smoothness on `univ ×ˢ Ici 0`. -/
  contDiffOn_halfSpace : ContDiffOn ℝ ∞ halfSpaceMap (univ ×ˢ Ici 0)
  /-- Global `C^∞` smoothness of `smoothExtension`. -/
  contDiff_extension : ContDiff ℝ ∞ smoothExtension
  /-- Pullback agreement of `halfSpaceMap` on a neighborhood of `(p, 0)`. -/
  germ_halfSpace : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), halfSpaceMap (z.1, z.2 ^ 2) = g z
  /-- Pullback agreement of `smoothExtension` on a neighborhood of `(p, 0)`. -/
  germ_extension : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), smoothExtension (z.1, z.2 ^ 2) = g z

/-- Every smooth locally even germ at `(p, 0)` in finite-dimensional parameter
space admits an `EvenGermDescentPackage`. -/
theorem EvenGermDescentPackage.exists_of_even_germ [FiniteDimensional ℝ P]
    {g : P × ℝ → W} {p : P} {U : Set (P × ℝ)}
    (hU : IsOpen U) (hp : (p, 0) ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hEven : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), g (z.1, -z.2) = g z) :
    Nonempty (EvenGermDescentPackage g p) := by
  obtain ⟨h, hh, hhg⟩ := exists_squareSeparation_of_even_germ hU hp hg hEven
  obtain ⟨H, hH, hHh⟩ := exists_contDiff_eqOn_nonnegativeSeparation hh
  exact ⟨⟨h, H, hh, hH, hhg,
    hhg.mono fun z hz => (hHh ⟨mem_univ _, sq_nonneg _⟩).trans hz⟩⟩

omit [CompleteSpace W] in
/-- Arbitrarily small rank-one separate-sheet shear perturbations make the
inward time slope of the partial-diagonal MM8 equation nonzero (S8 l.158). -/
theorem exists_small_shear_nonzero_slope (A : (ℝ × P) ≃L[ℝ] W)
    (inward : W) (read : P →L[ℝ] ℝ) (hread : read (A.symm (-inward)).2 = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, |ε| < δ ∧
      let perturbed := (ε • read).shearEquiv.trans A
      (∀ z, perturbed z = A z + (ε * read z.2) • A (1, 0)) ∧
      (perturbed.symm (-inward)).1 ≠ 0 := by
  by_cases h0 : (A.symm (-inward)).1 ≠ 0
  · refine ⟨0, by simpa using hδ, ?_⟩
    obtain ⟨hform, hslope⟩ := mixedSeparateSheet_shear_slope A inward read 0 hread
    exact ⟨hform, by simpa [hslope] using h0⟩
  · push Not at h0
    refine ⟨δ / 2, ?_, ?_⟩
    · rw [abs_of_pos (half_pos hδ)]
      linarith
    · obtain ⟨hform, hslope⟩ := mixedSeparateSheet_shear_slope A inward read (δ / 2) hread
      refine ⟨hform, ?_⟩
      rw [hslope, h0, zero_sub]
      linarith

end SquaredSeparation

/-! #### 2.2 Implicit signed branch charts & divided-difference resolution (`FlagImplicitBranch`) -/

section ImplicitBranchResolution

open ProjectionDividedDifference

section RegularBranchCoords

variable {B W : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Applying `L` after `regularBranchCoordinates L hL` recovers the transverse
coordinate `z.2`. -/
@[simp] theorem regularBranchCoordinates_comp_apply (L : B →L[ℝ] W) (hL : Surjective L)
    (z : L.ker × W) :
    L (regularBranchCoordinates L hL z) = z.2 := by
  rw [regularBranchCoordinates_apply, map_add, show L (z.1 : B) = 0 from z.1.property,
    zero_add, projectionLift_rightInverse L hL z.2]

/-- The inverse of `regularBranchCoordinates L hL` reads `L b` in its second
component. -/
@[simp] theorem regularBranchCoordinates_symm_snd (L : B →L[ℝ] W) (hL : Surjective L) (b : B) :
    ((regularBranchCoordinates L hL).symm b).2 = L b := by
  have h := regularBranchCoordinates_comp_apply L hL ((regularBranchCoordinates L hL).symm b)
  simpa using h.symm

end RegularBranchCoords

section SignedZeroChartLemmas

variable {B W : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `SignedZeroChart.resolve` is globally injective (from its continuous left
inverse `coordinates`). -/
theorem signedZeroChart_resolve_injective {G : B × ℝ → W} {a : B} {L : B →L[ℝ] W}
    (c : SignedZeroChart G a L) : Injective c.resolve :=
  c.coordinates_resolve.injective

/-- `SignedZeroChart.resolve` preserves the signed half-separation coordinate
identically, characterizing the diagonal boundary as `v.2 = 0`. -/
@[simp] theorem signedZeroChart_resolve_snd {G : B × ℝ → W} {a : B} {L : B →L[ℝ] W}
    (c : SignedZeroChart G a L) (v : L.ker × ℝ) :
    (c.resolve v).2 = v.2 := rfl

/-- The midpoint coordinate of `SignedZeroChart.resolve` is locally even in the
signed half-separation variable `v.2`. -/
theorem signedZeroChart_eventually_resolve_fst_even {G : B × ℝ → W} {a : B} {L : B →L[ℝ] W}
    (c : SignedZeroChart G a L) :
    ∀ᶠ v : L.ker × ℝ in 𝓝 0, (c.resolve (v.1, -v.2)).1 = (c.resolve v).1 :=
  c.even.mono fun v hv => by
    simp only [SignedZeroChart.resolve, hv]

/-- At a regular even zero `(a, 0)`, the center lies in the closure of the
off-diagonal zero locus `{q | G q = 0 ∧ q.2 ≠ 0}` (S8 §3.1(2)). -/
theorem signedZeroChart_center_mem_closure {G : B × ℝ → W} {a : B} {L : B →L[ℝ] W}
    (c : SignedZeroChart G a L) (hG : ContDiffAt ℝ ∞ G (a, 0)) (hzero : G (a, 0) = 0) :
    (a, 0) ∈ closure {q : B × ℝ | G q = 0 ∧ q.2 ≠ 0} :=
  (c.eventually_mem_closure_iff_zero hG).self_of_nhds.mpr hzero

end SignedZeroChartLemmas

/-- Bundled complete resolution of a normalized projection branch
`f : (ℝ × ℝ) × ℝ → ℝ × ℝ` at a regular singular base point `a`: unites
`SignedZeroChart`, local closure characterization, distinct-pair parametrization,
and persistent regularity of both `dividedDifference f` and
`centeredDifference f` (S8 §3.1(2)). -/
structure NormalizedBranchResolutionPackage
    (f : ((ℝ × ℝ) × ℝ) → ℝ × ℝ) (a : (ℝ × ℝ) × ℝ) where
  /-- Implicit signed zero chart for `dividedDifference f` at `(a, 0)`. -/
  chart : SignedZeroChart (dividedDifference f) a
    (fderiv ℝ (fun b => fderiv ℝ f b (0, 1)) a)
  /-- Center lies in the closure of the off-diagonal divided-difference zeros. -/
  center_mem_closure :
    (a, 0) ∈ closure {q : (((ℝ × ℝ) × ℝ) × ℝ) | dividedDifference f q = 0 ∧ q.2 ≠ 0}
  /-- Local equivalence between closure of distinct zeros and zero set. -/
  closure_iff_zero : ∀ᶠ z : (((ℝ × ℝ) × ℝ) × ℝ) in 𝓝 (a, 0),
    z ∈ closure {q | dividedDifference f q = 0 ∧ q.2 ≠ 0} ↔ dividedDifference f z = 0
  /-- Local parametrization of distinct projected coincidences of `normalizedProjection f`. -/
  distinct_coincidence_iff : ∀ᶠ z : (((ℝ × ℝ) × ℝ) × ℝ) in 𝓝 (a, 0), z.2 ≠ 0 →
    (normalizedProjection f z.1.1.1 (z.1.1.2, z.1.2 + z.2) =
      normalizedProjection f z.1.1.1 (z.1.1.2, z.1.2 - z.2) ↔
      chart.resolve (chart.coordinates z) = z)
  /-- Persistent surjectivity of `fderiv ℝ (dividedDifference f)` near `(a, 0)`. -/
  regular_dividedDifference : ∀ᶠ z : (((ℝ × ℝ) × ℝ) × ℝ) in 𝓝 (a, 0),
    Surjective (fderiv ℝ (dividedDifference f) z)
  /-- Persistent surjectivity of `fderiv ℝ (centeredDifference f)` on off-diagonal zeros. -/
  regular_centeredDifference : ∀ᶠ z : (((ℝ × ℝ) × ℝ) × ℝ) in 𝓝 (a, 0),
    z.2 ≠ 0 → centeredDifference f z = 0 → Surjective (fderiv ℝ (centeredDifference f) z)

/-- Every smooth normalized branch projection `f` with singular normal
derivative and surjective diagonal differential canonically admits a
`NormalizedBranchResolutionPackage`. -/
theorem NormalizedBranchResolutionPackage.exists_of_regular
    {f : ((ℝ × ℝ) × ℝ) → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) {a : (ℝ × ℝ) × ℝ}
    (hzero : fderiv ℝ f a (0, 1) = 0)
    (hreg : Surjective (fderiv ℝ (fun b => fderiv ℝ f b (0, 1)) a)) :
    Nonempty (NormalizedBranchResolutionPackage f a) := by
  obtain ⟨c⟩ := exists_normalizedBranchChart hf hzero hreg
  have hsm : ContDiffAt ℝ ∞ (dividedDifference f) (a, 0) :=
    (smooth_dividedDifference hf).contDiffAt
  have hdiv0 : dividedDifference f (a, 0) = 0 := by
    rw [show (a, (0 : ℝ)) = ((a.1, a.2), 0) from rfl, dividedDifference_diagonal]
    exact hzero
  exact ⟨⟨c, signedZeroChart_center_mem_closure c hsm hdiv0,
    c.eventually_mem_closure_iff_zero hsm,
    c.eventually_projection_eq_resolve hf,
    eventually_regular_dividedDifference hf hreg,
    eventually_regular_centeredDifference hf hreg⟩⟩

end ImplicitBranchResolution

/-! #### 2.3 Signed-to-reduced branch reduction & MM8 triple curves (`FlagBranchReduction`,
`FlagMixedBranch`) -/

section BranchReductionAndMixed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- The reduced time of a `FlagBranchChart A s p` evaluates to `s` at `0`. -/
@[simp] theorem flagBranchChart_reduced_time_zero {A : FlagFamily M} {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) : b.reduced.time 0 = s := by
  have ht : b.signed.time 0 = b.reduced.time 0 := by
    simpa [Prod.mk_zero_zero] using b.realizes.self_of_nhds.1
  rw [← ht]
  change (b.signed.chart 0).val.1 = s
  rw [b.signed.centered]

/-- The reduced height of a `FlagBranchChart A s p` evaluates to `A.height s p` at `0`. -/
@[simp] theorem flagBranchChart_reduced_height_zero {A : FlagFamily M} {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) : b.reduced.height 0 = A.height s p := by
  have hh : b.signed.height A 0 0 = b.reduced.height 0 := by
    simpa [Prod.mk_zero_zero] using b.realizes.self_of_nhds.2
  rw [← hh]
  change A.height (b.signed.chart 0).val.1 ((b.signed.chart 0).val.2 0) = A.height s p
  rw [b.signed.centered]

/-- On a neighborhood of `0`, the signed time of any `FlagBranchChart` is even
in the half-separation coordinate `z.2`. -/
theorem flagBranchChart_eventually_signed_time_even {A : FlagFamily M} {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) :
    ∀ᶠ z : FlagSourcePlane in 𝓝 0, b.signed.time (z.1, -z.2) = b.signed.time z := by
  have hflip : Tendsto (fun z : FlagSourcePlane => (z.1, -z.2)) (𝓝 0) (𝓝 0) := by
    simpa [Prod.mk_zero_zero] using
      (continuousAt_fst.prodMk continuousAt_snd.neg :
        ContinuousAt (fun z : FlagSourcePlane => (z.1, -z.2)) 0).tendsto
  filter_upwards [b.realizes, hflip.eventually b.realizes] with z hz hzf
  rw [hzf.1, hz.1, neg_sq]

/-- On a neighborhood of `0`, BOTH sheets of a `FlagBranchChart` share the same
reduced height `b.reduced.height (z.1, z.2 ^ 2)` (combining `FlagGeneric` with
`FlagBranchReduction.projection_eq_of_mem_closure_multiple`). -/
theorem flagBranchChart_eventually_both_sheets_height {A : FlagFamily M} {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) :
    ∀ᶠ z : FlagSourcePlane in 𝓝 0,
      b.signed.height A 0 z = b.reduced.height (z.1, z.2 ^ 2) ∧
      b.signed.height A 1 z = b.reduced.height (z.1, z.2 ^ 2) := by
  filter_upwards [b.realizes] with z hz
  refine ⟨hz.2, ?_⟩
  have hproj := A.projection_eq_of_mem_closure_multiple (b.signed.chart z).property
  have hh : b.signed.height A 1 z = b.signed.height A 0 z :=
    congrArg (fun w : FlagProjectionSpace => w.2.2) hproj.symm
  exact hh.trans hz.2

/-- Bundled output of signed-to-reduced branch reduction: pairs the constructed
`FlagBranchChart` with the joint global `C^∞` extension `F` of time and common
projection across the squared-separation boundary (S8 l.125–136, 158). -/
structure SignedBranchReductionPackage
    {A : FlagFamily M} {s : ℝ} {p : M}
    {hDiag : (s, fun _ : Fin 2 => p) ∈ closure (A.multiple 2)}
    (c : FlagStratumChart (closure (A.multiple 2)) ⟨(s, fun _ => p), hDiag⟩ FlagSourcePlane) where
  /-- Constructed branch chart whose signed stratum chart is `c`. -/
  branchChart : FlagBranchChart A s p
  /-- Exact identity of the signed chart. -/
  signed_eq : branchChart.signed = c
  /-- Joint global `C^∞` extension of `(time, common projection)`. -/
  jointExtension : FlagSourcePlane → ℝ × FlagProjectionSpace
  /-- Global `C^∞` smoothness of `jointExtension`. -/
  smooth_joint : ContDiff ℝ ∞ jointExtension
  /-- Reduced time equals the first coordinate of `jointExtension`. -/
  time_eq : branchChart.reduced.time = fun z => (jointExtension z).1
  /-- Reduced height equals the movie-height coordinate of `jointExtension`. -/
  height_eq : branchChart.reduced.height = fun z => (jointExtension z).2.2.2
  /-- Pullback of the projection component recovers `A.projection` near `0`. -/
  projection_pullback : ∀ᶠ z : FlagSourcePlane in 𝓝 0,
    (jointExtension (z.1, z.2 ^ 2)).2 = A.projection (c.time z) ((c.chart z).val.2 0)

/-- Construct a `SignedBranchReductionPackage` from any smooth signed branch
chart satisfying the boundary and sheet-involution germ identities. -/
theorem SignedBranchReductionPackage.exists_of_signed
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {s : ℝ} {p : M}
    {hDiag : (s, fun _ : Fin 2 => p) ∈ closure (A.multiple 2)}
    (c : FlagStratumChart (closure (A.multiple 2)) ⟨(s, fun _ => p), hDiag⟩ FlagSourcePlane)
    {U : Set FlagSourcePlane} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hSmooth : ContDiffOn ℝ ∞ (fun z : FlagSourcePlane =>
      (c.time z, chartAt FlagSourcePlane p ((c.chart z).val.2 0))) U)
    (hBoundary : ∀ᶠ z : FlagSourcePlane in 𝓝 0,
      ((c.chart z).val.2 0 = (c.chart z).val.2 1 ↔ z.2 = 0))
    (hTime : ∀ᶠ z : FlagSourcePlane in 𝓝 0, c.time (z.1, -z.2) = c.time z)
    (hSwap : ∀ᶠ z : FlagSourcePlane in 𝓝 0,
      ∀ i j : Fin 2, i ≠ j → (c.chart (z.1, -z.2)).val.2 i = (c.chart z).val.2 j) :
    Nonempty (SignedBranchReductionPackage c) := by
  obtain ⟨b, hb, F, hF, ht, hh, hproj⟩ :=
    exists_flagBranchChart_of_signed c hU h0 hSmooth hBoundary hTime hSwap
  exact ⟨⟨b, hb, F, hF, ht, hh, hproj⟩⟩

/-- Cross-leaf synthesis: if a `SignedBranchReductionPackage` produces a branch
chart in `FlagGeneric A` on `[0, 1] × A.core`, then its reduced flag
automatically satisfies the B0/B1/B2 `BranchExceptionExcisionPackage`. -/
theorem SignedBranchReductionPackage.excision_of_flagGeneric
    {A : FlagFamily M} (hA : FlagGeneric A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {p : M} (hp : p ∈ A.core)
    {hDiag : (s, fun _ : Fin 2 => p) ∈ closure (A.multiple 2)}
    {c : FlagStratumChart (closure (A.multiple 2)) ⟨(s, fun _ => p), hDiag⟩ FlagSourcePlane}
    (R : SignedBranchReductionPackage c) :
    BranchExceptionExcisionPackage R.branchChart.reduced :=
  FlagGeneric.branchExceptionExcision hA hs hp R.branchChart

/-- At `u = 0`, `FlagBranchChart.signedTripleSources` evaluates to `![p, p, q]`
whenever `g 0 = 0`. -/
theorem signedTripleSources_zero {A : FlagFamily M} {s : ℝ} {p q : M}
    (b : FlagBranchChart A s p) {g : ℝ → ℝ × FlagSourcePlane} (hg0 : g 0 = 0) :
    b.signedTripleSources q g 0 = ![p, p, q] := by
  ext i
  fin_cases i
  · change (b.signed.chart ((g (0 ^ 2)).1, 0)).val.2 0 = p
    simp [hg0, Prod.mk_zero_zero, b.signed.centered]
  · change (b.signed.chart ((g (0 ^ 2)).1, 0)).val.2 1 = p
    simp [hg0, Prod.mk_zero_zero, b.signed.centered]
  · change (chartAt FlagSourcePlane q).symm (chartAt FlagSourcePlane q q + (g (0 ^ 2)).2) = q
    simp [hg0, (chartAt FlagSourcePlane q).left_inv (mem_chart_source _ _)]

/-- Bundled MM8 partial-diagonal triple curve package at a branch-through-sheet
coincidence `(s, p, q)`: packages the smooth implicit curve `g`, nonzero
reduced-time derivative, actual membership in `A.multiple 3` for small `u ≠ 0`,
continuity to `(s, ![p, p, q])`, and closure membership
`(s, ![p, p, q]) ∈ closure (A.multiple 3)` (Paper F l.599–601; S8 l.158). -/
structure MM8TripleCurvePackage {A : FlagFamily M} {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) (q : M) where
  /-- Smooth implicit curve over squared separation `ξ`. -/
  curve : ℝ → ℝ × FlagSourcePlane
  /-- Base value `curve 0 = 0`. -/
  curve_zero : curve 0 = 0
  /-- `C^∞` smoothness of `curve` at `0`. -/
  smooth_curve : ContDiffAt ℝ ∞ curve 0
  /-- Nonvanishing derivative of reduced time along the MM8 triple curve. -/
  time_deriv_ne_zero : deriv (fun ξ => b.reduced.time ((curve ξ).1, ξ)) 0 ≠ 0
  /-- For all small nonzero `u`, the signed triple enters `A.multiple 3`. -/
  eventually_mem_multiple : ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 →
    (b.reduced.time ((curve (u ^ 2)).1, u ^ 2), b.signedTripleSources q curve u) ∈ A.multiple 3
  /-- The triple track converges to `(s, ![p, p, q])` as `u → 0`. -/
  tendsto_center : Tendsto
    (fun u => (b.reduced.time ((curve (u ^ 2)).1, u ^ 2), b.signedTripleSources q curve u))
    (𝓝 0) (𝓝 (s, ![p, p, q]))
  /-- Therefore `(s, ![p, p, q])` lies in the closure of the distinct triple locus. -/
  center_mem_closure_multiple3 : (s, ![p, p, q]) ∈ closure (A.multiple 3)

/-- Every transverse branch-through-sheet incidence `b.IsTransverseSheet q` with
`p ≠ q` and equal projections admits a full `MM8TripleCurvePackage`. -/
theorem MM8TripleCurvePackage.exists_of_transverse
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {s : ℝ} {p q : M} {b : FlagBranchChart A s p}
    (htrans : b.IsTransverseSheet q) (hpq : p ≠ q)
    (hProj : A.projection s p = A.projection s q) :
    Nonempty (MM8TripleCurvePackage b q) := by
  obtain ⟨g, hg0, hgs, hdt, hmult⟩ := htrans.exists_actualTriple hpq hProj
  have hpow : ContinuousAt (fun u : ℝ => u ^ 2) 0 := continuousAt_id.pow 2
  have hgcont : ContinuousAt (fun u : ℝ => g (u ^ 2)) 0 :=
    hgs.continuousAt.comp_of_eq hpow (by simp)
  have htimeCont : ContinuousAt (fun u : ℝ => b.reduced.time ((g (u ^ 2)).1, u ^ 2)) 0 := by
    have hpair : ContinuousAt (fun u : ℝ => ((g (u ^ 2)).1, u ^ 2)) 0 :=
      hgcont.fst.prodMk hpow
    exact b.reduced.smooth_time.continuousAt.comp_of_eq hpair (by simp [hg0, Prod.mk_zero_zero])
  have htime0 : b.reduced.time ((g (0 ^ 2)).1, (0 : ℝ) ^ 2) = s := by
    simp [hg0, Prod.mk_zero_zero]
  have hsrcCont : ContinuousAt (b.signedTripleSources q g) 0 := by
    refine continuousAt_pi.mpr fun i => ?_
    have hzcont : ContinuousAt (fun u : ℝ => ((g (u ^ 2)).1, u)) 0 :=
      hgcont.fst.prodMk continuousAt_id
    fin_cases i
    · have hRead : ContinuousAt (fun w : FlagSourcePlane => (b.signed.chart w).val.2 0) 0 :=
        ((continuous_apply 0).comp (continuous_snd.comp continuous_subtypeVal)).continuousAt.comp
          (b.signed.chart.continuousOn.continuousAt
            (b.signed.chart.open_source.mem_nhds b.signed.zero_mem))
      exact hRead.comp_of_eq hzcont (by simp [hg0, Prod.mk_zero_zero])
    · have hRead : ContinuousAt (fun w : FlagSourcePlane => (b.signed.chart w).val.2 1) 0 :=
        ((continuous_apply 1).comp (continuous_snd.comp continuous_subtypeVal)).continuousAt.comp
          (b.signed.chart.continuousOn.continuousAt
            (b.signed.chart.open_source.mem_nhds b.signed.zero_mem))
      exact hRead.comp_of_eq hzcont (by simp [hg0, Prod.mk_zero_zero])
    · let source := chartAt FlagSourcePlane q
      have hSrc := source.symm.continuousOn.continuousAt
        (source.open_target.mem_nhds (source.map_source (mem_chart_source _ _)))
      exact hSrc.comp_of_eq (continuousAt_const.add hgcont.snd) (by simp [hg0, source])
  have htend : Tendsto
      (fun u => (b.reduced.time ((g (u ^ 2)).1, u ^ 2), b.signedTripleSources q g u))
      (𝓝 0) (𝓝 (s, ![p, p, q])) := by
    have hprod := htimeCont.prodMk hsrcCont
    simpa only [htime0, signedTripleSources_zero b hg0] using hprod.tendsto
  have hfreq : ∃ᶠ u : ℝ in 𝓝 0, u ≠ 0 :=
    mem_closure_iff_frequently.mp (dense_compl_singleton (0 : ℝ) 0)
  have hmemFreq : ∃ᶠ u : ℝ in 𝓝 0,
      (b.reduced.time ((g (u ^ 2)).1, u ^ 2), b.signedTripleSources q g u) ∈ A.multiple 3 :=
    (hfreq.and_eventually hmult).mono fun _ ⟨hu, hm⟩ => hm hu
  have hclos : (s, ![p, p, q]) ∈ closure (A.multiple 3) :=
    ((frequently_map.mpr hmemFreq).filter_mono htend).mem_closure
  exact ⟨⟨g, hg0, hgs, hdt, hmult, htend, hclos⟩⟩

/-- Combined MM8 synthesis given `FlagGeneric A`: at any branch-through-sheet coincidence
`(s, p, q)` on `[0, 1] × A.core`, extracts `HeightDepthBranchGraphPackage`, `FlagBranchChart`,
`BranchExceptionExcisionPackage`, and `MM8TripleCurvePackage` (combining `FlagGeneric`,
`FlagAdaptedSource`, `FlagDiagonalFiniteness`, `FlagBranchReduction`, and
`FlagMixedBranch`). -/
theorem FlagGeneric.exists_mm8_complete_package
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (hA : FlagGeneric A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {p q : M} (hp : p ∈ A.core) (hq : q ∈ A.core) (hpq : p ≠ q)
    (hb : A.IsBranch s p) (hqb : ¬ A.IsBranch s q)
    (hProj : A.projection s p = A.projection s q) :
    Nonempty (HeightDepthBranchGraphPackage A s p) ∧
    ∃ b : FlagBranchChart A s p,
      BranchExceptionExcisionPackage b.reduced ∧
      Nonempty (MM8TripleCurvePackage b q) ∧
      A.IsTransverseHeightBranch s p ∧
      A.IsRegularMultipleAtTime s ![p, q] := by
  have hmix := hA.branch_through_sheet_nondegenerate s hs p hp q hq hpq hb hqb hProj
  obtain ⟨⟨hnp, _⟩, hwhit, ⟨b, htrans, _, _⟩, ⟨_, _, hregPair, _⟩⟩ := hmix
  exact ⟨HeightDepthBranchGraphPackage.exists_of_regularHeightBranch A hb hnp,
    b, FlagGeneric.branchExceptionExcision hA hs hp b,
    MM8TripleCurvePackage.exists_of_transverse htrans hpq hProj, hwhit, hregPair⟩

end BranchReductionAndMixed

end SquaredSeparationImplicitReductionMixed

/-! ### Section 3: Morse–Sheet Passages, Mixed Graph Density & Fixed-Time Multisheet Charts -/

section MorseSheetDensityAndCharts

/-! #### 3.1 Mixed graph tilt action, jet prescription & dense regular perturbations -/

section MixedGraphDensity

open MixedGraph MeasureTheory

/-- The zero coefficient leaves the active sheet height unchanged. -/
@[simp] theorem tiltHeight_zero (H : SheetParameters → ℝ) :
    tiltHeight H 0 = H := by
  funext z
  simp [tiltHeight]

/-- `tiltHeight` defines an additive group action of `Coefficients` on sheet
height functions. -/
theorem tiltHeight_add (H : SheetParameters → ℝ) (a b : Coefficients) :
    tiltHeight (tiltHeight H a) b = tiltHeight H (a + b) := by
  funext z
  simp only [tiltHeight, Prod.fst_add, Prod.snd_add]
  ring

/-- `tiltHeight H a` is globally `C^∞` whenever `H` is globally `C^∞`. -/
theorem contDiff_tiltHeight {H : SheetParameters → ℝ} (hH : ContDiff ℝ ∞ H)
    (a : Coefficients) :
    ContDiff ℝ ∞ (tiltHeight H a) := by
  unfold tiltHeight
  have hx : ContDiff ℝ ∞ (fun z : SheetParameters => z.1.2) := contDiff_fst.snd
  have hy : ContDiff ℝ ∞ (fun z : SheetParameters => z.2) := contDiff_snd
  exact ((hH.add (contDiff_const.mul hx)).add (contDiff_const.mul hy)).add
    (contDiff_const.mul (hx.mul hx))

/-- Exact jet prescription: at any fixed double parameter `p`, any target
3-jet `target : Coefficients` is achieved by a unique tilt coefficient `a`. -/
theorem existsUnique_tiltHeight_mixedJets {H : SheetParameters → ℝ} (hH : ContDiff ℝ ∞ H)
    (p : DoubleParameters) (target : Coefficients) :
    ∃! a : Coefficients, mixedJets (tiltHeight H a) p = target := by
  let c := target.2 - (mixedJets H p).2
  let a : Coefficients :=
    ((target.1.1 - (mixedJets H p).1.1 - p.2 * c, target.1.2 - (mixedJets H p).1.2), c)
  refine ⟨a, ?_, ?_⟩
  · dsimp only
    rw [mixedJets_tiltHeight hH a p]
    ext <;> simp only [a, c, Prod.fst_add, Prod.snd_add] <;> ring
  · intro b hb
    rw [mixedJets_tiltHeight hH b p] at hb
    have h2 : (mixedJets H p).2 + b.2 = target.2 := congrArg Prod.snd hb
    have h12 : (mixedJets H p).1.2 + b.1.2 = target.1.2 :=
      congrArg (fun z : Coefficients => z.1.2) hb
    have h11 : (mixedJets H p).1.1 + (b.1.1 + p.2 * b.2) = target.1.1 :=
      congrArg (fun z : Coefficients => z.1.1) hb
    have hb2 : b.2 = c := by linarith
    rw [hb2] at h11
    ext
    · simp only [a]; linarith
    · simp only [a]; linarith
    · exact hb2

/-- Almost every tilt perturbation simultaneously makes the full 5-equation
physical passage surjective AND makes the double-curve Hessian nonzero at every
critical point on `y = 0` (combining `ae_regular_mixedJets_tiltHeight`,
`surjective_fullEquation_iff`, and `mixedJets_hessian`). -/
theorem ae_regular_fullEquation_and_hessian_tiltHeight {H : SheetParameters → ℝ}
    (hH : ContDiff ℝ ∞ H) :
    ∀ᵐ a : Coefficients ∂Measure.addHaar, ∀ p : DoubleParameters,
      (mixedJets (tiltHeight H a) p).1 = 0 →
      Surjective (fderiv ℝ (fullEquation (tiltHeight H a))
        (p, 0, p.2, tiltHeight H a (p, 0))) ∧
      iteratedDeriv 2 (fun u => tiltHeight H a ((p.1, u), 0)) p.2 ≠ 0 := by
  filter_upwards [ae_regular_mixedJets_tiltHeight hH] with a ha p hp
  have hHa : ContDiff ℝ ∞ (tiltHeight H a) := contDiff_tiltHeight hH a
  obtain ⟨hsurj, hhess⟩ := ha p hp
  refine ⟨(surjective_fullEquation_iff hHa p).mpr hsurj, ?_⟩
  rwa [← mixedJets_hessian hHa p.1 p.2]

/-- Bundled arbitrarily small generic tilt perturbation of a smooth sheet height
`H : SheetParameters → ℝ` (Paper F l.599–601; MM14/15). -/
structure MixedGraphDensityPackage (H : SheetParameters → ℝ) (ε : ℝ) where
  /-- Chosen tilt perturbation coefficients. -/
  coeffs : Coefficients
  /-- Perturbation norm bound `‖coeffs‖ < ε`. -/
  norm_lt : ‖coeffs‖ < ε
  /-- Smoothness of the tilted sheet height `tiltHeight H coeffs`. -/
  smooth_perturbed : ContDiff ℝ ∞ (tiltHeight H coeffs)
  /-- Simultaneous 5-equation passage regularity and nonzero double-curve Hessian
  at every critical point along `y = 0`. -/
  regular_everywhere : ∀ p : DoubleParameters,
    (mixedJets (tiltHeight H coeffs) p).1 = 0 →
    Surjective (fderiv ℝ (fullEquation (tiltHeight H coeffs))
      (p, 0, p.2, tiltHeight H coeffs (p, 0))) ∧
    iteratedDeriv 2 (fun u => tiltHeight H coeffs ((p.1, u), 0)) p.2 ≠ 0

/-- The perturbed smooth sheet height carried by a `MixedGraphDensityPackage`. -/
def MixedGraphDensityPackage.perturbed {H : SheetParameters → ℝ} {ε : ℝ}
    (P : MixedGraphDensityPackage H ε) : SheetParameters → ℝ :=
  tiltHeight H P.coeffs

/-- For every `ε > 0` and every smooth `H : SheetParameters → ℝ`, there exists
a `MixedGraphDensityPackage H ε` (using positive Haar measure of open balls). -/
theorem MixedGraphDensityPackage.exists_of_pos {H : SheetParameters → ℝ}
    (hH : ContDiff ℝ ∞ H) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (MixedGraphDensityPackage H ε) := by
  have hae := ae_regular_fullEquation_and_hessian_tiltHeight hH
  have hball : 0 < (Measure.addHaar : Measure Coefficients) (Metric.ball 0 ε) :=
    Metric.measure_ball_pos Measure.addHaar 0 hε
  have hnull : (Measure.addHaar : Measure Coefficients)
      {a : Coefficients | ¬ ∀ p : DoubleParameters,
        (mixedJets (tiltHeight H a) p).1 = 0 →
        Surjective (fderiv ℝ (fullEquation (tiltHeight H a))
          (p, 0, p.2, tiltHeight H a (p, 0))) ∧
        iteratedDeriv 2 (fun u => tiltHeight H a ((p.1, u), 0)) p.2 ≠ 0} = 0 :=
    ae_iff.mp hae
  have hne : (Metric.ball (0 : Coefficients) ε \
      {a : Coefficients | ¬ ∀ p : DoubleParameters,
        (mixedJets (tiltHeight H a) p).1 = 0 →
        Surjective (fderiv ℝ (fullEquation (tiltHeight H a))
          (p, 0, p.2, tiltHeight H a (p, 0))) ∧
        iteratedDeriv 2 (fun u => tiltHeight H a ((p.1, u), 0)) p.2 ≠ 0}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hle := measure_mono (μ := (Measure.addHaar : Measure Coefficients)) hempty
    rw [hnull] at hle
    exact hball.not_ge hle
  obtain ⟨a, haBall, haGood⟩ := hne
  simp only [Metric.mem_ball, dist_zero_right] at haBall
  simp only [mem_ofPred_eq, not_not] at haGood
  exact ⟨⟨a, haBall, contDiff_tiltHeight hH a, haGood⟩⟩

/-- Germ invariance of 5-equation `fullEquation` surjectivity: if `H =ᶠ[𝓝 (p, 0)] G`
for two smooth sheet heights, then `fullEquation` regularity at `p` transfers
between `H` and `G`. -/
theorem surjective_fullEquation_iff_of_eventuallyEq {H G : SheetParameters → ℝ}
    (hH : ContDiff ℝ ∞ H) (hG : ContDiff ℝ ∞ G) {p : DoubleParameters}
    (heq : H =ᶠ[𝓝 (p, 0)] G) :
    Surjective (fderiv ℝ (fullEquation H) (p, 0, p.2, H (p, 0))) ↔
      Surjective (fderiv ℝ (fullEquation G) (p, 0, p.2, G (p, 0))) := by
  rw [surjective_fullEquation_iff hH p, surjective_fullEquation_iff hG p]
  have hjet : (fun q => (mixedJets H q).1) =ᶠ[𝓝 p] (fun q => (mixedJets G q).1) :=
    (mixedJets_eventuallyEq heq).mono fun q hq => congrArg Prod.fst hq
  rw [hjet.fderiv_eq]

end MixedGraphDensity

/-! #### 3.2 Morse–sheet incidence, isolation & compact finiteness (`FlagMorseSheet`) -/

section MorseSheetIsolation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Membership characterization of `FlagFamily.morseSheetIncidence`. -/
theorem mem_morseSheetIncidence_iff (A : FlagFamily M) (q : ℝ × (Fin 2 → M)) :
    q ∈ A.morseSheetIncidence ↔
      A.projection q.1 (q.2 1) = A.projection q.1 (q.2 0) ∧
      A.IsHeightCritical q.1 (q.2 0) := Iff.rfl

/-- Any off-diagonal point of `A.morseSheetIncidence` lies in `A.multiple 2`. -/
theorem mem_multiple_two_of_mem_morseSheetIncidence (A : FlagFamily M)
    {q : ℝ × (Fin 2 → M)} (hq : q ∈ A.morseSheetIncidence) (hne : q.2 0 ≠ q.2 1) :
    q ∈ A.multiple 2 := by
  refine ⟨fun i j hij => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl
  · fin_cases i <;> fin_cases j
    · rfl
    · exact hq.1.symm
    · exact hq.1
    · rfl

/-- Bundled isolation and rank certificate for a regular Morse–sheet passage
`q : A.multiple 2` (unifying `FlagGeneric`, `FlagMorseSheet`, and
`FlagQuadrupleCharts`, Paper F l.599–601). -/
structure MorseSheetIsolationPackage (A : FlagFamily M) (q : A.multiple 2) : Prop where
  /-- Membership in the closed Morse–sheet incidence locus. -/
  mem_incidence : q.val ∈ A.morseSheetIncidence
  /-- Full 5-equation Morse–sheet passage rank. -/
  regular_passage : A.IsRegularMorseSheetPassage q.val.1 q.val.2
  /-- Fixed-time 2-sheet projection incidence rank. -/
  regular_fixed_time : A.IsRegularMultipleAtTime q.val.1 q.val.2
  /-- Spacetime 2-sheet projection incidence rank (via `FlagQuadrupleCharts`). -/
  regular_spacetime : A.IsRegularMultiple q
  /-- Local isolation in 5D source-chart coordinates. -/
  isolated_in_charts :
    let z := (q.val.1, fun i => chartAt FlagSourcePlane (q.val.2 i) (q.val.2 i))
    ∀ᶠ w in 𝓝 z, A.morseSheetEquation q.val.2 w = A.morseSheetEquation q.val.2 z → w = z
  /-- Local isolation in the manifold configuration space `ℝ × (Fin 2 → M)`. -/
  isolated_in_manifold : ∀ᶠ w in 𝓝 q.val, w ∈ A.morseSheetIncidence → w = q.val
  /-- Non-null source Hessian along the tangent direction of the double curve. -/
  tangent_hessian :
    let z := fun i => chartAt FlagSourcePlane (q.val.2 i) (q.val.2 i)
    ∀ v : Fin 2 → FlagSourcePlane, v ≠ 0 →
      fderiv ℝ (fun w => A.multipleDifference q.val.2 (q.val.1, w)) z v = 0 →
      flagHessian (A.heightInChart (q.val.2 0) q.val.1) (z 0) (v 0) ≠ 0

/-- Any `q : A.multiple 2` with critical first sheet and `MorseSheetRegular`
yields a complete `MorseSheetIsolationPackage`. -/
theorem MorseSheetIsolationPackage.of_regular
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {q : A.multiple 2}
    (hcrit : A.IsHeightCritical q.val.1 (q.val.2 0))
    (hreg : A.MorseSheetRegular q.val.1 q.val.2) :
    MorseSheetIsolationPackage A q := by
  have hmem : q.val ∈ A.morseSheetIncidence := ⟨q.property.2 1 0, hcrit⟩
  exact ⟨hmem, hreg.passage, hreg.fixed_time, hreg.fixed_time.isRegularMultiple,
    hreg.passage.eventually_eq_of_equation_eq,
    hreg.passage.eventually_eq_of_mem hmem,
    hreg.tangent_hessian⟩

/-- Under `FlagGeneric A`, every 2-sheet incidence on `[0, 1] × A.core` whose
first sheet is height-critical automatically yields `MorseSheetIsolationPackage`. -/
theorem FlagGeneric.morseSheetIsolation
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (hA : FlagGeneric A) (q : A.multiple 2)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ A.core)
    (hcrit : A.IsHeightCritical q.val.1 (q.val.2 0)) :
    MorseSheetIsolationPackage A q :=
  MorseSheetIsolationPackage.of_regular hcrit (hA.morse_sheet_regular q hs hc hcrit)

/-- Under `FlagGeneric A`, the Morse–sheet incidence locus has finite
intersection with EVERY compact set `K` of distinct-source pairs on
`[0, 1] × A.core` (unifying `FlagGeneric`, `FlagMorseSheet`, and
`FlagDiagonalFiniteness`). -/
theorem FlagGeneric.finite_morseSheetIncidence_on_compact
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (hA : FlagGeneric A) {K : Set (ℝ × (Fin 2 → M))}
    (hK : IsCompact K)
    (hsub : ∀ q ∈ K, q.1 ∈ Icc (0 : ℝ) 1 ∧ Injective q.2 ∧ ∀ i, q.2 i ∈ A.core) :
    (K ∩ A.morseSheetIncidence).Finite := by
  refine A.finite_morseSheetIncidence_inter hK fun q hq => ?_
  obtain ⟨hs, hinj, hcore⟩ := hsub q hq.1
  have hne : q.2 0 ≠ q.2 1 := fun h => by
    have := hinj h
    exact absurd this (by decide)
  let q' : A.multiple 2 := ⟨q, mem_multiple_two_of_mem_morseSheetIncidence A hq.2 hne⟩
  exact (hA.morse_sheet_regular q' hs hcore hq.2.2).passage

end MorseSheetIsolation

/-! #### 3.3 Fixed-time multisheet & triple graph charts (`FlagQuadrupleCharts`) -/

section FixedTimeMultisheetCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Evaluating `projectionInSourceCharts` at `sourceChartCenter x` recovers
`A.projection s (x j)` for every sheet `j`. -/
@[simp] theorem projectionInSourceCharts_at_center (A : FlagFamily M) {k : ℕ}
    (s : ℝ) (x : Fin k → M) (j : Fin k) :
    A.projectionInSourceCharts x (s, FlagFamily.sourceChartCenter x) j =
      A.projection s (x j) := by
  simp only [FlagFamily.projectionInSourceCharts, FlagFamily.sourceChartCenter,
    (chartAt FlagSourcePlane (x j)).left_inv (mem_chart_source _ _)]

/-- At any `(k + 1)`-sheet incidence `q`, `A.multipleDifference q.val.2`
vanishes at `(q.val.1, sourceChartCenter q.val.2)`. -/
@[simp] theorem multipleDifference_at_center (A : FlagFamily M) {k : ℕ}
    (q : A.multiple (k + 1)) :
    A.multipleDifference q.val.2 (q.val.1, FlagFamily.sourceChartCenter q.val.2) = 0 := by
  funext i
  change A.projectionInSourceCharts q.val.2 (q.val.1, FlagFamily.sourceChartCenter q.val.2) i.succ -
    A.projectionInSourceCharts q.val.2 (q.val.1, FlagFamily.sourceChartCenter q.val.2) 0 = 0
  rw [projectionInSourceCharts_at_center, projectionInSourceCharts_at_center,
    q.property.2 i.succ 0, sub_self]

/-- At any 2-sheet incidence `q`, `A.pairValues q.val.2` evaluates to
`(0, A.height q.val.1 (q.val.2 0))` at the standard chart center. -/
@[simp] theorem pairValues_at_center (A : FlagFamily M) (q : A.multiple 2) :
    A.pairValues q.val.2 (q.val.1, FlagFamily.sourceChartCenter q.val.2) =
      (0, A.height q.val.1 (q.val.2 0)) := by
  refine Prod.ext (multipleDifference_at_center A q) ?_
  change (A.projectionInSourceCharts q.val.2
    (q.val.1, FlagFamily.sourceChartCenter q.val.2) 0).2.2 =
    A.height q.val.1 (q.val.2 0)
  rw [projectionInSourceCharts_at_center]
  rfl

/-- Bundled fixed-time triple graph package over outer time `t` near `s`,
combining the smooth chart graph `ψ` with its lifted manifold track in
`A.multiple 3` (Paper F l.599–601; Bar-Natan Fig. 12). -/
structure RegularTripleGraphPackage (A : FlagFamily M) (q : A.multiple 3) where
  /-- Smooth source-chart coordinates over outer time `t`. -/
  chartGraph : ℝ → Fin 3 → FlagSourcePlane
  /-- Base value equals `sourceChartCenter q.val.2`. -/
  at_center : chartGraph q.val.1 = FlagFamily.sourceChartCenter q.val.2
  /-- `C^∞` smoothness at `q.val.1`. -/
  smooth : ContDiffAt ℝ ∞ chartGraph q.val.1
  /-- Local equivalence between vanishing of `multipleDifference` and graph membership. -/
  zero_iff : ∀ᶠ w in 𝓝 (q.val.1, FlagFamily.sourceChartCenter q.val.2),
    A.multipleDifference q.val.2 w = 0 ↔ chartGraph w.1 = w.2
  /-- For all `t` near `q.val.1`, the lifted manifold tuple lies in `A.multiple 3`. -/
  eventually_mem_multiple : ∀ᶠ t in 𝓝 q.val.1,
    (t, fun i => (chartAt FlagSourcePlane (q.val.2 i)).symm (chartGraph t i)) ∈ A.multiple 3

/-- The lifted manifold source tuple along a `RegularTripleGraphPackage`. -/
def RegularTripleGraphPackage.manifoldTrack {A : FlagFamily M} {q : A.multiple 3}
    (G : RegularTripleGraphPackage A q) (t : ℝ) (i : Fin 3) : M :=
  (chartAt FlagSourcePlane (q.val.2 i)).symm (G.chartGraph t i)

/-- At `t = q.val.1`, the lifted manifold track recovers `q.val.2`. -/
@[simp] theorem RegularTripleGraphPackage.manifoldTrack_center {A : FlagFamily M}
    {q : A.multiple 3} (G : RegularTripleGraphPackage A q) :
    G.manifoldTrack q.val.1 = q.val.2 := by
  funext i
  simp only [manifoldTrack, G.at_center, FlagFamily.sourceChartCenter,
    (chartAt FlagSourcePlane (q.val.2 i)).left_inv (mem_chart_source _ _)]

/-- Any fixed-time regular 3-sheet incidence `q : A.multiple 3` in a Hausdorff
smooth surface admits a `RegularTripleGraphPackage`. -/
theorem RegularTripleGraphPackage.exists_of_regular
    [T2Space M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (q : A.multiple 3)
    (hreg : A.IsRegularTripleAtTime q.val.1 q.val.2) :
    Nonempty (RegularTripleGraphPackage A q) := by
  obtain ⟨ψ, hψ, hsm, hgraph, hsol⟩ :=
    A.exists_regularTriple_graph q.property.2 hreg
  let y (t : ℝ) (i : Fin 3) := (chartAt FlagSourcePlane (q.val.2 i)).symm (ψ t i)
  have hy0 (i : Fin 3) : y q.val.1 i = q.val.2 i :=
    (congrArg (chartAt FlagSourcePlane (q.val.2 i)).symm (congrFun hψ i)).trans
      ((chartAt FlagSourcePlane (q.val.2 i)).left_inv (mem_chart_source _ _))
  have hy (i : Fin 3) : ContinuousAt (fun t => y t i) q.val.1 :=
    ((chartAt FlagSourcePlane (q.val.2 i)).continuousOn_symm.continuousAt
      ((chartAt FlagSourcePlane (q.val.2 i)).open_target.mem_nhds
        ((congrFun hψ i).symm ▸ mem_chart_target _ (q.val.2 i)))).comp
      (((contDiffAt_apply ℝ _ i _).comp _ hsm).continuousAt)
  have hdistinct : ∀ᶠ t in 𝓝 q.val.1, Injective (y t) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      if hij : i = j then Eventually.of_forall (fun _ _ => hij)
      else ((hy i).ne_iff_eventually_ne (hy j)).mp
        ((hy0 i).symm ▸ (hy0 j).symm ▸ q.property.1.ne hij)
        |>.mono fun _ hne heq => (hne heq).elim
  refine ⟨⟨ψ, hψ, hsm, hgraph, (hdistinct.and hsol).mono fun t ⟨ht, hz⟩ => ?_⟩⟩
  have hhome : ∀ i : Fin 3, A.projection t (y t i) = A.projection t (y t 0) :=
    Fin.cases rfl (fun i => sub_eq_zero.mp (congrFun hz i))
  exact ⟨ht, fun i j => (hhome i).trans (hhome j).symm⟩

/-- On any `RegularFlagSlice A s` (or on any stationary parameter band), all
ordinary 2-sheet and 3-sheet incidences on `A.core` simultaneously satisfy both
fixed-time and spacetime projection-incidence regularity, and every 3-sheet
incidence admits a `RegularTripleGraphPackage`. -/
theorem regularFlagSlice_multisheet_charts_suite
    [T2Space M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {s : ℝ} (h : RegularFlagSlice A s) :
    (∀ q : A.multiple 2, q.val.1 = s → (∀ i, q.val.2 i ∈ A.core) →
      A.IsRegularMultipleAtTime s q.val.2 ∧ A.IsRegularMultiple q) ∧
    (∀ q : A.multiple 3, q.val.1 = s → (∀ i, q.val.2 i ∈ A.core) →
      A.IsRegularTripleAtTime s q.val.2 ∧ A.IsRegularMultiple q ∧
        Nonempty (RegularTripleGraphPackage A q)) := by
  refine ⟨fun q hq hc => ?_, fun q hq hc => ?_⟩
  · exact ⟨h.regular_multiple_at_time 1 le_rfl (by decide) q hq hc,
      h.isRegularMultiple le_rfl (by decide) hq hc⟩
  · have hfixed : A.IsRegularTripleAtTime s q.val.2 :=
      h.regular_multiple_at_time 2 (by decide) le_rfl q hq hc
    exact ⟨hfixed, h.isRegularMultiple (by decide) le_rfl hq hc,
      RegularTripleGraphPackage.exists_of_regular q (hq.symm ▸ hfixed)⟩

/-- On a stationary parameter band around `q.val.1`, spacetime regularity of a
triple `q : A.multiple 3` is equivalent to fixed-time triple regularity and
therefore implies existence of a `RegularTripleGraphPackage`. -/
theorem stationary_triple_graph_of_isRegularMultiple
    [T2Space M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) (q : A.multiple 3)
    (hstat : ∀ᶠ t in 𝓝 q.val.1, A.embed t = A.embed q.val.1)
    (hreg : A.IsRegularMultiple q) :
    A.IsRegularTripleAtTime q.val.1 q.val.2 ∧ Nonempty (RegularTripleGraphPackage A q) := by
  have hfixed : A.IsRegularTripleAtTime q.val.1 q.val.2 :=
    (A.isRegularMultiple_iff_at_stationaryTime q hstat).mp hreg
  exact ⟨hfixed, RegularTripleGraphPackage.exists_of_regular q hfixed⟩

end FixedTimeMultisheetCharts

end MorseSheetDensityAndCharts

/-! ### Section 4: Quadruple Braid Axis, Source Charts, Cuts, Deformation & Tangent Model -/

section QuadrupleBraidCutsDeformationTangent

/-! #### 4.1 Common braid axis, algebraic unpacking & centered open source charts
(`FlagQuadrupleAxis`, `FlagBraidSourceCharts`) -/

section BraidAxisAndCenteredCharts

/-- Pack an ambient point `w : FlagAmbientSpace` into `(height, braid-axis)` and
`(signed lateral coordinate −y, depth)`, the exact algebraic inverse of
`FlagFamily.unpackBraid c`. -/
def packBraid (c : ℝ) (w : FlagAmbientSpace) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (FlagFamily.heightAxis c w.1, (-w.1.2.1, w.2))

/-- Applying `heightAxis c` to the projection of `unpackBraid c z g` recovers `z`
identically. -/
theorem heightAxis_unpackBraid (c : ℝ) (z g : ℝ × ℝ) :
    FlagFamily.heightAxis c (FlagFamily.unpackBraid c z g).1 = z := by
  ext <;> simp [FlagFamily.heightAxis_apply, FlagFamily.unpackBraid]

/-- The depth coordinate of `unpackBraid c z g` is `g.2`. -/
@[simp] theorem unpackBraid_depth (c : ℝ) (z g : ℝ × ℝ) :
    (FlagFamily.unpackBraid c z g).2 = g.2 := rfl

/-- `packBraid c` is a left inverse to `unpackBraid c`. -/
@[simp] theorem packBraid_unpackBraid (c : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    packBraid c (FlagFamily.unpackBraid c p.1 p.2) = p := by
  ext <;> simp [packBraid, FlagFamily.heightAxis_apply, FlagFamily.unpackBraid]

/-- `packBraid c` is a right inverse to `unpackBraid c`. -/
@[simp] theorem unpackBraid_packBraid (c : ℝ) (w : FlagAmbientSpace) :
    FlagFamily.unpackBraid c (packBraid c w).1 (packBraid c w).2 = w := by
  ext <;> simp [packBraid, FlagFamily.heightAxis_apply, FlagFamily.unpackBraid]

/-- For every braid slope `c : ℝ`, `unpackBraid c` and `packBraid c` form a
global bijection between `((ℝ × ℝ) × (ℝ × ℝ))` and `FlagAmbientSpace`. -/
def braidAmbientEquiv (c : ℝ) : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ FlagAmbientSpace where
  toFun p := FlagFamily.unpackBraid c p.1 p.2
  invFun := packBraid c
  left_inv := packBraid_unpackBraid c
  right_inv := unpackBraid_packBraid c

/-- Explicit evaluation of `braidAmbientEquiv c`. -/
@[simp] theorem braidAmbientEquiv_apply (c : ℝ) (z g : ℝ × ℝ) :
    braidAmbientEquiv c (z, g) = FlagFamily.unpackBraid c z g := rfl

/-- Explicit inverse evaluation of `braidAmbientEquiv c`. -/
@[simp] theorem braidAmbientEquiv_symm_apply (c : ℝ) (w : FlagAmbientSpace) :
    (braidAmbientEquiv c).symm w = packBraid c w := rfl

/-- `FlagFamily.unpackBraid c` is injective as a function of `(z, g)`. -/
theorem unpackBraid_injective (c : ℝ) :
    Injective (fun p : (ℝ × ℝ) × (ℝ × ℝ) => FlagFamily.unpackBraid c p.1 p.2) :=
  (braidAmbientEquiv c).injective

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- In a centered braid chart `C : B.Centered`, the base point `(s, p)` lies in
`C.chart.target`. -/
theorem braidChart_centered_mem_target {A : FlagFamily M} {s : ℝ} {p : M} {c : ℝ}
    {B : FlagFamily.BraidChart A s p c} (C : B.Centered) :
    (s, p) ∈ C.chart.target :=
  C.center ▸ C.chart.map_source C.zero_mem

/-- In a centered braid chart `C : B.Centered`, `C.chart.symm (s, p) = 0`. -/
@[simp] theorem braidChart_centered_symm_center {A : FlagFamily M} {s : ℝ} {p : M} {c : ℝ}
    {B : FlagFamily.BraidChart A s p c} (C : B.Centered) :
    C.chart.symm (s, p) = 0 :=
  C.center ▸ C.chart.left_inv C.zero_mem

/-- The domain of a centered braid chart is an open neighborhood of `0`, and
its target is an open neighborhood of `(s, p)` in `ℝ × M`. -/
theorem braidChart_centered_nhds {A : FlagFamily M} {s : ℝ} {p : M} {c : ℝ}
    {B : FlagFamily.BraidChart A s p c} (C : B.Centered) :
    C.chart.source ∈ 𝓝 (0 : ℝ × FlagSourcePlane) ∧ C.chart.target ∈ 𝓝 (s, p) :=
  ⟨C.chart.open_source.mem_nhds C.zero_mem,
    C.chart.open_target.mem_nhds (braidChart_centered_mem_target C)⟩

/-- At a centered braid chart point `z ∈ C.chart.source`, the outer-time
coordinate of `C.chart z` is `s + z.1`. -/
theorem braidChart_centered_time {A : FlagFamily M} {s : ℝ} {p : M} {c : ℝ}
    {B : FlagFamily.BraidChart A s p c} (C : B.Centered)
    {z : ℝ × FlagSourcePlane} (hz : z ∈ C.chart.source) :
    (C.chart z).1 = s + z.1 := by
  rw [C.reads z hz]
  rfl

/-- Bundled four-sheet braid atlas at a quadruple `q : A.multiple 4`: unites a
common braid slope `axis`, invertible projected `(height, axis)` derivatives,
all four `BraidChart`s, all four centered open manifold charts
`BraidChart.Centered`, and globally smooth lifted graph representatives for all
four sheets (Paper F l.587–601; Bar-Natan Fig. 12). -/
structure QuadrupleBraidAtlasPackage (A : FlagFamily M) (q : A.multiple 4) where
  /-- Common planar braid slope avoiding all four sheets' forbidden directions. -/
  axis : ℝ
  /-- Invertibility of `(heightAxis axis) ∘ projectedSheetDerivative` on all 4 sheets. -/
  invertible_deriv : ∀ i : Fin 4,
    ((FlagFamily.heightAxis axis).comp
      (A.projectedSheetDerivative q.val.1 (q.val.2 i))).IsInvertible
  /-- Physical braid chart for each of the four sheets. -/
  charts : ∀ i : Fin 4, FlagFamily.BraidChart A q.val.1 (q.val.2 i) axis
  /-- Centered open manifold charts on `ℝ × M` for all four sheets. -/
  centered : ∀ i : Fin 4, (charts i).Centered
  /-- Globally smooth lifted `(lateral, depth)` graph representative for each sheet. -/
  liftedGraphs : Fin 4 → ℝ × FlagSourcePlane → ℝ × ℝ
  /-- Global `C^∞` smoothness of all four lifted graph representatives. -/
  smooth_liftedGraphs : ∀ i : Fin 4, ContDiff ℝ ∞ (liftedGraphs i)
  /-- Local germ identity recovering `A.sourceLift` via `unpackBraid axis`. -/
  lifted_germ : ∀ i : Fin 4,
    ∀ᶠ z in 𝓝 (q.val.1, FlagFamily.heightAxis axis (A.projection q.val.1 (q.val.2 i))),
      A.sourceLift (q.val.2 i) (z.1, (charts i).source z) =
        FlagFamily.unpackBraid axis z.2 (liftedGraphs i z)

/-- Every quadruple `q : A.multiple 4` on `[0, 1] × A.core` of a `FlagGeneric A`
family admits a complete `QuadrupleBraidAtlasPackage` (unifying `FlagGeneric`,
`FlagQuadrupleAxis`, and `FlagBraidSourceCharts`). -/
theorem QuadrupleBraidAtlasPackage.exists_of_flagGeneric
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (hA : FlagGeneric A) (q : A.multiple 4)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ A.core) :
    Nonempty (QuadrupleBraidAtlasPackage A q) := by
  obtain ⟨c, hinv⟩ := FlagFamily.exists_quadruple_heightAxis hA q hs hc
  let charts : ∀ i : Fin 4, FlagFamily.BraidChart A q.val.1 (q.val.2 i) c :=
    fun i => (FlagFamily.nonempty_braidChart (hinv i)).some
  let centered : ∀ i : Fin 4, (charts i).Centered :=
    fun i => (charts i).exists_centered.some
  choose f hf hgerm using fun i => (charts i).exists_lifted_graph
  exact ⟨⟨c, hinv, charts, centered, f, hf, hgerm⟩⟩

end BraidAxisAndCenteredCharts

/-! #### 4.2 Quadruple side cuts, crossing uniqueness & interleaved R3 levels
(`FlagQuadrupleCuts`) -/

section QuadrupleSideCuts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Bundled crossing-uniqueness certificate at a transverse still pair `(s, x)`:
packages both the unique nearby crossing neighborhood and the shared-pair
collision exclusion for arbitrary `k`-tuples (Paper F l.599–601). -/
structure StillPairUniquenessPackage (A : FlagFamily M) (s : ℝ) (x : Fin 2 → M) : Prop where
  /-- Unique nearby crossing neighborhood in `ℝ × (Fin 2 → M)`. -/
  unique_neighborhood : ∃ U ∈ 𝓝 (s, x), ∀ {t : ℝ} {u v : Fin 2 → M},
    (t, u) ∈ U → (t, v) ∈ U →
    A.projection t (u 1) - A.projection t (u 0) =
      A.projection t (v 1) - A.projection t (v 0) →
    A.height t (u 0) = A.height t (v 0) → u = v
  /-- Shared-pair exclusion for arbitrary `k`-tuples approaching `(s, y)` with
  `y ∘ l = x` and `y ∘ l = y ∘ r`. -/
  shared_pair_exclusion : ∀ {k : ℕ} (y : Fin k → M) (l r : Fin 2 → Fin k),
    y ∘ l = x → y ∘ l = y ∘ r →
    ∀ᶠ z : ℝ × (Fin k → M) in 𝓝 (s, y),
      A.projection z.1 (z.2 (l 1)) = A.projection z.1 (z.2 (l 0)) →
      A.projection z.1 (z.2 (r 1)) = A.projection z.1 (z.2 (r 0)) →
      A.height z.1 (z.2 (l 0)) = A.height z.1 (z.2 (r 0)) →
      z.2 ∘ l = z.2 ∘ r

/-- Every transverse still pair `A.IsTransverseStillPair s x` canonically yields
a `StillPairUniquenessPackage`. -/
theorem StillPairUniquenessPackage.of_transverse
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {s : ℝ} {x : Fin 2 → M}
    (h : A.IsTransverseStillPair s x) :
    StillPairUniquenessPackage A s x where
  unique_neighborhood := A.exists_stillPair_neighborhood s x h
  shared_pair_exclusion := fun y l r hlx hlr =>
    A.eventually_eq_shared_still_pair s y l r hlr (hlx.symm ▸ h)

/-- Bundled side-cuts package for an actual quadruple `q : A.multiple 4`:
packages all four smooth omitted-sheet triple tracks, their common center
height, pairwise distinct heights on both punctured sides, and interleaved
5-cut R3 level sequences inside every prescribed open height padding `(lo, hi)`
(Paper F l.596–601; Bar-Natan Fig. 12). -/
structure QuadrupleSideCutsPackage (A : FlagFamily M) (q : A.multiple 4) where
  /-- The four smooth side triple tracks indexed by omitted sheet. -/
  tracks : A.QuadrupleTripleTracks q
  /-- All four triple tracks meet at the physical height of the quadruple. -/
  height_center : ∀ i : Fin 4, tracks.height i q.val.1 = A.height q.val.1 (q.val.2 0)
  /-- On a punctured neighborhood of `q.val.1`, the four triple heights are
  pairwise distinct. -/
  eventually_distinct_heights :
    ∀ᶠ t in 𝓝 q.val.1, t ≠ q.val.1 → Injective (fun i => tracks.height i t)
  /-- Inside any open height padding `(lo, hi)` containing the quadruple height,
  every nearby `t ≠ q.val.1` admits a permutation `σ` and strictly monotone
  5-cut sequence separating the four triple heights. -/
  eventually_interleaved_cuts :
    ∀ {lo hi : ℝ}, A.height q.val.1 (q.val.2 0) ∈ Ioo lo hi →
      ∀ᶠ t in 𝓝 q.val.1, t ≠ q.val.1 →
        ∃ (σ : Equiv.Perm (Fin 4)) (cut : Fin 5 → ℝ),
          StrictMono cut ∧ (∀ k, cut k ∈ Ioo lo hi) ∧
          ∀ i, tracks.height (σ i) t ∈ Ioo (cut i.castSucc) (cut i.succ)

/-- Every quadruple `q : A.multiple 4` on `[0, 1] × A.core` of a `FlagGeneric A`
family in a Hausdorff smooth surface admits a `QuadrupleSideCutsPackage`. -/
theorem QuadrupleSideCutsPackage.exists_of_flagGeneric
    [T2Space M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (hA : FlagGeneric A) (q : A.multiple 4)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ A.core) :
    Nonempty (QuadrupleSideCutsPackage A q) := by
  obtain ⟨T⟩ := hA.exists_quadrupleTripleTracks q hs hc
  have hr : A.IsRegularMultiple q :=
    hA.regular_multiple 3 (by decide) (by decide) q hs hc
  have hp : ∀ e : Fin 2 ↪ Fin 4, A.IsTransverseStillPair q.val.1 (q.val.2 ∘ e) :=
    hA.quadruple_still_transverse q hs hc
  exact ⟨⟨T, T.height_at_center, T.eventually_injective_height hr hp,
    fun hpad => T.eventually_interleaved_cuts hr hp hpad⟩⟩

/-- Symmetric two-sided interleaved cuts theorem: from a `QuadrupleSideCutsPackage`,
for any open height padding `(lo, hi)` containing the quadruple height and any
outer-time tolerance `ε > 0`, there exist explicit before- and after-slices
`t₋ ∈ Ioo (q.val.1 - ε) q.val.1` and `t₊ ∈ Ioo q.val.1 (q.val.1 + ε)` each
carrying a permutation `σ : Equiv.Perm (Fin 4)` and strictly monotone 5-cut
sequence in `(lo, hi)` interleaving all four R3 triple heights! -/
theorem QuadrupleSideCutsPackage.exists_before_after_cuts
    {A : FlagFamily M} {q : A.multiple 4} (S : QuadrupleSideCutsPackage A q)
    {lo hi : ℝ} (hpad : A.height q.val.1 (q.val.2 0) ∈ Ioo lo hi)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (tMinus tPlus : ℝ),
      tMinus ∈ Ioo (q.val.1 - ε) q.val.1 ∧
      tPlus ∈ Ioo q.val.1 (q.val.1 + ε) ∧
      (∃ (σ : Equiv.Perm (Fin 4)) (cut : Fin 5 → ℝ),
        StrictMono cut ∧ (∀ k, cut k ∈ Ioo lo hi) ∧
        ∀ i, S.tracks.height (σ i) tMinus ∈ Ioo (cut i.castSucc) (cut i.succ)) ∧
      (∃ (σ : Equiv.Perm (Fin 4)) (cut : Fin 5 → ℝ),
        StrictMono cut ∧ (∀ k, cut k ∈ Ioo lo hi) ∧
        ∀ i, S.tracks.height (σ i) tPlus ∈ Ioo (cut i.castSucc) (cut i.succ)) := by
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff.mp (S.eventually_interleaved_cuts hpad)
  let r := min (ε / 2) (δ / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hδ)
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hrδ : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  refine ⟨q.val.1 - r, q.val.1 + r, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · apply hBall
    · rw [Real.dist_eq]
      have hsub : q.val.1 - r - q.val.1 = -r := by ring
      rw [hsub, abs_neg, abs_of_pos hr]
      exact hrδ
    · linarith
  · apply hBall
    · rw [Real.dist_eq]
      have hsub : q.val.1 + r - q.val.1 = r := by ring
      rw [hsub, abs_of_pos hr]
      exact hrδ
    · linarith

end QuadrupleSideCuts

/-! #### 4.3 Supported tangent graph deformation & depth-order preservation
(`FlagQuadrupleGraphDeformation`) -/

section QuadrupleGraphDeformation

open ExceptionalGraphDeformation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- At the center `0`, the depth coordinate `(P.graph 0 i).2` of a
`QuadrupleGraphPatch` equals the physical depth `(A.embed q.val.1 (q.val.2 i)).2`. -/
theorem quadrupleGraphPatch_depth_center {A : FlagFamily M} {q : A.multiple 4} {c : ℝ}
    (P : FlagFamily.QuadrupleGraphPatch A q c) (i : Fin 4) :
    (P.graph 0 i).2 = (A.embed q.val.1 (q.val.2 i)).2 := by
  have he := P.lifts.self_of_nhds i
  simp only [add_zero, P.source_center] at he
  simpa only [FlagFamily.sourceLift, OpenPartialHomeomorph.left_inv _ (mem_chart_source _ _),
    FlagFamily.unpackBraid, FlagFamily.braidCenter] using (congrArg Prod.snd he).symm

/-- At the center `0`, the four sheet depths of a `QuadrupleGraphPatch` are
pairwise distinct (reflecting the embeddedness of `A.embed q.val.1`). -/
theorem quadrupleGraphPatch_depth_injective {A : FlagFamily M} {q : A.multiple 4} {c : ℝ}
    (P : FlagFamily.QuadrupleGraphPatch A q c) :
    Injective (fun i : Fin 4 => (P.graph 0 i).2) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  rw [quadrupleGraphPatch_depth_center, quadrupleGraphPatch_depth_center] at hij
  exact multiple_depth_ne A q hne hij

/-- At deformation parameter `u = 0`, the localized deformation
`supported χ P.graph 0` equals the original four-graph patch `P.graph`
identically everywhere. -/
@[simp] theorem quadrupleGraphPatch_supported_zero {A : FlagFamily M} {q : A.multiple 4} {c : ℝ}
    (P : FlagFamily.QuadrupleGraphPatch A q c) (χ : ℝ × FlagSourcePlane → ℝ)
    (z : ℝ × FlagSourcePlane) :
    supported χ P.graph 0 z = P.graph z := by
  simp only [supported, zero_mul, sub_zero]
  exact rescale_one P.smooth z

/-- Bundled compactly supported tangent graph deformation at a quadruple
`q : A.multiple 4` inside a prescribed open neighborhood `U ∋ 0`: unifies
`QuadrupleGraphPatch`, centered open manifold charts (`FlagBraidSourceCharts`),
the compactly supported cutoff `χ`, unique triple events throughout `u ∈ [0, 1]`
on an open window `W ∋ 0`, and simultaneous physical depth-order preservation
(Paper F l.587–601). -/
structure QuadrupleGraphDeformationPackage (A : FlagFamily M) (q : A.multiple 4)
    (U : Set (ℝ × FlagSourcePlane)) where
  /-- Common braid slope for all four sheets. -/
  axis : ℝ
  /-- Centered physical four-graph patch. -/
  patch : FlagFamily.QuadrupleGraphPatch A q axis
  /-- Centered open manifold charts for all four sheets (`FlagBraidSourceCharts`). -/
  centeredCharts : ∀ i : Fin 4, (patch.charts i).Centered
  /-- Smooth compactly supported cutoff localized inside `U`. -/
  cutoff : ℝ × FlagSourcePlane → ℝ
  /-- Global `C^∞` smoothness of `cutoff`. -/
  smooth_cutoff : ContDiff ℝ ∞ cutoff
  /-- Compactness of `tsupport cutoff`. -/
  compact_support : IsCompact (tsupport cutoff)
  /-- Localization of `tsupport cutoff` inside `U`. -/
  support_subset : tsupport cutoff ⊆ U
  /-- Outside `tsupport cutoff`, the deformed graph agrees with `patch.graph` for all `u`. -/
  exterior_stationary : ∀ z ∉ tsupport cutoff, ∀ u : ℝ,
    supported cutoff patch.graph u z = patch.graph z
  /-- At `u = 0`, the deformation equals `patch.graph` everywhere. -/
  initial_eq : ∀ z : ℝ × FlagSourcePlane,
    supported cutoff patch.graph 0 z = patch.graph z
  /-- At `u = 1`, the deformation agrees with the affine first jet near `0`. -/
  tangent_endpoint : ∀ᶠ z in 𝓝 0,
    supported cutoff patch.graph 1 z = patch.graph 0 + fderiv ℝ patch.graph 0 z
  /-- Open planar window on which each omitted-sheet triple remains unique. -/
  tripleWindow : Set FlagSourcePlane
  /-- Openness of `tripleWindow`. -/
  open_tripleWindow : IsOpen tripleWindow
  /-- Origin belongs to `tripleWindow`. -/
  zero_mem_tripleWindow : (0 : FlagSourcePlane) ∈ tripleWindow
  /-- Unique triple incidence on `tripleWindow` for all `u ∈ [0, 1]` and small `s`. -/
  unique_triples : ∀ᶠ s : ℝ in 𝓝 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
    ∃! e, e ∈ tripleWindow ∧ ∀ j : Fin 3,
      (supported cutoff patch.graph u (s, e) (i.succAbove j)).1 =
        (supported cutoff patch.graph u (s, e) (i.succAbove 0)).1
  /-- Physical over/under depth order preserved throughout `u ∈ [0, 1]` near `0`. -/
  depth_order_preserved : ∀ᶠ z in 𝓝 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j : Fin 4, i ≠ j →
    ((supported cutoff patch.graph u z i).2 < (supported cutoff patch.graph u z j).2 ↔
      (A.embed q.val.1 (q.val.2 i)).2 < (A.embed q.val.1 (q.val.2 j)).2)

/-- Every quadruple `q : A.multiple 4` on `[0, 1] × A.core` of a `FlagGeneric A`
family and every open neighborhood `U ∋ 0` carry a complete
`QuadrupleGraphDeformationPackage` (unifying `FlagGeneric`, `FlagQuadrupleAxis`,
`FlagBraidSourceCharts`, and `FlagQuadrupleGraphDeformation`). -/
theorem QuadrupleGraphDeformationPackage.exists_of_flagGeneric
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (hA : FlagGeneric A) (q : A.multiple 4)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ A.core)
    {U : Set (ℝ × FlagSourcePlane)} (hU : IsOpen U) (hU0 : (0 : ℝ × FlagSourcePlane) ∈ U) :
    Nonempty (QuadrupleGraphDeformationPackage A q U) := by
  obtain ⟨c, P, χ, hχ, hcomp, hsub, hext, htgt, W, hWopen, hW0, huniq⟩ :=
    FlagFamily.QuadrupleGraphPatch.exists_supported_quadruple_patch hA q hs hc hU hU0
  let centered : ∀ i : Fin 4, (P.charts i).Centered :=
    fun i => (P.charts i).exists_centered.some
  exact ⟨⟨c, P, centered, χ, hχ, hcomp, hsub, hext,
    quadrupleGraphPatch_supported_zero P χ, htgt, W, hWopen, hW0, huniq,
    P.eventually_supported_depth_order hχ⟩⟩

end QuadrupleGraphDeformation

/-! #### 4.4 Affine MM10 tangent catalogue model (`FlagQuadrupleTangentModel`) -/

section QuadrupleTangentModel

open ExceptionalQuadruple ExceptionalQuadruple.Tangent

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Explicit coordinate formula for `QuadrupleGraphPatch.base`. -/
@[simp] theorem quadrupleGraphPatch_base_apply (v : Space) :
    FlagFamily.QuadrupleGraphPatch.base v = (v.1.1, (v.1.2, v.2.1)) := rfl

/-- Explicit coordinate formula for `QuadrupleGraphPatch.tangentRows`. -/
@[simp] theorem quadrupleGraphPatch_tangentRows_apply
    {A : FlagFamily M} {q : A.multiple 4} {c : ℝ}
    (P : FlagFamily.QuadrupleGraphPatch A q c) (v : Space) (i : Fin 4) :
    P.tangentRows v i = v.2.2 - P.lateral i v := rfl

/-- A velocity `v : Space` lies in the kernel of the `i`-th tangent row iff its
lateral velocity `v.2.2` equals the sheet's lateral graph differential
`P.lateral i v`. -/
theorem quadrupleGraphPatch_tangentRows_eq_zero_iff
    {A : FlagFamily M} {q : A.multiple 4} {c : ℝ}
    (P : FlagFamily.QuadrupleGraphPatch A q c) (v : Space) (i : Fin 4) :
    P.tangentRows v i = 0 ↔ v.2.2 = P.lateral i v :=
  sub_eq_zero

/-- Bundled affine MM10 tangent catalogue model on a physical
`QuadrupleGraphPatch A q c`: packages the invertible row equivalence `rowEquiv`,
rank certificate `Ranked`, positive-chamber catalogue `ModelChart` with moduli
`1 < m`, `0 < r`, positive height speed `0 < speed`, label permutation, and
nonzero sheet scales (Paper F l.596–601; Bar-Natan Fig. 12). -/
structure QuadrupleTangentModelPackage
    {A : FlagFamily M} {q : A.multiple 4} {c : ℝ}
    (P : FlagFamily.QuadrupleGraphPatch A q c) where
  /-- Linear equivalence realizing `P.tangentRows`. -/
  rowEquiv : Space ≃ₗ[ℝ] Rows
  /-- Pointwise agreement with `P.tangentRows`. -/
  rowEquiv_eq : ∀ v : Space, rowEquiv v = P.tangentRows v
  /-- Rank-safe triple and still-pair tangent certificate. -/
  ranked : Ranked rowEquiv outerRef heightRef
  /-- Positive-chamber affine MM10 catalogue chart normalizing all four sheets. -/
  modelChart : ModelChart rowEquiv outerRef heightRef

/-- Every `QuadrupleGraphPatch A q c` at a generic quadruple `q` on
`[0, 1] × A.core` canonically admits a `QuadrupleTangentModelPackage`. -/
theorem QuadrupleTangentModelPackage.exists_of_patch
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {q : A.multiple 4} {c : ℝ}
    (P : FlagFamily.QuadrupleGraphPatch A q c) (hA : FlagGeneric A)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ A.core) :
    Nonempty (QuadrupleTangentModelPackage P) := by
  obtain ⟨F, hF, ⟨mc⟩⟩ := P.exists_tangent_model hA hs hc
  exact ⟨⟨F, hF, P.ranked_tangent_rows hA hs hc F hF, mc⟩⟩

/-- Positive chamber invariants extracted directly from any
`QuadrupleTangentModelPackage`. -/
theorem QuadrupleTangentModelPackage.chamber_invariants
    {A : FlagFamily M} {q : A.multiple 4} {c : ℝ}
    {P : FlagFamily.QuadrupleGraphPatch A q c} (T : QuadrupleTangentModelPackage P) :
    1 < T.modelChart.m ∧ 0 < T.modelChart.r ∧ 0 < T.modelChart.speed ∧
      (∀ i : Fin 4, T.modelChart.scale i ≠ 0) ∧
      (∀ z : Space, (T.modelChart.chart z).1.1 = outerRef z) ∧
      (∀ z : Space, (T.modelChart.chart z).1.2 =
        T.modelChart.speed * (heightRef z - T.modelChart.shift * outerRef z)) ∧
      (∀ z : Space, ∀ i : Fin 4,
        heightSlopeEquation T.modelChart.m T.modelChart.r
          (T.modelChart.chart z).1.1 (T.modelChart.chart z).1.2 i
          (T.modelChart.chart z).2 =
          T.modelChart.scale i * P.tangentRows z (T.modelChart.labels i)) := by
  refine ⟨T.modelChart.chamber.1, T.modelChart.chamber.2, T.modelChart.increasing,
    T.modelChart.nonzero, T.modelChart.time_eq, T.modelChart.height_eq, fun z i => ?_⟩
  simpa only [T.rowEquiv_eq] using T.modelChart.equations z i

/-- Physical quadruple tangent model existence: every generic quadruple
`q : A.multiple 4` on `[0, 1] × A.core` yields a common braid slope `c`,
`QuadrupleGraphPatch A q c`, and `QuadrupleTangentModelPackage`. -/
theorem QuadrupleTangentModelPackage.exists_physical
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (hA : FlagGeneric A) (q : A.multiple 4)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ A.core) :
    ∃ (c : ℝ) (P : FlagFamily.QuadrupleGraphPatch A q c),
      Nonempty (QuadrupleTangentModelPackage P) := by
  obtain ⟨c, P, F, hF, ⟨mc⟩⟩ :=
    FlagFamily.QuadrupleGraphPatch.exists_physical_tangent_model hA q hs hc
  exact ⟨c, P, ⟨⟨F, hF, P.ranked_tangent_rows hA hs hc F hF, mc⟩⟩⟩

end QuadrupleTangentModel

end QuadrupleBraidCutsDeformationTangent

/-! ### Section 5: Master Flag Quadruple & Branch Charts Unifying Assembly -/

section MasterAssembly

open ExceptionalGraphDeformation ExceptionalQuadruple ExceptionalQuadruple.Tangent
open MixedGraph ProjectionDividedDifference

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Complete unified suite at a generic quadruple `q : A.multiple 4` inside a
prescribed deformation neighborhood `U ∋ 0`: simultaneously unites all seven
quadruple leaves (`FlagGeneric`, `FlagQuadrupleCharts`, `FlagQuadrupleAxis`,
`FlagBraidSourceCharts`, `FlagQuadrupleCuts`, `FlagQuadrupleGraphDeformation`,
and `FlagQuadrupleTangentModel`) on ONE coherent `QuadrupleGraphPatch`
(Paper F l.587–601; Bar-Natan Fig. 12). -/
structure QuadrupleCompleteSuite (A : FlagFamily M) (q : A.multiple 4)
    (U : Set (ℝ × FlagSourcePlane)) where
  /-- Compactly supported tangent graph deformation, centered open manifold
  charts for all four sheets, unique-triple window, and depth-order
  preservation. -/
  deformation : QuadrupleGraphDeformationPackage A q U
  /-- Positive-chamber affine MM10 tangent catalogue model on the exact same
  `QuadrupleGraphPatch`. -/
  tangentModel : QuadrupleTangentModelPackage deformation.patch
  /-- Four smooth side triple tracks with pairwise distinct punctured heights
  and interleaved 5-cut R3 level sequences. -/
  sideCuts : QuadrupleSideCutsPackage A q
  /-- Smooth fixed-time triple graph package for every 3-sheet sub-embedding. -/
  tripleGraphs : ∀ e : Fin 3 ↪ Fin 4,
    RegularTripleGraphPackage A (multiplePullback A e q)
  /-- Local crossing-uniqueness package for every 2-sheet sub-embedding. -/
  pairUniqueness : ∀ e : Fin 2 ↪ Fin 4,
    StillPairUniquenessPackage A q.val.1 (q.val.2 ∘ e)

/-- Existence of `QuadrupleCompleteSuite`: given a `FlagGeneric A` family in a Hausdorff smooth
surface, a quadruple `q : A.multiple 4` on `[0, 1] × A.core`, and an open neighborhood `U ∋ 0`,
constructs the seven-module MM10 quadruple suite. -/
theorem QuadrupleCompleteSuite.exists_of_flagGeneric
    [T2Space M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (hA : FlagGeneric A) (q : A.multiple 4)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ A.core)
    {U : Set (ℝ × FlagSourcePlane)} (hU : IsOpen U) (hU0 : (0 : ℝ × FlagSourcePlane) ∈ U) :
    Nonempty (QuadrupleCompleteSuite A q U) := by
  obtain ⟨D⟩ := QuadrupleGraphDeformationPackage.exists_of_flagGeneric hA q hs hc hU hU0
  obtain ⟨T⟩ := QuadrupleTangentModelPackage.exists_of_patch D.patch hA hs hc
  obtain ⟨S⟩ := QuadrupleSideCutsPackage.exists_of_flagGeneric hA q hs hc
  let tg : ∀ e : Fin 3 ↪ Fin 4, RegularTripleGraphPackage A (multiplePullback A e q) :=
    fun e => (RegularTripleGraphPackage.exists_of_regular (multiplePullback A e q)
      (hA.quadruple_triple_regular q hs hc e)).some
  let pu : ∀ e : Fin 2 ↪ Fin 4, StillPairUniquenessPackage A q.val.1 (q.val.2 ∘ e) :=
    fun e => StillPairUniquenessPackage.of_transverse (hA.quadruple_still_transverse q hs hc e)
  exact ⟨⟨D, T, S, tg, pu⟩⟩

/-- Complete local branch suite at a projection branch `(s, p)` on
`[0, 1] × A.core` of a `FlagGeneric A` family: unifies `FlagGeneric`,
`FlagAdaptedSource`, `FlagDiagonalFiniteness`, and `FlagBranchReduction`
(Paper F l.587–601; S8 §§3, 5; T4). -/
structure BranchLocalSuite (A : FlagFamily M) (s : ℝ) (p : M) where
  /-- Branch singularity certificate. -/
  isBranch : A.IsBranch s p
  /-- Adapted source chart using a regular projected scalar functional & depth. -/
  adaptedSource : AdaptedBranchSourcePackage A s p
  /-- Resolved signed-and-reduced branch chart on `closure (A.multiple 2)`. -/
  branchChart : FlagBranchChart A s p
  /-- Local B0/B1/B2 diagonal-exception excision certificate. -/
  excision : BranchExceptionExcisionPackage branchChart.reduced
  /-- Agreement of both sheets' heights with `branchChart.reduced.height` near `0`. -/
  both_sheets_height : ∀ᶠ z : FlagSourcePlane in 𝓝 0,
    branchChart.signed.height A 0 z = branchChart.reduced.height (z.1, z.2 ^ 2) ∧
    branchChart.signed.height A 1 z = branchChart.reduced.height (z.1, z.2 ^ 2)
  /-- Optional height–depth global spatial graph whenever height is regular at `(s, p)`. -/
  heightDepthGraph : ¬ A.IsHeightCritical s p → Nonempty (HeightDepthBranchGraphPackage A s p)

/-- Existence of `BranchLocalSuite` given `FlagGeneric A` at any projection branch `(s, p)` on
`[0, 1] × A.core`. -/
theorem BranchLocalSuite.exists_of_flagGeneric
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (hA : FlagGeneric A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {p : M} (hp : p ∈ A.core) (hb : A.IsBranch s p) :
    Nonempty (BranchLocalSuite A s p) := by
  obtain ⟨AS⟩ := AdaptedBranchSourcePackage.exists_of_branch A hb
  obtain ⟨b⟩ := hA.branch_charts s hs p hp hb
  exact ⟨⟨hb, AS, b, FlagGeneric.branchExceptionExcision hA hs hp b,
    flagBranchChart_eventually_both_sheets_height b,
    fun hnh => HeightDepthBranchGraphPackage.exists_of_regularHeightBranch A hb hnh⟩⟩

/-- Suite 1 — Branch Collisions, Squared Separation, Implicit Charts & Diagonal Excision:
given `hA : FlagGeneric A`, combines `FlagGeneric`, `FlagAdaptedSource`,
`FlagDiagonalFiniteness`, `FlagSquaredSeparation`, `FlagImplicitBranch`, and
`FlagBranchReduction` (Paper F l.587–601; S8 §§3, 5; T4). -/
theorem flagship_branch_collision_and_resolution_synthesis
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (hA : FlagGeneric A) :
    (∀ {k : ℕ} {q : ℝ × (Fin k → M)}, q ∈ closure (A.multiple k) →
      q.1 ∈ Icc (0 : ℝ) 1 → ∀ {i j : Fin k}, i ≠ j → q.2 i = q.2 j →
      q.2 i ∈ A.core → Nonempty (BranchLocalSuite A q.1 (q.2 i))) ∧
    (∀ {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {g : P × ℝ → W}, ContDiff ℝ ∞ g → (∀ p u, g (p, -u) = g (p, u)) →
      Nonempty (SquaredSeparationExtensionPackage g)) ∧
    (∀ {f : ((ℝ × ℝ) × ℝ) → ℝ × ℝ}, ContDiff ℝ ∞ f →
      ∀ {a : (ℝ × ℝ) × ℝ}, fderiv ℝ f a (0, 1) = 0 →
      Surjective (fderiv ℝ (fun b => fderiv ℝ f b (0, 1)) a) →
      Nonempty (NormalizedBranchResolutionPackage f a)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k q hq hs i j hij hcol hcore
    have hb : A.IsBranch q.1 (q.2 i) :=
      A.isBranch_of_mem_closure_multiple_of_collision hq hij hcol
    exact BranchLocalSuite.exists_of_flagGeneric hA hs hcore hb
  · intro P W _ _ _ _ _ g hg heven
    exact SquaredSeparationExtensionPackage.exists_of_even hg heven
  · intro f hf a hzero hreg
    exact NormalizedBranchResolutionPackage.exists_of_regular hf hzero hreg

/-- Suite 2 — MM8 Branch-Through-Sheet & Shear-Slope Synthesis: given `hA : FlagGeneric A`,
combines `FlagGeneric`, `FlagAdaptedSource`, `FlagDiagonalFiniteness`, `FlagSquaredSeparation`,
`FlagBranchReduction`, and `FlagMixedBranch` (Paper F l.587–601; S8 l.158). -/
theorem flagship_mm8_branch_through_sheet_synthesis
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (hA : FlagGeneric A) :
    (∀ {s : ℝ} {p q : M}, s ∈ Icc (0 : ℝ) 1 → p ∈ A.core → q ∈ A.core →
      p ≠ q → A.IsBranch s p → ¬ A.IsBranch s q → A.projection s p = A.projection s q →
      Nonempty (HeightDepthBranchGraphPackage A s p) ∧
      ∃ b : FlagBranchChart A s p,
        BranchExceptionExcisionPackage b.reduced ∧
        Nonempty (MM8TripleCurvePackage b q) ∧
        (s, ![p, p, q]) ∈ closure (A.multiple 3) ∧
        A.IsTransverseHeightBranch s p ∧
        A.IsRegularMultipleAtTime s ![p, q]) ∧
    (∀ {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (L : (ℝ × P) ≃L[ℝ] W) (inward : W) (read : P →L[ℝ] ℝ),
      read (L.symm (-inward)).2 = 1 → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε : ℝ, |ε| < δ ∧
        ((((ε • read).shearEquiv.trans L).symm (-inward)).1 ≠ 0)) := by
  refine ⟨?_, ?_⟩
  · intro s p q hs hp hq hpq hb hqb hProj
    obtain ⟨hG, b, hex, ⟨T⟩, hwhit, hreg⟩ :=
      FlagGeneric.exists_mm8_complete_package hA hs hp hq hpq hb hqb hProj
    exact ⟨hG, b, hex, ⟨T⟩, T.center_mem_closure_multiple3, hwhit, hreg⟩
  · intro P W _ _ _ _ L inward read hread δ hδ
    obtain ⟨ε, hε, _, hslope⟩ := exists_small_shear_nonzero_slope L inward read hread hδ
    exact ⟨ε, hε, hslope⟩

/-- Suite 3 — Morse–Sheet Isolation, Compact Finiteness, Mixed Graph Density & Fixed-Time
Multisheet Charts: given `hA : FlagGeneric A` on a Hausdorff smooth surface, combines
`FlagGeneric`, `FlagDiagonalFiniteness`, `FlagMorseSheet`, `FlagMixedGraphDensity`, and
`FlagQuadrupleCharts` (Paper F l.587–601; MM14/15). -/
theorem flagship_morse_sheet_and_mixed_density_synthesis
    [T2Space M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (hA : FlagGeneric A) :
    IsClosed A.morseSheetIncidence ∧
    (∀ (q : A.multiple 2), q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) →
      A.IsHeightCritical q.val.1 (q.val.2 0) → MorseSheetIsolationPackage A q) ∧
    (∀ {K : Set (ℝ × (Fin 2 → M))}, IsCompact K →
      (∀ q ∈ K, q.1 ∈ Icc (0 : ℝ) 1 ∧ Injective q.2 ∧ ∀ i, q.2 i ∈ A.core) →
      (K ∩ A.morseSheetIncidence).Finite) ∧
    (∀ {H : SheetParameters → ℝ} {ε : ℝ}, ContDiff ℝ ∞ H →
      0 < ε → Nonempty (MixedGraphDensityPackage H ε)) ∧
    (∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → a < b →
      ∃ s ∈ Ioo a b, RegularFlagSlice A s ∧
        (∀ q : A.multiple 3, q.val.1 = s → (∀ i, q.val.2 i ∈ A.core) →
          Nonempty (RegularTripleGraphPackage A q))) := by
  refine ⟨A.isClosed_morseSheetIncidence,
    fun q hs hc hcrit => FlagGeneric.morseSheetIsolation hA q hs hc hcrit,
    fun hK hsub => FlagGeneric.finite_morseSheetIncidence_on_compact hA hK hsub,
    fun hH hε => MixedGraphDensityPackage.exists_of_pos hH hε, ?_⟩
  intro a b ha hb hab
  obtain ⟨s, hs, hreg⟩ := exists_regularFlagSlice_in_Ioo hA ha hb hab
  exact ⟨s, hs, hreg, fun q hq hc =>
    (regularFlagSlice_multisheet_charts_suite hreg).2 q hq hc |>.2.2⟩

/-- Suite 4 — MM10 Quadruple Geometry Synthesis: given `hA : FlagGeneric A`, a quadruple `q` on
`[0, 1] × A.core`, an open neighborhood `U ∋ 0`, a height interval `(lo, hi)`, and `0 < ε`,
combines `FlagGeneric`, `FlagQuadrupleCharts`, `FlagQuadrupleAxis`, `FlagBraidSourceCharts`,
`FlagQuadrupleCuts`, `FlagQuadrupleGraphDeformation`, and `FlagQuadrupleTangentModel`
(Paper F l.587–601; Bar-Natan Fig. 12). -/
theorem flagship_quadruple_complete_synthesis
    [T2Space M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (hA : FlagGeneric A) (q : A.multiple 4)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ A.core)
    {U : Set (ℝ × FlagSourcePlane)} (hU : IsOpen U) (hU0 : (0 : ℝ × FlagSourcePlane) ∈ U)
    {lo hi : ℝ} (hpad : A.height q.val.1 (q.val.2 0) ∈ Ioo lo hi)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : QuadrupleCompleteSuite A q U) (tMinus tPlus : ℝ),
      1 < S.tangentModel.modelChart.m ∧
      0 < S.tangentModel.modelChart.r ∧
      0 < S.tangentModel.modelChart.speed ∧
      (∀ i : Fin 4, S.tangentModel.modelChart.scale i ≠ 0) ∧
      tMinus ∈ Ioo (q.val.1 - ε) q.val.1 ∧
      tPlus ∈ Ioo q.val.1 (q.val.1 + ε) ∧
      (∃ (σ : Equiv.Perm (Fin 4)) (cut : Fin 5 → ℝ),
        StrictMono cut ∧ (∀ k, cut k ∈ Ioo lo hi) ∧
        ∀ i, S.sideCuts.tracks.height (σ i) tMinus ∈ Ioo (cut i.castSucc) (cut i.succ)) ∧
      (∃ (σ : Equiv.Perm (Fin 4)) (cut : Fin 5 → ℝ),
        StrictMono cut ∧ (∀ k, cut k ∈ Ioo lo hi) ∧
        ∀ i, S.sideCuts.tracks.height (σ i) tPlus ∈ Ioo (cut i.castSucc) (cut i.succ)) := by
  obtain ⟨S⟩ := QuadrupleCompleteSuite.exists_of_flagGeneric hA q hs hc hU hU0
  obtain ⟨tM, tP, htM, htP, hcM, hcP⟩ := S.sideCuts.exists_before_after_cuts hpad hε
  have hinv := S.tangentModel.chamber_invariants
  exact ⟨S, tM, tP, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, htM, htP, hcM, hcP⟩

/-- Top-level master bundle unifying all fifteen `ExoticS4.Lib.Movie.Flag*`
leaves for a `FlagGeneric A` smooth family on a Hausdorff surface `M`:
packages exceptional taxonomy & nonexceptional slice density, branch collision
& excision suites, squared-separation & implicit normalized branch resolutions,
MM8 branch-through-sheet triple curves, Morse–sheet isolation & mixed graph
density, and the complete seven-leaf MM10 quadruple suite
(Paper F l.578–601; Bar-Natan Figs. 11–13; S8 §§3, 5; T4). -/
structure MasterFlagQuadrupleBranchChartsBundle (A : FlagFamily M) : Prop where
  /-- Bijective indexing of the 15 local Bar-Natan movie moves MM1–MM15 plus
  the unique global `distantExchange`. -/
  exceptional_taxonomy :
    Injective ExceptionalKind.movieMove ∧
    (∀ k : ExceptionalKind, k.movieMove = none ↔ k = .distantExchange) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 15 → ∃! k : ExceptionalKind, k.movieMove = some n)
  /-- Finiteness of exceptional times and density of regular slices on `[0, 1]`. -/
  regular_slice_density :
    (range (fun q : ExceptionalPoint A => q.parameter)).Finite ∧
    (∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → a < b → ∃ s ∈ Ioo a b, RegularFlagSlice A s)
  /-- Every colliding limit point in `closure (A.multiple k)` over `[0, 1] × A.core`
  admits a complete `BranchLocalSuite`. -/
  branch_collision_suite :
    ∀ {k : ℕ} {q : ℝ × (Fin k → M)}, q ∈ closure (A.multiple k) →
      q.1 ∈ Icc (0 : ℝ) 1 → ∀ {i j : Fin k}, i ≠ j → q.2 i = q.2 j →
      q.2 i ∈ A.core → Nonempty (BranchLocalSuite A q.1 (q.2 i))
  /-- Smooth global squared-separation Seeley extension for all even maps, and
  normalized branch resolution for all regular singular normalized projections. -/
  squared_and_implicit_resolution :
    (∀ {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {g : P × ℝ → W}, ContDiff ℝ ∞ g → (∀ p u, g (p, -u) = g (p, u)) →
      Nonempty (SquaredSeparationExtensionPackage g)) ∧
    (∀ {f : ((ℝ × ℝ) × ℝ) → ℝ × ℝ}, ContDiff ℝ ∞ f →
      ∀ {a : (ℝ × ℝ) × ℝ}, fderiv ℝ f a (0, 1) = 0 →
      Surjective (fderiv ℝ (fun b => fderiv ℝ f b (0, 1)) a) →
      Nonempty (NormalizedBranchResolutionPackage f a))
  /-- Every branch-through-sheet collision on `[0, 1] × A.core` yields an MM8
  height–depth graph, branch chart, diagonal excision, and actual triple curve
  entering `A.multiple 3`. -/
  mm8_triple_curves :
    ∀ {s : ℝ} {p q : M}, s ∈ Icc (0 : ℝ) 1 → p ∈ A.core → q ∈ A.core →
      p ≠ q → A.IsBranch s p → ¬ A.IsBranch s q → A.projection s p = A.projection s q →
      Nonempty (HeightDepthBranchGraphPackage A s p) ∧
      ∃ b : FlagBranchChart A s p,
        BranchExceptionExcisionPackage b.reduced ∧
        Nonempty (MM8TripleCurvePackage b q)
  /-- Closedness, local isolation, and compact distinct-pair finiteness of
  Morse–sheet passages together with arbitrarily small generic `MixedGraph`
  height-tilt perturbations. -/
  morse_sheet_and_density :
    IsClosed A.morseSheetIncidence ∧
    (∀ (q : A.multiple 2), q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) →
      A.IsHeightCritical q.val.1 (q.val.2 0) → MorseSheetIsolationPackage A q) ∧
    (∀ {K : Set (ℝ × (Fin 2 → M))}, IsCompact K →
      (∀ q ∈ K, q.1 ∈ Icc (0 : ℝ) 1 ∧ Injective q.2 ∧ ∀ i, q.2 i ∈ A.core) →
      (K ∩ A.morseSheetIncidence).Finite) ∧
    (∀ {H : SheetParameters → ℝ} {ε : ℝ}, ContDiff ℝ ∞ H →
      0 < ε → Nonempty (MixedGraphDensityPackage H ε))
  /-- Complete seven-leaf MM10 quadruple suite at every quadruple on
  `[0, 1] × A.core` and every open deformation neighborhood `U ∋ 0`. -/
  quadruple_complete_suites :
    ∀ (q : A.multiple 4) {U : Set (ℝ × FlagSourcePlane)},
      q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) →
      IsOpen U → (0 : ℝ × FlagSourcePlane) ∈ U →
        Nonempty (QuadrupleCompleteSuite A q U)
  /-- Global 5-sheet exclusion on `[0, 1] × A.core` for all `k ≥ 5`. -/
  five_sheet_exclusion :
    ∀ {k : ℕ}, 5 ≤ k → ∀ q : A.multiple k, q.val.1 ∈ Icc (0 : ℝ) 1 →
      ¬ ∀ i, q.val.2 i ∈ A.core

/-- Combined summary theorem: given `hA : FlagGeneric A` on a Hausdorff smooth surface,
constructs `MasterFlagQuadrupleBranchChartsBundle A`
(Paper F l.578–601; Bar-Natan Figs. 11–13; S8 §§3, 5; T4). -/
theorem master_flag_quadruple_branch_charts_unification
    [T2Space M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} (hA : FlagGeneric A) :
    MasterFlagQuadrupleBranchChartsBundle A where
  exceptional_taxonomy :=
    ⟨movieMove_injective, movieMove_eq_none_iff,
      fun _ h1 h15 => existsUnique_exceptionalKind_of_movieMove h1 h15⟩
  regular_slice_density :=
    ⟨finite_exceptional_times hA, fun ha hb hab => exists_regularFlagSlice_in_Ioo hA ha hb hab⟩
  branch_collision_suite := (flagship_branch_collision_and_resolution_synthesis hA).1
  squared_and_implicit_resolution :=
    ⟨(flagship_branch_collision_and_resolution_synthesis hA).2.1,
      (flagship_branch_collision_and_resolution_synthesis hA).2.2⟩
  mm8_triple_curves := fun hs hp hq hpq hb hqb hProj => by
    obtain ⟨hG, b, hex, hT, _, _⟩ :=
      FlagGeneric.exists_mm8_complete_package hA hs hp hq hpq hb hqb hProj
    exact ⟨hG, b, hex, hT⟩
  morse_sheet_and_density :=
    let hM := flagship_morse_sheet_and_mixed_density_synthesis hA
    ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1⟩
  quadruple_complete_suites := fun q {_U} hs hc hU hU0 =>
    QuadrupleCompleteSuite.exists_of_flagGeneric hA q hs hc hU hU0
  five_sheet_exclusion := fun hk q hs => no_multiple_of_five_le hA hk q hs

end MasterAssembly

end ExoticS4.Lib.Movie.FlagQuadrupleBranchChartsAssembly
