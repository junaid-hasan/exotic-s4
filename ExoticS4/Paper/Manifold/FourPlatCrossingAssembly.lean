/-
Four-plat crossing exterior π₁, overlap free groups, meridian whiskers,
cover presentation, exterior longitude marking, and retained Table 1 core homology.
-/
import ExoticS4.Paper.Manifold.FourPlatChartPi1
import ExoticS4.Paper.Manifold.FourPlatCoverPresentation
import ExoticS4.Paper.Manifold.FourPlatCrossingAnnularConjugation
import ExoticS4.Paper.Manifold.FourPlatCrossingArcs
import ExoticS4.Paper.Manifold.FourPlatCrossingOutsideAccess
import ExoticS4.Paper.Manifold.FourPlatCrossingOverlapGroups
import ExoticS4.Paper.Manifold.FourPlatExteriorMarking
import ExoticS4.Paper.Manifold.FourPlatLowerSideSweep
import ExoticS4.Paper.Manifold.DrilledBarRetainedPerimeter
import ExoticS4.Paper.Manifold.TableOneIndependence

/-!
# Four-plat crossing assembly and retained core homology (Paper X §2, C6)

This file assembles the geometric-algebraic crossing-cover pipeline of Paper X Section 2
(X l.451–963, l.1034–1039) into four cohesive packages and a top-level assembly record:

1. **Chart-to-sphere π₁ & crossing overlap free-group package (`FourPlatOverlapPackage`)**:
   Promotes `chartIntoSphereComplement_pi1_bijective` to explicit `FundamentalGroup` and
   `PathGroup` isomorphisms (`chartPi1Equiv`, `chartPathGroupEquiv`,
   `chartPathGroupEquivAtParallel`), records the rank-2 / rank-3 free groups of the inside and
   outside crossing overlaps (`CrossingOverlap.insideGroup`, `CrossingOverlap.outsideGroup`),
   the rank-2 free groups of the upper and lower crossing halves, and the untwisted annular
   access conjugation law (`roundBasedViaRadial_freeBasis_upper`,
   `roundBasedViaRadial_freeBasis_lower`).

2. **Crossing arcs, outside meridian whiskers & lower-side sweep (`FourPlatMeridianTransport`)**:
   Connects the upper/lower normal semicircles (`crossingUpperArc`, `crossingLowerArc`) through
   `chartPathGroupEquivAtParallel` to `capCrossingMeridian`, evaluates the positive-strand
   outside meridian whiskers (`OutsideMeridianAccess`, `outsideAnnularSpoke`) in the round
   crossing halves — proving that the native inner positive meridian whiskered across the
   supporting annulus equals the annularly conjugated word `roundBasedViaRadial b true` — and
   combines `lowerSide_transport` with `lowerSideCap_product` across all crossing heights.

3. **Eliminated crossing-cover presentation & exterior longitude marking
   (`FourPlatExteriorPresentation`)**:
   Composes `crossingCoverWordsEquiv` with `straightLowerEquivLink` to produce
   `crossingCoverEquivLink : PresentedGroup crossingCoverRelators ≃* LinkGroup`, evaluates it
   on all retained and eliminated generators and on the crossing-disk longitude, computes the
   kernel of `retainedLinkHom`, and bridges `capExteriorRead_longitude` with any calibrated
   reading of the three upper generators.

4. **Retained bar-03 perimeter & Table 1 core homology independence
   (`RetainedCoreHomologyBridge`)**:
   Assembles the global dual winding isomorphism `coreWindingCoords = tableOneCoreBasis.symm`
   on `OSpaceH1`, verifies `ℤ`-linear independence and all ten Table 1 core loop coordinates,
   and packages the positive-longitude bar-03 perimeter calibration of
   `DrilledBarRetainedPerimeter`.
-/

set_option autoImplicit false

noncomputable section

open Set Topology Metric TauCeti
open OAI.AlgebraicTopology.VanKampen
open scoped unitInterval commutatorElement OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.Satellite.FourPlat

/-! ### Part 1: Chart-to-sphere π₁ & crossing overlap free-group package -/

/-- Group isomorphism `π₁(ChartLinkComplement, x) ≃* π₁(LinkComplement, chart x)` induced by
inverse stereographic inclusion (X l.947–955). -/
def chartPi1Equiv (x : ChartLinkComplement) :
    FundamentalGroup ChartLinkComplement x ≃*
      FundamentalGroup LinkComplement (chartIntoSphereComplement x) :=
  MulEquiv.ofBijective (FundamentalGroup.map chartIntoSphereComplement x)
    (chartIntoSphereComplement_pi1_bijective x)

/-- `chartPi1Equiv` acts by the inclusion-induced homomorphism on `FundamentalGroup`. -/
theorem chartPi1Equiv_apply (x : ChartLinkComplement)
    (g : FundamentalGroup ChartLinkComplement x) :
    chartPi1Equiv x g = FundamentalGroup.map chartIntoSphereComplement x g := rfl

/-- Path-order fundamental group isomorphism induced by the chart inclusion into the full
spherical link complement (X l.947–955). -/
def chartPathGroupEquiv (x : ChartLinkComplement) :
    PathGroup ChartLinkComplement x ≃*
      PathGroup LinkComplement (chartIntoSphereComplement x) :=
  (chartPi1Equiv x).op

/-- `chartPathGroupEquiv` agrees with `PathGroup.map chartIntoSphereComplement`. -/
theorem chartPathGroupEquiv_apply (x : ChartLinkComplement)
    (g : PathGroup ChartLinkComplement x) :
    chartPathGroupEquiv x g = PathGroup.map chartIntoSphereComplement x g := rfl

/-- `chartPathGroupEquiv` sends the class of a chart loop to its mapped spherical loop. -/
theorem chartPathGroupEquiv_pathClass (x : ChartLinkComplement) (γ : Path x x) :
    chartPathGroupEquiv x (pathClass γ) =
      pathClass (γ.map chartIntoSphereComplement.continuous) := by
  rw [chartPathGroupEquiv_apply, PathGroup.map_pathClass]

private theorem fundamentalGroup_mapOfEq_bijective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} {x : X} {y : Y} (h : f x = y)
    (hb : Function.Bijective (FundamentalGroup.map f x)) :
    Function.Bijective (FundamentalGroup.mapOfEq f h) := by
  subst h
  simpa only [FundamentalGroup.mapOfEq_rfl] using hb

/-- Path-order fundamental group isomorphism from the plotted chart at the inside crossing
marking to the spherical link complement at `crossingParallelBase` (X l.947–955). -/
def chartPathGroupEquivAtParallel :
    PathGroup ChartLinkComplement (crossingMark true) ≃*
      PathGroup LinkComplement crossingParallelBase :=
  MulEquiv.ofBijective
    (PathGroup.mapOfEq chartIntoSphereComplement crossingInsideMark_sphere)
    (by
      have hbi := fundamentalGroup_mapOfEq_bijective crossingInsideMark_sphere
        (chartIntoSphereComplement_pi1_bijective (crossingMark true))
      constructor
      · intro a b hab
        apply MulOpposite.unop_injective
        exact hbi.1 (congrArg MulOpposite.unop hab)
      · intro y
        obtain ⟨x, hx⟩ := hbi.2 y.unop
        exact ⟨MulOpposite.op x, congrArg MulOpposite.op hx⟩)

/-- `chartPathGroupEquivAtParallel` agrees with `PathGroup.mapOfEq`. -/
theorem chartPathGroupEquivAtParallel_apply
    (g : PathGroup ChartLinkComplement (crossingMark true)) :
    chartPathGroupEquivAtParallel g =
      PathGroup.mapOfEq chartIntoSphereComplement crossingInsideMark_sphere g := rfl

/-- In the upper round crossing half, changing from original to untwisted radial access
conjugates by two negative inner turns `u⁻¹ * u⁻¹` with `u = g₀ * g₁⁻¹`. -/
theorem roundBasedViaRadial_upper_word (h : CrossingOverlap.Height)
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed true h.val)
    (l : Arrow (CrossingOverlap.roundStar true).center
      (CrossingOverlap.roundOuterBase true h hh))
    (z : Arrow (CrossingOverlap.roundSliceLevel true h hh
        (CrossingOverlap.sliceAnnularPoint h (1, 1)))
      (CrossingOverlap.roundSliceLevel true h hh
        (CrossingOverlap.sliceAnnularPoint h (1, 1)))) :
    let u : Loops (CrossingOverlap.roundHalf true) (CrossingOverlap.roundHalfMark true 2) :=
      (CrossingOverlap.roundStar true).stableLetter () 0 *
        ((CrossingOverlap.roundStar true).stableLetter () 1)⁻¹
    CrossingOverlap.roundBasedViaRadial true true h hh l z =
      u⁻¹ * u⁻¹ * CrossingOverlap.roundBasedViaRadial true false h hh l z * u * u := by
  simpa only [ite_true] using CrossingOverlap.roundBasedViaRadial_change true h hh l z

/-- In the lower round crossing half, changing from original to untwisted radial access leaves
every based loop unchanged because the inner annular turn is trivial there. -/
theorem roundBasedViaRadial_lower_eq (h : CrossingOverlap.Height)
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed false h.val)
    (l : Arrow (CrossingOverlap.roundStar false).center
      (CrossingOverlap.roundOuterBase false h hh))
    (z : Arrow (CrossingOverlap.roundSliceLevel false h hh
        (CrossingOverlap.sliceAnnularPoint h (1, 1)))
      (CrossingOverlap.roundSliceLevel false h hh
        (CrossingOverlap.sliceAnnularPoint h (1, 1)))) :
    CrossingOverlap.roundBasedViaRadial false true h hh l z =
      CrossingOverlap.roundBasedViaRadial false false h hh l z := by
  simpa only [Bool.false_eq_true, ite_false] using
    CrossingOverlap.roundBasedViaRadial_change false h hh l z

/-- Under any marked rank-2 free basis of the upper round crossing half, switching to untwisted
radial access conjugates by `((g₀ * g₁⁻¹)⁻¹)² = (g₁ * g₀⁻¹)²`. -/
theorem roundBasedViaRadial_freeBasis_upper
    (e : Loops (CrossingOverlap.roundHalf true) (CrossingOverlap.roundHalfMark true 2) ≃*
      FreeGroup (Fin 2))
    (he : ∀ i : Fin 2, e ((CrossingOverlap.roundStar true).stableLetter () i.castSucc) =
      FreeGroup.of i)
    (h : CrossingOverlap.Height)
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed true h.val)
    (l : Arrow (CrossingOverlap.roundStar true).center
      (CrossingOverlap.roundOuterBase true h hh))
    (z : Arrow (CrossingOverlap.roundSliceLevel true h hh
        (CrossingOverlap.sliceAnnularPoint h (1, 1)))
      (CrossingOverlap.roundSliceLevel true h hh
        (CrossingOverlap.sliceAnnularPoint h (1, 1)))) :
    let w : FreeGroup (Fin 2) := FreeGroup.of 0 * (FreeGroup.of 1)⁻¹
    e (CrossingOverlap.roundBasedViaRadial true true h hh l z) =
      w⁻¹ * w⁻¹ * e (CrossingOverlap.roundBasedViaRadial true false h hh l z) * w * w := by
  dsimp only
  rw [roundBasedViaRadial_upper_word h hh l z]
  let g₀ : Loops (CrossingOverlap.roundHalf true) (CrossingOverlap.roundHalfMark true 2) :=
    (CrossingOverlap.roundStar true).stableLetter () 0
  let g₁ : Loops (CrossingOverlap.roundHalf true) (CrossingOverlap.roundHalfMark true 2) :=
    (CrossingOverlap.roundStar true).stableLetter () 1
  have h0 : e g₀ = FreeGroup.of 0 := he 0
  have h1 : e g₁ = FreeGroup.of 1 := he 1
  change e ((g₀ * g₁⁻¹)⁻¹ * (g₀ * g₁⁻¹)⁻¹ *
      CrossingOverlap.roundBasedViaRadial true false h hh l z * (g₀ * g₁⁻¹) * (g₀ * g₁⁻¹)) = _
  rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_mul, map_inv, h0, h1]

/-- Under any marked rank-2 free basis of the lower round crossing half, switching to untwisted
radial access preserves the free-group word identically. -/
theorem roundBasedViaRadial_freeBasis_lower
    (e : Loops (CrossingOverlap.roundHalf false) (CrossingOverlap.roundHalfMark false 2) ≃*
      FreeGroup (Fin 2))
    (h : CrossingOverlap.Height)
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed false h.val)
    (l : Arrow (CrossingOverlap.roundStar false).center
      (CrossingOverlap.roundOuterBase false h hh))
    (z : Arrow (CrossingOverlap.roundSliceLevel false h hh
        (CrossingOverlap.sliceAnnularPoint h (1, 1)))
      (CrossingOverlap.roundSliceLevel false h hh
        (CrossingOverlap.sliceAnnularPoint h (1, 1)))) :
    e (CrossingOverlap.roundBasedViaRadial false true h hh l z) =
      e (CrossingOverlap.roundBasedViaRadial false false h hh l z) := by
  rw [roundBasedViaRadial_lower_eq h hh l z]

/-- Unified chart-to-sphere π₁ and crossing overlap free-group package (X l.947–955):
gathers the chart-to-sphere fundamental group equivalence, the inside (rank 2) and outside
(rank 3) overlap free groups, the upper and lower crossing-half rank-2 free bases, and the
untwisted annular access conjugation law. -/
structure FourPlatOverlapPackage where
  /-- Chart-to-sphere `FundamentalGroup` isomorphism at every basepoint. -/
  chartPi1 : ∀ x : ChartLinkComplement,
    FundamentalGroup ChartLinkComplement x ≃*
      FundamentalGroup LinkComplement (chartIntoSphereComplement x)
  /-- Chart-to-sphere `PathGroup` isomorphism at the inside crossing marking. -/
  chartPathAtParallel :
    PathGroup ChartLinkComplement (crossingMark true) ≃*
      PathGroup LinkComplement crossingParallelBase
  /-- The inside and outside markings lie in separated components of the crossing overlap. -/
  marksSeparated : ¬ JoinedIn crossingOverlap (crossingMark true) (crossingMark false)
  /-- Rank-2 free group identification of the inside crossing overlap at `insideMark`. -/
  insideOverlapEquiv :
    FundamentalGroup _ CrossingOverlap.insideMark ≃* FreeGroup (Fin 2)
  /-- Rank-3 free group identification of the outside crossing overlap at `outsideMark`. -/
  outsideOverlapEquiv :
    FundamentalGroup _ CrossingOverlap.outsideMark ≃* FreeGroup (Fin 3)
  /-- Marked rank-2 free group basis for each round crossing half (`true` upper, `false` lower). -/
  roundHalfEquiv : ∀ b : Bool,
    Loops (CrossingOverlap.roundHalf b) (CrossingOverlap.roundHalfMark b 2) ≃* FreeGroup (Fin 2)
  /-- Each round crossing-half equivalence sends the two stable letters to the free basis. -/
  roundHalfEquiv_letter : ∀ (b : Bool) (i : Fin 2),
    roundHalfEquiv b ((CrossingOverlap.roundStar b).stableLetter () i.castSucc) = FreeGroup.of i
  /-- Marked rank-2 free group basis for each native crossing half. -/
  nativeSideEquiv : ∀ b : Bool,
    Loops (CrossingOverlap.coverSide b) (CrossingOverlap.nativeSideMark b) ≃* FreeGroup (Fin 2)
  /-- Each native crossing-half equivalence sends the native stable letters to the free basis. -/
  nativeSideEquiv_letter : ∀ (b : Bool) (i : Fin 2),
    nativeSideEquiv b (CrossingOverlap.nativeSideLetter b i) = FreeGroup.of i
  /-- In the upper round half, untwisted radial access conjugates by `((g₀ * g₁⁻¹)⁻¹)²`. -/
  upperAnnularConjugation : ∀ (h : CrossingOverlap.Height)
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed true h.val)
    (l : Arrow (CrossingOverlap.roundStar true).center
      (CrossingOverlap.roundOuterBase true h hh))
    (z : Arrow (CrossingOverlap.roundSliceLevel true h hh
        (CrossingOverlap.sliceAnnularPoint h (1, 1)))
      (CrossingOverlap.roundSliceLevel true h hh
        (CrossingOverlap.sliceAnnularPoint h (1, 1)))),
    let w : FreeGroup (Fin 2) := FreeGroup.of 0 * (FreeGroup.of 1)⁻¹
    roundHalfEquiv true (CrossingOverlap.roundBasedViaRadial true true h hh l z) =
      w⁻¹ * w⁻¹ *
        roundHalfEquiv true (CrossingOverlap.roundBasedViaRadial true false h hh l z) * w * w
  /-- In the lower round half, untwisted radial access preserves every based loop word. -/
  lowerAnnularInvariance : ∀ (h : CrossingOverlap.Height)
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed false h.val)
    (l : Arrow (CrossingOverlap.roundStar false).center
      (CrossingOverlap.roundOuterBase false h hh))
    (z : Arrow (CrossingOverlap.roundSliceLevel false h hh
        (CrossingOverlap.sliceAnnularPoint h (1, 1)))
      (CrossingOverlap.roundSliceLevel false h hh
        (CrossingOverlap.sliceAnnularPoint h (1, 1)))),
    roundHalfEquiv false (CrossingOverlap.roundBasedViaRadial false true h hh l z) =
      roundHalfEquiv false (CrossingOverlap.roundBasedViaRadial false false h hh l z)

/-- Canonical instance of `FourPlatOverlapPackage` constructed from `FourPlatChartPi1`,
`FourPlatCrossingOverlapGroups`, `FourPlatCrossingSideGroups`, and
`FourPlatCrossingAnnularConjugation`. -/
def FourPlatOverlapPackage.canonical : FourPlatOverlapPackage where
  chartPi1 := chartPi1Equiv
  chartPathAtParallel := chartPathGroupEquivAtParallel
  marksSeparated := crossingMark_separated
  insideOverlapEquiv := CrossingOverlap.insideGroup CrossingOverlap.insideMark
  outsideOverlapEquiv := CrossingOverlap.outsideGroup CrossingOverlap.outsideMark
  roundHalfEquiv b := (CrossingOverlap.exists_roundHalfGroup b).choose
  roundHalfEquiv_letter b := (CrossingOverlap.exists_roundHalfGroup b).choose_spec
  nativeSideEquiv b := (CrossingOverlap.exists_nativeSideGroup b).choose
  nativeSideEquiv_letter b := (CrossingOverlap.exists_nativeSideGroup b).choose_spec
  upperAnnularConjugation h hh l z :=
    roundBasedViaRadial_freeBasis_upper
      (CrossingOverlap.exists_roundHalfGroup true).choose
      (CrossingOverlap.exists_roundHalfGroup true).choose_spec h hh l z
  lowerAnnularInvariance h hh l z :=
    roundBasedViaRadial_freeBasis_lower
      (CrossingOverlap.exists_roundHalfGroup false).choose h hh l z

/-- Nonemptiness of the four-plat overlap package. -/
theorem nonempty_fourPlatOverlapPackage : Nonempty FourPlatOverlapPackage :=
  ⟨FourPlatOverlapPackage.canonical⟩

/-! ### Part 2: Crossing arcs, outside meridian whiskers & lower-side sweep -/

/-- Under `chartPathGroupEquivAtParallel`, the concatenation of the upper and lower crossing
semicircles maps to `pathClass crossingDiskMeridian` (X l.947–955). -/
theorem chartPathGroupEquivAtParallel_crossingArcs :
    chartPathGroupEquivAtParallel (pathClass (crossingUpperArc.trans crossingLowerArc)) =
      pathClass crossingDiskMeridian := by
  rw [chartPathGroupEquivAtParallel_apply, PathGroup.mapOfEq_pathClass, crossingArcs_meridian]

/-- Transporting the chart-side crossing semicircle concatenation along
`chartPathGroupEquivAtParallel` and `twistToCrossingParallel` yields `capCrossingMeridian`
(X l.947–955, l.1037–1039). -/
theorem capCrossingMeridian_of_chartArcs :
    PathGroup.conjPath twistToCrossingParallel
      (chartPathGroupEquivAtParallel (pathClass (crossingUpperArc.trans crossingLowerArc))) =
      capCrossingMeridian :=
  crossingArcs_capMeridian

private theorem sliceAnnulusRadiusSq_zero (h : CrossingOverlap.Height) :
    CrossingOverlap.sliceAnnulusRadiusSq h 0 = h.val / 2 + 7 / 16 := by
  unfold CrossingOverlap.sliceAnnulusRadiusSq
  change h.val / 2 + 7 / 16 - 0 / 16 = _
  ring

private theorem sliceAnnulusRadiusSq_one (h : CrossingOverlap.Height) :
    CrossingOverlap.sliceAnnulusRadiusSq h 1 = h.val / 2 + 3 / 8 := by
  unfold CrossingOverlap.sliceAnnulusRadiusSq
  change h.val / 2 + 7 / 16 - 1 / 16 = _
  ring

private theorem outsideRayBase_outer_eq (h : CrossingOverlap.Height) :
    CrossingOverlap.outsideRayBase h (Real.sqrt (h.val / 2 + 7 / 16))
        (Real.sqrt_pos.mpr (by linarith [h.property.1])) =
      CrossingOverlap.sliceAnnularPoint h (0, 1) := by
  apply Subtype.ext
  change (Real.sqrt (h.val / 2 + 7 / 16) : ℂ) * Complex.I =
    (Real.sqrt (CrossingOverlap.sliceAnnulusRadiusSq h 0) : ℂ) * Complex.I * (1 : ℂ)
  rw [sliceAnnulusRadiusSq_zero, mul_one]

private theorem outsideRayBase_inner_eq (h : CrossingOverlap.Height) :
    CrossingOverlap.outsideRayBase h (Real.sqrt (h.val / 2 + 3 / 8))
        (Real.sqrt_pos.mpr (by linarith [h.property.1])) =
      CrossingOverlap.sliceAnnularPoint h (1, 1) := by
  apply Subtype.ext
  change (Real.sqrt (h.val / 2 + 3 / 8) : ℂ) * Complex.I =
    (Real.sqrt (CrossingOverlap.sliceAnnulusRadiusSq h 1) : ℂ) * Complex.I * (1 : ℂ)
  rw [sliceAnnulusRadiusSq_one, mul_one]

private theorem outsideAnnularSpoke_eq_incoming (h : CrossingOverlap.Height) (t : I) :
    CrossingOverlap.outsideAnnularSpoke h t = CrossingOverlap.sliceAnnularIncoming h t := by
  apply Subtype.ext
  exact (CrossingOverlap.sliceAnnularIncoming_coordinates h t).symm

/-- Mapping `outsideAnnularSpoke` into a round crossing half through `nativeSliceInclusion`
and `heightHalfRound` reproduces `roundRadialOutgoing` pointwise. -/
theorem outsideAnnularSpoke_native_round (b : Bool) (h : CrossingOverlap.Height)
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed b h.val) (t : I) :
    CrossingOverlap.heightHalfRound b
        (CrossingOverlap.nativeSliceInclusion b h hh (CrossingOverlap.outsideAnnularSpoke h t)) =
      CrossingOverlap.roundRadialOutgoing b h hh t := by
  rw [CrossingOverlap.heightHalfRound_nativeSliceInclusion, outsideAnnularSpoke_eq_incoming]
  apply congrArg (CrossingOverlap.roundSliceLevel b h hh)
  apply Subtype.ext
  change CrossingOverlap.slicePlanarHomeo h.val
      (CrossingOverlap.sliceAnnularIncoming h t).val =
    (CrossingOverlap.sliceAnnularOutgoing h t).val
  rw [CrossingOverlap.slicePlanarHomeo_apply, ← CrossingOverlap.sliceAnnularOutgoing_planarize h t]

private theorem roundRadialIncoming_mem_pos (b : Bool) (h : CrossingOverlap.Height)
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed b h.val) (t : I) :
    CrossingOverlap.roundRadialIncoming b h hh t ∈ CrossingOverlap.roundCover b true := by
  have hw : (CrossingOverlap.roundRadialIncoming b h hh t).val.1 =
      Real.sqrt (CrossingOverlap.sliceAnnulusRadiusSq h t) := by
    change (CrossingOverlap.sliceAnnularIncoming h t).val.im = _
    rw [CrossingOverlap.sliceAnnularIncoming_coordinates]
    simp
  change 0 < (CrossingOverlap.roundRadialIncoming b h hh t).val.1 +
    CrossingOverlap.roundGap (CrossingOverlap.roundRadialIncoming b h hh t).val.2
  rw [hw]
  exact add_pos_of_pos_of_nonneg
    (Real.sqrt_pos.mpr (CrossingOverlap.sliceAnnulusRadiusSq_pos h t)) (abs_nonneg _)

private def roundRadialIncomingAbove (b : Bool) (h : CrossingOverlap.Height)
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed b h.val) :
    Path (CrossingOverlap.roundOuterBase b h hh) (CrossingOverlap.roundAnnularBase b h hh) :=
  restrictPath (CrossingOverlap.roundRadialIncoming b h hh)
    (CrossingOverlap.roundCover b true) (roundRadialIncoming_mem_pos b h hh)

/-- Restrict an `OutsideMeridianAccess` whisker into the positive transverse piece of the
round crossing half `roundCover b true`. -/
def outsideWhiskerAbove {h : CrossingOverlap.Height} {i : Fin 4} {r : ℝ} {hr : 0 < r}
    (A : CrossingOverlap.OutsideMeridianAccess h i r hr) (b : Bool)
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed b h.val) :
    Path ⟨CrossingOverlap.roundSliceLevel b h hh (CrossingOverlap.outsideRayBase h r hr),
        by
          have h0 := A.roundWhisker_mem b hh 0
          rwa [A.whisker.source] at h0⟩
      (A.meridianBall.roundMeridianBase b hh) :=
  (restrictPath (A.whisker.map (CrossingOverlap.roundSliceLevel b h hh).continuous)
    (CrossingOverlap.roundCover b true) (A.roundWhisker_mem b hh)).cast
    (Subtype.ext rfl)
    (Subtype.ext (A.meridianBall.roundMeridian b hh).source)

/-- The inner positive-strand meridian loop, based at the inner annular edge via an
`OutsideMeridianAccess` whisker in the round crossing half. -/
def innerMeridianAtAnnulus {h : CrossingOverlap.Height}
    (A : CrossingOverlap.OutsideMeridianAccess h 2 (Real.sqrt (h.val / 2 + 3 / 8))
      (Real.sqrt_pos.mpr (by linarith [h.property.1])))
    (b : Bool) (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed b h.val) :
    Arrow (CrossingOverlap.roundSliceLevel b h hh (CrossingOverlap.sliceAnnularPoint h (1, 1)))
      (CrossingOverlap.roundSliceLevel b h hh (CrossingOverlap.sliceAnnularPoint h (1, 1))) :=
  let he := congrArg (CrossingOverlap.roundSliceLevel b h hh) (outsideRayBase_inner_eq h).symm
  let w : Path (CrossingOverlap.roundSliceLevel b h hh (CrossingOverlap.sliceAnnularPoint h (1, 1)))
      (CrossingOverlap.roundSliceLevel b h hh (A.meridianBall.meridian 1)) :=
    (A.whisker.map (CrossingOverlap.roundSliceLevel b h hh).continuous).cast he rfl
  let α := Path.Homotopic.Quotient.mk w
  α ▷ Path.Homotopic.Quotient.mk (A.meridianBall.roundMeridian b hh) ▷ α.symm

set_option backward.isDefEq.respectTransparency false in
private theorem innerMeridianAtAnnulus_untwisted_eq {h : CrossingOverlap.Height}
    (A : CrossingOverlap.OutsideMeridianAccess h 2 (Real.sqrt (h.val / 2 + 3 / 8))
      (Real.sqrt_pos.mpr (by linarith [h.property.1])))
    (b : Bool) (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed b h.val)
    (l : Arrow (CrossingOverlap.roundStar b).center (CrossingOverlap.roundOuterBase b h hh)) :
    let wPos : Path (CrossingOverlap.roundAnnularBase b h hh)
        (A.meridianBall.roundMeridianBase b hh) :=
      (outsideWhiskerAbove A b hh).cast
        (Subtype.ext (congrArg (CrossingOverlap.roundSliceLevel b h hh)
          (outsideRayBase_inner_eq h).symm)) rfl
    CrossingOverlap.roundBasedViaRadial b false h hh l (innerMeridianAtAnnulus A b hh) =
      A.meridianBall.basedRoundMeridian b hh
        (l ▷ Path.Homotopic.Quotient.mk (roundRadialIncomingAbove b h hh) ▷
          Path.Homotopic.Quotient.mk wPos) := by
  intro wPos
  apply toPathClass_injective
  have hinc : (Path.Homotopic.Quotient.mk (roundRadialIncomingAbove b h hh)).map
      (into (CrossingOverlap.roundCover b true)) =
      Path.Homotopic.Quotient.mk (CrossingOverlap.roundRadialIncoming b h hh) := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  let he := congrArg (CrossingOverlap.roundSliceLevel b h hh) (outsideRayBase_inner_eq h).symm
  let w : Path (CrossingOverlap.roundSliceLevel b h hh (CrossingOverlap.sliceAnnularPoint h (1, 1)))
      (CrossingOverlap.roundSliceLevel b h hh (A.meridianBall.meridian 1)) :=
    (A.whisker.map (CrossingOverlap.roundSliceLevel b h hh).continuous).cast he rfl
  let γ := A.meridianBall.roundMeridian b hh
  have hwPos : (Path.Homotopic.Quotient.mk wPos).map
      (into (CrossingOverlap.roundCover b true)) =
      Path.Homotopic.Quotient.mk (w.cast rfl γ.source) := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  have hcast :
      Path.Homotopic.Quotient.mk (w.cast rfl γ.source) ▷
        Path.Homotopic.Quotient.mk (γ.cast γ.source γ.source) ▷
        (Path.Homotopic.Quotient.mk (w.cast rfl γ.source)).symm =
      Path.Homotopic.Quotient.mk w ▷ Path.Homotopic.Quotient.mk γ ▷
        (Path.Homotopic.Quotient.mk w).symm := by
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    rfl
  have hcastTail : ∀ {y} (tail : Arrow _ y),
      Path.Homotopic.Quotient.mk (w.cast rfl γ.source) ▷
        Path.Homotopic.Quotient.mk (γ.cast γ.source γ.source) ▷
        (Path.Homotopic.Quotient.mk (w.cast rfl γ.source)).symm ▷ tail =
      Path.Homotopic.Quotient.mk w ▷ Path.Homotopic.Quotient.mk γ ▷
        (Path.Homotopic.Quotient.mk w).symm ▷ tail := by
    intro y tail
    rw [← Path.Homotopic.Quotient.trans_assoc
        (Path.Homotopic.Quotient.mk (w.cast rfl γ.source)),
      ← Path.Homotopic.Quotient.trans_assoc
        (Path.Homotopic.Quotient.mk (w.cast rfl γ.source) ▷ _)
        (Path.Homotopic.Quotient.mk (w.cast rfl γ.source)).symm tail,
      Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (w.cast rfl γ.source)),
      hcast]
    simp only [Path.Homotopic.Quotient.trans_assoc]
  change toPathClass (CrossingOverlap.roundBasedViaRadial b false h hh l
      (innerMeridianAtAnnulus A b hh)) =
    toPathClass (A.meridianBall.basedRoundMeridian b hh
      (l ▷ Path.Homotopic.Quotient.mk (roundRadialIncomingAbove b h hh) ▷
        Path.Homotopic.Quotient.mk wPos))
  simp only [CrossingOverlap.roundBasedViaRadial,
    CrossingOverlap.StrandMeridianBall.basedRoundMeridian, innerMeridianAtAnnulus,
    Bool.false_eq_true, ite_false, toPathClass_toLoop, map_trans, hinc, hwPos, rev_trans,
    Path.Homotopic.Quotient.trans_assoc]
  rw [hcastTail]

/-- Above the crossing, the untwisted inner positive-strand meridian reads `g₁⁻¹`
(before annular untwisting conjugation). -/
theorem outsideInnerMeridian_untwisted_upper {h : CrossingOverlap.Height}
    (A : CrossingOverlap.OutsideMeridianAccess h 2 (Real.sqrt (h.val / 2 + 3 / 8))
      (Real.sqrt_pos.mpr (by linarith [h.property.1])))
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed true h.val)
    (l : Arrow (CrossingOverlap.roundStar true).center
      (CrossingOverlap.roundOuterBase true h hh)) :
    CrossingOverlap.roundBasedViaRadial true false h hh l (innerMeridianAtAnnulus A true hh) =
      ((CrossingOverlap.roundStar true).stableLetter () 1)⁻¹ := by
  rw [innerMeridianAtAnnulus_untwisted_eq A true hh l,
    A.meridianBall.basedRoundMeridian_upper hh _ A.small]
  rfl

/-- Above the crossing, the physically untwisted inner positive-strand meridian (carried across
the supporting annulus) reads `u⁻¹ * u⁻¹ * g₁⁻¹ * u * u` where `u = g₀ * g₁⁻¹`. -/
theorem outsideInnerMeridian_twisted_upper {h : CrossingOverlap.Height}
    (A : CrossingOverlap.OutsideMeridianAccess h 2 (Real.sqrt (h.val / 2 + 3 / 8))
      (Real.sqrt_pos.mpr (by linarith [h.property.1])))
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed true h.val)
    (l : Arrow (CrossingOverlap.roundStar true).center
      (CrossingOverlap.roundOuterBase true h hh)) :
    let u : Loops (CrossingOverlap.roundHalf true) (CrossingOverlap.roundHalfMark true 2) :=
      (CrossingOverlap.roundStar true).stableLetter () 0 *
        ((CrossingOverlap.roundStar true).stableLetter () 1)⁻¹
    let g₁ : Loops (CrossingOverlap.roundHalf true) (CrossingOverlap.roundHalfMark true 2) :=
      (CrossingOverlap.roundStar true).stableLetter () 1
    CrossingOverlap.roundBasedViaRadial true true h hh l (innerMeridianAtAnnulus A true hh) =
      u⁻¹ * u⁻¹ * g₁⁻¹ * u * u := by
  dsimp only
  rw [roundBasedViaRadial_upper_word h hh l (innerMeridianAtAnnulus A true hh),
    outsideInnerMeridian_untwisted_upper A hh l]
  rfl

/-- Below the crossing, the physically untwisted inner positive-strand meridian reads `g₁`
with no annular conjugation. -/
theorem outsideInnerMeridian_twisted_lower {h : CrossingOverlap.Height}
    (A : CrossingOverlap.OutsideMeridianAccess h 2 (Real.sqrt (h.val / 2 + 3 / 8))
      (Real.sqrt_pos.mpr (by linarith [h.property.1])))
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed false h.val)
    (l : Arrow (CrossingOverlap.roundStar false).center
      (CrossingOverlap.roundOuterBase false h hh)) :
    CrossingOverlap.roundBasedViaRadial false true h hh l (innerMeridianAtAnnulus A false hh) =
      (CrossingOverlap.roundStar false).stableLetter () 1 := by
  rw [roundBasedViaRadial_lower_eq h hh l (innerMeridianAtAnnulus A false hh),
    innerMeridianAtAnnulus_untwisted_eq A false hh l,
    A.meridianBall.basedRoundMeridian_lower hh _ A.small]
  rfl

/-- Above the crossing, the outer positive-strand meridian whiskered in the fixed exterior
reads `g₁`. -/
theorem outsideOuterMeridian_upper {h : CrossingOverlap.Height}
    (B : CrossingOverlap.OutsideMeridianAccess h 3 (Real.sqrt (h.val / 2 + 7 / 16))
      (Real.sqrt_pos.mpr (by linarith [h.property.1])))
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed true h.val)
    (l : Arrow (CrossingOverlap.roundStar true).center
      (CrossingOverlap.roundOuterBase true h hh)) :
    let wPos : Path (CrossingOverlap.roundOuterBase true h hh)
        (B.meridianBall.roundMeridianBase true hh) :=
      (outsideWhiskerAbove B true hh).cast
        (Subtype.ext (congrArg (CrossingOverlap.roundSliceLevel true h hh)
          (outsideRayBase_outer_eq h).symm)) rfl
    B.meridianBall.basedRoundMeridian true hh (l ▷ Path.Homotopic.Quotient.mk wPos) =
      (CrossingOverlap.roundStar true).stableLetter () 1 := by
  dsimp only
  rw [B.meridianBall.basedRoundMeridian_upper hh _ B.small]
  rfl

/-- Below the crossing, the outer positive-strand meridian whiskered in the fixed exterior
reads `g₀⁻¹`. -/
theorem outsideOuterMeridian_lower {h : CrossingOverlap.Height}
    (B : CrossingOverlap.OutsideMeridianAccess h 3 (Real.sqrt (h.val / 2 + 7 / 16))
      (Real.sqrt_pos.mpr (by linarith [h.property.1])))
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed false h.val)
    (l : Arrow (CrossingOverlap.roundStar false).center
      (CrossingOverlap.roundOuterBase false h hh)) :
    let wPos : Path (CrossingOverlap.roundOuterBase false h hh)
        (B.meridianBall.roundMeridianBase false hh) :=
      (outsideWhiskerAbove B false hh).cast
        (Subtype.ext (congrArg (CrossingOverlap.roundSliceLevel false h hh)
          (outsideRayBase_outer_eq h).symm)) rfl
    B.meridianBall.basedRoundMeridian false hh (l ▷ Path.Homotopic.Quotient.mk wPos) =
      ((CrossingOverlap.roundStar false).stableLetter () 0)⁻¹ := by
  dsimp only
  rw [B.meridianBall.basedRoundMeridian_lower hh _ B.small]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Mapping the native inner positive-strand meridian loop, whiskered along
`(outsideAnnularSpoke h).trans A.whisker`, into the round crossing half reproduces
`roundBasedViaRadial b true h hh l (innerMeridianAtAnnulus A b hh)`. -/
theorem outsideInnerMeridian_native_eq_twisted {h : CrossingOverlap.Height}
    (A : CrossingOverlap.OutsideMeridianAccess h 2 (Real.sqrt (h.val / 2 + 3 / 8))
      (Real.sqrt_pos.mpr (by linarith [h.property.1])))
    (b : Bool) (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed b h.val)
    (l : Arrow (CrossingOverlap.roundStar b).center
      (CrossingOverlap.roundOuterBase b h hh)) :
    let f := (CrossingOverlap.heightHalfRound b).toContinuousMap.comp
      (CrossingOverlap.nativeSliceInclusion b h hh)
    let spokeWhisker := (CrossingOverlap.outsideAnnularSpoke h).trans A.whisker
    let nativeLoop := (spokeWhisker.trans A.meridianBall.meridianLoop).trans spokeWhisker.symm
    let heBase : CrossingOverlap.roundSliceLevel b h hh
        (CrossingOverlap.sliceAnnularPoint h (0, 1)) =
        f (CrossingOverlap.outsideRayBase h (Real.sqrt (h.val / 2 + 7 / 16))
          (Real.sqrt_pos.mpr (by linarith [h.property.1]))) := by
      have h0 := (outsideAnnularSpoke_native_round b h hh 0).symm
      rwa [(CrossingOverlap.outsideAnnularSpoke h).source,
        (CrossingOverlap.roundRadialOutgoing b h hh).source] at h0
    let α := l.map (into (CrossingOverlap.roundCover b true))
    toLoop (α ▷ Path.Homotopic.Quotient.mk
        ((nativeLoop.map f.continuous).cast heBase heBase) ▷ α.symm) =
      CrossingOverlap.roundBasedViaRadial b true h hh l (innerMeridianAtAnnulus A b hh) := by
  intro f spokeWhisker nativeLoop heBase α
  let p₁ := CrossingOverlap.roundRadialOutgoing b h hh
  let p₂ := (A.whisker.map (CrossingOverlap.roundSliceLevel b h hh).continuous).cast
    (congrArg (CrossingOverlap.roundSliceLevel b h hh) (outsideRayBase_inner_eq h).symm) rfl
  let m := A.meridianBall.roundMeridian b hh
  have hspoke : ∀ s : I, f (spokeWhisker s) = (p₁.trans p₂) s := fun s ↦ by
    change f (((CrossingOverlap.outsideAnnularSpoke h).trans A.whisker) s) = (p₁.trans p₂) s
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact outsideAnnularSpoke_native_round b h hh _
    · exact A.roundWhisker_native b hh _
  have hmap : (nativeLoop.map f.continuous).cast heBase heBase =
      (((p₁.trans p₂).trans m).trans (p₁.trans p₂).symm) := by
    apply Path.ext
    funext t
    change f (((spokeWhisker.trans A.meridianBall.meridianLoop).trans spokeWhisker.symm) t) =
      (((p₁.trans p₂).trans m).trans (p₁.trans p₂).symm) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact hspoke _
      · exact A.meridianBall.nativeMeridian_round b hh _
    · rw [Path.symm_apply, Path.symm_apply]
      exact hspoke _
  have hinner : Path.Homotopic.Quotient.mk ((nativeLoop.map f.continuous).cast heBase heBase) =
      Path.Homotopic.Quotient.mk p₁ ▷ innerMeridianAtAnnulus A b hh ▷
        (Path.Homotopic.Quotient.mk p₁).symm := by
    rw [hmap]
    simp only [innerMeridianAtAnnulus, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, rev_trans, Path.Homotopic.Quotient.trans_assoc]
    rfl
  apply toPathClass_injective
  simp only [CrossingOverlap.roundBasedViaRadial, ite_true, toPathClass_toLoop, rev_trans,
    Path.Homotopic.Quotient.trans_assoc]
  rw [hinner]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rfl

/-- Whiskering the left and right middle-strand meridian ovals from any crossing height `h`
along a height path `p` from `belowCrossingHeight` to `h` and then along `lowerSideCapWhisker`
satisfies the cap `23` product relation `left * right = 1` (X l.947–955, l.1037–1039). -/
theorem lowerSide_transport_cap_product {h : CrossingHeight}
    (p : Path belowCrossingHeight h) :
    PathGroup.conjPath ((lowerSideCapWhisker true).trans ((lowerSideHomotopy true p).evalAt 1))
        (pathClass (Circle.expLoop.map (lowerSideAt true h).continuous)) *
      PathGroup.conjPath
        ((lowerSideCapWhisker false).trans ((lowerSideHomotopy false p).evalAt 1))
        (pathClass (Circle.expLoop.map (lowerSideAt false h).continuous)) = 1 := by
  rw [PathGroup.conjPath_trans, PathGroup.conjPath_trans, lowerSide_transport true p,
    lowerSide_transport false p]
  exact lowerSideCap_product

/-- Crossing arcs, outside meridian whiskers, and lower-side sweep transport package
(X l.947–955, l.1037–1039). -/
structure FourPlatMeridianTransport where
  /-- The directed upper normal semicircle from the inside to the outside crossing marking. -/
  upperArc : Path (crossingMark true) (crossingMark false)
  /-- The return lower normal semicircle from the outside to the inside crossing marking. -/
  lowerArc : Path (crossingMark false) (crossingMark true)
  /-- The upper semicircle stays in the upper member of the crossing cover. -/
  upperArcMem : ∀ t : I, upperArc t ∈ crossingUpper
  /-- The lower semicircle stays in the lower member of the crossing cover. -/
  lowerArcMem : ∀ t : I, lowerArc t ∈ crossingLower
  /-- Concatenating the two crossing semicircles reproduces `capCrossingMeridian`. -/
  crossingArcsCapMeridian :
    PathGroup.conjPath twistToCrossingParallel
      (chartPathGroupEquivAtParallel (pathClass (upperArc.trans lowerArc))) =
      capCrossingMeridian
  /-- At every band height, both positive-strand punctures admit outside meridian whiskers
  from the common outer-annular-edge basepoint. -/
  commonOutsideWhiskers : ∀ h : CrossingOverlap.Height,
    ∃ (A : CrossingOverlap.OutsideMeridianAccess h 2 (Real.sqrt (h.val / 2 + 3 / 8))
        (Real.sqrt_pos.mpr (by linarith [h.property.1])))
      (B : CrossingOverlap.OutsideMeridianAccess h 3 (Real.sqrt (h.val / 2 + 7 / 16))
        (Real.sqrt_pos.mpr (by linarith [h.property.1]))),
      (∀ t : I, 1 < ‖(((CrossingOverlap.outsideAnnularSpoke h).trans A.whisker) t).val + 1‖) ∧
      (∀ t : I, 1 < ‖(B.whisker t).val + 1‖)
  /-- Above the crossing, untwisting conjugates the inner positive meridian by `u⁻¹ * u⁻¹`
  (`u = g₀ * g₁⁻¹`). -/
  innerMeridianUpperWord : ∀ (h : CrossingOverlap.Height)
    (A : CrossingOverlap.OutsideMeridianAccess h 2 (Real.sqrt (h.val / 2 + 3 / 8))
      (Real.sqrt_pos.mpr (by linarith [h.property.1])))
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed true h.val)
    (l : Arrow (CrossingOverlap.roundStar true).center
      (CrossingOverlap.roundOuterBase true h hh)),
    let u : Loops (CrossingOverlap.roundHalf true) (CrossingOverlap.roundHalfMark true 2) :=
      (CrossingOverlap.roundStar true).stableLetter () 0 *
        ((CrossingOverlap.roundStar true).stableLetter () 1)⁻¹
    let g₁ : Loops (CrossingOverlap.roundHalf true) (CrossingOverlap.roundHalfMark true 2) :=
      (CrossingOverlap.roundStar true).stableLetter () 1
    CrossingOverlap.roundBasedViaRadial true true h hh l (innerMeridianAtAnnulus A true hh) =
      u⁻¹ * u⁻¹ * g₁⁻¹ * u * u
  /-- Below the crossing, the inner positive meridian reads `g₁` without conjugation. -/
  innerMeridianLowerWord : ∀ (h : CrossingOverlap.Height)
    (A : CrossingOverlap.OutsideMeridianAccess h 2 (Real.sqrt (h.val / 2 + 3 / 8))
      (Real.sqrt_pos.mpr (by linarith [h.property.1])))
    (hh : CrossingOverlap.cutoff ≤ CrossingOverlap.directed false h.val)
    (l : Arrow (CrossingOverlap.roundStar false).center
      (CrossingOverlap.roundOuterBase false h hh)),
    CrossingOverlap.roundBasedViaRadial false true h hh l (innerMeridianAtAnnulus A false hh) =
      (CrossingOverlap.roundStar false).stableLetter () 1
  /-- Sweeping both middle-strand meridian ovals to any crossing height preserves cap `23`. -/
  lowerSideCapTransport : ∀ {h : CrossingHeight} (p : Path belowCrossingHeight h),
    PathGroup.conjPath ((lowerSideCapWhisker true).trans ((lowerSideHomotopy true p).evalAt 1))
        (pathClass (Circle.expLoop.map (lowerSideAt true h).continuous)) *
      PathGroup.conjPath
        ((lowerSideCapWhisker false).trans ((lowerSideHomotopy false p).evalAt 1))
        (pathClass (Circle.expLoop.map (lowerSideAt false h).continuous)) = 1

/-- Canonical instance of `FourPlatMeridianTransport`. -/
def FourPlatMeridianTransport.canonical : FourPlatMeridianTransport where
  upperArc := crossingUpperArc
  lowerArc := crossingLowerArc
  upperArcMem := crossingUpperArc_mem
  lowerArcMem := crossingLowerArc_mem
  crossingArcsCapMeridian := capCrossingMeridian_of_chartArcs
  commonOutsideWhiskers := CrossingOverlap.exists_outsideCommonMeridianWhiskers
  innerMeridianUpperWord _ A hh l := outsideInnerMeridian_twisted_upper A hh l
  innerMeridianLowerWord _ A hh l := outsideInnerMeridian_twisted_lower A hh l
  lowerSideCapTransport p := lowerSide_transport_cap_product p

/-! ### Part 3: Eliminated crossing-cover presentation & exterior longitude marking -/

/-- Full algebraic equivalence from the crossing-cover edge-word presentation (with lower-cap
generators present) to the paper's `LinkGroup` presentation (X l.947–955, l.1034–1039). -/
def crossingCoverEquivLink : PresentedGroup crossingCoverRelators ≃* LinkGroup :=
  crossingCoverWordsEquiv.trans straightLowerEquivLink

set_option backward.isDefEq.respectTransparency false in
/-- On every retained generator word `w : FreeGroup (Fin 3)`, `crossingCoverWordsEquiv` reduces
to the quotient projection `PresentedGroup.mk straightLowerRelators w`. -/
theorem crossingCoverWordsEquiv_retained (w : FreeGroup (Fin 3)) :
    crossingCoverWordsEquiv (retainedCrossingWords w) =
      PresentedGroup.mk straightLowerRelators w := by
  apply crossingCoverWordsEquiv.symm.injective
  rw [MulEquiv.symm_apply_apply]
  unfold crossingCoverWordsEquiv retainedCrossingWords crossingCoverRelators
  rw [MulEquiv.symm_trans_apply, PresentedGroup.equivOfNormalClosureEq_symm_mk,
    PresentedGroup.eliminateGenerators_symm_mk]
  rfl

/-- The retained-generator homomorphism into `LinkGroup`, factoring through the eliminated
crossing-cover presentation (X l.1034–1039). -/
def retainedLinkHom : FreeGroup (Fin 3) →* LinkGroup :=
  crossingCoverEquivLink.toMonoidHom.comp retainedCrossingWords

/-- `retainedLinkHom` evaluates any retained word through `straightLowerEquivLink`. -/
theorem retainedLinkHom_apply (w : FreeGroup (Fin 3)) :
    retainedLinkHom w = straightLowerEquivLink (PresentedGroup.mk straightLowerRelators w) := by
  change straightLowerEquivLink (crossingCoverWordsEquiv (retainedCrossingWords w)) = _
  rw [crossingCoverWordsEquiv_retained]

/-- `retainedLinkHom` sends the first retained generator `0` to `LinkGroup.v`. -/
theorem retainedLinkHom_zero : retainedLinkHom (FreeGroup.of 0) = LinkGroup.v := by
  rw [retainedLinkHom_apply]
  exact straightLowerEquivLink_u

/-- `retainedLinkHom` sends the second retained generator `1` to `LinkGroup.u`. -/
theorem retainedLinkHom_one : retainedLinkHom (FreeGroup.of 1) = LinkGroup.u := by
  rw [retainedLinkHom_apply]
  exact straightLowerEquivLink_v

/-- `retainedLinkHom` sends the crossing stable letter `2` to `LinkGroup.mJ⁻¹`. -/
theorem retainedLinkHom_two : retainedLinkHom (FreeGroup.of 2) = LinkGroup.mJ⁻¹ := by
  rw [retainedLinkHom_apply]
  exact straightLowerEquivLink_meridian

/-- `retainedLinkHom` sends the positive disk-longitude word `u d⁻¹ u⁻¹ d` to `LinkGroup.lJ`
(X l.1036–1037). -/
theorem retainedLinkHom_diskLongitude :
    retainedLinkHom
      (FreeGroup.of 0 * linkTwistWord⁻¹ * (FreeGroup.of 0)⁻¹ * linkTwistWord) = LinkGroup.lJ := by
  rw [retainedLinkHom_apply]
  exact straightLowerEquivLink_longitude

/-- `retainedLinkHom` sends the inverse disk-longitude word to `LinkGroup.lJ⁻¹`. -/
theorem retainedLinkHom_diskLongitude_inv :
    retainedLinkHom
      (FreeGroup.of 0 * linkTwistWord⁻¹ * (FreeGroup.of 0)⁻¹ * linkTwistWord)⁻¹ =
      LinkGroup.lJ⁻¹ := by
  rw [map_inv, retainedLinkHom_diskLongitude]

/-- `retainedLinkHom` is surjective onto `LinkGroup`. -/
theorem retainedLinkHom_surjective : Function.Surjective retainedLinkHom := by
  intro y
  obtain ⟨x, rfl⟩ := straightLowerEquivLink.surjective y
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective straightLowerRelators x
  exact ⟨w, retainedLinkHom_apply w⟩

/-- The kernel of `retainedLinkHom` is the normal closure of the two straight lower-cap
relators (X l.1037–1039). -/
theorem ker_retainedLinkHom :
    retainedLinkHom.ker = Subgroup.normalClosure straightLowerRelators := by
  rw [← ker_retainedCrossingWords]
  ext w
  change crossingCoverEquivLink (retainedCrossingWords w) = 1 ↔ retainedCrossingWords w = 1
  rw [← map_one crossingCoverEquivLink, crossingCoverEquivLink.injective.eq_iff]

/-- Each eliminated lower-cap generator in `PresentedGroup crossingCoverRelators` equals the
corresponding `outsideCapWord` image under `retainedCrossingWords`. -/
theorem presentedGroup_capGenerator_eq_retained (b : Bool) :
    PresentedGroup.of (rels := crossingCoverRelators) (Sum.inr b) =
      retainedCrossingWords (outsideCapWord b) := by
  have hrel : FreeGroup.of (Sum.inr b) * (FreeGroup.map Sum.inl (outsideCapWord b))⁻¹ ∈
      crossingCoverRelators := Or.inl ⟨b, rfl⟩
  have h1 := PresentedGroup.one_of_mem hrel
  rw [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

/-- `crossingCoverEquivLink` evaluates the `14` lower-cap generator (`false`) to `LinkGroup.u`. -/
theorem crossingCoverEquivLink_cap_false :
    crossingCoverEquivLink (PresentedGroup.of (Sum.inr false)) = LinkGroup.u := by
  rw [presentedGroup_capGenerator_eq_retained false]
  exact retainedLinkHom_one

/-- `crossingCoverEquivLink` evaluates the `23` lower-cap generator (`true`) to
`LinkGroup.c * LinkGroup.u⁻¹ * LinkGroup.c⁻¹`. -/
theorem crossingCoverEquivLink_cap_true :
    crossingCoverEquivLink (PresentedGroup.of (Sum.inr true)) =
      LinkGroup.c * LinkGroup.u⁻¹ * LinkGroup.c⁻¹ := by
  rw [presentedGroup_capGenerator_eq_retained true]
  change retainedLinkHom (linkTwistWord⁻¹ * (FreeGroup.of 1)⁻¹ * linkTwistWord) = _
  simp only [linkTwistWord, map_mul, map_inv, retainedLinkHom_zero, retainedLinkHom_one,
    pow_two]
  change (LinkGroup.v⁻¹ * LinkGroup.u * (LinkGroup.v⁻¹ * LinkGroup.u))⁻¹ *
      LinkGroup.u⁻¹ * (LinkGroup.v⁻¹ * LinkGroup.u * (LinkGroup.v⁻¹ * LinkGroup.u)) = _
  simp only [LinkGroup.c, pow_two]
  group

/-- The word homomorphism evaluating the three retained generators `(0, 1, 2)` at the three
upper-base loops `(upperMeridian₁, upperMeridian₃, capCrossingMeridian)` in `LinkComplement`
(X l.947–958, l.1034–1039). -/
def capUpperWordHom : FreeGroup (Fin 3) →* PathGroup LinkComplement capTwistBase :=
  FreeGroup.lift ![pathClass upperMeridian₁, pathClass upperMeridian₃, capCrossingMeridian]

/-- `capUpperWordHom` maps `linkTwistWord` to `upperTwistWord`. -/
theorem capUpperWordHom_twist : capUpperWordHom linkTwistWord = upperTwistWord := by
  simp only [linkTwistWord, upperTwistWord, capUpperWordHom, map_pow, map_mul, map_inv,
    FreeGroup.lift_apply_of]
  rfl

/-- `capUpperWordHom` maps the disk-longitude word to the transported crossing-disk parallel
(X l.947–958, l.1034–1037). -/
theorem capUpperWordHom_diskLongitude :
    capUpperWordHom (FreeGroup.of 0 * linkTwistWord⁻¹ * (FreeGroup.of 0)⁻¹ * linkTwistWord) =
      PathGroup.conjPath twistToCrossingParallel (pathClass crossingDiskParallel) := by
  rw [crossingParallel_word, map_mul, map_mul, map_mul, map_inv, map_inv, capUpperWordHom_twist]
  simp only [capUpperWordHom, FreeGroup.lift_apply_of]
  rfl

/-- `capExteriorRead` identifies the compact exterior's preferred longitude with the inverse
of `capUpperWordHom` on the positive disk-longitude word (X l.953–958, l.1034–1037). -/
theorem capExteriorRead_longitude_eq_word :
    ∃ q : Path crossingParallelBase (exteriorInComplement (boundaryMap 1 (1, 1))),
      capExteriorRead (twistToCrossingParallel.trans q)
        (FundamentalGroup.fromPath (.mk exteriorCrossingLongitude)) =
      (capUpperWordHom
        (FreeGroup.of 0 * linkTwistWord⁻¹ * (FreeGroup.of 0)⁻¹ * linkTwistWord))⁻¹ := by
  obtain ⟨q, hq⟩ := capExteriorRead_longitude
  refine ⟨q, hq.trans ?_⟩
  rw [capUpperWordHom_diskLongitude, crossingParallel_word]

/-- Any homomorphism
`ψ : PathGroup LinkComplement capTwistBase →* PresentedGroup crossingCoverRelators`
calibrated on the three upper generators maps the crossing meridian to `LinkGroup.mJ⁻¹`,
the transported disk parallel to `LinkGroup.lJ`, and the compact exterior preferred longitude
(in composition order via `capExteriorRead`) to `LinkGroup.lJ⁻¹` after composing with
`crossingCoverEquivLink` (X l.947–961, l.1034–1039). -/
theorem crossingCoverPresentation_reads_peripheral
    (ψ : PathGroup LinkComplement capTwistBase →* PresentedGroup crossingCoverRelators)
    (h0 : ψ (pathClass upperMeridian₁) = retainedCrossingWords (FreeGroup.of 0))
    (h1 : ψ (pathClass upperMeridian₃) = retainedCrossingWords (FreeGroup.of 1))
    (h2 : ψ capCrossingMeridian = retainedCrossingWords (FreeGroup.of 2)) :
    let φ := crossingCoverEquivLink.toMonoidHom.comp ψ
    φ capCrossingMeridian = LinkGroup.mJ⁻¹ ∧
      φ (PathGroup.conjPath twistToCrossingParallel (pathClass crossingDiskParallel)) =
        LinkGroup.lJ ∧
      ∃ q : Path crossingParallelBase (exteriorInComplement (boundaryMap 1 (1, 1))),
        φ (capExteriorRead (twistToCrossingParallel.trans q)
          (FundamentalGroup.fromPath (.mk exteriorCrossingLongitude))) = LinkGroup.lJ⁻¹ := by
  have hcomp : ψ.comp capUpperWordHom = retainedCrossingWords := by
    ext i
    fin_cases i
    · simpa [capUpperWordHom] using h0
    · simpa [capUpperWordHom] using h1
    · simpa [capUpperWordHom] using h2
  have hφword (w : FreeGroup (Fin 3)) :
      crossingCoverEquivLink (ψ (capUpperWordHom w)) = retainedLinkHom w := by
    have hw := DFunLike.congr_fun hcomp w
    exact congrArg crossingCoverEquivLink hw
  refine ⟨?_, ?_, ?_⟩
  · change crossingCoverEquivLink (ψ capCrossingMeridian) = LinkGroup.mJ⁻¹
    rw [h2]
    exact retainedLinkHom_two
  · change crossingCoverEquivLink
      (ψ (PathGroup.conjPath twistToCrossingParallel (pathClass crossingDiskParallel))) =
      LinkGroup.lJ
    rw [← capUpperWordHom_diskLongitude, hφword]
    exact retainedLinkHom_diskLongitude
  · obtain ⟨q, hq⟩ := capExteriorRead_longitude_eq_word
    refine ⟨q, ?_⟩
    change crossingCoverEquivLink
      (ψ (capExteriorRead (twistToCrossingParallel.trans q)
        (FundamentalGroup.fromPath (.mk exteriorCrossingLongitude)))) = LinkGroup.lJ⁻¹
    rw [hq, map_inv, map_inv, hφword, retainedLinkHom_diskLongitude]

/-- Eliminated crossing-cover presentation and exterior longitude marking package
(X l.947–961, l.1034–1039). -/
structure FourPlatExteriorPresentation where
  /-- Eliminating the two lower-cap generators identifies the crossing-cover presentation with
  `StraightLowerGroup`. -/
  coverToStraight : PresentedGroup crossingCoverRelators ≃* StraightLowerGroup
  /-- Full equivalence from the crossing-cover presentation to `LinkGroup`. -/
  coverToLink : PresentedGroup crossingCoverRelators ≃* LinkGroup
  /-- Kernel of the retained-generator map into the crossing-cover presentation. -/
  retainedKernel : retainedCrossingWords.ker = Subgroup.normalClosure straightLowerRelators
  /-- Kernel of the retained-generator map into `LinkGroup`. -/
  linkKernel : retainedLinkHom.ker = Subgroup.normalClosure straightLowerRelators
  /-- Surjectivity of `retainedLinkHom`. -/
  linkSurjective : Function.Surjective retainedLinkHom
  /-- Compact exterior preferred longitude reads as the inverse of the upper disk-longitude word. -/
  exteriorLongitudeWord :
    ∃ q : Path crossingParallelBase (exteriorInComplement (boundaryMap 1 (1, 1))),
      capExteriorRead (twistToCrossingParallel.trans q)
        (FundamentalGroup.fromPath (.mk exteriorCrossingLongitude)) =
      (capUpperWordHom
        (FreeGroup.of 0 * linkTwistWord⁻¹ * (FreeGroup.of 0)⁻¹ * linkTwistWord))⁻¹
  /-- Any calibrated reading of the three upper generators sends the crossing meridian to
  `LinkGroup.mJ⁻¹`, the disk parallel to `LinkGroup.lJ`, and the compact exterior preferred
  longitude to `LinkGroup.lJ⁻¹`. -/
  peripheralReading :
    ∀ (ψ : PathGroup LinkComplement capTwistBase →* PresentedGroup crossingCoverRelators),
      ψ (pathClass upperMeridian₁) = retainedCrossingWords (FreeGroup.of 0) →
      ψ (pathClass upperMeridian₃) = retainedCrossingWords (FreeGroup.of 1) →
      ψ capCrossingMeridian = retainedCrossingWords (FreeGroup.of 2) →
      let φ := coverToLink.toMonoidHom.comp ψ
      φ capCrossingMeridian = LinkGroup.mJ⁻¹ ∧
        φ (PathGroup.conjPath twistToCrossingParallel (pathClass crossingDiskParallel)) =
          LinkGroup.lJ ∧
        ∃ q : Path crossingParallelBase (exteriorInComplement (boundaryMap 1 (1, 1))),
          φ (capExteriorRead (twistToCrossingParallel.trans q)
            (FundamentalGroup.fromPath (.mk exteriorCrossingLongitude))) = LinkGroup.lJ⁻¹

/-- Canonical instance of `FourPlatExteriorPresentation`. -/
def FourPlatExteriorPresentation.canonical : FourPlatExteriorPresentation where
  coverToStraight := crossingCoverWordsEquiv
  coverToLink := crossingCoverEquivLink
  retainedKernel := ker_retainedCrossingWords
  linkKernel := ker_retainedLinkHom
  linkSurjective := retainedLinkHom_surjective
  exteriorLongitudeWord := capExteriorRead_longitude_eq_word
  peripheralReading := crossingCoverPresentation_reads_peripheral

/-! ### Part 4: Retained bar-03 perimeter & Table 1 core homology independence -/

/-- The global fiber winding homomorphism on `OSpaceH1` induced by `coreFiberWinding k`
(X l.569–581). -/
def coreFiberWindingH1 (k : FiberWindingPunctures) : OSpaceH1 →+ ℤ :=
  oSpaceWinding (coreFiberWinding k)

/-- The two global fiber winding homomorphisms evaluate to the dual coordinate vectors on the
marked meridians `x = oLoopP` and `y = oLoopY` (X l.569–581). -/
theorem coreFiberWindingH1_marks :
    coreFiberWindingH1 .exchanged (oLoopClass oLoopP) = 1 ∧
    coreFiberWindingH1 .exchanged (oLoopClass oLoopY) = 0 ∧
    coreFiberWindingH1 .fixed (oLoopClass oLoopP) = 0 ∧
    coreFiberWindingH1 .fixed (oLoopClass oLoopY) = 1 :=
  fiberWindingH1_marks

/-- The explicit dual coordinate homomorphism on `OSpaceH1` obtained by subtracting the
`oLoopB` winding defect from the two global fiber windings and keeping `oSpaceBWind` as the
third coordinate (X l.569–581). -/
def coreWindingCoords : OSpaceH1 →+ ℤ × ℤ × ℤ where
  toFun h :=
    (coreFiberWindingH1 .exchanged h -
        oSpaceBWind h * coreFiberWindingH1 .exchanged (oLoopClass oLoopB),
      coreFiberWindingH1 .fixed h -
        oSpaceBWind h * coreFiberWindingH1 .fixed (oLoopClass oLoopB),
      oSpaceBWind h)
  map_zero' := by simp
  map_add' h₁ h₂ := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [map_add, Prod.fst_add]
      ring
    · simp only [map_add, Prod.snd_add, Prod.fst_add]
      ring
    · simp only [map_add, Prod.snd_add]

/-- `coreWindingCoords` is a left inverse to `tableOneCoreClass`. -/
theorem coreWindingCoords_tableOneCoreClass (n : ℤ × ℤ × ℤ) :
    coreWindingCoords (tableOneCoreClass n) = n := by
  obtain ⟨hxx, hxy, hyx, hyy⟩ := coreFiberWindingH1_marks
  rcases n with ⟨n₁, n₂, n₃⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change coreFiberWindingH1 .exchanged (tableOneCoreClass (n₁, n₂, n₃)) -
        oSpaceBWind (tableOneCoreClass (n₁, n₂, n₃)) *
          coreFiberWindingH1 .exchanged (oLoopClass oLoopB) = n₁
    rw [oSpaceBWind_tableOneCoreClass]
    simp only [tableOneCoreClass, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_zsmul,
      hxx, hxy, smul_eq_mul, mul_one, mul_zero, add_zero, add_sub_cancel_right]
  · change coreFiberWindingH1 .fixed (tableOneCoreClass (n₁, n₂, n₃)) -
        oSpaceBWind (tableOneCoreClass (n₁, n₂, n₃)) *
          coreFiberWindingH1 .fixed (oLoopClass oLoopB) = n₂
    rw [oSpaceBWind_tableOneCoreClass]
    simp only [tableOneCoreClass, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_zsmul,
      hyx, hyy, smul_eq_mul, mul_one, mul_zero, zero_add, add_sub_cancel_right]
  · exact oSpaceBWind_tableOneCoreClass (n₁, n₂, n₃)

/-- The inverse of `tableOneCoreBasis` is computed explicitly by the three global winding maps
in `coreWindingCoords` (X l.569–581). -/
theorem coreWindingCoords_eq_basis_symm :
    coreWindingCoords = tableOneCoreBasis.symm.toAddMonoidHom := by
  ext h
  · obtain ⟨n, rfl⟩ := tableOneCoreClass_surjective h
    change (coreWindingCoords (tableOneCoreClass n)).1 =
      (tableOneCoreBasis.symm (tableOneCoreBasis n)).1
    rw [coreWindingCoords_tableOneCoreClass, AddEquiv.symm_apply_apply]
  · obtain ⟨n, rfl⟩ := tableOneCoreClass_surjective h
    change (coreWindingCoords (tableOneCoreClass n)).2.1 =
      (tableOneCoreBasis.symm (tableOneCoreBasis n)).2.1
    rw [coreWindingCoords_tableOneCoreClass, AddEquiv.symm_apply_apply]
  · obtain ⟨n, rfl⟩ := tableOneCoreClass_surjective h
    change (coreWindingCoords (tableOneCoreClass n)).2.2 =
      (tableOneCoreBasis.symm (tableOneCoreBasis n)).2.2
    rw [coreWindingCoords_tableOneCoreClass, AddEquiv.symm_apply_apply]

/-- Evaluating `tableOneCoreBasis.symm` on every Table 1 image recovers its exact integer
coordinate triple `(slopeImage i 0, slopeImage i 1, slopeImage i 2)` (X l.580–595). -/
theorem tableOneCoreBasis_symm_tableOneImage (i : Fin 12) :
    tableOneCoreBasis.symm (tableOneImage i) =
      (slopeImage i 0, slopeImage i 1, slopeImage i 2) :=
  tableOneCoreBasis.symm_apply_apply (slopeImage i 0, slopeImage i 1, slopeImage i 2)

/-- Evaluating `tableOneCoreBasis.symm` on the ten explicitly read geometric core loops recovers
their exact Table 1 coordinate rows (X l.580–595). -/
theorem tableOneCoreBasis_symm_coreLoops :
    tableOneCoreBasis.symm (oLoopClass oLoopP) = (1, 0, 0) ∧
    tableOneCoreBasis.symm (oLoopClass oLoopY) = (0, 1, 0) ∧
    tableOneCoreBasis.symm (oLoopClass oLoopZ) = (-2, -1, 0) ∧
    tableOneCoreBasis.symm (oLoopClass oLoopAEndCandidate) = (4, 1, -2) ∧
    tableOneCoreBasis.symm (oLoopClass oLoopB) = (0, 0, 1) ∧
    tableOneCoreBasis.symm (oLoopClass oLoopX5) = (-3, -1, 0) ∧
    tableOneCoreBasis.symm (oLoopClass oLoopX7) = (-2, 0, 0) ∧
    tableOneCoreBasis.symm (oLoopClass oLoopX8Candidate) = (2, 1, -1) ∧
    tableOneCoreBasis.symm (oLoopClass oLoopX9Candidate) = (1, 0, -1) ∧
    tableOneCoreBasis.symm (oLoopClass oLoopX11) = (-1, 0, 0) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h7, h8, h9, h11⟩ := tableOneCoreImages
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h7, ← h8, ← h9, ← h11]
  simp only [tableOneCoreBasis_symm_tableOneImage]
  decide

/-- The three marked core homology classes `x = oLoopP`, `y = oLoopY`, `b = oLoopB` are
`ℤ`-linearly independent in `OSpaceH1` (X l.569–581). -/
theorem tableOneCore_linearIndependent :
    LinearIndependent ℤ (![oLoopClass oLoopP, oLoopClass oLoopY, oLoopClass oLoopB] :
      Fin 3 → OSpaceH1) := by
  let e : OSpaceH1 ≃ₗ[ℤ] ℤ × ℤ × ℤ := tableOneCoreBasis.symm.toIntLinearEquiv
  refine LinearIndependent.of_comp e.toLinearMap ?_
  have heq : (e.toLinearMap ∘ ![oLoopClass oLoopP, oLoopClass oLoopY, oLoopClass oLoopB]) =
      ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] := by
    funext i
    fin_cases i
    · exact tableOneCoreBasis_symm_coreLoops.1
    · exact tableOneCoreBasis_symm_coreLoops.2.1
    · exact tableOneCoreBasis_symm_coreLoops.2.2.2.2.1
  rw [heq, Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  · simpa [Fin.sum_univ_three] using congrArg Prod.fst hg
  · simpa [Fin.sum_univ_three] using congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.1) hg
  · simpa [Fin.sum_univ_three] using congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.2) hg

/-- Every homomorphism from `PathGroup (physicalExterior p hp) (endBase p hp 0)` into a
commutative group annihilates the retained positive-longitude bar-03 perimeter (since it is a
commutator in `PathGroup`). -/
theorem positivePerimeter_map_commGroup {p : ℕ} {hp : Odd p} {A : Type*} [CommGroup A]
    (φ : PathGroup (MarkedSatellite.DrilledTube.physicalExterior p hp)
      (MarkedSatellite.DrilledTube.endBase p hp 0) →* A) :
    φ (pathClass (MarkedSatellite.DrilledTube.positivePerimeter p hp)) = 1 := by
  rw [MarkedSatellite.DrilledTube.positivePerimeter_class, map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

/-- After calibrating the self meridian and preferred longitude of a placed bar `0` in a
`KnotBarSphere` equipped with a `SphereGroupMarking`, `placedReading` evaluates the retained
positive-longitude perimeter `positivePerimeter p hp` to the marked external cuff `S.bars.ext 0`
and pins `S.bars.ext 0 = ⁅S.bars.selfA 0, S.bars.long 0⁆` (X l.876–884, 1117–1122). -/
theorem retained_perimeter_reads_ext {p p₂ : ℕ} {hp : Odd p} (S : KnotBarSphere p p₂)
    (M : SphereGroupMarking S)
    (f : C(MarkedSatellite.DrilledTube.physicalExterior p hp,
      (S.placedBar 0).marked.space.carrier))
    (tail : Path (S.placedBar 0).marked.space.basepoint
      (f (MarkedSatellite.DrilledTube.endBase p hp 0)))
    (ha : MarkedSatellite.DrilledTube.placedReading S f tail
      (MarkedSatellite.DrilledTube.endWord p hp 0 MarkedSatellite.innerMeridianOne) =
      S.bars.selfA 0)
    (hl : MarkedSatellite.DrilledTube.placedReading S f tail
      (pathClass (MarkedSatellite.DrilledTube.peripheralLoop p hp
        (MarkedSatellite.DrilledTube.closingLoop MarkedSatellite.DrilledTube.longitudeWinding))) =
      S.bars.long 0) :
    MarkedSatellite.DrilledTube.placedReading S f tail
        (pathClass (MarkedSatellite.DrilledTube.positivePerimeter p hp)) = S.bars.ext 0 ∧
      S.bars.ext 0 = ⁅S.bars.selfA 0, S.bars.long 0⁆ := by
  have hhom := MarkedSatellite.DrilledTube.retained_perimeter_homotopic S M f tail ha hl
  have hread : MarkedSatellite.DrilledTube.placedReading S f tail
      (pathClass (MarkedSatellite.DrilledTube.positivePerimeter p hp)) = S.bars.ext 0 := by
    let B := (S.placedBar 0).marked
    change B.groupEquiv (PathGroup.conjPath tail
      (PathGroup.map f (MarkedSatellite.DrilledTube.endBase p hp 0)
        (pathClass (MarkedSatellite.DrilledTube.positivePerimeter p hp)))) = S.bars.ext 0
    rw [PathGroup.map_pathClass, PathGroup.conjPath_pathClass, ← pathClass_eq hhom]
    exact B.external_eq
  refine ⟨hread, ?_⟩
  rw [← hread, MarkedSatellite.DrilledTube.positivePerimeter_class, map_commutatorElement, ha, hl]

/-- Retained bar-03 perimeter calibration and Table 1 core homology independence package
(X l.569–595, l.873–884, l.1117–1122). -/
structure RetainedCoreHomologyBridge where
  /-- Integral singular first-homology basis `(ℤ × ℤ × ℤ) ≃+ OSpaceH1` in Table 1 order. -/
  coreBasis : (ℤ × ℤ × ℤ) ≃+ OSpaceH1
  /-- Injectivity of `tableOneCoreClass`. -/
  coreClassInjective : Function.Injective tableOneCoreClass
  /-- Global dual winding coordinate formula for `coreBasis.symm`. -/
  dualWindingFormula : coreWindingCoords = coreBasis.symm.toAddMonoidHom
  /-- Global fiber winding evaluation on the marked meridians `x` and `y`. -/
  fiberWindingMarks :
    coreFiberWindingH1 .exchanged (oLoopClass oLoopP) = 1 ∧
    coreFiberWindingH1 .exchanged (oLoopClass oLoopY) = 0 ∧
    coreFiberWindingH1 .fixed (oLoopClass oLoopP) = 0 ∧
    coreFiberWindingH1 .fixed (oLoopClass oLoopY) = 1
  /-- `ℤ`-linear independence of the three marked Table 1 core classes. -/
  coreLinearIndependent :
    LinearIndependent ℤ (![oLoopClass oLoopP, oLoopClass oLoopY, oLoopClass oLoopB] :
      Fin 3 → OSpaceH1)
  /-- Exact coordinate rows of all ten explicitly read core loops under `coreBasis.symm`. -/
  tableOneCoordinates :
    coreBasis.symm (oLoopClass oLoopP) = (1, 0, 0) ∧
    coreBasis.symm (oLoopClass oLoopY) = (0, 1, 0) ∧
    coreBasis.symm (oLoopClass oLoopZ) = (-2, -1, 0) ∧
    coreBasis.symm (oLoopClass oLoopAEndCandidate) = (4, 1, -2) ∧
    coreBasis.symm (oLoopClass oLoopB) = (0, 0, 1) ∧
    coreBasis.symm (oLoopClass oLoopX5) = (-3, -1, 0) ∧
    coreBasis.symm (oLoopClass oLoopX7) = (-2, 0, 0) ∧
    coreBasis.symm (oLoopClass oLoopX8Candidate) = (2, 1, -1) ∧
    coreBasis.symm (oLoopClass oLoopX9Candidate) = (1, 0, -1) ∧
    coreBasis.symm (oLoopClass oLoopX11) = (-1, 0, 0)
  /-- Based commutator identity for the retained positive-longitude bar-03 perimeter. -/
  positivePerimeterClass : ∀ (p : ℕ) (hp : Odd p),
    pathClass (MarkedSatellite.DrilledTube.positivePerimeter p hp) =
      ⁅MarkedSatellite.DrilledTube.endWord p hp 0 MarkedSatellite.innerMeridianOne,
        pathClass (MarkedSatellite.DrilledTube.peripheralLoop p hp
          (MarkedSatellite.DrilledTube.closingLoop
            MarkedSatellite.DrilledTube.longitudeWinding))⁆
  /-- Placed bar-03 homotopy calibration to the marked external cuff `basedCuff 2`. -/
  retainedPerimeterHomotopic : ∀ {p p₂ : ℕ} {hp : Odd p} (S : KnotBarSphere p p₂)
    (_M : SphereGroupMarking S)
    (f : C(MarkedSatellite.DrilledTube.physicalExterior p hp,
      (S.placedBar 0).marked.space.carrier))
    (tail : Path (S.placedBar 0).marked.space.basepoint
      (f (MarkedSatellite.DrilledTube.endBase p hp 0))),
    MarkedSatellite.DrilledTube.placedReading S f tail
      (MarkedSatellite.DrilledTube.endWord p hp 0 MarkedSatellite.innerMeridianOne) =
      S.bars.selfA 0 →
    MarkedSatellite.DrilledTube.placedReading S f tail
      (pathClass (MarkedSatellite.DrilledTube.peripheralLoop p hp
        (MarkedSatellite.DrilledTube.closingLoop MarkedSatellite.DrilledTube.longitudeWinding))) =
      S.bars.long 0 →
    ((S.placedBar 0).marked.space.basedCuff 2).Homotopic
      ((tail.trans
        ((MarkedSatellite.DrilledTube.positivePerimeter p hp).map f.continuous)).trans tail.symm)
  /-- Placed reading pins the positive-longitude commutator convention for `S.bars.ext 0`. -/
  retainedPerimeterExt : ∀ {p p₂ : ℕ} {hp : Odd p} (S : KnotBarSphere p p₂)
    (_M : SphereGroupMarking S)
    (f : C(MarkedSatellite.DrilledTube.physicalExterior p hp,
      (S.placedBar 0).marked.space.carrier))
    (tail : Path (S.placedBar 0).marked.space.basepoint
      (f (MarkedSatellite.DrilledTube.endBase p hp 0))),
    MarkedSatellite.DrilledTube.placedReading S f tail
      (MarkedSatellite.DrilledTube.endWord p hp 0 MarkedSatellite.innerMeridianOne) =
      S.bars.selfA 0 →
    MarkedSatellite.DrilledTube.placedReading S f tail
      (pathClass (MarkedSatellite.DrilledTube.peripheralLoop p hp
        (MarkedSatellite.DrilledTube.closingLoop MarkedSatellite.DrilledTube.longitudeWinding))) =
      S.bars.long 0 →
    MarkedSatellite.DrilledTube.placedReading S f tail
        (pathClass (MarkedSatellite.DrilledTube.positivePerimeter p hp)) = S.bars.ext 0 ∧
      S.bars.ext 0 = ⁅S.bars.selfA 0, S.bars.long 0⁆

/-- Canonical instance of `RetainedCoreHomologyBridge`. -/
def RetainedCoreHomologyBridge.canonical : RetainedCoreHomologyBridge where
  coreBasis := tableOneCoreBasis
  coreClassInjective := tableOneCoreClass_injective
  dualWindingFormula := coreWindingCoords_eq_basis_symm
  fiberWindingMarks := coreFiberWindingH1_marks
  coreLinearIndependent := tableOneCore_linearIndependent
  tableOneCoordinates := tableOneCoreBasis_symm_coreLoops
  positivePerimeterClass := MarkedSatellite.DrilledTube.positivePerimeter_class
  retainedPerimeterHomotopic S M f tail ha hl :=
    MarkedSatellite.DrilledTube.retained_perimeter_homotopic S M f tail ha hl
  retainedPerimeterExt S M f tail ha hl :=
    retained_perimeter_reads_ext S M f tail ha hl

/-! ### Part 5: Unified four-plat crossing assembly -/

/-- Complete four-plat crossing exterior, meridian transport, presentation elimination,
exterior longitude marking, and retained Table 1 core homology assembly (Paper X §2
l.451–963, l.1034–1039). -/
structure FourPlatCrossingAssembly where
  /-- Chart-to-sphere π₁ and crossing overlap free-group package. -/
  overlap : FourPlatOverlapPackage
  /-- Crossing arcs, outside meridian whiskers, and lower-side sweep transport package. -/
  meridians : FourPlatMeridianTransport
  /-- Eliminated crossing-cover presentation and exterior longitude marking package. -/
  presentation : FourPlatExteriorPresentation
  /-- Retained bar-03 perimeter and Table 1 core homology independence package. -/
  coreHomology : RetainedCoreHomologyBridge

/-- Canonical four-plat crossing assembly combining all four packages. -/
def FourPlatCrossingAssembly.canonical : FourPlatCrossingAssembly where
  overlap := FourPlatOverlapPackage.canonical
  meridians := FourPlatMeridianTransport.canonical
  presentation := FourPlatExteriorPresentation.canonical
  coreHomology := RetainedCoreHomologyBridge.canonical

/-- Nonemptiness of the assembled four-plat crossing package (Paper X §2). -/
theorem exists_fourPlatCrossingAssembly : Nonempty FourPlatCrossingAssembly :=
  ⟨FourPlatCrossingAssembly.canonical⟩

end ExoticS4.KnotBar.Satellite.FourPlat

