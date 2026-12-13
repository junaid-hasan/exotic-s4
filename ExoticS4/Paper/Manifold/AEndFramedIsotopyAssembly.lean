/-
Paper X, Section 2.1 (A-End Framed Isotopy & Seam-3 Atlas Assembly, T3):
Unifying all 12 `Paper.Manifold` A-end slit-block chart, global chart, sector map,
puncture-disk transport, braid-time fiber flow, framed inverse half-turn isotopy,
ambient motion, configuration-space track, clockwise return, regular orbit, fixed-hole
leg section, and exchanged-slot `0|3` leaf modules into five coherent geometric pillars.
-/
module

public import ExoticS4.Paper.Manifold.AEndBlockCharts
public import ExoticS4.Paper.Manifold.AEndChart
public import ExoticS4.Paper.Manifold.AEndDiskTransport
public import ExoticS4.Paper.Manifold.AEndFiberFlow
public import ExoticS4.Paper.Manifold.AEndFramedIsotopy
public import ExoticS4.Paper.Manifold.AEndMotions
public import ExoticS4.Paper.Manifold.AEndOrbits
public import ExoticS4.Paper.Manifold.AEndReturn
public import ExoticS4.Paper.Manifold.AEndSections
public import ExoticS4.Paper.Manifold.AEndSectorMaps
public import ExoticS4.Paper.Manifold.AEndTracks
public import ExoticS4.Paper.Manifold.ExchangedAEndSlot

/-!
# A-End Framed Isotopy & Seam-3 Atlas Assembly (Paper X, §2.1 & T3)

This assembly combines 12 `Paper.Manifold` A-end modules into four geometric-topological packages
and a combined interface for Paper X, l.473–536 (and Table 1, row 0):

1. **Section 1 — A-End Slit-Block Charts, Sector Maps & Disk Transport Package
   (`AEndSlitChartsDiskPackage`)**:
   Unifies `AEndSectorMaps`, `AEndBlockCharts`, `AEndChart`, and `AEndDiskTransport`.
   Develops slit-root algebra and sign monodromy across the positive real ray, radial
   invariance and quadrant bounds of `aEndClock`, open-cover and four-quadrant overlap
   decompositions of `{w | 1 < ‖w‖}` by `aEndLower`, `aEndUpper`, `aEndLeft`, `aEndRight`,
   branch-by-branch formulas and puncture-invariance laws for `aEndFirstSector` and
   `aEndSecondSector`, the exact global source characterization
   `x ∈ aEndBundleChart.source ↔ 1 < ‖BundleSpace.proj x‖` and deck-involution symmetry of
   `aEndModelRegion`, and quantitative pairwise `2ε`-disjointness, isometry, and inverse
   transport laws for `aEndDiskPoint` and `exists_aEndFiniteDiskTransport`.

2. **Section 2 — A-End Fiber Flow, Tracks & Motions Package
   (`AEndFlowTracksMotionsPackage`)**:
   Unifies `AEndFiberFlow`, `AEndTracks`, and `AEndMotions`.
   Establishes the full groupoid and reparametrization algebra of `AEndPlaneMotion`
   (identity, associativity, inversion, radial twist addition), exact three-stage Artin
   braid `σ₂ σ₁ σ₂` junction coordinates and barycenter conservation `∑ j, track j = 3` for
   `aEndRigidTrack`, `aEndBraidTrack`, and `aEndTrackHomotopy`, stage-by-stage formulas for
   `aEndBraidMotion` and `aEndMiddleAngle`, and a bundled `AEndFiberFlowPackage` with
   compact-support fixation, inverse integral-curve transport, and one-parameter slices.

3. **Section 3 — A-End Return, Orbits & Fixed-Hole Sections Package
   (`AEndReturnOrbitsSectionsPackage`)**:
   Unifies `AEndReturn`, `AEndOrbits`, and `AEndSections` (bridged to `AEndChart`).
   Constructs the exact two-sided inverse `aEndReturnInv`, computes the puncture
   permutation `aEndReturn : (-1 ↔ 1, 3 ↦ 3)` and far-field support of `aEndReturn` and
   `rightHalfTwist`, bundles the four-overlap clockwise gluing law, proves that
   `aEndOrbitMove` is a continuous free principal `Circle`-action with exact quotient
   `ℂ \ {0, 4} × (1, ∞)` whose half-period `-1 ∈ Circle` is the deck involution
   `(a, w) ↦ (-a, w)`, lifts regular orbits into `OSpace` loops via `aEndChart.symm`,
   and proves the complete fixed-hole slope winding and `Circle.degree` table (`2, 0, 1`
   for `x₁, x₃, x₈`) on slots `1|3` and `2|3` together with the exact algebraic bridge
   `aEndLegCoordinate (a, w⁻¹) = a ^ 2 * w`.

4. **Section 4 — Framed Inverse Half-Turn Isotopy & Exchanged Slot `0|3` Package
   (`AEndFramedIsotopyExchangedSlotPackage`)**:
   Unifies `AEndFramedIsotopy` and `ExchangedAEndSlot` (bridged to `AEndBlockCharts`,
   `AEndSectorMaps`, `AEndReturn`, and `AEndSections`).
   Establishes puncture fixation, inverse isotopy laws, exact endpoint germ half-turns,
   the reciprocal middle/outer germ product invariant, endpoint formulas for
   `aEndLowerMotion` and `aEndLeftMotion`, bundle-chart reduction of `slotZeroThreeChart`
   off the filled core `s = 1`, orbit-norm conservation along torus slope loops,
   torus slope `Circle`-actions and pushed-in loops `slotZeroThreeLoop` in `OSpace`, and
   the exact `a - 3b` winding law and `Circle.degree` formula recovering the regular fiber
   `(3, 1)` of Paper X Table 1 row 0.

5. **Section 5 — Master A-End Framed Isotopy Unifying Assembly
   (`AEndSeamThreeMasterAssembly`)**:
   Combines all four section packages with `AEndSlotWindingComparison` across all three
   seam-3 slots (`1|3`, `2|3`, `0|3`) and proves three combined theorems across the 12
   `Paper.Manifold` A-end modules.
-/

set_option autoImplicit false

open Set Topology TopologicalSpace Metric
open ExoticS4.KnotBar
open scoped Manifold ContDiff unitInterval BigOperators

@[expose] public noncomputable section

namespace ExoticS4.Paper.Manifold.AEndFramedIsotopyAssembly

/-! ## Section 1: A-End Slit-Block Charts, Sector Maps & Disk Transport Package -/

section SlitChartsDisk

/-! ### Slit-Root Algebra & Clock Geometry (`AEndSectorMaps`) -/

/-- The left slit root vanishes only at the origin. -/
theorem aEndLeftRoot_ne_zero {w : ℂ} (hw : w ≠ 0) : aEndLeftRoot w ≠ 0 :=
  fun h ↦ hw ((aEndLeftRoot_sq w).symm.trans (by simp [h]))

/-- The second-block slit root vanishes only at the origin. -/
theorem aEndSecondRoot_ne_zero {w : ℂ} (hw : w ≠ 0) : aEndSecondRoot w ≠ 0 :=
  fun h ↦ hw ((aEndSecondRoot_sq w).symm.trans (by simp [h]))

/-- The squared norm of the left slit root equals the norm of the base coordinate. -/
theorem norm_aEndLeftRoot_sq (w : ℂ) : ‖aEndLeftRoot w‖ ^ 2 = ‖w‖ := by
  rw [← norm_pow, aEndLeftRoot_sq]

/-- The squared norm of the second-block slit root equals the norm of the base coordinate. -/
theorem norm_aEndSecondRoot_sq (w : ℂ) : ‖aEndSecondRoot w‖ ^ 2 = ‖w‖ := by
  rw [← norm_pow, aEndSecondRoot_sq]

/-- On the left half of the second slit block (`Re w < 1/2`), `aEndSecondRoot` is
`aEndLeftRoot`. -/
theorem aEndSecondRoot_of_left {w : ℂ} (hre : w.re < 1 / 2) :
    aEndSecondRoot w = aEndLeftRoot w := by
  rw [aEndSecondRoot, ite_eq_left hre]

/-- On the right half of the second slit block (`1/2 < Re w`), `aEndSecondRoot` is
the principal square root `Complex.sqrt`. -/
theorem aEndSecondRoot_of_right {w : ℂ} (hre : 1 / 2 < w.re) :
    aEndSecondRoot w = Complex.sqrt w := by
  rw [aEndSecondRoot, ite_eq_right hre.not_gt]

/-- On the lower-right overlap, the first-block left root agrees with the second-block root. -/
theorem aEndLeftRoot_eq_secondRoot_lowerRight {w : ℂ} (him : w.im < 0) (hre : 1 / 2 < w.re) :
    aEndLeftRoot w = aEndSecondRoot w := by
  rw [aEndLeftRoot_lower him, aEndSecondRoot_of_right hre]

/-- On the upper-right overlap, the first-block left root is the exact negative of the
second-block root (the half-turn sign monodromy across the positive real ray). -/
theorem aEndLeftRoot_eq_neg_secondRoot_upperRight {w : ℂ} (him : 0 < w.im)
    (hre : 1 / 2 < w.re) : aEndLeftRoot w = -aEndSecondRoot w := by
  rw [aEndLeftRoot_upper him, aEndSecondRoot_of_right hre]

/-- Global range of the clockwise slit parameter `aEndClock`. -/
theorem aEndClock_mem_Icc (w : ℂ) : aEndClock w ∈ Icc (-1 / 2 : ℝ) (3 / 2) := by
  have h1 : -Real.pi < Complex.arg (-w) := Complex.neg_pi_lt_arg (-w)
  have h2 : Complex.arg (-w) ≤ Real.pi := Complex.arg_le_pi (-w)
  have hd1 : -1 < Complex.arg (-w) / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith
  have hd2 : Complex.arg (-w) / Real.pi ≤ 1 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  unfold aEndClock
  exact ⟨by linarith, by linarith⟩

/-- Along the negative real ray, the clockwise slit parameter takes the midpoint value `1/2`. -/
theorem aEndClock_of_neg_real {r : ℝ} (hr : r < 0) : aEndClock (r : ℂ) = 1 / 2 := by
  have hpos : (0 : ℝ) < -r := neg_pos.mpr hr
  have harg : Complex.arg (-(r : ℂ)) = 0 := by
    rw [← Complex.ofReal_neg]
    exact Complex.arg_ofReal_of_nonneg hpos.le
  simp [aEndClock, harg]

/-- Radial invariance of `aEndClock` under positive real scaling. -/
theorem aEndClock_scale_pos {r : ℝ} (hr : 0 < r) (w : ℂ) :
    aEndClock ((r : ℂ) * w) = aEndClock w := by
  unfold aEndClock
  have hneg : -((r : ℂ) * w) = (r : ℂ) * (-w) := by ring
  rw [hneg, Complex.arg_ofReal_mul hr (-w)]

/-- On the lower-right quadrant (`Im w < 0`, `1/2 < Re w`), the framed correction has not
yet started (`aEndClock w ≤ 0`). -/
theorem aEndClock_le_zero_of_lowerRight {w : ℂ} (him : w.im < 0) (hre : 1 / 2 < w.re) :
    aEndClock w ≤ 0 := by
  have h : Real.pi / 2 ≤ Complex.arg (-w) := by
    apply le_of_not_gt
    rw [Complex.arg_lt_pi_div_two_iff]
    simp only [Complex.neg_re, Complex.neg_im, Right.neg_pos_iff, Left.neg_neg_iff, neg_eq_zero]
    exact fun hn ↦ hn.elim (fun h' ↦ by linarith) fun h' ↦
      h'.elim him.not_gt (fun h'' ↦ by simp [h''] at him)
  unfold aEndClock
  rw [sub_nonpos, le_div_iff₀ Real.pi_pos]
  linarith

/-- On the upper-right quadrant (`0 < Im w`, `1/2 < Re w`), the framed correction has already
finished (`1 ≤ aEndClock w`). -/
theorem aEndClock_one_le_of_upperRight {w : ℂ} (him : 0 < w.im) (hre : 1 / 2 < w.re) :
    1 ≤ aEndClock w := by
  have h : Complex.arg (-w) ≤ -(Real.pi / 2) := by
    apply le_of_not_gt
    rw [Complex.neg_pi_div_two_lt_arg_iff]
    simp only [Complex.neg_re, Complex.neg_im, Right.neg_pos_iff, Left.nonneg_neg_iff]
    exact fun hn ↦ hn.elim (fun h' ↦ by linarith) him.not_ge
  unfold aEndClock
  rw [le_sub_iff_add_le]
  have hh := (div_le_div_iff_of_pos_right Real.pi_pos).mpr h
  have he : -(Real.pi / 2) / Real.pi = -(1 / 2) := by field_simp
  linarith [he ▸ hh]

/-- On the closed left half-plane (`Re w ≤ 0`), `aEndClock` stays inside `[0, 1]`. -/
theorem aEndClock_mem_unit_of_re_nonpos {w : ℂ} (hre : w.re ≤ 0) :
    aEndClock w ∈ Icc (0 : ℝ) 1 := by
  have hre_neg : 0 ≤ (-w).re := by simp [hre]
  have habs : |Complex.arg (-w)| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr hre_neg
  have hle : Complex.arg (-w) ≤ Real.pi / 2 := (abs_le.mp habs).2
  have hge : -(Real.pi / 2) ≤ Complex.arg (-w) := (abs_le.mp habs).1
  have hd1 : Complex.arg (-w) / Real.pi ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  have hd2 : -(1 / 2) ≤ Complex.arg (-w) / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith
  unfold aEndClock
  exact ⟨by linarith, by linarith⟩

/-- `aEndClock` is smooth on the entire opposite slit domain `halfTurnSlitB`. -/
theorem contDiffOn_aEndClock_slitB : ContDiffOn ℝ ∞ aEndClock halfTurnSlitB :=
  fun _ hw ↦ (contDiffAt_aEndClock hw).contDiffWithinAt

/-! ### Open-Sector Cover & Four-Quadrant Overlap Geometry (`AEndBlockCharts`) -/

/-- The lower and upper A-end domains of the first slit block are disjoint. -/
theorem disjoint_aEndLower_aEndUpper : Disjoint (aEndLower : Set ℂ) aEndUpper :=
  Set.disjoint_left.mpr fun _ ha hb ↦ lt_asymm ha.2 hb.2

/-- The left and right A-end domains of the second slit block are disjoint. -/
theorem disjoint_aEndLeft_aEndRight : Disjoint (aEndLeft : Set ℂ) aEndRight :=
  Set.disjoint_left.mpr fun _ ha hb ↦ lt_asymm ha.2.2 hb.2.2

/-- `aEndLower` and `aEndUpper` partition the A-end portion `{w | 1 < ‖w‖ ∧ w ∈ baseA}` of
the first base block. -/
theorem aEndLower_union_aEndUpper :
    (aEndLower : Set ℂ) ∪ aEndUpper = {w : ℂ | 1 < ‖w‖ ∧ w ∈ baseA} := by
  ext w
  exact aEndFirstCoordinates_target aEndFramedIsotopy (0, w)

/-- `aEndLeft` and `aEndRight` partition the A-end portion `{w | 1 < ‖w‖ ∧ w ∈ baseB}` of
the second base block. -/
theorem aEndLeft_union_aEndRight :
    (aEndLeft : Set ℂ) ∪ aEndRight = {w : ℂ | 1 < ‖w‖ ∧ w ∈ baseB} := by
  ext w
  exact aEndSecondCoordinates_target aEndFramedIsotopy (0, w)

/-- Together, all four open slit-block domains cover the entire punctured exterior
`{w | 1 < ‖w‖}`. -/
theorem aEndFourSectors_cover_exterior :
    ((aEndLower : Set ℂ) ∪ aEndUpper) ∪ ((aEndLeft : Set ℂ) ∪ aEndRight) =
      {w : ℂ | 1 < ‖w‖} := by
  rw [aEndLower_union_aEndUpper, aEndLeft_union_aEndRight]
  ext w
  simp only [mem_union, mem_ofPred_eq, ← and_or_left]
  refine and_iff_left_of_imp fun hw ↦ ?_
  have h01 : w ≠ 0 ∧ w ≠ 1 := by
    constructor <;> intro he <;> norm_num [he] at hw
  rw [← mem_union, baseA_union_baseB]
  exact h01

/-- Lower-left overlap of the two A-end slit-block bases. -/
theorem aEndLower_inter_aEndLeft :
    (aEndLower : Set ℂ) ∩ aEndLeft = {w : ℂ | 1 < ‖w‖ ∧ w.im < 0 ∧ w.re < 1 / 2} := by
  ext w
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h1.2, h2.2.2⟩, fun ⟨hn, hi, hr⟩ ↦ ?_⟩
  exact ⟨⟨hn, hi⟩, ⟨hn, ⟨hr.ne, Or.inl hi.ne⟩, hr⟩⟩

/-- Lower-right overlap of the two A-end slit-block bases. -/
theorem aEndLower_inter_aEndRight :
    (aEndLower : Set ℂ) ∩ aEndRight = {w : ℂ | 1 < ‖w‖ ∧ w.im < 0 ∧ 1 / 2 < w.re} := by
  ext w
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h1.2, h2.2.2⟩, fun ⟨hn, hi, hr⟩ ↦ ?_⟩
  exact ⟨⟨hn, hi⟩, ⟨hn, ⟨hr.ne', Or.inl hi.ne⟩, hr⟩⟩

/-- Upper-left overlap of the two A-end slit-block bases. -/
theorem aEndUpper_inter_aEndLeft :
    (aEndUpper : Set ℂ) ∩ aEndLeft = {w : ℂ | 1 < ‖w‖ ∧ 0 < w.im ∧ w.re < 1 / 2} := by
  ext w
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h1.2, h2.2.2⟩, fun ⟨hn, hi, hr⟩ ↦ ?_⟩
  exact ⟨⟨hn, hi⟩, ⟨hn, ⟨hr.ne, Or.inl hi.ne'⟩, hr⟩⟩

/-- Upper-right overlap of the two A-end slit-block bases. -/
theorem aEndUpper_inter_aEndRight :
    (aEndUpper : Set ℂ) ∩ aEndRight = {w : ℂ | 1 < ‖w‖ ∧ 0 < w.im ∧ 1 / 2 < w.re} := by
  ext w
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h1.2, h2.2.2⟩, fun ⟨hn, hi, hr⟩ ↦ ?_⟩
  exact ⟨⟨hn, hi⟩, ⟨hn, ⟨hr.ne', Or.inl hi.ne'⟩, hr⟩⟩

/-- Every `aEndAmbientChart` preserves the base coordinate in both directions. -/
theorem aEndAmbientChart_snd (U : TopologicalSpace.Opens ℂ) (F : AEndPlaneMotion ℝ)
    (τ : ℂ → ℝ) (r : ℂ → ℂ) (hτ : ContDiffOn ℝ ∞ τ U) (hr : ContDiffOn ℝ ∞ r U)
    (hn : ∀ w ∈ U, r w ≠ 0) (p : ℂ × ℂ) :
    (aEndAmbientChart U F τ r hτ hr hn p).2 = p.2 ∧
      ((aEndAmbientChart U F τ r hτ hr hn).symm p).2 = p.2 :=
  ⟨rfl, rfl⟩

/-- When the ambient fiber motion fixes the middle puncture `1`, the zero section `a = 0`
maps back to the middle puncture `(1, w)`. -/
theorem aEndAmbientChart_symm_zero_fst (U : TopologicalSpace.Opens ℂ) (F : AEndPlaneMotion ℝ)
    (τ : ℂ → ℝ) (r : ℂ → ℂ) (hτ : ContDiffOn ℝ ∞ τ U) (hr : ContDiffOn ℝ ∞ r U)
    (hn : ∀ w ∈ U, r w ≠ 0) {w : ℂ} (hfix : F.atTime (τ w) 1 = 1) :
    (aEndAmbientChart U F τ r hτ hr hn).symm (0, w) = (1, w) := by
  change (F.atTime (τ w) (1 + 0 * r w), w) = (1, w)
  simp [hfix]

/-! ### Sector-Map Branch Laws & Puncture Invariance (`AEndSectorMaps`, `AEndChart`) -/

/-- The right half-twist preserves the punctured fiber `ℂ \ {-1, 1, 3}`. -/
theorem rightHalfTwist_mem_punctures_iff (z : ℂ) :
    rightHalfTwist z ∈ punctures ↔ z ∈ punctures := by
  obtain ⟨hp, hq, hy⟩ := rightHalfTwist_punctures
  have hinj : Function.Injective rightHalfTwist := twist_injective 2 Real.pi twistProfile
  constructor
  · intro hz
    simp only [punctures, mem_insert_iff, mem_singleton_iff] at hz ⊢
    rcases hz with h | h | h
    · exact Or.inl (hinj (h.trans hp.symm))
    · exact Or.inr (Or.inr (hinj (h.trans hy.symm)))
    · exact Or.inr (Or.inl (hinj (h.trans hq.symm)))
  · intro hz
    simp only [punctures, mem_insert_iff, mem_singleton_iff] at hz ⊢
    rcases hz with rfl | rfl | rfl
    · exact Or.inl hp
    · exact Or.inr (Or.inr hq)
    · exact Or.inr (Or.inl hy)

/-- `halfTwist (-1)` preserves the puncture set. -/
theorem halfTwist_neg_mem_punctures_iff (z : ℂ) :
    halfTwist (-1) z ∈ punctures ↔ z ∈ punctures := by
  have h : halfTwist (-1) z ∉ punctures ↔ z ∉ punctures := by
    refine ⟨fun hn ↦ ?_, halfTwist_notMem (.inr rfl)⟩
    simpa only [halfTwist, neg_one_mul, one_mul, twist_twist_neg] using
      halfTwist_notMem (.inl rfl) hn
  exact not_iff_not.mp h

/-- `fullTwist (-1)` preserves the puncture set. -/
theorem fullTwist_neg_mem_punctures_iff (z : ℂ) :
    fullTwist (-1) z ∈ punctures ↔ z ∈ punctures := by
  have h : fullTwist (-1) z ∉ punctures ↔ z ∉ punctures := by
    refine ⟨fun hn ↦ ?_, fullTwist_notMem (.inr rfl)⟩
    simpa only [fullTwist, neg_one_mul, one_mul, twist_twist_neg] using
      fullTwist_notMem (.inl rfl) hn
  exact not_iff_not.mp h

/-- Every framed isotopy preserves the puncture set at every parameter `s`. -/
theorem aEndFramedIsotopy_mem_punctures_iff (K : AEndFramedIsotopy) (s : ℝ) (z : ℂ) :
    K.motion.atTime s z ∈ punctures ↔ z ∈ punctures := by
  constructor
  · intro hz
    have hfix := K.fixed s (K.motion.atTime s z) hz
    exact ((K.motion.atTime s).injective hfix) ▸ hz
  · intro hz
    rw [K.fixed s z hz]
    exact hz

/-- The first-block sector map preserves the punctured fiber for every base point `w`. -/
theorem aEndFirstSector_mem_punctures_iff (K : AEndFramedIsotopy) (w g : ℂ) :
    aEndFirstSector K w g ∈ punctures ↔ g ∈ punctures := by
  unfold aEndFirstSector
  split <;> simp only [aEndReturn, halfTwist_neg_mem_punctures_iff,
    fullTwist_neg_mem_punctures_iff, rightHalfTwist_mem_punctures_iff,
    aEndFramedIsotopy_mem_punctures_iff]

/-- The second-block sector map preserves the punctured fiber for every base point `w`. -/
theorem aEndSecondSector_mem_punctures_iff (K : AEndFramedIsotopy) (w g : ℂ) :
    aEndSecondSector K w g ∈ punctures ↔ g ∈ punctures := by
  unfold aEndSecondSector
  split <;> simp only [aEndReturn, halfTwist_neg_mem_punctures_iff,
    fullTwist_neg_mem_punctures_iff, rightHalfTwist_mem_punctures_iff,
    aEndFramedIsotopy_mem_punctures_iff]

/-- Affine root-scaling translates the three punctures `{-1, 1, 3}` to `a = 0` and
`a² w = 4`. -/
theorem aEnd_affine_notMem_punctures_iff {a r w : ℂ} (hr : r ^ 2 = w) (hw : w ≠ 0) :
    1 + a * r ∉ punctures ↔ a ≠ 0 ∧ a ^ 2 * w ≠ 4 := by
  have hr' : r ≠ 0 := fun h ↦ hw (hr.symm.trans (by simp [h]))
  have hpow : a ^ 2 * w = 4 ↔ a * r = 2 ∨ a * r = -2 := by
    rw [← hr, ← mul_pow, show (4 : ℂ) = 2 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg]
  have hp : 1 + a * r = -1 ↔ a * r = -2 := by
    constructor <;> intro h <;> linear_combination h
  have hq : 1 + a * r = 1 ↔ a = 0 := by
    have he : 1 + a * r = 1 ↔ a * r = 0 := by
      constructor <;> intro h <;> linear_combination h
    rw [he, mul_eq_zero, or_iff_left hr']
  have hy : 1 + a * r = 3 ↔ a * r = 2 := by
    constructor <;> intro h <;> linear_combination h
  simp only [punctures, mem_insert_iff, mem_singleton_iff, hp, hq, hy, ne_eq, hpow]
  tauto

/-- On the upper-left overlap (`0 < Im w`, `Re w < 1/2`), both slit-block sector maps
coincide identically. -/
theorem aEndFirstSector_eq_secondSector_upperLeft (K : AEndFramedIsotopy) {w : ℂ}
    (him : 0 < w.im) (hre : w.re < 1 / 2) (g : ℂ) :
    aEndFirstSector K w g = aEndSecondSector K w g := by
  simp only [aEndFirstSector, aEndSecondSector, him.not_gt, hre, ite_false, ite_true]

/-- On the lower-right overlap (`Im w < 0`, `1/2 < Re w`), the first-block sector map is
independent of the framed isotopy `K`. -/
theorem aEndFirstSector_lowerRight (K : AEndFramedIsotopy) {w : ℂ}
    (him : w.im < 0) (hre : 1 / 2 < w.re) (g : ℂ) :
    aEndFirstSector K w g = fullTwist (-1) (rightHalfTwist g) := by
  simp [aEndFirstSector, him, K.start _ (aEndClock_le_zero_of_lowerRight him hre)]

/-- On the upper-right overlap (`0 < Im w`, `1/2 < Re w`), the first-block sector map
evaluates to `rightHalfTwist (2 - g)` via `K.cut_return`, independent of `K`. -/
theorem aEndFirstSector_upperRight (K : AEndFramedIsotopy) {w : ℂ}
    (him : 0 < w.im) (hre : 1 / 2 < w.re) (g : ℂ) :
    aEndFirstSector K w g = rightHalfTwist (2 - g) := by
  simp only [aEndFirstSector, him.not_gt, ite_false]
  exact K.cut_return (aEndClock_one_le_of_upperRight him hre) g

/-- For fixed base point `w`, the first-block sector map is injective in the fiber variable. -/
theorem aEndFirstSector_injective (K : AEndFramedIsotopy) (w : ℂ) :
    Function.Injective (aEndFirstSector K w) := by
  unfold aEndFirstSector
  split
  · exact (twist_injective 2 _ _).comp
      ((twist_injective 2 _ _).comp (K.motion.atTime (aEndClock w)).injective)
  · exact (twist_injective 0 _ _).comp ((twist_injective 2 _ _).comp
      ((twist_injective 2 _ _).comp (K.motion.atTime (aEndClock w)).injective))

/-- For fixed base point `w`, the second-block sector map is injective in the fiber
variable. -/
theorem aEndSecondSector_injective (K : AEndFramedIsotopy) (w : ℂ) :
    Function.Injective (aEndSecondSector K w) := by
  unfold aEndSecondSector
  split
  · exact (twist_injective 0 _ _).comp ((twist_injective 2 _ _).comp
      ((twist_injective 2 _ _).comp (K.motion.atTime (aEndClock w)).injective))
  · exact twist_injective 2 _ _

/-! ### Global A-End Model Region, Bundle Chart & `OSpace` Chart (`AEndChart`) -/

/-- Membership characterization for the global A-end model region. -/
theorem mem_aEndModelRegion_iff (p : ℂ × ℂ) :
    p ∈ aEndModelRegion ↔ 1 < ‖p.2‖ ∧ p.1 ≠ 0 ∧ p.1 ^ 2 * p.2 ≠ 4 := Iff.rfl

/-- Every point of `aEndModelRegion` has nonzero base coordinate distinct from `1`. -/
theorem aEndModelRegion_snd_ne_zero_one {p : ℂ × ℂ} (hp : p ∈ aEndModelRegion) :
    p.2 ≠ 0 ∧ p.2 ≠ 1 := by
  have hw := hp.1
  constructor <;> intro h <;> norm_num [h] at hw

/-- The deck involution `(a, w) ↦ (-a, w)` preserves `aEndModelRegion`. -/
theorem aEndModelRegion_neg_fst_iff (a w : ℂ) :
    (-a, w) ∈ aEndModelRegion ↔ (a, w) ∈ aEndModelRegion := by
  simp [mem_aEndModelRegion_iff]

/-- The source of the global bundle chart `aEndBundleChart` is precisely the exterior collar
`{x : BundleSpace | 1 < ‖BundleSpace.proj x‖}`. -/
theorem aEndBundleChart_source_iff (x : BundleSpace) :
    x ∈ aEndBundleChart.source ↔ 1 < ‖BundleSpace.proj x‖ := by
  constructor
  · intro hx
    have htar : aEndBundleChart x ∈ (aEndModelRegion : Set (ℂ × ℂ)) := by
      rw [← aEndBundleChart_target]
      exact aEndBundleChart.map_source hx
    rw [← aEndBundleChart_snd hx]
    exact htar.1
  · intro hx
    rw [aEndBundleChart, OpenGlue.partialHomeomorph_source]
    obtain ⟨p | p, rfl⟩ := OpenGlue.mk_surjective x
    · exact Or.inl ⟨p, (aEndBlockAChart_source aEndFramedIsotopy p).mpr hx, rfl⟩
    · exact Or.inr ⟨p, (aEndBlockBChart_source aEndFramedIsotopy p).mpr hx, rfl⟩

/-- The inverse of `aEndBundleChart` maps every point `(a, w) ∈ aEndModelRegion` into the
fiber over `w`. -/
theorem aEndBundleChart_symm_proj {p : ℂ × ℂ} (hp : p ∈ aEndModelRegion) :
    BundleSpace.proj (aEndBundleChart.symm p) = p.2 := by
  have ht : p ∈ aEndBundleChart.target := aEndBundleChart_target.symm ▸ hp
  have hs : aEndBundleChart.symm p ∈ aEndBundleChart.source :=
    aEndBundleChart.map_target ht
  rw [← aEndBundleChart_snd hs, aEndBundleChart.right_inv ht]

/-- On `BundleSpace` points pushed into `OSpace`, `aEndChart` coincides with
`aEndBundleChart`. -/
theorem aEndChart_bundleOpenInclusion (x : BundleSpace) :
    aEndChart (bundleOpenInclusion x) = aEndBundleChart x := by
  have hx' : x ∈ bundleOpenInclusion.source := by simp [bundleInclusion_source]
  change aEndBundleChart (bundleOpenInclusion.symm (bundleOpenInclusion x)) =
    aEndBundleChart x
  rw [bundleOpenInclusion.left_inv hx']

/-- The inverse of `aEndChart` factors through `bundleOpenInclusion` and
`aEndBundleChart.symm`. -/
theorem aEndChart_symm_eq (p : ℂ × ℂ) :
    aEndChart.symm p = bundleOpenInclusion (aEndBundleChart.symm p) := rfl

/-- Exact source characterization of `aEndChart` inside `OSpace`. -/
theorem aEndChart_source_eq :
    aEndChart.source = bundleOpenInclusion '' {x : BundleSpace | 1 < ‖BundleSpace.proj x‖} := by
  ext y
  constructor
  · intro hy
    have htar : aEndChart y ∈ (aEndModelRegion : Set (ℂ × ℂ)) := by
      rw [← aEndChart_target]
      exact aEndChart.map_source hy
    have htB : aEndChart y ∈ aEndBundleChart.target := aEndBundleChart_target.symm ▸ htar
    refine ⟨aEndBundleChart.symm (aEndChart y), ?_, ?_⟩
    · exact (aEndBundleChart_source_iff _).mp (aEndBundleChart.map_target htB)
    · rw [← aEndChart_symm_eq, aEndChart.left_inv hy]
  · rintro ⟨x, hx, rfl⟩
    have hxB : x ∈ aEndBundleChart.source := (aEndBundleChart_source_iff x).mpr hx
    have hxI : x ∈ bundleOpenInclusion.source := by simp [bundleInclusion_source]
    refine ⟨bundleOpenInclusion.map_source hxI, ?_⟩
    simpa [bundleOpenInclusion.left_inv hxI] using hxB

/-- On the right half of the second slit block (`1/2 < Re w`), `aEndBundleChart.symm (a, w)`
is given directly by `rightHalfTwist (1 + a * √w)` in `blockB`, independent of the framed
isotopy. -/
theorem aEndBundleChart_symm_of_right {p : ℂ × ℂ} (hp : p ∈ aEndModelRegion)
    (hre : 1 / 2 < p.2.re) :
    ∃ y : blockB, (y : ℂ × ℂ) = (rightHalfTwist (1 + p.1 * Complex.sqrt p.2), p.2) ∧
      aEndBundleChart.symm p = OpenGlue.inr bundleGlue y := by
  have hb : p.2 ∈ baseB := by
    refine ⟨hre.ne', ?_⟩
    by_cases him : p.2.im = 0
    · have hnorm : ‖p.2‖ = p.2.re := by
        have hEq : p.2 = (p.2.re : ℂ) := Complex.ext rfl (by simpa using him)
        calc
          ‖p.2‖ = ‖(p.2.re : ℂ)‖ := congrArg norm hEq
          _ = p.2.re := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact Or.inr (Or.inr (by linarith [hp.1]))
    · exact Or.inl him
  have htB : p ∈ (aEndBlockBChart aEndFramedIsotopy).target :=
    (aEndBlockBChart_target aEndFramedIsotopy p).mpr ⟨hp, hb⟩
  refine ⟨(aEndBlockBChart aEndFramedIsotopy).symm p, ?_, ?_⟩
  · have ht2 : p ∈ (aEndSecondCoordinates aEndFramedIsotopy).target :=
      (aEndSecondCoordinates_target aEndFramedIsotopy p).mpr ⟨hp.1, hb⟩
    have hsub : (((aEndBlockBChart aEndFramedIsotopy).symm p : blockB) : ℂ × ℂ) =
        (aEndSecondCoordinates aEndFramedIsotopy).symm p :=
      (aEndSecondCoordinates aEndFramedIsotopy).subtypeRestr_symm_apply
        (inferInstance : Nonempty blockB) htB
    rw [hsub, aEndSecondCoordinates_symm aEndFramedIsotopy ht2]
    simp only [aEndSecondSector, aEndSecondRoot, hre.not_gt, ite_false]
  · exact OpenGlue.partialHomeomorph_symm_right _ _
      (aEndBlock_agree aEndFramedIsotopy) (aEndBlock_inj aEndFramedIsotopy) htB

/-! ### Quantitative Disk Transport & Pairwise Disjointness (`AEndDiskTransport`) -/

/-- For the two outer punctures (`j ≠ 1`), `aEndDiskAngle` coincides with the rigid angle
`aEndAngle t`. -/
theorem aEndDiskAngle_of_ne_one (s t : ℝ) {j : Fin 3} (hj : j ≠ 1) :
    aEndDiskAngle s t j = aEndAngle t := by
  simp [aEndDiskAngle, hj]

/-- At `s ≤ 0`, `aEndDiskAngle` is the rigid angle `aEndAngle t` for all three punctures. -/
theorem aEndDiskAngle_of_nonpos {s : ℝ} (hs : s ≤ 0) (t : ℝ) (j : Fin 3) :
    aEndDiskAngle s t j = aEndAngle t := by
  simp [aEndDiskAngle, Real.smoothTransition.zero_of_nonpos hs]

/-- At `1 ≤ s` and the middle puncture `j = 1`, `aEndDiskAngle` equals `aEndMiddleAngle t`. -/
theorem aEndDiskAngle_middle_of_one_le {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    aEndDiskAngle s t 1 = aEndMiddleAngle t := by
  simp [aEndDiskAngle, Real.smoothTransition.one_of_one_le hs]

/-- At offset `d = 0`, `aEndDiskPoint` recovers the exact puncture center
`aEndTrackHomotopy s t j`. -/
@[simp]
theorem aEndDiskPoint_zero (s t : ℝ) (j : Fin 3) :
    aEndDiskPoint s t j 0 = aEndTrackHomotopy s t j := by
  simp [aEndDiskPoint]

/-- Distance from a disk point to its moving puncture center equals `‖d‖`. -/
theorem dist_aEndDiskPoint_center (s t : ℝ) (j : Fin 3) (d : ℂ) :
    dist (aEndDiskPoint s t j d) (aEndTrackHomotopy s t j) = ‖d‖ := by
  rw [dist_eq_norm, aEndDiskPoint, add_sub_cancel_left, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For fixed `(s, t, j)`, the disk parametrization `d ↦ aEndDiskPoint s t j d` is an
isometry of `ℂ`. -/
theorem isometry_aEndDiskPoint (s t : ℝ) (j : Fin 3) :
    Isometry (aEndDiskPoint s t j) := by
  refine Isometry.of_dist_eq fun d₁ d₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, aEndDiskPoint, aEndDiskPoint]
  have hsub :
      aEndTrackHomotopy s t j + d₁ * Complex.exp ((aEndDiskAngle s t j : ℂ) * Complex.I) -
        (aEndTrackHomotopy s t j + d₂ * Complex.exp ((aEndDiskAngle s t j : ℂ) * Complex.I)) =
      (d₁ - d₂) * Complex.exp ((aEndDiskAngle s t j : ℂ) * Complex.I) := by ring
  rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- If the centers of two distinct punctures are separated by at least `4ε`, then their
closed `ε`-disks are separated by at least `2ε` (in particular, disjoint). -/
theorem two_mul_le_dist_aEndDiskPoint {ε s t : ℝ} {i j : Fin 3} {d₁ d₂ : ℂ}
    (hsep : 4 * ε ≤ dist (aEndTrackHomotopy s t i) (aEndTrackHomotopy s t j))
    (hd₁ : ‖d₁‖ ≤ ε) (hd₂ : ‖d₂‖ ≤ ε) :
    2 * ε ≤ dist (aEndDiskPoint s t i d₁) (aEndDiskPoint s t j d₂) := by
  have h1 := dist_triangle (aEndTrackHomotopy s t i) (aEndDiskPoint s t i d₁)
    (aEndTrackHomotopy s t j)
  have h2 := dist_triangle (aEndDiskPoint s t i d₁) (aEndDiskPoint s t j d₂)
    (aEndTrackHomotopy s t j)
  rw [dist_comm (aEndTrackHomotopy s t i) (aEndDiskPoint s t i d₁),
    dist_aEndDiskPoint_center] at h1
  rw [dist_aEndDiskPoint_center] at h2
  linarith

/-- Bundled witness of the finite disk transport flow together with uniform center separation
and boundedness bounds (`AEndDiskTransport`). -/
structure AEndDiskTransportData where
  /-- The two-parameter ambient plane flow transporting all three puncture disks. -/
  flow : AEndPlaneMotion (ℝ × ℝ)
  /-- Uniform disk radius `ε ∈ (0, 1/8]`. -/
  ε : ℝ
  /-- Uniform outer radius `R > 4` outside which the flow is the identity. -/
  R : ℝ
  /-- Center separation lower bound radius `εSep ∈ (0, 1/8]`. -/
  εSep : ℝ
  /-- Center containment radius `centerRadius > 4`. -/
  centerRadius : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 8
  R_gt_four : 4 < R
  εSep_pos : 0 < εSep
  εSep_le : εSep ≤ 1 / 8
  centerRadius_gt_four : 4 < centerRadius
  at_zero_s : ∀ t z, flow.atTime (0, t) z = z
  at_zero_t : ∀ s z, flow.atTime (s, 0) z = z
  at_infinity : ∀ s t z, R < ‖z - 1‖ → flow.atTime (s, t) z = z
  disk_bound : ∀ s t, t ∈ Icc (0 : ℝ) 1 → ∀ j d, ‖d‖ ≤ ε →
    ‖aEndDiskPoint s t j d - 1‖ ≤ R
  disk_transport : ∀ s t, t ∈ Icc (0 : ℝ) 1 → ∀ j d, ‖d‖ ≤ ε →
    flow.atTime (s, t) (aEndDiskPoint 0 t j d) = aEndDiskPoint s t j d
  center_sep : ∀ s t, t ∈ Icc (-1 : ℝ) 2 → ∀ i j, i ≠ j →
    4 * εSep ≤ dist (aEndTrackHomotopy s t i) (aEndTrackHomotopy s t j)
  center_bound : ∀ s t, t ∈ Icc (-1 : ℝ) 2 → ∀ i,
    ‖aEndTrackHomotopy s t i - 1‖ ≤ centerRadius

/-- Existence of the bundled `AEndDiskTransportData` witness. -/
theorem nonempty_aEndDiskTransportData : Nonempty AEndDiskTransportData := by
  obtain ⟨L, ε, R, hε, hε', hR, hL0, hLt0, hLfar, hDnear, hLdisk⟩ :=
    exists_aEndFiniteDiskTransport
  obtain ⟨εs, Rc, hεs, hεs', hRc, hsep, hcb⟩ := exists_aEndDiskBounds
  exact ⟨⟨L, ε, R, εs, Rc, hε, hε', hR, hεs, hεs', hRc, hL0, hLt0, hLfar,
    hDnear, hLdisk, hsep, hcb⟩⟩

/-- Canonical `AEndDiskTransportData` witness chosen from `exists_aEndFiniteDiskTransport`
and `exists_aEndDiskBounds`. -/
def canonicalAEndDiskTransportData : AEndDiskTransportData :=
  Classical.choice nonempty_aEndDiskTransportData

/-- The disk transport flow sends each rigid puncture center to the homotopy center
`aEndTrackHomotopy s t j`. -/
theorem AEndDiskTransportData.transport_center (D : AEndDiskTransportData) (s : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin 3) :
    D.flow.atTime (s, t) (aEndRigidTrack t j) = aEndTrackHomotopy s t j := by
  have h0 : aEndDiskPoint 0 t j 0 = aEndRigidTrack t j := by
    rw [aEndDiskPoint_zero, aEndTrackHomotopy_of_nonpos le_rfl]
  have hd : ‖(0 : ℂ)‖ ≤ D.ε := by simpa using D.ε_pos.le
  simpa only [h0, aEndDiskPoint_zero] using D.disk_transport s t ht j 0 hd

/-- At comparison parameter `s = 1`, the disk transport flow carries each rigid puncture
center directly onto the three-twist braid center `aEndBraidTrack t j`. -/
theorem AEndDiskTransportData.transport_center_one (D : AEndDiskTransportData)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin 3) :
    D.flow.atTime (1, t) (aEndRigidTrack t j) = aEndBraidTrack t j := by
  rw [D.transport_center 1 ht j, aEndTrackHomotopy_of_one_le le_rfl]

/-- Inverse disk transport restores every transported disk point back to its initial
position at `s = 0`. -/
theorem AEndDiskTransportData.symm_disk_transport (D : AEndDiskTransportData) (s : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin 3) {d : ℂ} (hd : ‖d‖ ≤ D.ε) :
    (D.flow.atTime (s, t)).symm (aEndDiskPoint s t j d) = aEndDiskPoint 0 t j d := by
  rw [← D.disk_transport s t ht j d hd, Diffeomorph.symm_apply_apply]

/-- The inverse flow is also the identity outside the radius-`R` disk around `1`. -/
theorem AEndDiskTransportData.symm_at_infinity (D : AEndDiskTransportData) (s t : ℝ)
    {z : ℂ} (hz : D.R < ‖z - 1‖) : (D.flow.atTime (s, t)).symm z = z := by
  have h := D.at_infinity s t z hz
  apply (D.flow.atTime (s, t)).injective
  change D.flow.atTime (s, t) ((D.flow.atTime (s, t)).symm z) = D.flow.atTime (s, t) z
  rw [Diffeomorph.apply_symm_apply, h]

/-- Section 1 bundled package unifying `AEndSectorMaps`, `AEndBlockCharts`, `AEndChart`,
and `AEndDiskTransport`. -/
structure AEndSlitChartsDiskPackage where
  /-- The underlying framed isotopy driving the slit-block and global charts. -/
  isotopy : AEndFramedIsotopy
  /-- First-block ambient A-end coordinate chart. -/
  firstCoords : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)
  /-- Second-block ambient A-end coordinate chart. -/
  secondCoords : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)
  /-- Global A-end chart on `BundleSpace`. -/
  bundleChart : OpenPartialHomeomorph BundleSpace (ℂ × ℂ)
  /-- Global A-end chart on `OSpace`. -/
  globalChart : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Bundled finite disk transport data. -/
  diskTransport : AEndDiskTransportData
  firstCoords_smooth :
    ContDiffOn ℝ ∞ firstCoords firstCoords.source ∧
      ContDiffOn ℝ ∞ firstCoords.symm firstCoords.target
  secondCoords_smooth :
    ContDiffOn ℝ ∞ secondCoords secondCoords.source ∧
      ContDiffOn ℝ ∞ secondCoords.symm secondCoords.target
  sector_agree : ∀ {w : ℂ}, w.im ≠ 0 → w.re ≠ 1 / 2 → ∀ a : ℂ,
    pw (-1) w (aEndFirstSector isotopy w (1 + a * aEndLeftRoot w)) =
      aEndSecondSector isotopy w (1 + a * aEndSecondRoot w)
  bundleChart_target_eq : bundleChart.target = aEndModelRegion
  globalChart_target_eq : globalChart.target = aEndModelRegion
  globalChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ globalChart globalChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ globalChart.symm globalChart.target
  bundleChart_source_eq : ∀ x : BundleSpace,
    x ∈ bundleChart.source ↔ 1 < ‖BundleSpace.proj x‖
  bundleChart_snd_eq : ∀ {x : BundleSpace}, x ∈ bundleChart.source →
    (bundleChart x).2 = BundleSpace.proj x

/-- Canonical Section 1 package built from `aEndFramedIsotopy`, `aEndBundleChart`,
`aEndChart`, and `canonicalAEndDiskTransportData`. -/
def canonicalAEndSlitChartsDiskPackage : AEndSlitChartsDiskPackage where
  isotopy := aEndFramedIsotopy
  firstCoords := aEndFirstCoordinates aEndFramedIsotopy
  secondCoords := aEndSecondCoordinates aEndFramedIsotopy
  bundleChart := aEndBundleChart
  globalChart := aEndChart
  diskTransport := canonicalAEndDiskTransportData
  firstCoords_smooth := aEndFirstCoordinates_smooth aEndFramedIsotopy
  secondCoords_smooth := aEndSecondCoordinates_smooth aEndFramedIsotopy
  sector_agree := fun hi hr a ↦ aEndSector_agree aEndFramedIsotopy hi hr a
  bundleChart_target_eq := aEndBundleChart_target
  globalChart_target_eq := aEndChart_target
  globalChart_smooth := aEndChart_smooth
  bundleChart_source_eq := aEndBundleChart_source_iff
  bundleChart_snd_eq := fun hx ↦ aEndBundleChart_snd hx

end SlitChartsDisk

/-! ## Section 2: A-End Fiber Flow, Tracks & Motions Package -/

section FlowTracksMotions

/-! ### Groupoid & Radial-Twist Algebra of `AEndPlaneMotion` (`AEndMotions`) -/

section PlaneMotionAlgebra

variable {P Q R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- The constant identity plane motion over any parameter space `P`. -/
def aEndPlaneMotionId (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    AEndPlaneMotion P where
  atTime _ := Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞
  smooth := contDiff_snd
  smooth_symm := contDiff_snd

@[simp]
theorem aEndPlaneMotionId_apply (t : P) (z : ℂ) :
    (aEndPlaneMotionId P).atTime t z = z := rfl

/-- Left unit law for `AEndPlaneMotion.trans`. -/
theorem aEndPlaneMotion_id_trans_apply (a : AEndPlaneMotion P) (t : P) (z : ℂ) :
    ((aEndPlaneMotionId P).trans a).atTime t z = a.atTime t z := rfl

/-- Right unit law for `AEndPlaneMotion.trans`. -/
theorem aEndPlaneMotion_trans_id_apply (a : AEndPlaneMotion P) (t : P) (z : ℂ) :
    (a.trans (aEndPlaneMotionId P)).atTime t z = a.atTime t z := rfl

/-- Associativity of `AEndPlaneMotion.trans`. -/
theorem aEndPlaneMotion_trans_assoc_apply (a b c : AEndPlaneMotion P) (t : P) (z : ℂ) :
    ((a.trans b).trans c).atTime t z = (a.trans (b.trans c)).atTime t z := rfl

/-- Right inverse cancellation for `AEndPlaneMotion.trans` and `symm`. -/
theorem aEndPlaneMotion_trans_symm_apply (a : AEndPlaneMotion P) (t : P) (z : ℂ) :
    (a.trans a.symm).atTime t z = z :=
  Diffeomorph.symm_apply_apply (a.atTime t) z

/-- Left inverse cancellation for `AEndPlaneMotion.symm` and `trans`. -/
theorem aEndPlaneMotion_symm_trans_apply (a : AEndPlaneMotion P) (t : P) (z : ℂ) :
    (a.symm.trans a).atTime t z = z :=
  Diffeomorph.apply_symm_apply (a.atTime t) z

/-- Double inversion of `AEndPlaneMotion` recovers the original diffeomorphism pointwise. -/
theorem aEndPlaneMotion_symm_symm_apply (a : AEndPlaneMotion P) (t : P) (z : ℂ) :
    a.symm.symm.atTime t z = a.atTime t z := rfl

/-- Reparametrization commutes with `trans`. -/
theorem aEndPlaneMotion_reparam_trans_apply (a b : AEndPlaneMotion P) {f : Q → P}
    (hf : ContDiff ℝ ∞ f) (t : Q) (z : ℂ) :
    ((a.trans b).reparam hf).atTime t z = ((a.reparam hf).trans (b.reparam hf)).atTime t z :=
  rfl

/-- Reparametrization commutes with `symm`. -/
theorem aEndPlaneMotion_reparam_symm_apply (a : AEndPlaneMotion P) {f : Q → P}
    (hf : ContDiff ℝ ∞ f) (t : Q) (z : ℂ) :
    (a.symm.reparam hf).atTime t z = (a.reparam hf).symm.atTime t z := rfl

/-- Functoriality of `reparam` under composition of smooth parameter maps. -/
theorem aEndPlaneMotion_reparam_comp_apply (a : AEndPlaneMotion P) {f : Q → P}
    {g : R → Q} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : R) (z : ℂ) :
    ((a.reparam hf).reparam hg).atTime t z = (a.reparam (hf.comp hg)).atTime t z := rfl

/-- Every time slice of an `AEndPlaneMotion` is bijective on `ℂ`. -/
theorem aEndPlaneMotion_bijective (a : AEndPlaneMotion P) (t : P) :
    Function.Bijective (a.atTime t) :=
  (a.atTime t).bijective

/-- Every radial twist fixes its center `c` at all parameters. -/
theorem aEndPlaneMotion_radial_center (c : ℂ) (θ : P → ℝ) (ρ : ℝ → ℝ)
    (hθ : ContDiff ℝ ∞ θ) (hρ : ContDiff ℝ ∞ ρ) (t : P) :
    (AEndPlaneMotion.radial c θ ρ hθ hρ).atTime t c = c := by
  simp [AEndPlaneMotion.radial_apply, twist]

/-- Every radial twist preserves the Euclidean distance to its center `c`. -/
theorem aEndPlaneMotion_radial_norm_sub (c : ℂ) (θ : P → ℝ) (ρ : ℝ → ℝ)
    (hθ : ContDiff ℝ ∞ θ) (hρ : ContDiff ℝ ∞ ρ) (t : P) (z : ℂ) :
    ‖(AEndPlaneMotion.radial c θ ρ hθ hρ).atTime t z - c‖ = ‖z - c‖ := by
  rw [AEndPlaneMotion.radial_apply, twist_sub, norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one]

/-- Composing two radial twists with the same center and radial profile adds their angles. -/
theorem aEndPlaneMotion_radial_trans_same_center (c : ℂ) (θ₁ θ₂ : P → ℝ) (ρ : ℝ → ℝ)
    (hθ₁ : ContDiff ℝ ∞ θ₁) (hθ₂ : ContDiff ℝ ∞ θ₂) (hρ : ContDiff ℝ ∞ ρ)
    (t : P) (z : ℂ) :
    ((AEndPlaneMotion.radial c θ₁ ρ hθ₁ hρ).trans
      (AEndPlaneMotion.radial c θ₂ ρ hθ₂ hρ)).atTime t z =
      (AEndPlaneMotion.radial c (fun u ↦ θ₁ u + θ₂ u) ρ (hθ₁.add hθ₂) hρ).atTime t z := by
  simp only [AEndPlaneMotion.trans_apply, AEndPlaneMotion.radial_apply]
  have hnorm := normSq_twist_sub c (θ₁ t) ρ z
  rw [twist, hnorm, twist_sub, mul_assoc, ← Complex.exp_add]
  congr 2
  congr 1
  push_cast
  ring

/-- Inverting a radial twist negates its angle function. -/
theorem aEndPlaneMotion_radial_symm_apply (c : ℂ) (θ : P → ℝ) (ρ : ℝ → ℝ)
    (hθ : ContDiff ℝ ∞ θ) (hρ : ContDiff ℝ ∞ ρ) (t : P) (z : ℂ) :
    (AEndPlaneMotion.radial c θ ρ hθ hρ).symm.atTime t z =
      (AEndPlaneMotion.radial c (fun u ↦ -θ u) ρ hθ.neg hρ).atTime t z := rfl

end PlaneMotionAlgebra

/-! ### Puncture Tracks, Three-Stage Braid Junctions & Barycenter Invariant (`AEndTracks`) -/

/-- `aEndTurn t` always lies on the unit circle. -/
theorem norm_aEndTurn (t : ℝ) : ‖aEndTurn t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- `aEndTurn t` is never zero. -/
theorem aEndTurn_ne_zero (t : ℝ) : aEndTurn t ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_aEndTurn]; norm_num)

/-- The imaginary part of `aEndTurn t` is always nonnegative (upper semicircle). -/
theorem aEndTurn_im_nonneg (t : ℝ) : 0 ≤ (aEndTurn t).im := by
  rw [aEndTurn, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg t))
    (mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one t))

/-- Real-part bounds `-1 ≤ Re (aEndTurn t) ≤ 1`. -/
theorem aEndTurn_re_mem_Icc (t : ℝ) : (aEndTurn t).re ∈ Icc (-1 : ℝ) 1 := by
  rw [aEndTurn, Complex.exp_ofReal_mul_I_re]
  exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- Initial ordered puncture configuration at `t ≤ 0` is `(-1, 1, 3)`. -/
theorem aEndRigidTrack_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    aEndRigidTrack t 0 = -1 ∧ aEndRigidTrack t 1 = 1 ∧ aEndRigidTrack t 2 = 3 := by
  norm_num [aEndRigidTrack, aEndTurn_of_nonpos ht]

/-- Terminal ordered puncture configuration at `1 ≤ t` is `(3, 1, -1)`. -/
theorem aEndRigidTrack_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    aEndRigidTrack t 0 = 3 ∧ aEndRigidTrack t 1 = 1 ∧ aEndRigidTrack t 2 = -1 := by
  norm_num [aEndRigidTrack, aEndTurn_of_one_le ht]

/-- Both endpoint tracks start at `(-1, 1, 3)` and finish at `(3, 1, -1)`. -/
theorem aEndBraidTrack_endpoints :
    (aEndBraidTrack 0 0 = -1 ∧ aEndBraidTrack 0 1 = 1 ∧ aEndBraidTrack 0 2 = 3) ∧
      (aEndBraidTrack 1 0 = 3 ∧ aEndBraidTrack 1 1 = 1 ∧ aEndBraidTrack 1 2 = -1) := by
  refine ⟨?_, ?_⟩
  · simp only [aEndBraidTrack_eq_rigid_of_outside (.inl le_rfl)]
    exact aEndRigidTrack_of_nonpos le_rfl
  · simp only [aEndBraidTrack_eq_rigid_of_outside (.inr le_rfl)]
    exact aEndRigidTrack_of_one_le le_rfl

/-- Explicit Artin three-strand braid `σ₂ σ₁ σ₂` junction configurations at
`t = 0, 1/3, 2/3, 1`:
`(-1, 1, 3) → (-1, 3, 1) → (1, 3, -1) → (3, 1, -1)`. -/
theorem aEndBraidTrack_stage_junctions :
    (aEndBraidTrack (1 / 3) 0 = -1 ∧
      aEndBraidTrack (1 / 3) 1 = 3 ∧
      aEndBraidTrack (1 / 3) 2 = 1) ∧
    (aEndBraidTrack (2 / 3) 0 = 1 ∧
      aEndBraidTrack (2 / 3) 1 = 3 ∧
      aEndBraidTrack (2 / 3) 2 = -1) := by
  have hneg : aEndTurn (-1) = 1 := aEndTurn_of_nonpos (by norm_num)
  have hzero : aEndTurn 0 = 1 := aEndTurn_of_nonpos le_rfl
  have hone : aEndTurn 1 = -1 := aEndTurn_of_one_le le_rfl
  have htwo : aEndTurn 2 = -1 := aEndTurn_of_one_le (by norm_num)
  constructor
  · simp only [aEndBraidTrack, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [hneg, hzero, hone]
  · simp only [aEndBraidTrack, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [hzero, hone, htwo]

/-- Stage 1 (`t ≤ 1/3`) of `aEndBraidTrack`: puncture `0` is stationary at `-1` while
punctures `1, 2` perform the first right half-twist around `2`. -/
theorem aEndBraidTrack_stage1 {t : ℝ} (ht : t ≤ 1 / 3) :
    aEndBraidTrack t 0 = -1 ∧
      aEndBraidTrack t 1 = 2 - aEndTurn (3 * t) ∧
      aEndBraidTrack t 2 = 2 + aEndTurn (3 * t) := by
  have hv : aEndTurn (3 * t - 1) = 1 := aEndTurn_of_nonpos (by linarith)
  have hw : aEndTurn (3 * t - 2) = 1 := aEndTurn_of_nonpos (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · simp [aEndBraidTrack, hv, hw]
  · simp [aEndBraidTrack, hw]; ring
  · simp [aEndBraidTrack, hv]; ring

/-- Stage 2 (`1/3 ≤ t ≤ 2/3`) of `aEndBraidTrack`: puncture `1` is stationary at `3` while
punctures `0, 2` perform the left half-twist around `0`. -/
theorem aEndBraidTrack_stage2 {t : ℝ} (ht1 : 1 / 3 ≤ t) (ht2 : t ≤ 2 / 3) :
    aEndBraidTrack t 0 = -aEndTurn (3 * t - 1) ∧
      aEndBraidTrack t 1 = 3 ∧
      aEndBraidTrack t 2 = aEndTurn (3 * t - 1) := by
  have hu : aEndTurn (3 * t) = -1 := aEndTurn_of_one_le (by linarith)
  have hw : aEndTurn (3 * t - 2) = 1 := aEndTurn_of_nonpos (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · simp [aEndBraidTrack, hw]
  · simp [aEndBraidTrack, hu, hw]; norm_num
  · simp [aEndBraidTrack, hu]

/-- Stage 3 (`2/3 ≤ t`) of `aEndBraidTrack`: puncture `2` is stationary at `-1` while
punctures `0, 1` perform the second right half-twist around `2`. -/
theorem aEndBraidTrack_stage3 {t : ℝ} (ht : 2 / 3 ≤ t) :
    aEndBraidTrack t 0 = 2 - aEndTurn (3 * t - 2) ∧
      aEndBraidTrack t 1 = 2 + aEndTurn (3 * t - 2) ∧
      aEndBraidTrack t 2 = -1 := by
  have hu : aEndTurn (3 * t) = -1 := aEndTurn_of_one_le (by linarith)
  have hv : aEndTurn (3 * t - 1) = -1 := aEndTurn_of_one_le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · simp [aEndBraidTrack, hv]; ring
  · simp [aEndBraidTrack, hu]; ring
  · simp [aEndBraidTrack, hu, hv]

/-- Both endpoint puncture tracks are collision-free at every time `t`. -/
theorem aEndRigidTrack_and_braidTrack_injective (t : ℝ) :
    Function.Injective (aEndRigidTrack t) ∧ Function.Injective (aEndBraidTrack t) := by
  constructor
  · intro i j h
    exact aEndTrackHomotopy_injective 0 t
      (by simpa [aEndTrackHomotopy_of_nonpos le_rfl] using h)
  · intro i j h
    exact aEndTrackHomotopy_injective 1 t
      (by simpa [aEndTrackHomotopy_of_one_le le_rfl] using h)

/-- Barycenter conservation: the sum of the three rigid tracks is identically `3`
(barycenter fixed at the middle puncture `1`). -/
theorem aEndRigidTrack_sum (t : ℝ) : ∑ j : Fin 3, aEndRigidTrack t j = 3 := by
  rw [Fin.sum_univ_three]
  simp only [aEndRigidTrack, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Barycenter conservation: the sum of the three braid tracks is identically `3`. -/
theorem aEndBraidTrack_sum (t : ℝ) : ∑ j : Fin 3, aEndBraidTrack t j = 3 := by
  rw [Fin.sum_univ_three]
  simp only [aEndBraidTrack, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Barycenter conservation across the entire two-parameter track homotopy:
`∑ j : Fin 3, aEndTrackHomotopy s t j = 3` for all `(s, t) ∈ ℝ × ℝ`. -/
theorem aEndTrackHomotopy_sum (s t : ℝ) : ∑ j : Fin 3, aEndTrackHomotopy s t j = 3 := by
  have hR := aEndRigidTrack_sum t
  have hB := aEndBraidTrack_sum t
  have hR_re : ∑ j : Fin 3, (aEndRigidTrack t j).re = 3 := by
    have := congrArg Complex.re hR
    simpa [Complex.re_sum] using this
  have hR_im : ∑ j : Fin 3, (aEndRigidTrack t j).im = 0 := by
    have := congrArg Complex.im hR
    simpa [Complex.im_sum] using this
  have hB_re : ∑ j : Fin 3, (aEndBraidTrack t j).re = 3 := by
    have := congrArg Complex.re hB
    simpa [Complex.re_sum] using this
  have hB_im : ∑ j : Fin 3, (aEndBraidTrack t j).im = 0 := by
    have := congrArg Complex.im hB
    simpa [Complex.im_sum] using this
  apply Complex.ext
  · rw [Complex.re_sum]
    change ∑ j : Fin 3, ((1 - Real.smoothTransition (2 * s)) * (aEndRigidTrack t j).re +
        Real.smoothTransition (2 * s) * (aEndBraidTrack t j).re) = 3
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hR_re, hB_re]
    ring
  · rw [Complex.im_sum]
    change ∑ j : Fin 3, ((1 - Real.smoothTransition (2 * s - 1)) * (aEndRigidTrack t j).im +
        Real.smoothTransition (2 * s - 1) * (aEndBraidTrack t j).im) = 0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hR_im, hB_im]
    ring

/-- At the midpoint `s = 1/2` of the track homotopy, real parts have finished moving to
`aEndBraidTrack` while imaginary parts remain at `aEndRigidTrack`. -/
theorem aEndTrackHomotopy_at_half (t : ℝ) (j : Fin 3) :
    (aEndTrackHomotopy (1 / 2) t j).re = (aEndBraidTrack t j).re ∧
      (aEndTrackHomotopy (1 / 2) t j).im = (aEndRigidTrack t j).im := by
  constructor
  · change (1 - Real.smoothTransition (2 * (1 / 2))) * (aEndRigidTrack t j).re +
      Real.smoothTransition (2 * (1 / 2)) * (aEndBraidTrack t j).re = _
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.smoothTransition.one_of_one_le le_rfl]
    ring
  · change (1 - Real.smoothTransition (2 * (1 / 2) - 1)) * (aEndRigidTrack t j).im +
      Real.smoothTransition (2 * (1 / 2) - 1) * (aEndBraidTrack t j).im = _
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
      Real.smoothTransition.zero_of_nonpos le_rfl]
    ring

/-- Rigid-track symmetry: the two outer tracks stay on the circle of radius `2` about `1`
and sum to `2`, while the middle track is fixed at `1`. -/
theorem aEndRigidTrack_circle_geometry (t : ℝ) :
    aEndRigidTrack t 1 = 1 ∧
      aEndRigidTrack t 0 + aEndRigidTrack t 2 = 2 ∧
      ‖aEndRigidTrack t 0 - 1‖ = 2 ∧
      ‖aEndRigidTrack t 2 - 1‖ = 2 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [aEndRigidTrack]; ring
  · simp [aEndRigidTrack, norm_aEndTurn]
  · simp [aEndRigidTrack, norm_aEndTurn]

/-- Outside the active time interval `(0, 1)`, the image of `aEndTrackHomotopy s t` is
precisely the puncture set `{-1, 1, 3}`. -/
theorem range_aEndTrackHomotopy_of_outside (s : ℝ) {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    Set.range (aEndTrackHomotopy s t) = punctures := by
  ext z
  simp only [mem_range, aEndTrackHomotopy_of_outside ht, punctures, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    rcases ht with h | h
    · obtain ⟨h0, h1, h2⟩ := aEndRigidTrack_of_nonpos h
      fin_cases j <;> simp [h0, h1, h2]
    · obtain ⟨h0, h1, h2⟩ := aEndRigidTrack_of_one_le h
      fin_cases j <;> simp [h0, h1, h2]
  · rintro (rfl | rfl | rfl)
    · rcases ht with h | h
      · exact ⟨0, (aEndRigidTrack_of_nonpos h).1⟩
      · exact ⟨2, (aEndRigidTrack_of_one_le h).2.2⟩
    · exact ⟨1, rfl⟩
    · rcases ht with h | h
      · exact ⟨2, (aEndRigidTrack_of_nonpos h).2.2⟩
      · exact ⟨0, (aEndRigidTrack_of_one_le h).1⟩

/-! ### Rigid & Three-Twist Ambient Motions (`AEndMotions`) -/

/-- `aEndAngle` vanishes for `t ≤ 0`, equals `π` for `1 ≤ t`, and stays in `[0, π]`. -/
theorem aEndAngle_bounds (t : ℝ) :
    aEndAngle t ∈ Icc (0 : ℝ) Real.pi ∧
      (t ≤ 0 → aEndAngle t = 0) ∧
      (1 ≤ t → aEndAngle t = Real.pi) := by
  refine ⟨⟨mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg t),
      mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one t)⟩,
    fun ht ↦ by simp [aEndAngle, Real.smoothTransition.zero_of_nonpos ht],
    fun ht ↦ by simp [aEndAngle, Real.smoothTransition.one_of_one_le ht]⟩

/-- Behavior of the middle-germ lifted angle `aEndMiddleAngle`:
`0` for `t ≤ 0`, constant `π` throughout stage 2 (`1/3 ≤ t ≤ 2/3`), and `2π` for `1 ≤ t`. -/
theorem aEndMiddleAngle_stages :
    (∀ t ≤ 0, aEndMiddleAngle t = 0) ∧
      (∀ t, 1 / 3 ≤ t → t ≤ 2 / 3 → aEndMiddleAngle t = Real.pi) ∧
      (∀ t, 1 ≤ t → aEndMiddleAngle t = 2 * Real.pi) := by
  refine ⟨fun t ht ↦ ?_, fun t h1 h2 ↦ ?_, fun t ht ↦ ?_⟩
  · simp [aEndMiddleAngle, aEndAngle,
      Real.smoothTransition.zero_of_nonpos (show 3 * t ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show 3 * t - 2 ≤ 0 by linarith)]
  · simp [aEndMiddleAngle, aEndAngle,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t by linarith),
      Real.smoothTransition.zero_of_nonpos (show 3 * t - 2 ≤ 0 by linarith)]
  · simp [aEndMiddleAngle, aEndAngle,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 2 by linarith)]
    ring

/-- `aEndRigidMotion` is the identity for `t ≤ 0`, reflection `z ↦ 2 - z` for `1 ≤ t`,
and preserves distance to `1` at all times. -/
theorem aEndRigidMotion_properties :
    (∀ t ≤ 0, ∀ z, aEndRigidMotion.atTime t z = z) ∧
      (∀ t, 1 ≤ t → ∀ z, aEndRigidMotion.atTime t z = 2 - z) ∧
      (∀ t z, ‖aEndRigidMotion.atTime t z - 1‖ = ‖z - 1‖) := by
  refine ⟨fun t ht z ↦ ?_, fun t ht z ↦ ?_, fun t z ↦ ?_⟩
  · rw [aEndRigidMotion_apply, aEndTurn_of_nonpos ht]; ring
  · rw [aEndRigidMotion_apply, aEndTurn_of_one_le ht]; ring
  · rw [aEndRigidMotion_apply, add_sub_cancel_left, norm_mul, norm_aEndTurn, mul_one]

/-- `aEndBraidMotion` is the identity for `t ≤ 0`, equals `V H V` for `1 ≤ t`, and its
inverse is also stationary outside the radius-`4` disk around `1`. -/
theorem aEndBraidMotion_endpoints_and_infinity :
    (∀ t ≤ 0, ∀ z, aEndBraidMotion.atTime t z = z) ∧
      (∀ t, 1 ≤ t → ∀ z,
        aEndBraidMotion.atTime t z = rightHalfTwist (halfTwist 1 (rightHalfTwist z))) ∧
      (∀ t z, 4 ≤ ‖z - 1‖ → (aEndBraidMotion.atTime t).symm z = z) := by
  refine ⟨fun t ht z ↦ ?_, fun t ht z ↦ ?_, fun t z hz ↦ ?_⟩
  · rw [aEndBraidMotion_apply]
    simp [aEndAngle, twist,
      Real.smoothTransition.zero_of_nonpos (show 3 * t ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show 3 * t - 1 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show 3 * t - 2 ≤ 0 by linarith)]
  · rw [aEndBraidMotion_apply]
    simp [rightHalfTwist, halfTwist, aEndAngle,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 1 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 2 by linarith)]
  · apply (aEndBraidMotion.atTime t).injective
    change aEndBraidMotion.atTime t ((aEndBraidMotion.atTime t).symm z) =
      aEndBraidMotion.atTime t z
    rw [Diffeomorph.apply_symm_apply, aEndBraidMotion_at_infinity t hz]

/-- At `t = 1`, `aEndBraidMotion` acts on the three punctures identically to the rigid
half-turn `z ↦ 2 - z`: it exchanges `-1 ↔ 3` and fixes `1`. -/
theorem aEndBraidMotion_one_punctures :
    aEndBraidMotion.atTime 1 (-1) = 3 ∧
      aEndBraidMotion.atTime 1 1 = 1 ∧
      aEndBraidMotion.atTime 1 3 = -1 := by
  have h0 := aEndBraidMotion_puncture 1 0
  have h1 := aEndBraidMotion_puncture 1 1
  have h2 := aEndBraidMotion_puncture 1 2
  obtain ⟨r0, r1, r2⟩ := aEndRigidTrack_of_nonpos le_rfl
  obtain ⟨b0, b1, b2⟩ := aEndBraidTrack_endpoints.2
  rw [r0, b0] at h0
  rw [r1, b1] at h1
  rw [r2, b2] at h2
  exact ⟨h0, h1, h2⟩

/-- On the radius-`1/8` closed disk about the middle puncture, `aEndBraidMotion` preserves
the Euclidean radius relative to `aEndBraidTrack t 1`. -/
theorem aEndBraidMotion_middle_norm_sub (t : ℝ) {d : ℂ} (hd : ‖d‖ ≤ 1 / 8) :
    ‖aEndBraidMotion.atTime t (1 + d) - aEndBraidTrack t 1‖ = ‖d‖ := by
  rw [aEndBraidMotion_middle t hd, add_sub_cancel_left, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ### Parameter-Preserving Fiber Flow Calculus (`AEndFiberFlow`) -/

/-- Bundled parameter-preserving fiber flow integrating a compactly supported smooth
time-dependent plane vector field `X : ℝ → ℝ → ℂ → ℂ` while holding braid time `t` fixed. -/
structure AEndFiberFlowPackage (X : ℝ → ℝ → ℂ → ℂ) (K : Set (ℝ × ℂ)) where
  /-- The integrated two-parameter plane motion `L (a, t)`. -/
  flow : AEndPlaneMotion (ℝ × ℝ)
  /-- Initial condition at comparison parameter `a = 0`. -/
  at_zero : ∀ t z, flow.atTime (0, t) z = z
  /-- Stationary points where the vector field vanishes for all `u` remain fixed. -/
  fixed_of_zero : ∀ a t z, (∀ u, X u t z = 0) → flow.atTime (a, t) z = z
  /-- Uniqueness of integral curves on open intervals containing `0` and `a`. -/
  integral_curve : ∀ {γ : ℝ → ℂ} {l r a t : ℝ}, (0 : ℝ) ∈ Ioo l r → a ∈ Ioo l r →
    (∀ u ∈ Ioo l r, HasDerivAt γ (X u t (γ u)) u) → flow.atTime (a, t) (γ 0) = γ a

/-- Existence of a bundled `AEndFiberFlowPackage` for any smooth compactly supported
parameter-dependent plane vector field (`AEndFiberFlow`). -/
theorem nonempty_aEndFiberFlowPackage {X : ℝ → ℝ → ℂ → ℂ} {K : Set (ℝ × ℂ)}
    (hX : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℂ) ↦ X p.1 p.2.1 p.2.2))
    (hK : IsCompact K) (hout : ∀ a t z, (t, z) ∉ K → X a t z = 0) :
    Nonempty (AEndFiberFlowPackage X K) := by
  obtain ⟨L, h0, hfix, hcur⟩ := exists_aEndFiberFlow hX hK hout
  exact ⟨⟨L, h0, hfix, hcur⟩⟩

/-- Outside the compact support `K`, both forward and inverse fiber flows are the identity. -/
theorem AEndFiberFlowPackage.eq_self_outside {X : ℝ → ℝ → ℂ → ℂ} {K : Set (ℝ × ℂ)}
    (F : AEndFiberFlowPackage X K) (hout : ∀ a t z, (t, z) ∉ K → X a t z = 0)
    (a t : ℝ) {z : ℂ} (hz : (t, z) ∉ K) :
    F.flow.atTime (a, t) z = z ∧ (F.flow.atTime (a, t)).symm z = z := by
  have hfwd : F.flow.atTime (a, t) z = z := F.fixed_of_zero a t z fun u ↦ hout u t z hz
  refine ⟨hfwd, ?_⟩
  apply (F.flow.atTime (a, t)).injective
  change F.flow.atTime (a, t) ((F.flow.atTime (a, t)).symm z) = F.flow.atTime (a, t) z
  rw [Diffeomorph.apply_symm_apply, hfwd]

/-- The inverse flow carries any integral curve back from time `a` to time `0`. -/
theorem AEndFiberFlowPackage.symm_integral_curve {X : ℝ → ℝ → ℂ → ℂ} {K : Set (ℝ × ℂ)}
    (F : AEndFiberFlowPackage X K) {γ : ℝ → ℂ} {l r a t : ℝ}
    (h0 : (0 : ℝ) ∈ Ioo l r) (ha : a ∈ Ioo l r)
    (hγ : ∀ u ∈ Ioo l r, HasDerivAt γ (X u t (γ u)) u) :
    (F.flow.atTime (a, t)).symm (γ a) = γ 0 := by
  rw [← F.integral_curve h0 ha hγ, Diffeomorph.symm_apply_apply]

/-- Fixing the braid time `t` produces a smooth one-parameter plane motion in the
comparison variable `a`. -/
def AEndFiberFlowPackage.comparisonSlice {X : ℝ → ℝ → ℂ → ℂ} {K : Set (ℝ × ℂ)}
    (F : AEndFiberFlowPackage X K) (t : ℝ) : AEndPlaneMotion ℝ :=
  F.flow.reparam (f := fun a : ℝ ↦ (a, t)) (contDiff_id.prodMk contDiff_const)

/-- Fixing the comparison parameter `a` produces a smooth one-parameter plane motion in the
braid time `t`. -/
def AEndFiberFlowPackage.braidTimeSlice {X : ℝ → ℝ → ℂ → ℂ} {K : Set (ℝ × ℂ)}
    (F : AEndFiberFlowPackage X K) (a : ℝ) : AEndPlaneMotion ℝ :=
  F.flow.reparam (f := fun t : ℝ ↦ (a, t)) (contDiff_const.prodMk contDiff_id)

@[simp]
theorem AEndFiberFlowPackage.comparisonSlice_apply {X : ℝ → ℝ → ℂ → ℂ} {K : Set (ℝ × ℂ)}
    (F : AEndFiberFlowPackage X K) (t a : ℝ) (z : ℂ) :
    (F.comparisonSlice t).atTime a z = F.flow.atTime (a, t) z := rfl

@[simp]
theorem AEndFiberFlowPackage.braidTimeSlice_apply {X : ℝ → ℝ → ℂ → ℂ} {K : Set (ℝ × ℂ)}
    (F : AEndFiberFlowPackage X K) (a t : ℝ) (z : ℂ) :
    (F.braidTimeSlice a).atTime t z = F.flow.atTime (a, t) z := rfl

/-- Section 2 bundled package unifying `AEndFiberFlow`, `AEndTracks`, and `AEndMotions`. -/
structure AEndFlowTracksMotionsPackage where
  /-- The rigid half-turn ambient motion. -/
  rigidMotion : AEndPlaneMotion ℝ
  /-- The three-twist ambient braid motion. -/
  braidMotion : AEndPlaneMotion ℝ
  /-- The two-parameter collision-free puncture track homotopy. -/
  trackHomotopy : ℝ → ℝ → Fin 3 → ℂ
  track_smooth : ∀ j : Fin 3, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ trackHomotopy p.1 p.2 j)
  track_injective : ∀ s t : ℝ, Function.Injective (trackHomotopy s t)
  track_sum : ∀ s t : ℝ, ∑ j : Fin 3, trackHomotopy s t j = 3
  track_start : ∀ {s : ℝ}, s ≤ 0 → ∀ t j, trackHomotopy s t j = aEndRigidTrack t j
  track_finish : ∀ {s : ℝ}, 1 ≤ s → ∀ t j, trackHomotopy s t j = aEndBraidTrack t j
  rigid_tracks : ∀ t j, rigidMotion.atTime t (aEndRigidTrack 0 j) = aEndRigidTrack t j
  braid_tracks : ∀ t j, braidMotion.atTime t (aEndRigidTrack 0 j) = aEndBraidTrack t j
  braid_middle_germ : ∀ t {d : ℂ}, ‖d‖ ≤ 1 / 8 →
    braidMotion.atTime t (1 + d) =
      aEndBraidTrack t 1 + d * Complex.exp ((aEndMiddleAngle t : ℂ) * Complex.I)
  braid_infinity : ∀ t {z : ℂ}, 4 ≤ ‖z - 1‖ → braidMotion.atTime t z = z
  fiber_flow_exists : ∀ {X : ℝ → ℝ → ℂ → ℂ} {K : Set (ℝ × ℂ)},
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℂ) ↦ X p.1 p.2.1 p.2.2) →
    IsCompact K → (∀ a t z, (t, z) ∉ K → X a t z = 0) →
    Nonempty (AEndFiberFlowPackage X K)

/-- Canonical Section 2 package built from `aEndRigidMotion`, `aEndBraidMotion`,
`aEndTrackHomotopy`, and `exists_aEndFiberFlow`. -/
def canonicalAEndFlowTracksMotionsPackage : AEndFlowTracksMotionsPackage where
  rigidMotion := aEndRigidMotion
  braidMotion := aEndBraidMotion
  trackHomotopy := aEndTrackHomotopy
  track_smooth := contDiff_aEndTrackHomotopy
  track_injective := aEndTrackHomotopy_injective
  track_sum := aEndTrackHomotopy_sum
  track_start := fun hs t j ↦ aEndTrackHomotopy_of_nonpos hs t j
  track_finish := fun hs t j ↦ aEndTrackHomotopy_of_one_le hs t j
  rigid_tracks := aEndRigidMotion_puncture
  braid_tracks := aEndBraidMotion_puncture
  braid_middle_germ := fun t _ hd ↦ aEndBraidMotion_middle t hd
  braid_infinity := fun t _ hz ↦ aEndBraidMotion_at_infinity t hz
  fiber_flow_exists := fun hX hK hout ↦ nonempty_aEndFiberFlowPackage hX hK hout

end FlowTracksMotions

/-! ## Section 3: A-End Return, Orbits & Fixed-Hole Sections Package -/

section ReturnOrbitsSections

/-! ### Clockwise Return Map & Braid-Conjugation Algebra (`AEndReturn`) -/

/-- Exact two-sided inverse of `aEndReturn`, reversing the clockwise return monodromy. -/
def aEndReturnInv (f : ℂ) : ℂ := fullTwist 1 (halfTwist 1 f)

/-- `aEndReturnInv` is a left inverse of `aEndReturn`. -/
theorem aEndReturnInv_aEndReturn (f : ℂ) : aEndReturnInv (aEndReturn f) = f := by
  simp only [aEndReturnInv, aEndReturn, halfTwist, fullTwist, neg_one_mul, one_mul,
    twist_twist_neg]

/-- `aEndReturnInv` is a right inverse of `aEndReturn`. -/
theorem aEndReturn_aEndReturnInv (f : ℂ) : aEndReturn (aEndReturnInv f) = f := by
  simp only [aEndReturnInv, aEndReturn, halfTwist, fullTwist, neg_one_mul, one_mul,
    twist_neg_twist]

/-- `aEndReturn` is bijective on `ℂ`. -/
theorem aEndReturn_bijective : Function.Bijective aEndReturn :=
  Function.bijective_iff_has_inverse.mpr
    ⟨aEndReturnInv, aEndReturnInv_aEndReturn, aEndReturn_aEndReturnInv⟩

/-- `aEndReturn` preserves the puncture set `{-1, 1, 3}`. -/
theorem aEndReturn_mem_punctures_iff (f : ℂ) :
    aEndReturn f ∈ punctures ↔ f ∈ punctures := by
  simp only [aEndReturn, halfTwist_neg_mem_punctures_iff, fullTwist_neg_mem_punctures_iff]

/-- Explicit puncture permutation of `aEndReturn`: it exchanges `-1 ↔ 1` and fixes `3`. -/
theorem aEndReturn_punctures :
    aEndReturn (-1) = 1 ∧ aEndReturn 1 = -1 ∧ aEndReturn 3 = 3 := by
  obtain ⟨fp, fq, fy⟩ := fullTwist_punctures (s := -1) (.inr rfl)
  obtain ⟨hp, hq, hy⟩ := halfTwist_punctures (s := -1) (.inr rfl)
  simp only [aEndReturn, fp, fq, fy, hp, hq, hy, and_self]

/-- Exact two-sided inverse of `rightHalfTwist`. -/
def rightHalfTwistInv (f : ℂ) : ℂ := twist 2 (-Real.pi) twistProfile f

/-- Two-sided cancellation of `rightHalfTwist` and `rightHalfTwistInv`. -/
theorem rightHalfTwist_inv_laws (f : ℂ) :
    rightHalfTwistInv (rightHalfTwist f) = f ∧
      rightHalfTwist (rightHalfTwistInv f) = f :=
  ⟨twist_neg_twist 2 Real.pi twistProfile f, twist_twist_neg 2 Real.pi twistProfile f⟩

/-- Rewritten braid conjugation equation: `V² H V = fullTwist 1 (halfTwist 1 (V f)) =
aEndReturn⁻¹ (V f)`. -/
theorem aEnd_conjugate_eq_returnInv (f : ℂ) :
    rightHalfTwist (rightHalfTwist (halfTwist 1 (rightHalfTwist f))) =
        aEndReturnInv (rightHalfTwist f) ∧
      fullTwist 1 (halfTwist 1 (rightHalfTwist f)) = aEndReturnInv (rightHalfTwist f) := by
  have h := congrArg aEndReturnInv (aEnd_conjugate f)
  rw [aEndReturnInv_aEndReturn] at h
  exact ⟨h, by rwa [rightHalfTwist_twice] at h⟩

/-- Both `rightHalfTwist` and `aEndReturn` act as the identity outside the radius-`4` disk
about `1`. -/
theorem aEndReturn_and_rightHalfTwist_far {f : ℂ} (hf : 4 ≤ ‖f - 1‖) :
    rightHalfTwist f = f ∧ aEndReturn f = f := by
  have h0 : 2 ≤ ‖f - 0‖ := by
    have h := norm_sub_norm_le (f - 1) (-1 : ℂ)
    simp only [norm_neg, norm_one, sub_neg_eq_add, sub_add_cancel, sub_zero] at h ⊢
    linarith
  have h2 : 2 ≤ ‖f - 2‖ := by
    have h := norm_sub_norm_le (f - 1) (1 : ℂ)
    rw [show f - 1 - 1 = f - 2 by ring, norm_one] at h
    linarith
  have hsq0 : (2 : ℝ) ^ 2 ≤ Complex.normSq (f - 0) := by
    rw [Complex.normSq_eq_norm_sq]; gcongr
  have hsq2 : (2 : ℝ) ^ 2 ≤ Complex.normSq (f - 2) := by
    rw [Complex.normSq_eq_norm_sq]; gcongr
  have hR : rightHalfTwist f = f := twist_of_ge 2 _ twistProfile_lt hsq2
  have hF : fullTwist (-1) f = f := twist_of_ge 2 _ twistProfile_lt hsq2
  have hH : halfTwist (-1) f = f := twist_of_ge 0 _ twistProfile_lt hsq0
  exact ⟨hR, by rw [aEndReturn, hF, hH]⟩

/-- Unified four-overlap gluing law for the clockwise A-end return in `BundleSpace`. -/
theorem aEndReturn_four_overlap_gluing {f : ℂ} (hf : f ∉ punctures) :
    (∀ {w : ℂ}, w.im < 0 → 1 / 2 < w.re → ptA (fullTwist (-1) f, w) = ptB (f, w)) ∧
      (∀ {w : ℂ}, w.im < 0 → w.re < 1 / 2 →
        ptA (fullTwist (-1) f, w) = ptB (aEndReturn f, w)) ∧
      (∀ {w : ℂ}, 0 < w.im → w.re ≠ 1 / 2 →
        ptA (aEndReturn f, w) = ptB (aEndReturn f, w)) := by
  have hF : fullTwist (-1) f ∉ punctures :=
    fun h ↦ hf ((fullTwist_neg_mem_punctures_iff f).mp h)
  have hR : aEndReturn f ∉ punctures :=
    fun h ↦ hf ((aEndReturn_mem_punctures_iff f).mp h)
  exact ⟨fun him hre ↦ aEnd_lowerRight him hre hF,
    fun him hre ↦ aEnd_lowerLeft him hre hF,
    fun him hre ↦ aEnd_upper him hre hR⟩

/-! ### Principal Circle Bundle & Regular Orbits (`AEndOrbits`, `AEndChart`) -/

/-- Acting by `-1 ∈ Circle` is the deck involution `(a, w) ↦ (-a, w)` of the A-end double
cover (half-period of the regular seam-3 orbit). -/
theorem aEndOrbitMove_neg_one (p : aEndModelRegion) :
    (aEndOrbitMove (-1 : Circle) p).val = (-p.val.1, p.val.2) := by
  change (((-1 : Circle) : ℂ) * p.val.1, p.val.2 / ((-1 : Circle) : ℂ) ^ 2) = _
  have hcoe : ((-1 : Circle) : ℂ) = -1 := rfl
  rw [hcoe]
  simp

/-- The circle action preserves both radial coordinates `‖a‖` and `‖w‖`. -/
theorem aEndOrbitMove_norms (u : Circle) (p : aEndModelRegion) :
    ‖(aEndOrbitMove u p).val.1‖ = ‖p.val.1‖ ∧ ‖(aEndOrbitMove u p).val.2‖ = ‖p.val.2‖ := by
  constructor
  · change ‖(u : ℂ) * p.val.1‖ = ‖p.val.1‖
    simp
  · change ‖p.val.2 / (u : ℂ) ^ 2‖ = ‖p.val.2‖
    simp [norm_pow]

/-- Principal `Circle`-bundle transitivity and uniqueness on fibers of
`aEndOrbitCoordinates`: two points have the same orbit coordinates iff they differ by a
unique element of `Circle`. -/
theorem aEndOrbitCoordinates_eq_iff_existsUnique (p q : aEndModelRegion) :
    aEndOrbitCoordinates p = aEndOrbitCoordinates q ↔
      ∃! u : Circle, aEndOrbitMove u p = q := by
  rw [aEndOrbitCoordinates_eq_iff]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u, rfl, fun v hv ↦ ?_⟩
    have hinv : aEndOrbitMove (u⁻¹ * v) p = p := by
      change (u⁻¹ * v) • p = p
      rw [mul_smul]
      change aEndOrbitMove u⁻¹ (aEndOrbitMove v p) = p
      rw [hv]
      change u⁻¹ • u • p = p
      rw [inv_smul_smul]
    have h1 : u⁻¹ * v = 1 := aEndOrbitMove_free (u⁻¹ * v) p hinv
    exact (eq_of_inv_mul_eq_one h1).symm
  · rintro ⟨u, hu, _⟩
    exact ⟨u, hu⟩

/-- Exact image of `aEndOrbitCoordinates`: the complex pair of pants `ℂ \ {0, 4}` times the
open base-radius ray `(1, ∞)`. -/
theorem range_aEndOrbitCoordinates :
    Set.range aEndOrbitCoordinates = {x : ℂ × ℝ | x.1 ≠ 0 ∧ x.1 ≠ 4 ∧ 1 < x.2} := by
  ext ⟨c, R⟩
  constructor
  · rintro ⟨p, hp⟩
    have h1 : p.val.1 ^ 2 * p.val.2 = c := congrArg Prod.fst hp
    have h2 : ‖p.val.2‖ = R := congrArg Prod.snd hp
    have hw : p.val.2 ≠ 0 := (aEndModelRegion_snd_ne_zero_one p.property).1
    refine ⟨h1 ▸ mul_ne_zero (pow_ne_zero 2 p.property.2.1) hw,
      h1 ▸ p.property.2.2, h2 ▸ p.property.1⟩
  · rintro ⟨hc0, hc4, hR⟩
    exact aEndOrbitCoordinates_surj hc0 hc4 hR

/-- Continuity of the seam-3 orbit coordinate map `aEndOrbitCoordinates`. -/
theorem continuous_aEndOrbitCoordinates : Continuous aEndOrbitCoordinates :=
  (((continuous_fst.comp continuous_subtypeVal).pow 2).mul
    (continuous_snd.comp continuous_subtypeVal)).prodMk
      (continuous_norm.comp (continuous_snd.comp continuous_subtypeVal))

/-- Joint continuity of the `Circle` action `aEndOrbitMove` on `aEndModelRegion`. -/
theorem continuous_aEndOrbitMove :
    Continuous (fun x : Circle × aEndModelRegion ↦ aEndOrbitMove x.1 x.2) := by
  refine Continuous.subtype_mk ?_ _
  have hu : Continuous (fun x : Circle × aEndModelRegion ↦ (x.1 : ℂ)) :=
    continuous_subtypeVal.comp continuous_fst
  have hp1 : Continuous (fun x : Circle × aEndModelRegion ↦ x.2.val.1) :=
    continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)
  have hp2 : Continuous (fun x : Circle × aEndModelRegion ↦ x.2.val.2) :=
    continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)
  exact (hu.mul hp1).prodMk (hp2.div (hu.pow 2) fun x ↦ pow_ne_zero 2 x.1.coe_ne_zero)

/-- Regular seam-3 orbit loop in `aEndModelRegion` starting at `p`. -/
def aEndModelOrbitLoop (p : aEndModelRegion) : Path p p where
  toFun t := aEndOrbitMove (Circle.expLoop t) p
  continuous_toFun :=
    continuous_aEndOrbitMove.comp (Circle.expLoop.continuous.prodMk continuous_const)
  source' := by
    rw [Circle.expLoop.source]
    exact one_smul Circle p
  target' := by
    rw [Circle.expLoop.target]
    exact one_smul Circle p

/-- Push a regular seam-3 orbit loop into `OSpace` via the global chart `aEndChart`. -/
def aEndOSpaceOrbitLoop (p : aEndModelRegion) :
    Path (aEndChart.symm p.val) (aEndChart.symm p.val) :=
  pathOn ((aEndModelOrbitLoop p).map continuous_subtypeVal)
    aEndChart.continuousOn_symm
    (fun t ↦ aEndChart_target.symm ▸ (aEndModelOrbitLoop p t).property)

/-- Reading `aEndOSpaceOrbitLoop` back through `aEndChart` recovers the exact weighted
rotation `(u · a, w / u²)` at constant orbit coordinates. -/
theorem aEndOSpaceOrbitLoop_chart (p : aEndModelRegion) (t : I) :
    aEndChart (aEndOSpaceOrbitLoop p t) =
      ((Circle.expLoop t : ℂ) * p.val.1, p.val.2 / (Circle.expLoop t : ℂ) ^ 2) :=
  aEndChart.right_inv (aEndChart_target.symm ▸ (aEndModelOrbitLoop p t).property)

/-- The orbit coordinates remain strictly constant along `aEndModelOrbitLoop`. -/
theorem aEndModelOrbitLoop_coords (p : aEndModelRegion) (t : I) :
    aEndOrbitCoordinates (aEndModelOrbitLoop p t) = aEndOrbitCoordinates p :=
  aEndOrbitCoordinates_move (Circle.expLoop t) p

/-- Under `BundleSpace.proj`, the regular seam-3 orbit loop winds twice clockwise around the
origin in the base (`w ↦ w / u²`). -/
theorem aEndBundleOrbitLoop_proj (p : aEndModelRegion) (t : I) :
    BundleSpace.proj (aEndBundleChart.symm (aEndModelOrbitLoop p t).val) =
      p.val.2 / (Circle.expLoop t : ℂ) ^ 2 :=
  aEndBundleChart_symm_proj (aEndModelOrbitLoop p t).property

/-! ### Fixed-Hole Leg Projections, Kernel & Winding Table (`AEndSections`) -/

/-- Exact algebraic bridge between `aEndLegCoordinate` (in outer base `v = 1/w`) and the
global orbit invariant `a² w` of `aEndOrbitCoordinates`. -/
theorem aEndLegCoordinate_inv_snd (a w : ℂ) :
    aEndLegCoordinate (a, w⁻¹) = a ^ 2 * w := by
  simp [aEndLegCoordinate, div_eq_mul_inv]

/-- `aEndLegCoordinate` is nonzero whenever both slot coordinates are nonzero. -/
theorem aEndLegCoordinate_ne_zero {q : ℂ × ℂ} (h1 : q.1 ≠ 0) (h2 : q.2 ≠ 0) :
    aEndLegCoordinate q ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 h1) h2

/-- Kernel of the fixed-hole orbit winding exponent `2a - b`: precisely the integer
multiples of the regular fiber slope `(1, 2)`. -/
theorem fixedHole_orbit_kernel_iff (a b : ℤ) :
    2 * a - b = 0 ↔ b = 2 * a := by omega

/-- Complete fixed-hole leg projection table in slot `1|3` (`AEndSections`, X l.525–535):
- meridian `x₁ = (1, 0)` has orbit exponent `2`;
- regular orbit `x₃ = (1, 2)` has orbit exponent `0` (constant projection);
- midpoint section `x₈ = (1, 1)` has orbit exponent `1`. -/
theorem aEndLegCoordinate_one_table (p : fixedHoleSlotBlock) (t : I) :
    aEndLegCoordinate (slotOneThreeChart (slotOneThreeLoop 1 0 p t)) =
        (fixedHoleExponentLoop 2 t : ℂ) * aEndLegCoordinate p ∧
      aEndLegCoordinate (slotOneThreeChart (slotOneThreeLoop 1 2 p t)) =
        aEndLegCoordinate p ∧
      aEndLegCoordinate (slotOneThreeChart (slotOneThreeLoop 1 1 p t)) =
        (fixedHoleExponentLoop 1 t : ℂ) * aEndLegCoordinate p := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using aEndLegCoordinate_one 1 0 p t
  · have h := aEndLegCoordinate_one 1 2 p t
    have h0 : (fixedHoleExponentLoop 0 t : ℂ) = 1 := by simp [fixedHoleExponentLoop]
    simpa [h0] using h
  · simpa using aEndLegCoordinate_one 1 1 p t

/-- Complete fixed-hole leg projection table in slot `2|3` (`AEndSections`, X l.525–535):
- meridian `(1, 0)` has orbit exponent `2`;
- regular orbit `(1, 2)` has orbit exponent `0` (constant projection);
- midpoint section `(1, 1)` has orbit exponent `1`. -/
theorem aEndLegCoordinate_two_table (p : fixedHoleSlotBlock) (t : I) :
    aEndLegCoordinate (slotTwoThreeChart (slotTwoThreeLoop 1 0 p t)) =
        (fixedHoleExponentLoop 2 t : ℂ) * aEndLegCoordinate p ∧
      aEndLegCoordinate (slotTwoThreeChart (slotTwoThreeLoop 1 2 p t)) =
        aEndLegCoordinate p ∧
      aEndLegCoordinate (slotTwoThreeChart (slotTwoThreeLoop 1 1 p t)) =
        (fixedHoleExponentLoop 1 t : ℂ) * aEndLegCoordinate p := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using aEndLegCoordinate_two 1 0 p t
  · have h := aEndLegCoordinate_two 1 2 p t
    have h0 : (fixedHoleExponentLoop 0 t : ℂ) = 1 := by simp [fixedHoleExponentLoop]
    simpa [h0] using h
  · simpa using aEndLegCoordinate_two 1 1 p t

/-- Normalized `Circle`-valued ratio of the projected leg coordinate along a slot `1|3` or
`2|3` slope loop equals `fixedHoleExponentLoop (2a - b)` and therefore has exact
`Circle.degree` equal to `2a - b`. -/
theorem aEndLegCoordinate_ratio_and_degree (a b : ℤ) (p : fixedHoleSlotBlock) :
    (∀ t : I,
      aEndLegCoordinate (slotOneThreeChart (slotOneThreeLoop a b p t)) /
          aEndLegCoordinate p =
        (fixedHoleExponentLoop (2 * a - b) t : ℂ)) ∧
      (∀ t : I,
        aEndLegCoordinate (slotTwoThreeChart (slotTwoThreeLoop a b p t)) /
            aEndLegCoordinate p =
          (fixedHoleExponentLoop (2 * a - b) t : ℂ)) ∧
      Circle.degree (fixedHoleExponentLoop (2 * a - b)) = 2 * a - b := by
  have hne : aEndLegCoordinate p ≠ 0 :=
    aEndLegCoordinate_ne_zero (norm_pos_iff.mp p.property.1.1)
      (norm_pos_iff.mp p.property.2.1)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, degree_fixedHoleExponentLoop (2 * a - b)⟩
  · rw [aEndLegCoordinate_one, mul_div_cancel_right₀ _ hne]
  · rw [aEndLegCoordinate_two, mul_div_cancel_right₀ _ hne]

/-- Section 3 bundled package unifying `AEndReturn`, `AEndOrbits`, and `AEndSections`. -/
structure AEndReturnOrbitsSectionsPackage where
  /-- Clockwise return monodromy on the fiber. -/
  returnMap : ℂ → ℂ
  /-- Exact inverse of the clockwise return monodromy. -/
  returnMapInv : ℂ → ℂ
  /-- Principal `Circle` action on `aEndModelRegion`. -/
  orbitAction : Circle → aEndModelRegion → aEndModelRegion
  /-- Orbit-space quotient map `(a² w, ‖w‖)`. -/
  orbitCoords : aEndModelRegion → ℂ × ℝ
  /-- Fixed-hole leg coordinate `(z, v) ↦ z² / v`. -/
  legCoord : ℂ × ℂ → ℂ
  return_left_inv : ∀ f, returnMapInv (returnMap f) = f
  return_right_inv : ∀ f, returnMap (returnMapInv f) = f
  return_conjugate : ∀ f,
    returnMap (rightHalfTwist (rightHalfTwist (halfTwist 1 (rightHalfTwist f)))) =
      rightHalfTwist f
  orbit_free : ∀ u p, orbitAction u p = p → u = 1
  orbit_eq_iff : ∀ p q, orbitCoords p = orbitCoords q ↔ ∃! u : Circle, orbitAction u p = q
  orbit_range : Set.range orbitCoords = {x : ℂ × ℝ | x.1 ≠ 0 ∧ x.1 ≠ 4 ∧ 1 < x.2}
  leg_one_winding : ∀ (a b : ℤ) (p : fixedHoleSlotBlock) (t : I),
    legCoord (slotOneThreeChart (slotOneThreeLoop a b p t)) =
      (fixedHoleExponentLoop (2 * a - b) t : ℂ) * legCoord p
  leg_two_winding : ∀ (a b : ℤ) (p : fixedHoleSlotBlock) (t : I),
    legCoord (slotTwoThreeChart (slotTwoThreeLoop a b p t)) =
      (fixedHoleExponentLoop (2 * a - b) t : ℂ) * legCoord p
  leg_orbit_bridge : ∀ a w : ℂ, legCoord (a, w⁻¹) = a ^ 2 * w

/-- Canonical Section 3 package built from `AEndReturn`, `AEndOrbits`, and `AEndSections`. -/
def canonicalAEndReturnOrbitsSectionsPackage : AEndReturnOrbitsSectionsPackage where
  returnMap := aEndReturn
  returnMapInv := aEndReturnInv
  orbitAction := aEndOrbitMove
  orbitCoords := aEndOrbitCoordinates
  legCoord := aEndLegCoordinate
  return_left_inv := aEndReturnInv_aEndReturn
  return_right_inv := aEndReturn_aEndReturnInv
  return_conjugate := aEnd_conjugate
  orbit_free := aEndOrbitMove_free
  orbit_eq_iff := aEndOrbitCoordinates_eq_iff_existsUnique
  orbit_range := range_aEndOrbitCoordinates
  leg_one_winding := aEndLegCoordinate_one
  leg_two_winding := aEndLegCoordinate_two
  leg_orbit_bridge := aEndLegCoordinate_inv_snd

end ReturnOrbitsSections

/-! ## Section 4: Framed Inverse Half-Turn Isotopy & Exchanged Slot `0|3` Package -/

section FramedExchangedSlot

/-! ### Framed Isotopy Germs, Reciprocal Framing Invariant & Sector Motions -/

/-- Every `AEndFramedIsotopy` fixes all three ordered finite punctures `-1, 1, 3` at every
parameter `s`. -/
theorem aEndFramedIsotopy_fixes_each_puncture (K : AEndFramedIsotopy) (s : ℝ) :
    K.motion.atTime s (-1) = -1 ∧
      K.motion.atTime s 1 = 1 ∧
      K.motion.atTime s 3 = 3 :=
  ⟨K.fixed s (-1) (by simp [punctures]),
    K.fixed s 1 (by simp [punctures]),
    K.fixed s 3 (by simp [punctures])⟩

/-- The inverse of `K.motion` is also the identity for `s ≤ 0` and fixes all three
punctures for all `s`. -/
theorem aEndFramedIsotopy_symm_properties (K : AEndFramedIsotopy) :
    (∀ s ≤ 0, ∀ z, (K.motion.atTime s).symm z = z) ∧
      (∀ s z, z ∈ punctures → (K.motion.atTime s).symm z = z) := by
  refine ⟨fun s hs z ↦ ?_, fun s z hz ↦ ?_⟩
  · apply (K.motion.atTime s).injective
    change K.motion.atTime s ((K.motion.atTime s).symm z) = K.motion.atTime s z
    rw [Diffeomorph.apply_symm_apply, K.start s hs]
  · apply (K.motion.atTime s).injective
    change K.motion.atTime s ((K.motion.atTime s).symm z) = K.motion.atTime s z
    rw [Diffeomorph.apply_symm_apply, K.fixed s z hz]

/-- Reciprocal framing law for `AEndFramedIsotopy`: the middle germ rotates by
`+aEndAngle (smoothTransition s)` while the outer germ rotates by
`-aEndAngle (smoothTransition s)`, so the product of their displacements from `1` is
strictly conserved across all `s : ℝ` and both germs execute exact half-turns at `s ≥ 1`. -/
theorem aEndFramedIsotopy_reciprocal_framing (K : AEndFramedIsotopy) :
    ∃ ε R : ℝ, 0 < ε ∧ 4 < R ∧
      (∀ s d Z, ‖d‖ ≤ ε → R ≤ ‖Z‖ →
        (K.motion.atTime s (1 + d) - 1) * (K.motion.atTime s (1 + Z) - 1) = d * Z) ∧
      (∀ s, 1 ≤ s → ∀ d, ‖d‖ ≤ ε → K.motion.atTime s (1 + d) = 1 - d) ∧
      (∀ s, 1 ≤ s → ∀ z, R ≤ ‖z - 1‖ → K.motion.atTime s z = 2 - z) := by
  obtain ⟨ε, R, hε, hR, hmid, hout⟩ := K.germs
  refine ⟨ε, R, hε, hR, ?_, ?_, ?_⟩
  · intro s d Z hd hZ
    have hZ' : R ≤ ‖(1 + Z) - 1‖ := by simpa only [add_sub_cancel_left] using hZ
    rw [hmid s d hd, hout s (1 + Z) hZ', add_sub_cancel_left, add_sub_cancel_left,
      add_sub_cancel_left]
    calc
      d * Complex.exp ((aEndAngle (Real.smoothTransition s) : ℂ) * Complex.I) *
          (Z * Complex.exp (-((aEndAngle (Real.smoothTransition s) : ℂ) * Complex.I)))
        = d * Z * (Complex.exp ((aEndAngle (Real.smoothTransition s) : ℂ) * Complex.I) *
            Complex.exp (-((aEndAngle (Real.smoothTransition s) : ℂ) * Complex.I))) := by ring
      _ = d * Z := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  · intro s hs d hd
    rw [hmid s d hd, Real.smoothTransition.one_of_one_le hs,
      (aEndAngle_bounds 1).2.2 le_rfl, Complex.exp_pi_mul_I]
    ring
  · intro s hs z hz
    rw [hout s z hz, Real.smoothTransition.one_of_one_le hs,
      (aEndAngle_bounds 1).2.2 le_rfl, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring

/-- Symmetric cut-return equation: applying `K.cut_return` at `2 - z` recovers
`rightHalfTwist z`. -/
theorem aEndFramedIsotopy_cut_return_inv (K : AEndFramedIsotopy) {s : ℝ} (hs : 1 ≤ s)
    (z : ℂ) :
    aEndReturn (rightHalfTwist (K.motion.atTime s (2 - z))) = rightHalfTwist z := by
  rw [K.cut_return hs (2 - z), sub_sub_cancel]

/-- Endpoint values of the block-chart motions `aEndLowerMotion K` and `aEndLeftMotion K`:
at `s ≤ 0` they reduce to pure twists, and at `1 ≤ s` `aEndLeftMotion K` evaluates to
`rightHalfTwist (2 - z)`. -/
theorem aEndBlockMotions_endpoints (K : AEndFramedIsotopy) :
    (∀ s ≤ 0, ∀ z, (aEndLowerMotion K).atTime s z = fullTwist (-1) (rightHalfTwist z)) ∧
      (∀ s ≤ 0, ∀ z, (aEndLeftMotion K).atTime s z = aEndReturn (rightHalfTwist z)) ∧
      (∀ s, 1 ≤ s → ∀ z, (aEndLeftMotion K).atTime s z = rightHalfTwist (2 - z)) := by
  refine ⟨fun s hs z ↦ ?_, fun s hs z ↦ ?_, fun s hs z ↦ ?_⟩
  · rw [aEndLowerMotion_apply, K.start s hs]
  · rw [aEndLeftMotion_apply, K.start s hs]
  · rw [aEndLeftMotion_apply, K.cut_return hs]

/-- Both block-chart motions `aEndLowerMotion K` and `aEndLeftMotion K` preserve the
puncture set at every parameter `s`. -/
theorem aEndBlockMotions_mem_punctures_iff (K : AEndFramedIsotopy) (s : ℝ) (z : ℂ) :
    ((aEndLowerMotion K).atTime s z ∈ punctures ↔ z ∈ punctures) ∧
      ((aEndLeftMotion K).atTime s z ∈ punctures ↔ z ∈ punctures) := by
  constructor
  · rw [aEndLowerMotion_apply, fullTwist_neg_mem_punctures_iff,
      rightHalfTwist_mem_punctures_iff, aEndFramedIsotopy_mem_punctures_iff]
  · rw [aEndLeftMotion_apply, aEndReturn_mem_punctures_iff,
      rightHalfTwist_mem_punctures_iff, aEndFramedIsotopy_mem_punctures_iff]

/-! ### Exchanged Slot `0|3` Geometry, Bundle Reduction & Slope Loops (`ExchangedAEndSlot`) -/

/-- Explicit membership characterization of the exchanged A-end slot block `0|3`. -/
theorem mem_slotZeroThreeBlock_iff (q : ℂ × ℂ) :
    q ∈ slotZeroThreeBlock ↔
      (3 < ‖q.1‖ ∧ ‖q.1‖ < 5) ∧ 0 < ‖q.2‖ ∧ ‖q.2‖ < 1 / 2 := Iff.rfl

/-- Every point of `slotZeroThreeBlock` has nonzero coordinates and reciprocal outer base
coordinate `s = 1 / v` of norm strictly greater than `2` (hence off `{0, 1, -1}`). -/
theorem slotZeroThreeBlock_bounds {q : ℂ × ℂ} (hq : q ∈ slotZeroThreeBlock) :
    q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ 2 < ‖q.2⁻¹‖ ∧ q.2⁻¹ ≠ 1 ∧ q.2⁻¹ ≠ -1 := by
  have h1 : q.1 ≠ 0 := norm_pos_iff.mp (by linarith [hq.1.1])
  have h2 : q.2 ≠ 0 := norm_pos_iff.mp hq.2.1
  have hinv : 2 < ‖q.2⁻¹‖ := by
    rw [norm_inv]
    exact (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hq.2.1).mpr
      (by simpa [one_div] using hq.2.2)
  refine ⟨h1, h2, hinv, ?_, ?_⟩
  · intro he
    rw [he, norm_one] at hinv
    norm_num at hinv
  · intro he
    rw [he, norm_neg, norm_one] at hinv
    norm_num at hinv

/-- Every point of the exchanged A-end slot `0|3` lies strictly off the filled seam-0 core
`s = 1`, so `slotZeroThreeChart.symm` reduces directly to the unfilled `seamZeroChart`. -/
theorem slotZeroThreeChart_symm_bundle {q : ℂ × ℂ} (hq : q ∈ slotZeroThreeBlock) :
    slotZeroThreeChart.symm q = seamZeroChart.symm (seamZeroOldCoordinates (q.1, q.2⁻¹)) := by
  obtain ⟨_, h2, _, hne1, hnen1⟩ := slotZeroThreeBlock_bounds hq
  rw [slotZeroThreeChart_symm_apply]
  exact seamZeroFilledChart_symm_bundle (q.1, q.2⁻¹) hq.1 (inv_ne_zero h2) hne1 hnen1

/-- Integral torus slope action `((u : ℂ)^a · d, (u : ℂ)^b · v)` on `slotZeroThreeBlock`. -/
def slotZeroThreeSlope (a b : ℤ) (u : Circle) (q : slotZeroThreeBlock) :
    slotZeroThreeBlock :=
  ⟨((u : ℂ) ^ a * q.val.1, (u : ℂ) ^ b * q.val.2), by
    have h1 : ‖(u : ℂ) ^ a * q.val.1‖ = ‖q.val.1‖ := by simp [norm_zpow]
    have h2 : ‖(u : ℂ) ^ b * q.val.2‖ = ‖q.val.2‖ := by simp [norm_zpow]
    refine ⟨?_, h2.symm ▸ q.property.2.1, h2.symm ▸ q.property.2.2⟩
    change 3 < ‖(u : ℂ) ^ a * q.val.1‖ ∧ ‖(u : ℂ) ^ a * q.val.1‖ < 5
    rw [h1]
    exact q.property.1⟩

/-- Group-action and slope-addition laws for `slotZeroThreeSlope`. -/
theorem slotZeroThreeSlope_laws (a b a' b' : ℤ) (u v : Circle) (q : slotZeroThreeBlock) :
    slotZeroThreeSlope a b 1 q = q ∧
      slotZeroThreeSlope a b (u * v) q =
        slotZeroThreeSlope a b u (slotZeroThreeSlope a b v q) ∧
      slotZeroThreeSlope (a + a') (b + b') u q =
        slotZeroThreeSlope a b u (slotZeroThreeSlope a' b' u q) := by
  refine ⟨Subtype.ext (by simp [slotZeroThreeSlope]),
    Subtype.ext (Prod.ext ?_ ?_),
    Subtype.ext (by
      simp only [slotZeroThreeSlope, zpow_add₀ u.coe_ne_zero, mul_assoc])⟩
  · change ((u * v : Circle) : ℂ) ^ a * q.val.1 =
      (u : ℂ) ^ a * ((v : ℂ) ^ a * q.val.1)
    rw [Circle.coe_mul, mul_zpow, mul_assoc]
  · change ((u * v : Circle) : ℂ) ^ b * q.val.2 =
      (u : ℂ) ^ b * ((v : ℂ) ^ b * q.val.2)
    rw [Circle.coe_mul, mul_zpow, mul_assoc]

/-- Parametrized slope loop in `slotZeroThreeBlock`. -/
def slotZeroThreeSlopeLoop (a b : ℤ) (q : slotZeroThreeBlock) : Path q q where
  toFun t := slotZeroThreeSlope a b (Circle.expLoop t) q
  continuous_toFun :=
    let hc : Continuous (fun u : Circle ↦ (u : ℂ)) := continuous_subtypeVal
    (((hc.comp ((continuous_zpow a).comp Circle.expLoop.continuous)).mul
      (continuous_const : Continuous fun _ : I ↦ q.val.1)).prodMk
        ((hc.comp ((continuous_zpow b).comp Circle.expLoop.continuous)).mul
          (continuous_const : Continuous fun _ : I ↦ q.val.2))).subtype_mk _
  source' := Subtype.ext (by simp [slotZeroThreeSlope])
  target' := Subtype.ext (by simp [slotZeroThreeSlope])

/-- Push a torus slope loop in the exchanged A-end slot `0|3` into `OSpace` through
`slotZeroThreeChart`. -/
def slotZeroThreeLoop (a b : ℤ) (q : slotZeroThreeBlock) :
    Path (slotZeroThreeChart.symm q.val) (slotZeroThreeChart.symm q.val) :=
  pathOn ((slotZeroThreeSlopeLoop a b q).map continuous_subtypeVal)
    slotZeroThreeChart.continuousOn_symm
    (fun t ↦ slotZeroThreeChart_target.symm ▸ (slotZeroThreeSlopeLoop a b q t).property)

/-- Reading `slotZeroThreeLoop` back through `slotZeroThreeChart` recovers the exact slope
exponents `(a, b)` pointwise. -/
theorem slotZeroThreeLoop_coordinates (a b : ℤ) (q : slotZeroThreeBlock) (t : I) :
    slotZeroThreeChart (slotZeroThreeLoop a b q t) =
      ((fixedHoleExponentLoop a t : ℂ) * q.val.1,
        (fixedHoleExponentLoop b t : ℂ) * q.val.2) :=
  slotZeroThreeChart.right_inv
    (slotZeroThreeChart_target.symm ▸ (slotZeroThreeSlopeLoop a b q t).property)

/-- Orbit-coordinate projection of `slotZeroThreeLoop`: slope `(a, b)` winds `a - 3b` times
in `slotZeroThreeOrbit`, matching `slotZeroThreeOrbit_slope`. -/
theorem slotZeroThreeLoop_orbit (a b : ℤ) (q : slotZeroThreeBlock) (t : I) :
    slotZeroThreeOrbit (slotZeroThreeChart (slotZeroThreeLoop a b q t)) =
      (fixedHoleExponentLoop (a - 3 * b) t : ℂ) * slotZeroThreeOrbit q := by
  have h := slotZeroThreeOrbit_slope q (Circle.expLoop t) a b
  have hcoe : (fixedHoleExponentLoop (a - 3 * b) t : ℂ) =
      (Circle.expLoop t : ℂ) ^ (a - 3 * b) := by
    simp [fixedHoleExponentLoop]
  rw [hcoe]
  simpa only [slotZeroThreeLoop, pathOn_apply, Path.map_coe, Function.comp_apply,
    slotZeroThreeSlopeLoop, Path.coe_mk_mk, slotZeroThreeSlope] using h

/-- Every torus slope loop in `slotZeroThreeBlock` preserves the norm of
`slotZeroThreeOrbit`. -/
theorem norm_slotZeroThreeLoop_orbit (a b : ℤ) (q : slotZeroThreeBlock) (t : I) :
    ‖slotZeroThreeOrbit (slotZeroThreeChart (slotZeroThreeLoop a b q t))‖ =
      ‖slotZeroThreeOrbit q‖ := by
  rw [slotZeroThreeLoop_orbit, norm_mul, Circle.norm_coe, one_mul]

/-- Complete exchanged-slot `0|3` winding table and `Circle.degree` formula (Paper X
l.500–504, 535–536, Table 1 row 0):
- kernel of `a - 3b` is precisely `a = 3b`, spanned by the seam-3 regular fiber `(3, 1)`;
- meridian `(1, 0)` has orbit exponent `1`;
- outer base loop `(0, 1)` has orbit exponent `-3`;
- seam-3 regular orbit `(3, 1)` has orbit exponent `0` (constant projection);
- general orbit exponent loop has `Circle.degree = a - 3b`. -/
theorem slotZeroThree_winding_table (q : slotZeroThreeBlock) :
    (∀ a b : ℤ, a - 3 * b = 0 ↔ a = 3 * b) ∧
      (∀ t : I, slotZeroThreeOrbit (slotZeroThreeChart (slotZeroThreeLoop 1 0 q t)) =
        (fixedHoleExponentLoop 1 t : ℂ) * slotZeroThreeOrbit q) ∧
      (∀ t : I, slotZeroThreeOrbit (slotZeroThreeChart (slotZeroThreeLoop 0 1 q t)) =
        (fixedHoleExponentLoop (-3) t : ℂ) * slotZeroThreeOrbit q) ∧
      (∀ t : I, slotZeroThreeOrbit (slotZeroThreeChart (slotZeroThreeLoop 3 1 q t)) =
        slotZeroThreeOrbit q) ∧
      (∀ a b : ℤ, Circle.degree (fixedHoleExponentLoop (a - 3 * b)) = a - 3 * b) := by
  refine ⟨fun a b ↦ by omega, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun a b ↦ degree_fixedHoleExponentLoop (a - 3 * b)⟩
  · simpa using slotZeroThreeLoop_orbit 1 0 q t
  · simpa using slotZeroThreeLoop_orbit 0 1 q t
  · have h := slotZeroThreeLoop_orbit 3 1 q t
    have h0 : (fixedHoleExponentLoop 0 t : ℂ) = 1 := by simp [fixedHoleExponentLoop]
    simpa [h0] using h

/-- Section 4 bundled package unifying `AEndFramedIsotopy` and `ExchangedAEndSlot`. -/
structure AEndFramedIsotopyExchangedSlotPackage where
  /-- The framed inverse half-turn isotopy of T3. -/
  isotopy : AEndFramedIsotopy
  /-- Exchanged-hole slot `0|3` chart in `OSpace`. -/
  exchangedChart : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Orbit coordinate `(d, v) ↦ d / v³` on slot `0|3`. -/
  exchangedOrbit : ℂ × ℂ → ℂ
  isotopy_cut_return : ∀ {s : ℝ}, 1 ≤ s → ∀ z,
    aEndReturn (rightHalfTwist (isotopy.motion.atTime s z)) = rightHalfTwist (2 - z)
  isotopy_reciprocal_germs : ∃ ε R : ℝ, 0 < ε ∧ 4 < R ∧
    (∀ s d Z, ‖d‖ ≤ ε → R ≤ ‖Z‖ →
      (isotopy.motion.atTime s (1 + d) - 1) * (isotopy.motion.atTime s (1 + Z) - 1) = d * Z) ∧
    (∀ s, 1 ≤ s → ∀ d, ‖d‖ ≤ ε → isotopy.motion.atTime s (1 + d) = 1 - d) ∧
    (∀ s, 1 ≤ s → ∀ z, R ≤ ‖z - 1‖ → isotopy.motion.atTime s z = 2 - z)
  exchangedChart_target : exchangedChart.target = slotZeroThreeBlock
  exchangedChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ exchangedChart exchangedChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ exchangedChart.symm exchangedChart.target
  exchanged_symm_bundle : ∀ {q : ℂ × ℂ}, q ∈ slotZeroThreeBlock →
    exchangedChart.symm q = seamZeroChart.symm (seamZeroOldCoordinates (q.1, q.2⁻¹))
  exchanged_orbit_slope : ∀ (q : slotZeroThreeBlock) (a b : ℤ) (t : I),
    exchangedOrbit (exchangedChart (slotZeroThreeLoop a b q t)) =
      (fixedHoleExponentLoop (a - 3 * b) t : ℂ) * exchangedOrbit q

/-- Canonical Section 4 package built from `aEndFramedIsotopy` and `slotZeroThreeChart`. -/
def canonicalAEndFramedIsotopyExchangedSlotPackage :
    AEndFramedIsotopyExchangedSlotPackage where
  isotopy := aEndFramedIsotopy
  exchangedChart := slotZeroThreeChart
  exchangedOrbit := slotZeroThreeOrbit
  isotopy_cut_return := fun hs z ↦ aEndFramedIsotopy.cut_return hs z
  isotopy_reciprocal_germs := aEndFramedIsotopy_reciprocal_framing aEndFramedIsotopy
  exchangedChart_target := slotZeroThreeChart_target
  exchangedChart_smooth := slotZeroThreeChart_smooth
  exchanged_symm_bundle := fun hq ↦ slotZeroThreeChart_symm_bundle hq
  exchanged_orbit_slope := fun q a b t ↦ slotZeroThreeLoop_orbit a b q t

end FramedExchangedSlot

/-! ## Section 5: Master A-End Framed Isotopy Unifying Assembly -/

section MasterAssembly

/-- Unified comparison of all three seam-3 boundary slots (`1|3`, `2|3`, and `0|3`)
together with the global A-end chart `aEndChart` in `OSpace`. -/
structure AEndSlotWindingComparison where
  /-- Global A-end chart on `OSpace`. -/
  globalChart : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Fixed-hole slot `1|3` chart. -/
  slotOneThree : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Fixed-hole slot `2|3` chart. -/
  slotTwoThree : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Exchanged-hole slot `0|3` chart. -/
  slotZeroThree : OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Smoothness of the global A-end chart `aEndChart`. -/
  global_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ globalChart globalChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ globalChart.symm globalChart.target
  /-- Smoothness of the fixed-hole slot `1|3` chart. -/
  slotOneThree_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotOneThree slotOneThree.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotOneThree.symm slotOneThree.target
  /-- Smoothness of the fixed-hole slot `2|3` chart. -/
  slotTwoThree_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotTwoThree slotTwoThree.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotTwoThree.symm slotTwoThree.target
  /-- Smoothness of the exchanged-hole slot `0|3` chart. -/
  slotZeroThree_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotZeroThree slotZeroThree.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotZeroThree.symm slotZeroThree.target
  /-- Regular fiber slope `(1, 2)` is in the orbit kernel at both fixed-hole slots `1|3` and
  `2|3`, while `(1, 1)` is a degree-`1` section and `(1, 0)` has degree `2`. -/
  fixedHole_orbit_degrees :
    Circle.degree (fixedHoleExponentLoop (2 * 1 - 0)) = 2 ∧
      Circle.degree (fixedHoleExponentLoop (2 * 1 - 2)) = 0 ∧
      Circle.degree (fixedHoleExponentLoop (2 * 1 - 1)) = 1
  /-- Regular fiber slope `(3, 1)` is in the orbit kernel at the exchanged slot `0|3`, while
  the meridian `(1, 0)` has degree `1`. -/
  exchangedSlot_orbit_degrees :
    Circle.degree (fixedHoleExponentLoop (1 - 3 * 0)) = 1 ∧
      Circle.degree (fixedHoleExponentLoop (3 - 3 * 1)) = 0
  /-- Simultaneous orbit-projection laws across all three seam-3 slots. -/
  three_slot_projections :
    (∀ (a b : ℤ) (p : fixedHoleSlotBlock) (t : I),
      aEndLegCoordinate (slotOneThree (slotOneThreeLoop a b p t)) =
        (fixedHoleExponentLoop (2 * a - b) t : ℂ) * aEndLegCoordinate p) ∧
    (∀ (a b : ℤ) (p : fixedHoleSlotBlock) (t : I),
      aEndLegCoordinate (slotTwoThree (slotTwoThreeLoop a b p t)) =
        (fixedHoleExponentLoop (2 * a - b) t : ℂ) * aEndLegCoordinate p) ∧
    (∀ (a b : ℤ) (q : slotZeroThreeBlock) (t : I),
      slotZeroThreeOrbit (slotZeroThree (slotZeroThreeLoop a b q t)) =
        (fixedHoleExponentLoop (a - 3 * b) t : ℂ) * slotZeroThreeOrbit q)

/-- Canonical three-slot winding comparison witness. -/
def canonicalAEndSlotWindingComparison : AEndSlotWindingComparison where
  globalChart := aEndChart
  slotOneThree := slotOneThreeChart
  slotTwoThree := slotTwoThreeChart
  slotZeroThree := slotZeroThreeChart
  global_smooth := aEndChart_smooth
  slotOneThree_smooth := slotOneThreeChart_smooth
  slotTwoThree_smooth := slotTwoThreeChart_smooth
  slotZeroThree_smooth := slotZeroThreeChart_smooth
  fixedHole_orbit_degrees :=
    ⟨degree_fixedHoleExponentLoop 2,
      degree_fixedHoleExponentLoop 0,
      degree_fixedHoleExponentLoop 1⟩
  exchangedSlot_orbit_degrees :=
    ⟨degree_fixedHoleExponentLoop 1,
      degree_fixedHoleExponentLoop 0⟩
  three_slot_projections :=
    ⟨aEndLegCoordinate_one, aEndLegCoordinate_two, fun a b q t ↦ slotZeroThreeLoop_orbit a b q t⟩

/-- Top-level master assembly unifying all 12 `Paper.Manifold` A-end leaf modules into a
single coherent seam-3 chart, flow, track, return, orbit, framed-isotopy, and three-slot
interface for Paper X §2.1 & T3. -/
structure AEndSeamThreeMasterAssembly where
  /-- Section 1: slit-block charts, sector maps, global chart, and disk transport. -/
  slitChartsDisk : AEndSlitChartsDiskPackage
  /-- Section 2: fiber flow, puncture tracks, and rigid/braid ambient motions. -/
  flowTracksMotions : AEndFlowTracksMotionsPackage
  /-- Section 3: clockwise return, principal `Circle`-orbits, and fixed-hole sections. -/
  returnOrbitsSections : AEndReturnOrbitsSectionsPackage
  /-- Section 4: framed inverse half-turn isotopy and exchanged slot `0|3`. -/
  framedExchangedSlot : AEndFramedIsotopyExchangedSlotPackage
  /-- Section 5: unified three-slot winding comparison (`1|3`, `2|3`, `0|3`). -/
  slotComparison : AEndSlotWindingComparison
  /-- Coherence: Sections 1 and 4 share the exact same framed isotopy. -/
  isotopy_coherent : slitChartsDisk.isotopy = framedExchangedSlot.isotopy
  /-- Coherence: Section 1's global chart is `aEndChart`. -/
  globalChart_coherent : slitChartsDisk.globalChart = aEndChart
  /-- Coherence: Section 1's bundle chart is `aEndBundleChart`. -/
  bundleChart_coherent : slitChartsDisk.bundleChart = aEndBundleChart
  /-- Coherence: Section 4's exchanged chart is `slotZeroThreeChart`. -/
  exchangedChart_coherent : framedExchangedSlot.exchangedChart = slotZeroThreeChart
  /-- Coherence: Section 3's orbit coordinates are `aEndOrbitCoordinates`. -/
  orbitCoords_coherent : returnOrbitsSections.orbitCoords = aEndOrbitCoordinates

/-- Canonical master assembly combining all 12 `Paper.Manifold` A-end leaf modules. -/
def canonicalAEndSeamThreeMasterAssembly : AEndSeamThreeMasterAssembly where
  slitChartsDisk := canonicalAEndSlitChartsDiskPackage
  flowTracksMotions := canonicalAEndFlowTracksMotionsPackage
  returnOrbitsSections := canonicalAEndReturnOrbitsSectionsPackage
  framedExchangedSlot := canonicalAEndFramedIsotopyExchangedSlotPackage
  slotComparison := canonicalAEndSlotWindingComparison
  isotopy_coherent := rfl
  globalChart_coherent := rfl
  bundleChart_coherent := rfl
  exchangedChart_coherent := rfl
  orbitCoords_coherent := rfl

/-- **Seam-3 Atlas, Principal Circle Action & Three-Slot Winding Law:**
There exists a smooth global A-end chart `aEndChart` on `OSpace` with exact target
`aEndModelRegion`, exact exterior source `bundleOpenInclusion '' {1 < ‖proj x‖}`, base
projection compatibility on `BundleSpace`, a free principal `Circle`-action with exact
quotient `ℂ \ {0, 4} × (1, ∞)` lifting to regular orbit loops in `OSpace`, and smooth
boundary-slot charts at `1|3`, `2|3`, and `0|3` whose regular-fiber kernels are `(1, 2)`,
`(1, 2)`, and `(3, 1)` respectively. -/
theorem aEnd_seamThree_complete_atlas_and_orbit_theorem :
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ aEndChart aEndChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ aEndChart.symm aEndChart.target) ∧
    aEndChart.target = aEndModelRegion ∧
    aEndChart.source = bundleOpenInclusion '' {x : BundleSpace | 1 < ‖BundleSpace.proj x‖} ∧
    (∀ p q : aEndModelRegion,
      aEndOrbitCoordinates p = aEndOrbitCoordinates q ↔
        ∃! u : Circle, aEndOrbitMove u p = q) ∧
    Set.range aEndOrbitCoordinates = {x : ℂ × ℝ | x.1 ≠ 0 ∧ x.1 ≠ 4 ∧ 1 < x.2} ∧
    (∀ (p : fixedHoleSlotBlock) (t : I),
      aEndLegCoordinate (slotOneThreeChart (slotOneThreeLoop 1 2 p t)) = aEndLegCoordinate p ∧
      aEndLegCoordinate (slotTwoThreeChart (slotTwoThreeLoop 1 2 p t)) = aEndLegCoordinate p) ∧
    (∀ (q : slotZeroThreeBlock) (t : I),
      slotZeroThreeOrbit (slotZeroThreeChart (slotZeroThreeLoop 3 1 q t)) =
        slotZeroThreeOrbit q) := by
  let M := canonicalAEndSeamThreeMasterAssembly
  refine ⟨M.slotComparison.global_smooth, M.slitChartsDisk.globalChart_target_eq,
    aEndChart_source_eq, M.returnOrbitsSections.orbit_eq_iff,
    M.returnOrbitsSections.orbit_range, fun p t ↦ ?_, fun q t ↦ ?_⟩
  · exact ⟨(aEndLegCoordinate_one_table p t).2.1, (aEndLegCoordinate_two_table p t).2.1⟩
  · exact (slotZeroThree_winding_table q).2.2.2.1 t

/-- **Configuration Tracks to Global Framed Isotopy & Slit-Block Compatibility:**
Combines the T3 construction across `AEndTracks`, `AEndMotions`, `AEndFiberFlow`,
`AEndDiskTransport`, `AEndFramedIsotopy`, `AEndReturn`, `AEndSectorMaps`, and
`AEndBlockCharts`:
1. The smooth barycenter-preserving, collision-free homotopy `aEndTrackHomotopy` connects
   the rigid half-turn tracks to the three-stage Artin braid `σ₂ σ₁ σ₂` tracks.
2. The finite disk transport flow `L` carries all three rigid puncture centers onto
   `aEndBraidTrack` at `s = 1` while fixing `t = 0` and the exterior `‖z - 1‖ > R`.
3. The resulting framed isotopy `K = aEndFramedIsotopy` has reciprocal middle/outer germ
   half-turns, satisfies the cyclic slit-return equation `aEndReturn (V (K_s z)) = V (2 - z)`
   for `1 ≤ s`, and induces smooth compatible slit-block charts covering `{1 < ‖w‖}`. -/
theorem aEnd_framed_isotopy_from_tracks_to_global_chart :
    (∀ s t, Function.Injective (aEndTrackHomotopy s t) ∧
      ∑ j : Fin 3, aEndTrackHomotopy s t j = 3) ∧
    (∃ D : AEndDiskTransportData,
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ j : Fin 3,
        D.flow.atTime (1, t) (aEndRigidTrack t j) = aEndBraidTrack t j) ∧
    (∃ ε R : ℝ, 0 < ε ∧ 4 < R ∧
      (∀ s d Z, ‖d‖ ≤ ε → R ≤ ‖Z‖ →
        (aEndFramedIsotopy.motion.atTime s (1 + d) - 1) *
          (aEndFramedIsotopy.motion.atTime s (1 + Z) - 1) = d * Z)) ∧
    (∀ {s : ℝ}, 1 ≤ s → ∀ z,
      aEndReturn (rightHalfTwist (aEndFramedIsotopy.motion.atTime s z)) =
        rightHalfTwist (2 - z)) ∧
    (∀ {w : ℂ}, w.im ≠ 0 → w.re ≠ 1 / 2 → ∀ a : ℂ,
      pw (-1) w (aEndFirstSector aEndFramedIsotopy w (1 + a * aEndLeftRoot w)) =
        aEndSecondSector aEndFramedIsotopy w (1 + a * aEndSecondRoot w)) ∧
    ((aEndLower : Set ℂ) ∪ aEndUpper) ∪ ((aEndLeft : Set ℂ) ∪ aEndRight) =
      {w : ℂ | 1 < ‖w‖} := by
  let M := canonicalAEndSeamThreeMasterAssembly
  refine ⟨fun s t ↦ ⟨M.flowTracksMotions.track_injective s t,
      M.flowTracksMotions.track_sum s t⟩,
    ⟨M.slitChartsDisk.diskTransport,
      fun ht j ↦ M.slitChartsDisk.diskTransport.transport_center_one ht j⟩,
    ?_, M.framedExchangedSlot.isotopy_cut_return, M.slitChartsDisk.sector_agree,
    aEndFourSectors_cover_exterior⟩
  obtain ⟨ε, R, hε, hR, hprod, _, _⟩ := M.framedExchangedSlot.isotopy_reciprocal_germs
  exact ⟨ε, R, hε, hR, hprod⟩

/-- **Deck Involution, Puncture Monodromy & Three-Slot Winding Compatibility:**
Combines the discrete symmetries and monodromy permutations of seam 3:
- half-period `-1 ∈ Circle` acts on `aEndModelRegion` as the deck involution
  `(a, w) ↦ (-a, w)`, matching the upper-right square-root sign switch
  `aEndLeftRoot w = -aEndSecondRoot w`;
- `aEndReturn` exchanges `-1 ↔ 1` and fixes `3`, while `aEndBraidMotion 1` and
  `aEndRigidMotion 1` exchange `-1 ↔ 3` and fix `1`;
- `aEndLegCoordinate (a, w⁻¹) = a² w` identifies the fixed-hole orbit projection with
  `aEndOrbitCoordinates`, giving exact winding degrees `(2, 0, 1)` on `1|3` & `2|3` and
  `(1, 0)` on `0|3` for `(1, 0)` and `(3, 1)`. -/
theorem aEnd_deck_involution_and_slot_monodromy_theorem :
    (∀ p : aEndModelRegion, (aEndOrbitMove (-1 : Circle) p).val = (-p.val.1, p.val.2)) ∧
    (∀ {w : ℂ}, 0 < w.im → 1 / 2 < w.re → aEndLeftRoot w = -aEndSecondRoot w) ∧
    (aEndReturn (-1) = 1 ∧ aEndReturn 1 = -1 ∧ aEndReturn 3 = 3) ∧
    (aEndBraidMotion.atTime 1 (-1) = 3 ∧
      aEndBraidMotion.atTime 1 1 = 1 ∧
      aEndBraidMotion.atTime 1 3 = -1) ∧
    (∀ a w : ℂ, aEndLegCoordinate (a, w⁻¹) = a ^ 2 * w) ∧
    (Circle.degree (fixedHoleExponentLoop (2 * 1 - 0)) = 2 ∧
      Circle.degree (fixedHoleExponentLoop (2 * 1 - 2)) = 0 ∧
      Circle.degree (fixedHoleExponentLoop (2 * 1 - 1)) = 1 ∧
      Circle.degree (fixedHoleExponentLoop (1 - 3 * 0)) = 1 ∧
      Circle.degree (fixedHoleExponentLoop (3 - 3 * 1)) = 0) := by
  let M := canonicalAEndSeamThreeMasterAssembly
  refine ⟨aEndOrbitMove_neg_one, fun hi hr ↦ aEndLeftRoot_eq_neg_secondRoot_upperRight hi hr,
    aEndReturn_punctures, aEndBraidMotion_one_punctures,
    M.returnOrbitsSections.leg_orbit_bridge,
    M.slotComparison.fixedHole_orbit_degrees.1,
    M.slotComparison.fixedHole_orbit_degrees.2.1,
    M.slotComparison.fixedHole_orbit_degrees.2.2,
    M.slotComparison.exchangedSlot_orbit_degrees.1,
    M.slotComparison.exchangedSlot_orbit_degrees.2⟩

end MasterAssembly

end ExoticS4.Paper.Manifold.AEndFramedIsotopyAssembly
