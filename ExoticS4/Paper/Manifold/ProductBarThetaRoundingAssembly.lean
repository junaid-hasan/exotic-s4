/-
Paper X, Sections 2 & 4 (Product-Bar Theta-Rounding Assembly):
Unifying the once-punctured torus model, compact rounded product-bar core, puncture commutator
word, smooth radial opening, cut-torus diffeomorphism, external and self cuff collars, based
three-cuff free-group presentation at common half-depth, compact theta-band pants, parametrized
outer cuff, surface sweep homotopy to the theta spine, four-corner coordinate charts, and
smooth corner rounding relative to closed positive-width self collars across all 14
`Paper.Manifold.ProductBar*` leaf modules.
-/
module

public import ExoticS4.Paper.Manifold.ProductBarTorus
public import ExoticS4.Paper.Manifold.ProductBarCore
public import ExoticS4.Paper.Manifold.ProductBarPuncture
public import ExoticS4.Paper.Manifold.ProductBarSmoothRadius
public import ExoticS4.Paper.Manifold.ProductBarCut
public import ExoticS4.Paper.Manifold.ProductBarExternal
public import ExoticS4.Paper.Manifold.ProductBarSelf
public import ExoticS4.Paper.Manifold.ProductBarBasedCuffs
public import ExoticS4.Paper.Manifold.ProductBarExternalBasedCuff
public import ExoticS4.Paper.Manifold.ProductBarThetaBand
public import ExoticS4.Paper.Manifold.ProductBarThetaOuter
public import ExoticS4.Paper.Manifold.ProductBarThetaSweep
public import ExoticS4.Paper.Manifold.ProductBarThetaCorners
public import ExoticS4.Paper.Manifold.ProductBarThetaRounding

import all ExoticS4.Paper.Manifold.ProductBarCore
import all ExoticS4.Paper.Manifold.ProductBarPuncture
import all ExoticS4.Paper.Manifold.ProductBarCut
import all ExoticS4.Paper.Manifold.ProductBarSelf
import all ExoticS4.Paper.Manifold.ProductBarBasedCuffs
import all ExoticS4.Paper.Manifold.ProductBarExternalBasedCuff
import all ExoticS4.Paper.Manifold.ProductBarThetaBand
import all ExoticS4.Paper.Manifold.ProductBarThetaOuter
import all ExoticS4.Paper.Manifold.ProductBarThetaCorners
import all ExoticS4.Paper.Manifold.ProductBarThetaRounding

/-!
# Product-Bar Theta-Rounding Assembly

This assembly combines 14 `Paper.Manifold.ProductBar*` modules into four geometric-topological
packages and a combined interface (Paper X, l.624–656, 720–721, 750–756, 1619–1624):

1. **Section 1 — Product-Bar Torus, Core, Puncture & Smooth Radius Package
   (`ProductBarCoreRadiusPackage`)**:
   Unifies `ProductBarTorus`, `ProductBarCore`, `ProductBarPuncture`, and
   `ProductBarSmoothRadius`. Establishes quantitative radial/height bounds on `torusRadiusSq`,
   `roundedCore`, and `RoundedBoundary`, constructs smooth diffeomorphic boundary involutions
   (`boundaryVerticalFlip`, `boundaryTorusSwap`, `boundaryDiagonalInvol`), analyzes the smooth
   radial opening `collapseRadius` and its order-isomorphism / interval-mapping properties at the
   cut parameters `a = √(1/2)`, `b = 1`, and proves nontriviality, non-commutativity, and
   abelianization vanishing of the geometric puncture commutator `[x₀, x₁]` in `FreeGroup (Fin 2)`.

2. **Section 2 — Product-Bar Cut, Self & External Based-Cuff Geometry Package
   (`ProductBarCuffGeometryPackage`)**:
   Unifies `ProductBarCut`, `ProductBarExternal`, `ProductBarSelf`, `ProductBarBasedCuffs`, and
   `ProductBarExternalBasedCuff`. Builds smooth sheet-to-punctured-torus and sheet-to-sheet
   diffeomorphisms, establishes strict height/radius localization and pairwise disjointness of
   all three cuff strips (`selfStrip true`, `selfStrip false`, `externalStrip`), proves exact
   action of `boundaryVerticalFlip` and `boundaryDiagonalInvol` on external and self cuffs,
   constructs the common half-depth collar embedding `pushToDepth`, and bundles the joint
   three-cuff based free-group presentation (`ThreeCuffBasedFreePresentation`) with full
   generation, nontriviality, and re-basing conjugation laws.

3. **Section 3 — Theta-Band Spine, Outer Region & Sweep Package
   (`ProductBarThetaSweepPackage`)**:
   Unifies `ProductBarThetaBand`, `ProductBarThetaOuter`, and `ProductBarThetaSweep`. Proves
   compactness and path-connectedness of `annulus`, `range point`, `pants`, and `range outerCuff`,
   establishes `annulus_height_sq_ge` (`13/10 ≤ t²`), `annulus_subset_signedSheet`,
   `annulus_disjoint_externalStrip`, `range_selfCuff_subset_annulus`, and an intermediate-value
   crossing theorem (`thetaBand_crosses_externalCuff`) showing every fiber of the theta band meets
   the height-zero external cuff, then derives the `PathGroup` difference-word factorization of
   `thetaSpineLoop` and pushes both the sweep homotopy and disjointness to `roundedCoreHalfDepth`.

4. **Section 4 — Theta Corners & Smooth Corner Rounding Package
   (`ProductBarThetaRoundingPackage`)**:
   Unifies `ProductBarThetaCorners` and `ProductBarThetaRounding`. Analyzes the four distinct
   corners, closed positive-width self collars (`closedSelfCollar`), straight collar-side
   coordinates, and `roundedOffset` geometry, packages `RoundedCornerStripData` and
   `SmoothRoundedOuterCuffData`, and proves the smooth rounded-cuff surface-word theorem both on
   `RoundedBoundary` and pushed into `roundedInterior` at `roundedCoreHalfDepth`.

5. **Section 5 — Combined Product-Bar Theta-Rounding Assembly
   (`ProductBarThetaRoundingMasterAssembly`)**:
   Combines all four packages across the 14 modules into one summary record and proves the
   combined equivalence, boundary decomposition, and theta-rounding theorems.
-/

set_option autoImplicit false

open Set Topology TopologicalSpace Metric
open ExoticS4.KnotBar ExoticS4.KnotBar.ProductBar
open scoped Manifold ContDiff unitInterval commutatorElement

public noncomputable section

namespace ExoticS4.Paper.Manifold.ProductBarThetaRoundingAssembly

/-! ## Section 1: Product-Bar Torus, Core, Puncture & Smooth Radius Package -/

section CoreRadius

/-! ### Radial Bounds, Core Geometry & Topological Properties -/

/-- The squared torus radial function is bounded between `0` and `4` everywhere on `T²`. -/
theorem torusRadiusSq_bounds (q : Circle × Circle) :
    0 ≤ torusRadiusSq q ∧ torusRadiusSq q ≤ 4 := by
  have h1 := Complex.abs_re_le_norm (q.1 : ℂ)
  have h2 := Complex.abs_re_le_norm (q.2 : ℂ)
  rw [Circle.norm_coe] at h1 h2
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  unfold torusRadiusSq
  constructor <;> linarith

/-- The squared torus radial function is always nonnegative. -/
theorem torusRadiusSq_nonneg (q : Circle × Circle) : 0 ≤ torusRadiusSq q :=
  (torusRadiusSq_bounds q).1

/-- The squared torus radial function never exceeds `4`. -/
theorem torusRadiusSq_le_four (q : Circle × Circle) : torusRadiusSq q ≤ 4 :=
  (torusRadiusSq_bounds q).2

/-- The squared radial function vanishes precisely at the puncture `(-1, -1)`. -/
theorem torusRadiusSq_eq_zero_iff (q : Circle × Circle) :
    torusRadiusSq q = 0 ↔ q = (-1, -1) := by
  constructor
  · intro hz
    by_contra hne
    exact hz.not_gt ((torusRadiusSq_pos_iff q).mpr hne)
  · rintro rfl
    norm_num [torusRadiusSq]

/-- The squared radial function attains its maximum `4` precisely at `(1, 1)`. -/
theorem torusRadiusSq_eq_four_iff (q : Circle × Circle) :
    torusRadiusSq q = 4 ↔ q = (1, 1) := by
  constructor
  · intro h4
    have h1 := Complex.re_le_norm (q.1 : ℂ)
    have h2 := Complex.re_le_norm (q.2 : ℂ)
    rw [Circle.norm_coe] at h1 h2
    unfold torusRadiusSq at h4
    have hr1 : (q.1 : ℂ).re = 1 := by linarith
    have hr2 : (q.2 : ℂ).re = 1 := by linarith
    have hEq (u : Circle) (hu : (u : ℂ).re = 1) : u = 1 := by
      have him : (u : ℂ).im ^ 2 = 0 := by
        rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe, hu]
        norm_num
      have hi : (u : ℂ).im = 0 := (pow_eq_zero_iff (n := 2) (by decide)).mp him
      exact Circle.ext (Complex.ext (by simpa using hu) (by simpa using hi))
    exact Prod.ext (hEq q.1 hr1) (hEq q.2 hr2)
  · rintro rfl
    norm_num [torusRadiusSq]

/-- The squared radial function is symmetric under swapping the two torus factors. -/
theorem torusRadiusSq_swap (q : Circle × Circle) :
    torusRadiusSq q.swap = torusRadiusSq q := by
  simp only [torusRadiusSq, Prod.fst_swap, Prod.snd_swap]
  ring

/-- Along the vertical cutting circle (`q.1 = 1`), the squared radial function is at least `2`. -/
theorem torusRadiusSq_ge_two_of_fst_one (v : Circle) : 2 ≤ torusRadiusSq (1, v) := by
  have hv := (abs_le.mp (by simpa using Complex.abs_re_le_norm (v : ℂ))).1
  unfold torusRadiusSq
  simp only [Circle.coe_one, Complex.one_re]
  linarith

/-- Along the horizontal cutting circle (`q.2 = 1`), the squared radial function is at least `2`. -/
theorem torusRadiusSq_ge_two_of_snd_one (u : Circle) : 2 ≤ torusRadiusSq (u, 1) := by
  rw [← torusRadiusSq_swap]
  exact torusRadiusSq_ge_two_of_fst_one u

/-- The open cut torus is a strict open subset of the once-punctured torus. -/
theorem cutTorus_subset_puncturedTorus :
    (cutTorus : Set (Circle × Circle)) ⊆ (puncturedTorus : Set (Circle × Circle)) := by
  intro q hq
  exact (torusRadiusSq_pos_iff q).mp (lt_trans (by norm_num) hq)

/-- The common basepoint `(1, 1)` lies in `cutTorus` with squared radius `4`. -/
theorem torusBase_mem_cutTorus : torusBase.val ∈ (cutTorus : Set (Circle × Circle)) := by
  change (1 / 2 : ℝ) < torusRadiusSq (1, 1)
  norm_num [torusRadiusSq]

/-- The common basepoint `(1, 1)` lies strictly outside the puncture disk `torusRadiusSq < 2`. -/
theorem torusBase_not_mem_punctureDisk :
    torusBase.val ∉ (punctureDisk : Set (Circle × Circle)) := by
  change ¬ torusRadiusSq (1, 1) < 2
  norm_num [torusRadiusSq]

/-- The puncture `(-1, -1)` is the center of `punctureDisk`. -/
theorem puncture_mem_punctureDisk :
    ((-1 : Circle), (-1 : Circle)) ∈ (punctureDisk : Set (Circle × Circle)) := by
  change torusRadiusSq (-1, -1) < 2
  norm_num [torusRadiusSq]

/-- Every point on the horizontal cutting circle has squared radius at least `2`. -/
theorem horizontalLoop_torusRadiusSq_ge (t : I) :
    2 ≤ torusRadiusSq (horizontalLoop t).val := by
  rw [horizontalLoop_val]
  exact torusRadiusSq_ge_two_of_snd_one _

/-- Every point on the vertical cutting circle has squared radius at least `2`. -/
theorem verticalLoop_torusRadiusSq_ge (t : I) :
    2 ≤ torusRadiusSq (verticalLoop t).val := by
  rw [verticalLoop_val]
  exact torusRadiusSq_ge_two_of_fst_one _

/-- The horizontal cutting circle lies inside `cutTorus` and avoids `punctureDisk`. -/
theorem horizontalLoop_mem_cutTorus_and_not_punctureDisk (t : I) :
    (horizontalLoop t).val ∈ (cutTorus : Set (Circle × Circle)) ∧
      (horizontalLoop t).val ∉ (punctureDisk : Set (Circle × Circle)) := by
  have h := horizontalLoop_torusRadiusSq_ge t
  exact ⟨lt_of_lt_of_le (by norm_num) h, not_lt_of_ge h⟩

/-- The vertical cutting circle lies inside `cutTorus` and avoids `punctureDisk`. -/
theorem verticalLoop_mem_cutTorus_and_not_punctureDisk (t : I) :
    (verticalLoop t).val ∈ (cutTorus : Set (Circle × Circle)) ∧
      (verticalLoop t).val ∉ (punctureDisk : Set (Circle × Circle)) := by
  have h := verticalLoop_torusRadiusSq_ge t
  exact ⟨lt_of_lt_of_le (by norm_num) h, not_lt_of_ge h⟩

/-- Every point of the compact rounded core satisfies `1/2 ≤ torusRadiusSq q.1` and
`q.2² ≤ 7/2`, hence `|q.2| ≤ √(7/2)` and `q.1 ≠ (-1, -1)`. -/
theorem roundedCore_bounds {q : Ambient} (hq : q ∈ roundedCore) :
    1 / 2 ≤ torusRadiusSq q.1 ∧ q.2 ^ 2 ≤ 7 / 2 ∧ |q.2| ≤ Real.sqrt (7 / 2) ∧
      q.1 ∈ (puncturedTorus : Set (Circle × Circle)) := by
  have he : q.2 ^ 2 + 1 / 2 ≤ torusRadiusSq q.1 := sub_nonpos.mp hq
  have hrad : 1 / 2 ≤ torusRadiusSq q.1 := by linarith [sq_nonneg q.2]
  have hsq : q.2 ^ 2 ≤ 7 / 2 := by linarith [torusRadiusSq_le_four q.1]
  have habs : |q.2| ≤ Real.sqrt (7 / 2) := by
    apply (sq_le_sq₀ (abs_nonneg q.2) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt (by norm_num)]
    exact hsq
  have hpunc : q.1 ∈ (puncturedTorus : Set (Circle × Circle)) :=
    (torusRadiusSq_pos_iff q.1).mp (lt_of_lt_of_le (by norm_num) hrad)
  exact ⟨hrad, hsq, habs, hpunc⟩

/-- On `RoundedBoundary`, the squared height equals `torusRadiusSq q.1 - 1/2`, bounded above by
`7/2`, with `1/2 ≤ torusRadiusSq q.1`. -/
theorem roundedBoundary_height_sq_and_bounds (p : RoundedBoundary) :
    p.val.val.2 ^ 2 = torusRadiusSq p.val.val.1 - 1 / 2 ∧
      1 / 2 ≤ torusRadiusSq p.val.val.1 ∧ |p.val.val.2| ≤ Real.sqrt (7 / 2) := by
  have hzero : coreEquation p.val.val = 0 :=
    (Set.ext_iff.mp roundedCore_boundary p.val).mp p.property
  have hsq : p.val.val.2 ^ 2 = torusRadiusSq p.val.val.1 - 1 / 2 := by
    unfold coreEquation at hzero
    linarith
  have hb := roundedCore_bounds p.val.property
  exact ⟨hsq, hb.1, hb.2.2.1⟩

/-- The boundary and interior of the rounded core are disjoint and partition `roundedCore`. -/
theorem roundedCore_boundary_interior_partition :
    Disjoint ((𝓡∂ (2 + 1)).boundary roundedCore) ((𝓡∂ (2 + 1)).interior roundedCore) ∧
      ((𝓡∂ (2 + 1)).boundary roundedCore ∪ (𝓡∂ (2 + 1)).interior roundedCore) = univ := by
  rw [roundedCore_boundary, roundedCore_interior]
  constructor
  · refine disjoint_left.mpr fun q hbd hint ↦ ?_
    change coreEquation q.val = 0 at hbd
    change coreEquation q.val < 0 at hint
    linarith
  · ext q
    simp only [mem_union, mem_univ, iff_true]
    exact eq_or_lt_of_le q.property

/-- The rounded boundary is compact (closed subset of the compact core). -/
theorem isCompact_roundedBoundary : IsCompact ((𝓡∂ (2 + 1)).boundary roundedCore) := by
  rw [roundedCore_boundary]
  exact (isClosed_eq (coreEquation_contMDiff.continuous.comp continuous_subtypeVal)
    continuous_const).isCompact

/-- Compactness of `RoundedBoundary` as a `CompactSpace` theorem. -/
theorem roundedBoundary_compactSpace : CompactSpace RoundedBoundary :=
  isCompact_iff_compactSpace.mp isCompact_roundedBoundary

/-- The height-zero external locus in `RoundedBoundary` is compact and path-connected. -/
theorem roundedExternal_compact_and_pathConnected :
    CompactSpace {p : RoundedBoundary // p.val.val.2 = 0} ∧
      PathConnectedSpace {p : RoundedBoundary // p.val.val.2 = 0} :=
  ⟨roundedExternalHomeomorph.symm.compactSpace,
    roundedExternalHomeomorph.symm.pathConnectedSpace⟩

/-- The open puncture disk is path-connected via the half-angle ball homeomorphism. -/
theorem punctureDisk_pathConnected : PathConnectedSpace punctureDisk :=
  have : PathConnectedSpace (Metric.ball (0 : ℂ) (Real.sqrt 2)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_ball (0 : ℂ) (Real.sqrt 2)).isPathConnected
        ⟨0, Metric.mem_ball_self (Real.sqrt_pos.mpr (by norm_num))⟩)
  punctureDiskHomeomorph.symm.pathConnectedSpace

/-- The product interior `Interior = puncturedTorus × ℝ` is path-connected. -/
theorem interior_pathConnected : PathConnectedSpace Interior :=
  inferInstance

/-! ### Smooth Diffeomorphic Involutions of `RoundedBoundary` -/

/-- Vertical reflection `(q, t) ↦ (q, -t)` as a smooth self-diffeomorphism of `RoundedBoundary`. -/
def boundaryVerticalFlip : RoundedBoundary ≃ₘ⟮𝓡 2, 𝓡 2⟯ RoundedBoundary where
  toFun p :=
    have hEq : coreEquation (p.val.val.1, -p.val.val.2) = 0 := by
      have hp := (Set.ext_iff.mp roundedCore_boundary p.val).mp p.property
      change (-p.val.val.2) ^ 2 + 1 / 2 - torusRadiusSq p.val.val.1 = 0
      rw [neg_sq]
      exact hp
    ⟨⟨(p.val.val.1, -p.val.val.2), hEq.le⟩,
      (Set.ext_iff.mp roundedCore_boundary _).mpr hEq⟩
  invFun p :=
    have hEq : coreEquation (p.val.val.1, -p.val.val.2) = 0 := by
      have hp := (Set.ext_iff.mp roundedCore_boundary p.val).mp p.property
      change (-p.val.val.2) ^ 2 + 1 / 2 - torusRadiusSq p.val.val.1 = 0
      rw [neg_sq]
      exact hp
    ⟨⟨(p.val.val.1, -p.val.val.2), hEq.le⟩,
      (Set.ext_iff.mp roundedCore_boundary _).mpr hEq⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl (neg_neg _)))
  right_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl (neg_neg _)))
  contMDiff_toFun := by
    apply (roundedBoundary_contMDiff_iff_ambient _).mpr
    have hid := (roundedBoundary_contMDiff_iff_ambient (id : RoundedBoundary → RoundedBoundary)).mp
      contMDiff_id
    exact (contMDiff_fst.comp hid).prodMk (contMDiff_snd.comp hid).neg
  contMDiff_invFun := by
    apply (roundedBoundary_contMDiff_iff_ambient _).mpr
    have hid := (roundedBoundary_contMDiff_iff_ambient (id : RoundedBoundary → RoundedBoundary)).mp
      contMDiff_id
    exact (contMDiff_fst.comp hid).prodMk (contMDiff_snd.comp hid).neg

@[simp] theorem boundaryVerticalFlip_val (p : RoundedBoundary) :
    (boundaryVerticalFlip p).val.val = (p.val.val.1, -p.val.val.2) := by rfl

@[simp] theorem boundaryVerticalFlip_invol (p : RoundedBoundary) :
    boundaryVerticalFlip (boundaryVerticalFlip p) = p :=
  boundaryVerticalFlip.left_inv p

/-- `boundaryVerticalFlip` swaps `signedSheet sign` with `signedSheet (-sign)`. -/
theorem boundaryVerticalFlip_mem_signedSheet (sign : ℝ) (p : RoundedBoundary) :
    boundaryVerticalFlip p ∈ signedSheet (-sign) ↔ p ∈ signedSheet sign := by
  change 0 < (-sign) * (-p.val.val.2) ↔ 0 < sign * p.val.val.2
  rw [neg_mul_neg]

/-- `boundaryVerticalFlip` fixes the height-zero external locus pointwise. -/
theorem boundaryVerticalFlip_eq_self_iff (p : RoundedBoundary) :
    boundaryVerticalFlip p = p ↔ p.val.val.2 = 0 := by
  constructor
  · intro h
    have h2 := congrArg (fun q : RoundedBoundary ↦ q.val.val.2) h
    change -p.val.val.2 = p.val.val.2 at h2
    linarith
  · intro h0
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change -p.val.val.2 = p.val.val.2
    rw [h0, neg_zero]

/-- Torus-factor swap `((u, v), t) ↦ ((v, u), t)` as a smooth involution of `RoundedBoundary`. -/
def boundaryTorusSwap : RoundedBoundary ≃ₘ⟮𝓡 2, 𝓡 2⟯ RoundedBoundary where
  toFun p :=
    have hEq : coreEquation (p.val.val.1.swap, p.val.val.2) = 0 := by
      have hp := (Set.ext_iff.mp roundedCore_boundary p.val).mp p.property
      change p.val.val.2 ^ 2 + 1 / 2 - torusRadiusSq p.val.val.1.swap = 0
      rw [torusRadiusSq_swap]
      exact hp
    ⟨⟨(p.val.val.1.swap, p.val.val.2), hEq.le⟩,
      (Set.ext_iff.mp roundedCore_boundary _).mpr hEq⟩
  invFun p :=
    have hEq : coreEquation (p.val.val.1.swap, p.val.val.2) = 0 := by
      have hp := (Set.ext_iff.mp roundedCore_boundary p.val).mp p.property
      change p.val.val.2 ^ 2 + 1 / 2 - torusRadiusSq p.val.val.1.swap = 0
      rw [torusRadiusSq_swap]
      exact hp
    ⟨⟨(p.val.val.1.swap, p.val.val.2), hEq.le⟩,
      (Set.ext_iff.mp roundedCore_boundary _).mpr hEq⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext (Prod.swap_swap _) rfl))
  right_inv p := Subtype.ext (Subtype.ext (Prod.ext (Prod.swap_swap _) rfl))
  contMDiff_toFun := by
    apply (roundedBoundary_contMDiff_iff_ambient _).mpr
    have hid := (roundedBoundary_contMDiff_iff_ambient (id : RoundedBoundary → RoundedBoundary)).mp
      contMDiff_id
    have htor := contMDiff_fst.comp hid
    exact ((contMDiff_snd.comp htor).prodMk (contMDiff_fst.comp htor)).prodMk
      (contMDiff_snd.comp hid)
  contMDiff_invFun := by
    apply (roundedBoundary_contMDiff_iff_ambient _).mpr
    have hid := (roundedBoundary_contMDiff_iff_ambient (id : RoundedBoundary → RoundedBoundary)).mp
      contMDiff_id
    have htor := contMDiff_fst.comp hid
    exact ((contMDiff_snd.comp htor).prodMk (contMDiff_fst.comp htor)).prodMk
      (contMDiff_snd.comp hid)

@[simp] theorem boundaryTorusSwap_val (p : RoundedBoundary) :
    (boundaryTorusSwap p).val.val = (p.val.val.1.swap, p.val.val.2) := by rfl

@[simp] theorem boundaryTorusSwap_invol (p : RoundedBoundary) :
    boundaryTorusSwap (boundaryTorusSwap p) = p :=
  boundaryTorusSwap.left_inv p

/-- Simultaneous vertical flip and torus-factor swap on `RoundedBoundary`. This involution
exchanges the positive and negative sheets while swapping the horizontal and vertical circles. -/
def boundaryDiagonalInvol : RoundedBoundary ≃ₘ⟮𝓡 2, 𝓡 2⟯ RoundedBoundary :=
  boundaryVerticalFlip.trans boundaryTorusSwap

@[simp] theorem boundaryDiagonalInvol_val (p : RoundedBoundary) :
    (boundaryDiagonalInvol p).val.val = (p.val.val.1.swap, -p.val.val.2) := by rfl

@[simp] theorem boundaryDiagonalInvol_invol (p : RoundedBoundary) :
    boundaryDiagonalInvol (boundaryDiagonalInvol p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (Prod.swap_swap _) (neg_neg _)

/-! ### Smooth Radial Opening Quantitative Analysis (`ProductBarSmoothRadius`) -/

/-- The smooth radial collapse function is positive precisely above the inner radius `a`. -/
theorem collapseRadius_pos_iff {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < collapseRadius a b r ↔ a < r := by
  have h := (collapseRadius_strictMono ha hab).lt_iff_lt (a := a) (b := r)
  rwa [collapseRadius_at_inner hab] at h

/-- The smooth radial collapse function vanishes precisely at the inner radius `a`. -/
theorem collapseRadius_eq_zero_iff {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    collapseRadius a b r = 0 ↔ r = a := by
  have h := (collapseRadius_strictMono ha hab).injective.eq_iff (a := r) (b := a)
  rwa [collapseRadius_at_inner hab] at h

/-- The smooth radial collapse function is nonnegative precisely on `[a, ∞)`. -/
theorem collapseRadius_nonneg_iff {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 ≤ collapseRadius a b r ↔ a ≤ r := by
  have h := (collapseRadius_strictMono ha hab).le_iff_le (a := a) (b := r)
  rwa [collapseRadius_at_inner hab] at h

/-- Values strictly below the outer radius `b` stay strictly below `b` under `collapseRadius`. -/
theorem collapseRadius_lt_outer_iff {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    collapseRadius a b r < b ↔ r < b := by
  have h := (collapseRadius_strictMono ha hab).lt_iff_lt (a := r) (b := b)
  rwa [collapseRadius_at_outer hab le_rfl] at h

/-- The inverse of `collapseRadiusDiffeomorph` sends `0` back to the inner radius `a`. -/
theorem collapseRadiusDiffeomorph_symm_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (collapseRadiusDiffeomorph ha hab).symm 0 = a := by
  apply (collapseRadiusDiffeomorph ha hab).injective
  change (collapseRadiusDiffeomorph ha hab) ((collapseRadiusDiffeomorph ha hab).symm 0) =
    (collapseRadiusDiffeomorph ha hab) a
  rw [Diffeomorph.apply_symm_apply, collapseRadiusDiffeomorph_apply, collapseRadius_at_inner hab]

/-- The inverse of `collapseRadiusDiffeomorph` fixes every radius `r ≥ b`. -/
theorem collapseRadiusDiffeomorph_symm_outer {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b) (hr : b ≤ r) :
    (collapseRadiusDiffeomorph ha hab).symm r = r := by
  apply (collapseRadiusDiffeomorph ha hab).injective
  change (collapseRadiusDiffeomorph ha hab) ((collapseRadiusDiffeomorph ha hab).symm r) =
    (collapseRadiusDiffeomorph ha hab) r
  rw [Diffeomorph.apply_symm_apply, collapseRadiusDiffeomorph_apply,
    collapseRadius_at_outer hab hr]

/-- Order isomorphism induced by `collapseRadiusDiffeomorph`. -/
def collapseRadiusOrderIso {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ℝ ≃o ℝ where
  toEquiv := (collapseRadiusDiffeomorph ha hab).toEquiv
  map_rel_iff' := by
    intro r s
    simpa only [Diffeomorph.coe_toEquiv, collapseRadiusDiffeomorph_apply] using
      (collapseRadius_strictMono ha hab).le_iff_le

/-- The inverse radial opening diffeomorphism is strictly increasing. -/
theorem collapseRadiusDiffeomorph_symm_strictMono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    StrictMono (collapseRadiusDiffeomorph ha hab).symm :=
  (collapseRadiusOrderIso ha hab).symm.strictMono

/-- Any positive radius is sent strictly above `a` by `(collapseRadiusDiffeomorph ha hab).symm`. -/
theorem collapseRadiusDiffeomorph_symm_gt_inner {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hr : 0 < r) : a < (collapseRadiusDiffeomorph ha hab).symm r := by
  have h := collapseRadiusDiffeomorph_symm_strictMono ha hab hr
  rwa [collapseRadiusDiffeomorph_symm_zero ha hab] at h

/-- `collapseRadius a b` maps `(a, c)` bijectively onto `(0, c)` for any `c ≥ b`. -/
theorem collapseRadius_image_Ioo {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) :
    collapseRadius a b '' Ioo a c = Ioo 0 c := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxa, hxc⟩, rfl⟩
    refine ⟨(collapseRadius_pos_iff ha hab).mpr hxa, ?_⟩
    have hlt := collapseRadius_strictMono ha hab hxc
    rwa [collapseRadius_at_outer hab hbc] at hlt
  · rintro ⟨hy0, hyc⟩
    refine ⟨(collapseRadiusDiffeomorph ha hab).symm y, ⟨?_, ?_⟩, ?_⟩
    · exact collapseRadiusDiffeomorph_symm_gt_inner ha hab hy0
    · have hlt := collapseRadiusDiffeomorph_symm_strictMono ha hab hyc
      rwa [collapseRadiusDiffeomorph_symm_outer ha hab hbc] at hlt
    · rw [← collapseRadiusDiffeomorph_apply ha hab, Diffeomorph.apply_symm_apply]

/-- Ordering of the canonical cut parameters `0 < √(1/2) < 1 < √2`. -/
theorem cutRadius_param_bounds :
    0 < Real.sqrt (1 / 2) ∧ Real.sqrt (1 / 2) < 1 ∧ (1 : ℝ) < Real.sqrt 2 := by
  have h0 : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have h1 : Real.sqrt (1 / 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact ⟨h0, h1, h2⟩

/-- At the product-bar cut parameters `a = √(1/2)`, `b = 1`, `collapseRadius` maps the cut
annulus `(√(1/2), √2)` onto `(0, √2)` while fixing `[1, ∞)` pointwise. -/
theorem collapseRadius_cut_spec :
    collapseRadius (Real.sqrt (1 / 2)) 1 '' Ioo (Real.sqrt (1 / 2)) (Real.sqrt 2) =
        Ioo 0 (Real.sqrt 2) ∧
      ∀ r : ℝ, 1 ≤ r → collapseRadius (Real.sqrt (1 / 2)) 1 r = r :=
  ⟨collapseRadius_image_Ioo cutRadius_param_bounds.1.le cutRadius_param_bounds.2.1
      cutRadius_param_bounds.2.2.le,
    fun _ hr ↦ collapseRadius_at_outer cutRadius_param_bounds.2.1 hr⟩

/-! ### Free-Group & Puncture-Commutator Analysis (`ProductBarTorus` + `ProductBarPuncture`) -/

/-- Lift a based loop on `puncturedTorus` into the height-zero slice of `Interior`. -/
def interiorSlicePath (p : Path torusBase torusBase) : Path interiorBase interiorBase :=
  p.prod (Path.refl (0 : ℝ))

/-- Lifting a loop into the height-zero slice preserves its free-group word. -/
theorem interiorGroupEquiv_slice (p : Path torusBase torusBase) :
    interiorGroupEquiv (pathClass (interiorSlicePath p)) = torusGroupEquiv (pathClass p) := by
  rw [interiorGroupEquiv_pathClass]
  exact congrArg (torusGroupEquiv ∘ pathClass) (Path.ext (by rfl))

/-- Direct isomorphism between the path groups of `puncturedTorus` and `Interior`. -/
def torusToInteriorGroupEquiv :
    PathGroup puncturedTorus torusBase ≃* PathGroup Interior interiorBase :=
  torusGroupEquiv.trans interiorGroupEquiv.symm

/-- `torusToInteriorGroupEquiv` sends every loop class on `puncturedTorus` to its height-zero
slice class in `Interior`. -/
theorem torusToInteriorGroupEquiv_pathClass (p : Path torusBase torusBase) :
    torusToInteriorGroupEquiv (pathClass p) = pathClass (interiorSlicePath p) := by
  apply interiorGroupEquiv.injective
  simp [torusToInteriorGroupEquiv, interiorGroupEquiv_slice]

/-- The commutator `[x₀, x₁]` in `FreeGroup (Fin 2)` is nontrivial (witnessed by its image in
`Equiv.Perm (Fin 3)` sending `0 ↦ (0 1)` and `1 ↦ (1 2)`). -/
theorem freeGroup_commutator_ne_one :
    ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ ≠ (1 : FreeGroup (Fin 2)) := by
  intro h
  let perm : Fin 2 → Equiv.Perm (Fin 3) := fun i ↦
    if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
  have hmap := congrArg (FreeGroup.lift perm) h
  simp only [map_commutatorElement, map_one] at hmap
  have h0 : FreeGroup.lift perm (FreeGroup.of (0 : Fin 2)) = Equiv.swap 0 1 := by simp [perm]
  have h1 : FreeGroup.lift perm (FreeGroup.of (1 : Fin 2)) = Equiv.swap 1 2 := by simp [perm]
  rw [h0, h1] at hmap
  have hev := congrArg (fun π : Equiv.Perm (Fin 3) ↦ π 0) hmap
  revert hev
  decide

/-- The two free generators of `FreeGroup (Fin 2)` are distinct and nontrivial. -/
theorem freeGroup_generators_nontrivial :
    FreeGroup.of (0 : Fin 2) ≠ 1 ∧ FreeGroup.of (1 : Fin 2) ≠ 1 ∧
      FreeGroup.of (0 : Fin 2) ≠ FreeGroup.of 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg (FreeGroup.lift (fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ))) h
    simp at this
  · intro h
    have := congrArg (FreeGroup.lift (fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ))) h
    simp at this
  · intro h
    have := congrArg (FreeGroup.lift (fun i : Fin 2 ↦
      Multiplicative.ofAdd (if i = 0 then (1 : ℤ) else 0))) h
    simp at this

/-- In `PathGroup puncturedTorus torusBase`, both `squareLoop` and `basedSmallSquareLoop` equal
the commutator of `horizontalLoop` and `verticalLoop`. -/
theorem pathClass_puncture_eq_commutator :
    pathClass squareLoop = ⁅pathClass horizontalLoop, pathClass verticalLoop⁆ ∧
      pathClass basedSmallSquareLoop = ⁅pathClass horizontalLoop, pathClass verticalLoop⁆ := by
  constructor
  · apply torusGroupEquiv.injective
    simp [torusGroupEquiv_squareLoop, map_commutatorElement]
  · rw [← pathClass_eq squareLoop_homotopic_basedSmallSquareLoop]
    apply torusGroupEquiv.injective
    simp [torusGroupEquiv_squareLoop, map_commutatorElement]

/-- Neither the square boundary nor the based small puncture meridian is nullhomotopic in
`puncturedTorus`. -/
theorem puncture_loops_not_nullhomotopic :
    ¬ squareLoop.Homotopic (Path.refl torusBase) ∧
      ¬ basedSmallSquareLoop.Homotopic (Path.refl torusBase) := by
  constructor
  · intro h
    have hc := congrArg torusGroupEquiv (pathClass_eq h)
    rw [torusGroupEquiv_squareLoop, pathClass_refl, map_one] at hc
    exact freeGroup_commutator_ne_one hc
  · intro h
    have hc := congrArg torusGroupEquiv (pathClass_eq h)
    rw [torusGroupEquiv_basedSmallSquareLoop, pathClass_refl, map_one] at hc
    exact freeGroup_commutator_ne_one hc

/-- The horizontal and vertical cutting circles do not commute in
`PathGroup puncturedTorus torusBase`. -/
theorem pathClass_horizontal_vertical_noncomm :
    pathClass horizontalLoop * pathClass verticalLoop ≠
      pathClass verticalLoop * pathClass horizontalLoop := by
  intro h
  have hcomm : ⁅pathClass horizontalLoop, pathClass verticalLoop⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr h
  have hc := congrArg torusGroupEquiv (pathClass_puncture_eq_commutator.1.trans hcomm)
  rw [torusGroupEquiv_squareLoop, map_one] at hc
  exact freeGroup_commutator_ne_one hc

/-- Under every homomorphism into a commutative group, the geometric puncture commutator loop
vanishes. -/
theorem hom_commGroup_puncture_eq_one {A : Type*} [CommGroup A]
    (φ : PathGroup puncturedTorus torusBase →* A) :
    φ (pathClass squareLoop) = 1 ∧ φ (pathClass basedSmallSquareLoop) = 1 := by
  rw [pathClass_puncture_eq_commutator.1, pathClass_puncture_eq_commutator.2]
  simp [commutatorElement_def]

/-- Reversing the puncture loop maps to the inverse commutator `⁅x₁, x₀⁆`. -/
theorem torusGroupEquiv_puncture_symm :
    torusGroupEquiv (pathClass squareLoop.symm) =
        ⁅FreeGroup.of (1 : Fin 2), FreeGroup.of (0 : Fin 2)⁆ ∧
      torusGroupEquiv (pathClass basedSmallSquareLoop.symm) =
        ⁅FreeGroup.of (1 : Fin 2), FreeGroup.of (0 : Fin 2)⁆ := by
  have hinv : (⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆)⁻¹ =
      ⁅FreeGroup.of (1 : Fin 2), FreeGroup.of (0 : Fin 2)⁆ := by
    simp [commutatorElement_def, mul_assoc]
  constructor
  · rw [pathClass_symm, map_inv, torusGroupEquiv_squareLoop, hinv]
  · rw [pathClass_symm, map_inv, torusGroupEquiv_basedSmallSquareLoop, hinv]

/-- In `Interior`, the height-zero slice lifts of the two cutting circles and the small puncture
meridian evaluate to `x₀`, `x₁`, and `⁅x₀, x₁⁆` under `interiorGroupEquiv`. -/
theorem interiorGroupEquiv_slice_generators_and_puncture :
    interiorGroupEquiv (pathClass (interiorSlicePath horizontalLoop)) = FreeGroup.of 0 ∧
      interiorGroupEquiv (pathClass (interiorSlicePath verticalLoop)) = FreeGroup.of 1 ∧
      interiorGroupEquiv (pathClass (interiorSlicePath basedSmallSquareLoop)) =
        ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ :=
  ⟨(interiorGroupEquiv_slice horizontalLoop).trans torusGroupEquiv_horizontal,
    (interiorGroupEquiv_slice verticalLoop).trans torusGroupEquiv_vertical,
    (interiorGroupEquiv_slice basedSmallSquareLoop).trans torusGroupEquiv_basedSmallSquareLoop⟩

/-! ### Section 1 Bundled Package -/

/-- Unified package for Section 1 (`ProductBarTorus`, `ProductBarCore`, `ProductBarPuncture`,
`ProductBarSmoothRadius`): punctured torus free-group presentation, compact rounded core with
smooth boundary collar and involutions, half-angle puncture disk chart, geometric puncture
commutator, and smooth radial opening diffeomorphism. -/
structure ProductBarCoreRadiusPackage where
  /-- Compactness of the rounded core `roundedCore`. -/
  coreCompact : IsCompact roundedCore
  /-- Smoothness and regularity of `coreEquation` at level `0`. -/
  coreRegular : ContMDiff ambientModel 𝓘(ℝ, ℝ) ∞ coreEquation ∧
    TauCeti.IsRegularValue ambientModel 𝓘(ℝ, ℝ) coreEquation 0
  /-- Boundary/interior partition of `roundedCore`. -/
  boundaryPartition :
    Disjoint ((𝓡∂ (2 + 1)).boundary roundedCore) ((𝓡∂ (2 + 1)).interior roundedCore) ∧
      ((𝓡∂ (2 + 1)).boundary roundedCore ∪ (𝓡∂ (2 + 1)).interior roundedCore) = univ
  /-- Half-angle diffeomorphism from `punctureDisk` to the open ball of radius `√2`. -/
  punctureChart : punctureDisk ≃ₘ⟮(𝓡 1).prod (𝓡 1), 𝓘(ℝ, ℂ)⟯ roundDiskOpen
  /-- Smooth vertical-reflection involution of `RoundedBoundary`. -/
  verticalFlip : RoundedBoundary ≃ₘ⟮𝓡 2, 𝓡 2⟯ RoundedBoundary
  /-- Smooth diagonal involution swapping sheets and torus coordinates. -/
  diagonalInvol : RoundedBoundary ≃ₘ⟮𝓡 2, 𝓡 2⟯ RoundedBoundary
  /-- Smooth radial opening diffeomorphism at the canonical cut parameters `√(1/2) < 1`. -/
  cutRadialDiffeomorph : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ
  /-- Radial opening interval specification `(√(1/2), √2) ↦ (0, √2)` fixing `[1, ∞)`. -/
  cutRadialSpec :
    collapseRadius (Real.sqrt (1 / 2)) 1 '' Ioo (Real.sqrt (1 / 2)) (Real.sqrt 2) =
        Ioo 0 (Real.sqrt 2) ∧
      ∀ r : ℝ, 1 ≤ r → collapseRadius (Real.sqrt (1 / 2)) 1 r = r
  /-- Free-group isomorphism on `puncturedTorus`. -/
  torusFreeGroup : PathGroup puncturedTorus torusBase ≃* FreeGroup (Fin 2)
  /-- Evaluation of cutting circles and puncture commutator under `torusFreeGroup`. -/
  torusGenerators :
    torusFreeGroup (pathClass horizontalLoop) = FreeGroup.of 0 ∧
      torusFreeGroup (pathClass verticalLoop) = FreeGroup.of 1 ∧
      torusFreeGroup (pathClass basedSmallSquareLoop) =
        ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆
  /-- Nontriviality of the puncture commutator word. -/
  punctureNontrivial : ¬ basedSmallSquareLoop.Homotopic (Path.refl torusBase)

/-- Canonical instance of `ProductBarCoreRadiusPackage` assembled from leaves 1–4. -/
def canonicalProductBarCoreRadiusPackage : ProductBarCoreRadiusPackage where
  coreCompact := isCompact_roundedCore
  coreRegular := ⟨coreEquation_contMDiff, coreEquation_regular⟩
  boundaryPartition := roundedCore_boundary_interior_partition
  punctureChart := punctureDiskDiffeomorph
  verticalFlip := boundaryVerticalFlip
  diagonalInvol := boundaryDiagonalInvol
  cutRadialDiffeomorph :=
    collapseRadiusDiffeomorph cutRadius_param_bounds.1.le cutRadius_param_bounds.2.1
  cutRadialSpec := collapseRadius_cut_spec
  torusFreeGroup := torusGroupEquiv
  torusGenerators :=
    ⟨torusGroupEquiv_horizontal, torusGroupEquiv_vertical, torusGroupEquiv_basedSmallSquareLoop⟩
  punctureNontrivial := puncture_loops_not_nullhomotopic.2

end CoreRadius

/-! ## Section 2: Product-Bar Cut, Self & External Based-Cuff Geometry Package -/

section CuffGeometry

/-! ### Smooth Cut-Torus Comparison & Sheet Diffeomorphisms (`ProductBarCut`) -/

/-- The open cut torus is path-connected via `cutTorusHomeomorph`. -/
theorem cutTorus_pathConnected : PathConnectedSpace cutTorus :=
  cutTorusHomeomorph.pathConnectedSpace

/-- The rounded interior is path-connected via `roundedProductHomeomorph`. -/
theorem roundedInterior_pathConnected : PathConnectedSpace roundedInterior :=
  roundedProductHomeomorph.symm.pathConnectedSpace

/-- Smooth diffeomorphism from the punctured square torus onto either open signed sheet of
`RoundedBoundary`, obtained by composing radial opening with the sheet lift. -/
def puncturedTorusDiffeomorphSignedSheet (sign : ℝ) (hSign : sign ^ 2 = 1) :
    puncturedTorus ≃ₘ⟮(𝓡 1).prod (𝓡 1), 𝓡 2⟯ signedSheet sign :=
  cutTorusDiffeomorph.trans (signedSheetDiffeomorph sign hSign).symm

/-- Smooth diffeomorphism between the positive and negative sheets of `RoundedBoundary`
preserving the underlying torus coordinates. -/
def signedSheetPosDiffeomorphNeg :
    signedSheet 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯ signedSheet (-1) :=
  (signedSheetDiffeomorph 1 (by norm_num)).trans
    (signedSheetDiffeomorph (-1) (by norm_num)).symm

/-- `signedSheetPosDiffeomorphNeg` agrees pointwise with `boundaryVerticalFlip`. -/
theorem signedSheetPosDiffeomorphNeg_eq_verticalFlip (p : signedSheet 1) :
    (signedSheetPosDiffeomorphNeg p).val = boundaryVerticalFlip p.val := by
  apply Subtype.ext
  apply Subtype.ext
  have hval := signedSheetDiffeomorph_symm_apply_val (-1) (by norm_num)
    (signedSheetDiffeomorph 1 (by norm_num) p)
  change ((signedSheetDiffeomorph (-1) (by norm_num)).symm
    (signedSheetDiffeomorph 1 (by norm_num) p)).val.val.val =
      (p.val.val.val.1, -p.val.val.val.2)
  rw [hval, signedSheetDiffeomorph_apply_val]
  refine Prod.ext rfl ?_
  have hsq := (roundedBoundary_height_sq_and_bounds p.val).1
  have hp : 0 < p.val.val.val.2 := by
    have h1 := p.property
    change 0 < (1 : ℝ) * p.val.val.val.2 at h1
    linarith
  rw [← hsq, Real.sqrt_sq hp.le]
  ring

/-- `cutTorusDiffeomorph` fixes the common basepoint `(1, 1)` and both cutting circles pointwise. -/
theorem cutTorusDiffeomorph_fixes_base_and_cuttingCircles :
    (cutTorusDiffeomorph torusBase).val = (1, 1) ∧
      (∀ t : I, (cutTorusDiffeomorph (horizontalLoop t)).val = (horizontalLoop t).val) ∧
      (∀ t : I, (cutTorusDiffeomorph (verticalLoop t)).val = (verticalLoop t).val) := by
  refine ⟨?_, ?_, ?_⟩
  · exact cutTorusDiffeomorph_val_of_gt (by norm_num [torusBase, torusRadiusSq])
  · intro t
    exact cutTorusDiffeomorph_val_of_gt
      (lt_of_lt_of_le (by norm_num) (horizontalLoop_torusRadiusSq_ge t))
  · intro t
    exact cutTorusDiffeomorph_val_of_gt
      (lt_of_lt_of_le (by norm_num) (verticalLoop_torusRadiusSq_ge t))

/-- Near the puncture disk, the inverse radial comparison `cutTorusDiffeomorph.symm` sends a
point at half-angle coordinate `z` to a point of strictly positive norm
`collapseRadius (√(1/2)) 1 ‖z‖`. -/
theorem cutTorusDiffeomorph_symm_in_disk_norm (q : cutTorus) (v : punctureDisk)
    (hv : v.val = q.val) :
    let z := (punctureDiskDiffeomorph v).val
    ∃ w : roundDiskOpen,
      ‖w.val‖ = collapseRadius (Real.sqrt (1 / 2)) 1 ‖z‖ ∧
        0 < ‖w.val‖ ∧
        (cutTorusDiffeomorph.symm q).val = (punctureDiskDiffeomorph.symm w).val := by
  intro z
  obtain ⟨w, hw, hsymm⟩ := cutTorusDiffeomorph_symm_in_disk q v hv
  have hnormsq : ‖z‖ ^ 2 = torusRadiusSq q.val := by
    rw [← hv]
    exact punctureDiskHomeomorph_norm_sq v
  have hrad_gt : Real.sqrt (1 / 2) < ‖z‖ := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg z)).mp
    rw [Real.sq_sqrt (by norm_num), hnormsq]
    exact q.property
  have hz_pos : 0 < ‖z‖ := lt_trans cutRadius_param_bounds.1 hrad_gt
  have hcr_pos : 0 < collapseRadius (Real.sqrt (1 / 2)) 1 ‖z‖ :=
    (collapseRadius_pos_iff cutRadius_param_bounds.1.le cutRadius_param_bounds.2.1).mpr hrad_gt
  have hwnorm : ‖w.val‖ = collapseRadius (Real.sqrt (1 / 2)) 1 ‖z‖ := by
    rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hcr_pos hz_pos),
      div_mul_cancel₀ _ hz_pos.ne']
  exact ⟨w, hwnorm, hwnorm ▸ hcr_pos, hsymm⟩

/-- Homotopy invariance of `roundedSliceLoop`. -/
theorem roundedSliceLoop_homotopic_congr {p q : Path torusBase torusBase} (h : p.Homotopic q) :
    (roundedSliceLoop p).Homotopic (roundedSliceLoop q) := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toFun := fun x ↦ roundedProductHomeomorph.symm (H x, (0 : ℝ))
    continuous_toFun := roundedProductHomeomorph.symm.continuous.comp
      (H.continuous.prodMk continuous_const)
    map_zero_left := fun t ↦ congrArg (fun u ↦ roundedProductHomeomorph.symm (u, 0))
      (H.map_zero_left t)
    map_one_left := fun t ↦ congrArg (fun u ↦ roundedProductHomeomorph.symm (u, 0))
      (H.map_one_left t)
    prop' := fun t x hx ↦
      congrArg (fun u ↦ roundedProductHomeomorph.symm (u, 0)) (H.prop' t x hx)
  }⟩

/-- Unified Boolean evaluation of `selfMiddleLoop b` in `FreeGroup (Fin 2)`. -/
theorem roundedGroupEquiv_selfMiddleLoop (b : Bool) :
    roundedGroupEquiv (pathClass (selfMiddleLoop b)) =
      FreeGroup.of (if b then (0 : Fin 2) else 1) := by
  cases b
  · exact roundedGroupEquiv_cuttingCircles.2
  · exact roundedGroupEquiv_cuttingCircles.1

/-- In `PathGroup roundedInterior roundedBase`, the slice lift of the geometric puncture meridian
equals the commutator of the two middle self loops. -/
theorem pathClass_roundedSlice_puncture_eq_commutator :
    pathClass (roundedSliceLoop basedSmallSquareLoop) =
      ⁅pathClass (selfMiddleLoop true), pathClass (selfMiddleLoop false)⁆ := by
  apply roundedGroupEquiv.injective
  rw [roundedGroupEquiv_puncture, map_commutatorElement,
    roundedGroupEquiv_selfMiddleLoop true, roundedGroupEquiv_selfMiddleLoop false]
  rfl

/-! ### External & Self Cuff Collars, Localization & Symmetry -/

/-- Every point in `externalStrip` has height strictly inside `(-1, 1)` and squared torus radius
in `[1/2, 3/2)`. -/
theorem externalStrip_bounds {p : RoundedBoundary}
    (hp : p ∈ (externalStrip : Set RoundedBoundary)) :
    |p.val.val.2| < 1 ∧ 1 / 2 ≤ torusRadiusSq p.val.val.1 ∧ torusRadiusSq p.val.val.1 < 3 / 2 := by
  have habs : |p.val.val.2| < 1 := abs_lt.mpr hp
  have hsq : p.val.val.2 ^ 2 < 1 := by
    have := (sq_lt_sq₀ (abs_nonneg p.val.val.2) zero_le_one).mpr habs
    simpa [sq_abs] using this
  have hbd := roundedBoundary_height_sq_and_bounds p
  exact ⟨habs, hbd.2.1, by linarith⟩

/-- Negating the normal collar parameter negates the ambient height of `externalCuffCollar`. -/
theorem externalCuffCollar_height_neg (u : Circle) (s : ℝ) :
    (externalCuffCollar (u, -s)).val.val.2 = -(externalCuffCollar (u, s)).val.val.2 := by
  rw [externalCuffCollar_height, externalCuffCollar_height, Real.arctan_neg, neg_div]

/-- The sign of the ambient height on `externalCuffCollar (u, s)` matches the sign of `s`. -/
theorem externalCuffCollar_height_sign (u : Circle) (s : ℝ) :
    (0 < (externalCuffCollar (u, s)).val.val.2 ↔ 0 < s) ∧
      ((externalCuffCollar (u, s)).val.val.2 < 0 ↔ s < 0) ∧
      ((externalCuffCollar (u, s)).val.val.2 = 0 ↔ s = 0) := by
  have hpi : 0 < Real.pi / 2 := by positivity
  rw [externalCuffCollar_height]
  have hpos : 0 < Real.arctan s / (Real.pi / 2) ↔ 0 < s := by
    rw [div_pos_iff_of_pos_right hpi]
    have h := Real.arctan_strictMono.lt_iff_lt (a := 0) (b := s)
    rwa [Real.arctan_zero] at h
  have hneg : Real.arctan s / (Real.pi / 2) < 0 ↔ s < 0 := by
    rw [div_neg_iff]
    have hlt := Real.arctan_strictMono.lt_iff_lt (a := s) (b := 0)
    rw [Real.arctan_zero] at hlt
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact (hpi.not_gt h2).elim
      · exact hlt.mp h1
    · intro hs
      exact Or.inr ⟨hlt.mpr hs, hpi⟩
  have hzero : Real.arctan s / (Real.pi / 2) = 0 ↔ s = 0 := by
    rw [div_eq_zero_iff, or_iff_left hpi.ne']
    have he := Real.arctan_strictMono.injective.eq_iff (a := s) (b := 0)
    rwa [Real.arctan_zero] at he
  exact ⟨hpos, hneg, hzero⟩

/-- Positive (resp. negative) normal parameter on `externalCuffCollar` lands in `signedSheet 1`
(resp. `signedSheet (-1)`). -/
theorem externalCuffCollar_mem_signedSheet (u : Circle) {s : ℝ} :
    (0 < s → externalCuffCollar (u, s) ∈ signedSheet 1) ∧
      (s < 0 → externalCuffCollar (u, s) ∈ signedSheet (-1)) := by
  constructor
  · intro hs
    change 0 < (1 : ℝ) * (externalCuffCollar (u, s)).val.val.2
    rw [one_mul]
    exact (externalCuffCollar_height_sign u s).1.mpr hs
  · intro hs
    change 0 < (-1 : ℝ) * (externalCuffCollar (u, s)).val.val.2
    rw [neg_one_mul, neg_pos]
    exact (externalCuffCollar_height_sign u s).2.1.mpr hs

/-- `boundaryVerticalFlip` acts on `externalCuffCollar` by negating the normal parameter. -/
theorem boundaryVerticalFlip_externalCuffCollar (u : Circle) (s : ℝ) :
    boundaryVerticalFlip (externalCuffCollar (u, s)) = externalCuffCollar (u, -s) := by
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact (externalCuffCollar_torus_neg u s).symm
  · exact (externalCuffCollar_height_neg u s).symm

/-- `boundaryVerticalFlip` fixes the height-zero external cuff pointwise. -/
theorem boundaryVerticalFlip_externalCuff (u : Circle) :
    boundaryVerticalFlip (externalCuff u) = externalCuff u := by
  rw [← externalCuffCollar_zero, boundaryVerticalFlip_externalCuffCollar, neg_zero]

/-- `externalCuffCollar` is globally injective on `Circle × ℝ`. -/
theorem externalCuffCollar_injective : Function.Injective externalCuffCollar := by
  intro p q hpq
  exact externalCuffCollar.injOn (by simp) (by simp) hpq

/-- `selfCuffCollar b` is globally injective on `Circle × ℝ`. -/
theorem selfCuffCollar_injective (b : Bool) : Function.Injective (selfCuffCollar b) := by
  intro p q hpq
  exact (selfCuffCollar b).injOn (by simp) (by simp) hpq

/-- Every point in `selfStrip b` lies in `signedSheet (sheetSign b)` and satisfies
`1 < |p.val.val.2|` and `3/2 < torusRadiusSq p.val.val.1`. -/
theorem selfStrip_localization (b : Bool) {p : RoundedBoundary}
    (hp : p ∈ (selfStrip b : Set RoundedBoundary)) :
    p ∈ signedSheet (sheetSign b) ∧ 1 < |p.val.val.2| ∧ 3 / 2 < torusRadiusSq p.val.val.1 := by
  have hmem : p ∈ (selfCuffCollar b).target := (selfCuffCollar_target b).symm ▸ hp
  set z := (selfCuffCollar b).symm p
  have hz : selfCuffCollar b z = p := (selfCuffCollar b).right_inv hmem
  have hrad : 3 / 2 < torusRadiusSq p.val.val.1 := by
    rw [← hz]
    exact selfCuffCollar_radius_gt b z.1 z.2
  have hsq : 1 < p.val.val.2 ^ 2 := by
    linarith [(roundedBoundary_height_sq_and_bounds p).1]
  have habs : 1 < |p.val.val.2| := by
    apply (sq_lt_sq₀ zero_le_one (abs_nonneg _)).mp
    simpa [sq_abs] using hsq
  exact ⟨hp.1, habs, hrad⟩

/-- Every point of `selfCuff b` lies in `signedSheet (sheetSign b)` with squared torus radius at
least `2` and height magnitude at least `√(3/2)`. -/
theorem selfCuff_localization (b : Bool) (u : Circle) :
    selfCuff b u ∈ signedSheet (sheetSign b) ∧
      2 ≤ torusRadiusSq (selfCuff b u).val.val.1 ∧
      Real.sqrt (3 / 2) ≤ |(selfCuff b u).val.val.2| := by
  have hsh : selfCuff b u ∈ signedSheet (sheetSign b) :=
    ((mem_range_selfCuff b (selfCuff b u)).mp ⟨u, rfl⟩).1
  have hrad : 2 ≤ torusRadiusSq (selfCuff b u).val.val.1 := by
    cases b
    · rw [selfCuff_vertical_torus]
      exact torusRadiusSq_ge_two_of_fst_one u
    · rw [selfCuff_horizontal_torus]
      exact torusRadiusSq_ge_two_of_snd_one u
  have hsq : 3 / 2 ≤ (selfCuff b u).val.val.2 ^ 2 := by
    linarith [(roundedBoundary_height_sq_and_bounds (selfCuff b u)).1]
  have habs : Real.sqrt (3 / 2) ≤ |(selfCuff b u).val.val.2| := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num), sq_abs]
    exact hsq
  exact ⟨hsh, hrad, habs⟩

/-- At `u = 1`, both self cuffs project to `(1, 1)` on the torus, at opposite heights `±√(7/2)`. -/
theorem selfCuff_at_one_coords (b : Bool) :
    (selfCuff b 1).val.val.1 = (1, 1) ∧
      (selfCuff b 1).val.val.2 = sheetSign b * Real.sqrt (7 / 2) := by
  have htor : (selfCuff b 1).val.val.1 = (1, 1) := by
    cases b
    · exact selfCuff_vertical_torus 1
    · exact selfCuff_horizontal_torus 1
  have hsq := (roundedBoundary_height_sq_and_bounds (selfCuff b 1)).1
  rw [htor] at hsq
  have h72 : (selfCuff b 1).val.val.2 ^ 2 = 7 / 2 := by
    norm_num [torusRadiusSq] at hsq
    linarith
  have hsh := (selfCuff_localization b 1).1
  refine ⟨htor, ?_⟩
  cases b
  · change 0 < (-1 : ℝ) * (selfCuff false 1).val.val.2 at hsh
    change (selfCuff false 1).val.val.2 = (-1 : ℝ) * Real.sqrt (7 / 2)
    have hneg : (selfCuff false 1).val.val.2 < 0 := by linarith
    have habs : |(selfCuff false 1).val.val.2| = Real.sqrt (7 / 2) := by
      rw [← Real.sqrt_sq_eq_abs, h72]
    rw [abs_of_neg hneg] at habs
    linarith
  · change 0 < (1 : ℝ) * (selfCuff true 1).val.val.2 at hsh
    change (selfCuff true 1).val.val.2 = (1 : ℝ) * Real.sqrt (7 / 2)
    have hpos : 0 < (selfCuff true 1).val.val.2 := by linarith
    have habs : |(selfCuff true 1).val.val.2| = Real.sqrt (7 / 2) := by
      rw [← Real.sqrt_sq_eq_abs, h72]
    rw [abs_of_pos hpos] at habs
    linarith

/-- The smooth diagonal involution `boundaryDiagonalInvol` carries the horizontal self cuff
directly onto the vertical self cuff (and vice versa), preserving the circle parametrization `u`. -/
theorem boundaryDiagonalInvol_selfCuff (b : Bool) (u : Circle) :
    boundaryDiagonalInvol (selfCuff b u) = selfCuff (!b) u := by
  have htor : (boundaryDiagonalInvol (selfCuff b u)).val.val.1 = (selfCuff (!b) u).val.val.1 := by
    rw [boundaryDiagonalInvol_val]
    cases b
    · simp only [Bool.not_false, selfCuff_vertical_torus, selfCuff_horizontal_torus]; rfl
    · simp only [Bool.not_true, selfCuff_horizontal_torus, selfCuff_vertical_torus]; rfl
  have hsq1 := (roundedBoundary_height_sq_and_bounds (boundaryDiagonalInvol (selfCuff b u))).1
  have hsq2 := (roundedBoundary_height_sq_and_bounds (selfCuff (!b) u)).1
  rw [htor] at hsq1
  have hsame : (boundaryDiagonalInvol (selfCuff b u)).val.val.2 ^ 2 =
      (selfCuff (!b) u).val.val.2 ^ 2 := hsq1.trans hsq2.symm
  have hsh1 : boundaryDiagonalInvol (selfCuff b u) ∈ signedSheet (sheetSign (!b)) := by
    have hs := (selfCuff_localization b u).1
    cases b
    · change 0 < (1 : ℝ) * (-(selfCuff false u).val.val.2)
      change 0 < (-1 : ℝ) * (selfCuff false u).val.val.2 at hs
      linarith
    · change 0 < (-1 : ℝ) * (-(selfCuff true u).val.val.2)
      change 0 < (1 : ℝ) * (selfCuff true u).val.val.2 at hs
      linarith
  have hsh2 := (selfCuff_localization (!b) u).1
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext htor ?_
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsame with h | h
  · exact h
  · exfalso
    cases b
    · change 0 < (1 : ℝ) * _ at hsh1 hsh2
      linarith
    · change 0 < (-1 : ℝ) * _ at hsh1 hsh2
      linarith

/-- Exact trichotomy partitioning `RoundedBoundary` into `signedSheet 1`, `signedSheet (-1)`, and
`range externalCuff`. -/
theorem roundedBoundary_trichotomy (p : RoundedBoundary) :
    p ∈ (signedSheet 1 : Set RoundedBoundary) ∨
      p ∈ (signedSheet (-1) : Set RoundedBoundary) ∨
      p ∈ range externalCuff := by
  by_cases h : p ∈ range externalCuff
  · exact Or.inr (Or.inr h)
  · have hc : p ∈ (range externalCuff)ᶜ := h
    rw [externalCuff_complement] at hc
    rcases hc with hp | hn
    · exact Or.inl hp
    · exact Or.inr (Or.inl hn)

/-- The three cuff strips (`selfStrip true`, `selfStrip false`, `externalStrip`), indexed by
`Fin 3`, are pairwise disjoint open neighborhoods in `RoundedBoundary`. -/
def threeCuffStrips : Fin 3 → Opens RoundedBoundary
  | ⟨0, _⟩ => selfStrip true
  | ⟨1, _⟩ => selfStrip false
  | ⟨2, _⟩ => externalStrip

theorem threeCuffStrips_pairwise_disjoint :
    Pairwise (fun i j : Fin 3 ↦
      Disjoint (threeCuffStrips i : Set RoundedBoundary) (threeCuffStrips j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact selfStrips_disjoint
  · exact selfStrip_disjoint_externalStrip true
  · exact selfStrips_disjoint.symm
  · exact (hij rfl).elim
  · exact selfStrip_disjoint_externalStrip false
  · exact (selfStrip_disjoint_externalStrip true).symm
  · exact (selfStrip_disjoint_externalStrip false).symm
  · exact (hij rfl).elim

/-- The three marked cuffs (`selfCuff true`, `selfCuff false`, `externalCuff`), indexed by
`Fin 3`. -/
def threeCuffs : Fin 3 → C(Circle, RoundedBoundary)
  | ⟨0, _⟩ => selfCuff true
  | ⟨1, _⟩ => selfCuff false
  | ⟨2, _⟩ => externalCuff

/-- Each of the three marked cuffs lies inside its corresponding open collar strip. -/
theorem range_threeCuffs_subset_strip (i : Fin 3) :
    range (threeCuffs i) ⊆ (threeCuffStrips i : Set RoundedBoundary) := by
  fin_cases i
  · rintro _ ⟨u, rfl⟩
    change selfCuff true u ∈ (selfStrip true : Set RoundedBoundary)
    rw [← selfCuffCollar_zero true u]
    exact (selfCuffCollar_target true) ▸ (selfCuffCollar true).map_source (by simp)
  · rintro _ ⟨u, rfl⟩
    change selfCuff false u ∈ (selfStrip false : Set RoundedBoundary)
    rw [← selfCuffCollar_zero false u]
    exact (selfCuffCollar_target false) ▸ (selfCuffCollar false).map_source (by simp)
  · rintro _ ⟨u, rfl⟩
    change externalCuff u ∈ (externalStrip : Set RoundedBoundary)
    rw [← externalCuffCollar_zero u]
    exact externalCuffCollar_target ▸ externalCuffCollar.map_source (by simp)

/-- All three marked cuffs are smooth embeddings with pairwise disjoint ranges. -/
theorem threeCuffs_smooth_embedded_disjoint :
    (∀ i : Fin 3, IsEmbedding (threeCuffs i)) ∧
      (∀ i : Fin 3, ContMDiff (𝓡 1) (𝓡 2) ∞ (threeCuffs i)) ∧
      Pairwise (fun i j : Fin 3 ↦ Disjoint (range (threeCuffs i)) (range (threeCuffs j))) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact selfCuff_isEmbedding true
    · exact selfCuff_isEmbedding false
    · exact externalCuff_isEmbedding
  · fin_cases i
    · exact selfCuff_contMDiff true
    · exact selfCuff_contMDiff false
    · exact externalCuff_contMDiff
  · exact (threeCuffStrips_pairwise_disjoint hij).mono
      (range_threeCuffs_subset_strip i) (range_threeCuffs_subset_strip j)

/-- Both `selfCuffMiddle` curves agree pointwise with `selfMiddleLoop` along `Circle.expLoop`. -/
theorem selfCuffMiddle_expLoop_eq_selfMiddleLoop (b : Bool) (t : I) :
    selfCuffMiddle b (Circle.expLoop t) = selfMiddleLoop b t := by
  cases b
  · exact selfCuffMiddle_vertical t
  · exact selfCuffMiddle_horizontal t

/-! ### Common Half-Depth Collar Embedding, Orientations & Three-Cuff Based Free Presentation -/

private theorem pushToDepth_mem (p : RoundedBoundary) :
    (roundedCoreCollar (p, roundedCoreHalfDepth)).val ∈ roundedInterior := by
  have hne : roundedCoreHalfDepth.val.val 0 ≠ 0 := by
    rw [roundedCoreHalfDepth_coordinate]
    norm_num
  have hint := (roundedCoreCollar.apply_mem_interior_iff (p, roundedCoreHalfDepth)).2 hne
  exact (Set.ext_iff.mp roundedCore_interior _).mp hint

/-- Push any boundary point into the open rounded interior along `roundedCoreCollar` at the
common half-depth `roundedCoreHalfDepth` (normal coordinate `1/2`). -/
def pushToDepth : C(RoundedBoundary, roundedInterior) where
  toFun p := ⟨(roundedCoreCollar (p, roundedCoreHalfDepth)).val, pushToDepth_mem p⟩
  continuous_toFun :=
    (continuous_subtypeVal.comp (roundedCoreCollar.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk pushToDepth_mem

/-- `pushToDepth` is a closed topological embedding of `RoundedBoundary` into `roundedInterior`. -/
theorem pushToDepth_isEmbedding : IsEmbedding pushToDepth := by
  have : CompactSpace RoundedBoundary := roundedBoundary_compactSpace
  have hinj : Function.Injective pushToDepth := by
    intro p q hpq
    have hval : (roundedCoreCollar (p, roundedCoreHalfDepth)).val =
        (roundedCoreCollar (q, roundedCoreHalfDepth)).val :=
      congrArg (Subtype.val : roundedInterior → Ambient) hpq
    have hcore : roundedCoreCollar (p, roundedCoreHalfDepth) =
        roundedCoreCollar (q, roundedCoreHalfDepth) := Subtype.ext hval
    have hpair : (p, roundedCoreHalfDepth) = (q, roundedCoreHalfDepth) :=
      roundedCoreCollar.diffeomorphOpensRange.injective <| Subtype.ext <| by
        change (roundedCoreCollar.diffeomorphOpensRange (p, roundedCoreHalfDepth) : roundedCore) =
          (roundedCoreCollar.diffeomorphOpensRange (q, roundedCoreHalfDepth) : roundedCore)
        rw [TauCeti.SmoothCollar.coe_diffeomorphOpensRange_apply,
          TauCeti.SmoothCollar.coe_diffeomorphOpensRange_apply]
        exact hcore
    exact congrArg Prod.fst hpair
  exact (pushToDepth.continuous.isClosedEmbedding hinj).isEmbedding

/-- `pushToDepth` is injective. -/
theorem pushToDepth_injective : Function.Injective pushToDepth :=
  pushToDepth_isEmbedding.injective

/-- `pushToDepth` sends the self cuff parametrization directly to `selfCuffAtDepth`. -/
theorem pushToDepth_selfCuff_expLoop (b : Bool) (t : I) :
    pushToDepth (selfCuff b (Circle.expLoop t)) = selfCuffAtDepth b t :=
  Subtype.ext (selfCuffAtDepth_val b t).symm

/-- `pushToDepth` sends `externalCuff` directly to `externalCuffAtDepth`. -/
theorem pushToDepth_externalCuff (u : Circle) :
    pushToDepth (externalCuff u) = externalCuffAtDepth u :=
  Subtype.ext (externalCuffAtDepth_val u).symm

/-- Pushing a self cuff boundary loop to depth reproduces `selfCuffDepthLoop b`. -/
theorem selfCuffDepthLoop_eq_map_pushToDepth (b : Bool) :
    selfCuffDepthLoop b =
      ((Circle.expLoop.map (selfCuff b).continuous).map pushToDepth.continuous).cast
        (by simpa using (pushToDepth_selfCuff_expLoop b 0).symm)
        (by simpa using (pushToDepth_selfCuff_expLoop b 0).symm) := by
  apply Path.ext
  funext t
  exact (pushToDepth_selfCuff_expLoop b t).symm

/-- Pushing the external cuff boundary loop to depth reproduces `externalCuffDepthLoop`. -/
theorem externalCuffDepthLoop_eq_map_pushToDepth :
    externalCuffDepthLoop =
      ((Circle.expLoop.map externalCuff.continuous).map pushToDepth.continuous).cast
        (pushToDepth_externalCuff 1).symm (pushToDepth_externalCuff 1).symm := by
  apply Path.ext
  funext t
  exact (pushToDepth_externalCuff (Circle.expLoop t)).symm

/-- At common half-depth in `roundedInterior`, the two pushed self cuffs and the pushed external
cuff have pairwise disjoint ranges. -/
theorem cuffsAtDepth_pairwise_disjoint :
    Disjoint (range (selfCuffAtDepth true)) (range (selfCuffAtDepth false)) ∧
      Disjoint (range (selfCuffAtDepth true)) (range externalCuffAtDepth) ∧
      Disjoint (range (selfCuffAtDepth false)) (range externalCuffAtDepth) := by
  have hdisj := threeCuffs_smooth_embedded_disjoint.2.2
  refine ⟨?_, ?_, ?_⟩
  · refine disjoint_left.mpr ?_
    rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
    rw [← pushToDepth_selfCuff_expLoop true t, ← pushToDepth_selfCuff_expLoop false s] at hs
    have heq := pushToDepth_injective hs
    exact disjoint_left.mp (hdisj (show (0 : Fin 3) ≠ 1 by decide)) ⟨_, heq.symm⟩ ⟨_, rfl⟩
  · refine disjoint_left.mpr ?_
    rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
    rw [← pushToDepth_selfCuff_expLoop true t, ← pushToDepth_externalCuff u] at hu
    have heq := pushToDepth_injective hu
    exact disjoint_left.mp (hdisj (show (0 : Fin 3) ≠ 2 by decide)) ⟨_, heq.symm⟩ ⟨_, rfl⟩
  · refine disjoint_left.mpr ?_
    rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
    rw [← pushToDepth_selfCuff_expLoop false t, ← pushToDepth_externalCuff u] at hu
    have heq := pushToDepth_injective hu
    exact disjoint_left.mp (hdisj (show (1 : Fin 3) ≠ 2 by decide)) ⟨_, heq.symm⟩ ⟨_, rfl⟩

/-- Compatible orientation triple on the compact rounded core, its outward-oriented boundary, and
its open interior. -/
structure RoundedProductBarOrientations where
  /-- Product orientation on the compact rounded core. -/
  core : TauCeti.Manifold.Orientation (𝓡∂ 3) roundedCore (Fin 3)
  /-- Outward-normal boundary orientation on `RoundedBoundary`. -/
  boundary : TauCeti.Manifold.Orientation (𝓡 2) RoundedBoundary (Fin 2)
  /-- Restricted ambient orientation on `roundedInterior`. -/
  interior : TauCeti.Manifold.Orientation ambientModel roundedInterior (Fin 3)
  /-- Boundary orientation agrees with `TauCeti.boundaryOrientation core`. -/
  boundary_eq : boundary = TauCeti.boundaryOrientation core

/-- Canonical orientation triple from `ProductBarBasedCuffs`. -/
def canonicalRoundedOrientations : RoundedProductBarOrientations where
  core := roundedCoreOrientation
  boundary := roundedBoundaryOrientation
  interior := roundedInteriorOrientation
  boundary_eq := rfl

/-- Joint three-cuff based free-group presentation in `roundedInterior` at the common half-depth
collar slice `roundedCoreHalfDepth`: simultaneously supplies basing paths for both self cuffs and
the external cuff realizing `x₀`, `x₁`, and `⁅x₀, x₁⁆` in `FreeGroup (Fin 2)`. -/
structure ThreeCuffBasedFreePresentation where
  /-- Basing path from `roundedBase` to the horizontal self cuff at depth `1/2`. -/
  tailSelfTrue : Path roundedBase (selfCuffAtDepth true 0)
  /-- Basing path from `roundedBase` to the vertical self cuff at depth `1/2`. -/
  tailSelfFalse : Path roundedBase (selfCuffAtDepth false 0)
  /-- Basing path from `roundedBase` to the external cuff at depth `1/2`. -/
  tailExternal : Path roundedBase (externalCuffAtDepth 1)
  /-- Horizontal self cuff class maps to `FreeGroup.of 0`. -/
  eval_selfTrue :
    roundedGroupEquiv (pathClass ((tailSelfTrue.trans (selfCuffDepthLoop true)).trans
      tailSelfTrue.symm)) = FreeGroup.of 0
  /-- Vertical self cuff class maps to `FreeGroup.of 1`. -/
  eval_selfFalse :
    roundedGroupEquiv (pathClass ((tailSelfFalse.trans (selfCuffDepthLoop false)).trans
      tailSelfFalse.symm)) = FreeGroup.of 1
  /-- External cuff class maps to `⁅FreeGroup.of 0, FreeGroup.of 1⁆`. -/
  eval_external :
    roundedGroupEquiv (pathClass ((tailExternal.trans externalCuffDepthLoop).trans
      tailExternal.symm)) = ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆

namespace ThreeCuffBasedFreePresentation

/-- The based horizontal self cuff class in `PathGroup roundedInterior roundedBase`. -/
def selfTrueClass (P : ThreeCuffBasedFreePresentation) :
    PathGroup roundedInterior roundedBase :=
  pathClass ((P.tailSelfTrue.trans (selfCuffDepthLoop true)).trans P.tailSelfTrue.symm)

/-- The based vertical self cuff class in `PathGroup roundedInterior roundedBase`. -/
def selfFalseClass (P : ThreeCuffBasedFreePresentation) :
    PathGroup roundedInterior roundedBase :=
  pathClass ((P.tailSelfFalse.trans (selfCuffDepthLoop false)).trans P.tailSelfFalse.symm)

/-- The based external cuff class in `PathGroup roundedInterior roundedBase`. -/
def externalClass (P : ThreeCuffBasedFreePresentation) :
    PathGroup roundedInterior roundedBase :=
  pathClass ((P.tailExternal.trans externalCuffDepthLoop).trans P.tailExternal.symm)

/-- Exact commutator identity directly in `PathGroup roundedInterior roundedBase`. -/
theorem external_eq_commutator (P : ThreeCuffBasedFreePresentation) :
    P.externalClass = ⁅P.selfTrueClass, P.selfFalseClass⁆ := by
  apply roundedGroupEquiv.injective
  rw [map_commutatorElement]
  change roundedGroupEquiv (pathClass ((P.tailExternal.trans externalCuffDepthLoop).trans
    P.tailExternal.symm)) =
    ⁅roundedGroupEquiv (pathClass ((P.tailSelfTrue.trans (selfCuffDepthLoop true)).trans
      P.tailSelfTrue.symm)),
     roundedGroupEquiv (pathClass ((P.tailSelfFalse.trans (selfCuffDepthLoop false)).trans
      P.tailSelfFalse.symm))⁆
  rw [P.eval_external, P.eval_selfTrue, P.eval_selfFalse]

/-- The two based self cuff classes generate the entire fundamental group of `roundedInterior`. -/
theorem self_classes_generate_top (P : ThreeCuffBasedFreePresentation) :
    Subgroup.closure ({P.selfTrueClass, P.selfFalseClass} :
      Set (PathGroup roundedInterior roundedBase)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have himg : Subgroup.map roundedGroupEquiv.toMonoidHom
      (Subgroup.closure ({P.selfTrueClass, P.selfFalseClass} :
        Set (PathGroup roundedInterior roundedBase))) = ⊤ := by
    rw [MonoidHom.map_closure, Set.image_pair]
    have h0 : roundedGroupEquiv P.selfTrueClass = FreeGroup.of (0 : Fin 2) := P.eval_selfTrue
    have h1 : roundedGroupEquiv P.selfFalseClass = FreeGroup.of (1 : Fin 2) := P.eval_selfFalse
    change Subgroup.closure ({roundedGroupEquiv P.selfTrueClass,
      roundedGroupEquiv P.selfFalseClass} : Set (FreeGroup (Fin 2))) = ⊤
    rw [h0, h1, ← FreeGroup.closure_range_of]
    congr 1
    ext x
    simp only [mem_insert_iff, mem_singleton_iff, mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hmem : roundedGroupEquiv g ∈
      Subgroup.map roundedGroupEquiv.toMonoidHom
        (Subgroup.closure ({P.selfTrueClass, P.selfFalseClass} :
          Set (PathGroup roundedInterior roundedBase))) := by
    rw [himg]
    trivial
  rcases hmem with ⟨g', hg', hgg'⟩
  exact (roundedGroupEquiv.injective hgg') ▸ hg'

/-- All three based cuff classes are nontrivial and pairwise distinct. -/
theorem all_three_nontrivial_and_distinct (P : ThreeCuffBasedFreePresentation) :
    P.selfTrueClass ≠ 1 ∧ P.selfFalseClass ≠ 1 ∧ P.externalClass ≠ 1 ∧
      P.selfTrueClass ≠ P.selfFalseClass ∧ P.selfTrueClass ≠ P.externalClass ∧
      P.selfFalseClass ≠ P.externalClass := by
  have h01 := freeGroup_generators_nontrivial
  have hc := freeGroup_commutator_ne_one
  have hne0c : FreeGroup.of (0 : Fin 2) ≠
      ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ := by
    intro h
    have := congrArg (FreeGroup.lift (fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ))) h
    simp [commutatorElement_def] at this
  have hne1c : FreeGroup.of (1 : Fin 2) ≠
      ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ := by
    intro h
    have := congrArg (FreeGroup.lift (fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ))) h
    simp [commutatorElement_def] at this
  have h0 : roundedGroupEquiv P.selfTrueClass = FreeGroup.of (0 : Fin 2) := P.eval_selfTrue
  have h1 : roundedGroupEquiv P.selfFalseClass = FreeGroup.of (1 : Fin 2) := P.eval_selfFalse
  have he : roundedGroupEquiv P.externalClass =
      ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ := P.eval_external
  refine ⟨fun h ↦ h01.1 (by rw [← h0, h, map_one]),
    fun h ↦ h01.2.1 (by rw [← h1, h, map_one]),
    fun h ↦ hc (by rw [← he, h, map_one]),
    fun h ↦ h01.2.2 (h0.symm.trans ((congrArg roundedGroupEquiv h).trans h1)),
    fun h ↦ hne0c (h0.symm.trans ((congrArg roundedGroupEquiv h).trans he)),
    fun h ↦ hne1c (h1.symm.trans ((congrArg roundedGroupEquiv h).trans he))⟩

/-- In every abelian quotient of `PathGroup roundedInterior roundedBase`, the based external cuff
class vanishes. -/
theorem hom_commGroup_external_eq_one (P : ThreeCuffBasedFreePresentation)
    {A : Type*} [CommGroup A] (φ : PathGroup roundedInterior roundedBase →* A) :
    φ P.externalClass = 1 := by
  rw [P.external_eq_commutator]
  simp [commutatorElement_def]

/-- Changing the basing path of any loop conjugates its `FreeGroup (Fin 2)` word by the closed
difference loop `q · p⁻¹`. -/
theorem rebase_conjugates_word {x : roundedInterior} (p q : Path roundedBase x) (l : Path x x) :
    roundedGroupEquiv (pathClass ((q.trans l).trans q.symm)) =
      roundedGroupEquiv (pathClass (q.trans p.symm)) *
        roundedGroupEquiv (pathClass ((p.trans l).trans p.symm)) *
        (roundedGroupEquiv (pathClass (q.trans p.symm)))⁻¹ := by
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  rw [← pathClass_symm, ← pathClass_trans, ← pathClass_trans]
  apply pathClass_eq
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm, Path.Homotopic.Quotient.symm_symm]
  let Q := Path.Homotopic.Quotient.mk q
  let P' := Path.Homotopic.Quotient.mk p
  let L := Path.Homotopic.Quotient.mk l
  change (Q.trans L).trans Q.symm =
    ((Q.trans P'.symm).trans ((P'.trans L).trans P'.symm)).trans (P'.trans Q.symm)
  rw [Path.Homotopic.Quotient.trans_assoc (Q.trans P'.symm),
    Path.Homotopic.Quotient.trans_assoc (P'.trans L),
    ← Path.Homotopic.Quotient.trans_assoc P'.symm P',
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_assoc Q,
    Path.Homotopic.Quotient.trans_assoc P',
    Path.Homotopic.Quotient.trans_assoc Q P'.symm,
    ← Path.Homotopic.Quotient.trans_assoc P'.symm P',
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end ThreeCuffBasedFreePresentation

/-- Existence of the joint three-cuff based free-group presentation at common half-depth
`roundedCoreHalfDepth`. -/
theorem exists_threeCuffBasedFreePresentation : Nonempty ThreeCuffBasedFreePresentation := by
  obtain ⟨p0, hp0⟩ := roundedGroupEquiv_selfCuffDepth true
  obtain ⟨p1, hp1⟩ := roundedGroupEquiv_selfCuffDepth false
  obtain ⟨pe, hpe⟩ := roundedGroupEquiv_externalCuffDepthLoop
  exact ⟨{
    tailSelfTrue := p0
    tailSelfFalse := p1
    tailExternal := pe
    eval_selfTrue := hp0
    eval_selfFalse := hp1
    eval_external := hpe
  }⟩

/-! ### Section 2 Bundled Package -/

/-- Unified package for Section 2 (`ProductBarCut`, `ProductBarExternal`, `ProductBarSelf`,
`ProductBarBasedCuffs`, `ProductBarExternalBasedCuff`): smooth cut-torus and sheet
diffeomorphisms, three pairwise disjoint cuff strips and smooth embeddings, boundary trichotomy,
common half-depth collar embedding, compatible orientation triple, and joint three-cuff based
free-group presentation. -/
structure ProductBarCuffGeometryPackage where
  /-- Smooth diffeomorphism from `puncturedTorus` to `cutTorus` fixing both cutting circles. -/
  cutDiffeomorph : puncturedTorus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ cutTorus
  /-- Smooth diffeomorphism exchanging positive and negative sheets. -/
  sheetExchange : signedSheet 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯ signedSheet (-1)
  /-- Path-connectedness of `RoundedBoundary` and `roundedInterior`. -/
  connectedness : PathConnectedSpace RoundedBoundary ∧ PathConnectedSpace roundedInterior
  /-- Pairwise disjointness of the three cuff strips. -/
  stripsDisjoint :
    Pairwise (fun i j : Fin 3 ↦
      Disjoint (threeCuffStrips i : Set RoundedBoundary) (threeCuffStrips j))
  /-- Smoothness, embedding, and pairwise disjointness of all three cuffs. -/
  cuffsSmoothDisjoint :
    (∀ i : Fin 3, IsEmbedding (threeCuffs i)) ∧
      (∀ i : Fin 3, ContMDiff (𝓡 1) (𝓡 2) ∞ (threeCuffs i)) ∧
      Pairwise (fun i j : Fin 3 ↦ Disjoint (range (threeCuffs i)) (range (threeCuffs j)))
  /-- Closed topological embedding of `RoundedBoundary` into `roundedInterior` at depth `1/2`. -/
  depthEmbedding : IsEmbedding pushToDepth
  /-- Normal coordinate of the common half-depth collar slice. -/
  halfDepthCoord : roundedCoreHalfDepth.val.val 0 = 1 / 2
  /-- Compatible orientation triple on core, boundary, and interior. -/
  orientations : RoundedProductBarOrientations
  /-- Joint three-cuff based free-group presentation at depth `1/2`. -/
  basedPresentation : ThreeCuffBasedFreePresentation

/-- Canonical instance of `ProductBarCuffGeometryPackage` assembled from leaves 5–9. -/
def canonicalProductBarCuffGeometryPackage : ProductBarCuffGeometryPackage where
  cutDiffeomorph := cutTorusDiffeomorph
  sheetExchange := signedSheetPosDiffeomorphNeg
  connectedness := ⟨roundedBoundary_pathConnected, roundedInterior_pathConnected⟩
  stripsDisjoint := threeCuffStrips_pairwise_disjoint
  cuffsSmoothDisjoint := threeCuffs_smooth_embedded_disjoint
  depthEmbedding := pushToDepth_isEmbedding
  halfDepthCoord := roundedCoreHalfDepth_coordinate
  orientations := canonicalRoundedOrientations
  basedPresentation := Classical.choice exists_threeCuffBasedFreePresentation

end CuffGeometry

/-! ## Section 3: Theta-Band Spine, Outer Region & Sweep Package -/

section ThetaSweep

/-! ### Compact Pants, Annuli, Band Localization & IVT Crossing (`ProductBarThetaBand`) -/

/-- The theta-band rectangle parametrization is continuous and injective, hence a closed
embedding. -/
theorem thetaPoint_isClosedEmbedding : IsClosedEmbedding ThetaBand.point :=
  ThetaBand.point_isEmbedding.continuous.isClosedEmbedding ThetaBand.point_isEmbedding.injective

/-- The embedded theta-band rectangle is compact and closed in `RoundedBoundary`. -/
theorem isCompact_and_isClosed_thetaBand :
    IsCompact (range ThetaBand.point) ∧ IsClosed (range ThetaBand.point) :=
  ⟨isCompact_range ThetaBand.point_isEmbedding.continuous,
    thetaPoint_isClosedEmbedding.isClosed_range⟩

/-- Each closed attaching annulus of the theta pants is compact and closed in `RoundedBoundary`. -/
theorem isCompact_and_isClosed_thetaAnnulus (u : Bool) :
    IsCompact (ThetaBand.annulus u) ∧ IsClosed (ThetaBand.annulus u) := by
  have : CompactSpace (ThetaBand.annulus u) := (ThetaBand.annulusHomeomorph u).compactSpace
  have hcomp : IsCompact (ThetaBand.annulus u) := isCompact_iff_compactSpace.mpr this
  exact ⟨hcomp, hcomp.isClosed⟩

/-- Each closed attaching annulus is path-connected via `ThetaBand.annulusHomeomorph`. -/
theorem thetaAnnulus_isPathConnected (u : Bool) : IsPathConnected (ThetaBand.annulus u) := by
  have hI : PathConnectedSpace (Icc (-(3 / 5 : ℝ)) (3 / 5)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (-(3 / 5 : ℝ)) (3 / 5)).isPathConnected ⟨0, by norm_num⟩)
  have : PathConnectedSpace (ThetaBand.annulus u) :=
    (ThetaBand.annulusHomeomorph u).pathConnectedSpace
  exact isPathConnected_iff_pathConnectedSpace.mpr this

/-- The embedded theta-band rectangle is path-connected. -/
theorem thetaBand_isPathConnected : IsPathConnected (range ThetaBand.point) := by
  have hW : PathConnectedSpace ThetaBand.Width :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (-(1 / 16 : ℝ)) (1 / 16)).isPathConnected ⟨0, by norm_num⟩)
  have hI : PathConnectedSpace I :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  rw [← image_univ]
  exact (isPathConnected_iff_pathConnectedSpace.mpr inferInstance).image
    ThetaBand.point_isEmbedding.continuous

/-- The compact theta pants are compact, closed, and path-connected in `RoundedBoundary`. -/
theorem thetaPants_compact_closed_pathConnected :
    IsCompact ThetaBand.pants ∧ IsClosed ThetaBand.pants ∧ IsPathConnected ThetaBand.pants := by
  have hcomp : IsCompact ThetaBand.pants :=
    ((isCompact_and_isClosed_thetaAnnulus true).1.union
      (isCompact_and_isClosed_thetaAnnulus false).1).union isCompact_and_isClosed_thetaBand.1
  have h0 : ThetaBand.point (ThetaBand.mid, 0) ∈ ThetaBand.annulus true :=
    (ThetaBand.meets_annulus (ThetaBand.mid, 0) true).mpr rfl
  have h1 : ThetaBand.point (ThetaBand.mid, 1) ∈ ThetaBand.annulus false :=
    (ThetaBand.meets_annulus (ThetaBand.mid, 1) false).mpr rfl
  have hA1 : IsPathConnected (ThetaBand.annulus true ∪ range ThetaBand.point) :=
    (thetaAnnulus_isPathConnected true).union thetaBand_isPathConnected
      ⟨ThetaBand.point (ThetaBand.mid, 0), h0, mem_range_self _⟩
  have hAll : IsPathConnected
      ((ThetaBand.annulus true ∪ range ThetaBand.point) ∪ ThetaBand.annulus false) :=
    hA1.union (thetaAnnulus_isPathConnected false)
      ⟨ThetaBand.point (ThetaBand.mid, 1), Or.inr (mem_range_self _), h1⟩
  have heq : (ThetaBand.annulus true ∪ range ThetaBand.point) ∪ ThetaBand.annulus false =
      ThetaBand.pants := by
    change (ThetaBand.annulus true ∪ range ThetaBand.point) ∪ ThetaBand.annulus false =
      ThetaBand.annulus true ∪ ThetaBand.annulus false ∪ range ThetaBand.point
    ext x
    simp only [mem_union]
    tauto
  exact ⟨hcomp, hcomp.isClosed, heq ▸ hAll⟩

/-- Every point of either closed theta annulus satisfies `9/5 ≤ torusRadiusSq q.1` and
`13/10 ≤ q.2²` (hence `1 < |q.2|`). -/
theorem thetaAnnulus_height_and_radius_bounds (u : Bool) {q : RoundedBoundary}
    (hq : q ∈ ThetaBand.annulus u) :
    9 / 5 ≤ torusRadiusSq q.val.val.1 ∧ 13 / 10 ≤ q.val.val.2 ^ 2 ∧ 1 < |q.val.val.2| := by
  have hre1 : -1 ≤ (q.val.val.1.1 : ℂ).re :=
    (abs_le.mp (by simpa using Complex.abs_re_le_norm (q.val.val.1.1 : ℂ))).1
  have hre2 : -1 ≤ (q.val.val.1.2 : ℂ).re :=
    (abs_le.mp (by simpa using Complex.abs_re_le_norm (q.val.val.1.2 : ℂ))).1
  have hrad : 9 / 5 ≤ torusRadiusSq q.val.val.1 := by
    cases u
    · have h45 : 4 / 5 ≤ (q.val.val.1.1 : ℂ).re := hq.2
      unfold torusRadiusSq
      linarith
    · have h45 : 4 / 5 ≤ (q.val.val.1.2 : ℂ).re := hq.2
      unfold torusRadiusSq
      linarith
  have hsq : 13 / 10 ≤ q.val.val.2 ^ 2 := by
    linarith [(roundedBoundary_height_sq_and_bounds q).1]
  have habs : 1 < |q.val.val.2| := by
    apply (sq_lt_sq₀ zero_le_one (abs_nonneg _)).mp
    rw [sq_abs]
    linarith
  exact ⟨hrad, hsq, habs⟩

/-- Each closed theta annulus lies strictly inside its signed sheet and is completely disjoint
from the open external strip (and hence from `range externalCuff`). -/
theorem thetaAnnulus_subset_signedSheet_and_disjoint_external (u : Bool) :
    ThetaBand.annulus u ⊆ (signedSheet (sheetSign u) : Set RoundedBoundary) ∧
      Disjoint (ThetaBand.annulus u) (externalStrip : Set RoundedBoundary) ∧
      Disjoint (ThetaBand.annulus u) (range externalCuff) := by
  have hsub : ThetaBand.annulus u ⊆ (signedSheet (sheetSign u) : Set RoundedBoundary) := by
    intro q hq
    have hgt := (thetaAnnulus_height_and_radius_bounds u hq).2.2
    cases u
    · have hle : q.val.val.2 ≤ 0 := hq.1
      change 0 < (-1 : ℝ) * q.val.val.2
      rw [abs_of_nonpos hle] at hgt
      linarith
    · have hge : 0 ≤ q.val.val.2 := hq.1
      change 0 < (1 : ℝ) * q.val.val.2
      rw [abs_of_nonneg hge] at hgt
      linarith
  have hdisjE : Disjoint (ThetaBand.annulus u) (externalStrip : Set RoundedBoundary) := by
    refine disjoint_left.mpr fun q hq he ↦ ?_
    have h1 := (thetaAnnulus_height_and_radius_bounds u hq).2.2
    have h2 := (externalStrip_bounds he).1
    linarith
  have hdisjC : Disjoint (ThetaBand.annulus u) (range externalCuff) :=
    hdisjE.mono_right (range_threeCuffs_subset_strip 2)
  exact ⟨hsub, hdisjE, hdisjC⟩

/-- Both marked self cuffs are contained inside their corresponding theta annuli and hence inside
the compact theta pants. -/
theorem range_selfCuff_subset_thetaAnnulus_and_pants (u : Bool) :
    range (selfCuff u) ⊆ ThetaBand.annulus u ∧ range (selfCuff u) ⊆ ThetaBand.pants := by
  have hA : range (selfCuff u) ⊆ ThetaBand.annulus u := by
    rintro _ ⟨z, rfl⟩
    have hsh := (selfCuff_localization u z).1
    cases u
    · change (selfCuff false z).val.val.2 ≤ 0 ∧ 4 / 5 ≤ ((selfCuff false z).val.val.1.1 : ℂ).re
      rw [selfCuff_vertical_torus]
      change _ ≤ 0 ∧ 4 / 5 ≤ ((1 : Circle) : ℂ).re
      change 0 < (-1 : ℝ) * (selfCuff false z).val.val.2 at hsh
      exact ⟨by linarith, by norm_num⟩
    · change 0 ≤ (selfCuff true z).val.val.2 ∧ 4 / 5 ≤ ((selfCuff true z).val.val.1.2 : ℂ).re
      rw [selfCuff_horizontal_torus]
      change 0 ≤ _ ∧ 4 / 5 ≤ ((1 : Circle) : ℂ).re
      change 0 < (1 : ℝ) * (selfCuff true z).val.val.2 at hsh
      exact ⟨by linarith, by norm_num⟩
  have hP : range (selfCuff u) ⊆ ThetaBand.pants := by
    intro q hq
    cases u
    · exact Or.inl (Or.inr (hA hq))
    · exact Or.inl (Or.inl (hA hq))
  exact ⟨hA, hP⟩

/-- The interior of the theta band (`0 < t < 1`) misses both closed attaching annuli, while its
top and bottom feet lie in opposite signed sheets and are disjoint. -/
theorem thetaBand_interior_and_feet_separation :
    (∀ (s : ThetaBand.Width) (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 →
      ∀ u : Bool, ThetaBand.point (s, t) ∉ ThetaBand.annulus u) ∧
    (∀ s : ThetaBand.Width,
      ThetaBand.point (s, 0) ∈ signedSheet 1 ∧ ThetaBand.point (s, 1) ∈ signedSheet (-1)) ∧
    Disjoint (range fun s : ThetaBand.Width ↦ ThetaBand.point (s, 0))
      (range fun s : ThetaBand.Width ↦ ThetaBand.point (s, 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t ht0 ht1 u hmem
    have h := (ThetaBand.meets_annulus (s, t) u).mp hmem
    cases u
    · exact ht1.ne (congrArg Subtype.val h)
    · exact ht0.ne' (congrArg Subtype.val h)
  · intro s
    have h0 : ThetaBand.point (s, 0) ∈ ThetaBand.annulus true :=
      (ThetaBand.meets_annulus (s, 0) true).mpr rfl
    have h1 : ThetaBand.point (s, 1) ∈ ThetaBand.annulus false :=
      (ThetaBand.meets_annulus (s, 1) false).mpr rfl
    exact ⟨(thetaAnnulus_subset_signedSheet_and_disjoint_external true).1 h0,
      (thetaAnnulus_subset_signedSheet_and_disjoint_external false).1 h1⟩
  · refine disjoint_left.mpr ?_
    rintro _ ⟨s, rfl⟩ ⟨s', hs'⟩
    have h0 : ThetaBand.point (s, 0) ∈ ThetaBand.annulus true :=
      (ThetaBand.meets_annulus (s, 0) true).mpr rfl
    have h1 : ThetaBand.point (s', 1) ∈ ThetaBand.annulus false :=
      (ThetaBand.meets_annulus (s', 1) false).mpr rfl
    exact disjoint_left.mp ThetaBand.annuli_disjoint h0 (by simpa [← hs'] using h1)

/-- Intermediate-value crossing theorem: every vertical fiber `t ↦ ThetaBand.point (s, t)` of the
theta band crosses the height-zero external cuff at some interior time `0 < t < 1`. -/
theorem thetaBand_crosses_externalCuff (s : ThetaBand.Width) :
    ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ ThetaBand.point (s, t) ∈ range externalCuff := by
  let g : ℝ → ℝ := fun r ↦
    (ThetaBand.point (s, Set.projIcc 0 1 zero_le_one r)).val.val.2
  have hcont : ContinuousOn g (Icc 0 1) := by
    have h1 : Continuous (fun r : ℝ ↦ ThetaBand.point (s, Set.projIcc 0 1 zero_le_one r)) :=
      ThetaBand.point_isEmbedding.continuous.comp
        (continuous_const.prodMk continuous_projIcc)
    exact (continuous_snd.comp
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp h1))).continuousOn
  have hpos : 0 < (ThetaBand.point (s, 0)).val.val.2 := by
    have h0 := (thetaBand_interior_and_feet_separation.2.1 s).1
    change 0 < (1 : ℝ) * (ThetaBand.point (s, 0)).val.val.2 at h0
    linarith
  have hneg : (ThetaBand.point (s, 1)).val.val.2 < 0 := by
    have h1 := (thetaBand_interior_and_feet_separation.2.1 s).2
    change 0 < (-1 : ℝ) * (ThetaBand.point (s, 1)).val.val.2 at h1
    linarith
  have h0in : (0 : ℝ) ∈ Icc (g 1) (g 0) := by
    dsimp only [g]
    rw [Set.projIcc_right, Set.projIcc_left]
    exact ⟨hneg.le, hpos.le⟩
  obtain ⟨r, hr, hzero⟩ := intermediate_value_Icc' zero_le_one hcont h0in
  let t : I := ⟨r, hr⟩
  have ht_eq : Set.projIcc 0 1 zero_le_one r = t := Set.projIcc_of_mem zero_le_one hr
  dsimp only [g] at hzero
  rw [ht_eq] at hzero
  have hmem : ThetaBand.point (s, t) ∈ range externalCuff := by
    rw [range_externalCuff]
    exact hzero
  have ht0 : 0 < (t : ℝ) := by
    refine lt_of_le_of_ne t.property.1 fun h ↦ ?_
    have : t = 0 := Subtype.ext h.symm
    rw [this] at hzero
    linarith
  have ht1 : (t : ℝ) < 1 := by
    refine lt_of_le_of_ne t.property.2 fun h ↦ ?_
    have : t = 1 := Subtype.ext h
    rw [this] at hzero
    linarith
  exact ⟨t, ht0, ht1, hmem⟩

/-- Every point on the theta band projects into `puncturedTorus` and avoids both marked self
cuffs. -/
theorem thetaBand_avoids_puncture_and_selfCuffs (p : ThetaBand.Width × I) :
    (ThetaBand.point p).val.val.1 ∈ (puncturedTorus : Set (Circle × Circle)) ∧
      ThetaBand.point p ∉ range (selfCuff true) ∧
      ThetaBand.point p ∉ range (selfCuff false) := by
  rcases p with ⟨s, t⟩
  have hcut := ThetaBand.avoids_cuts (s, t)
  have hpunc : (ThetaBand.point (s, t)).val.val.1 ∈ (puncturedTorus : Set (Circle × Circle)) :=
    fun h ↦ hcut.1 (congrArg Prod.fst h)
  have hns (b : Bool) : ThetaBand.point (s, t) ∉ range (selfCuff b) := by
    rintro ⟨z, hz⟩
    have hm : ThetaBand.point (s, t) ∈ ThetaBand.annulus b :=
      hz ▸ (range_selfCuff_subset_thetaAnnulus_and_pants b).1 (mem_range_self z)
    have ht := (ThetaBand.meets_annulus (s, t) b).mp hm
    have hft := ThetaBand.feet s
    cases b
    · have h1 : t = 1 := ht
      subst h1
      have htor := congrArg (fun q : RoundedBoundary ↦ q.val.val.1.1) hz
      rw [selfCuff_vertical_torus] at htor
      dsimp only at htor
      have heq : (1 : Circle) = ThetaBand.attachmentParallel⁻¹ := htor.trans hft.2
      have hre := congrArg (fun u : Circle ↦ (u : ℂ).re) heq
      rw [Circle.coe_inv_eq_conj, Complex.conj_re] at hre
      norm_num [ThetaBand.attachmentParallel] at hre
    · have h0 : t = 0 := ht
      subst h0
      have htor := congrArg (fun q : RoundedBoundary ↦ q.val.val.1.2) hz
      rw [selfCuff_horizontal_torus] at htor
      dsimp only at htor
      have heq : (1 : Circle) = ThetaBand.attachmentParallel := htor.trans hft.1
      have hre := congrArg (fun u : Circle ↦ (u : ℂ).re) heq
      norm_num [ThetaBand.attachmentParallel] at hre
  exact ⟨hpunc, hns true, hns false⟩

/-- The center line of the theta band embeds into `range thetaBridge` and connects the two
attaching annuli. -/
theorem thetaCenter_embeds_into_bridge :
    IsEmbedding (fun t : I ↦ ThetaBand.point (ThetaBand.mid, t)) ∧
      (∀ t : I, ThetaBand.point (ThetaBand.mid, t) ∈ range thetaBridge) ∧
      ThetaBand.point (ThetaBand.mid, 0) ∈ range thetaBridge ∩ ThetaBand.annulus true ∧
      ThetaBand.point (ThetaBand.mid, 1) ∈ range thetaBridge ∩ ThetaBand.annulus false := by
  have hemb : IsEmbedding (fun t : I ↦ ThetaBand.point (ThetaBand.mid, t)) :=
    ThetaBand.point_isEmbedding.comp
      (IsEmbedding.of_leftInverse (f := Prod.snd) (g := fun t : I ↦ (ThetaBand.mid, t))
        (fun _ ↦ rfl) continuous_snd (continuous_const.prodMk continuous_id))
  exact ⟨hemb, ThetaBand.center_mem_bridge,
    ⟨ThetaBand.center_mem_bridge 0, (ThetaBand.meets_annulus (ThetaBand.mid, 0) true).mpr rfl⟩,
    ⟨ThetaBand.center_mem_bridge 1, (ThetaBand.meets_annulus (ThetaBand.mid, 1) false).mpr rfl⟩⟩

/-! ### Outer Cuff Structure, Surface Sweep Homotopy & Depth Push-In -/

/-- The unrounded outer cuff is a closed embedding onto a compact, path-connected circle in
`RoundedBoundary`. -/
theorem outerCuff_closed_compact_pathConnected :
    IsClosedEmbedding ThetaBand.outerCuff ∧
      IsCompact (range ThetaBand.outerCuff) ∧
      IsClosed (range ThetaBand.outerCuff) ∧
      IsPathConnected (range ThetaBand.outerCuff) := by
  have hcl := ThetaBand.outerCuff.continuous.isClosedEmbedding
    ThetaBand.outerCuff_isEmbedding.injective
  have hcomp := isCompact_range ThetaBand.outerCuff.continuous
  have hpc : IsPathConnected (range ThetaBand.outerCuff) := by
    rw [← image_univ]
    exact (isPathConnected_iff_pathConnectedSpace.mpr inferInstance).image
      ThetaBand.outerCuff.continuous
  exact ⟨hcl, hcomp, hcl.isClosed_range, hpc⟩

/-- Homeomorphism between `Circle` and `range ThetaBand.outerCuff`. -/
def outerCuffHomeomorphRange : Circle ≃ₜ range ThetaBand.outerCuff :=
  ThetaBand.outerCuff_isEmbedding.toHomeomorph

/-- Reading `ThetaBand.outerCuff` along `Circle.expLoop` recovers `ThetaBand.outerPath`
pointwise, with basepoint `ThetaBand.outerBase`. -/
theorem outerCuff_expLoop_eq_outerPath (t : I) :
    ThetaBand.outerCuff (Circle.expLoop t) = ThetaBand.outerPath t := by
  rw [Circle.expLoop_apply]
  exact ThetaBand.outerPath.toCircle_exp t

/-- At `1 : Circle`, `ThetaBand.outerCuff` evaluates to `ThetaBand.outerBase`. -/
theorem outerCuff_one_eq_outerBase : ThetaBand.outerCuff 1 = ThetaBand.outerBase := by
  simpa using outerCuff_expLoop_eq_outerPath 0

/-- The unrounded outer cuff is entirely contained inside the compact theta pants and disjoint
from both marked self cuffs. -/
theorem outerCuff_subset_pants_and_disjoint_self :
    range ThetaBand.outerCuff ⊆ ThetaBand.pants ∧
      Disjoint (range ThetaBand.outerCuff) (range (selfCuff true) ∪ range (selfCuff false)) := by
  have hsub : range ThetaBand.outerCuff ⊆ ThetaBand.pants := by
    rw [ThetaBand.outerCuff_range]
    rintro q (((hu | ⟨t, rfl⟩) | hl) | ⟨t, rfl⟩)
    · obtain ⟨u, rfl⟩ := hu.1
      exact Or.inl (Or.inl (ThetaBand.liftStrip_range true ▸ mem_range_self _))
    · exact Or.inr (mem_range_self _)
    · obtain ⟨u, rfl⟩ := hl.1
      exact Or.inl (Or.inr (ThetaBand.liftStrip_range false ▸ mem_range_self _))
    · exact Or.inr (mem_range_self _)
  have hdisj : Disjoint (range ThetaBand.outerCuff)
      (range (selfCuff true) ∪ range (selfCuff false)) :=
    disjoint_union_right.mpr
      ⟨ThetaBand.outerCuff_disjoint_self true, ThetaBand.outerCuff_disjoint_self false⟩
  exact ⟨hsub, hdisj⟩

/-- Uniform positive collar width simultaneously separating BOTH self cuffs from
`range ThetaBand.outerCuff`. -/
theorem exists_uniform_selfCollar_width_avoiding_outer :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (b : Bool) (z : Circle) (s : ℝ),
      |s| < ε → selfCuffCollar b (z, s) ∉ range ThetaBand.outerCuff := by
  obtain ⟨ε0, hε0, h0⟩ := ThetaBand.selfCollar_avoids_outer true
  obtain ⟨ε1, hε1, h1⟩ := ThetaBand.selfCollar_avoids_outer false
  refine ⟨min ε0 ε1, lt_min hε0 hε1, fun b z s hs ↦ ?_⟩
  cases b
  · exact h1 z s (lt_of_lt_of_le hs (min_le_right _ _))
  · exact h0 z s (lt_of_lt_of_le hs (min_le_left _ _))

/-- The positively parametrized self circle loop on `RoundedBoundary`, based at `selfCuff b 1`. -/
def selfBoundaryLoop (b : Bool) : Path (selfCuff b 1) (selfCuff b 1) :=
  Circle.expLoop.map (selfCuff b).continuous

/-- The theta-spine difference loop on `RoundedBoundary` based at `selfCuff true 1`: traverse
the upper self circle, cross `thetaBridge`, traverse the lower self circle in reverse, and return
along `thetaBridge.symm` (Paper X l.1619–1624). -/
def thetaSpineLoop : Path (selfCuff true 1) (selfCuff true 1) :=
  (((selfBoundaryLoop true).trans thetaBridge).trans (selfBoundaryLoop false).symm).trans
    thetaBridge.symm

/-- In `PathGroup RoundedBoundary (selfCuff true 1)`, the unrounded outer cuff conjugated by
`ThetaBand.cuffAccess` equals `thetaSpineLoop`. -/
theorem pathClass_outerPath_eq_thetaSpineLoop :
    pathClass ((ThetaBand.cuffAccess.trans ThetaBand.outerPath).trans ThetaBand.cuffAccess.symm) =
      pathClass thetaSpineLoop := by
  apply pathClass_eq
  have h := ThetaBand.outerPath_surface_word
  rw [← Path.Homotopic.Quotient.eq] at h ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h ⊢
  rw [h, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]
  simp only [thetaSpineLoop, selfBoundaryLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]

/-- Exact algebraic difference-word factorization of `thetaSpineLoop` inside
`PathGroup RoundedBoundary (selfCuff true 1)`:
`pathClass thetaSpineLoop = g₀ * (bridge · g₁ · bridge⁻¹)⁻¹`. -/
theorem pathClass_thetaSpineLoop_factorization :
    pathClass thetaSpineLoop =
      pathClass (selfBoundaryLoop true) *
        (pathClass ((thetaBridge.trans (selfBoundaryLoop false)).trans thetaBridge.symm))⁻¹ := by
  rw [← pathClass_symm, ← pathClass_trans]
  apply pathClass_eq
  rw [← Path.Homotopic.Quotient.eq]
  simp only [thetaSpineLoop, Path.trans_symm, Path.symm_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- Under any group homomorphism out of `PathGroup RoundedBoundary (selfCuff true 1)`, the based
outer cuff evaluates to the difference word `φ(self₀) * φ(bridge · self₁ · bridge⁻¹)⁻¹`. -/
theorem hom_outerPath_eq_difference {G : Type*} [Group G]
    (φ : PathGroup RoundedBoundary (selfCuff true 1) →* G) :
    φ (pathClass ((ThetaBand.cuffAccess.trans ThetaBand.outerPath).trans
      ThetaBand.cuffAccess.symm)) =
      φ (pathClass (selfBoundaryLoop true)) *
        (φ (pathClass ((thetaBridge.trans (selfBoundaryLoop false)).trans
          thetaBridge.symm)))⁻¹ := by
  rw [pathClass_outerPath_eq_thetaSpineLoop, pathClass_thetaSpineLoop_factorization,
    map_mul, map_inv]

private theorem homotopic_cast {X : Type*} [TopologicalSpace X] {a b a' b' : X}
    {p q : Path a b} (h : p.Homotopic q) (ha : a' = a) (hb : b' = b) :
    (p.cast ha hb).Homotopic (q.cast ha hb) := by
  subst ha
  subst hb
  exact h

/-- Pushing the surface sweep homotopy into `roundedInterior` along `pushToDepth` identifies
the based pushed outer cuff with the pushed theta-spine loop in
`PathGroup roundedInterior (selfCuffAtDepth true 0)`. -/
theorem pushToDepth_outerPath_eq_thetaSpine :
    let h0 : pushToDepth (selfCuff true 1) = selfCuffAtDepth true 0 := by
      simpa using pushToDepth_selfCuff_expLoop true 0
    pathClass ((((ThetaBand.cuffAccess.trans ThetaBand.outerPath).trans
        ThetaBand.cuffAccess.symm).map pushToDepth.continuous).cast h0.symm h0.symm) =
      pathClass ((thetaSpineLoop.map pushToDepth.continuous).cast h0.symm h0.symm) := by
  intro h0
  apply pathClass_eq
  have hbase : ((ThetaBand.cuffAccess.trans ThetaBand.outerPath).trans
      ThetaBand.cuffAccess.symm).Homotopic thetaSpineLoop := by
    have hw := ThetaBand.outerPath_surface_word
    rw [← Path.Homotopic.Quotient.eq] at hw ⊢
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hw ⊢
    rw [hw, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    simp only [thetaSpineLoop, selfBoundaryLoop, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
  exact homotopic_cast (hbase.map pushToDepth) h0.symm h0.symm

/-- At common half-depth in `roundedInterior`, the pushed unrounded outer cuff is disjoint from
both pushed self cuffs. -/
theorem pushToDepth_outerCuff_disjoint_selfDepth (b : Bool) :
    Disjoint (range (pushToDepth.comp ThetaBand.outerCuff)) (range (selfCuffAtDepth b)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨u, rfl⟩ ⟨t, ht⟩
  rw [← pushToDepth_selfCuff_expLoop b t] at ht
  have heq := pushToDepth_injective ht
  exact disjoint_left.mp (ThetaBand.outerCuff_disjoint_self b) ⟨u, heq.symm⟩ ⟨_, rfl⟩

/-! ### Section 3 Bundled Package -/

/-- Unified package for Section 3 (`ProductBarThetaBand`, `ProductBarThetaOuter`,
`ProductBarThetaSweep`): compact path-connected theta pants with quotient attachment, annulus
localization and disjointness from the external strip, IVT band-crossing of `externalCuff`,
embedded outer cuff, uniform self-collar avoidance, and the surface & depth-pushed theta-spine
word identities. -/
structure ProductBarThetaSweepPackage where
  /-- Compactness, closedness, and path-connectedness of `ThetaBand.pants`. -/
  pantsTopology : IsCompact ThetaBand.pants ∧ IsClosed ThetaBand.pants ∧
    IsPathConnected ThetaBand.pants
  /-- Quotient map gluing the two closed annuli and the band rectangle onto `ThetaBand.pants`. -/
  quotientAttach : IsQuotientMap ThetaBand.attach
  /-- Closedness and disjointness of the two attaching annuli. -/
  annuliDisjoint : Disjoint (ThetaBand.annulus true) (ThetaBand.annulus false)
  /-- Each annulus lies inside its signed sheet and misses `externalStrip`. -/
  annuliAvoidExternal : ∀ u : Bool,
    ThetaBand.annulus u ⊆ (signedSheet (sheetSign u) : Set RoundedBoundary) ∧
      Disjoint (ThetaBand.annulus u) (externalStrip : Set RoundedBoundary)
  /-- Every vertical fiber of the theta band crosses `range externalCuff`. -/
  bandCrossesExternal : ∀ s : ThetaBand.Width,
    ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ ThetaBand.point (s, t) ∈ range externalCuff
  /-- Closed embedding and range inclusion of `ThetaBand.outerCuff` inside `ThetaBand.pants`. -/
  outerCuffEmbedded : IsClosedEmbedding ThetaBand.outerCuff ∧
    range ThetaBand.outerCuff ⊆ ThetaBand.pants
  /-- Disjointness of `outerCuff` from both marked self cuffs. -/
  outerDisjointSelf :
    Disjoint (range ThetaBand.outerCuff) (range (selfCuff true) ∪ range (selfCuff false))
  /-- Uniform positive self-collar width avoiding `range ThetaBand.outerCuff`. -/
  uniformCollarWidth : ℝ
  uniformCollarWidth_pos : 0 < uniformCollarWidth
  uniformCollarAvoidsOuter : ∀ (b : Bool) (z : Circle) (s : ℝ),
    |s| < uniformCollarWidth → selfCuffCollar b (z, s) ∉ range ThetaBand.outerCuff
  /-- Surface-word identity equating the based outer cuff with `thetaSpineLoop`. -/
  surfaceWord :
    pathClass ((ThetaBand.cuffAccess.trans ThetaBand.outerPath).trans ThetaBand.cuffAccess.symm) =
      pathClass thetaSpineLoop
  /-- Difference-word factorization of `thetaSpineLoop` in `PathGroup RoundedBoundary`. -/
  spineFactorization :
    pathClass thetaSpineLoop =
      pathClass (selfBoundaryLoop true) *
        (pathClass ((thetaBridge.trans (selfBoundaryLoop false)).trans thetaBridge.symm))⁻¹

/-- Canonical instance of `ProductBarThetaSweepPackage` assembled from leaves 10–12. -/
def canonicalProductBarThetaSweepPackage : ProductBarThetaSweepPackage where
  pantsTopology := thetaPants_compact_closed_pathConnected
  quotientAttach := ThetaBand.attach_isQuotientMap
  annuliDisjoint := ThetaBand.annuli_disjoint
  annuliAvoidExternal := fun u ↦
    ⟨(thetaAnnulus_subset_signedSheet_and_disjoint_external u).1,
      (thetaAnnulus_subset_signedSheet_and_disjoint_external u).2.1⟩
  bandCrossesExternal := thetaBand_crosses_externalCuff
  outerCuffEmbedded :=
    ⟨outerCuff_closed_compact_pathConnected.1, outerCuff_subset_pants_and_disjoint_self.1⟩
  outerDisjointSelf := outerCuff_subset_pants_and_disjoint_self.2
  uniformCollarWidth := exists_uniform_selfCollar_width_avoiding_outer.choose
  uniformCollarWidth_pos := exists_uniform_selfCollar_width_avoiding_outer.choose_spec.1
  uniformCollarAvoidsOuter := exists_uniform_selfCollar_width_avoiding_outer.choose_spec.2
  surfaceWord := pathClass_outerPath_eq_thetaSpineLoop
  spineFactorization := pathClass_thetaSpineLoop_factorization

end ThetaSweep

/-! ## Section 4: Theta Corners & Smooth Corner Rounding Package -/

section ThetaRounding

/-! ### Four-Corner Geometry, Closed Self Collars & `roundedOffset` (`ProductBarThetaCorners`) -/

/-- There are precisely four pairwise distinct corners of the theta band. -/
theorem corner_card_four :
    Nat.card (range (fun p : Bool × Bool ↦ ThetaBand.corner p.1 p.2)) = 4 := by
  rw [Nat.card_range_of_injective ThetaBand.corner_injective]
  simp

/-- Localization of each corner: `corner u r` lies in `signedSheet (sheetSign u)`, in
`ThetaBand.annulus u`, on `range ThetaBand.outerCuff`, and in `ThetaBand.pants`, while avoiding
both self cuffs and the open external strip. -/
theorem corner_localization (u r : Bool) :
    ThetaBand.corner u r ∈ signedSheet (sheetSign u) ∧
      ThetaBand.corner u r ∈ ThetaBand.annulus u ∧
      ThetaBand.corner u r ∈ range ThetaBand.outerCuff ∧
      ThetaBand.corner u r ∈ ThetaBand.pants ∧
      (∀ b : Bool, ThetaBand.corner u r ∉ range (selfCuff b)) ∧
      ThetaBand.corner u r ∉ (externalStrip : Set RoundedBoundary) := by
  have hA : ThetaBand.corner u r ∈ ThetaBand.annulus u :=
    (ThetaBand.meets_annulus (ThetaBand.edge r, ThetaBand.level u) u).mpr rfl
  have hS := (thetaAnnulus_subset_signedSheet_and_disjoint_external u).1 hA
  have hE : ThetaBand.corner u r ∉ (externalStrip : Set RoundedBoundary) :=
    disjoint_left.mp (thetaAnnulus_subset_signedSheet_and_disjoint_external u).2.1 hA
  have hO : ThetaBand.corner u r ∈ range ThetaBand.outerCuff := by
    rw [ThetaBand.outerCuff_range]
    cases r
    · exact Or.inl (Or.inl (Or.inr ⟨ThetaBand.level u, rfl⟩))
    · exact Or.inr ⟨ThetaBand.level u, rfl⟩
  have hP : ThetaBand.corner u r ∈ ThetaBand.pants :=
    outerCuff_subset_pants_and_disjoint_self.1 hO
  have hns : ∀ b : Bool, ThetaBand.corner u r ∉ range (selfCuff b) := fun b ↦
    disjoint_left.mp (ThetaBand.outerCuff_disjoint_self b) hO
  exact ⟨hS, hA, hO, hP, hns, hE⟩

/-- Monotonicity of closed self collars in the collar width `δ`. -/
theorem closedSelfCollar_mono (b : Bool) {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    ThetaBand.closedSelfCollar b δ₁ ⊆ ThetaBand.closedSelfCollar b δ₂ :=
  image_mono (prod_mono_right (Icc_subset_Icc (neg_le_neg h) h))

/-- Every closed self collar `closedSelfCollar b δ` is compact, closed, contained in `selfStrip b`
(and hence in `signedSheet (sheetSign b)`), and contains `range (selfCuff b)` whenever `0 ≤ δ`. -/
theorem closedSelfCollar_properties (b : Bool) (δ : ℝ) :
    IsCompact (ThetaBand.closedSelfCollar b δ) ∧
      IsClosed (ThetaBand.closedSelfCollar b δ) ∧
      ThetaBand.closedSelfCollar b δ ⊆ (selfStrip b : Set RoundedBoundary) ∧
      (0 ≤ δ → range (selfCuff b) ⊆ ThetaBand.closedSelfCollar b δ) := by
  have hc : ContinuousOn (selfCuffCollar b) (univ ×ˢ Icc (-δ) δ) :=
    (selfCuffCollar b).toOpenPartialHomeomorph.continuousOn.mono
      (fun q _ ↦ selfCuffCollar_source b ▸ mem_univ q)
  have hcomp : IsCompact (ThetaBand.closedSelfCollar b δ) :=
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn hc
  have hsub : ThetaBand.closedSelfCollar b δ ⊆ (selfStrip b : Set RoundedBoundary) := by
    rintro _ ⟨q, -, rfl⟩
    exact (selfCuffCollar_target b) ▸ (selfCuffCollar b).map_source (by simp)
  have hself : 0 ≤ δ → range (selfCuff b) ⊆ ThetaBand.closedSelfCollar b δ := by
    rintro hδ _ ⟨u, rfl⟩
    exact ⟨(u, 0), ⟨mem_univ u, neg_nonpos.mpr hδ, hδ⟩, selfCuffCollar_zero b u⟩
  exact ⟨hcomp, hcomp.isClosed, hsub, hself⟩

/-- Closed self collars on opposite sheets are disjoint for all widths, and every closed self
collar is disjoint from `externalStrip` and `range externalCuff`. -/
theorem closedSelfCollar_disjoint_opposite_and_external (δ₁ δ₂ : ℝ) (b : Bool) :
    Disjoint (ThetaBand.closedSelfCollar true δ₁) (ThetaBand.closedSelfCollar false δ₂) ∧
      Disjoint (ThetaBand.closedSelfCollar b δ₁) (externalStrip : Set RoundedBoundary) ∧
      Disjoint (ThetaBand.closedSelfCollar b δ₁) (range externalCuff) := by
  have h1 := (closedSelfCollar_properties true δ₁).2.2.1
  have h2 := (closedSelfCollar_properties false δ₂).2.2.1
  have hb := (closedSelfCollar_properties b δ₁).2.2.1
  exact ⟨selfStrips_disjoint.mono h1 h2,
    (selfStrip_disjoint_externalStrip b).mono_left hb,
    (selfStrip_disjoint_externalStrip b).mono hb (range_threeCuffs_subset_strip 2)⟩

/-- `ThetaBand.bankCircle u` is injective on `Circle` (its first corner coordinate recovers the
angular parameter `z`). -/
theorem bankCircle_injective (u : Bool) : Function.Injective (ThetaBand.bankCircle u) := by
  intro z w h
  have hc := congrArg (fun q ↦ (ThetaBand.cornerCoordinates u q).1) h
  rw [ThetaBand.bank_coordinates, ThetaBand.bank_coordinates] at hc
  exact hc

/-- Fundamental algebraic and positivity identities of the diagonal corner-rounding profile
`ThetaBand.roundedOffset`. -/
theorem roundedOffset_identities (t : ℝ) :
    (ThetaBand.roundedOffset t).1 - (ThetaBand.roundedOffset t).2 = t ∧
      0 ≤ (ThetaBand.roundedOffset t).1 ∧ 0 ≤ (ThetaBand.roundedOffset t).2 := by
  have hdiff : (ThetaBand.roundedOffset t).1 - (ThetaBand.roundedOffset t).2 = t := by
    dsimp [ThetaBand.roundedOffset]
    ring
  have hnn : 0 ≤ (ThetaBand.roundedOffset t).1 ∧ 0 ≤ (ThetaBand.roundedOffset t).2 := by
    rcases le_or_gt 1 t with ht | ht
    · rw [ThetaBand.roundedOffset_bank ht]
      exact ⟨by linarith, le_rfl⟩
    · rcases le_or_gt t (-1) with ht' | ht'
      · rw [ThetaBand.roundedOffset_side ht']
        exact ⟨le_rfl, by linarith⟩
      · have hp := ThetaBand.roundedOffset_pos (abs_lt.mpr ⟨ht', ht⟩)
        exact ⟨hp.1.le, hp.2.le⟩
  exact ⟨hdiff, hnn.1, hnn.2⟩

/-- Strictly inside the rounding window `|t| < 1`, the sum of the two offset coordinates strictly
exceeds `|t|`. -/
theorem roundedOffset_sum_gt_abs {t : ℝ} (ht : |t| < 1) :
    |t| < (ThetaBand.roundedOffset t).1 + (ThetaBand.roundedOffset t).2 := by
  have hp := ThetaBand.roundedOffset_pos ht
  have hd := (roundedOffset_identities t).1
  rw [abs_lt]
  constructor <;> linarith

/-! ### Piecewise-Smooth Four-Arc Decomposition & Smooth Rounding (`ProductBarThetaRounding`) -/

/-- Each of the four piecewise-smooth cuff arcs is a closed embedding onto a compact subset of
`range ThetaBand.outerCuff` (hence of `ThetaBand.pants`), disjoint from both self cuffs. -/
theorem cuffArc_properties (i : Bool × Bool) :
    IsClosedEmbedding (ThetaBand.cuffArc i) ∧
      IsCompact (range (ThetaBand.cuffArc i)) ∧
      range (ThetaBand.cuffArc i) ⊆ range ThetaBand.outerCuff ∧
      range (ThetaBand.cuffArc i) ⊆ ThetaBand.pants ∧
      ∀ b : Bool, Disjoint (range (ThetaBand.cuffArc i)) (range (selfCuff b)) := by
  have hcl := (ThetaBand.cuffArc i).continuous.isClosedEmbedding
    (ThetaBand.cuffArc_isEmbedding i).injective
  have hcomp := isCompact_range (ThetaBand.cuffArc i).continuous
  have hsubO : range (ThetaBand.cuffArc i) ⊆ range ThetaBand.outerCuff := by
    rw [ThetaBand.cuffArc_cover]
    exact subset_iUnion (fun j ↦ range (ThetaBand.cuffArc j)) i
  have hsubP := hsubO.trans outerCuff_subset_pants_and_disjoint_self.1
  have hdisj : ∀ b : Bool, Disjoint (range (ThetaBand.cuffArc i)) (range (selfCuff b)) := fun b ↦
    (ThetaBand.outerCuff_disjoint_self b).mono_left hsubO
  exact ⟨hcl, hcomp, hsubO, hsubP, hdisj⟩

/-- Bundled smooth four-corner rounding strips from `ProductBarThetaCorners`. -/
structure RoundedCornerStripData where
  /-- Positive protected widths for the two closed self collars. -/
  collarWidth : Bool → ℝ
  /-- Positive angular scale at each of the four corners. -/
  cornerScale : Bool × Bool → ℝ
  /-- Smooth partial diffeomorphisms straightening each rounded corner arc. -/
  strip : Bool × Bool →
    PartialDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) (ℝ × ℝ) RoundedBoundary ∞
  collarWidth_pos : ∀ b, 0 < collarWidth b
  targets_disjoint : Pairwise (fun p q ↦ Disjoint (strip p).target (strip q).target)
  targets_avoid_collars :
    ∀ p b, Disjoint (strip p).target (ThetaBand.closedSelfCollar b (collarWidth b))
  scale_pos : ∀ p, 0 < cornerScale p
  rect_subset_source : ∀ p, Icc (-2 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1 ⊆ (strip p).source
  profile_spec : ∀ p, ∀ t ∈ Icc (-2 : ℝ) 2,
    ThetaBand.cornerCoordinates p.1 (strip p (t, 0)) =
      ThetaBand.cornerAngles p.1 p.2
        (cornerScale p * (ThetaBand.roundedOffset t).1,
          cornerScale p * (ThetaBand.roundedOffset t).2)
  bank_spec : ∀ p, ∀ t ∈ Icc (1 : ℝ) 2,
    ThetaBand.cornerCoordinates p.1 (strip p (t, 0)) =
      ThetaBand.cornerAngles p.1 p.2 (cornerScale p * t, 0)
  side_spec : ∀ p, ∀ t ∈ Icc (-2 : ℝ) (-1),
    ThetaBand.cornerCoordinates p.1 (strip p (t, 0)) =
      ThetaBand.cornerAngles p.1 p.2 (0, cornerScale p * (-t))

/-- Existence of `RoundedCornerStripData`. -/
theorem exists_roundedCornerStripData : Nonempty RoundedCornerStripData := by
  obtain ⟨δ, a, e, hδ, hdisj, hcoll, hspec⟩ := ThetaBand.exists_four_roundedCornerStrips
  exact ⟨{
    collarWidth := δ
    cornerScale := a
    strip := e
    collarWidth_pos := hδ
    targets_disjoint := hdisj
    targets_avoid_collars := hcoll
    scale_pos := fun p ↦ (hspec p).1
    rect_subset_source := fun p ↦ (hspec p).2.1
    profile_spec := fun p ↦ (hspec p).2.2.1
    bank_spec := fun p ↦ (hspec p).2.2.2.1
    side_spec := fun p ↦ (hspec p).2.2.2.2
  }⟩

/-- Bundled smooth embedded immersed rounded outer cuff relative to closed positive-width self
collars from `ProductBarThetaRounding`. -/
structure SmoothRoundedOuterCuffData where
  /-- Positive protected widths for the two closed self collars. -/
  collarWidth : Bool → ℝ
  /-- Pairwise disjoint open corner neighborhoods avoiding both closed self collars. -/
  cornerNbhd : Bool × Bool → Opens RoundedBoundary
  /-- Smoothly parametrized, embedded, immersed rounded outer cuff. -/
  curve : C(Circle, RoundedBoundary)
  collarWidth_pos : ∀ b, 0 < collarWidth b
  corner_mem : ∀ p, ThetaBand.corner p.1 p.2 ∈ cornerNbhd p
  nbhd_disjoint : Pairwise (fun p q ↦ Disjoint (cornerNbhd p : Set RoundedBoundary) (cornerNbhd q))
  nbhd_avoid_collars :
    ∀ p b, Disjoint (cornerNbhd p : Set RoundedBoundary)
      (ThetaBand.closedSelfCollar b (collarWidth b))
  curve_isEmbedding : IsEmbedding curve
  curve_smooth : ContMDiff (𝓡 1) (𝓡 2) ∞ curve
  curve_immersive : ∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡 2) curve z)
  /-- Ambient isotopy from `ThetaBand.outerCuff` to `curve`. -/
  isotopy : ThetaBand.outerCuff.Homotopy curve
  /-- At every time `t`, the slice is an embedding agreeing with `outerCuff` outside the four
  corner neighborhoods and avoiding both closed self collars. -/
  isotopy_spec : ∀ t : I,
    IsEmbedding (fun z ↦ isotopy (t, z)) ∧
      range (fun z ↦ isotopy (t, z)) \ (⋃ p, (cornerNbhd p : Set RoundedBoundary)) =
        range ThetaBand.outerCuff \ (⋃ p, (cornerNbhd p : Set RoundedBoundary)) ∧
      ∀ b, Disjoint (range (fun z ↦ isotopy (t, z)))
        (ThetaBand.closedSelfCollar b (collarWidth b))

/-- Existence of `SmoothRoundedOuterCuffData`. -/
theorem exists_smoothRoundedOuterCuffData : Nonempty SmoothRoundedOuterCuffData := by
  obtain ⟨δ, U, d, hδ, hU, hdisj, hcoll, hemb, hreg, himm, H, hH⟩ :=
    ThetaBand.exists_smooth_outerCuff
  exact ⟨{
    collarWidth := δ
    cornerNbhd := U
    curve := d
    collarWidth_pos := hδ
    corner_mem := hU
    nbhd_disjoint := hdisj
    nbhd_avoid_collars := hcoll
    curve_isEmbedding := hemb
    curve_smooth := hreg
    curve_immersive := himm
    isotopy := H
    isotopy_spec := hH
  }⟩

namespace SmoothRoundedOuterCuffData

/-- Uniform positive collar width `min (collarWidth true) (collarWidth false)`. -/
def uniformWidth (S : SmoothRoundedOuterCuffData) : ℝ :=
  min (S.collarWidth true) (S.collarWidth false)

theorem uniformWidth_pos (S : SmoothRoundedOuterCuffData) : 0 < S.uniformWidth :=
  lt_min (S.collarWidth_pos true) (S.collarWidth_pos false)

/-- The smooth rounded outer cuff is a closed embedding onto a compact path-connected circle,
agrees with `ThetaBand.outerCuff` outside the four corner neighborhoods, and is disjoint from
both closed self collars (and hence from both marked self cuffs). -/
theorem curve_topology_and_disjointness (S : SmoothRoundedOuterCuffData) :
    IsClosedEmbedding S.curve ∧
      IsCompact (range S.curve) ∧
      IsPathConnected (range S.curve) ∧
      range S.curve \ (⋃ p, (S.cornerNbhd p : Set RoundedBoundary)) =
        range ThetaBand.outerCuff \ (⋃ p, (S.cornerNbhd p : Set RoundedBoundary)) ∧
      (∀ b : Bool, Disjoint (range S.curve) (ThetaBand.closedSelfCollar b (S.collarWidth b))) ∧
      (∀ b : Bool, Disjoint (range S.curve) (range (selfCuff b))) := by
  have hcl := S.curve.continuous.isClosedEmbedding S.curve_isEmbedding.injective
  have hcomp := isCompact_range S.curve.continuous
  have hpc : IsPathConnected (range S.curve) := by
    rw [← image_univ]
    exact (isPathConnected_iff_pathConnectedSpace.mpr inferInstance).image S.curve.continuous
  have h1 := S.isotopy_spec 1
  have hEq : (fun z : Circle ↦ S.isotopy (1, z)) = S.curve :=
    funext fun z ↦ S.isotopy.map_one_left z
  have hagree : range S.curve \ (⋃ p, (S.cornerNbhd p : Set RoundedBoundary)) =
      range ThetaBand.outerCuff \ (⋃ p, (S.cornerNbhd p : Set RoundedBoundary)) := by
    simpa only [hEq] using h1.2.1
  have hcoll : ∀ b, Disjoint (range S.curve) (ThetaBand.closedSelfCollar b (S.collarWidth b)) :=
    fun b ↦ by simpa only [hEq] using h1.2.2 b
  have hself : ∀ b, Disjoint (range S.curve) (range (selfCuff b)) := fun b ↦
    (hcoll b).mono_right ((closedSelfCollar_properties b (S.collarWidth b)).2.2.2
      (S.collarWidth_pos b).le)
  exact ⟨hcl, hcomp, hpc, hagree, hcoll, hself⟩

/-- At every isotopy time `t ∈ I`, the slice `z ↦ S.isotopy (t, z)` avoids the uniform closed
self collars and both marked self cuffs. -/
theorem isotopy_avoids_uniform_collars (S : SmoothRoundedOuterCuffData) (t : I) (b : Bool) :
    Disjoint (range (fun z ↦ S.isotopy (t, z))) (ThetaBand.closedSelfCollar b S.uniformWidth) ∧
      Disjoint (range (fun z ↦ S.isotopy (t, z))) (range (selfCuff b)) := by
  have hle : S.uniformWidth ≤ S.collarWidth b := by
    cases b
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hdisj := (S.isotopy_spec t).2.2 b
  refine ⟨hdisj.mono_right (closedSelfCollar_mono b hle),
    hdisj.mono_right ((closedSelfCollar_properties b (S.collarWidth b)).2.2.2
      (S.collarWidth_pos b).le)⟩

/-- The isotopy trace of the angular basepoint `1 : Circle`, connecting `ThetaBand.outerBase`
to `S.curve 1` on `RoundedBoundary`. -/
def basepointTrace (S : SmoothRoundedOuterCuffData) : Path ThetaBand.outerBase (S.curve 1) where
  toFun t := S.isotopy (t, 1)
  continuous_toFun := S.isotopy.continuous.comp (continuous_id.prodMk continuous_const)
  source' := (S.isotopy.map_zero_left 1).trans outerCuff_one_eq_outerBase
  target' := S.isotopy.map_one_left 1

/-- Composite basing path on `RoundedBoundary` from `selfCuff true 1` to `S.curve 1`. -/
def accessPath (S : SmoothRoundedOuterCuffData) : Path (selfCuff true 1) (S.curve 1) :=
  ThetaBand.cuffAccess.trans S.basepointTrace

/-- The smooth rounded outer cuff viewed as a based loop at `S.curve 1`. -/
def curveLoop (S : SmoothRoundedOuterCuffData) : Path (S.curve 1) (S.curve 1) :=
  Circle.expLoop.map S.curve.continuous

/-- Fundamental rounding-to-sweep square homotopy on `RoundedBoundary`:
`outerPath · basepointTrace ≃ basepointTrace · curveLoop`. -/
theorem outerPath_homotopic_curveLoop (S : SmoothRoundedOuterCuffData) :
    (ThetaBand.outerPath.trans S.basepointTrace).Homotopic
      (S.basepointTrace.trans S.curveLoop) := by
  let sq : C(I × I, RoundedBoundary) :=
    ⟨fun p ↦ S.isotopy (p.2, Circle.expLoop p.1),
      S.isotopy.continuous.comp
        (continuous_snd.prodMk (Circle.expLoop.continuous.comp continuous_fst))⟩
  exact homotopic_of_square sq ThetaBand.outerPath S.basepointTrace S.basepointTrace S.curveLoop
    (fun t ↦ ((S.isotopy.map_zero_left (Circle.expLoop t)).trans
      (outerCuff_expLoop_eq_outerPath t)).symm)
    (fun t ↦ (congrArg (fun u ↦ S.isotopy (t, u)) Circle.expLoop.target).symm)
    (fun t ↦ (congrArg (fun u ↦ S.isotopy (t, u)) Circle.expLoop.source).symm)
    (fun t ↦ (S.isotopy.map_one_left (Circle.expLoop t)).symm)

/-- Bridge theorem unifying `ProductBarThetaRounding` and `ProductBarThetaSweep`:
the smooth rounded outer cuff `S.curveLoop`, based at `selfCuff true 1` via `S.accessPath`,
is homotopic on `RoundedBoundary` to `thetaSpineLoop` (hence equals the difference word
`self₀ · (bridge · self₁ · bridge⁻¹)⁻¹` in `PathGroup RoundedBoundary (selfCuff true 1)`). -/
theorem pathClass_curveLoop_eq_thetaSpine (S : SmoothRoundedOuterCuffData) :
    pathClass ((S.accessPath.trans S.curveLoop).trans S.accessPath.symm) =
        pathClass thetaSpineLoop ∧
      pathClass ((S.accessPath.trans S.curveLoop).trans S.accessPath.symm) =
        pathClass (selfBoundaryLoop true) *
          (pathClass ((thetaBridge.trans (selfBoundaryLoop false)).trans thetaBridge.symm))⁻¹ := by
  have h1 : pathClass ((S.accessPath.trans S.curveLoop).trans S.accessPath.symm) =
      pathClass thetaSpineLoop := by
    rw [← pathClass_outerPath_eq_thetaSpineLoop]
    apply pathClass_eq
    have hsq := S.outerPath_homotopic_curveLoop
    rw [← Path.Homotopic.Quotient.eq] at hsq ⊢
    simp only [accessPath, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm] at hsq ⊢
    rw [Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk ThetaBand.cuffAccess),
      ← hsq,
      Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk ThetaBand.cuffAccess),
      Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk ThetaBand.outerPath),
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk S.basepointTrace),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc]
  exact ⟨h1, h1.trans pathClass_thetaSpineLoop_factorization⟩

/-- Pushing the smooth rounded outer cuff and its rounding isotopy into `roundedInterior` at
the common half-depth `roundedCoreHalfDepth`:
1. `pushToDepth.comp S.curve` is a closed embedding of `Circle` into `roundedInterior`;
2. every isotopy slice pushed to depth is embedded and disjoint from both pushed closed self
   collars (hence from both `range (selfCuffAtDepth b)`);
3. the pushed smooth rounded cuff loop represents the exact pushed `thetaSpineLoop` class in
   `PathGroup roundedInterior (selfCuffAtDepth true 0)`. -/
theorem pushToDepth_smooth_outerCuff_package (S : SmoothRoundedOuterCuffData) :
    let h0 : pushToDepth (selfCuff true 1) = selfCuffAtDepth true 0 := by
      simpa using pushToDepth_selfCuff_expLoop true 0
    IsEmbedding (pushToDepth.comp S.curve) ∧
      (∀ t : I, IsEmbedding (fun z ↦ pushToDepth (S.isotopy (t, z))) ∧
        ∀ b : Bool,
          Disjoint (range (fun z ↦ pushToDepth (S.isotopy (t, z))))
            (pushToDepth '' ThetaBand.closedSelfCollar b (S.collarWidth b)) ∧
          Disjoint (range (fun z ↦ pushToDepth (S.isotopy (t, z))))
            (range (selfCuffAtDepth b))) ∧
      pathClass ((((S.accessPath.trans S.curveLoop).trans S.accessPath.symm).map
          pushToDepth.continuous).cast h0.symm h0.symm) =
        pathClass ((thetaSpineLoop.map pushToDepth.continuous).cast h0.symm h0.symm) := by
  intro h0
  refine ⟨pushToDepth_isEmbedding.comp S.curve_isEmbedding, fun t ↦ ?_, ?_⟩
  · refine ⟨pushToDepth_isEmbedding.comp (S.isotopy_spec t).1, fun b ↦ ⟨?_, ?_⟩⟩
    · refine disjoint_left.mpr ?_
      rintro _ ⟨z, rfl⟩ ⟨q, hq, hEq⟩
      exact disjoint_left.mp ((S.isotopy_spec t).2.2 b) ⟨z, (pushToDepth_injective hEq).symm⟩ hq
    · refine disjoint_left.mpr ?_
      rintro _ ⟨z, rfl⟩ ⟨s, hs⟩
      rw [← pushToDepth_selfCuff_expLoop b s] at hs
      have hEq := pushToDepth_injective hs
      exact disjoint_left.mp (S.isotopy_avoids_uniform_collars t b).2 ⟨z, hEq.symm⟩ ⟨_, rfl⟩
  · apply pathClass_eq
    have hbd : ((S.accessPath.trans S.curveLoop).trans S.accessPath.symm).Homotopic
        thetaSpineLoop := by
      have hpc := S.pathClass_curveLoop_eq_thetaSpine.1
      have hq := congrArg (fun g : PathGroup RoundedBoundary (selfCuff true 1) ↦
        FundamentalGroup.toPath (MulOpposite.unop g)) hpc
      exact Path.Homotopic.Quotient.eq.mp hq
    exact homotopic_cast (hbd.map pushToDepth) h0.symm h0.symm

end SmoothRoundedOuterCuffData

/-! ### Section 4 Bundled Package -/

/-- Unified package for Section 4 (`ProductBarThetaCorners`, `ProductBarThetaRounding`):
four distinct localized corners, closed self collar properties, piecewise-smooth four-arc cover,
smooth four-corner rounding strips, smooth embedded immersed outer cuff with ambient isotopy,
and surface/depth-pushed theta-spine word realization. -/
structure ProductBarThetaRoundingPackage where
  /-- Exact cardinality `4` of the corner set. -/
  fourCorners :
    Nat.card (range (fun p : Bool × Bool ↦ ThetaBand.corner p.1 p.2)) = 4
  /-- Four piecewise-smooth embedded arcs covering `range ThetaBand.outerCuff`. -/
  fourArcCover :
    (∀ i : Bool × Bool, IsClosedEmbedding (ThetaBand.cuffArc i)) ∧
      range ThetaBand.outerCuff = ⋃ i, range (ThetaBand.cuffArc i)
  /-- Disjoint smooth four-corner rounding strips retaining exact angular coordinates. -/
  cornerStrips : RoundedCornerStripData
  /-- Smooth embedded immersed rounded outer cuff and ambient isotopy. -/
  smoothCuff : SmoothRoundedOuterCuffData
  /-- Surface-word and difference-word identity for the smooth rounded outer cuff. -/
  smoothSurfaceWord :
    pathClass ((smoothCuff.accessPath.trans smoothCuff.curveLoop).trans
        smoothCuff.accessPath.symm) = pathClass thetaSpineLoop ∧
      pathClass ((smoothCuff.accessPath.trans smoothCuff.curveLoop).trans
        smoothCuff.accessPath.symm) =
        pathClass (selfBoundaryLoop true) *
          (pathClass ((thetaBridge.trans (selfBoundaryLoop false)).trans thetaBridge.symm))⁻¹

/-- Canonical instance of `ProductBarThetaRoundingPackage` assembled from leaves 13–14. -/
def canonicalProductBarThetaRoundingPackage : ProductBarThetaRoundingPackage :=
  let S := Classical.choice exists_smoothRoundedOuterCuffData
  {
    fourCorners := corner_card_four
    fourArcCover := ⟨fun i ↦ (cuffArc_properties i).1, ThetaBand.cuffArc_cover⟩
    cornerStrips := Classical.choice exists_roundedCornerStripData
    smoothCuff := S
    smoothSurfaceWord := S.pathClass_curveLoop_eq_thetaSpine
  }

end ThetaRounding

/-! ## Section 5: Master Product-Bar Theta-Rounding Unifying Assembly -/

section MasterAssembly

/-- Top-level unifying assembly bundling all four pillars across all 14
`Paper.Manifold.ProductBar*` leaf modules:
- Pillar 1 (`coreRadius`): `ProductBarTorus`, `ProductBarCore`, `ProductBarPuncture`,
  `ProductBarSmoothRadius`;
- Pillar 2 (`cuffGeometry`): `ProductBarCut`, `ProductBarExternal`, `ProductBarSelf`,
  `ProductBarBasedCuffs`, `ProductBarExternalBasedCuff`;
- Pillar 3 (`thetaSweep`): `ProductBarThetaBand`, `ProductBarThetaOuter`, `ProductBarThetaSweep`;
- Pillar 4 (`thetaRounding`): `ProductBarThetaCorners`, `ProductBarThetaRounding`. -/
structure ProductBarThetaRoundingMasterAssembly where
  /-- Pillar 1: punctured torus, compact rounded core, puncture commutator, radial opening. -/
  coreRadius : ProductBarCoreRadiusPackage
  /-- Pillar 2: cut-torus comparison, three-cuff collars, orientations, based free presentation. -/
  cuffGeometry : ProductBarCuffGeometryPackage
  /-- Pillar 3: compact theta pants, outer cuff, IVT external crossing, surface sweep. -/
  thetaSweep : ProductBarThetaSweepPackage
  /-- Pillar 4: four corners, closed self collars, corner strips, smooth rounded outer cuff. -/
  thetaRounding : ProductBarThetaRoundingPackage

/-- Canonical instance of `ProductBarThetaRoundingMasterAssembly` unifying all 14 leaves. -/
def canonicalProductBarThetaRoundingMasterAssembly : ProductBarThetaRoundingMasterAssembly where
  coreRadius := canonicalProductBarCoreRadiusPackage
  cuffGeometry := canonicalProductBarCuffGeometryPackage
  thetaSweep := canonicalProductBarThetaSweepPackage
  thetaRounding := canonicalProductBarThetaRoundingPackage

/-- **Punctured Torus to Rounded Core & Three-Cuff Free Presentation:**
Combines modules 1–9: the compact smooth 3-manifold with boundary `roundedCore` has interior
homeomorphic to `puncturedTorus × ℝ`, smooth radial opening `collapseRadius` mapping
`(√(1/2), √2) ↦ (0, √2)` while fixing both cutting circles, smooth sheet-exchange and
self-cuff-exchange involutions on `RoundedBoundary`, and a joint three-cuff based presentation
at the common collar half-depth `1/2` where the two self cuffs generate `FreeGroup (Fin 2)` and
the external cuff realizes the nontrivial commutator `⁅x₀, x₁⁆`. -/
theorem master_puncturedTorus_to_roundedCore_equivalence :
    IsCompact roundedCore ∧
      (collapseRadius (Real.sqrt (1 / 2)) 1 '' Ioo (Real.sqrt (1 / 2)) (Real.sqrt 2) =
        Ioo 0 (Real.sqrt 2)) ∧
      (∀ (b : Bool) (u : Circle), boundaryDiagonalInvol (selfCuff b u) = selfCuff (!b) u) ∧
      (∀ u : Circle, boundaryVerticalFlip (externalCuff u) = externalCuff u) ∧
      ∃ P : ThreeCuffBasedFreePresentation,
        P.externalClass = ⁅P.selfTrueClass, P.selfFalseClass⁆ ∧
        Subgroup.closure ({P.selfTrueClass, P.selfFalseClass} :
          Set (PathGroup roundedInterior roundedBase)) = ⊤ ∧
        P.externalClass ≠ 1 := by
  let M := canonicalProductBarThetaRoundingMasterAssembly
  refine ⟨M.coreRadius.coreCompact, M.coreRadius.cutRadialSpec.1,
    boundaryDiagonalInvol_selfCuff, boundaryVerticalFlip_externalCuff,
    M.cuffGeometry.basedPresentation,
    M.cuffGeometry.basedPresentation.external_eq_commutator,
    M.cuffGeometry.basedPresentation.self_classes_generate_top,
    M.cuffGeometry.basedPresentation.all_three_nontrivial_and_distinct.2.2.1⟩

/-- **Boundary Decomposition, Three-Cuff Collars & Theta-Band Localization:**
Combines the boundary topology across `ProductBarCore`, `ProductBarExternal`, `ProductBarSelf`,
`ProductBarThetaBand`, `ProductBarThetaOuter`, and `ProductBarThetaCorners`:
1. `RoundedBoundary` partitions into `signedSheet 1`, `signedSheet (-1)`, and `range externalCuff`;
2. the three cuff strips (`selfStrip true`, `selfStrip false`, `externalStrip`) are pairwise
   disjoint open neighborhoods containing the three smooth embedded cuffs;
3. each theta annulus lies in its signed sheet, contains its self cuff, and misses `externalStrip`;
4. every vertical fiber of the theta band crosses `range externalCuff` at an interior time;
5. all four corners lie on `range outerCuff` in their respective sheets and avoid both self cuffs
   and `externalStrip`. -/
theorem master_boundary_decomposition_and_collars :
    (∀ p : RoundedBoundary,
      p ∈ (signedSheet 1 : Set RoundedBoundary) ∨
        p ∈ (signedSheet (-1) : Set RoundedBoundary) ∨
        p ∈ range externalCuff) ∧
    Pairwise (fun i j : Fin 3 ↦
      Disjoint (threeCuffStrips i : Set RoundedBoundary) (threeCuffStrips j)) ∧
    (∀ u : Bool,
      range (selfCuff u) ⊆ ThetaBand.annulus u ∧
        ThetaBand.annulus u ⊆ (signedSheet (sheetSign u) : Set RoundedBoundary) ∧
        Disjoint (ThetaBand.annulus u) (externalStrip : Set RoundedBoundary)) ∧
    (∀ s : ThetaBand.Width,
      ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ ThetaBand.point (s, t) ∈ range externalCuff) ∧
    (∀ u r : Bool,
      ThetaBand.corner u r ∈ signedSheet (sheetSign u) ∧
        ThetaBand.corner u r ∈ range ThetaBand.outerCuff ∧
        (∀ b : Bool, ThetaBand.corner u r ∉ range (selfCuff b)) ∧
        ThetaBand.corner u r ∉ (externalStrip : Set RoundedBoundary)) := by
  refine ⟨roundedBoundary_trichotomy, threeCuffStrips_pairwise_disjoint, fun u ↦ ?_,
    thetaBand_crosses_externalCuff, fun u r ↦ ?_⟩
  · exact ⟨(range_selfCuff_subset_thetaAnnulus_and_pants u).1,
      (thetaAnnulus_subset_signedSheet_and_disjoint_external u).1,
      (thetaAnnulus_subset_signedSheet_and_disjoint_external u).2.1⟩
  · have hc := corner_localization u r
    exact ⟨hc.1, hc.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩

/-- **Combined Product-Bar Theta-Rounding Theorem:**
Combines the 14 `ProductBar*` modules: constructs the joint three-cuff based free-group
presentation at common half-depth `1/2`, the compact path-connected theta pants with quotient
gluing, the four disjoint smooth corner-rounding strips, and a smooth embedded immersed rounded
outer cuff `S.curve` isotopic to `ThetaBand.outerCuff` relative to the complement of the four
corner neighborhoods, avoiding closed positive-width self collars throughout the isotopy (both on
`RoundedBoundary` and pushed into `roundedInterior` at `roundedCoreHalfDepth`), and realizing the
theta-spine difference word `self₀ · (bridge · self₁ · bridge⁻¹)⁻¹` on both `RoundedBoundary` and
`roundedInterior`. -/
theorem master_theta_rounding_end_to_end :
    let h0 : pushToDepth (selfCuff true 1) = selfCuffAtDepth true 0 := by
      simpa using pushToDepth_selfCuff_expLoop true 0
    ∃ (P : ThreeCuffBasedFreePresentation) (C : RoundedCornerStripData)
      (S : SmoothRoundedOuterCuffData),
      P.externalClass = ⁅P.selfTrueClass, P.selfFalseClass⁆ ∧
      (∀ p, 0 < C.cornerScale p) ∧
      IsCompact ThetaBand.pants ∧ IsPathConnected ThetaBand.pants ∧
      IsEmbedding S.curve ∧ ContMDiff (𝓡 1) (𝓡 2) ∞ S.curve ∧
      (∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡 2) S.curve z)) ∧
      (∀ t : I, ∀ b : Bool,
        Disjoint (range (fun z ↦ S.isotopy (t, z)))
          (ThetaBand.closedSelfCollar b (S.collarWidth b)) ∧
        Disjoint (range (fun z ↦ pushToDepth (S.isotopy (t, z))))
          (range (selfCuffAtDepth b))) ∧
      pathClass ((S.accessPath.trans S.curveLoop).trans S.accessPath.symm) =
        pathClass (selfBoundaryLoop true) *
          (pathClass ((thetaBridge.trans (selfBoundaryLoop false)).trans thetaBridge.symm))⁻¹ ∧
      pathClass ((((S.accessPath.trans S.curveLoop).trans S.accessPath.symm).map
          pushToDepth.continuous).cast h0.symm h0.symm) =
        pathClass ((thetaSpineLoop.map pushToDepth.continuous).cast h0.symm h0.symm) := by
  intro h0
  let M := canonicalProductBarThetaRoundingMasterAssembly
  let P := M.cuffGeometry.basedPresentation
  let C := M.thetaRounding.cornerStrips
  let S := M.thetaRounding.smoothCuff
  have hpush := S.pushToDepth_smooth_outerCuff_package
  refine ⟨P, C, S, P.external_eq_commutator, C.scale_pos,
    M.thetaSweep.pantsTopology.1, M.thetaSweep.pantsTopology.2.2,
    S.curve_isEmbedding, S.curve_smooth, S.curve_immersive,
    fun t b ↦ ⟨(S.isotopy_spec t).2.2 b, (hpush.2.1 t).2 b |>.2⟩,
    S.pathClass_curveLoop_eq_thetaSpine.2, hpush.2.2⟩

end MasterAssembly

end ExoticS4.Paper.Manifold.ProductBarThetaRoundingAssembly
