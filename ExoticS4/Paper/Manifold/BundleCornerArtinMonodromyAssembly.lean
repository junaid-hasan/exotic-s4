/-
Paper X, Sections 2.1 & 2.3 (Bundle, Corner & Artin Monodromy Assembly):
Unifying the four-holed sphere bundle over the pair of pants, its smooth manifold and base
projection structure, block transitions and monodromy conjugation laws, the monomial corner-filling
block and contracting disc, corner meridian radius shrinking, outer and C-node enclosing circles,
punctured-fiber Artin meridians and van Kampen fiber generation, node basing and base-circle
comparisons, and the three planar Artin braid and enclosing-word comparisons across all 15
`Paper.Manifold` bundle/corner/Artin leaf modules.
-/
module

public import ExoticS4.Paper.Manifold.Bundle
public import ExoticS4.Paper.Manifold.BundleLoops
public import ExoticS4.Paper.Manifold.Corner
public import ExoticS4.Paper.Manifold.CornerLoops
public import ExoticS4.Paper.Manifold.CornerMeridian
public import ExoticS4.Paper.Manifold.OuterMeridian
public import ExoticS4.Paper.Manifold.ArtinLoops
public import ExoticS4.Paper.Manifold.ArtinComparison
public import ExoticS4.Paper.Manifold.ArtinBraidP
public import ExoticS4.Paper.Manifold.ArtinNodeWord
public import ExoticS4.Paper.Manifold.FiberMeridians
public import ExoticS4.Paper.Manifold.FiberGeneration
public import ExoticS4.Paper.Manifold.NodeBasing
public import ExoticS4.Paper.Manifold.NodeCircle
public import ExoticS4.Paper.Manifold.TransportLoops

/-!
# Bundle, Corner & Artin Monodromy Assembly (Paper X, §§2.1 & 2.3)

This assembly combines 15 `Paper.Manifold` bundle, corner-filling, punctured-fiber,
node-basing, and planar Artin comparison modules into four geometric-topological packages and a
combined monodromy interface for Paper X, Sections 2.1 and 2.3 (l.467–535, 732–745):

1. **Section 1 — Four-Holed Sphere Bundle & Corner-Filling Disc Package
   (`BundleCornerDiscPackage`)**:
   Unifies `Bundle`, `BundleLoops`, `Corner`, `CornerLoops`, `CornerMeridian`, and `OuterMeridian`.
   Establishes homeomorphism/bijection/support geometry of `halfTwist`, `fullTwist`, and `pw`,
   computes `BundleSpace.proj` on charts, fiber paths, and base loops, proves `PathGroup`
   functoriality (`pathGroupMap`) and fiber-kernel localization under `proj`, develops quantitative
   monomial chart bounds for `fillMap`/`fillInv` and contracting-disc corner-slope algebra in
   `OSpace`, generalizes `CornerMeridian` radius shrinking to arbitrary radii in `(0, 1/8]`, and
   proves that the radius-6 outer enclosing circle (`p q y`) commutes with both `loopB` and
   `loopC`, while the stationary `C`-node circle (`q y`) commutes with `loopC`.

2. **Section 2 — Punctured-Fiber Meridians & Fiber Generation Package
   (`FiberMeridiansGenerationPackage`)**:
   Unifies `FiberMeridians` and `FiberGeneration` (bridged to `BundleLoops`, `ArtinLoops`, and
   `OuterMeridian`). Establishes pairwise disjointness and twist-zone localization of the three
   Artin meridian circles, constructs the fiber inclusion homomorphism `fiberToBundleHom` and its
   pushforward `fiberToOSpaceHom`, lifts `fiberMeridians_generate` into `PathGroup` and identifies
   the exact image subgroups `⟨p, q, y⟩` inside `BundleSpace` and `OSpace`, and proves monodromy
   normality of the fiber subgroup under both `b` and `x₅`.

3. **Section 3 — Node Basing, Node Circle & Transport Loops Package
   (`NodeBasingTransportPackage`)**:
   Unifies `TransportLoops`, `NodeBasing`, and `NodeCircle` (bridged to `CornerLoops` and
   `CornerMeridian`). Develops the full `basedLoop` conjugation isomorphism on `PathGroup`,
   proves general inner-disc basepoint invariance for `nodeLoop`, packages the simultaneous chart
   identification of `bundleQ` and `loopX7` along the shared corner approach `cornerApproachInO`,
   derives all equivalent path-homotopy and group-theoretic forms of the corner relation `x₇ = q⁻²`
   in `OSpace`, and deduces the corner commutators `[q², y] = 1` and `[q³ y, p] = 1` together with
   the exact elimination `x₅ = (q³ y)⁻¹`.

4. **Section 4 — Planar Artin Loops, Braid Comparison & Artin Node Word Package
   (`PlanarArtinBraidPackage`)**:
   Unifies `ArtinLoops`, `ArtinComparison`, `ArtinBraidP`, and `ArtinNodeWord` (bridged to
   `OuterMeridian`). Analyzes the four star-convex slit planes partitioning `ℝ \ {-1, 1, 3}`,
   piecewise-linear `nodeRamp` bounds, and all three planar Artin comparisons (`σ₁(q) ≃ p`,
   `σ₁(p) ≃ p q p⁻¹`, `σ₂²(τ_y) τ_y⁻¹ ≃ q y`), derives the complete monodromy action table of `b`,
   `b²`, `x₅`, and `x₇` on `{p, q, y, p q, q y, p q y}` including `Commute x₇ q` prior to corner
   filling, proves the A-end fixed-hole transport identity in `BundleSpace` and `OSpace`, and
   computes abelianization factorizations.

5. **Section 5 — Master Bundle, Corner & Artin Monodromy Unifying Assembly
   (`BundleCornerArtinMonodromyMasterAssembly`)**:
   Combines all four section packages with the complete group-theoretic presentations
   `BundleMonodromyPresentation` and `OSpaceMonodromyPresentation` (including marked-subgroup
   collapse `⟨p, q, y, b, x₅, x₇⟩ = ⟨p, q, y, b⟩` and `FundamentalGroup` equivalents via
   `pathGroupEquiv`) and proves three combined theorems across the 15 modules.
-/

set_option autoImplicit false

open Set Topology TopologicalSpace Metric
open ExoticS4.KnotBar
open scoped Manifold ContDiff unitInterval

@[expose] public noncomputable section

namespace ExoticS4.Paper.Manifold.BundleCornerArtinMonodromyAssembly

/-! ## Section 1: Four-Holed Sphere Bundle & Corner-Filling Disc Package -/

section BundleCornerDisc

/-! ### Functoriality of `PathGroup` -/

/-- Functorial group homomorphism induced on path-order fundamental groups by a continuous map. -/
def pathGroupMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) : PathGroup X x →* PathGroup Y (f x) where
  toFun g := MulOpposite.op (FundamentalGroup.map f x g.unop)
  map_one' := by simp
  map_mul' a b := by
    simp only [MulOpposite.unop_mul, map_mul, MulOpposite.op_mul]

/-- Evaluating `pathGroupMap` on a `pathClass` maps the underlying loop by `f`. -/
@[simp]
theorem pathGroupMap_pathClass {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (γ : Path x x) :
    pathGroupMap f x (pathClass γ) = pathClass (γ.map f.continuous) := rfl

/-- Every element of `PathGroup X x` is represented by an explicit based loop `u : Path x x`. -/
theorem pathClass_surjective {X : Type*} [TopologicalSpace X] {x : X} :
    Function.Surjective (@pathClass X _ x) := fun g ↦ by
  induction g using MulOpposite.rec' with | h g =>
  obtain ⟨u, hu⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  refine ⟨u, ?_⟩
  change MulOpposite.op (FundamentalGroup.fromPath ⟦u⟧) = MulOpposite.op g
  rw [hu]

/-- `pathGroupMap` preserves the identity map. -/
theorem pathGroupMap_id {X : Type*} [TopologicalSpace X] (x : X) :
    pathGroupMap (ContinuousMap.id X) x = MonoidHom.id (PathGroup X x) := by
  ext g
  obtain ⟨u, rfl⟩ := pathClass_surjective g
  change pathClass (u.map continuous_id) = pathClass u
  simp

/-- `pathGroupMap` respects composition of continuous maps. -/
theorem pathGroupMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (x : X) :
    pathGroupMap (g.comp f) x = (pathGroupMap g (f x)).comp (pathGroupMap f x) := by
  ext a
  obtain ⟨u, rfl⟩ := pathClass_surjective a
  change pathClass (u.map (g.comp f).continuous) =
    pathClass ((u.map f.continuous).map g.continuous)
  rw [Path.map_map]

/-- Helper converting a path-level conjugation homotopy `a · b ≃ b · c` into `PathGroup`. -/
theorem pathClass_conj_eq {X : Type*} [TopologicalSpace X] {x : X}
    {a b c : Path x x} (h : (a.trans b).Homotopic (b.trans c)) :
    (pathClass b)⁻¹ * pathClass a * pathClass b = pathClass c :=
  pathClass_conj h

/-- Helper converting a path-level commutation homotopy `a · b ≃ b · a` into `Commute`. -/
theorem pathClass_commute {X : Type*} [TopologicalSpace X] {x : X}
    {a b : Path x x} (h : (a.trans b).Homotopic (b.trans a)) :
    Commute (pathClass a) (pathClass b) := by
  change pathClass a * pathClass b = pathClass b * pathClass a
  simpa only [pathClass_trans] using pathClass_eq h

/-- Induced homomorphism on path-order fundamental groups from `BundleSpace` into `OSpace`. -/
def bundleToOSpaceHom :
    PathGroup BundleSpace bundleBase →* PathGroup OSpace (bundleInclusion bundleBase) :=
  pathGroupMap bundleInclusion bundleBase

/-- Evaluating `bundleToOSpaceHom` on a bundle loop pushes it forward along `bundleInclusion`. -/
@[simp]
theorem bundleToOSpaceHom_pathClass (γ : Path bundleBase bundleBase) :
    bundleToOSpaceHom (pathClass γ) = pathClass (γ.map bundleInclusion.continuous) := rfl

/-! ### Punctures, Twist Diffeomorphisms & Support Geometry -/

/-- Exact membership criterion for the three finite fiber punctures `{-1, 1, 3}`. -/
theorem mem_punctures_iff {z : ℂ} : z ∈ punctures ↔ z = -1 ∨ z = 1 ∨ z = 3 := by
  simp [punctures]

/-- All three finite punctures lie on the real axis. -/
theorem punctures_im_eq_zero {z : ℂ} (hz : z ∈ punctures) : z.im = 0 := by
  rcases mem_punctures_iff.mp hz with rfl | rfl | rfl <;> simp

/-- Every complex number with nonzero imaginary part avoids all three finite punctures. -/
theorem notMem_punctures_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : z ∉ punctures :=
  fun h ↦ hz (punctures_im_eq_zero h)

/-- Every complex number strictly in the lower half-plane avoids all three punctures. -/
theorem notMem_punctures_of_im_neg {z : ℂ} (hz : z.im < 0) : z ∉ punctures :=
  notMem_punctures_of_im_ne_zero hz.ne

/-- Pairwise Euclidean distances among the three finite punctures `p = -1`, `q = 1`, `y = 3`. -/
theorem punctures_pairwise_norms :
    ‖(-1 : ℂ) - 1‖ = 2 ∧ ‖(1 : ℂ) - 3‖ = 2 ∧ ‖(-1 : ℂ) - 3‖ = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [show (-1 : ℂ) - 1 = (-2 : ℝ) by norm_num]
  · norm_num [show (1 : ℂ) - 3 = (-2 : ℝ) by norm_num]
  · norm_num [show (-1 : ℂ) - 3 = (-4 : ℝ) by norm_num]

/-- The puncture set `{-1, 1, 3}` has exact cardinality `3`. -/
theorem punctures_ncard : punctures.ncard = 3 := by
  have h13 : (1 : ℂ) ≠ 3 := by norm_num
  have hm11 : (-1 : ℂ) ≠ 1 := by norm_num
  have hm13 : (-1 : ℂ) ≠ 3 := by norm_num
  rw [punctures, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  · simp [h13]
  · simp [hm11, hm13]

/-- At angle parameter `0`, `halfTwist 0` is the identity on `ℂ`. -/
@[simp]
theorem halfTwist_zero (z : ℂ) : halfTwist 0 z = z := by
  simp [halfTwist, twist]

/-- At angle parameter `0`, `fullTwist 0` is the identity on `ℂ`. -/
@[simp]
theorem fullTwist_zero (z : ℂ) : fullTwist 0 z = z := by
  simp [fullTwist, twist]

/-- `halfTwist (-s)` is the left inverse of `halfTwist s`. -/
theorem halfTwist_neg_halfTwist (s : ℝ) (z : ℂ) : halfTwist (-s) (halfTwist s z) = z := by
  simpa [halfTwist, neg_mul] using twist_neg_twist 0 (s * Real.pi) twistProfile z

/-- `halfTwist s` is the left inverse of `halfTwist (-s)`. -/
theorem halfTwist_halfTwist_neg (s : ℝ) (z : ℂ) : halfTwist s (halfTwist (-s) z) = z := by
  simpa using halfTwist_neg_halfTwist (-s) z

/-- `fullTwist (-s)` is the left inverse of `fullTwist s`. -/
theorem fullTwist_neg_fullTwist (s : ℝ) (z : ℂ) : fullTwist (-s) (fullTwist s z) = z := by
  simpa [fullTwist, neg_mul] using twist_neg_twist 2 (s * (2 * Real.pi)) twistProfile z

/-- `fullTwist s` is the left inverse of `fullTwist (-s)`. -/
theorem fullTwist_fullTwist_neg (s : ℝ) (z : ℂ) : fullTwist s (fullTwist (-s) z) = z := by
  simpa using fullTwist_neg_fullTwist (-s) z

/-- `halfTwist s` is a self-homeomorphism of `ℂ`. -/
def halfTwistHomeomorph (s : ℝ) : ℂ ≃ₜ ℂ where
  toFun := halfTwist s
  invFun := halfTwist (-s)
  left_inv := halfTwist_neg_halfTwist s
  right_inv := halfTwist_halfTwist_neg s
  continuous_toFun := continuous_halfTwist s
  continuous_invFun := continuous_halfTwist (-s)

/-- `fullTwist s` is a self-homeomorphism of `ℂ`. -/
def fullTwistHomeomorph (s : ℝ) : ℂ ≃ₜ ℂ where
  toFun := fullTwist s
  invFun := fullTwist (-s)
  left_inv := fullTwist_neg_fullTwist s
  right_inv := fullTwist_fullTwist_neg s
  continuous_toFun := continuous_fullTwist s
  continuous_invFun := continuous_fullTwist (-s)

/-- `halfTwist s` preserves squared distance from `0`. -/
theorem normSq_halfTwist (s : ℝ) (z : ℂ) :
    Complex.normSq (halfTwist s z) = Complex.normSq z := by
  rw [halfTwist]
  simpa only [sub_zero] using normSq_twist_sub 0 (s * Real.pi) twistProfile z

/-- `fullTwist s` preserves squared distance from `2`. -/
theorem normSq_fullTwist_sub_two (s : ℝ) (z : ℂ) :
    Complex.normSq (fullTwist s z - 2) = Complex.normSq (z - 2) :=
  normSq_twist_sub 2 (s * (2 * Real.pi)) twistProfile z

/-- On the inner disc `|z| ≤ 3/2`, `halfTwist s` with `s = ±1` acts by negation `z ↦ -z`. -/
theorem halfTwist_of_inner {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℂ}
    (hz : Complex.normSq z ≤ (3 / 2 : ℝ) ^ 2) : halfTwist s z = -z := by
  rw [halfTwist, twistProfile, twist_of_le 0 _ twistProfile_lt (by simpa only [sub_zero] using hz),
    exp_sign_pi hs]
  ring

/-- On the inner disc `|z| ≤ 3/2`, `halfTwist 1` is an involution. -/
theorem halfTwist_involutive_of_inner {z : ℂ} (hz : Complex.normSq z ≤ (3 / 2 : ℝ) ^ 2) :
    halfTwist 1 (halfTwist 1 z) = z := by
  rw [halfTwist_of_inner (.inl rfl) hz, halfTwist_of_inner (.inl rfl) (by simpa using hz), neg_neg]

/-- The support of `halfTwist s` lies inside the open disc `{z | |z|² < 4}`. -/
theorem halfTwist_support_subset (s : ℝ) {z : ℂ} (hz : halfTwist s z ≠ z) :
    Complex.normSq z < 4 := by
  by_contra h
  push Not at h
  exact hz (halfTwist_of_outer s (by simpa only [sub_zero] using show (2 : ℝ) ^ 2 ≤ _ by linarith))

/-- For `s = ±1`, the support of `fullTwist s` lies strictly in the open annulus
`(3/2)² < |z - 2|² < 4`. -/
theorem fullTwist_support_subset {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℂ}
    (hz : fullTwist s z ≠ z) :
    (3 / 2 : ℝ) ^ 2 < Complex.normSq (z - 2) ∧ Complex.normSq (z - 2) < 4 := by
  constructor
  · by_contra h
    push Not at h
    exact hz (fullTwist_of_inner s hs h)
  · by_contra h
    push Not at h
    exact hz (fullTwist_of_outer s (by linarith))

/-- Every point within distance `1/2` of `p = -1` is fixed by `fullTwist s`. -/
theorem fullTwist_eq_self_near_p (s : ℝ) {z : ℂ} (hz : ‖z - (-1 : ℂ)‖ ≤ 1 / 2) :
    fullTwist s z = z := by
  apply fullTwist_of_outer s
  have htri := dist_triangle (-1 : ℂ) z 2
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev (-1 : ℂ) z] at htri
  have h12 : ‖(-1 : ℂ) - 2‖ = 3 := by
    norm_num [show (-1 : ℂ) - 2 = (-3 : ℝ) by norm_num]
  rw [h12] at htri
  have hge : (5 / 2 : ℝ) ≤ ‖z - 2‖ := by linarith
  rw [Complex.normSq_eq_norm_sq]
  nlinarith

/-- Every point within distance `1/2` of `y = 3` is fixed by `halfTwist s`. -/
theorem halfTwist_eq_self_near_y (s : ℝ) {z : ℂ} (hz : ‖z - 3‖ ≤ 1 / 2) :
    halfTwist s z = z := by
  apply halfTwist_of_outer s
  have htri := dist_triangle (3 : ℂ) z 0
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev (3 : ℂ) z, sub_zero] at htri
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  rw [h3] at htri
  have hge : (5 / 2 : ℝ) ≤ ‖z - 0‖ := by linarith
  rw [Complex.normSq_eq_norm_sq]
  nlinarith

/-- `halfTwist s` (`s = ±1`) restricts to a self-homeomorphism of the punctured fiber
`puncturesᶜ`. -/
def halfTwistFiberHomeomorph {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ↥(puncturesᶜ : Set ℂ) ≃ₜ ↥(puncturesᶜ : Set ℂ) where
  toFun z := ⟨halfTwist s z.val, halfTwist_notMem hs z.property⟩
  invFun z := ⟨halfTwist (-s) z.val,
    halfTwist_notMem (by rcases hs with rfl | rfl <;> simp) z.property⟩
  left_inv z := Subtype.ext (halfTwist_neg_halfTwist s z.val)
  right_inv z := Subtype.ext (halfTwist_halfTwist_neg s z.val)
  continuous_toFun := ((continuous_halfTwist s).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_halfTwist (-s)).comp continuous_subtypeVal).subtype_mk _

/-- `fullTwist s` (`s = ±1`) restricts to a self-homeomorphism of the punctured fiber
`puncturesᶜ`. -/
def fullTwistFiberHomeomorph {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ↥(puncturesᶜ : Set ℂ) ≃ₜ ↥(puncturesᶜ : Set ℂ) where
  toFun z := ⟨fullTwist s z.val, fullTwist_notMem hs z.property⟩
  invFun z := ⟨fullTwist (-s) z.val,
    fullTwist_notMem (by rcases hs with rfl | rfl <;> simp) z.property⟩
  left_inv z := Subtype.ext (fullTwist_neg_fullTwist s z.val)
  right_inv z := Subtype.ext (fullTwist_fullTwist_neg s z.val)
  continuous_toFun := ((continuous_fullTwist s).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_fullTwist (-s)).comp continuous_subtypeVal).subtype_mk _

/-! ### Base Charts, Projection & Bundle Monodromy in `PathGroup` -/

/-- Neither base chart contains `0`. -/
theorem zero_notMem_baseA_baseB : (0 : ℂ) ∉ baseA ∧ (0 : ℂ) ∉ baseB := by
  constructor <;> simp [baseA, baseB]

/-- Neither base chart contains `1` (combined form of `one_notMem_baseA`, `one_notMem_baseB`). -/
theorem one_notMem_baseA_baseB : (1 : ℂ) ∉ baseA ∧ (1 : ℂ) ∉ baseB :=
  ⟨one_notMem_baseA, one_notMem_baseB⟩

/-- The vertical line `Re w = 1/2` misses `baseB` entirely. -/
theorem notMem_baseB_of_re_eq_half {w : ℂ} (hw : w.re = 1 / 2) : w ∉ baseB :=
  fun h ↦ h.1 hw

/-- The transition `pw s w` is a bijection on `ℂ` for every base point `w` and sign `s`. -/
theorem pw_bijective (s : ℝ) (w : ℂ) : Function.Bijective (pw s w) :=
  ⟨Function.LeftInverse.injective (pw_neg_pw s w),
   Function.RightInverse.surjective
     (show Function.RightInverse (pw (-s) w) (pw s w) from
       fun f ↦ by simpa using pw_neg_pw (-s) w f)⟩

/-- At `s = 0`, the piecewise transition `pw 0 w` is the identity everywhere. -/
@[simp]
theorem pw_zero (w f : ℂ) : pw 0 w f = f := by
  unfold pw
  split_ifs <;> simp

/-- `BundleSpace.proj` recovers the base coordinate on `blockA`. -/
@[simp]
theorem proj_ptA {p : ℂ × ℂ} (hp : p ∈ blockA) : BundleSpace.proj (ptA p) = p.2 := by
  rw [ptA_of_mem hp]
  rfl

/-- `BundleSpace.proj` recovers the base coordinate on `blockB`. -/
@[simp]
theorem proj_ptB {p : ℂ × ℂ} (hp : p ∈ blockB) : BundleSpace.proj (ptB p) = p.2 := by
  rw [ptB_of_mem hp]
  rfl

/-- The bundle basepoint projects to `wUL = -1/4 + i/4`. -/
@[simp]
theorem proj_bundleBase : BundleSpace.proj bundleBase = wUL :=
  proj_ptA ⟨fiberBase_notMem, wUL_mem⟩

/-- Every fiber path `fibA γ hγ hw` projects constantly to `w`. -/
@[simp]
theorem proj_fibA {f f' : ℂ} (γ : Path f f') (hγ : ∀ s, γ s ∉ punctures) {w : ℂ}
    (hw : w ∈ baseA) (t : I) : BundleSpace.proj (fibA γ hγ hw t) = w :=
  proj_ptA ⟨hγ t, hw⟩

/-- Every fiber loop over `wUL` projects constantly to `wUL`. -/
@[simp]
theorem proj_fiberLoop (γ : Path fiberBase fiberBase) (hγ : ∀ s, γ s ∉ punctures) (t : I) :
    BundleSpace.proj (fiberLoop γ hγ t) = wUL :=
  proj_fibA γ hγ wUL_mem t

/-- Every first-chart base path projects to its underlying base path `β`. -/
@[simp]
theorem proj_basA {f : ℂ} (hf : f ∉ punctures) {w w' : ℂ} (β : Path w w')
    (hβ : ∀ t, β t ∈ baseA) (t : I) : BundleSpace.proj (basA hf β hβ t) = β t :=
  proj_ptA ⟨hf, hβ t⟩

/-- Every second-chart base path projects to its underlying base path `β`. -/
@[simp]
theorem proj_basB {f : ℂ} (hf : f ∉ punctures) {w w' : ℂ} (β : Path w w')
    (hβ : ∀ t, β t ∈ baseB) (hw : w.re ≠ 1 / 2 ∧ w.im ≠ 0) (hw' : w'.re ≠ 1 / 2 ∧ w'.im ≠ 0)
    (h : pw (-1) w f = f) (h' : pw (-1) w' f = f) (t : I) :
    BundleSpace.proj (basB hf β hβ hw hw' h h' t) = β t :=
  proj_ptB ⟨hf, hβ t⟩

/-- The bundle projection to the punctured plane `ℂ \ {0, 1}` as a continuous map. -/
def bundleProjToBase : C(BundleSpace, ↥({w : ℂ | w ≠ 0 ∧ w ≠ 1})) where
  toFun p := ⟨BundleSpace.proj p, by
    rw [← BundleSpace.range_proj]
    exact mem_range_self p⟩
  continuous_toFun := BundleSpace.continuous_proj.subtype_mk (fun p ↦ by
    rw [← BundleSpace.range_proj]
    exact mem_range_self p)

/-- The basepoint of the pair-of-pants base `ℂ \ {0, 1}`. -/
def basePoint : ↥({w : ℂ | w ≠ 0 ∧ w ≠ 1}) :=
  ⟨wUL, by
    constructor <;> intro h <;> have := congrArg Complex.re h <;> norm_num [wUL] at this⟩

/-- `bundleProjToBase` sends `bundleBase` to `basePoint`. -/
@[simp]
theorem bundleProjToBase_bundleBase : bundleProjToBase bundleBase = basePoint :=
  Subtype.ext proj_bundleBase

/-- The induced projection homomorphism on path-order fundamental groups. -/
def bundleProjHom : PathGroup BundleSpace bundleBase →*
    PathGroup ↥({w : ℂ | w ≠ 0 ∧ w ≠ 1}) (bundleProjToBase bundleBase) :=
  pathGroupMap bundleProjToBase bundleBase

/-- Every fiber loop lies in the kernel of the base-projection homomorphism `bundleProjHom`. -/
theorem bundleProjHom_fiberLoop (γ : Path fiberBase fiberBase) (hγ : ∀ s, γ s ∉ punctures) :
    bundleProjHom (pathClass (fiberLoop γ hγ)) = 1 := by
  rw [bundleProjHom, pathGroupMap_pathClass]
  have hEq : (fiberLoop γ hγ).map bundleProjToBase.continuous =
      Path.refl (bundleProjToBase bundleBase) := by
    ext t
    exact (proj_fiberLoop γ hγ t).trans proj_bundleBase.symm
  rw [hEq, pathClass_refl]

/-- The explicit triangular base loop around `B` (`w = 0`) in `ℂ`. -/
def baseLoopB : Path wUL wUL :=
  ((Path.segment wUL wLL).trans (Path.segment wLL wMid)).trans (Path.segment wMid wUL)

/-- The explicit triangular base loop around `C` (`w = 1`) in `ℂ`. -/
def baseLoopC : Path wUL wUL :=
  ((Path.segment wUL wLR).trans (Path.segment wLR wUR)).trans (Path.segment wUR wUL)

/-- `loopBAt` projects pointwise to `baseLoopB` in `ℂ`. -/
theorem proj_loopBAt {f : ℂ} (hf : f ∉ punctures) (h : halfTwist 1 f = f) (t : I) :
    BundleSpace.proj (loopBAt hf h t) = baseLoopB t := by
  simp only [loopBAt, baseLoopB, Path.trans_apply]
  split_ifs
  · exact proj_basB hf _ segB₁_mem _ _ _ _ _
  · exact proj_basA hf _ segB₂_mem _
  · exact proj_basA hf _ segB₃_mem _

/-- `loopCAt` projects pointwise to `baseLoopC` in `ℂ`. -/
theorem proj_loopCAt {f : ℂ} (hf : f ∉ punctures) (h : fullTwist 1 f = f) (t : I) :
    BundleSpace.proj (loopCAt hf h t) = baseLoopC t := by
  simp only [loopCAt, baseLoopC, Path.trans_apply]
  split_ifs
  · exact proj_basA hf _ segC₁_mem _
  · exact proj_basB hf _ segC₂_mem _ _ _ _ _
  · exact proj_basA hf _ segC₃_mem _

/-- `loopB` projects pointwise to `baseLoopB`, and `loopC` projects pointwise to `baseLoopC`. -/
theorem proj_loopB_and_loopC (t : I) :
    BundleSpace.proj (loopB t) = baseLoopB t ∧ BundleSpace.proj (loopC t) = baseLoopC t :=
  ⟨proj_loopBAt fiberBase_notMem (halfTwist_fiberBase 1) t,
   proj_loopCAt fiberBase_notMem (fullTwist_fiberBase 1) t⟩

/-- Group-level monodromy conjugation over `B`: `b⁻¹ · γ · b = σ₁(γ)` in `PathGroup`. -/
theorem pathClass_loopB_conj (γ : Path fiberBase fiberBase) (hγ : ∀ s, γ s ∉ punctures) :
    (pathClass loopB)⁻¹ * pathClass (fiberLoop γ hγ) * pathClass loopB =
      pathClass (fiberLoop
        (mapPath (continuous_halfTwist 1) (halfTwist_fiberBase 1) (halfTwist_fiberBase 1) γ)
        fun s ↦ halfTwist_notMem (.inl rfl) (hγ s)) :=
  pathClass_conj (loopB_conj γ hγ)

/-- Group-level monodromy conjugation over `C`: `x₅⁻¹ · γ · x₅ = σ₂²(γ)` in `PathGroup`. -/
theorem pathClass_loopC_conj (γ : Path fiberBase fiberBase) (hγ : ∀ s, γ s ∉ punctures) :
    (pathClass loopC)⁻¹ * pathClass (fiberLoop γ hγ) * pathClass loopC =
      pathClass (fiberLoop
        (mapPath (continuous_fullTwist 1) (fullTwist_fiberBase 1) (fullTwist_fiberBase 1) γ)
        fun s ↦ fullTwist_notMem (.inl rfl) (hγ s)) :=
  pathClass_conj (loopC_conj γ hγ)

/-- Any fiber loop fixed pointwise by `halfTwist 1` commutes with `loopB` in `PathGroup`. -/
theorem pathClass_fiberLoop_comm_loopB (γ : Path fiberBase fiberBase)
    (hγ : ∀ s, γ s ∉ punctures) (hfix : ∀ s, halfTwist 1 (γ s) = γ s) :
    Commute (pathClass (fiberLoop γ hγ)) (pathClass loopB) :=
  pathClass_commute (loopBAt_comm γ hγ hfix)

/-- Any fiber loop fixed pointwise by `fullTwist 1` commutes with `loopC` in `PathGroup`. -/
theorem pathClass_fiberLoop_comm_loopC (γ : Path fiberBase fiberBase)
    (hγ : ∀ s, γ s ∉ punctures) (hfix : ∀ s, fullTwist 1 (γ s) = γ s) :
    Commute (pathClass (fiberLoop γ hγ)) (pathClass loopC) :=
  pathClass_commute (loopCAt_comm γ hγ hfix)

/-! ### Corner-Filling Monomial Chart, Contracting Disc & Slope Algebra -/

/-- Exact norm formulas for the inverse monomial attaching chart `fillInv (α, β)`. -/
theorem fillInv_norms (q : ℂ × ℂ) :
    ‖(fillInv q).2 - 1‖ = ‖q.1‖ ∧ ‖(fillInv q).1 - 1‖ = ‖q.1‖ ^ 2 * ‖q.2‖ := by
  constructor
  · simp [fillInv]
  · simp [fillInv]

/-- Quantitative localization of `fillInv q` for every `q ∈ fillSet`: close to `(q, C) = (1, 1)`
and strictly inside the inner rigid disc `|f - 2| < 3/2` of `fullTwist`. -/
theorem fillInv_bounds_of_mem_fillSet {q : ℂ × ℂ} (hq : q ∈ fillSet) :
    ‖(fillInv q).2 - 1‖ < 1 / 4 ∧ ‖(fillInv q).1 - 1‖ < 1 / 8 ∧
      ‖(fillInv q).1 - 2‖ < 9 / 8 := by
  obtain ⟨hα, _, hβ'⟩ := hq
  obtain ⟨h2, h1⟩ := fillInv_norms q
  have hα0 : 0 ≤ ‖q.1‖ := norm_nonneg _
  have hβ0 : 0 ≤ ‖q.2‖ := norm_nonneg _
  have hlt1 : ‖(fillInv q).1 - 1‖ < 1 / 8 := by
    rw [h1]
    nlinarith
  refine ⟨by rw [h2]; exact hα, hlt1, ?_⟩
  have heq : (fillInv q).1 - 2 = ((fillInv q).1 - 1) - 1 := by ring
  rw [heq]
  have htri := norm_sub_le ((fillInv q).1 - 1) (1 : ℂ)
  rw [norm_one] at htri
  linarith

/-- On the punctured corner block (`q ∈ fillSet`, `q.1 ≠ 0`), `fillInv q` avoids all three fiber
punctures and both base punctures `0, 1`, and every bundle transition `pw s` is the identity. -/
theorem fillInv_puncture_and_transition_trivial {q : ℂ × ℂ} (hq : q ∈ fillSet) (hα : q.1 ≠ 0) :
    (fillInv q).1 ∉ punctures ∧ (fillInv q).2 ≠ 0 ∧ (fillInv q).2 ≠ 1 ∧
      (∀ s : ℝ, s = 1 ∨ s = -1 → pw s (fillInv q).2 (fillInv q).1 = (fillInv q).1) ∧
      (∀ s : ℝ, s = 1 ∨ s = -1 → fullTwist s (fillInv q).1 = (fillInv q).1) := by
  obtain ⟨hw, hf, hf2⟩ := fillInv_bounds_of_mem_fillSet hq
  have hne1 : (fillInv q).1 ≠ 1 := by
    intro h
    have hmul : q.1 ^ 2 * q.2 = 0 := by
      have := congrArg (fun z : ℂ ↦ z - 1) h
      simpa [fillInv] using this
    rcases mul_eq_zero.mp hmul with hq1 | hq2
    · exact hα (eq_zero_of_pow_eq_zero hq1)
    · have := hq.2.1
      rw [hq2, norm_zero] at this
      linarith
  have hfp : (fillInv q).1 ∉ punctures := by
    rintro (h | h | h)
    · rw [h] at hf; norm_num at hf
    · exact hne1 h
    · rw [h] at hf; norm_num at hf
  have hw0 : (fillInv q).2 ≠ 0 := by
    intro h
    rw [h] at hw
    norm_num at hw
  have hw1 : (fillInv q).2 ≠ 1 := by
    simpa [fillInv] using hα
  refine ⟨hfp, hw0, hw1, fun s hs ↦ pw_eq_self hs hw hf, fun s hs ↦ ?_⟩
  apply fullTwist_of_inner s hs
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg ((fillInv q).1 - 2)]

/-- Every point of the punctured corner block maps into `blockA ∪ blockB` under `fillInv`. -/
theorem fillInv_mem_blockA_or_blockB {q : ℂ × ℂ} (hq : q ∈ fillSet) (hα : q.1 ≠ 0) :
    fillInv q ∈ (blockA : Set (ℂ × ℂ)) ∨ fillInv q ∈ (blockB : Set (ℂ × ℂ)) := by
  obtain ⟨hfp, hw0, hw1, _, _⟩ := fillInv_puncture_and_transition_trivial hq hα
  have hbase : (fillInv q).2 ∈ baseA ∪ baseB := by
    rw [baseA_union_baseB]
    exact ⟨hw0, hw1⟩
  rcases hbase with hA | hB
  · exact .inl ⟨hfp, hA⟩
  · exact .inr ⟨hfp, hB⟩

/-- Every loop in the contracting `α`-disc `fillSlice β hβ` represents `1` in `PathGroup OSpace`. -/
theorem pathClass_fillSlice_eq_one (β : ℂ) (hβ : 1 / 2 < ‖β‖ ∧ ‖β‖ < 2)
    {a : Metric.ball (0 : ℂ) (1 / 4)} (γ : Path a a) :
    pathClass (γ.map (fillSlice β hβ).continuous) = 1 :=
  (pathClass_eq (fillSlice_nullhomotopic β hβ γ)).trans pathClass_refl

/-- In `PathGroup OSpace`, only the annular factor contributes to `fillProductLoop`. -/
theorem pathClass_fillProductLoop_eq_annular {a : Metric.ball (0 : ℂ) (1 / 4)} {b : FillAnnulus}
    (δ : Path a a) (γ : Path b b) :
    pathClass (fillProductLoop δ γ) = pathClass (fillProductLoop (Path.refl a) γ) :=
  pathClass_eq (fillProductLoop_homotopic δ γ)

/-- Multiplicative form of the local corner-slope relation: the diagonal `(δ, γ⁻²)` times the
square of the annular loop `(refl, γ)` is trivial in `PathGroup OSpace`. -/
theorem fillProductLoop_corner_mul_eq_one {a : Metric.ball (0 : ℂ) (1 / 4)} {b : FillAnnulus}
    (δ : Path a a) (γ : Path b b) :
    pathClass (fillProductLoop δ (γ.trans γ).symm) *
      pathClass (fillProductLoop (Path.refl a) γ) ^ 2 = 1 := by
  rw [fillProductLoop_corner_relation δ γ, inv_mul_cancel]

/-- The local corner-slope diagonal `(δ, γ⁻²)` commutes with the annular generator `(refl, γ)`. -/
theorem fillProductLoop_corner_commute {a : Metric.ball (0 : ℂ) (1 / 4)} {b : FillAnnulus}
    (δ : Path a a) (γ : Path b b) :
    Commute (pathClass (fillProductLoop δ (γ.trans γ).symm))
      (pathClass (fillProductLoop (Path.refl a) γ)) := by
  rw [fillProductLoop_corner_relation δ γ]
  exact ((Commute.refl _).pow_left 2).inv_left

/-! ### Arbitrary-Radius `q`-Meridian Homotopy & Outer / C-Node Centrality -/

/-- Linear radius interpolation of `radiusQMeridian` between two radii `r₁` and `r₂`. -/
def radiusSegmentMotion (r₁ r₂ : ℝ) (t : I) : Path fiberBase fiberBase :=
  radiusQMeridian (Path.segment r₁ r₂ t)

/-- Joint continuity of `radiusSegmentMotion r₁ r₂`. -/
theorem continuous_radiusSegmentMotion (r₁ r₂ : ℝ) :
    Continuous (fun p : I × I ↦ radiusSegmentMotion r₁ r₂ p.1 p.2) := by
  apply Continuous.comp (f := fun p : I × I ↦ (Path.segment r₁ r₂ p.1, p.2))
    continuous_radiusQMeridian
  exact ((Path.segment r₁ r₂).continuous.comp continuous_fst).prodMk continuous_snd

/-- Linear interpolation between radii in `(0, 1/8]` remains in `(0, 1/8]`. -/
theorem radiusSegment_mem {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁' : r₁ ≤ 1 / 8)
    (h₂ : 0 < r₂) (h₂' : r₂ ≤ 1 / 8) (t : I) :
    Path.segment r₁ r₂ t ∈ Ioc (0 : ℝ) (1 / 8) :=
  (convex_Ioc (0 : ℝ) (1 / 8)).lineMap_mem ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ t.property

/-- Any two positive radii `r₁, r₂ ∈ (0, 1/8]` yield homotopic based `q`-meridians in
`BundleSpace`, generalizing `bundleQ_homotopic_smallMeridian` from `1/8 ↦ 1/64`. -/
theorem radiusQMeridian_homotopic {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁' : r₁ ≤ 1 / 8)
    (h₂ : 0 < r₂) (h₂' : r₂ ≤ 1 / 8) :
    (fiberLoop (radiusQMeridian r₁) (radiusQMeridian_notMem h₁ h₁')).Homotopic
      (fiberLoop (radiusQMeridian r₂) (radiusQMeridian_notMem h₂ h₂')) := by
  simpa only [radiusSegmentMotion, Path.source, Path.target] using
    fiberLoop_homotopic_of_family (radiusSegmentMotion r₁ r₂)
      (continuous_radiusSegmentMotion r₁ r₂)
      (fun t ↦ radiusQMeridian_notMem
        (radiusSegment_mem h₁ h₁' h₂ h₂' t).1 (radiusSegment_mem h₁ h₁' h₂ h₂' t).2)

/-- For any positive radius `r ≤ 1/8`, the radius-`r` `q`-meridian equals `pathClass bundleQ` in
`PathGroup BundleSpace bundleBase`. -/
theorem pathClass_radiusQMeridian_eq_bundleQ {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 8) :
    pathClass (fiberLoop (radiusQMeridian r) (radiusQMeridian_notMem hr hr')) =
      pathClass bundleQ := by
  have h := radiusQMeridian_homotopic hr hr' (by norm_num : (0 : ℝ) < 1 / 8) (le_refl _)
  have heq : fiberLoop (radiusQMeridian (1 / 8))
      (radiusQMeridian_notMem (by norm_num) (le_refl _)) = bundleQ := by
    ext t
    change ptA (radiusQMeridian (1 / 8) t, wUL) = ptA (artinQ t, wUL)
    rw [radiusQMeridian_eighth]
  rw [heq] at h
  exact pathClass_eq h

/-- The outer meridian tail from `3i` to `6i` stays strictly outside both twist discs (`|z| ≥ 3`
and `|z - 2| ≥ √13 > 2`). -/
theorem outerMeridianTail_outer_both (t : I) :
    (2 : ℝ) ^ 2 ≤ Complex.normSq (outerMeridianTail t - 0) ∧
      (2 : ℝ) ^ 2 ≤ Complex.normSq (outerMeridianTail t - 2) := by
  have hre : (outerMeridianTail t).re = 0 := by
    rw [outerMeridianTail, segment_re]
    norm_num [fiberBase, outerMeridianTop, meridianTop, Complex.mul_re]
  have him : 3 ≤ (outerMeridianTail t).im := by
    rw [outerMeridianTail, segment_im]
    norm_num [fiberBase, outerMeridianTop, meridianTop, Complex.mul_im]
    linarith [t.property.1]
  constructor
  · rw [sub_zero, Complex.normSq_apply, hre]
    nlinarith
  · rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, Complex.re_ofNat,
      Complex.im_ofNat]
    nlinarith

/-- The radius-6 enclosing circle stays strictly outside both twist discs (`|z| = 6 ≥ 2` and
`|z - 2| ≥ 4 ≥ 2`). -/
theorem enclosingCircle_outer_both (t : I) :
    (2 : ℝ) ^ 2 ≤ Complex.normSq (enclosingCircle t - 0) ∧
      (2 : ℝ) ^ 2 ≤ Complex.normSq (enclosingCircle t - 2) := by
  have h6 : ‖enclosingCircle t‖ = 6 := norm_enclosingCircle t
  constructor
  · rw [sub_zero, Complex.normSq_eq_norm_sq, h6]
    norm_num
  · have htri := norm_sub_norm_le (enclosingCircle t) (2 : ℂ)
    rw [h6, show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
    rw [Complex.normSq_eq_norm_sq]
    nlinarith

/-- The based outer enclosing loop `basedLoop outerMeridianTail enclosingCircle` is fixed pointwise
by BOTH `halfTwist 1` and `fullTwist 1`. -/
theorem basedOuterEnclosing_fixed_by_both_twists (t : I) :
    halfTwist 1 (basedLoop outerMeridianTail enclosingCircle t) =
      basedLoop outerMeridianTail enclosingCircle t ∧
    fullTwist 1 (basedLoop outerMeridianTail enclosingCircle t) =
      basedLoop outerMeridianTail enclosingCircle t := by
  constructor
  · exact basedLoop_mem (S := {f | halfTwist 1 f = f}) outerMeridianTail enclosingCircle
      (fun s ↦ halfTwist_of_outer 1 (outerMeridianTail_outer_both s).1)
      (fun s ↦ halfTwist_of_outer 1 (enclosingCircle_outer_both s).1) t
  · exact basedLoop_mem (S := {f | fullTwist 1 f = f}) outerMeridianTail enclosingCircle
      (fun s ↦ fullTwist_of_outer 1 (outerMeridianTail_outer_both s).2)
      (fun s ↦ fullTwist_of_outer 1 (enclosingCircle_outer_both s).2) t

/-- Pointwise identification of `bundleEnclosingCircle` as a `fiberLoop`. -/
theorem bundleEnclosingCircle_eq_fiberLoop :
    bundleEnclosingCircle =
      fiberLoop (basedLoop outerMeridianTail enclosingCircle)
        (basedLoop_mem (S := puncturesᶜ) outerMeridianTail enclosingCircle
          outerMeridianTail_notMem enclosingCircle_notMem) :=
  (fibA_basedLoop outerMeridianTail enclosingCircle outerMeridianTail_notMem
    enclosingCircle_notMem wUL_mem).symm

/-- **Cross-Leaf Centrality of the Outer Enclosing Circle**: `bundleEnclosingCircle` commutes
with BOTH `loopB` and `loopC` in `BundleSpace` (bridging `OuterMeridian` and `BundleLoops`). -/
theorem bundleEnclosingCircle_comm_loopB_and_loopC :
    (bundleEnclosingCircle.trans loopB).Homotopic (loopB.trans bundleEnclosingCircle) ∧
      (bundleEnclosingCircle.trans loopC).Homotopic (loopC.trans bundleEnclosingCircle) := by
  rw [bundleEnclosingCircle_eq_fiberLoop]
  refine ⟨?_, ?_⟩
  · exact loopBAt_comm _ _ (fun s ↦ (basedOuterEnclosing_fixed_by_both_twists s).1)
  · exact loopCAt_comm _ _ (fun s ↦ (basedOuterEnclosing_fixed_by_both_twists s).2)

/-- The enclosing word `p * q * y` (and its inverse, the positive outer meridian `z`) commutes with
both base loops `b` and `x₅` in `PathGroup BundleSpace bundleBase`. -/
theorem pathClass_pqy_comm_loopB_and_loopC :
    Commute (pathClass bundleP * pathClass bundleQ * pathClass bundleY) (pathClass loopB) ∧
      Commute (pathClass bundleP * pathClass bundleQ * pathClass bundleY) (pathClass loopC) ∧
      Commute (pathClass bundleEnclosingCircle.symm) (pathClass loopB) ∧
      Commute (pathClass bundleEnclosingCircle.symm) (pathClass loopC) := by
  have henc : pathClass bundleEnclosingCircle =
      pathClass bundleP * pathClass bundleQ * pathClass bundleY := by
    simpa only [pathClass_trans] using pathClass_eq bundleEnclosingCircle_homotopic
  have hB : Commute (pathClass bundleEnclosingCircle) (pathClass loopB) :=
    pathClass_commute bundleEnclosingCircle_comm_loopB_and_loopC.1
  have hC : Commute (pathClass bundleEnclosingCircle) (pathClass loopC) :=
    pathClass_commute bundleEnclosingCircle_comm_loopB_and_loopC.2
  rw [henc] at hB hC
  refine ⟨hB, hC, ?_, ?_⟩
  · rw [pathClass_outerMeridian]; exact hB.inv_left
  · rw [pathClass_outerMeridian]; exact hC.inv_left

/-- The stationary `C`-node circle lies at constant radius `9/4 > 2` around `2`, hence strictly
outside the `fullTwist` disc. -/
theorem cNodeCircle_outerC (t : I) :
    (2 : ℝ) ^ 2 ≤ Complex.normSq (cNodeCircle t - 2) := by
  rw [cNodeCircle_apply, add_sub_cancel_left, Complex.normSq_eq_norm_sq, norm_mul, norm_mul,
    Complex.norm_I, Circle.norm_coe, mul_one, mul_one]
  norm_num

/-- The upper approach `cNodeCircleTail` stays at `Im z ≥ 9/4 > 2`, hence strictly outside the
`fullTwist` disc around `2`. -/
theorem cNodeCircleTail_outerC (t : I) :
    (2 : ℝ) ^ 2 ≤ Complex.normSq (cNodeCircleTail t - 2) := by
  have him : 9 / 4 ≤ (cNodeCircleTail t).im := cNodeCircleTail_im t
  rw [Complex.normSq_apply, Complex.sub_im, Complex.im_ofNat, sub_zero]
  nlinarith

/-- The based stationary `C`-node loop is fixed pointwise by `fullTwist 1`. -/
theorem basedCNodeCircle_fixed_by_fullTwist (t : I) :
    fullTwist 1 (basedLoop cNodeCircleTail cNodeCircle t) =
      basedLoop cNodeCircleTail cNodeCircle t :=
  basedLoop_mem (S := {f | fullTwist 1 f = f}) cNodeCircleTail cNodeCircle
    (fun s ↦ fullTwist_of_outer 1 (cNodeCircleTail_outerC s))
    (fun s ↦ fullTwist_of_outer 1 (cNodeCircle_outerC s)) t

/-- **Cross-Leaf Centrality of `q · y` under `loopC`**: combining `cNodeCircle_basing`
(`OuterMeridian`) with `loopCAt_comm` (`BundleLoops`) proves that `q * y` commutes with `x₅`
in `PathGroup BundleSpace bundleBase`. -/
theorem pathClass_qy_comm_loopC :
    Commute (pathClass bundleQ * pathClass bundleY) (pathClass loopC) := by
  have hcomm : Commute
      (pathClass (basedLoop (fibA cNodeCircleTail cNodeCircleTail_notMem wUL_mem)
        (fibA cNodeCircle cNodeCircle_notMem wUL_mem)))
      (pathClass loopC) := by
    rw [← fibA_basedLoop cNodeCircleTail cNodeCircle cNodeCircleTail_notMem cNodeCircle_notMem
      wUL_mem]
    exact pathClass_commute (loopCAt_comm _ _ basedCNodeCircle_fixed_by_fullTwist)
  have hbase : pathClass (basedLoop (fibA cNodeCircleTail cNodeCircleTail_notMem wUL_mem)
      (fibA cNodeCircle cNodeCircle_notMem wUL_mem)) =
      pathClass bundleQ * pathClass bundleY :=
    (pathClass_eq cNodeCircle_basing).trans (pathClass_trans bundleQ bundleY)
  rwa [hbase] at hcomm

/-! ### Section 1 Bundled Package -/

/-- Bundled Section 1 package unifying `Bundle`, `BundleLoops`, `Corner`, `CornerLoops`,
`CornerMeridian`, and `OuterMeridian`: smooth 4-manifold bundle & corner filling, twist
homeomorphisms, exact base projection, triviality of transitions on the corner block,
contracting-disc slope algebra, arbitrary-radius `q`-meridian invariance, and outer / `C`-node
monodromy centralities. -/
structure BundleCornerDiscPackage where
  /-- The half-twist self-homeomorphism family of `ℂ`. -/
  halfTwistEquiv : ℝ → (ℂ ≃ₜ ℂ)
  /-- The full-twist self-homeomorphism family of `ℂ`. -/
  fullTwistEquiv : ℝ → (ℂ ≃ₜ ℂ)
  /-- Induced base-projection homomorphism on `PathGroup`. -/
  projHom : PathGroup BundleSpace bundleBase →*
    PathGroup ↥({w : ℂ | w ≠ 0 ∧ w ≠ 1}) (bundleProjToBase bundleBase)
  /-- Induced corner-inclusion homomorphism `PathGroup BundleSpace →* PathGroup OSpace`. -/
  inclusionHom : PathGroup BundleSpace bundleBase →* PathGroup OSpace (bundleInclusion bundleBase)
  /-- The base charts `baseA` and `baseB` cover the pair of pants `ℂ \ {0, 1}`. -/
  baseCover : baseA ∪ baseB = {w : ℂ | w ≠ 0 ∧ w ≠ 1}
  /-- Exact range of the bundle projection `BundleSpace.proj`. -/
  projRange : range BundleSpace.proj = {w : ℂ | w ≠ 0 ∧ w ≠ 1}
  /-- Every fiber loop lies in the kernel of `projHom`. -/
  fiberInProjKer : ∀ (γ : Path fiberBase fiberBase) (hγ : ∀ s, γ s ∉ punctures),
    projHom (pathClass (fiberLoop γ hγ)) = 1
  /-- Monodromy conjugation laws over `B` and `C` in `PathGroup BundleSpace bundleBase`. -/
  monodromyConj :
    (∀ (γ : Path fiberBase fiberBase) (hγ : ∀ s, γ s ∉ punctures),
      (pathClass loopB)⁻¹ * pathClass (fiberLoop γ hγ) * pathClass loopB =
        pathClass (fiberLoop
          (mapPath (continuous_halfTwist 1) (halfTwist_fiberBase 1) (halfTwist_fiberBase 1) γ)
          fun s ↦ halfTwist_notMem (.inl rfl) (hγ s))) ∧
    (∀ (γ : Path fiberBase fiberBase) (hγ : ∀ s, γ s ∉ punctures),
      (pathClass loopC)⁻¹ * pathClass (fiberLoop γ hγ) * pathClass loopC =
        pathClass (fiberLoop
          (mapPath (continuous_fullTwist 1) (fullTwist_fiberBase 1) (fullTwist_fiberBase 1) γ)
          fun s ↦ fullTwist_notMem (.inl rfl) (hγ s)))
  /-- Bundle transitions are trivial on the entire punctured corner attaching region. -/
  cornerTransitionTrivial : ∀ {q : ℂ × ℂ}, q ∈ fillSet → q.1 ≠ 0 →
    (fillInv q).1 ∉ punctures ∧
      (∀ s : ℝ, s = 1 ∨ s = -1 → pw s (fillInv q).2 (fillInv q).1 = (fillInv q).1)
  /-- Every loop in a contracting disc `fillSlice β hβ` is trivial in `PathGroup OSpace`. -/
  contractingDiscTrivial : ∀ (β : ℂ) (hβ : 1 / 2 < ‖β‖ ∧ ‖β‖ < 2)
    (a : Metric.ball (0 : ℂ) (1 / 4)) (γ : Path a a),
    pathClass (γ.map (fillSlice β hβ).continuous) = 1
  /-- Local corner-slope identity in `PathGroup OSpace`. -/
  localCornerSlope : ∀ {a : Metric.ball (0 : ℂ) (1 / 4)} {b : FillAnnulus}
    (δ : Path a a) (γ : Path b b),
    pathClass (fillProductLoop δ (γ.trans γ).symm) *
      pathClass (fillProductLoop (Path.refl a) γ) ^ 2 = 1
  /-- Global identification of `bundleQ` with the corner annular loop in `OSpace`. -/
  cornerQMatch :
    inclusionHom (pathClass bundleQ) = pathClass cornerBasedLocalQ
  /-- Outer meridian word and centrality of `p q y` (under `b`, `x₅`) and `q y` (under `x₅`). -/
  outerAndNodeCentrality :
    pathClass bundleEnclosingCircle.symm =
      (pathClass bundleP * pathClass bundleQ * pathClass bundleY)⁻¹ ∧
    Commute (pathClass bundleP * pathClass bundleQ * pathClass bundleY) (pathClass loopB) ∧
    Commute (pathClass bundleP * pathClass bundleQ * pathClass bundleY) (pathClass loopC) ∧
    Commute (pathClass bundleQ * pathClass bundleY) (pathClass loopC)

/-- Canonical instance of `BundleCornerDiscPackage` assembled from leaves 1–6. -/
def canonicalBundleCornerDiscPackage : BundleCornerDiscPackage where
  halfTwistEquiv := halfTwistHomeomorph
  fullTwistEquiv := fullTwistHomeomorph
  projHom := bundleProjHom
  inclusionHom := bundleToOSpaceHom
  baseCover := baseA_union_baseB
  projRange := BundleSpace.range_proj
  fiberInProjKer := bundleProjHom_fiberLoop
  monodromyConj := ⟨pathClass_loopB_conj, pathClass_loopC_conj⟩
  cornerTransitionTrivial := fun hq hα ↦
    let h := fillInv_puncture_and_transition_trivial hq hα
    ⟨h.1, h.2.2.2.1⟩
  contractingDiscTrivial := fun β hβ _ γ ↦ pathClass_fillSlice_eq_one β hβ γ
  localCornerSlope := fun δ γ ↦ fillProductLoop_corner_mul_eq_one δ γ
  cornerQMatch := bundleQ_cornerLocalQ_class
  outerAndNodeCentrality :=
    ⟨pathClass_outerMeridian,
     pathClass_pqy_comm_loopB_and_loopC.1,
     pathClass_pqy_comm_loopB_and_loopC.2.1,
     pathClass_qy_comm_loopC⟩

end BundleCornerDisc

/-! ## Section 2: Punctured-Fiber Meridians & Fiber Generation Package -/

section FiberMeridiansGeneration

/-! ### Pairwise Disjointness & Twist-Zone Localization of the Three Artin Meridians -/

/-- Exact coordinates of the three meridian tops `p, q, y`. -/
theorem meridianTop_coords :
    meridianTop (-1) = (-1 : ℂ) + Complex.I / 8 ∧
      meridianTop 1 = (1 : ℂ) + Complex.I / 8 ∧
      meridianTop 3 = (3 : ℂ) + Complex.I / 8 := by
  simp [meridianTop]

/-- Any two radius-`1/8` meridian circles whose centers are at distance `≥ 1/2` are disjoint. -/
theorem disjoint_meridianCircle_of_dist {c d : ℝ} (hcd : (1 / 2 : ℝ) ≤ |c - d|) :
    Disjoint (range (meridianCircle c)) (range (meridianCircle d)) := by
  rw [Set.disjoint_left]
  rintro z ⟨s, rfl⟩ ⟨t, ht⟩
  have hs := meridianCircle_radius c s
  have hdt := meridianCircle_radius d t
  rw [← ht] at hs
  have htri := dist_triangle (c : ℂ) (meridianCircle d t) (d : ℂ)
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev (c : ℂ) (meridianCircle d t),
    hs, hdt] at htri
  have hnorm : ‖(c : ℂ) - (d : ℂ)‖ = |c - d| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm] at htri
  linarith

/-- The three small Artin meridian circles about `p = -1`, `q = 1`, `y = 3` are pairwise
disjoint. -/
theorem meridianCircles_pairwise_disjoint :
    Disjoint (range (meridianCircle (-1))) (range (meridianCircle 1)) ∧
      Disjoint (range (meridianCircle 1)) (range (meridianCircle 3)) ∧
      Disjoint (range (meridianCircle (-1))) (range (meridianCircle 3)) :=
  ⟨disjoint_meridianCircle_of_dist (by norm_num),
   disjoint_meridianCircle_of_dist (by norm_num),
   disjoint_meridianCircle_of_dist (by norm_num)⟩

/-- The `q`-meridian circle lies inside the rigid-rotation disc `|z| ≤ 3/2` of `halfTwist` AND
inside the rigid-rotation disc `|z - 2| ≤ 3/2` of `fullTwist`. -/
theorem meridianCircleQ_inner_both (t : I) :
    Complex.normSq (meridianCircle 1 t - 0) ≤ (3 / 2 : ℝ) ^ 2 ∧
      Complex.normSq (meridianCircle 1 t - 2) ≤ (3 / 2 : ℝ) ^ 2 := by
  constructor
  · have h := meridianCircle_norm_le 1 0 t
    norm_num at h
    rw [sub_zero, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (meridianCircle 1 t)]
  · have h := meridianCircle_norm_le 1 2 t
    norm_num at h
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (meridianCircle 1 t - 2)]

/-- `fullTwist 1` fixes both inner meridian circles `meridianCircle 1` and `meridianCircle 3`
pointwise, as well as the entire outer meridian `artinP`. -/
theorem fullTwist_on_meridianCircles (t : I) :
    fullTwist 1 (meridianCircle 1 t) = meridianCircle 1 t ∧
      fullTwist 1 (meridianCircle 3 t) = meridianCircle 3 t ∧
      fullTwist 1 (artinP t) = artinP t :=
  ⟨fullTwist_of_inner 1 (.inl rfl) (meridianCircleQ_inner_both t).2,
   fullTwist_of_inner 1 (.inl rfl) (meridianCircleY_inner t),
   artinP_fullTwist t⟩

/-- `halfTwist 1` negates both inner meridian circles `meridianCircle (-1)` and `meridianCircle 1`
pointwise, while fixing the entire outer meridian `artinY`. -/
theorem halfTwist_on_meridianCircles (t : I) :
    halfTwist 1 (meridianCircle (-1) t) = -meridianCircle (-1) t ∧
      halfTwist 1 (meridianCircle 1 t) = -meridianCircle 1 t ∧
      halfTwist 1 (artinY t) = artinY t :=
  ⟨halfTwist_meridianCircleP t,
   halfTwist_of_inner (.inl rfl) (by simpa only [sub_zero] using (meridianCircleQ_inner_both t).1),
   artinY_halfTwist t⟩

/-- Complete geometric twist-zone summary for the three Artin meridians `p, q, y`. -/
theorem artinMeridian_twist_zones (t : I) :
    halfTwist 1 (artinY t) = artinY t ∧
      fullTwist 1 (artinP t) = artinP t ∧
      fullTwist 1 (meridianCircle 1 t) = meridianCircle 1 t ∧
      fullTwist 1 (meridianCircle 3 t) = meridianCircle 3 t :=
  ⟨artinY_halfTwist t, artinP_fullTwist t,
   (fullTwist_on_meridianCircles t).1, (fullTwist_on_meridianCircles t).2.1⟩

/-! ### Fiber Inclusion, Path-Order Generation & Monodromy Normality -/

/-- Continuous inclusion of the punctured fiber `ℂ \ {-1, 1, 3}` over the basepoint `wUL` into
`BundleSpace`. -/
def fiberInclusion : C(↥(puncturesᶜ : Set ℂ), BundleSpace) where
  toFun z := ptA (z.val, wUL)
  continuous_toFun := continuousOn_ptA.comp_continuous
    (continuous_subtypeVal.prodMk continuous_const) (fun z ↦ ⟨z.property, wUL_mem⟩)

/-- `fiberInclusion` maps `puncturedFiberBase` to `bundleBase`. -/
@[simp]
theorem fiberInclusion_base : fiberInclusion puncturedFiberBase = bundleBase := rfl

/-- `fiberInclusion` maps each `fiberMeridian` directly to the corresponding `bundleMeridian`. -/
theorem fiberMeridian_map_fiberInclusion (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    (fiberMeridian c hc).map fiberInclusion.continuous = bundleMeridian c hc := by
  ext t
  change ptA (((fiberMeridian c hc).map continuous_subtypeVal) t, wUL) =
    ptA (artinMeridian c t, wUL)
  rw [fiberMeridian_map c hc]

/-- Induced homomorphism from the path-order fundamental group of the punctured fiber into
`PathGroup BundleSpace bundleBase`. -/
def fiberToBundleHom :
    PathGroup ↥(puncturesᶜ : Set ℂ) puncturedFiberBase →* PathGroup BundleSpace bundleBase :=
  pathGroupMap fiberInclusion puncturedFiberBase

/-- Induced homomorphism from the path-order fundamental group of the punctured fiber into
`PathGroup OSpace (bundleInclusion bundleBase)`. -/
def fiberToOSpaceHom :
    PathGroup ↥(puncturesᶜ : Set ℂ) puncturedFiberBase →*
      PathGroup OSpace (bundleInclusion bundleBase) :=
  pathGroupMap (bundleInclusion.comp fiberInclusion) puncturedFiberBase

/-- Functorial factorization `fiberToOSpaceHom = bundleToOSpaceHom ∘ fiberToBundleHom`. -/
theorem fiberToOSpaceHom_eq_comp :
    fiberToOSpaceHom = bundleToOSpaceHom.comp fiberToBundleHom :=
  pathGroupMap_comp bundleInclusion fiberInclusion puncturedFiberBase

/-- `fiberToBundleHom` sends the three punctured-fiber Artin meridians to `bundleP, bundleQ,
bundleY`. -/
theorem fiberToBundleHom_meridians :
    fiberToBundleHom (pathClass (fiberMeridian (-1) (.inl rfl))) = pathClass bundleP ∧
      fiberToBundleHom (pathClass (fiberMeridian 1 (.inr (.inl rfl)))) = pathClass bundleQ ∧
      fiberToBundleHom (pathClass (fiberMeridian 3 (.inr (.inr rfl)))) = pathClass bundleY := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg pathClass (fiberMeridian_map_fiberInclusion (-1) (.inl rfl))
  · exact congrArg pathClass (fiberMeridian_map_fiberInclusion 1 (.inr (.inl rfl)))
  · exact congrArg pathClass (fiberMeridian_map_fiberInclusion 3 (.inr (.inr rfl)))

/-- `fiberToOSpaceHom` sends the three punctured-fiber Artin meridians to the pushed-forward loops
in `OSpace`. -/
theorem fiberToOSpaceHom_meridians :
    fiberToOSpaceHom (pathClass (fiberMeridian (-1) (.inl rfl))) =
      pathClass (bundleP.map bundleInclusion.continuous) ∧
    fiberToOSpaceHom (pathClass (fiberMeridian 1 (.inr (.inl rfl)))) =
      pathClass (bundleQ.map bundleInclusion.continuous) ∧
    fiberToOSpaceHom (pathClass (fiberMeridian 3 (.inr (.inr rfl)))) =
      pathClass (bundleY.map bundleInclusion.continuous) := by
  rw [fiberToOSpaceHom_eq_comp]
  simp only [MonoidHom.comp_apply, fiberToBundleHom_meridians.1, fiberToBundleHom_meridians.2.1,
    fiberToBundleHom_meridians.2.2, bundleToOSpaceHom_pathClass, and_self]

/-- The composition `bundleProjHom ∘ fiberToBundleHom` is the trivial homomorphism: the image of
the fiber fundamental group lies inside `ker bundleProjHom`. -/
theorem bundleProjHom_comp_fiberToBundleHom :
    bundleProjHom.comp fiberToBundleHom = 1 := by
  ext g
  obtain ⟨u, rfl⟩ := pathClass_surjective g
  change bundleProjHom (pathClass (u.map fiberInclusion.continuous)) = 1
  have hEq : u.map fiberInclusion.continuous =
      fiberLoop (u.map continuous_subtypeVal) (fun s ↦ (u s).property) := by
    ext t
    rfl
  rw [hEq]
  exact bundleProjHom_fiberLoop (u.map continuous_subtypeVal) (fun s ↦ (u s).property)

/-- Lifting `fiberMeridians_generate` from `FundamentalGroup` to `PathGroup`: the three explicit
Artin meridians generate `PathGroup (puncturesᶜ) puncturedFiberBase` in path order. -/
theorem fiberMeridians_generate_pathGroup :
    Subgroup.closure
      ({pathClass (fiberMeridian (-1) (.inl rfl)),
        pathClass (fiberMeridian 1 (.inr (.inl rfl))),
        pathClass (fiberMeridian 3 (.inr (.inr rfl)))} :
        Set (PathGroup ↥(puncturesᶜ : Set ℂ) puncturedFiberBase)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hmem : g.unop ∈ Subgroup.closure
      ({FundamentalGroup.fromPath (.mk (fiberMeridian (-1) (.inl rfl))),
        FundamentalGroup.fromPath (.mk (fiberMeridian 1 (.inr (.inl rfl)))),
        FundamentalGroup.fromPath (.mk (fiberMeridian 3 (.inr (.inr rfl))))} :
        Set (FundamentalGroup ↥(puncturesᶜ : Set ℂ) puncturedFiberBase)) := by
    rw [fiberMeridians_generate]
    trivial
  have hop : ∀ x : FundamentalGroup ↥(puncturesᶜ : Set ℂ) puncturedFiberBase,
      x ∈ Subgroup.closure
        ({FundamentalGroup.fromPath (.mk (fiberMeridian (-1) (.inl rfl))),
          FundamentalGroup.fromPath (.mk (fiberMeridian 1 (.inr (.inl rfl)))),
          FundamentalGroup.fromPath (.mk (fiberMeridian 3 (.inr (.inr rfl))))} :
          Set (FundamentalGroup ↥(puncturesᶜ : Set ℂ) puncturedFiberBase)) →
      MulOpposite.op x ∈ Subgroup.closure
        ({pathClass (fiberMeridian (-1) (.inl rfl)),
          pathClass (fiberMeridian 1 (.inr (.inl rfl))),
          pathClass (fiberMeridian 3 (.inr (.inr rfl)))} :
          Set (PathGroup ↥(puncturesᶜ : Set ℂ) puncturedFiberBase)) := by
    intro x hx
    refine Subgroup.closure_induction (p := fun y _ ↦ MulOpposite.op y ∈ _)
      (fun y hy ↦ Subgroup.subset_closure (by
        rcases hy with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)))
      (Subgroup.one_mem _)
      (fun a b _ _ ha hb ↦ by
        rw [MulOpposite.op_mul]
        exact Subgroup.mul_mem _ hb ha)
      (fun a _ ha ↦ by
        rw [MulOpposite.op_inv]
        exact Subgroup.inv_mem _ ha)
      hx
  simpa using hop g.unop hmem

/-- The image of the punctured-fiber fundamental group in `PathGroup BundleSpace bundleBase` is
generated by `{pathClass bundleP, pathClass bundleQ, pathClass bundleY}`. -/
theorem range_fiberToBundleHom :
    fiberToBundleHom.range =
      Subgroup.closure ({pathClass bundleP, pathClass bundleQ, pathClass bundleY} :
        Set (PathGroup BundleSpace bundleBase)) := by
  rw [MonoidHom.range_eq_map, ← fiberMeridians_generate_pathGroup, MonoidHom.map_closure]
  congr 1
  ext x
  simp only [mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl | rfl | rfl, rfl⟩
    · exact .inl fiberToBundleHom_meridians.1
    · exact .inr (.inl fiberToBundleHom_meridians.2.1)
    · exact .inr (.inr fiberToBundleHom_meridians.2.2)
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, .inl rfl, fiberToBundleHom_meridians.1⟩
    · exact ⟨_, .inr (.inl rfl), fiberToBundleHom_meridians.2.1⟩
    · exact ⟨_, .inr (.inr rfl), fiberToBundleHom_meridians.2.2⟩

/-- The image of the punctured-fiber fundamental group in `PathGroup OSpace` is generated by the
pushed-forward meridians `{p, q, y}`. -/
theorem range_fiberToOSpaceHom :
    fiberToOSpaceHom.range =
      Subgroup.closure
        ({pathClass (bundleP.map bundleInclusion.continuous),
          pathClass (bundleQ.map bundleInclusion.continuous),
          pathClass (bundleY.map bundleInclusion.continuous)} :
          Set (PathGroup OSpace (bundleInclusion bundleBase))) := by
  rw [fiberToOSpaceHom_eq_comp, MonoidHom.range_comp, range_fiberToBundleHom,
    MonoidHom.map_closure]
  congr 1
  ext x
  simp only [mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨pathClass bundleP, .inl rfl, rfl⟩
    · exact ⟨pathClass bundleQ, .inr (.inl rfl), rfl⟩
    · exact ⟨pathClass bundleY, .inr (.inr rfl), rfl⟩

/-- Every fiber loop in `BundleSpace` belongs to `fiberToBundleHom.range`, hence is a word in
`{pathClass bundleP, pathClass bundleQ, pathClass bundleY}`. -/
theorem fiberLoop_mem_closure_meridians (γ : Path fiberBase fiberBase)
    (hγ : ∀ s, γ s ∉ punctures) :
    pathClass (fiberLoop γ hγ) ∈
      Subgroup.closure ({pathClass bundleP, pathClass bundleQ, pathClass bundleY} :
        Set (PathGroup BundleSpace bundleBase)) := by
  rw [← range_fiberToBundleHom]
  let γ' : Path puncturedFiberBase puncturedFiberBase :=
    γ.codRestrict (x := puncturedFiberBase) (y := puncturedFiberBase) hγ
  refine ⟨pathClass γ', ?_⟩
  change pathClass (γ'.map fiberInclusion.continuous) = pathClass (fiberLoop γ hγ)
  have hEq : γ'.map fiberInclusion.continuous = fiberLoop γ hγ := by
    have hsub : γ'.map continuous_subtypeVal = γ :=
      Path.map_codRestrict (x := puncturedFiberBase) (y := puncturedFiberBase) γ hγ
    ext t
    change ptA ((γ'.map continuous_subtypeVal) t, wUL) = ptA (γ t, wUL)
    rw [hsub]
  exact congrArg pathClass hEq

/-- **Monodromy Normality of the Fiber Subgroup**: in `PathGroup BundleSpace bundleBase`,
conjugation by `loopB` (in either direction) and conjugation by `loopC` (in either direction)
both preserve the fiber subgroup `fiberToBundleHom.range = ⟨p, q, y⟩`. -/
theorem fiberRange_conjugation_invariant :
    (∀ g ∈ fiberToBundleHom.range,
      (pathClass loopB)⁻¹ * g * pathClass loopB ∈ fiberToBundleHom.range ∧
      pathClass loopB * g * (pathClass loopB)⁻¹ ∈ fiberToBundleHom.range) ∧
    (∀ g ∈ fiberToBundleHom.range,
      (pathClass loopC)⁻¹ * g * pathClass loopC ∈ fiberToBundleHom.range ∧
      pathClass loopC * g * (pathClass loopC)⁻¹ ∈ fiberToBundleHom.range) := by
  rw [range_fiberToBundleHom]
  set F : Subgroup (PathGroup BundleSpace bundleBase) :=
    Subgroup.closure {pathClass bundleP, pathClass bundleQ, pathClass bundleY}
  have hp : pathClass bundleP ∈ F := Subgroup.subset_closure (.inl rfl)
  have hq : pathClass bundleQ ∈ F := Subgroup.subset_closure (.inr (.inl rfl))
  have hy : pathClass bundleY ∈ F := Subgroup.subset_closure (.inr (.inr rfl))
  have hb_q : (pathClass loopB)⁻¹ * pathClass bundleQ * pathClass loopB = pathClass bundleP :=
    pathClass_conj bundleQ_trans_loopB_homotopic
  have hb_p : (pathClass loopB)⁻¹ * pathClass bundleP * pathClass loopB =
      pathClass bundleP * pathClass bundleQ * (pathClass bundleP)⁻¹ := by
    simpa only [pathClass_trans, pathClass_symm, mul_assoc] using
      pathClass_conj bundleP_trans_loopB_homotopic
  have hb_y : Commute (pathClass bundleY) (pathClass loopB) :=
    pathClass_commute bundleY_comm_loopB
  have hb_inv_p : pathClass loopB * pathClass bundleP * (pathClass loopB)⁻¹ =
      pathClass bundleQ := by
    calc pathClass loopB * pathClass bundleP * (pathClass loopB)⁻¹
        = pathClass loopB * ((pathClass loopB)⁻¹ * pathClass bundleQ * pathClass loopB) *
            (pathClass loopB)⁻¹ := by rw [hb_q]
      _ = pathClass bundleQ := by group
  have hb_inv_q : pathClass loopB * pathClass bundleQ * (pathClass loopB)⁻¹ =
      (pathClass bundleQ)⁻¹ * pathClass bundleP * pathClass bundleQ := by
    have h1 : pathClass loopB *
        ((pathClass loopB)⁻¹ * pathClass bundleP * pathClass loopB) * (pathClass loopB)⁻¹ =
        pathClass bundleP := by group
    rw [hb_p] at h1
    have h2 : pathClass loopB * (pathClass bundleP * pathClass bundleQ * (pathClass bundleP)⁻¹) *
        (pathClass loopB)⁻¹ =
        (pathClass loopB * pathClass bundleP * (pathClass loopB)⁻¹) *
          (pathClass loopB * pathClass bundleQ * (pathClass loopB)⁻¹) *
          (pathClass loopB * pathClass bundleP * (pathClass loopB)⁻¹)⁻¹ := by group
    rw [h2, hb_inv_p] at h1
    calc pathClass loopB * pathClass bundleQ * (pathClass loopB)⁻¹
        = (pathClass bundleQ)⁻¹ * (pathClass bundleQ *
            (pathClass loopB * pathClass bundleQ * (pathClass loopB)⁻¹) *
            (pathClass bundleQ)⁻¹) * pathClass bundleQ := by group
      _ = (pathClass bundleQ)⁻¹ * pathClass bundleP * pathClass bundleQ := by rw [h1]
  have hc_p : Commute (pathClass bundleP) (pathClass loopC) :=
    pathClass_commute bundleP_comm_loopC
  have hc_qy : Commute (pathClass bundleQ * pathClass bundleY) (pathClass loopC) :=
    pathClass_qy_comm_loopC
  have hx7 : pathClass loopX7 =
      pathClass loopC * (pathClass bundleQ * pathClass bundleY) := by
    simpa only [pathClass_trans] using pathClass_eq loopX7_homotopic_loopC_QY
  have hx7_y : Commute (pathClass loopX7) (pathClass bundleY) :=
    pathClass_commute loopX7_comm_bundleY
  have hc_y : (pathClass loopC)⁻¹ * pathClass bundleY * pathClass loopC =
      (pathClass bundleQ * pathClass bundleY) * pathClass bundleY *
        (pathClass bundleQ * pathClass bundleY)⁻¹ := by
    have hx7_inv : (pathClass loopX7)⁻¹ * pathClass bundleY * pathClass loopX7 =
        pathClass bundleY := by
      rw [hx7_y.inv_mul_cancel]
    calc (pathClass loopC)⁻¹ * pathClass bundleY * pathClass loopC
        = (pathClass bundleQ * pathClass bundleY) *
            ((pathClass loopX7)⁻¹ * pathClass bundleY * pathClass loopX7) *
            (pathClass bundleQ * pathClass bundleY)⁻¹ := by rw [hx7]; group
      _ = (pathClass bundleQ * pathClass bundleY) * pathClass bundleY *
            (pathClass bundleQ * pathClass bundleY)⁻¹ := by rw [hx7_inv]
  have hc_q : (pathClass loopC)⁻¹ * pathClass bundleQ * pathClass loopC =
      (pathClass bundleQ * pathClass bundleY) * pathClass bundleQ *
        (pathClass bundleQ * pathClass bundleY)⁻¹ := by
    have hqy_eq : (pathClass loopC)⁻¹ * (pathClass bundleQ * pathClass bundleY) *
        pathClass loopC = pathClass bundleQ * pathClass bundleY :=
      hc_qy.symm.inv_mul_cancel
    have hsplit : (pathClass loopC)⁻¹ * pathClass bundleQ * pathClass loopC =
        ((pathClass loopC)⁻¹ * (pathClass bundleQ * pathClass bundleY) * pathClass loopC) *
          ((pathClass loopC)⁻¹ * pathClass bundleY * pathClass loopC)⁻¹ := by group
    rw [hsplit, hqy_eq, hc_y]
    group
  have hc_inv_y : pathClass loopC * pathClass bundleY * (pathClass loopC)⁻¹ =
      (pathClass bundleQ * pathClass bundleY)⁻¹ * pathClass bundleY *
        (pathClass bundleQ * pathClass bundleY) := by
    have hqy_inv : pathClass loopC * (pathClass bundleQ * pathClass bundleY) *
        (pathClass loopC)⁻¹ = pathClass bundleQ * pathClass bundleY := by
      rw [hc_qy.symm.eq, mul_inv_cancel_right]
    have h1 : pathClass loopC * ((pathClass loopC)⁻¹ * pathClass bundleY * pathClass loopC) *
        (pathClass loopC)⁻¹ = pathClass bundleY := by group
    rw [hc_y] at h1
    have h2 : pathClass loopC *
        ((pathClass bundleQ * pathClass bundleY) * pathClass bundleY *
          (pathClass bundleQ * pathClass bundleY)⁻¹) * (pathClass loopC)⁻¹ =
        (pathClass loopC * (pathClass bundleQ * pathClass bundleY) * (pathClass loopC)⁻¹) *
          (pathClass loopC * pathClass bundleY * (pathClass loopC)⁻¹) *
          (pathClass loopC * (pathClass bundleQ * pathClass bundleY) *
            (pathClass loopC)⁻¹)⁻¹ := by group
    rw [h2, hqy_inv] at h1
    calc pathClass loopC * pathClass bundleY * (pathClass loopC)⁻¹
        = (pathClass bundleQ * pathClass bundleY)⁻¹ *
            ((pathClass bundleQ * pathClass bundleY) *
              (pathClass loopC * pathClass bundleY * (pathClass loopC)⁻¹) *
              (pathClass bundleQ * pathClass bundleY)⁻¹) *
            (pathClass bundleQ * pathClass bundleY) := by group
      _ = (pathClass bundleQ * pathClass bundleY)⁻¹ * pathClass bundleY *
            (pathClass bundleQ * pathClass bundleY) := by rw [h1]
  have hc_inv_q : pathClass loopC * pathClass bundleQ * (pathClass loopC)⁻¹ =
      (pathClass bundleQ * pathClass bundleY)⁻¹ * pathClass bundleQ *
        (pathClass bundleQ * pathClass bundleY) := by
    have hqy_inv : pathClass loopC * (pathClass bundleQ * pathClass bundleY) *
        (pathClass loopC)⁻¹ = pathClass bundleQ * pathClass bundleY := by
      rw [hc_qy.symm.eq, mul_inv_cancel_right]
    have hsplit : pathClass loopC * pathClass bundleQ * (pathClass loopC)⁻¹ =
        (pathClass loopC * (pathClass bundleQ * pathClass bundleY) * (pathClass loopC)⁻¹) *
          (pathClass loopC * pathClass bundleY * (pathClass loopC)⁻¹)⁻¹ := by group
    rw [hsplit, hqy_inv, hc_inv_y]
    group
  have conjClosure : ∀ (u : PathGroup BundleSpace bundleBase),
      (u⁻¹ * pathClass bundleP * u ∈ F ∧ u⁻¹ * pathClass bundleQ * u ∈ F ∧
        u⁻¹ * pathClass bundleY * u ∈ F) →
      (u * pathClass bundleP * u⁻¹ ∈ F ∧ u * pathClass bundleQ * u⁻¹ ∈ F ∧
        u * pathClass bundleY * u⁻¹ ∈ F) →
      ∀ g ∈ F, u⁻¹ * g * u ∈ F ∧ u * g * u⁻¹ ∈ F := by
    intro u h1 h2 g hg
    refine Subgroup.closure_induction
      (p := fun x _ ↦ u⁻¹ * x * u ∈ F ∧ u * x * u⁻¹ ∈ F)
      (fun x hx ↦ by
        rcases hx with rfl | rfl | rfl
        · exact ⟨h1.1, h2.1⟩
        · exact ⟨h1.2.1, h2.2.1⟩
        · exact ⟨h1.2.2, h2.2.2⟩)
      ⟨by simp, by simp⟩
      (fun a b _ _ ha hb ↦
        ⟨by
          have : u⁻¹ * (a * b) * u = (u⁻¹ * a * u) * (u⁻¹ * b * u) := by group
          rw [this]; exact F.mul_mem ha.1 hb.1,
         by
          have : u * (a * b) * u⁻¹ = (u * a * u⁻¹) * (u * b * u⁻¹) := by group
          rw [this]; exact F.mul_mem ha.2 hb.2⟩)
      (fun a _ ha ↦
        ⟨by
          have : u⁻¹ * a⁻¹ * u = (u⁻¹ * a * u)⁻¹ := by group
          rw [this]; exact F.inv_mem ha.1,
         by
          have : u * a⁻¹ * u⁻¹ = (u * a * u⁻¹)⁻¹ := by group
          rw [this]; exact F.inv_mem ha.2⟩)
      hg
  constructor
  · apply conjClosure (pathClass loopB)
    · refine ⟨?_, ?_, ?_⟩
      · rw [hb_p]; exact F.mul_mem (F.mul_mem hp hq) (F.inv_mem hp)
      · rw [hb_q]; exact hp
      · rw [hb_y.symm.inv_mul_cancel]; exact hy
    · refine ⟨?_, ?_, ?_⟩
      · rw [hb_inv_p]; exact hq
      · rw [hb_inv_q]; exact F.mul_mem (F.mul_mem (F.inv_mem hq) hp) hq
      · rw [hb_y.symm.eq, mul_inv_cancel_right]; exact hy
  · apply conjClosure (pathClass loopC)
    · refine ⟨?_, ?_, ?_⟩
      · rw [hc_p.symm.inv_mul_cancel]; exact hp
      · rw [hc_q]; exact F.mul_mem (F.mul_mem (F.mul_mem hq hy) hq) (F.inv_mem (F.mul_mem hq hy))
      · rw [hc_y]; exact F.mul_mem (F.mul_mem (F.mul_mem hq hy) hy) (F.inv_mem (F.mul_mem hq hy))
    · refine ⟨?_, ?_, ?_⟩
      · rw [hc_p.symm.eq, mul_inv_cancel_right]; exact hp
      · rw [hc_inv_q]
        exact F.mul_mem (F.mul_mem (F.inv_mem (F.mul_mem hq hy)) hq) (F.mul_mem hq hy)
      · rw [hc_inv_y]
        exact F.mul_mem (F.mul_mem (F.inv_mem (F.mul_mem hq hy)) hy) (F.mul_mem hq hy)

/-! ### Section 2 Bundled Package -/

/-- Bundled Section 2 package unifying `FiberMeridians` and `FiberGeneration` (with fiber
inclusion into `BundleSpace` and `OSpace` and monodromy normality). -/
structure FiberMeridiansGenerationPackage where
  /-- Fiber-to-bundle homomorphism on `PathGroup`. -/
  fiberHom :
    PathGroup ↥(puncturesᶜ : Set ℂ) puncturedFiberBase →* PathGroup BundleSpace bundleBase
  /-- Fiber-to-`OSpace` homomorphism on `PathGroup`. -/
  fiberOSpaceHom :
    PathGroup ↥(puncturesᶜ : Set ℂ) puncturedFiberBase →*
      PathGroup OSpace (bundleInclusion bundleBase)
  /-- Pairwise disjointness of the three radius-`1/8` Artin meridian circles. -/
  circlesDisjoint :
    Disjoint (range (meridianCircle (-1))) (range (meridianCircle 1)) ∧
      Disjoint (range (meridianCircle 1)) (range (meridianCircle 3)) ∧
      Disjoint (range (meridianCircle (-1))) (range (meridianCircle 3))
  /-- Exact twist-zone invariance of the Artin meridians and inner circles. -/
  twistZones : ∀ t : I,
    halfTwist 1 (artinY t) = artinY t ∧
      fullTwist 1 (artinP t) = artinP t ∧
      fullTwist 1 (meridianCircle 1 t) = meridianCircle 1 t ∧
      fullTwist 1 (meridianCircle 3 t) = meridianCircle 3 t
  /-- Generation of `FundamentalGroup` of the punctured fiber by the three Artin meridians. -/
  fundamentalGroupGen : Subgroup.closure
    {FundamentalGroup.fromPath (.mk (fiberMeridian (-1) (.inl rfl))),
      FundamentalGroup.fromPath (.mk (fiberMeridian 1 (.inr (.inl rfl)))),
      FundamentalGroup.fromPath (.mk (fiberMeridian 3 (.inr (.inr rfl))))} = ⊤
  /-- Generation of `PathGroup` of the punctured fiber by the three Artin meridians. -/
  pathGroupGen : Subgroup.closure
    ({pathClass (fiberMeridian (-1) (.inl rfl)),
      pathClass (fiberMeridian 1 (.inr (.inl rfl))),
      pathClass (fiberMeridian 3 (.inr (.inr rfl)))} :
      Set (PathGroup ↥(puncturesᶜ : Set ℂ) puncturedFiberBase)) = ⊤
  /-- Exact image of `fiberHom` in `PathGroup BundleSpace bundleBase`. -/
  bundleFiberRange : fiberHom.range =
    Subgroup.closure ({pathClass bundleP, pathClass bundleQ, pathClass bundleY} :
      Set (PathGroup BundleSpace bundleBase))
  /-- Exact image of `fiberOSpaceHom` in `PathGroup OSpace`. -/
  ospaceFiberRange : fiberOSpaceHom.range =
    Subgroup.closure
      ({pathClass (bundleP.map bundleInclusion.continuous),
        pathClass (bundleQ.map bundleInclusion.continuous),
        pathClass (bundleY.map bundleInclusion.continuous)} :
        Set (PathGroup OSpace (bundleInclusion bundleBase)))
  /-- Vanishing of `bundleProjHom ∘ fiberHom`. -/
  projCompZero : bundleProjHom.comp fiberHom = 1
  /-- Monodromy conjugation invariance of the fiber subgroup under both `loopB` and `loopC`. -/
  monodromyNormality :
    (∀ g ∈ fiberHom.range,
      (pathClass loopB)⁻¹ * g * pathClass loopB ∈ fiberHom.range ∧
      pathClass loopB * g * (pathClass loopB)⁻¹ ∈ fiberHom.range) ∧
    (∀ g ∈ fiberHom.range,
      (pathClass loopC)⁻¹ * g * pathClass loopC ∈ fiberHom.range ∧
      pathClass loopC * g * (pathClass loopC)⁻¹ ∈ fiberHom.range)

/-- Canonical instance of `FiberMeridiansGenerationPackage` assembled from leaves 11–12. -/
def canonicalFiberMeridiansGenerationPackage : FiberMeridiansGenerationPackage where
  fiberHom := fiberToBundleHom
  fiberOSpaceHom := fiberToOSpaceHom
  circlesDisjoint := meridianCircles_pairwise_disjoint
  twistZones := artinMeridian_twist_zones
  fundamentalGroupGen := fiberMeridians_generate
  pathGroupGen := fiberMeridians_generate_pathGroup
  bundleFiberRange := range_fiberToBundleHom
  ospaceFiberRange := range_fiberToOSpaceHom
  projCompZero := bundleProjHom_comp_fiberToBundleHom
  monodromyNormality := fiberRange_conjugation_invariant

end FiberMeridiansGeneration

/-! ## Section 3: Node Basing, Node Circle & Transport Loops Package -/

section NodeBasingTransport

/-! ### Basepoint-Change Isomorphism Calculus (`TransportLoops`) -/

/-- Basing a constant loop along any tail `τ` is nullhomotopic. -/
theorem basedLoop_refl_homotopic {X : Type*} [TopologicalSpace X] {x z : X} (τ : Path x z) :
    (basedLoop τ (Path.refl z)).Homotopic (Path.refl x) := by
  unfold basedLoop
  exact ((Path.Homotopic.trans_refl τ).hcomp (Path.Homotopic.refl τ.symm)).trans
    (Path.Homotopic.trans_symm τ)

/-- Simultaneous homotopy invariance of `basedLoop` in both tail and loop. -/
theorem basedLoop_homotopic_both {X : Type*} [TopologicalSpace X] {x z : X}
    {τ₁ τ₂ : Path x z} {u v : Path z z} (hτ : τ₁.Homotopic τ₂) (hu : u.Homotopic v) :
    (basedLoop τ₁ u).Homotopic (basedLoop τ₂ v) :=
  (basedLoop_homotopic_tail hτ u).trans (basedLoop_homotopic τ₂ hu)

/-- Iterated basepoint change along a concatenated tail `τ₁ · τ₂` equals nested `basedLoop`. -/
theorem basedLoop_trans_tail {X : Type*} [TopologicalSpace X] {x y z : X}
    (τ₁ : Path x y) (τ₂ : Path y z) (u : Path z z) :
    (basedLoop (τ₁.trans τ₂) u).Homotopic (basedLoop τ₁ (basedLoop τ₂ u)) := by
  rw [← Path.Homotopic.Quotient.eq]
  simp only [basedLoop, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

/-- Mapping a `basedLoop` along a continuous function commutes with `basedLoop` pointwise. -/
theorem basedLoop_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x z : X} (τ : Path x z) (u : Path z z) :
    (basedLoop τ u).map f.continuous =
      basedLoop (τ.map f.continuous) (u.map f.continuous) := by
  simp only [basedLoop, Path.map_trans, Path.map_symm]

/-- Basepoint-change group homomorphism `PathGroup X z →* PathGroup X x` induced by a tail `τ`. -/
def basedLoopHom {X : Type*} [TopologicalSpace X] {x z : X} (τ : Path x z) :
    PathGroup X z →* PathGroup X x where
  toFun g :=
    MulOpposite.op (FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk τ).trans
        (FundamentalGroup.toPath g.unop)).trans (Path.Homotopic.Quotient.mk τ).symm))
  map_one' := by
    change pathClass (basedLoop τ (Path.refl z)) = pathClass (Path.refl x)
    exact pathClass_eq (basedLoop_refl_homotopic τ)
  map_mul' a b := by
    obtain ⟨u, rfl⟩ := pathClass_surjective a
    obtain ⟨v, rfl⟩ := pathClass_surjective b
    change pathClass (basedLoop τ (u.trans v)) =
      pathClass (basedLoop τ u) * pathClass (basedLoop τ v)
    rw [← pathClass_trans]
    exact (pathClass_eq (basedLoop_trans τ u v)).symm

/-- Evaluating `basedLoopHom τ` on `pathClass u` returns `pathClass (basedLoop τ u)`. -/
@[simp]
theorem basedLoopHom_pathClass {X : Type*} [TopologicalSpace X] {x z : X}
    (τ : Path x z) (u : Path z z) :
    basedLoopHom τ (pathClass u) = pathClass (basedLoop τ u) := rfl

/-- Basepoint change along `τ` and `τ.symm` are mutual inverses on `PathGroup`. -/
theorem basedLoopHom_comp_symm {X : Type*} [TopologicalSpace X] {x z : X} (τ : Path x z) :
    (basedLoopHom τ).comp (basedLoopHom τ.symm) = MonoidHom.id (PathGroup X x) := by
  ext g
  obtain ⟨u, rfl⟩ := pathClass_surjective g
  change pathClass (basedLoop τ (basedLoop τ.symm u)) = pathClass u
  apply pathClass_eq
  rw [← Path.Homotopic.Quotient.eq]
  simp only [basedLoop, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.symm_symm, Path.Homotopic.Quotient.trans_assoc, quotient_trans_symm_cancel]
  rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- Group isomorphism `PathGroup X z ≃* PathGroup X x` induced by basepoint change along `τ`. -/
def basedLoopEquiv {X : Type*} [TopologicalSpace X] {x z : X} (τ : Path x z) :
    PathGroup X z ≃* PathGroup X x where
  toFun := basedLoopHom τ
  invFun := basedLoopHom τ.symm
  left_inv g := by
    have h := DFunLike.congr_fun (basedLoopHom_comp_symm τ.symm) g
    simpa only [MonoidHom.comp_apply, MonoidHom.id_apply, Path.symm_symm] using h
  right_inv g := DFunLike.congr_fun (basedLoopHom_comp_symm τ) g
  map_mul' := (basedLoopHom τ).map_mul

/-- Evaluating `basedLoopEquiv τ` on `pathClass u` returns `pathClass (basedLoop τ u)`. -/
@[simp]
theorem basedLoopEquiv_pathClass {X : Type*} [TopologicalSpace X] {x z : X}
    (τ : Path x z) (u : Path z z) :
    basedLoopEquiv τ (pathClass u) = pathClass (basedLoop τ u) := rfl

/-- Naturality of `basedLoopEquiv` with respect to continuous maps `f : C(X, Y)`. -/
theorem pathGroupMap_basedLoopEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x z : X} (τ : Path x z) (g : PathGroup X z) :
    pathGroupMap f x (basedLoopEquiv τ g) =
      basedLoopEquiv (τ.map f.continuous) (pathGroupMap f z g) := by
  obtain ⟨u, rfl⟩ := pathClass_surjective g
  change pathClass ((basedLoop τ u).map f.continuous) =
    pathClass (basedLoop (τ.map f.continuous) (u.map f.continuous))
  rw [basedLoop_map]

/-- General inner-disc basepoint invariance for `nodeLoop`: if two tails `τ₁, τ₂` from `fiberBase`
to inner points `f₁, f₂` are linked by a puncture-avoiding path `δ` inside the rigid disc
`|z - 2| ≤ 3/2` with `τ₂ ≃ τ₁ · δ`, then `nodeLoop τ₂ ≃ nodeLoop τ₁`. -/
theorem nodeLoop_homotopic_of_inner_connector {f₁ f₂ : ℂ}
    (τ₁ : Path fiberBase f₁) (hτ₁ : ∀ s, τ₁ s ∉ punctures)
    (hf₁ : f₁ ∉ punctures) (h₁ : fullTwist 1 f₁ = f₁)
    (τ₂ : Path fiberBase f₂) (hτ₂ : ∀ s, τ₂ s ∉ punctures)
    (hf₂ : f₂ ∉ punctures) (h₂ : fullTwist 1 f₂ = f₂)
    (δ : Path f₁ f₂) (hδ : ∀ s, δ s ∉ punctures)
    (hinner : ∀ s, Complex.normSq (δ s - 2) ≤ (3 / 2 : ℝ) ^ 2)
    (htail : (fibA τ₂ hτ₂ wUL_mem).Homotopic
      ((fibA τ₁ hτ₁ wUL_mem).trans (fibA δ hδ wUL_mem))) :
    (nodeLoop τ₂ hτ₂ hf₂ h₂).Homotopic (nodeLoop τ₁ hτ₁ hf₁ h₁) := by
  exact basedLoop_of_transport (fibA τ₁ hτ₁ wUL_mem) (fibA τ₂ hτ₂ wUL_mem) (fibA δ hδ wUL_mem)
    (loopCAt hf₁ h₁) (loopCAt hf₂ h₂) htail
    (loopCAt_comm δ hδ (fun s ↦ fullTwist_of_inner 1 (.inl rfl) (hinner s)))

/-- Group-level inner commutator for any `nodeLoop` and inner fiber loop using the same tail. -/
theorem nodeLoop_pathClass_comm {f : ℂ} (τ : Path fiberBase f) (hτ : ∀ s, τ s ∉ punctures)
    (hf : f ∉ punctures) (h : fullTwist 1 f = f) (γ : Path f f)
    (hγ : ∀ s, γ s ∉ punctures)
    (hinner : ∀ s, Complex.normSq (γ s - 2) ≤ (3 / 2 : ℝ) ^ 2) :
    Commute (pathClass (nodeLoop τ hτ hf h))
      (pathClass (basedLoop (fibA τ hτ wUL_mem) (fibA γ hγ wUL_mem))) :=
  pathClass_commute (nodeLoop_comm τ hτ hf h γ hγ hinner)

/-! ### Corner Reference Geometry, Shared Approach & Global Corner Relations (`NodeBasing`,
`NodeCircle`) -/

/-- Quantitative coordinates and bounds at the corner reference point
`(cornerFiberPoint, meridianTop 1) = (1 + i/64, 1 + i/8)`. -/
theorem cornerReference_geometry :
    ‖cornerFiberPoint - 1‖ = 1 / 64 ∧
      ‖meridianTop 1 - 1‖ = 1 / 8 ∧
      ‖cornerBaseBottom - 1‖ = 1 / 8 ∧
      fillInv ((cornerDiscPoint : ℂ), (cornerAnnulusPoint : ℂ)) =
        (cornerFiberPoint, meridianTop 1) ∧
      fillMap (cornerFiberPoint, meridianTop 1) =
        ((cornerDiscPoint : ℂ), (cornerAnnulusPoint : ℂ)) := by
  have hinv : fillInv ((cornerDiscPoint : ℂ), (cornerAnnulusPoint : ℂ)) =
      (cornerFiberPoint, meridianTop 1) := by
    simpa [cornerDiscPoint, cornerAnnulusPoint, meridianTop] using fillInv_corner_reference
  have hmap : fillMap (cornerFiberPoint, meridianTop 1) =
      ((cornerDiscPoint : ℂ), (cornerAnnulusPoint : ℂ)) := by
    rw [← hinv]
    exact fillMap_fillInv (by norm_num [cornerDiscPoint])
  refine ⟨?_, ?_, ?_, hinv, hmap⟩
  · simp [cornerFiberPoint]
  · simp [meridianTop]
  · simp [cornerBaseBottom]

/-- Simultaneous chart identification in `OSpace`: along the single shared approach tail
`cornerApproachInO`, `bundleQ` transports to `cornerLocalQ` and `loopX7` transports to
`cornerLocalNode`, where `cornerLocalNode = cornerLocalQ⁻²`. -/
theorem shared_cornerApproach_identifications :
    pathClass (bundleQ.map bundleInclusion.continuous) =
      basedLoopEquiv cornerApproachInO (pathClass cornerLocalQ) ∧
    pathClass (loopX7.map bundleInclusion.continuous) =
      basedLoopEquiv cornerApproachInO (pathClass cornerLocalNode) ∧
    pathClass cornerLocalNode = (pathClass cornerLocalQ ^ 2)⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [basedLoopEquiv_pathClass]
    exact bundleQ_cornerLocalQ_class
  · rw [basedLoopEquiv_pathClass]
    exact pathClass_eq loopX7_homotopic_cornerLocalNode
  · simpa only [pathClass_symm, pathClass_trans, pow_two] using
      pathClass_eq cornerLocalNode_homotopic

/-- Path-homotopy nullhomotopy form `(x₇ · q²) ≃ refl` of the corner relation in `OSpace`. -/
theorem ospace_corner_nullhomotopic :
    ((loopX7.map bundleInclusion.continuous).trans
      ((bundleQ.map bundleInclusion.continuous).trans
        (bundleQ.map bundleInclusion.continuous))).Homotopic
      (Path.refl (bundleInclusion bundleBase)) :=
  (loopX7_homotopic_bundleQ_invSquare_inO.hcomp
    (Path.Homotopic.refl _)).trans (Path.Homotopic.symm_trans _)

/-- All equivalent multiplicative forms of the global corner relation `x₇ = q⁻²` in
`PathGroup OSpace (bundleInclusion bundleBase)`. -/
theorem ospace_corner_identities :
    pathClass (loopX7.map bundleInclusion.continuous) =
      (pathClass (bundleQ.map bundleInclusion.continuous) ^ 2)⁻¹ ∧
    pathClass (loopX7.map bundleInclusion.continuous) *
      pathClass (bundleQ.map bundleInclusion.continuous) ^ 2 = 1 ∧
    pathClass (bundleQ.map bundleInclusion.continuous) ^ 2 *
      pathClass (loopX7.map bundleInclusion.continuous) = 1 ∧
    (pathClass (loopX7.map bundleInclusion.continuous))⁻¹ =
      pathClass (bundleQ.map bundleInclusion.continuous) ^ 2 ∧
    Commute (pathClass (loopX7.map bundleInclusion.continuous))
      (pathClass (bundleQ.map bundleInclusion.continuous)) := by
  have h := ospace_corner
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rw [h, inv_mul_cancel]
  · rw [h, mul_inv_cancel]
  · rw [h, inv_inv]
  · rw [h]
    exact ((Commute.refl _).pow_left 2).inv_left

/-- **Corner Commutator `[q², y] = 1` in `OSpace`**: combining the global corner relation
`x₇ = q⁻²` (`NodeCircle`) with the inner commutator `[x₇, y] = 1` (`ArtinLoops`) shows that
`q²` commutes with `y` in `PathGroup OSpace`. -/
theorem ospace_comm_q_sq_y :
    Commute (pathClass (bundleQ.map bundleInclusion.continuous) ^ 2)
      (pathClass (bundleY.map bundleInclusion.continuous)) := by
  have hx7y : Commute (pathClass (loopX7.map bundleInclusion.continuous))
      (pathClass (bundleY.map bundleInclusion.continuous)) :=
    pathClass_commute loopX7_comm_bundleY_inO
  rw [ospace_corner] at hx7y
  simpa only [inv_inv] using hx7y.inv_left

/-- **Exact Corner Elimination `x₅ = (q³ y)⁻¹` in `OSpace`**: combining `x₇ = x₅ (q y)`
(`ArtinNodeWord`), `x₇ = q⁻²` (`NodeCircle`), and `[q², y] = 1` eliminates `x₅` completely in
terms of `{q, y}`. -/
theorem ospace_x5_eq_inv_q_cube_y :
    pathClass (loopC.map bundleInclusion.continuous) =
      (pathClass (bundleQ.map bundleInclusion.continuous) ^ 3 *
        pathClass (bundleY.map bundleInclusion.continuous))⁻¹ ∧
    (pathClass (loopC.map bundleInclusion.continuous))⁻¹ =
      pathClass (bundleQ.map bundleInclusion.continuous) ^ 3 *
        pathClass (bundleY.map bundleInclusion.continuous) := by
  set q := pathClass (bundleQ.map bundleInclusion.continuous)
  set y := pathClass (bundleY.map bundleInclusion.continuous)
  set x5 := pathClass (loopC.map bundleInclusion.continuous)
  set x7 := pathClass (loopX7.map bundleInclusion.continuous)
  have hnode : x7 = x5 * (q * y) := by
    simpa only [pathClass_trans] using pathClass_eq loopX7_homotopic_loopC_QY_inO
  have hcor : x7 = (q ^ 2)⁻¹ := ospace_corner
  have hcomm : Commute (q ^ 2)⁻¹ y⁻¹ := ospace_comm_q_sq_y.inv_left.inv_right
  have hx5 : x5 = (q ^ 3 * y)⁻¹ := by
    calc x5 = x7 * (q * y)⁻¹ := by rw [hnode]; group
      _ = (q ^ 2)⁻¹ * (y⁻¹ * q⁻¹) := by rw [hcor, mul_inv_rev]
      _ = ((q ^ 2)⁻¹ * y⁻¹) * q⁻¹ := by rw [mul_assoc]
      _ = (y⁻¹ * (q ^ 2)⁻¹) * q⁻¹ := by rw [hcomm.eq]
      _ = y⁻¹ * ((q ^ 2)⁻¹ * q⁻¹) := by rw [mul_assoc]
      _ = y⁻¹ * (q ^ 3)⁻¹ := by
        rw [show q ^ 3 = q * q ^ 2 by rw [pow_succ']]
        rw [mul_inv_rev]
      _ = (q ^ 3 * y)⁻¹ := by rw [mul_inv_rev]
  exact ⟨hx5, by rw [hx5, inv_inv]⟩

/-- **Corner-Induced Commutator `[q³ y, p] = 1` in `OSpace`**: combining `[x₅, p] = 1`
(`ArtinLoops`) with `x₅⁻¹ = q³ y` proves that `q³ y` commutes with `p` in `PathGroup OSpace`. -/
theorem ospace_comm_q_cube_y_p :
    Commute (pathClass (bundleQ.map bundleInclusion.continuous) ^ 3 *
        pathClass (bundleY.map bundleInclusion.continuous))
      (pathClass (bundleP.map bundleInclusion.continuous)) := by
  have hp5 : Commute (pathClass (bundleP.map bundleInclusion.continuous))
      (pathClass (loopC.map bundleInclusion.continuous)) := by
    have h := bundleP_comm_loopC.map bundleInclusion
    rw [Path.map_trans, Path.map_trans] at h
    exact pathClass_commute h
  rw [← ospace_x5_eq_inv_q_cube_y.2]
  exact hp5.symm.inv_left

/-! ### Section 3 Bundled Package -/

/-- Bundled Section 3 package unifying `TransportLoops`, `NodeBasing`, and `NodeCircle`
(with `CornerLoops` and `CornerMeridian`): basepoint-change isomorphisms on `PathGroup`,
general inner-disc `nodeLoop` invariance, star-convexity of the base charts `baseA` and
`nodeBaseB`, shared-approach corner identifications, global corner relation `x₇ = q⁻²`,
exact elimination `x₅ = (q³ y)⁻¹`, and corner commutators `[q², y] = 1` and `[q³ y, p] = 1`. -/
structure NodeBasingTransportPackage where
  /-- The shared corner-approach basepoint-change isomorphism on `PathGroup OSpace`. -/
  cornerApproachIso :
    PathGroup OSpace (fillCoordinates (cornerDiscPoint, cornerAnnulusPoint)) ≃*
      PathGroup OSpace (bundleInclusion bundleBase)
  /-- Star-convexity of both base slit charts used in the node base-circle comparison. -/
  baseChartsStarConvex :
    StarConvex ℝ (1 / 2 : ℂ) baseA ∧ StarConvex ℝ (5 / 4 : ℂ) nodeBaseB ∧ nodeBaseB ⊆ baseB
  /-- Exact chart reciprocity at the corner reference point `(1 + i/64, 1 + i/8)`. -/
  cornerReferenceChart :
    fillInv ((cornerDiscPoint : ℂ), (cornerAnnulusPoint : ℂ)) =
      (cornerFiberPoint, meridianTop 1) ∧
    fillMap (cornerFiberPoint, meridianTop 1) =
      ((cornerDiscPoint : ℂ), (cornerAnnulusPoint : ℂ))
  /-- Change of basing of `loopX7` to `cornerNodeLoop` in `BundleSpace` and `OSpace`. -/
  nodeBasingHomotopy :
    loopX7.Homotopic cornerNodeLoop ∧
      (loopX7.map bundleInclusion.continuous).Homotopic
        (cornerNodeLoop.map bundleInclusion.continuous)
  /-- Simultaneous shared-approach identification of `bundleQ` and `loopX7` at the corner. -/
  sharedApproachIdent :
    pathClass (bundleQ.map bundleInclusion.continuous) =
      cornerApproachIso (pathClass cornerLocalQ) ∧
    pathClass (loopX7.map bundleInclusion.continuous) =
      cornerApproachIso (pathClass cornerLocalNode) ∧
    pathClass cornerLocalNode = (pathClass cornerLocalQ ^ 2)⁻¹
  /-- Global corner relation `x₇ = q⁻²` and `x₇ · q² = 1` in `OSpace`. -/
  globalCornerRelation :
    pathClass (loopX7.map bundleInclusion.continuous) =
      (pathClass (bundleQ.map bundleInclusion.continuous) ^ 2)⁻¹ ∧
    pathClass (loopX7.map bundleInclusion.continuous) *
      pathClass (bundleQ.map bundleInclusion.continuous) ^ 2 = 1
  /-- Corner-induced elimination `x₅ = (q³ y)⁻¹` and commutators `[q², y] = 1`, `[q³ y, p] = 1`. -/
  cornerConsequences :
    pathClass (loopC.map bundleInclusion.continuous) =
      (pathClass (bundleQ.map bundleInclusion.continuous) ^ 3 *
        pathClass (bundleY.map bundleInclusion.continuous))⁻¹ ∧
    Commute (pathClass (bundleQ.map bundleInclusion.continuous) ^ 2)
      (pathClass (bundleY.map bundleInclusion.continuous)) ∧
    Commute (pathClass (bundleQ.map bundleInclusion.continuous) ^ 3 *
        pathClass (bundleY.map bundleInclusion.continuous))
      (pathClass (bundleP.map bundleInclusion.continuous))

/-- Canonical instance of `NodeBasingTransportPackage` assembled from leaves 13–15. -/
def canonicalNodeBasingTransportPackage : NodeBasingTransportPackage where
  cornerApproachIso := basedLoopEquiv cornerApproachInO
  baseChartsStarConvex := ⟨starConvex_baseA, starConvex_nodeBaseB, nodeBaseB_subset⟩
  cornerReferenceChart :=
    ⟨cornerReference_geometry.2.2.2.1, cornerReference_geometry.2.2.2.2⟩
  nodeBasingHomotopy := ⟨loopX7_homotopic_cornerNode, loopX7_homotopic_cornerNode_inO⟩
  sharedApproachIdent := shared_cornerApproach_identifications
  globalCornerRelation := ⟨ospace_corner_identities.1, ospace_corner_identities.2.1⟩
  cornerConsequences :=
    ⟨ospace_x5_eq_inv_q_cube_y.1, ospace_comm_q_sq_y, ospace_comm_q_cube_y_p⟩

end NodeBasingTransport

/-! ## Section 4: Planar Artin Loops, Braid Comparison & Artin Node Word Package -/

section PlanarArtinBraid

/-! ### Slit-Plane Partition, Semicircle Motion & Piecewise-Linear Ramp Bounds -/

/-- Every non-real complex number belongs simultaneously to all four puncture-free slit planes. -/
theorem mem_all_four_slit_planes_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ fiberLeftSlit (-1) ∧ z ∈ fiberDoubleSlit (-1) 1 ∧
      z ∈ fiberDoubleSlit 1 3 ∧ z ∈ fiberRightSlit 3 :=
  ⟨.inl hz, .inl hz, .inl hz, .inl hz⟩

/-- The four star-convex slit planes cover the entire punctured fiber `puncturesᶜ`. -/
theorem four_slit_planes_cover_punctures_compl {z : ℂ} (hz : z ∉ punctures) :
    z ∈ fiberLeftSlit (-1) ∨ z ∈ fiberDoubleSlit (-1) 1 ∨
      z ∈ fiberDoubleSlit 1 3 ∨ z ∈ fiberRightSlit 3 := by
  by_cases him : z.im = 0
  · have hne1 : z.re ≠ -1 := fun h ↦
      hz (.inl (Complex.ext (by simpa using h) (by simpa using him)))
    have hne2 : z.re ≠ 1 := fun h ↦
      hz (.inr (.inl (Complex.ext (by simpa using h) (by simpa using him))))
    have hne3 : z.re ≠ 3 := fun h ↦
      hz (.inr (.inr (Complex.ext (by simpa using h) (by simpa using him))))
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · exact .inl (.inr hlt1)
    · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · exact .inr (.inl (.inr ⟨hgt1, hlt2⟩))
      · rcases lt_or_gt_of_ne hne3 with hlt3 | hgt3
        · exact .inr (.inr (.inl (.inr ⟨hgt2, hlt3⟩)))
        · exact .inr (.inr (.inr (.inr hgt3)))
  · exact .inl (.inl him)

/-- Exact union identity: the union of the four star-convex slit planes is `puncturesᶜ`. -/
theorem four_slit_planes_union_eq :
    fiberLeftSlit (-1) ∪ fiberDoubleSlit (-1) 1 ∪ fiberDoubleSlit 1 3 ∪ fiberRightSlit 3 =
      puncturesᶜ := by
  ext z
  simp only [mem_union, mem_compl_iff]
  constructor
  · rintro (((h | h) | h) | h)
    · exact fiberLeftSlit_neg_one_notMem z h
    · exact fiberDoubleSlit_neg_one_one_notMem z h
    · exact fiberDoubleSlit_one_three_notMem z h
    · exact fiberRightSlit_three_notMem z h
  · intro hz
    rcases four_slit_planes_cover_punctures_compl hz with h | h | h | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

/-- The piecewise-linear node ramp `nodeRamp` stays in `[0, 1]` and is monotone nondecreasing. -/
theorem nodeRamp_bounds_and_monotone :
    (∀ x : ℝ, 0 ≤ nodeRamp x ∧ nodeRamp x ≤ 1) ∧ Monotone nodeRamp := by
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · unfold nodeRamp
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · unfold nodeRamp
    exact max_le_max_left 0 (min_le_min_left 1 (by linarith))

/-- The interpolated angle factor `nodeAngleFactor r s` lies in `[0, 1]` for all `r, s ∈ I`. -/
theorem nodeAngleFactor_mem_Icc (r s : I) :
    0 ≤ nodeAngleFactor r s ∧ nodeAngleFactor r s ≤ 1 := by
  have hp0 : 0 ≤ twistProfile (Complex.normSq (meridianTail 3 s - 2)) := profile_nonneg _ _ _
  have hp1 : twistProfile (Complex.normSq (meridianTail 3 s - 2)) ≤ 1 := profile_le_one _ _ _
  have hr0 : 0 ≤ nodeRamp (s : ℝ) := (nodeRamp_bounds_and_monotone.1 _).1
  have hr1 : nodeRamp (s : ℝ) ≤ 1 := (nodeRamp_bounds_and_monotone.1 _).2
  have h0 : (0 : ℝ) ≤ r := r.property.1
  have h1 : (r : ℝ) ≤ 1 := r.property.2
  unfold nodeAngleFactor
  constructor <;> nlinarith

/-! ### Complete Artin Monodromy Action Table in `PathGroup BundleSpace bundleBase` -/

/-- First braid relation in `PathGroup BundleSpace bundleBase`: `b⁻¹ q b = p`. -/
theorem bundle_braid_q :
    (pathClass loopB)⁻¹ * pathClass bundleQ * pathClass loopB = pathClass bundleP :=
  pathClass_conj bundleQ_trans_loopB_homotopic

/-- Second braid relation in `PathGroup BundleSpace bundleBase`: `b⁻¹ p b = p q p⁻¹`. -/
theorem bundle_braid_p :
    (pathClass loopB)⁻¹ * pathClass bundleP * pathClass loopB =
      pathClass bundleP * pathClass bundleQ * (pathClass bundleP)⁻¹ := by
  simpa only [pathClass_trans, pathClass_symm, mul_assoc] using
    pathClass_conj bundleP_trans_loopB_homotopic

/-- Inverse braid relations in `PathGroup BundleSpace bundleBase`:
`b p b⁻¹ = q` and `b q b⁻¹ = q⁻¹ p q`. -/
theorem bundle_inv_braid_pq :
    pathClass loopB * pathClass bundleP * (pathClass loopB)⁻¹ = pathClass bundleQ ∧
      pathClass loopB * pathClass bundleQ * (pathClass loopB)⁻¹ =
        (pathClass bundleQ)⁻¹ * pathClass bundleP * pathClass bundleQ := by
  have hp : pathClass loopB * pathClass bundleP * (pathClass loopB)⁻¹ = pathClass bundleQ := by
    calc pathClass loopB * pathClass bundleP * (pathClass loopB)⁻¹
        = pathClass loopB * ((pathClass loopB)⁻¹ * pathClass bundleQ * pathClass loopB) *
            (pathClass loopB)⁻¹ := by rw [bundle_braid_q]
      _ = pathClass bundleQ := by group
  refine ⟨hp, ?_⟩
  have h1 : pathClass loopB *
      ((pathClass loopB)⁻¹ * pathClass bundleP * pathClass loopB) * (pathClass loopB)⁻¹ =
      pathClass bundleP := by group
  rw [bundle_braid_p] at h1
  have h2 : pathClass loopB * (pathClass bundleP * pathClass bundleQ * (pathClass bundleP)⁻¹) *
      (pathClass loopB)⁻¹ =
      (pathClass loopB * pathClass bundleP * (pathClass loopB)⁻¹) *
        (pathClass loopB * pathClass bundleQ * (pathClass loopB)⁻¹) *
        (pathClass loopB * pathClass bundleP * (pathClass loopB)⁻¹)⁻¹ := by group
  rw [h2, hp] at h1
  calc pathClass loopB * pathClass bundleQ * (pathClass loopB)⁻¹
      = (pathClass bundleQ)⁻¹ * (pathClass bundleQ *
          (pathClass loopB * pathClass bundleQ * (pathClass loopB)⁻¹) *
          (pathClass bundleQ)⁻¹) * pathClass bundleQ := by group
    _ = (pathClass bundleQ)⁻¹ * pathClass bundleP * pathClass bundleQ := by rw [h1]

/-- Stationary commutators in `PathGroup BundleSpace bundleBase`: `[b, y] = 1`, `[x₅, p] = 1`,
and `[x₇, y] = 1`. -/
theorem bundle_stationary_and_inner_commutators :
    Commute (pathClass loopB) (pathClass bundleY) ∧
      Commute (pathClass loopC) (pathClass bundleP) ∧
      Commute (pathClass loopX7) (pathClass bundleY) :=
  ⟨(pathClass_commute bundleY_comm_loopB).symm,
   (pathClass_commute bundleP_comm_loopC).symm,
   pathClass_commute loopX7_comm_bundleY⟩

/-- The half-twist `b` commutes with the product `p * q` in `PathGroup BundleSpace bundleBase`. -/
theorem bundle_comm_b_pq :
    Commute (pathClass loopB) (pathClass bundleP * pathClass bundleQ) := by
  have hconj : (pathClass loopB)⁻¹ * (pathClass bundleP * pathClass bundleQ) * pathClass loopB =
      pathClass bundleP * pathClass bundleQ := by
    calc (pathClass loopB)⁻¹ * (pathClass bundleP * pathClass bundleQ) * pathClass loopB
        = ((pathClass loopB)⁻¹ * pathClass bundleP * pathClass loopB) *
            ((pathClass loopB)⁻¹ * pathClass bundleQ * pathClass loopB) := by group
      _ = (pathClass bundleP * pathClass bundleQ * (pathClass bundleP)⁻¹) *
            pathClass bundleP := by rw [bundle_braid_p, bundle_braid_q]
      _ = pathClass bundleP * pathClass bundleQ := by group
  change pathClass loopB * (pathClass bundleP * pathClass bundleQ) =
    (pathClass bundleP * pathClass bundleQ) * pathClass loopB
  calc pathClass loopB * (pathClass bundleP * pathClass bundleQ)
      = pathClass loopB * ((pathClass loopB)⁻¹ * (pathClass bundleP * pathClass bundleQ) *
          pathClass loopB) := by rw [hconj]
    _ = (pathClass bundleP * pathClass bundleQ) * pathClass loopB := by group

/-- The square `b²` (full twist `σ₁²` over `B`) acts on both `p` and `q` by inner conjugation
by `p * q` (while fixing `y`). -/
theorem bundle_halfTwist_sq_action :
    (pathClass loopB ^ 2)⁻¹ * pathClass bundleP * pathClass loopB ^ 2 =
      (pathClass bundleP * pathClass bundleQ) * pathClass bundleP *
        (pathClass bundleP * pathClass bundleQ)⁻¹ ∧
    (pathClass loopB ^ 2)⁻¹ * pathClass bundleQ * pathClass loopB ^ 2 =
      (pathClass bundleP * pathClass bundleQ) * pathClass bundleQ *
        (pathClass bundleP * pathClass bundleQ)⁻¹ ∧
    Commute (pathClass loopB ^ 2) (pathClass bundleY) := by
  set p := pathClass bundleP
  set q := pathClass bundleQ
  set y := pathClass bundleY
  set b := pathClass loopB
  have hq : b⁻¹ * q * b = p := bundle_braid_q
  have hp : b⁻¹ * p * b = p * q * p⁻¹ := bundle_braid_p
  have hpq : b⁻¹ * (p * q) * b = p * q := bundle_comm_b_pq.inv_mul_cancel
  refine ⟨?_, ?_, bundle_stationary_and_inner_commutators.1.pow_left 2⟩
  · calc (b ^ 2)⁻¹ * p * b ^ 2
        = b⁻¹ * (b⁻¹ * p * b) * b := by rw [pow_two]; group
      _ = b⁻¹ * (p * q * p⁻¹) * b := by rw [hp]
      _ = (b⁻¹ * (p * q) * b) * (b⁻¹ * p * b)⁻¹ := by group
      _ = (p * q) * (p * q * p⁻¹)⁻¹ := by rw [hpq, hp]
      _ = (p * q) * p * (p * q)⁻¹ := by group
  · calc (b ^ 2)⁻¹ * q * b ^ 2
        = b⁻¹ * (b⁻¹ * q * b) * b := by rw [pow_two]; group
      _ = b⁻¹ * p * b := by rw [hq]
      _ = p * q * p⁻¹ := hp
      _ = (p * q) * q * (p * q)⁻¹ := by group

/-- The node enclosing-word identity `x₇ = x₅ (q y)` in `PathGroup BundleSpace bundleBase`. -/
theorem bundle_node_word :
    pathClass loopX7 = pathClass loopC * (pathClass bundleQ * pathClass bundleY) := by
  simpa only [pathClass_trans] using pathClass_eq loopX7_homotopic_loopC_QY

/-- **Pre-Filling Commutativity `[x₇, q] = 1` in `BundleSpace`**: even before the corner filling
is attached, the node regular fiber `x₇` commutes with BOTH `q` and `y` (and `q * y`)! -/
theorem bundle_comm_x7_q_and_qy :
    Commute (pathClass loopX7) (pathClass bundleQ * pathClass bundleY) ∧
      Commute (pathClass loopX7) (pathClass bundleQ) := by
  set q := pathClass bundleQ
  set y := pathClass bundleY
  set x5 := pathClass loopC
  set x7 := pathClass loopX7
  have hx7 : x7 = x5 * (q * y) := bundle_node_word
  have h5qy : Commute (q * y) x5 := pathClass_qy_comm_loopC
  have h7qy : Commute x7 (q * y) := by
    change x7 * (q * y) = (q * y) * x7
    calc x7 * (q * y) = (x5 * (q * y)) * (q * y) := by rw [hx7]
      _ = ((q * y) * x5) * (q * y) := by rw [h5qy.symm.eq]
      _ = (q * y) * (x5 * (q * y)) := by rw [mul_assoc]
      _ = (q * y) * x7 := by rw [hx7]
  refine ⟨h7qy, ?_⟩
  have h7y : Commute x7 y := bundle_stationary_and_inner_commutators.2.2
  have hmul : (x7 * q) * y = (q * x7) * y := by
    calc (x7 * q) * y = x7 * (q * y) := by rw [mul_assoc]
      _ = (q * y) * x7 := h7qy.eq
      _ = q * (y * x7) := by rw [mul_assoc]
      _ = q * (x7 * y) := by rw [h7y.symm.eq]
      _ = (q * x7) * y := by rw [mul_assoc]
  exact mul_right_cancel hmul

/-- Complete full-twist `σ₂²` monodromy action of `x₅` on `{p, q, y, q y, p q y}` in
`PathGroup BundleSpace bundleBase`. -/
theorem bundle_fullTwist_action :
    (pathClass loopC)⁻¹ * pathClass bundleP * pathClass loopC = pathClass bundleP ∧
    (pathClass loopC)⁻¹ * pathClass bundleQ * pathClass loopC =
      (pathClass bundleQ * pathClass bundleY) * pathClass bundleQ *
        (pathClass bundleQ * pathClass bundleY)⁻¹ ∧
    (pathClass loopC)⁻¹ * pathClass bundleY * pathClass loopC =
      (pathClass bundleQ * pathClass bundleY) * pathClass bundleY *
        (pathClass bundleQ * pathClass bundleY)⁻¹ ∧
    Commute (pathClass loopC) (pathClass bundleQ * pathClass bundleY) ∧
    Commute (pathClass loopC) (pathClass bundleP * pathClass bundleQ * pathClass bundleY) := by
  set p := pathClass bundleP
  set q := pathClass bundleQ
  set y := pathClass bundleY
  set x5 := pathClass loopC
  set x7 := pathClass loopX7
  have hp : Commute x5 p := bundle_stationary_and_inner_commutators.2.1
  have hqy : Commute x5 (q * y) := pathClass_qy_comm_loopC.symm
  have hx7 : x7 = x5 * (q * y) := bundle_node_word
  have h7y : Commute x7 y := bundle_stationary_and_inner_commutators.2.2
  have h7q : Commute x7 q := bundle_comm_x7_q_and_qy.2
  refine ⟨hp.inv_mul_cancel, ?_, ?_, hqy, pathClass_pqy_comm_loopB_and_loopC.2.1.symm⟩
  · calc x5⁻¹ * q * x5
        = (q * y) * (x7⁻¹ * q * x7) * (q * y)⁻¹ := by rw [hx7]; group
      _ = (q * y) * q * (q * y)⁻¹ := by rw [h7q.inv_mul_cancel]
  · calc x5⁻¹ * y * x5
        = (q * y) * (x7⁻¹ * y * x7) * (q * y)⁻¹ := by rw [hx7]; group
      _ = (q * y) * y * (q * y)⁻¹ := by rw [h7y.inv_mul_cancel]

/-! ### A-End Fixed-Hole Transport & Abelianization Factorizations -/

/-- **A-End Fixed-Hole Transport Identity in `BundleSpace`** (Paper X, l.492–504, 525–535):
comparing the twice-around regular fiber `(b x₇)⁻¹` at the hole `y` with the stationary exterior
fiber `(b x₅)⁻¹` at the outer hole `z = (p q y)⁻¹` using only the Artin monodromy relations. -/
theorem bundle_fixedHole_transport :
    pathClass bundleY * ((pathClass loopB * pathClass loopX7)⁻¹) ^ 2 =
      (pathClass bundleP * pathClass bundleQ * pathClass bundleY)⁻¹ *
        ((pathClass loopB * pathClass loopC)⁻¹) ^ 2 ∧
    pathClass bundleY * ((pathClass loopB * pathClass loopX7)⁻¹) ^ 2 =
      pathClass bundleEnclosingCircle.symm * ((pathClass loopB * pathClass loopC)⁻¹) ^ 2 := by
  set p := pathClass bundleP
  set q := pathClass bundleQ
  set y := pathClass bundleY
  set b := pathClass loopB
  set x5 := pathClass loopC
  set x7 := pathClass loopX7
  have hbq : b⁻¹ * q * b = p := bundle_braid_q
  have hby : Commute b y := bundle_stationary_and_inner_commutators.1
  have hcp : Commute x5 p := bundle_stationary_and_inner_commutators.2.1
  have hd : x7 = x5 * (q * y) := bundle_node_word
  have hcy : x5⁻¹ * y * x5 = (q * y) * y * (q * y)⁻¹ := bundle_fullTwist_action.2.2.1
  have hconj : (b * x5)⁻¹ * (q * y) * (b * x5) = p * ((q * y) * y * (q * y)⁻¹) := by
    calc (b * x5)⁻¹ * (q * y) * (b * x5)
        = (x5⁻¹ * (b⁻¹ * q * b) * x5) * (x5⁻¹ * (b⁻¹ * y * b) * x5) := by group
      _ = p * ((q * y) * y * (q * y)⁻¹) := by rw [hbq, hby.inv_mul_cancel, hcp.inv_mul_cancel, hcy]
  have hmain : y * ((b * x7)⁻¹) ^ 2 = (p * q * y)⁻¹ * ((b * x5)⁻¹) ^ 2 := by
    calc y * ((b * x7)⁻¹) ^ 2
        = y * (q * y)⁻¹ * ((b * x5)⁻¹ * (q * y) * (b * x5))⁻¹ * ((b * x5)⁻¹) ^ 2 := by
          rw [hd, pow_two, pow_two]; group
      _ = y * (q * y)⁻¹ * (p * ((q * y) * y * (q * y)⁻¹))⁻¹ * ((b * x5)⁻¹) ^ 2 := by
          rw [hconj]
      _ = (p * q * y)⁻¹ * ((b * x5)⁻¹) ^ 2 := by group
  exact ⟨hmain, by rw [pathClass_outerMeridian]; exact hmain⟩

/-- **A-End Fixed-Hole Transport Identity in `OSpace`**: pushing forward
`bundle_fixedHole_transport` along `bundleToOSpaceHom` and substituting the corner identities
`x₇ = q⁻²` and `x₅ = (q³ y)⁻¹`. -/
theorem ospace_fixedHole_transport :
    pathClass (bundleY.map bundleInclusion.continuous) *
        ((pathClass (loopB.map bundleInclusion.continuous) *
          pathClass (loopX7.map bundleInclusion.continuous))⁻¹) ^ 2 =
      (pathClass (bundleP.map bundleInclusion.continuous) *
        pathClass (bundleQ.map bundleInclusion.continuous) *
        pathClass (bundleY.map bundleInclusion.continuous))⁻¹ *
        ((pathClass (loopB.map bundleInclusion.continuous) *
          pathClass (loopC.map bundleInclusion.continuous))⁻¹) ^ 2 ∧
    pathClass (bundleY.map bundleInclusion.continuous) *
        ((pathClass (loopB.map bundleInclusion.continuous) *
          (pathClass (bundleQ.map bundleInclusion.continuous) ^ 2)⁻¹)⁻¹) ^ 2 =
      (pathClass (bundleP.map bundleInclusion.continuous) *
        pathClass (bundleQ.map bundleInclusion.continuous) *
        pathClass (bundleY.map bundleInclusion.continuous))⁻¹ *
        ((pathClass (loopB.map bundleInclusion.continuous) *
          (pathClass (bundleQ.map bundleInclusion.continuous) ^ 3 *
            pathClass (bundleY.map bundleInclusion.continuous))⁻¹)⁻¹) ^ 2 := by
  have hpush := congrArg bundleToOSpaceHom bundle_fixedHole_transport.1
  simp only [map_mul, map_pow, map_inv, bundleToOSpaceHom_pathClass] at hpush
  refine ⟨hpush, ?_⟩
  simpa only [ospace_corner, ospace_x5_eq_inv_q_cube_y.1] using hpush

/-- Abelianization constraints in `BundleSpace`: every homomorphism into an abelian group
identifies `p` with `q` and maps `x₇` to `x₅ · q · y`. -/
theorem bundle_abelianization_relations {A : Type*} [CommGroup A]
    (φ : PathGroup BundleSpace bundleBase →* A) :
    φ (pathClass bundleP) = φ (pathClass bundleQ) ∧
      φ (pathClass loopX7) =
        φ (pathClass loopC) * φ (pathClass bundleQ) * φ (pathClass bundleY) ∧
      φ (pathClass bundleEnclosingCircle.symm) =
        (φ (pathClass bundleQ) ^ 2 * φ (pathClass bundleY))⁻¹ := by
  have hpq : φ (pathClass bundleP) = φ (pathClass bundleQ) := by
    have h := congrArg φ bundle_braid_q
    simp only [map_mul, map_inv] at h
    rw [mul_comm _ (φ (pathClass bundleQ)), mul_assoc, inv_mul_cancel, mul_one] at h
    exact h.symm
  have hx7 : φ (pathClass loopX7) =
      φ (pathClass loopC) * φ (pathClass bundleQ) * φ (pathClass bundleY) := by
    have h := congrArg φ bundle_node_word
    simp only [map_mul] at h
    simpa only [mul_assoc] using h
  have hz : φ (pathClass bundleEnclosingCircle.symm) =
      (φ (pathClass bundleQ) ^ 2 * φ (pathClass bundleY))⁻¹ := by
    have h := congrArg φ pathClass_outerMeridian
    simp only [map_inv, map_mul, hpq] at h
    simpa only [pow_two] using h
  exact ⟨hpq, hx7, hz⟩

/-- Abelianization constraints in `OSpace`: every homomorphism into an abelian group is completely
determined on `{p, q, y, b, x₅, x₇, z}` by `(φ q, φ y, φ b)`. -/
theorem ospace_abelianization_relations {A : Type*} [CommGroup A]
    (φ : PathGroup OSpace (bundleInclusion bundleBase) →* A) :
    φ (pathClass (bundleP.map bundleInclusion.continuous)) =
      φ (pathClass (bundleQ.map bundleInclusion.continuous)) ∧
    φ (pathClass (loopX7.map bundleInclusion.continuous)) =
      (φ (pathClass (bundleQ.map bundleInclusion.continuous)) ^ 2)⁻¹ ∧
    φ (pathClass (loopC.map bundleInclusion.continuous)) =
      (φ (pathClass (bundleQ.map bundleInclusion.continuous)) ^ 3 *
        φ (pathClass (bundleY.map bundleInclusion.continuous)))⁻¹ ∧
    φ (pathClass (bundleEnclosingCircle.symm.map bundleInclusion.continuous)) =
      (φ (pathClass (bundleQ.map bundleInclusion.continuous)) ^ 2 *
        φ (pathClass (bundleY.map bundleInclusion.continuous)))⁻¹ := by
  have hb := bundle_abelianization_relations (φ.comp bundleToOSpaceHom)
  simp only [MonoidHom.comp_apply, bundleToOSpaceHom_pathClass] at hb
  refine ⟨hb.1, ?_, ?_, hb.2.2⟩
  · have h := congrArg φ ospace_corner
    simpa only [map_inv, map_pow] using h
  · have h := congrArg φ ospace_x5_eq_inv_q_cube_y.1
    simpa only [map_inv, map_mul, map_pow] using h

/-! ### Section 4 Bundled Package -/

/-- Bundled Section 4 package unifying `ArtinLoops`, `ArtinComparison`, `ArtinBraidP`, and
`ArtinNodeWord` (with `OuterMeridian`): slit-plane covering, piecewise-linear ramp bounds, all
three planar Artin comparisons, full monodromy action of `b`, `b²`, `x₅`, and `x₇` (including
pre-filling `[x₇, q] = 1`), A-end fixed-hole transport, and abelianization factorizations. -/
structure PlanarArtinBraidPackage where
  /-- The four star-convex slit planes cover `puncturesᶜ`. -/
  slitCover :
    fiberLeftSlit (-1) ∪ fiberDoubleSlit (-1) 1 ∪ fiberDoubleSlit 1 3 ∪ fiberRightSlit 3 =
      puncturesᶜ
  /-- The piecewise-linear node ramp is monotone and bounded in `[0, 1]`. -/
  rampSpec : (∀ x : ℝ, 0 ≤ nodeRamp x ∧ nodeRamp x ≤ 1) ∧ Monotone nodeRamp
  /-- All three planar Artin homotopy comparisons in `BundleSpace`. -/
  planarHomotopies :
    (bundleQ.trans loopB).Homotopic (loopB.trans bundleP) ∧
    (bundleP.trans loopB).Homotopic (loopB.trans ((bundleP.trans bundleQ).trans bundleP.symm)) ∧
    loopX7.Homotopic (loopC.trans (bundleQ.trans bundleY))
  /-- All three `BundleSpace` braid/node relations in `PathGroup`. -/
  braidAndNodeGroup :
    (pathClass loopB)⁻¹ * pathClass bundleQ * pathClass loopB = pathClass bundleP ∧
    (pathClass loopB)⁻¹ * pathClass bundleP * pathClass loopB =
      pathClass bundleP * pathClass bundleQ * (pathClass bundleP)⁻¹ ∧
    pathClass loopX7 = pathClass loopC * (pathClass bundleQ * pathClass bundleY)
  /-- Full-twist action of `b²` on `⟨p, q⟩` and of `x₅` on `⟨q, y⟩`, plus `[b, p q] = 1` and
  `[x₇, q] = 1` prior to corner filling. -/
  derivedMonodromy :
    Commute (pathClass loopB) (pathClass bundleP * pathClass bundleQ) ∧
    Commute (pathClass loopX7) (pathClass bundleQ) ∧
    (pathClass loopC)⁻¹ * pathClass bundleQ * pathClass loopC =
      (pathClass bundleQ * pathClass bundleY) * pathClass bundleQ *
        (pathClass bundleQ * pathClass bundleY)⁻¹ ∧
    (pathClass loopC)⁻¹ * pathClass bundleY * pathClass loopC =
      (pathClass bundleQ * pathClass bundleY) * pathClass bundleY *
        (pathClass bundleQ * pathClass bundleY)⁻¹
  /-- A-end fixed-hole transport identity in `BundleSpace` and `OSpace`. -/
  fixedHoleTransport :
    pathClass bundleY * ((pathClass loopB * pathClass loopX7)⁻¹) ^ 2 =
      pathClass bundleEnclosingCircle.symm * ((pathClass loopB * pathClass loopC)⁻¹) ^ 2 ∧
    pathClass (bundleY.map bundleInclusion.continuous) *
        ((pathClass (loopB.map bundleInclusion.continuous) *
          pathClass (loopX7.map bundleInclusion.continuous))⁻¹) ^ 2 =
      (pathClass (bundleP.map bundleInclusion.continuous) *
        pathClass (bundleQ.map bundleInclusion.continuous) *
        pathClass (bundleY.map bundleInclusion.continuous))⁻¹ *
        ((pathClass (loopB.map bundleInclusion.continuous) *
          pathClass (loopC.map bundleInclusion.continuous))⁻¹) ^ 2
  /-- Marked Artin braid relations pushed forward to `OSpace`. -/
  ospaceBraids :
    (pathClass (loopB.map bundleInclusion.continuous))⁻¹ *
      pathClass (bundleQ.map bundleInclusion.continuous) *
      pathClass (loopB.map bundleInclusion.continuous) =
      pathClass (bundleP.map bundleInclusion.continuous) ∧
    (pathClass (loopB.map bundleInclusion.continuous))⁻¹ *
      pathClass (bundleP.map bundleInclusion.continuous) *
      pathClass (loopB.map bundleInclusion.continuous) =
      pathClass (bundleP.map bundleInclusion.continuous) *
        pathClass (bundleQ.map bundleInclusion.continuous) *
        (pathClass (bundleP.map bundleInclusion.continuous))⁻¹

/-- Canonical instance of `PlanarArtinBraidPackage` assembled from leaves 7–10. -/
theorem canonicalPlanarArtinBraidPackage : PlanarArtinBraidPackage :=
  { slitCover := four_slit_planes_union_eq
    rampSpec := nodeRamp_bounds_and_monotone
    planarHomotopies :=
      ⟨bundleQ_trans_loopB_homotopic, bundleP_trans_loopB_homotopic, loopX7_homotopic_loopC_QY⟩
    braidAndNodeGroup := ⟨bundle_braid_q, bundle_braid_p, bundle_node_word⟩
    derivedMonodromy :=
      ⟨bundle_comm_b_pq, bundle_comm_x7_q_and_qy.2,
       bundle_fullTwist_action.2.1, bundle_fullTwist_action.2.2.1⟩
    fixedHoleTransport := ⟨bundle_fixedHole_transport.2, ospace_fixedHole_transport.1⟩
    ospaceBraids := ⟨ospace_braid_q, ospace_braid_p⟩ }

end PlanarArtinBraid

/-! ## Section 5: Master Bundle, Corner & Artin Monodromy Unifying Assembly -/

section MasterAssembly

/-! ### Complete Presentations in `BundleSpace` and `OSpace` -/

/-- Complete group-theoretic monodromy presentation in `PathGroup BundleSpace bundleBase`
carrying all six marked loops `(p, q, y, b, x₅, x₇)`, the positive outer meridian `z`, and
all Paper X §§2.1 & 2.3 relations prior to the corner filling. -/
structure BundleMonodromyPresentation where
  /-- Marked fiber meridian `p` (hole `-1`). -/
  p : PathGroup BundleSpace bundleBase
  /-- Marked fiber meridian `q` (hole `1`). -/
  q : PathGroup BundleSpace bundleBase
  /-- Marked fiber meridian `y` (hole `3`). -/
  y : PathGroup BundleSpace bundleBase
  /-- Marked base loop `b = x₄` around end `B` (`w = 0`). -/
  b : PathGroup BundleSpace bundleBase
  /-- Marked base loop `x₅` around end `C` (`w = 1`). -/
  x5 : PathGroup BundleSpace bundleBase
  /-- Marked inner regular fiber `x₇` at the `C`-end node. -/
  x7 : PathGroup BundleSpace bundleBase
  /-- Positive outer meridian `z = (p q y)⁻¹`. -/
  z : PathGroup BundleSpace bundleBase
  /-- The fiber subgroup `range fiberToBundleHom` equals `⟨p, q, y⟩`. -/
  fiberRange : fiberToBundleHom.range = Subgroup.closure ({p, q, y} : Set _)
  /-- Outer meridian relation `z = (p q y)⁻¹`. -/
  outerEq : z = (p * q * y)⁻¹
  /-- First braid relation `b⁻¹ q b = p`. -/
  braidQ : b⁻¹ * q * b = p
  /-- Second braid relation `b⁻¹ p b = p q p⁻¹`. -/
  braidP : b⁻¹ * p * b = p * q * p⁻¹
  /-- Stationary `B`-commutator `[b, y] = 1`. -/
  commBY : Commute b y
  /-- Stationary `C`-commutator `[x₅, p] = 1`. -/
  commX5P : Commute x5 p
  /-- Node enclosing-word relation `x₇ = x₅ (q y)`. -/
  nodeWord : x7 = x5 * (q * y)
  /-- Inner node commutators `[x₇, y] = 1` and `[x₇, q] = 1`. -/
  commX7QY : Commute x7 y ∧ Commute x7 q
  /-- Centrality of the outer meridian `z` under both `b` and `x₅`. -/
  outerCentral : Commute z b ∧ Commute z x5
  /-- A-end fixed-hole transport identity `y ((b x₇)⁻¹)² = z ((b x₅)⁻¹)²`. -/
  fixedHole : y * ((b * x7)⁻¹) ^ 2 = z * ((b * x5)⁻¹) ^ 2

/-- Canonical `BundleMonodromyPresentation` built from the explicit marked loops of
`BundleSpace`. -/
def canonicalBundleMonodromyPresentation : BundleMonodromyPresentation where
  p := pathClass bundleP
  q := pathClass bundleQ
  y := pathClass bundleY
  b := pathClass loopB
  x5 := pathClass loopC
  x7 := pathClass loopX7
  z := pathClass bundleEnclosingCircle.symm
  fiberRange := range_fiberToBundleHom
  outerEq := pathClass_outerMeridian
  braidQ := bundle_braid_q
  braidP := bundle_braid_p
  commBY := bundle_stationary_and_inner_commutators.1
  commX5P := bundle_stationary_and_inner_commutators.2.1
  nodeWord := bundle_node_word
  commX7QY := ⟨bundle_stationary_and_inner_commutators.2.2, bundle_comm_x7_q_and_qy.2⟩
  outerCentral :=
    ⟨pathClass_pqy_comm_loopB_and_loopC.2.2.1, pathClass_pqy_comm_loopB_and_loopC.2.2.2⟩
  fixedHole := bundle_fixedHole_transport.2

/-- **Marked-Subgroup Collapse in `OSpace`**: after attaching the corner filling, the six marked
classes `{p, q, y, b, x₅, x₇}` generate the exact same subgroup of `PathGroup OSpace` as the four
classes `{p, q, y, b}` (and even `{q, y, b}`, since `p = b⁻¹ q b`!). -/
theorem ospace_marked_subgroup_collapse :
    let p := pathClass (bundleP.map bundleInclusion.continuous)
    let q := pathClass (bundleQ.map bundleInclusion.continuous)
    let y := pathClass (bundleY.map bundleInclusion.continuous)
    let b := pathClass (loopB.map bundleInclusion.continuous)
    let x5 := pathClass (loopC.map bundleInclusion.continuous)
    let x7 := pathClass (loopX7.map bundleInclusion.continuous)
    Subgroup.closure ({p, q, y, b, x5, x7} : Set (PathGroup OSpace (bundleInclusion bundleBase))) =
      Subgroup.closure ({q, y, b} : Set (PathGroup OSpace (bundleInclusion bundleBase))) := by
  intro p q y b x5 x7
  apply le_antisymm
  · rw [Subgroup.closure_le]
    set S : Subgroup (PathGroup OSpace (bundleInclusion bundleBase)) :=
      Subgroup.closure {q, y, b}
    have hq : q ∈ S := Subgroup.subset_closure (.inl rfl)
    have hy : y ∈ S := Subgroup.subset_closure (.inr (.inl rfl))
    have hb : b ∈ S := Subgroup.subset_closure (.inr (.inr rfl))
    have hp : p ∈ S := by
      have h : b⁻¹ * q * b = p := ospace_braid_q
      rw [← h]
      exact S.mul_mem (S.mul_mem (S.inv_mem hb) hq) hb
    have hx7 : x7 ∈ S := by
      have h : x7 = (q ^ 2)⁻¹ := ospace_corner
      rw [h]
      exact S.inv_mem (S.pow_mem hq 2)
    have hx5 : x5 ∈ S := by
      have h : x5 = (q ^ 3 * y)⁻¹ := ospace_x5_eq_inv_q_cube_y.1
      rw [h]
      exact S.inv_mem (S.mul_mem (S.pow_mem hq 3) hy)
    rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hp
    · exact hq
    · exact hy
    · exact hb
    · exact hx5
    · exact hx7
  · apply Subgroup.closure_mono
    rintro g (rfl | rfl | rfl)
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))

/-- Complete `FundamentalGroup` translation of the `OSpace` monodromy and corner relations via
`pathGroupEquiv` (reversed-loop convention). -/
theorem ospace_fundamentalGroup_relations :
    let fp := FundamentalGroup.fromPath (.mk (bundleP.map bundleInclusion.continuous).symm)
    let fq := FundamentalGroup.fromPath (.mk (bundleQ.map bundleInclusion.continuous).symm)
    let fy := FundamentalGroup.fromPath (.mk (bundleY.map bundleInclusion.continuous).symm)
    let fb := FundamentalGroup.fromPath (.mk (loopB.map bundleInclusion.continuous).symm)
    let fx5 := FundamentalGroup.fromPath (.mk (loopC.map bundleInclusion.continuous).symm)
    let fx7 := FundamentalGroup.fromPath (.mk (loopX7.map bundleInclusion.continuous).symm)
    fb⁻¹ * fq * fb = fp ∧
    fb⁻¹ * fp * fb = fp * fq * fp⁻¹ ∧
    Commute fb fy ∧
    Commute fx5 fp ∧
    fx7 = fx5 * (fq * fy) ∧
    Commute fx7 fy ∧
    fx7 = (fq ^ 2)⁻¹ ∧
    fx5 = (fq ^ 3 * fy)⁻¹ := by
  intro fp fq fy fb fx5 fx7
  let e := pathGroupEquiv (X := OSpace) (x := bundleInclusion bundleBase)
  have h1 := congrArg e ospace_braid_q
  have h2 := congrArg e ospace_braid_p
  have h3 : Commute (pathClass (loopB.map bundleInclusion.continuous))
      (pathClass (bundleY.map bundleInclusion.continuous)) := by
    have h := bundleY_comm_loopB.symm.map bundleInclusion
    rw [Path.map_trans, Path.map_trans] at h
    exact pathClass_commute h
  have h4 : Commute (pathClass (loopC.map bundleInclusion.continuous))
      (pathClass (bundleP.map bundleInclusion.continuous)) := by
    have h := bundleP_comm_loopC.symm.map bundleInclusion
    rw [Path.map_trans, Path.map_trans] at h
    exact pathClass_commute h
  have h5 : pathClass (loopX7.map bundleInclusion.continuous) =
      pathClass (loopC.map bundleInclusion.continuous) *
        (pathClass (bundleQ.map bundleInclusion.continuous) *
          pathClass (bundleY.map bundleInclusion.continuous)) := by
    simpa only [pathClass_trans] using pathClass_eq loopX7_homotopic_loopC_QY_inO
  have h6 : Commute (pathClass (loopX7.map bundleInclusion.continuous))
      (pathClass (bundleY.map bundleInclusion.continuous)) :=
    pathClass_commute loopX7_comm_bundleY_inO
  have h7 := congrArg e ospace_corner
  have h8 := congrArg e ospace_x5_eq_inv_q_cube_y.1
  have h5' := congrArg e h5
  simp only [map_mul, map_inv, map_pow] at h1 h2 h5' h7 h8
  exact ⟨h1, h2, h3.map e, h4.map e, h5', h6.map e, h7, h8⟩

/-- Complete group-theoretic monodromy and corner presentation in
`PathGroup OSpace (bundleInclusion bundleBase)` unifying all 15 leaf modules. -/
structure OSpaceMonodromyPresentation where
  /-- Marked fiber meridian `p` in `OSpace`. -/
  p : PathGroup OSpace (bundleInclusion bundleBase)
  /-- Marked fiber meridian `q` in `OSpace`. -/
  q : PathGroup OSpace (bundleInclusion bundleBase)
  /-- Marked fiber meridian `y` in `OSpace`. -/
  y : PathGroup OSpace (bundleInclusion bundleBase)
  /-- Marked base loop `b = x₄` in `OSpace`. -/
  b : PathGroup OSpace (bundleInclusion bundleBase)
  /-- Marked base loop `x₅` in `OSpace`. -/
  x5 : PathGroup OSpace (bundleInclusion bundleBase)
  /-- Marked node regular fiber `x₇` in `OSpace`. -/
  x7 : PathGroup OSpace (bundleInclusion bundleBase)
  /-- Positive outer meridian `z = (p q y)⁻¹` in `OSpace`. -/
  z : PathGroup OSpace (bundleInclusion bundleBase)
  /-- The fiber image `range fiberToOSpaceHom` equals `⟨p, q, y⟩`. -/
  fiberRange : fiberToOSpaceHom.range = Subgroup.closure ({p, q, y} : Set _)
  /-- Outer meridian relation `z = (p q y)⁻¹`. -/
  outerEq : z = (p * q * y)⁻¹
  /-- First braid relation `b⁻¹ q b = p` (2.4). -/
  braidQ : b⁻¹ * q * b = p
  /-- Second braid relation `b⁻¹ p b = p q p⁻¹` (2.4). -/
  braidP : b⁻¹ * p * b = p * q * p⁻¹
  /-- Stationary `B`-commutator `[b, y] = 1` (2.4). -/
  commBY : Commute b y
  /-- Stationary `C`-commutator `[x₅, p] = 1` (2.5). -/
  commX5P : Commute x5 p
  /-- Node enclosing-word relation `x₇ = x₅ (q y)` (2.5). -/
  nodeWord : x7 = x5 * (q * y)
  /-- Inner node commutator `[x₇, y] = 1` (2.5). -/
  commX7Y : Commute x7 y
  /-- Global corner relation `x₇ = q⁻²` (2.5 / X l.513–516, 740–743). -/
  cornerRel : x7 = (q ^ 2)⁻¹
  /-- Corner-induced elimination `x₅ = (q³ y)⁻¹`. -/
  x5Elim : x5 = (q ^ 3 * y)⁻¹
  /-- Corner-induced commutators `[q², y] = 1` and `[q³ y, p] = 1`. -/
  cornerComms : Commute (q ^ 2) y ∧ Commute (q ^ 3 * y) p
  /-- Marked-subgroup collapse `⟨p, q, y, b, x₅, x₇⟩ = ⟨q, y, b⟩`. -/
  subgroupCollapse :
    Subgroup.closure ({p, q, y, b, x5, x7} : Set _) = Subgroup.closure ({q, y, b} : Set _)

/-- Canonical `OSpaceMonodromyPresentation` built from the explicit marked loops of `OSpace`. -/
def canonicalOSpaceMonodromyPresentation : OSpaceMonodromyPresentation where
  p := pathClass (bundleP.map bundleInclusion.continuous)
  q := pathClass (bundleQ.map bundleInclusion.continuous)
  y := pathClass (bundleY.map bundleInclusion.continuous)
  b := pathClass (loopB.map bundleInclusion.continuous)
  x5 := pathClass (loopC.map bundleInclusion.continuous)
  x7 := pathClass (loopX7.map bundleInclusion.continuous)
  z := pathClass (bundleEnclosingCircle.symm.map bundleInclusion.continuous)
  fiberRange := range_fiberToOSpaceHom
  outerEq := by
    have h := congrArg bundleToOSpaceHom pathClass_outerMeridian
    simpa only [map_inv, map_mul, bundleToOSpaceHom_pathClass] using h
  braidQ := ospace_braid_q
  braidP := ospace_braid_p
  commBY := by
    have h := bundleY_comm_loopB.symm.map bundleInclusion
    rw [Path.map_trans, Path.map_trans] at h
    exact pathClass_commute h
  commX5P := by
    have h := bundleP_comm_loopC.symm.map bundleInclusion
    rw [Path.map_trans, Path.map_trans] at h
    exact pathClass_commute h
  nodeWord := by
    simpa only [pathClass_trans] using pathClass_eq loopX7_homotopic_loopC_QY_inO
  commX7Y := pathClass_commute loopX7_comm_bundleY_inO
  cornerRel := ospace_corner
  x5Elim := ospace_x5_eq_inv_q_cube_y.1
  cornerComms := ⟨ospace_comm_q_sq_y, ospace_comm_q_cube_y_p⟩
  subgroupCollapse := ospace_marked_subgroup_collapse

/-! ### Top-Level Master Unifying Assembly -/

/-- Top-level unifying assembly bundling all four pillars and both complete group presentations
across all 15 `Paper.Manifold` bundle, corner, fiber, node, and Artin leaf modules:
- Pillar 1 (`bundleCorner`): `Bundle`, `BundleLoops`, `Corner`, `CornerLoops`, `CornerMeridian`,
  `OuterMeridian`;
- Pillar 2 (`fiberGen`): `FiberMeridians`, `FiberGeneration`;
- Pillar 3 (`nodeTransport`): `TransportLoops`, `NodeBasing`, `NodeCircle`;
- Pillar 4 (`artinBraid`): `ArtinLoops`, `ArtinComparison`, `ArtinBraidP`, `ArtinNodeWord`. -/
structure BundleCornerArtinMonodromyMasterAssembly where
  /-- Pillar 1: four-holed sphere bundle, corner filling, contracting disc, outer/C-node loops. -/
  bundleCorner : BundleCornerDiscPackage
  /-- Pillar 2: punctured-fiber Artin meridians, van Kampen generation, monodromy normality. -/
  fiberGen : FiberMeridiansGenerationPackage
  /-- Pillar 3: basepoint-change transport, corner basing, base-circle comparison, corner law. -/
  nodeTransport : NodeBasingTransportPackage
  /-- Pillar 4: slit-plane cover, three planar Artin comparisons, fixed-hole transport. -/
  artinBraid : PlanarArtinBraidPackage
  /-- Complete pre-filling monodromy presentation in `PathGroup BundleSpace bundleBase`. -/
  bundlePresentation : BundleMonodromyPresentation
  /-- Complete post-filling monodromy and corner presentation in `PathGroup OSpace`. -/
  ospacePresentation : OSpaceMonodromyPresentation

/-- Canonical instance of `BundleCornerArtinMonodromyMasterAssembly` unifying all 15 leaves. -/
def canonicalBundleCornerArtinMonodromyMasterAssembly :
    BundleCornerArtinMonodromyMasterAssembly where
  bundleCorner := canonicalBundleCornerDiscPackage
  fiberGen := canonicalFiberMeridiansGenerationPackage
  nodeTransport := canonicalNodeBasingTransportPackage
  artinBraid := canonicalPlanarArtinBraidPackage
  bundlePresentation := canonicalBundleMonodromyPresentation
  ospacePresentation := canonicalOSpaceMonodromyPresentation

/-! ### Combined Monodromy Theorems -/

/-- **Four-Holed Sphere Bundle, Corner-Filling Disc & Enclosing Centralities:**
Combines `Bundle`, `BundleLoops`, `Corner`, `CornerLoops`, `CornerMeridian`, and
`OuterMeridian`:
1. The base charts `baseA ∪ baseB` and the bundle projection `BundleSpace.proj` both have exact
   image `ℂ \ {0, 1}`, and every fiber loop lies in `ker bundleProjHom`;
2. On the entire punctured corner attaching block `fillSet \ {α = 0}`, the inverse monomial chart
   `fillInv` avoids all punctures and trivializes the bundle transitions `pw (±1)`;
3. Every loop in a contracting disc `fillSlice β hβ` is nullhomotopic in `OSpace`, and every
   product loop satisfies the corner-slope relation `(δ, γ⁻²) · (refl, γ)² = 1`;
4. The radius-6 outer enclosing loop `p q y` commutes with both `loopB` and `loopC`, and the
   stationary `C`-node circle `q y` commutes with `loopC`. -/
theorem master_bundle_corner_geometry_and_monodromy :
    baseA ∪ baseB = {w : ℂ | w ≠ 0 ∧ w ≠ 1} ∧
    range BundleSpace.proj = {w : ℂ | w ≠ 0 ∧ w ≠ 1} ∧
    (∀ (γ : Path fiberBase fiberBase) (hγ : ∀ s, γ s ∉ punctures),
      bundleProjHom (pathClass (fiberLoop γ hγ)) = 1) ∧
    (∀ {q : ℂ × ℂ}, q ∈ fillSet → q.1 ≠ 0 →
      (fillInv q).1 ∉ punctures ∧
        (∀ s : ℝ, s = 1 ∨ s = -1 → pw s (fillInv q).2 (fillInv q).1 = (fillInv q).1)) ∧
    (∀ (β : ℂ) (hβ : 1 / 2 < ‖β‖ ∧ ‖β‖ < 2) (a : Metric.ball (0 : ℂ) (1 / 4)) (γ : Path a a),
      pathClass (γ.map (fillSlice β hβ).continuous) = 1) ∧
    pathClass bundleEnclosingCircle.symm =
      (pathClass bundleP * pathClass bundleQ * pathClass bundleY)⁻¹ ∧
    Commute (pathClass bundleP * pathClass bundleQ * pathClass bundleY) (pathClass loopB) ∧
    Commute (pathClass bundleP * pathClass bundleQ * pathClass bundleY) (pathClass loopC) ∧
    Commute (pathClass bundleQ * pathClass bundleY) (pathClass loopC) := by
  let M := canonicalBundleCornerArtinMonodromyMasterAssembly
  exact ⟨M.bundleCorner.baseCover, M.bundleCorner.projRange, M.bundleCorner.fiberInProjKer,
    M.bundleCorner.cornerTransitionTrivial, M.bundleCorner.contractingDiscTrivial,
    M.bundleCorner.outerAndNodeCentrality.1, M.bundleCorner.outerAndNodeCentrality.2.1,
    M.bundleCorner.outerAndNodeCentrality.2.2.1, M.bundleCorner.outerAndNodeCentrality.2.2.2⟩

/-- **Punctured-Fiber Generation, Artin Monodromy Normality & A-End Transport:**
Combines `FiberMeridians`, `FiberGeneration`, `TransportLoops`, `ArtinLoops`, `ArtinComparison`,
`ArtinBraidP`, `ArtinNodeWord`, and `OuterMeridian`:
1. The three pairwise-disjoint Artin meridians generate `PathGroup (puncturesᶜ) puncturedFiberBase`,
   and their image in `PathGroup BundleSpace bundleBase` is `F = ⟨p, q, y⟩ ⊆ ker bundleProjHom`;
2. Conjugation by `loopB` and by `loopC` both normalize `F`, realizing the explicit Artin braid
   action `σ₁` (`b⁻¹ q b = p`, `b⁻¹ p b = p q p⁻¹`, `[b, y] = 1`) and full-twist inner action `σ₂²`
   (`x₅⁻¹ q x₅ = (q y) q (q y)⁻¹`, `x₅⁻¹ y x₅ = (q y) y (q y)⁻¹`, `[x₅, p] = 1`);
3. The node regular fiber satisfies `x₇ = x₅ (q y)` and commutes with BOTH `q` and `y` already in
   `BundleSpace`;
4. The A-end fixed-hole transport identity `y ((b x₇)⁻¹)² = z ((b x₅)⁻¹)²` holds in
   `PathGroup BundleSpace bundleBase`. -/
theorem master_fiber_generation_and_monodromy_normality :
    Subgroup.closure
      ({pathClass (fiberMeridian (-1) (.inl rfl)),
        pathClass (fiberMeridian 1 (.inr (.inl rfl))),
        pathClass (fiberMeridian 3 (.inr (.inr rfl)))} :
        Set (PathGroup ↥(puncturesᶜ : Set ℂ) puncturedFiberBase)) = ⊤ ∧
    fiberToBundleHom.range =
      Subgroup.closure ({pathClass bundleP, pathClass bundleQ, pathClass bundleY} :
        Set (PathGroup BundleSpace bundleBase)) ∧
    bundleProjHom.comp fiberToBundleHom = 1 ∧
    (∀ g ∈ fiberToBundleHom.range,
      (pathClass loopB)⁻¹ * g * pathClass loopB ∈ fiberToBundleHom.range ∧
      (pathClass loopC)⁻¹ * g * pathClass loopC ∈ fiberToBundleHom.range) ∧
    (pathClass loopB)⁻¹ * pathClass bundleQ * pathClass loopB = pathClass bundleP ∧
    (pathClass loopB)⁻¹ * pathClass bundleP * pathClass loopB =
      pathClass bundleP * pathClass bundleQ * (pathClass bundleP)⁻¹ ∧
    pathClass loopX7 = pathClass loopC * (pathClass bundleQ * pathClass bundleY) ∧
    Commute (pathClass loopX7) (pathClass bundleQ) ∧
    Commute (pathClass loopX7) (pathClass bundleY) ∧
    pathClass bundleY * ((pathClass loopB * pathClass loopX7)⁻¹) ^ 2 =
      pathClass bundleEnclosingCircle.symm * ((pathClass loopB * pathClass loopC)⁻¹) ^ 2 := by
  let M := canonicalBundleCornerArtinMonodromyMasterAssembly
  exact ⟨M.fiberGen.pathGroupGen, M.fiberGen.bundleFiberRange, M.fiberGen.projCompZero,
    fun g hg ↦ ⟨(M.fiberGen.monodromyNormality.1 g hg).1,
                (M.fiberGen.monodromyNormality.2 g hg).1⟩,
    M.artinBraid.braidAndNodeGroup.1, M.artinBraid.braidAndNodeGroup.2.1,
    M.artinBraid.braidAndNodeGroup.2.2, M.artinBraid.derivedMonodromy.2.1,
    M.bundlePresentation.commX7QY.1, M.artinBraid.fixedHoleTransport.1⟩

/-- **Combined `OSpace` Bundle, Corner & Artin Monodromy Theorem:**
Combines the 15 `Paper.Manifold` bundle, corner, fiber, node, and Artin modules
(Paper X, §§2.1 & 2.3):
constructs `OSpaceMonodromyPresentation` satisfying relations (2.4)–(2.5) plus the global corner
relation `x₇ = q⁻²` along the shared corner approach `cornerApproachInO`, the elimination
`x₅ = (q³ y)⁻¹`, the corner commutators `[q², y] = 1` and `[q³ y, p] = 1`, the marked-subgroup
collapse `⟨p, q, y, b, x₅, x₇⟩ = ⟨q, y, b⟩`, the A-end fixed-hole transport identity in `OSpace`,
and the abelianization factorization through `(q, y, b)`. -/
theorem master_ospace_corner_artin_monodromy_end_to_end :
    ∃ P : OSpaceMonodromyPresentation,
      fiberToOSpaceHom.range = Subgroup.closure ({P.p, P.q, P.y} : Set _) ∧
      P.b⁻¹ * P.q * P.b = P.p ∧
      P.b⁻¹ * P.p * P.b = P.p * P.q * P.p⁻¹ ∧
      Commute P.b P.y ∧
      Commute P.x5 P.p ∧
      P.x7 = P.x5 * (P.q * P.y) ∧
      Commute P.x7 P.y ∧
      P.x7 = (P.q ^ 2)⁻¹ ∧
      P.x5 = (P.q ^ 3 * P.y)⁻¹ ∧
      Commute (P.q ^ 2) P.y ∧
      Commute (P.q ^ 3 * P.y) P.p ∧
      Subgroup.closure ({P.p, P.q, P.y, P.b, P.x5, P.x7} : Set _) =
        Subgroup.closure ({P.q, P.y, P.b} : Set _) ∧
      P.y * ((P.b * P.x7)⁻¹) ^ 2 = P.z * ((P.b * P.x5)⁻¹) ^ 2 := by
  let M := canonicalBundleCornerArtinMonodromyMasterAssembly
  let P := M.ospacePresentation
  refine ⟨P, P.fiberRange, P.braidQ, P.braidP, P.commBY, P.commX5P, P.nodeWord, P.commX7Y,
    P.cornerRel, P.x5Elim, P.cornerComms.1, P.cornerComms.2, P.subgroupCollapse, ?_⟩
  rw [P.outerEq]
  exact ospace_fixedHole_transport.1

end MasterAssembly

end ExoticS4.Paper.Manifold.BundleCornerArtinMonodromyAssembly
