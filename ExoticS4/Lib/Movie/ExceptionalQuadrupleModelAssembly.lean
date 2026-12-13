/-
Unified pure-library assembly for the Carter–Saito exceptional quadruple-point
(MM10) movie model, exceptional triple/branch models (MM5–MM8), model families,
two-parameter moduli, regular stills, signed reference words, placed framed
diagrams, stationary collars, curvature obstruction, boundary rescaling,
affine tangent admission, supported graph deformations, and independent depth
levels (GM.2/GM.3; Paper F l.587–601, 1272–1319; Bar–Natan Figs. 11–13;
Queffelec–Walker §4.4, §4.9).
-/
module

public import ExoticS4.Lib.Movie.ExceptionalQuadruple
public import ExoticS4.Lib.Movie.ExceptionalTriple
public import ExoticS4.Lib.Movie.ExceptionalBranchMovies
public import ExoticS4.Lib.Movie.ExceptionalModel
public import ExoticS4.Lib.Movie.ExceptionalModelFamily
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleFamily
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleStills
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleWord
public import ExoticS4.Lib.Movie.ExceptionalQuadruplePlacedStills
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleCollar
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleCurvature
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleBoundary
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleTangent
public import ExoticS4.Lib.Movie.ExceptionalGraphDeformation
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleDepth

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exceptional Quadruple-Model Unifying Assembly

This pure-library assembly unifies fifteen `ExoticS4.Lib.Movie.Exceptional*`
leaves into five cohesive geometric, algebraic, and topological packages covering
the Carter–Saito exceptional movie-move catalogue and the complete MM10
quadruple-point model architecture (Paper F l.587–601, 1272–1319; Bar–Natan
Figs. 11–13; Queffelec–Walker §4.4, §4.9):

1. **Section 1 — Exceptional Triple, Quadruple & Branch-Movie Model Package**:
   Unifies `ExceptionalQuadruple`, `ExceptionalTriple`,
   `ExceptionalBranchMovies`, `ExceptionalModel`, and `ExceptionalModelFamily`,
   packaging the four-sheet affine quadruple geometry, ambient disjointness and
   flag-packing embeddings, MM5 fold trichotomy, MM6 R3-before-R2 separation,
   MM7 branch crossing-determinant characterization, MM8 branch-through-sheet
   event ordering, the full 16-kind smooth catalogue, `SameSides` equivalence
   algebra, `ChamberPath` operations, and connected model-family comparisons.

2. **Section 2 — Quadruple Families, Stills, Words & Placed Stills Package**:
   Unifies `ExceptionalQuadrupleFamily`, `ExceptionalQuadrupleStills`,
   `ExceptionalQuadrupleWord`, and `ExceptionalQuadruplePlacedStills`, bundling
   the contractible two-parameter chamber `(m, r) ∈ (1, ∞) × (0, ∞)`, joint
   `(m, r)` flag rigidity, strict interleaving of the five gap heights with the
   four R3 levels, chamber-wide invariance of all crossing orders and signs,
   certified R3 word edits (`[3, 1, 0, 2]` vs `[2, 0, 1, 3]`), placed framed
   diagrams with zero self-writhe, and blackboard transport across all ten
   reference stills.

3. **Section 3 — Framed Collars, Curvature Obstruction & Boundary Geometry**:
   Unifies `ExceptionalQuadrupleCollar`, `ExceptionalQuadrupleCurvature`, and
   `ExceptionalQuadrupleBoundary`, combining stationary braid-end collars,
   triple-free movie-height collars, additive collar-shear groups preserving
   full normal coordinates, the second-order curvature obstruction to affine
   straightening across all of `heightSlopeFamily`, and its chamber-path
   resolution via order-preserving boundary rescaling.

4. **Section 4 — Tangent Deformations, Graph Deformations & Depth Levels**:
   Unifies `ExceptionalQuadrupleTangent`, `ExceptionalGraphDeformation`, and
   `ExceptionalQuadrupleDepth`, linking rank-safe affine catalogue admission
   (`ModelChart`) directly into `heightSlopeFamily`, compactly supported
   Hadamard tangent deformations with uniform strict triple-height ordering,
   and fiberwise-increasing ambient depth flattenings coupled with independent
   arbitrary-level tube shears.

5. **Section 5 — Combined Exceptional Quadruple-Model Assembly**:
   Packages the reference MM10 atlas (`ExceptionalQuadrupleReferenceAtlas`),
   the germ-to-reference normalization structure (`ExceptionalQuadrupleGermPipeline`),
   and the combined assembly theorem across fifteen modules.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadrupleModelAssembly

open Set Filter Function
open scoped ContDiff Manifold Topology unitInterval

/-! ### Section 1: Exceptional Triple, Quadruple & Branch-Movie Model Package -/

section TripleQuadrupleBranchModels

open ExceptionalQuadruple (Plane Projected Ambient sheetEquation sheet tripleHeight triplePoint
  direction planarDet incidenceCoordinates orderedParameters)

/-- Packing planar movie coordinates into `FlagAmbientSpace` is a linear
equivalence, hence injective and a smooth homeomorphism. -/
def packEquiv : Ambient ≃ₗ[ℝ] FlagAmbientSpace where
  toFun := ExceptionalModel.pack
  invFun z := (((z.1.1, z.1.2.1), z.1.2.2), z.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ExceptionalModel.pack` is injective. -/
theorem pack_injective : Injective ExceptionalModel.pack :=
  packEquiv.injective

/-- `ExceptionalModel.pack` is a smooth diffeomorphism of ambient spaces. -/
theorem smooth_pack : ContDiff ℝ ∞ ExceptionalModel.pack := by
  fun_prop [ExceptionalModel.pack]

/-- The inverse of `ExceptionalModel.pack` is smooth. -/
theorem smooth_pack_symm : ContDiff ℝ ∞ packEquiv.symm := by
  change ContDiff ℝ ∞ (fun z : FlagAmbientSpace => (((z.1.1, z.1.2.1), z.1.2.2), z.2))
  fun_prop

/-- `ExceptionalModel.pack` is a topological embedding. -/
theorem isEmbedding_pack : Topology.IsEmbedding ExceptionalModel.pack :=
  (Homeomorph.mk packEquiv.toEquiv smooth_pack.continuous smooth_pack_symm.continuous).isEmbedding

/-- Every sheet of the MM10 model lies at constant depth equal to its index. -/
theorem sheet_depth (m s : ℝ) (i : Fin 4) (q : Plane) :
    (sheet m s i q).2 = (i.val : ℝ) := by
  fin_cases i <;> simp [sheet]

/-- Distinct sheets of the MM10 model are disjoint in four-dimensional ambient
space at every outer time and slope parameter. -/
theorem quadruple_sheets_disjoint_ambient (m s : ℝ) {i j : Fin 4} (hij : i ≠ j)
    (q q' : Plane) : sheet m s i q ≠ sheet m s j q' := by
  intro h
  have hd := congrArg Prod.snd h
  rw [sheet_depth, sheet_depth] at hd
  exact hij (Fin.ext (Nat.cast_injective hd))

/-- Distinct packed MM10 sheets have disjoint images in `FlagAmbientSpace`. -/
theorem packed_quadruple_sheets_disjoint (m s : ℝ) {i j : Fin 4} (hij : i ≠ j)
    (q q' : Plane) :
    ExceptionalModel.pack (sheet m s i q) ≠ ExceptionalModel.pack (sheet m s j q') :=
  fun h => quadruple_sheets_disjoint_ambient m s hij q q' (pack_injective h)

/-- Each packed MM10 sheet is a topological embedding into `FlagAmbientSpace`. -/
theorem isEmbedding_packed_sheet (m s : ℝ) (i : Fin 4) :
    Topology.IsEmbedding (fun q => ExceptionalModel.pack (sheet m s i q)) :=
  isEmbedding_pack.comp (ExceptionalQuadruple.isEmbedding_sheet m s i)

/-- Negating the outer time negates all four affine triple heights. -/
theorem tripleHeight_neg_symm (m s : ℝ) (i : Fin 4) :
    tripleHeight m (-s) i = -tripleHeight m s i := by
  fin_cases i <;> simp [tripleHeight, neg_div]

/-- Negating the outer time negates all four affine triple points. -/
theorem triplePoint_neg_symm (m s : ℝ) (i : Fin 4) :
    triplePoint m (-s) i = -triplePoint m s i := by
  fin_cases i <;> simp [triplePoint, tripleHeight, neg_div]

/-- At zero outer time all four triple events collapse to the central height `0`. -/
theorem tripleHeight_zero (m : ℝ) (i : Fin 4) : tripleHeight m 0 i = 0 := by
  fin_cases i <;> simp [tripleHeight]

/-- At zero outer time all four triple points collapse to the origin. -/
theorem triplePoint_zero (m : ℝ) (i : Fin 4) : triplePoint m 0 i = 0 := by
  fin_cases i <;> simp [triplePoint, tripleHeight]

/-- For `1 < m` and any nonzero outer time `s ≠ 0`, the four R3 triple heights
are pairwise distinct. -/
theorem tripleHeight_injective {m s : ℝ} (hm : 1 < m) (hs : s ≠ 0) :
    Injective (tripleHeight m s) := by
  intro i j hij
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · obtain ⟨h20, h01, h13⟩ := ExceptionalQuadruple.triple_order_neg hm hneg
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | rfl | exfalso; linarith
  · obtain ⟨h31, h10, h02⟩ := ExceptionalQuadruple.triple_order_pos hm hpos
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | rfl | exfalso; linarith

/-- Complete sign-trichotomy of the four affine R3 triple heights in `m > 1`:
strictly ordered `3 < 1 < 0 < 2` for `s > 0`, reversed `2 < 0 < 1 < 3` for
`s < 0`, and all equal to `0` at `s = 0`. -/
theorem triple_order_trichotomy {m : ℝ} (hm : 1 < m) (s : ℝ) :
    (0 < s → tripleHeight m s 3 < tripleHeight m s 1 ∧
        tripleHeight m s 1 < tripleHeight m s 0 ∧
        tripleHeight m s 0 < tripleHeight m s 2) ∧
    (s < 0 → tripleHeight m s 2 < tripleHeight m s 0 ∧
        tripleHeight m s 0 < tripleHeight m s 1 ∧
        tripleHeight m s 1 < tripleHeight m s 3) ∧
    (s = 0 → ∀ i, tripleHeight m s i = 0) :=
  ⟨fun hs => ExceptionalQuadruple.triple_order_pos hm hs,
    fun hs => ExceptionalQuadruple.triple_order_neg hm hs,
    fun hs i => hs ▸ tripleHeight_zero m i⟩

/-- Bundled geometric package for the one-parameter affine quadruple-point
(MM10) model at slope `m > 1` (F l.599–601, Queffelec–Walker §4.4, §4.9). -/
structure QuadrupleAffineGeometry (m : ℝ) where
  /-- Slope lies in the positive chamber `1 < m`. -/
  slope_gt_one : 1 < m
  /-- The four sheets are jointly smooth in `(s, u, t)`. -/
  smooth : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : ℝ × Plane => sheet m z.1 i z.2)
  /-- Each sheet embeds into `Ambient` at every outer time. -/
  embedded : ∀ s (i : Fin 4), Topology.IsEmbedding (sheet m s i)
  /-- Distinct sheets have disjoint ambient lifts. -/
  disjoint : ∀ s {i j : Fin 4}, i ≠ j → ∀ q q', sheet m s i q ≠ sheet m s j q'
  /-- Invertible transverse incidence coordinates in `(s, t, x, y)`. -/
  incidence : ((ℝ × ℝ) × Plane) ≃ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ))
  /-- All four planar tangent directions are pairwise transverse. -/
  transverse : ∀ {i j : Fin 4}, i ≠ j → planarDet (direction m i) (direction m j) ≠ 0
  /-- Positive outer time orders the R3 heights as `3 < 1 < 0 < 2`. -/
  order_pos : ∀ {s : ℝ}, 0 < s →
    tripleHeight m s 3 < tripleHeight m s 1 ∧ tripleHeight m s 1 < tripleHeight m s 0 ∧
      tripleHeight m s 0 < tripleHeight m s 2
  /-- Negative outer time orders the R3 heights as `2 < 0 < 1 < 3`. -/
  order_neg : ∀ {s : ℝ}, s < 0 →
    tripleHeight m s 2 < tripleHeight m s 0 ∧ tripleHeight m s 0 < tripleHeight m s 1 ∧
      tripleHeight m s 1 < tripleHeight m s 3

namespace QuadrupleAffineGeometry

/-- Canonical construction of the affine MM10 geometry package for any `1 < m`. -/
def ofSlope {m : ℝ} (hm : 1 < m) : QuadrupleAffineGeometry m where
  slope_gt_one := hm
  smooth := ExceptionalQuadruple.smooth_sheet m
  embedded := ExceptionalQuadruple.isEmbedding_sheet m
  disjoint s := fun hij => quadruple_sheets_disjoint_ambient m s hij
  incidence := incidenceCoordinates m
  transverse := fun hij => ExceptionalQuadruple.pairwise_transverse hm hij
  order_pos hs := ExceptionalQuadruple.triple_order_pos hm hs
  order_neg hs := ExceptionalQuadruple.triple_order_neg hm hs

/-- The packed sheets of `QuadrupleAffineGeometry` match the catalogue entry
`ExceptionalModel.charts .quadruple ⟨m, hm⟩` and are pairwise disjoint embeddings. -/
theorem packed_catalogue_match {m : ℝ} (G : QuadrupleAffineGeometry m) (s : ℝ) :
    (∀ i, Topology.IsEmbedding (fun q =>
        (ExceptionalModel.charts .quadruple ⟨m, G.slope_gt_one⟩).sheet s i q)) ∧
    (∀ {i j : Fin 4}, i ≠ j → ∀ q q',
      (ExceptionalModel.charts .quadruple ⟨m, G.slope_gt_one⟩).sheet s i q ≠
        (ExceptionalModel.charts .quadruple ⟨m, G.slope_gt_one⟩).sheet s j q') :=
  ⟨fun i => isEmbedding_packed_sheet m s i,
    fun hij q q' => packed_quadruple_sheets_disjoint m s hij q q'⟩

/-- Every nonzero slice of `QuadrupleAffineGeometry` has four distinct R3 heights. -/
theorem distinct_triple_heights {m : ℝ} (G : QuadrupleAffineGeometry m) {s : ℝ} (hs : s ≠ 0) :
    Injective (tripleHeight m s) :=
  tripleHeight_injective G.slope_gt_one hs

end QuadrupleAffineGeometry

/-- Simultaneous finite-catalogue obstruction and compact-support flag rigidity
for MM10: (1) no finite list of planar target 4-tuples covers all `m > 1` even
allowing arbitrary `S₄` sheet permutations; (2) every ordered target tuple
accounts for at most one slope; and (3) any compactly supported globally
flag-preserving map induces the identity on the entire projected space. -/
theorem quadruple_catalogue_obstruction_and_flag_rigidity {ι : Type*} [Finite ι]
    (target : ι → Fin 4 → Plane) :
    (∀ i, (orderedParameters (target i)).Subsingleton) ∧
    (∀ i, (⋃ π : Equiv.Perm (Fin 4), orderedParameters (target i ∘ π)).Finite) ∧
    (∃ m > 1, ∀ i (π : Equiv.Perm (Fin 4)), m ∉ orderedParameters (target i ∘ π)) ∧
    (∀ {W : Type*} [TopologicalSpace W] (f : W × ℝ → W × ℝ) (g : W → W)
      (K : Set (W × ℝ)), IsCompact K → (∀ z ∉ K, f z = z) →
      (∀ z, (f z).1 = g z.1) → g = id) :=
  ⟨fun i => ExceptionalQuadruple.orderedParameters_subsingleton (target i),
    fun i => ExceptionalQuadruple.unorderedParameters_finite (target i),
    ExceptionalQuadruple.exists_parameter_outside_catalogue target,
    fun f g K hK hfix hflag =>
      ExceptionalQuadruple.projection_eq_of_compact_support f g K hK hfix hflag⟩

/-! #### MM5 and MM6 Exceptional Triple Models -/

/-- Each sheet of MM5 (`ExceptionalTriple.confluence`) has constant depth equal
to its index `0, 1, 2`. -/
theorem confluence_depth (s : ℝ) (i : Fin 3) (q : Plane) :
    (ExceptionalTriple.confluence s i q).2 = (i.val : ℝ) := by
  fin_cases i <;> simp [ExceptionalTriple.confluence]

/-- Distinct sheets of MM5 have disjoint ambient lifts. -/
theorem confluence_sheets_disjoint (s : ℝ) {i j : Fin 3} (hij : i ≠ j) (q q' : Plane) :
    ExceptionalTriple.confluence s i q ≠ ExceptionalTriple.confluence s j q' := by
  intro h
  have hd := congrArg Prod.snd h
  rw [confluence_depth, confluence_depth] at hd
  exact hij (Fin.ext (Nat.cast_injective hd))

/-- Each sheet of MM6 (`ExceptionalTriple.atTangency`) has constant depth equal
to its index `0, 1, 2`. -/
theorem atTangency_depth (s : ℝ) (i : Fin 3) (q : Plane) :
    (ExceptionalTriple.atTangency s i q).2 = (i.val : ℝ) := by
  fin_cases i <;> simp [ExceptionalTriple.atTangency]

/-- Distinct sheets of MM6 have disjoint ambient lifts. -/
theorem atTangency_sheets_disjoint (s : ℝ) {i j : Fin 3} (hij : i ≠ j) (q q' : Plane) :
    ExceptionalTriple.atTangency s i q ≠ ExceptionalTriple.atTangency s j q' := by
  intro h
  have hd := congrArg Prod.snd h
  rw [atTangency_depth, atTangency_depth] at hd
  exact hij (Fin.ext (Nat.cast_injective hd))

/-- Complete MM5 fold trichotomy:
- for `s < 0`, no triple concurrence exists at any height or planar point;
- for `s = 0`, there is a unique triple concurrence at `(t, p) = (0, 0)`;
- for `s > 0`, there are exactly two opposite-sign triple heights `t = ±√s` at `p = 0`. -/
theorem mm5_fold_trichotomy (s : ℝ) :
    (s < 0 → ∀ t p, ¬ ExceptionalTriple.Concurrent ExceptionalTriple.confluence s t p) ∧
    (s = 0 → ∀ t p, ExceptionalTriple.Concurrent ExceptionalTriple.confluence s t p ↔
        t = 0 ∧ p = 0) ∧
    (0 < s → ∀ t p, ExceptionalTriple.Concurrent ExceptionalTriple.confluence s t p ↔
        (t = -Real.sqrt s ∨ t = Real.sqrt s) ∧ p = 0) := by
  refine ⟨fun hs t p hc => ?_, fun hs t p => ?_, fun hs t p => ?_⟩
  · have h := (ExceptionalTriple.confluence_iff s t p).mp hc
    nlinarith [sq_nonneg t]
  · rw [ExceptionalTriple.confluence_iff, hs]
    constructor
    · rintro ⟨ht, hp⟩
      exact ⟨by nlinarith, hp⟩
    · rintro ⟨rfl, hp⟩
      exact ⟨by norm_num, hp⟩
  · rw [ExceptionalTriple.confluence_iff]
    constructor
    · rintro ⟨hs', hp⟩
      have hsq : t ^ 2 = (Real.sqrt s) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hs), hs']
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · exact ⟨Or.inr rfl, hp⟩
      · exact ⟨Or.inl rfl, hp⟩
    · rintro ⟨rfl | rfl, hp⟩
      · exact ⟨by rw [neg_sq, Real.sq_sqrt (le_of_lt hs)], hp⟩
      · exact ⟨by rw [Real.sq_sqrt (le_of_lt hs)], hp⟩

/-- In MM6, for every nonzero parameter `s ≠ 0`, the unique R3 triple occurs at
height `t = -s² < 0`, strictly before the R2 tangency at `(x, t) = (0, 0)`,
whereas at `s = 0` both coincide at `(0, 0)`. -/
theorem mm6_r3_vs_r2_separation (s : ℝ) :
    (∀ t p, ExceptionalTriple.Concurrent ExceptionalTriple.atTangency s t p ↔
        t = -(s ^ 2) ∧ p = (s, 0)) ∧
    (s ≠ 0 → -(s ^ 2) < 0) ∧
    (s = 0 → ExceptionalTriple.Concurrent ExceptionalTriple.atTangency s 0 (0, 0) ∧
      ((0 : ℝ) ^ 2 + 0 = 0 ∧ planarDet (1, 0) (1, 2 * (0 : ℝ)) = 0)) := by
  refine ⟨fun t p => ExceptionalTriple.atTangency_concurrent_iff s t p,
    fun hs => neg_lt_zero.mpr (sq_pos_of_ne_zero hs),
    fun hs => ?_⟩
  subst hs
  exact ⟨(ExceptionalTriple.atTangency_concurrent_iff 0 0 (0, 0)).mpr ⟨by norm_num, rfl⟩,
    (ExceptionalTriple.atTangency_pair_iff 0 0).mpr ⟨rfl, rfl⟩⟩

/-- Bundled package unifying MM5 and MM6 triple geometry (`ExceptionalTriple`)
with their smooth catalogue charts in `ExceptionalModel`. -/
structure ExceptionalTripleModelPackage where
  /-- Catalogue charts for MM5 (triple confluence). -/
  mm5Charts : ExceptionalModel.Charts
  /-- Catalogue charts for MM6 (triple at double-curve tangency). -/
  mm6Charts : ExceptionalModel.Charts
  /-- Smoothness of the MM5 catalogue chart. -/
  smooth_mm5 : mm5Charts.IsSmooth
  /-- Smoothness of the MM6 catalogue chart. -/
  smooth_mm6 : mm6Charts.IsSmooth
  /-- MM5 has exactly three charts. -/
  count_mm5 : mm5Charts.count = 3
  /-- MM6 has exactly three charts. -/
  count_mm6 : mm6Charts.count = 3
  /-- Distinct MM5 sheets are disjoint in ambient space. -/
  disjoint_mm5 : ∀ s {i j : Fin 3}, i ≠ j → ∀ q q',
    ExceptionalTriple.confluence s i q ≠ ExceptionalTriple.confluence s j q'
  /-- Distinct MM6 sheets are disjoint in ambient space. -/
  disjoint_mm6 : ∀ s {i j : Fin 3}, i ≠ j → ∀ q q',
    ExceptionalTriple.atTangency s i q ≠ ExceptionalTriple.atTangency s j q'
  /-- Complete MM5 fold trichotomy across `s < 0`, `s = 0`, `s > 0`. -/
  fold_mm5 : ∀ s,
    (s < 0 → ∀ t p, ¬ ExceptionalTriple.Concurrent ExceptionalTriple.confluence s t p) ∧
    (s = 0 → ∀ t p, ExceptionalTriple.Concurrent ExceptionalTriple.confluence s t p ↔
        t = 0 ∧ p = 0) ∧
    (0 < s → ∀ t p, ExceptionalTriple.Concurrent ExceptionalTriple.confluence s t p ↔
        (t = -Real.sqrt s ∨ t = Real.sqrt s) ∧ p = 0)
  /-- MM6 R3-before-R2 separation for `s ≠ 0` and coincidence at `s = 0`. -/
  separation_mm6 : ∀ s,
    (∀ t p, ExceptionalTriple.Concurrent ExceptionalTriple.atTangency s t p ↔
        t = -(s ^ 2) ∧ p = (s, 0)) ∧
    (s ≠ 0 → -(s ^ 2) < 0)

/-- Canonical instance of `ExceptionalTripleModelPackage`. -/
def canonicalTripleModelPackage : ExceptionalTripleModelPackage where
  mm5Charts := ExceptionalModel.charts .tripleConfluence ()
  mm6Charts := ExceptionalModel.charts .tripleAtDoubleExtremum ()
  smooth_mm5 := ExceptionalModel.smooth_charts .tripleConfluence ()
  smooth_mm6 := ExceptionalModel.smooth_charts .tripleAtDoubleExtremum ()
  count_mm5 := rfl
  count_mm6 := rfl
  disjoint_mm5 := confluence_sheets_disjoint
  disjoint_mm6 := atTangency_sheets_disjoint
  fold_mm5 := mm5_fold_trichotomy
  separation_mm6 s := ⟨(mm6_r3_vs_r2_separation s).1, (mm6_r3_vs_r2_separation s).2.1⟩

/-- The canonical triple package carries the exact MM5 and MM6 catalogue charts. -/
theorem canonicalTripleModelPackage_charts :
    canonicalTripleModelPackage.mm5Charts = ExceptionalModel.charts .tripleConfluence () ∧
    canonicalTripleModelPackage.mm6Charts = ExceptionalModel.charts .tripleAtDoubleExtremum () :=
  ⟨rfl, rfl⟩

/-! #### MM7 and MM8 Branch-Movie Models -/

/-- Exact vanishing locus of the MM7 branch crossing determinant:
`crossing_det s u = 0` iff either `u = 0` (the R1 branch point) or `u² = s/2`
(the interior R2 tangency, which exists only for `s > 0`). -/
theorem mm7_crossing_det_zero_iff (s u : ℝ) :
    planarDet (deriv (ExceptionalBranchMovies.strand ProjectionBranch.MM7.height s
        (ProjectionBranch.MM7.height (s, u))) u)
      (deriv (ExceptionalBranchMovies.strand ProjectionBranch.MM7.height s
        (ProjectionBranch.MM7.height (s, u))) (-u)) = 0 ↔
      u = 0 ∨ (0 < s ∧ u ^ 2 = s / 2) := by
  rw [ExceptionalBranchMovies.MM7Movie.crossing_det]
  unfold ProjectionBranch.MM7.reducedJacobian
  constructor
  · intro h
    have hmul : u ^ 3 = 0 ∨ 2 * u ^ 2 - s = 0 := by
      rcases mul_eq_zero.mp h with h1 | h2
      · rcases mul_eq_zero.mp h1 with h8 | hu3
        · norm_num at h8
        · exact Or.inl hu3
      · exact Or.inr h2
    rcases hmul with hu3 | hjac
    · exact Or.inl (eq_zero_of_pow_eq_zero hu3)
    · by_cases hu : u = 0
      · exact Or.inl hu
      · refine Or.inr ⟨?_, by linarith⟩
        have hpos : 0 < u ^ 2 := sq_pos_of_ne_zero hu
        linarith
  · rintro (rfl | ⟨_, hu2⟩)
    · norm_num
    · rw [hu2]
      ring

/-- On the negative MM7 side `s < 0`, every opposite-depth pair `u ≠ 0` has
nonzero (transverse) crossing determinant. -/
theorem mm7_crossing_det_ne_zero_neg {s u : ℝ} (hs : s < 0) (hu : u ≠ 0) :
    planarDet (deriv (ExceptionalBranchMovies.strand ProjectionBranch.MM7.height s
        (ProjectionBranch.MM7.height (s, u))) u)
      (deriv (ExceptionalBranchMovies.strand ProjectionBranch.MM7.height s
        (ProjectionBranch.MM7.height (s, u))) (-u)) ≠ 0 := by
  intro h
  rcases (mm7_crossing_det_zero_iff s u).mp h with rfl | ⟨hpos, _⟩
  · exact hu rfl
  · linarith

/-- Complete MM8 branch-through-sheet event dichotomy:
- for `s ≤ 0`, no internal branch-extraSheet triple exists;
- for `s > 0`, the unique triple occurs at height `t = s / 2` strictly between
  the branch birth `t = 0` and the regular-sheet tangency `t = s`, with exact
  depth sources `u = ±√(s/2)`. -/
theorem mm8_event_dichotomy (s : ℝ) :
    (s ≤ 0 → ∀ t u, ¬ (u ≠ 0 ∧
      ProjectionBranch.HeightGraph.projection ExceptionalBranchMovies.MM8Movie.branchHeight s
        (t, u) =
      ProjectionBranch.HeightGraph.projection ExceptionalBranchMovies.MM8Movie.branchHeight s
        (t, -u) ∧
      ∃ v, ProjectionBranch.HeightGraph.projection
        ExceptionalBranchMovies.MM8Movie.branchHeight s (t, u) =
        (ExceptionalBranchMovies.MM8Movie.extraSheet s (t, v)).1)) ∧
    (0 < s → ∀ t u,
      (u ≠ 0 ∧
        ProjectionBranch.HeightGraph.projection ExceptionalBranchMovies.MM8Movie.branchHeight s
          (t, u) =
        ProjectionBranch.HeightGraph.projection ExceptionalBranchMovies.MM8Movie.branchHeight s
          (t, -u) ∧
        ∃ v, ProjectionBranch.HeightGraph.projection
          ExceptionalBranchMovies.MM8Movie.branchHeight s (t, u) =
          (ExceptionalBranchMovies.MM8Movie.extraSheet s (t, v)).1) ↔
        t = s / 2 ∧ (u = -Real.sqrt (s / 2) ∨ u = Real.sqrt (s / 2))) ∧
    (0 < s → 0 < s / 2 ∧ s / 2 < s) := by
  refine ⟨fun hs t u h => ?_, fun hs t u => ?_, fun hs => ⟨by linarith, by linarith⟩⟩
  · obtain ⟨ht, hts, _⟩ := (ExceptionalBranchMovies.MM8Movie.triple_iff s t u).mp h
    linarith
  · rw [ExceptionalBranchMovies.MM8Movie.triple_iff]
    constructor
    · rintro ⟨_, rfl, hu⟩
      have hsq : u ^ 2 = (Real.sqrt (s / 2)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ s / 2), hu]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · exact ⟨rfl, Or.inr rfl⟩
      · exact ⟨rfl, Or.inl rfl⟩
    · rintro ⟨rfl, rfl | rfl⟩
      · exact ⟨by linarith, rfl, by rw [neg_sq, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ s / 2)]⟩
      · exact ⟨by linarith, rfl, by rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ s / 2)]⟩

/-- On the small branch collar `|u| < 1`, the two catalogue sheets of
`ExceptionalModel.charts .branchThroughSheet ()` are disjoint in
`FlagAmbientSpace`. -/
theorem mm8_catalogue_sheets_disjoint {s t u : ℝ} (hu : |u| < 1) (q : Plane) :
    (ExceptionalModel.charts .branchThroughSheet ()).sheet s ⟨0, by decide⟩ (t, u) ≠
      (ExceptionalModel.charts .branchThroughSheet ()).sheet s ⟨1, by decide⟩ q :=
  ExceptionalBranchMovies.MM8Movie.lift_disjoint hu q

/-- Bundled package unifying MM7 and MM8 branch-movie models
(`ExceptionalBranchMovies`) with `ExceptionalModel.charts`. -/
structure BranchMovieModelPackage where
  /-- Catalogue charts for MM7 (horizontal branch). -/
  mm7Charts : ExceptionalModel.Charts
  /-- Catalogue charts for MM8 (branch through sheet). -/
  mm8Charts : ExceptionalModel.Charts
  /-- Smoothness of the MM7 horizontal-branch chart. -/
  smooth_mm7 : mm7Charts.IsSmooth
  /-- Smoothness of the MM8 branch-through-sheet charts. -/
  smooth_mm8 : mm8Charts.IsSmooth
  /-- Smoothness of the ordinary R1 branch chart. -/
  smooth_r1 : (ExceptionalModel.ordinary .r1).IsSmooth
  /-- Negative MM7 side has positive reduced Jacobian and transverse crossings. -/
  mm7_neg : ∀ {s : ℝ}, s < 0 →
    (∀ ξ ≥ 0, 0 < ProjectionBranch.MM7.reducedJacobian (s, ξ)) ∧
    (∀ {u : ℝ}, u ≠ 0 →
      planarDet (deriv (ExceptionalBranchMovies.strand ProjectionBranch.MM7.height s
          (ProjectionBranch.MM7.height (s, u))) u)
        (deriv (ExceptionalBranchMovies.strand ProjectionBranch.MM7.height s
          (ProjectionBranch.MM7.height (s, u))) (-u)) ≠ 0)
  /-- Positive MM7 side has a unique interior R2 strictly below height `0`. -/
  mm7_pos : ∀ {s : ℝ}, 0 < s →
    (∃! ξ, 0 < ξ ∧ ProjectionBranch.MM7.reducedJacobian (s, ξ) = 0) ∧
      ProjectionBranch.MM7.reducedHeight (s, s / 2) = -(s ^ 2 / 4) ∧
      ProjectionBranch.MM7.reducedHeight (s, s / 2) < 0 ∧
      ProjectionBranch.MM7.reducedJacobian (s, 0) < 0
  /-- MM8 branch and extra sheet are disjoint on `|u| < 1`. -/
  mm8_disjoint : ∀ {s t u : ℝ}, |u| < 1 → ∀ q : Plane,
    (ExceptionalModel.charts .branchThroughSheet ()).sheet s ⟨0, by decide⟩ (t, u) ≠
      (ExceptionalModel.charts .branchThroughSheet ()).sheet s ⟨1, by decide⟩ q
  /-- MM8 regular-sheet tangency occurs uniquely at `(u, t) = (0, s)`. -/
  mm8_tangency : ∀ s t u,
    ((∃ v, ProjectionBranch.HeightGraph.projection
        ExceptionalBranchMovies.MM8Movie.branchHeight s (t, u) =
        (ExceptionalBranchMovies.MM8Movie.extraSheet s (t, v)).1) ∧
      planarDet (deriv (ExceptionalBranchMovies.strand
        ExceptionalBranchMovies.MM8Movie.branchHeight s t) u) (0, 1) = 0) ↔
      u = 0 ∧ t = s

/-- Canonical instance of `BranchMovieModelPackage`. -/
def canonicalBranchMovieModelPackage : BranchMovieModelPackage where
  mm7Charts := ExceptionalModel.charts .horizontalBranch ()
  mm8Charts := ExceptionalModel.charts .branchThroughSheet ()
  smooth_mm7 := ExceptionalModel.smooth_charts .horizontalBranch ()
  smooth_mm8 := ExceptionalModel.smooth_charts .branchThroughSheet ()
  smooth_r1 := ExceptionalModel.smooth_ordinary .r1
  mm7_neg hs := ⟨ExceptionalBranchMovies.MM7Movie.negative_side hs,
    fun hu => mm7_crossing_det_ne_zero_neg hs hu⟩
  mm7_pos hs :=
    let h := ExceptionalBranchMovies.MM7Movie.positive_side hs
    ⟨h.1, ExceptionalBranchMovies.MM7Movie.minimum_height _, h.2.1, h.2.2⟩
  mm8_disjoint hu q := mm8_catalogue_sheets_disjoint hu q
  mm8_tangency := ExceptionalBranchMovies.MM8Movie.extra_sheet_tangency_iff

/-- The canonical branch package carries the exact MM7 and MM8 catalogue charts. -/
theorem canonicalBranchMovieModelPackage_charts :
    canonicalBranchMovieModelPackage.mm7Charts = ExceptionalModel.charts .horizontalBranch () ∧
    canonicalBranchMovieModelPackage.mm8Charts = ExceptionalModel.charts .branchThroughSheet () :=
  ⟨rfl, rfl⟩

/-! #### Full 16-Kind Catalogue, MM9/MM11 Cubic Trichotomy & Model Families -/

/-- Complete MM9/MM11 cubic tangency trichotomy:
- for `s < 0`, `t - cubicHeight s u` has no tangency at any `(t, u)`;
- for `s = 0`, it has a unique degenerate cusp tangency at `(t, u) = (0, 0)`;
- for `s > 0`, it has two distinct ordinary tangencies at `u = ±√(s/3)` with
  opposite nonzero heights `t = ∓2(s/3)^(3/2)`. -/
theorem cubic_tangency_trichotomy (s : ℝ) :
    (s < 0 → ∀ t u, ¬ (t - ExceptionalModel.cubicHeight s u = 0 ∧
        deriv (fun v => t - ExceptionalModel.cubicHeight s v) u = 0)) ∧
    (s = 0 → ∀ t u, (t - ExceptionalModel.cubicHeight s u = 0 ∧
        deriv (fun v => t - ExceptionalModel.cubicHeight s v) u = 0) ↔
        t = 0 ∧ u = 0) ∧
    (0 < s → ∀ t u, (t - ExceptionalModel.cubicHeight s u = 0 ∧
        deriv (fun v => t - ExceptionalModel.cubicHeight s v) u = 0) ↔
        (u = -Real.sqrt (s / 3) ∨ u = Real.sqrt (s / 3)) ∧ t = -(2 * u ^ 3)) := by
  refine ⟨fun hs t u h => ?_, fun hs t u => ?_, fun hs t u => ?_⟩
  · have ht := (ExceptionalModel.cubic_tangency_iff s t u).mp h
    nlinarith [sq_nonneg u]
  · rw [ExceptionalModel.cubic_tangency_iff, hs]
    constructor
    · rintro ⟨hu, ht⟩
      have hu0 : u = 0 := by nlinarith
      exact ⟨by rw [hu0] at ht; norm_num at ht; exact ht, hu0⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  · rw [ExceptionalModel.cubic_tangency_iff]
    constructor
    · rintro ⟨hs', ht⟩
      have hsq : u ^ 2 = (Real.sqrt (s / 3)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ s / 3)]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · exact ⟨Or.inr rfl, ht⟩
      · exact ⟨Or.inl rfl, ht⟩
    · rintro ⟨rfl | rfl, ht⟩
      · refine ⟨?_, ht⟩
        rw [neg_sq, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ s / 3)]
        ring
      · refine ⟨?_, ht⟩
        rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ s / 3)]
        ring

/-- The one-parameter family `ExceptionalModel.Family.quadruple` recovers
`ExceptionalModel.charts .quadruple` at every slope modulus `p`. -/
theorem family_quadruple_charts_eq (p : ExceptionalModel.Family.quadruple.Parameter) :
    ExceptionalModel.Family.quadruple.charts p = ExceptionalModel.charts .quadruple p :=
  rfl

/-- Sheet count of a distant exchange is the sum of the two ordinary sheet counts. -/
theorem distant_sheet_count (a b : ExceptionalModel.OrdinaryKind) :
    (ExceptionalModel.distant a b).count =
      (ExceptionalModel.ordinary a).count + (ExceptionalModel.ordinary b).count :=
  rfl

/-! #### Equivalence-Relation Algebra for `SameSides` & `ChamberPath` -/

section SameSidesAlgebra

variable {Presentation : Type*} {recut recut' : Presentation → Presentation → Prop}

/-- `SameSides recut` is reflexive. -/
theorem sameSides_refl (a : Presentation × Presentation) :
    ExceptionalModel.SameSides recut a a :=
  ⟨Relation.EqvGen.refl a.1, Relation.EqvGen.refl a.2⟩

/-- `SameSides recut` is symmetric. -/
theorem sameSides_symm {a b : Presentation × Presentation}
    (h : ExceptionalModel.SameSides recut a b) :
    ExceptionalModel.SameSides recut b a :=
  ⟨Relation.EqvGen.symm _ _ h.1, Relation.EqvGen.symm _ _ h.2⟩

/-- `SameSides recut` is transitive. -/
theorem sameSides_trans {a b c : Presentation × Presentation}
    (hab : ExceptionalModel.SameSides recut a b)
    (hbc : ExceptionalModel.SameSides recut b c) :
    ExceptionalModel.SameSides recut a c :=
  ⟨Relation.EqvGen.trans _ _ _ hab.1 hbc.1, Relation.EqvGen.trans _ _ _ hab.2 hbc.2⟩

/-- `SameSides` is monotone under enlargement of the recut relation. -/
theorem sameSides_mono (hsub : ∀ x y, recut x y → recut' x y)
    {a b : Presentation × Presentation}
    (h : ExceptionalModel.SameSides recut a b) :
    ExceptionalModel.SameSides recut' a b :=
  ⟨Relation.EqvGen.mono hsub _ _ h.1, Relation.EqvGen.mono hsub _ _ h.2⟩

/-- A constant chamber path at any model lying in `chamber`. -/
def constantChamberPath {chamber : ExceptionalModel.Charts → Prop}
    (model : ExceptionalModel.Charts) (hsmooth : model.IsSmooth) (hmem : chamber model) :
    ExceptionalModel.ChamberPath chamber model where
  sheet _ := model.sheet
  smooth _ := hsmooth
  continuous i := (hsmooth i).continuous.comp continuous_snd
  stays _ := hmem
  at_model := rfl

/-- Any two models in a connected `Family` with a `BoundaryReading` yield
`SameSides`-equivalent boundary movies, and any chamber deformation into ANY
member `p` compares both actual boundary movies to `F.reference` as well as to
any other member `q`. -/
theorem boundaryReading_compares_all_members {F : ExceptionalModel.Family}
    {chamber : ExceptionalModel.Charts → Prop}
    {reads : ExceptionalModel.Charts → Presentation × Presentation → Prop}
    (B : ExceptionalModel.BoundaryReading F recut reads)
    (p q : F.Parameter) (D : ExceptionalModel.ChamberPath chamber (F.charts p))
    (actual : Presentation × Presentation)
    (R : ExceptionalModel.ChamberReading D recut reads actual (B.sides p)) :
    reads (D.charts 0) actual ∧
    reads (F.charts p) (B.sides p) ∧
    reads (F.charts q) (B.sides q) ∧
    ExceptionalModel.SameSides recut actual (B.sides F.reference) ∧
    ExceptionalModel.SameSides recut actual (B.sides q) := by
  obtain ⟨h0, hp, href⟩ := ExceptionalModel.exceptional_germ_has_model B p D actual R
  exact ⟨h0, hp, B.realizes q, href,
    sameSides_trans href (sameSides_symm (B.same_reference q))⟩

end SameSidesAlgebra

/-- Unified Section 1 package bundling the affine MM10 geometry, MM5/MM6 triple
models, MM7/MM8 branch-movie models, the complete 16-kind smooth catalogue, and
the contractible 1-parameter MM10 model family. -/
structure ExceptionalModelCataloguePackage where
  /-- Affine MM10 geometry at every slope `m > 1`. -/
  quadrupleGeometry : ∀ {m : ℝ}, 1 < m → QuadrupleAffineGeometry m
  /-- MM5/MM6 triple-model package. -/
  tripleModels : ExceptionalTripleModelPackage
  /-- MM7/MM8 branch-movie model package. -/
  branchModels : BranchMovieModelPackage
  /-- Every chart in the 16-kind Carter–Saito catalogue is jointly smooth. -/
  smooth_catalogue : ∀ (k : ExceptionalKind) (p : ExceptionalModel.Parameters k),
    (ExceptionalModel.charts k p).IsSmooth
  /-- Every ordinary local event chart is jointly smooth. -/
  smooth_ordinary : ∀ a : ExceptionalModel.OrdinaryKind,
    (ExceptionalModel.ordinary a).IsSmooth
  /-- Every distant-exchange pair chart is jointly smooth. -/
  smooth_distant : ∀ a b : ExceptionalModel.OrdinaryKind,
    (ExceptionalModel.distant a b).IsSmooth
  /-- The 1-parameter MM10 slope chamber is contractible. -/
  contractible_quadruple_family : ContractibleSpace ExceptionalModel.Family.quadruple.Parameter

/-- Canonical instance of `ExceptionalModelCataloguePackage`. -/
def canonicalModelCataloguePackage : ExceptionalModelCataloguePackage where
  quadrupleGeometry hm := QuadrupleAffineGeometry.ofSlope hm
  tripleModels := canonicalTripleModelPackage
  branchModels := canonicalBranchMovieModelPackage
  smooth_catalogue := ExceptionalModel.smooth_charts
  smooth_ordinary := ExceptionalModel.smooth_ordinary
  smooth_distant := ExceptionalModel.smooth_distant
  contractible_quadruple_family := ExceptionalModel.Family.contractible_quadruple

end TripleQuadrupleBranchModels

/-! ### Section 2: Quadruple Families, Stills, Words & Placed Stills Package -/

section QuadrupleFamiliesWordsPlacedStills

open ExceptionalQuadruple (Plane Ambient sheet direction planarDet tripleHeight triplePoint
  heightSlopeSheet heightSlopeEquation heightSlopeCoordinates heightSlopeTriple heightSlopePoint
  heightSlopeFamily crossingSource positiveGapHeight gapHeight)
open ExceptionalQuadruple.ReferenceWord (pair axis crossingAxis positiveSign positiveOrder order
  time lateral sourceAtAxis endpointOrder word tripleLabels DisjointPairs Edit Edits
  physicalStage segmentLabels segmentEdits positiveEdits negativeEdits lowerExchange
  upperExchange negativeEditsCommonEnds)

/-! #### Two-Parameter Moduli Chamber & Joint `(m, r)` Rigidity -/

/-- Every sheet of the two-parameter MM10 family lies at constant depth `i`. -/
theorem heightSlopeSheet_depth (m r s : ℝ) (i : Fin 4) (q : Plane) :
    (heightSlopeSheet m r s i q).2 = (i.val : ℝ) :=
  sheet_depth m (s + (1 - r) * q.2) i q

/-- Distinct sheets of `heightSlopeSheet m r s` are disjoint in `Ambient`. -/
theorem heightSlope_sheets_disjoint (m r s : ℝ) {i j : Fin 4} (hij : i ≠ j)
    (q q' : Plane) : heightSlopeSheet m r s i q ≠ heightSlopeSheet m r s j q' := by
  intro h
  have hd := congrArg Prod.snd h
  rw [heightSlopeSheet_depth, heightSlopeSheet_depth] at hd
  exact hij (Fin.ext (Nat.cast_injective hd))

/-- At `r = 1`, the two-parameter triple heights specialize to `tripleHeight`. -/
theorem heightSlopeTriple_one (m s : ℝ) (i : Fin 4) :
    heightSlopeTriple m 1 s i = tripleHeight m s i := by
  fin_cases i <;> norm_num [heightSlopeTriple, tripleHeight]

/-- At `r = 1`, the two-parameter triple points specialize to `triplePoint`. -/
theorem heightSlopePoint_one (m s : ℝ) (i : Fin 4) :
    heightSlopePoint m 1 s i = triplePoint m s i := by
  fin_cases i <;> norm_num [heightSlopePoint, triplePoint, heightSlopeTriple, tripleHeight]

/-- Negating the outer time negates all four two-parameter triple heights. -/
theorem heightSlopeTriple_neg_symm (m r s : ℝ) (i : Fin 4) :
    heightSlopeTriple m r (-s) i = -heightSlopeTriple m r s i := by
  fin_cases i <;> simp [heightSlopeTriple, neg_div]

/-- For `(m, r)` in the positive chamber and `s ≠ 0`, the four two-parameter
triple heights are pairwise distinct. -/
theorem heightSlopeTriple_injective {m r s : ℝ} (hm : 1 < m) (hr : 0 < r) (hs : s ≠ 0) :
    Injective (heightSlopeTriple m r s) := by
  intro i j hij
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · obtain ⟨h20, h01, h13⟩ := ExceptionalQuadruple.heightSlope_order_neg hm hr hneg
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | rfl | exfalso; linarith
  · obtain ⟨h31, h10, h02⟩ := ExceptionalQuadruple.heightSlope_order_pos hm hr hpos
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | rfl | exfalso; linarith

/-- Continuous inclusion of the 1-parameter MM10 family `Family.quadruple` into
the 2-parameter family `heightSlopeFamily` as the slice `r = 1`. -/
def embedOneToTwoParam (p : ExceptionalModel.Family.quadruple.Parameter) :
    heightSlopeFamily.Parameter :=
  ⟨(p.val, 1), p.prop, zero_lt_one⟩

/-- The slice embedding `embedOneToTwoParam` is continuous and injective. -/
theorem continuous_injective_embedOneToTwoParam :
    Continuous embedOneToTwoParam ∧ Injective embedOneToTwoParam := by
  refine ⟨Continuous.subtype_mk (continuous_subtypeVal.prodMk continuous_const) _, ?_⟩
  intro p q h
  exact Subtype.ext (congrArg (fun x : heightSlopeFamily.Parameter => x.val.1) h)

/-- Along the slice `r = 1`, `heightSlopeFamily` produces the exact same charts
as `ExceptionalModel.Family.quadruple`. -/
theorem heightSlopeFamily_slice_charts (p : ExceptionalModel.Family.quadruple.Parameter) :
    heightSlopeFamily.charts (embedOneToTwoParam p) =
      ExceptionalModel.Family.quadruple.charts p := by
  change (⟨4, fun s i z => ExceptionalModel.pack (heightSlopeSheet p.val 1 s i z)⟩ :
      ExceptionalModel.Charts) =
    ⟨4, fun s i z => ExceptionalModel.pack (sheet p.val s i z)⟩
  simp only [ExceptionalQuadruple.heightSlopeSheet_one]

/-- Simultaneous rigidity of BOTH moduli `(m, r)` under flag-preserving
equivalences: matching the ordered central planar tangent lines fixes `m = m'`,
and matching the four labelled triple-height tracks under a smooth time–height
flag change fixes `r = r'`. -/
theorem heightSlope_double_rigidity {m r m' r' a : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (ha : a ≠ 0)
    (A : Plane ≃ₗ[ℝ] Plane) (c : Fin 4 → ℝ)
    (htan : ∀ i, A (direction m i) = c i • direction m' i)
    {τ : ℝ → ℝ} {T : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (hτ : HasDerivAt τ a 0) (hT : HasFDerivAt T L 0)
    (htrack : ∀ i, (fun s => T (s, heightSlopeTriple m r s i)) =ᶠ[𝓝 0]
      (fun s => heightSlopeTriple m' r' (τ s) i)) :
    m = m' ∧ r = r' :=
  ⟨ExceptionalQuadruple.parameter_eq_of_ordered_tangents A c htan,
    ExceptionalQuadruple.heightSlope_eq_of_flag_change hr hr' ha hτ hT htrack⟩

/-- All pairwise planar strand tangents in `heightSlopeSheet m r s` are
transverse at every still height and source coordinate when `1 < m`. -/
theorem heightSlope_planar_transverse {m : ℝ} (hm : 1 < m) (r s t u v : ℝ)
    {i j : Fin 4} (hij : i ≠ j) :
    planarDet (deriv (fun x => (heightSlopeSheet m r s i (x, t)).1.1) u)
      (deriv (fun x => (heightSlopeSheet m r s j (x, t)).1.1) v) ≠ 0 := by
  rw [(ExceptionalQuadruple.heightSlopePlanar_deriv m r s t u i).deriv,
    (ExceptionalQuadruple.heightSlopePlanar_deriv m r s t v j).deriv]
  exact ExceptionalQuadruple.pairwise_transverse hm hij

/-- Bundled moduli package for a parameter `p = (m, r)` in the contractible
two-parameter MM10 chamber `heightSlopeFamily.Parameter`. -/
structure TwoParameterModuliPackage (p : heightSlopeFamily.Parameter) where
  /-- Planar slope `m > 1`. -/
  slope_gt_one : 1 < p.val.1
  /-- Temporal slope `r > 0`. -/
  temporal_pos : 0 < p.val.2
  /-- Invertible incidence linear equivalence for the four sheet equations. -/
  incidence : ((ℝ × ℝ) × Plane) ≃ₗ[ℝ] ((ℝ × ℝ) × Plane)
  /-- Distinct lifted sheets are disjoint in ambient space. -/
  disjoint : ∀ s {i j : Fin 4}, i ≠ j → ∀ q q',
    heightSlopeSheet p.val.1 p.val.2 s i q ≠ heightSlopeSheet p.val.1 p.val.2 s j q'
  /-- Positive-side R3 order `3 < 1 < 0 < 2`. -/
  order_pos : ∀ {s : ℝ}, 0 < s →
    heightSlopeTriple p.val.1 p.val.2 s 3 < heightSlopeTriple p.val.1 p.val.2 s 1 ∧
      heightSlopeTriple p.val.1 p.val.2 s 1 < heightSlopeTriple p.val.1 p.val.2 s 0 ∧
      heightSlopeTriple p.val.1 p.val.2 s 0 < heightSlopeTriple p.val.1 p.val.2 s 2
  /-- Negative-side R3 order `2 < 0 < 1 < 3`. -/
  order_neg : ∀ {s : ℝ}, s < 0 →
    heightSlopeTriple p.val.1 p.val.2 s 2 < heightSlopeTriple p.val.1 p.val.2 s 0 ∧
      heightSlopeTriple p.val.1 p.val.2 s 0 < heightSlopeTriple p.val.1 p.val.2 s 1 ∧
      heightSlopeTriple p.val.1 p.val.2 s 1 < heightSlopeTriple p.val.1 p.val.2 s 3
  /-- Crossing determinant signs match the reference `(2, 1)` everywhere. -/
  crossing_sign : ∀ s t u v (i j : Fin 4),
    0 < planarDet (deriv (fun x => (heightSlopeSheet p.val.1 p.val.2 s i (x, t)).1.1) u)
        (deriv (fun x => (heightSlopeSheet p.val.1 p.val.2 s j (x, t)).1.1) v) ↔
      0 < planarDet (direction 2 i) (direction 2 j)

/-- Canonical construction of `TwoParameterModuliPackage` for any chamber parameter. -/
def TwoParameterModuliPackage.ofParameter (p : heightSlopeFamily.Parameter) :
    TwoParameterModuliPackage p where
  slope_gt_one := p.prop.1
  temporal_pos := p.prop.2
  incidence := heightSlopeCoordinates p.val.1 p.val.2
  disjoint s := fun hij => heightSlope_sheets_disjoint p.val.1 p.val.2 s hij
  order_pos hs := ExceptionalQuadruple.heightSlope_order_pos p.prop.1 p.prop.2 hs
  order_neg hs := ExceptionalQuadruple.heightSlope_order_neg p.prop.1 p.prop.2 hs
  crossing_sign s t u v i j :=
    ExceptionalQuadruple.heightSlope_crossing_sign (r := p.val.2) (s := s) (t := t)
      (u := u) (v := v) p.prop.1 i j

/-! #### Regular Gap Stills & Interleaving with R3 Levels -/

/-- On the positive side `s > 0`, the five regular gap heights strictly
interleave the four R3 triple heights:
`gap 0 < h 3 < gap 1 < h 1 < gap 2 < h 0 < gap 3 < h 2 < gap 4`. -/
theorem gapHeight_interleaves_pos {m r s : ℝ} (hm : 1 < m) (hr : 0 < r) (hs : 0 < s) :
    let g := gapHeight m r s
    let h := heightSlopeTriple m r s
    g 0 < h 3 ∧ h 3 < g 1 ∧ g 1 < h 1 ∧ h 1 < g 2 ∧
      g 2 < h 0 ∧ h 0 < g 3 ∧ g 3 < h 2 ∧ h 2 < g 4 := by
  obtain ⟨h31, h10, h02⟩ := ExceptionalQuadruple.heightSlope_order_pos hm hr hs
  have h3 : heightSlopeTriple m r s 3 = 0 := rfl
  dsimp only
  simp only [gapHeight, ite_eq_left hs, positiveGapHeight, h3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- On the negative side `s < 0`, the five regular gap heights (numbered
outwards) strictly interleave the four R3 triple heights in reversed order:
`gap 4 < h 2 < gap 3 < h 0 < gap 2 < h 1 < gap 1 < h 3 < gap 0`. -/
theorem gapHeight_interleaves_neg {m r s : ℝ} (hm : 1 < m) (hr : 0 < r) (hs : s < 0) :
    let g := gapHeight m r s
    let h := heightSlopeTriple m r s
    g 4 < h 2 ∧ h 2 < g 3 ∧ g 3 < h 0 ∧ h 0 < g 2 ∧
      g 2 < h 1 ∧ h 1 < g 1 ∧ g 1 < h 3 ∧ h 3 < g 0 := by
  have hpos := gapHeight_interleaves_pos hm hr (neg_pos.mpr hs)
  have hg (j : Fin 5) : gapHeight m r s j = -gapHeight m r (-s) j := by
    simp [gapHeight, not_lt.mpr hs.le, neg_pos.mpr hs]
  have hh (l : Fin 4) : heightSlopeTriple m r s l = -heightSlopeTriple m r (-s) l := by
    rw [heightSlopeTriple_neg_symm, neg_neg]
  simp only [hg, hh]
  exact ⟨neg_lt_neg hpos.2.2.2.2.2.2.2, neg_lt_neg hpos.2.2.2.2.2.2.1,
    neg_lt_neg hpos.2.2.2.2.2.1, neg_lt_neg hpos.2.2.2.2.1,
    neg_lt_neg hpos.2.2.2.1, neg_lt_neg hpos.2.2.1,
    neg_lt_neg hpos.2.1, neg_lt_neg hpos.1⟩

/-- On the positive side `s > 0`, `positiveGapHeight` is strictly increasing. -/
theorem strictMono_positiveGapHeight {m r s : ℝ} (hm : 1 < m) (hr : 0 < r) (hs : 0 < s) :
    StrictMono (positiveGapHeight m r s) := by
  have hi := gapHeight_interleaves_pos hm hr hs
  have hpos (j : Fin 5) : gapHeight m r s j = positiveGapHeight m r s j := by
    simp [gapHeight, hs]
  simp only [hpos] at hi
  rw [Fin.strictMono_iff_lt_succ]
  intro j
  fin_cases j <;> dsimp [Fin.castSucc, Fin.succ] <;> linarith

/-- Every regular gap height (`s ≠ 0`) avoids all four R3 triple heights. -/
theorem gapHeight_ne_triple {m r s : ℝ} (hm : 1 < m) (hr : 0 < r) (hs : s ≠ 0)
    (stage : Fin 5) (l : Fin 4) :
    gapHeight m r s stage ≠ heightSlopeTriple m r s l := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := gapHeight_interleaves_neg hm hr hneg
    fin_cases stage <;> fin_cases l <;> dsimp <;> linarith
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := gapHeight_interleaves_pos hm hr hpos
    fin_cases stage <;> fin_cases l <;> dsimp <;> linarith

/-- At every regular gap still (`s ≠ 0`), distinct pair crossings on any strand
`i` occur at strictly distinct source coordinates. -/
theorem crossingSource_ne_at_gap {m r s : ℝ} (hm : 1 < m) (hr : 0 < r) (hs : s ≠ 0)
    (stage : Fin 5) {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    crossingSource m r s (gapHeight m r s stage) i j ≠
      crossingSource m r s (gapHeight m r s stage) i k :=
  ExceptionalQuadruple.crossingSource_ne_of_regular hm hr
    (gapHeight_ne_triple hm hr hs stage) hij hik hjk

/-- Chamber-wide regular-still invariance: for ANY `p = (m, r)` in
`heightSlopeFamily.Parameter`, any nonzero `s`, and any gap `stage : Fin 5`,
both the crossing order along every oriented strand AND every oriented pair
crossing sign agree identically with the reference `(2, 1)`. -/
theorem chamber_still_order_and_sign_invariance (p : heightSlopeFamily.Parameter)
    {s : ℝ} (hs : s ≠ 0) (stage : Fin 5) :
    (∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k →
      (crossingSource p.val.1 p.val.2 s (gapHeight p.val.1 p.val.2 s stage) i j <
          crossingSource p.val.1 p.val.2 s (gapHeight p.val.1 p.val.2 s stage) i k ↔
        crossingSource 2 1 s (gapHeight 2 1 s stage) i j <
          crossingSource 2 1 s (gapHeight 2 1 s stage) i k)) ∧
    (∀ (a : Fin 6) (u v : ℝ),
      positiveSign a = true ↔
        0 < planarDet
          (deriv (fun x => (heightSlopeSheet p.val.1 p.val.2 s (pair a).2
            (x, gapHeight p.val.1 p.val.2 s stage)).1.1) v)
          (deriv (fun x => (heightSlopeSheet p.val.1 p.val.2 s (pair a).1
            (x, gapHeight p.val.1 p.val.2 s stage)).1.1) u)) :=
  ⟨fun hij hik hjk =>
      ExceptionalQuadruple.gapCrossing_order_reference hs stage p hij hik hjk,
    fun a u v =>
      ExceptionalQuadruple.ReferenceWord.positiveSign_iff p.prop.1 a p.val.2 s
        (gapHeight p.val.1 p.val.2 s stage) u v⟩

/-! #### Reference Crossing Words, Coordinate Frame & Certified Edits -/

/-- Every crossing pair `(i, j) = pair a` is strictly depth-ordered (`i < j`). -/
theorem pair_fst_lt_snd (a : Fin 6) : (pair a).1 < (pair a).2 := by
  fin_cases a <;> decide

/-- The six crossing pair labels are pairwise distinct. -/
theorem pair_injective : Injective pair := by
  decide

/-- The `(axis, lateral)` coordinate frame on the projected plane is an
invertible linear equivalence (`det = -12/5 ≠ 0`). -/
def axisLateralEquiv : Plane ≃ₗ[ℝ] Plane where
  toFun p := (axis p, lateral p)
  invFun q := ((5 * q.1 + 7 * q.2) / 12, (5 * q.1 - 5 * q.2) / 12)
  left_inv p := by ext <;> dsimp [axis, lateral] <;> ring
  right_inv q := by ext <;> dsimp [axis, lateral] <;> ring
  map_add' p q := by ext <;> simp [axis, lateral] <;> ring
  map_smul' c p := by ext <;> simp [axis, lateral] <;> ring

/-- Every reference still word has length `6`, has no duplicate labels, and
contains every crossing label `a : Fin 6`. -/
theorem word_structure (positive : Bool) (stage : Fin 5) :
    (word positive stage).length = 6 ∧
    (word positive stage).Nodup ∧
    ∀ a : Fin 6, a ∈ word positive stage := by
  have hbij := ExceptionalQuadruple.ReferenceWord.order_bijective positive stage
  refine ⟨by simp [word], ?_, fun a => ?_⟩
  · rw [word, List.nodup_ofFn]
    exact hbij.1
  · obtain ⟨n, hn⟩ := hbij.2 a
    rw [word, List.mem_ofFn]
    exact ⟨n, hn⟩

/-- Every single certified `Edit` preserves the multiset of crossing labels
(i.e. `w₁.Perm w₂`) and therefore preserves word length. -/
theorem edit_perm {e : Option (Fin 4)} {w₁ w₂ : List (Fin 6)} (E : Edit e w₁ w₂) :
    w₁.Perm w₂ := by
  cases E with
  | exchange pre post a b _ =>
    exact (List.Perm.swap b a post).append_left pre
  | r3 pre post i a b c _ _ =>
    have h3 : [a, b, c].Perm [c, b, a] := by
      exact List.Perm.trans (List.Perm.swap b a [c])
        (List.Perm.trans (List.Perm.cons b (List.Perm.swap c a []))
          (List.Perm.swap c b [a]))
    exact (h3.append_right post).append_left pre

/-- Every finite sequence of certified `Edits` preserves the permutation class
of the crossing word. -/
theorem edits_perm {es : List (Option (Fin 4))} {w₁ w₂ : List (Fin 6)} (E : Edits es w₁ w₂) :
    w₁.Perm w₂ := by
  induction E with
  | nil w => exact List.Perm.refl w
  | cons step _ ih => exact (edit_perm step).trans ih

/-- Extract the ordered list of R3 omission labels from an edit label list. -/
def r3EventLabels (es : List (Option (Fin 4))) : List (Fin 4) :=
  es.filterMap id

/-- The positive side performs the four R3 moves in omission order `[3, 1, 0, 2]`,
whereas both `negativeEdits` and `negativeEditsCommonEnds` perform them in the
exact reversed omission order `[2, 0, 1, 3] = [3, 1, 0, 2].reverse`. -/
theorem reference_r3_order_reversal :
    r3EventLabels [none, some 3, some 1, none, some 0, some 2] = [3, 1, 0, 2] ∧
    r3EventLabels [some 2, some 0, none, some 1, some 3, none] = [2, 0, 1, 3] ∧
    r3EventLabels [none, some 2, some 0, none, some 1, some 3, none, none] = [2, 0, 1, 3] ∧
    r3EventLabels [some 2, some 0, none, some 1, some 3, none] =
      (r3EventLabels [none, some 3, some 1, none, some 0, some 2]).reverse := by
  decide

/-- The reference sign table has exactly 2 positive crossings (`(1, 2)` and
`(1, 3)`) and 4 negative crossings (`(0, 1)`, `(0, 2)`, `(0, 3)`, `(2, 3)`). -/
theorem positiveSign_classification :
    (Finset.univ.filter fun a : Fin 6 => positiveSign a = true).card = 2 ∧
    (Finset.univ.filter fun a : Fin 6 => positiveSign a = false).card = 4 := by
  decide

/-- Bundled package unifying the ten geometric reference stills, their axis
ordering, boundary endpoints, and certified R3/exchange edit sequences. -/
structure ReferenceCrossingWordPackage where
  /-- All six crossings lie strictly inside the braid band `|axis| < 16`. -/
  in_band : ∀ (positive : Bool) (stage : Fin 5) (a : Fin 6),
    |crossingAxis (time positive) (gapHeight 2 1 (time positive) stage) a| < 16
  /-- Crossing axis coordinates are strictly increasing in `order`. -/
  strictMono_axis : ∀ (positive : Bool) (stage : Fin 5),
    StrictMono (fun n => crossingAxis (time positive)
      (gapHeight 2 1 (time positive) stage) (order positive stage n))
  /-- Lower and upper cut endpoints at `±16` are strictly ordered laterally. -/
  strictMono_endpoints : ∀ (positive upper : Bool) (stage : Fin 5),
    let s := time positive
    let t := gapHeight 2 1 s stage
    let b := if upper then (16 : ℝ) else -16
    StrictMono (fun j =>
      let i := endpointOrder upper j
      lateral (heightSlopeSheet 2 1 s i (sourceAtAxis s t b i, t)).1.1)
  /-- Positive-side certified edit sequence from bottom to top word. -/
  posEdits : Edits [none, some 3, some 1, none, some 0, some 2] (word true 0) (word true 4)
  /-- Negative-side certified edit sequence with common endpoints. -/
  negEditsCommon : Edits [none, some 2, some 0, none, some 1, some 3, none, none]
    (word true 0) (word true 4)
  /-- The two sides execute the four R3 moves in opposite omission orders. -/
  reversed_r3_order :
    r3EventLabels [none, some 2, some 0, none, some 1, some 3, none, none] =
      (r3EventLabels [none, some 3, some 1, none, some 0, some 2]).reverse

/-- Canonical instance of `ReferenceCrossingWordPackage`. -/
def canonicalReferenceWordPackage : ReferenceCrossingWordPackage where
  in_band := ExceptionalQuadruple.ReferenceWord.crossingAxis_in_band
  strictMono_axis := ExceptionalQuadruple.ReferenceWord.strictMono_crossingAxis
  strictMono_endpoints := ExceptionalQuadruple.ReferenceWord.strictMono_endpointOrder
  posEdits := positiveEdits
  negEditsCommon := negativeEditsCommonEnds
  reversed_r3_order := by decide

/-! #### Placed Framed Stills & Chamber-Wide Combinatorial-Geometric Match -/

section PlacedStillsBridge

open ExceptionalQuadruple.ReferenceWord

/-- The top-to-bottom crossing label map `Placed.label` is a bijection. -/
theorem placed_label_bijective (positive : Bool) (stage : Fin 5) :
    Bijective (Placed.label positive stage) :=
  (ExceptionalQuadruple.ReferenceWord.order_bijective positive stage).comp
    Fin.revPerm.bijective

/-- Reading crossings top-to-bottom in `Placed.label` corresponds to strictly
decreasing braid coordinate `crossingAxis`. -/
theorem placed_label_strictAnti_axis (positive : Bool) (stage : Fin 5) :
    StrictAnti (fun n => crossingAxis (time positive)
      (gapHeight 2 1 (time positive) stage) (Placed.label positive stage n)) := by
  intro i j hij
  exact ExceptionalQuadruple.ReferenceWord.strictMono_crossingAxis positive stage
    (Fin.rev_lt_rev.mpr hij)

/-- At every stacking layer `n`, the column-to-sheet assignment `Placed.sheetIn`
is a bijection of `Fin 4`. -/
theorem placed_sheetIn_bijective (positive : Bool) (stage : Fin 5) :
    ∀ n : ℕ, Bijective (Placed.sheetIn positive stage n)
  | 0 => by
    change Bijective (endpointOrder true)
    decide
  | n + 1 => by
    have ih := placed_sheetIn_bijective positive stage n
    by_cases h : n < 6
    · have heq : Placed.sheetIn positive stage (n + 1) =
          Equiv.swap (pair (Placed.label positive stage ⟨n, h⟩)).1
            (pair (Placed.label positive stage ⟨n, h⟩)).2 ∘ Placed.sheetIn positive stage n := by
        funext c
        simp [Placed.sheetIn, h]
      rw [heq]
      exact (Equiv.swap _ _).bijective.comp ih
    · have heq : Placed.sheetIn positive stage (n + 1) = Placed.sheetIn positive stage n := by
        funext c
        simp [Placed.sheetIn, h]
      rw [heq]
      exact ih

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}

/-- At every crossing leaf of `Placed.framed positive stage ref`, the under
component index is strictly less than the over component index (depth order). -/
theorem placed_crossing_under_lt_over (positive : Bool) (stage : Fin 5)
    (ref : Fin 4 → ℤ) (x : Fin (Placed.diagram (P := P) (k := k) positive stage).crossings) :
    (Placed.framed (P := P) (k := k) positive stage ref).decoration.underComponent x <
      (Placed.framed (P := P) (k := k) positive stage ref).decoration.overComponent x :=
  pair_fst_lt_snd _

/-- Chamber-wide combinatorial-to-geometric sign bridge: for EVERY parameter
`p = (m, r)` in the two-parameter chamber `heightSlopeFamily.Parameter`, every
reference still `(positive, stage)`, and every crossing leaf `x` of the placed
diagram `Placed.diagram positive stage`, the combinatorial `Diagram.crossingSign`
is `.positive` iff the geometric planar determinant of the lifted sheets of
`heightSlopeSheet m r` at that pair is strictly positive. -/
theorem placed_crossing_sign_matches_chamber (p : heightSlopeFamily.Parameter)
    (s t u v : ℝ) (positive : Bool) (stage : Fin 5)
    (x : Fin (Placed.diagram (P := P) (k := k) positive stage).crossings) :
    let a := Placed.label positive stage (x.cast (Placed.crossing_count positive stage))
    ExoticS4.Movie.Diagram.crossingSign (Placed.diagram (P := P) (k := k) positive stage) x =
        CrossingSign.positive ↔
      0 < planarDet
        (deriv (fun z => (heightSlopeSheet p.val.1 p.val.2 s (pair a).2 (z, t)).1.1) v)
        (deriv (fun z => (heightSlopeSheet p.val.1 p.val.2 s (pair a).1 (z, t)).1.1) u) := by
  dsimp only
  rw [Placed.crossing_sign positive stage x]
  rw [← ExceptionalQuadruple.ReferenceWord.positiveSign_iff p.prop.1 _ p.val.2 s t u v]
  let a := Placed.label positive stage (x.cast (Placed.crossing_count positive stage))
  cases positiveSign a <;> simp

/-- `Placed.transport` satisfies groupoid compatibility on components across any
chain of three reference stills `(p₁, s₁) → (p₂, s₂) → (p₃, s₃)`. -/
theorem placed_transport_comp (p₁ p₂ p₃ : Bool) (s₁ s₂ s₃ : Fin 5) (ref : Fin 4 → ℤ) (i : Fin 4) :
    (Placed.transport (P := P) (k := k) p₂ p₃ s₂ s₃ ref).component
      ((Placed.transport (P := P) (k := k) p₁ p₂ s₁ s₂ ref).component i) =
    (Placed.transport (P := P) (k := k) p₁ p₃ s₁ s₃ ref).component i :=
  rfl

/-- Bundled Section 2 package unifying the two-parameter moduli family,
chamber-wide regular still invariance, signed reference crossing words, and
placed framed diagrams with blackboard transport across all ten stills. -/
structure QuadrupleStillsWordsPlacedPackage (R : Type) [CommRing R] (P : Gl2.Pigments R)
    (k : Type) (ref : Fin 4 → ℤ) where
  /-- Contractibility of the two-parameter MM10 moduli chamber. -/
  contractible_chamber : ContractibleSpace heightSlopeFamily.Parameter
  /-- Reference charts match the original MM10 catalogue at `(2, 1)`. -/
  reference_charts : heightSlopeFamily.charts heightSlopeFamily.reference =
    ExceptionalModel.charts .quadruple ⟨2, by norm_num⟩
  /-- Moduli package for every parameter in the chamber. -/
  moduli : ∀ p : heightSlopeFamily.Parameter, TwoParameterModuliPackage p
  /-- Reference crossing words and certified R3 edit sequences. -/
  words : ReferenceCrossingWordPackage
  /-- Every placed reference still has exactly 6 crossing leaves. -/
  crossing_count : ∀ (positive : Bool) (stage : Fin 5),
    (Placed.diagram (P := P) (k := k) positive stage).crossings = 6
  /-- Every placed reference still has zero self-writhe on all four components. -/
  self_writhe : ∀ (positive : Bool) (stage : Fin 5) (i : Fin 4),
    (Placed.framed (P := P) (k := k) positive stage ref).decoration.selfWrithe i = 0
  /-- Blackboard framing transport between any two of the ten reference stills. -/
  transport : ∀ (p q : Bool) (i j : Fin 5),
    BlackboardTransport (Placed.framed (P := P) (k := k) p i ref)
      (Placed.framed (P := P) (k := k) q j ref)
  /-- Chamber-wide agreement of combinatorial crossing signs with geometric
  sheet determinants across all `(m, r) ∈ heightSlopeFamily.Parameter`. -/
  sign_match : ∀ (p : heightSlopeFamily.Parameter) (s t u v : ℝ)
    (positive : Bool) (stage : Fin 5)
    (x : Fin (Placed.diagram (P := P) (k := k) positive stage).crossings),
    let a := Placed.label positive stage (x.cast (Placed.crossing_count positive stage))
    ExoticS4.Movie.Diagram.crossingSign (Placed.diagram (P := P) (k := k) positive stage) x =
        CrossingSign.positive ↔
      0 < planarDet
        (deriv (fun z => (heightSlopeSheet p.val.1 p.val.2 s (pair a).2 (z, t)).1.1) v)
        (deriv (fun z => (heightSlopeSheet p.val.1 p.val.2 s (pair a).1 (z, t)).1.1) u)

/-- Canonical construction of `QuadrupleStillsWordsPlacedPackage` for any ring
`R`, pigments `P`, color type `k`, and framing correction `ref`. -/
def canonicalStillsWordsPlacedPackage (R : Type) [CommRing R] (P : Gl2.Pigments R)
    (k : Type) (ref : Fin 4 → ℤ) : QuadrupleStillsWordsPlacedPackage R P k ref where
  contractible_chamber := ExceptionalQuadruple.contractible_heightSlopeFamily
  reference_charts := ExceptionalQuadruple.heightSlopeFamily_reference_charts
  moduli := TwoParameterModuliPackage.ofParameter
  words := canonicalReferenceWordPackage
  crossing_count := Placed.crossing_count
  self_writhe positive stage i := Placed.self_writhe positive stage ref i
  transport p q i j := Placed.transport p q i j ref
  sign_match := placed_crossing_sign_matches_chamber

end PlacedStillsBridge

end QuadrupleFamiliesWordsPlacedStills

/-! ### Section 3: Framed Collars, Curvature Obstruction & Boundary Geometry Package -/

section CollarCurvatureBoundary

open ExceptionalQuadruple (Plane Ambient sheet sheetEquation tripleHeight triplePoint direction
  heightSlopeSheet heightSlopeTriple heightSlopeFamily gapHeight curvedSheet curvedPath
  quadraticSheet boundaryFactor boundaryHeight resizeBoundary quadraticBoundaryNormal
  BoundaryRescalingChamber quadraticChamberPath)
open ExceptionalQuadruple.ReferenceWord (time lateral sourceAtAxis endpointOrder)
open ExceptionalQuadruple.ReferenceWord.Placed (graph cutoff collaredGraph normal depthWeight shear)

/-! #### Stationary Braid-End Collars, Triple-Free Height Collars & Additive Shear Group -/

/-- Inside the core braid band `|b| ≤ 16`, `collaredGraph` coincides pointwise
with the lateral coordinate of the actual lifted reference strand. -/
theorem collaredGraph_core_eq_lateral {s t b : ℝ} (hb : |b| ≤ 16) (i : Fin 4) :
    collaredGraph s t b i =
      lateral (heightSlopeSheet 2 1 s i (sourceAtAxis s t b i, t)).1.1 := by
  rw [collaredGraph, ExceptionalQuadruple.ReferenceWord.Placed.cutoff_core hb, one_mul, one_mul,
    ExceptionalQuadruple.ReferenceWord.Placed.graph_eq]

/-- Beyond the transition collar `17 ≤ |b|`, `collaredGraph` is independent of
both outer time `s` and movie height `t`. -/
theorem collaredGraph_end_eq_zero (s t : ℝ) {b : ℝ} (hb : 17 ≤ |b|) (i : Fin 4) :
    collaredGraph s t b i = graph 0 0 b i := by
  simp [collaredGraph, ExceptionalQuadruple.ReferenceWord.Placed.cutoff_end hb]

/-- At the lower and upper core cuts `b = ±16`, the collared strands in all ten
reference stills follow the exact strict lateral order `endpointOrder`. -/
theorem collaredGraph_strictMono_endpoints (positive upper : Bool) (stage : Fin 5) :
    let s := time positive
    let t := gapHeight 2 1 s stage
    let b := if upper then (16 : ℝ) else -16
    StrictMono (fun j => collaredGraph s t b (endpointOrder upper j)) := by
  dsimp only
  have hb : |(if upper then (16 : ℝ) else -16)| ≤ 16 := by cases upper <;> norm_num
  have hfun : (fun j => collaredGraph (time positive)
        (gapHeight 2 1 (time positive) stage) (if upper then (16 : ℝ) else -16)
        (endpointOrder upper j)) =
      (fun j => lateral (heightSlopeSheet 2 1 (time positive) (endpointOrder upper j)
        (sourceAtAxis (time positive) (gapHeight 2 1 (time positive) stage)
          (if upper then (16 : ℝ) else -16) (endpointOrder upper j),
          gapHeight 2 1 (time positive) stage)).1.1) :=
    funext fun j => collaredGraph_core_eq_lateral hb (endpointOrder upper j)
  rw [hfun]
  exact ExceptionalQuadruple.ReferenceWord.strictMono_endpointOrder positive upper stage

/-- All ten reference stills `(time positive, gapHeight 2 1 (time positive) stage)`
lie inside the collar window `|s| ≤ 1 ∧ |t| ≤ 2`. -/
theorem reference_stills_in_collar_window (positive : Bool) (stage : Fin 5) :
    |time positive| ≤ 1 ∧ |gapHeight 2 1 (time positive) stage| ≤ 2 := by
  cases positive <;> fin_cases stage <;>
    norm_num [time, gapHeight, ExceptionalQuadruple.positiveGapHeight, heightSlopeTriple]

/-- Consequently, in every one of the ten reference stills, every pair crossing
of the collared graph coincides with the untapered affine crossing and occurs
strictly inside the core band `|b| < 16`. -/
theorem reference_collared_crossings_match_core (positive : Bool) (stage : Fin 5)
    (b : ℝ) {i j : Fin 4} (hij : i ≠ j) :
    let s := time positive
    let t := gapHeight 2 1 s stage
    (collaredGraph s t b i = collaredGraph s t b j ↔ graph s t b i = graph s t b j) ∧
    (collaredGraph s t b i = collaredGraph s t b j → |b| < 16) := by
  dsimp only
  obtain ⟨hs, ht⟩ := reference_stills_in_collar_window positive stage
  have hiff := ExceptionalQuadruple.ReferenceWord.Placed.collared_crossing_iff hs ht b hij
  exact ⟨hiff, fun h =>
    ExceptionalQuadruple.ReferenceWord.Placed.crossing_in_core hs ht hij (hiff.mp h)⟩

/-- Zero-displacement collar shear is the identity. -/
theorem shear_self (s b d y : ℝ) : shear s s b d y = y := by
  unfold shear
  ring

/-- The collar shear satisfies the additive group composition law in `s' - s`. -/
theorem shear_comp (s s' s'' b d y : ℝ) :
    shear s' s'' b d (shear s s' b d y) = shear s s'' b d y := by
  unfold shear
  ring

/-- For every `(s, s', b, d)`, `shear s s' b d` is bijective with inverse
`shear s' s b d`. -/
theorem shear_bijective (s s' b d : ℝ) : Bijective (shear s s' b d) :=
  ⟨LeftInverse.injective (ExceptionalQuadruple.ReferenceWord.Placed.shear_inverse s s' b d),
    RightInverse.surjective (ExceptionalQuadruple.ReferenceWord.Placed.shear_inverse s' s b d)⟩

/-- The full ambient collar-shear equivalence on `(t, b, y, d) ∈ ℝ⁴` fixing
movie height `t`, braid coordinate `b`, and depth `d`, and shifting the lateral
coordinate `y` by `shear s s' b d y`. -/
def ambientCollarShearEquiv (s s' : ℝ) : (ℝ × ℝ × ℝ × ℝ) ≃ (ℝ × ℝ × ℝ × ℝ) where
  toFun p := (p.1, p.2.1, shear s s' p.2.1 p.2.2.2 p.2.2.1, p.2.2.2)
  invFun p := (p.1, p.2.1, shear s' s p.2.1 p.2.2.2 p.2.2.1, p.2.2.2)
  left_inv p := by
    simp [ExceptionalQuadruple.ReferenceWord.Placed.shear_inverse]
  right_inv p := by
    simp [ExceptionalQuadruple.ReferenceWord.Placed.shear_inverse]

/-- `ambientCollarShearEquiv` is smooth together with its inverse, fixes both
padded braid ends `17 ≤ |b|` pointwise, and preserves both ordered normal
coordinates on every `1/4`-radius sheet depth tube. -/
theorem ambientCollarShearEquiv_properties (s s' : ℝ) :
    ContDiff ℝ ∞ (ambientCollarShearEquiv s s') ∧
    ContDiff ℝ ∞ (ambientCollarShearEquiv s s').symm ∧
    (∀ t b y d, 17 ≤ |b| → ambientCollarShearEquiv s s' (t, b, y, d) = (t, b, y, d)) ∧
    (∀ t b y d (i : Fin 4), |d - (i.val : ℝ)| ≤ 1 / 4 →
      let q := ambientCollarShearEquiv s s' (t, b, y, d)
      normal s' q.1 q.2.1 i q.2.2.1 q.2.2.2 = normal s t b i y d) := by
  refine ⟨?_, ?_, fun t b y d hb => ?_, fun t b y d i hd => ?_⟩
  · have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
        (s, s', p.2.1, p.2.2.2, p.2.2.1)) := by fun_prop
    have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => shear s s' p.2.1 p.2.2.2 p.2.2.1) :=
      ExceptionalQuadruple.ReferenceWord.Placed.smooth_shear.comp harg
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
      (p.1, p.2.1, shear s s' p.2.1 p.2.2.2 p.2.2.1, p.2.2.2))
    fun_prop
  · have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
        (s', s, p.2.1, p.2.2.2, p.2.2.1)) := by fun_prop
    have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => shear s' s p.2.1 p.2.2.2 p.2.2.1) :=
      ExceptionalQuadruple.ReferenceWord.Placed.smooth_shear.comp harg
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
      (p.1, p.2.1, shear s' s p.2.1 p.2.2.2 p.2.2.1, p.2.2.2))
    fun_prop
  · simp [ambientCollarShearEquiv, ExceptionalQuadruple.ReferenceWord.Placed.shear_end s s' d y hb]
  · simpa [ambientCollarShearEquiv] using
      ExceptionalQuadruple.ReferenceWord.Placed.normal_shear s s' t b i y d hd

/-- Bundled framed collar and shear package for the reference MM10 movie
(`ExceptionalQuadrupleCollar`). -/
structure FramedCollarShearPackage where
  /-- Collared lateral graph functions for the four strands. -/
  strandGraph : ℝ → ℝ → ℝ → Fin 4 → ℝ
  /-- Ambient collar-shear equivalence between any two outer times `s, s'`. -/
  shearEquiv : ℝ → ℝ → (ℝ × ℝ × ℝ × ℝ) ≃ (ℝ × ℝ × ℝ × ℝ)
  /-- Joint smoothness of all four collared strand graphs. -/
  smooth_graphs : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => strandGraph z.1 z.2.1 z.2.2 i)
  /-- Full normal coordinates match untapered affine graphs on `|b| ≤ 16`. -/
  core_normals : ∀ s t b, |b| ≤ 16 → ∀ (i : Fin 4) (y d : ℝ),
    normal s t b i y d = (y - graph s t b i, d - (i.val : ℝ))
  /-- Full normal coordinates are stationary across all `(s, t)` on `17 ≤ |b|`. -/
  stationary_end_normals : ∀ s t s' t' b, 17 ≤ |b| → ∀ (i : Fin 4) (y d : ℝ),
    normal s t b i y d = normal s' t' b i y d
  /-- Collared triple incidences match affine triple incidences on `|s| ≤ 1, |t| ≤ 2`. -/
  triple_match : ∀ {s t : ℝ}, |s| ≤ 1 → |t| ≤ 2 → ∀ (i : Fin 4) (b : ℝ),
    (∀ j : Fin 3, strandGraph s t b (i.succAbove j) = strandGraph s t b (i.succAbove 0)) ↔
      ∀ j : Fin 3, graph s t b (i.succAbove j) = graph s t b (i.succAbove 0)
  /-- Both movie-height collars `1 < |t| ≤ 2` are triple-free for all `|s| ≤ 1`. -/
  triple_free_height_collars : ∀ {s t : ℝ}, |s| ≤ 1 → 1 < |t| → |t| ≤ 2 →
    ∀ (i : Fin 4) (b : ℝ),
      ¬ ∀ j : Fin 3, strandGraph s t b (i.succAbove j) = strandGraph s t b (i.succAbove 0)
  /-- Smoothness, end-fixity, and normal preservation of `shearEquiv`. -/
  shear_props : ∀ s s',
    ContDiff ℝ ∞ (shearEquiv s s') ∧
    ContDiff ℝ ∞ (shearEquiv s s').symm ∧
    (∀ t b y d, 17 ≤ |b| → shearEquiv s s' (t, b, y, d) = (t, b, y, d)) ∧
    (∀ t b y d (i : Fin 4), |d - (i.val : ℝ)| ≤ 1 / 4 →
      let q := shearEquiv s s' (t, b, y, d)
      normal s' q.1 q.2.1 i q.2.2.1 q.2.2.2 = normal s t b i y d)

/-- Canonical instance of `FramedCollarShearPackage`. -/
def canonicalFramedCollarShearPackage : FramedCollarShearPackage where
  strandGraph := collaredGraph
  shearEquiv := ambientCollarShearEquiv
  smooth_graphs := ExceptionalQuadruple.ReferenceWord.Placed.smooth_collaredGraph
  core_normals s t b hb i y d :=
    ExceptionalQuadruple.ReferenceWord.Placed.normal_core s t b hb i y d
  stationary_end_normals := ExceptionalQuadruple.ReferenceWord.Placed.normal_collar
  triple_match hs ht i b :=
    ExceptionalQuadruple.ReferenceWord.Placed.collared_triple_iff hs ht i b
  triple_free_height_collars hs ht ht' i b :=
    ExceptionalQuadruple.ReferenceWord.Placed.no_triple_height_collar hs ht ht' i b
  shear_props := ambientCollarShearEquiv_properties

/-! #### Second-Order Curvature Obstruction Across All of `heightSlopeFamily` -/

/-- Each curved sheet lies at constant depth `i`. -/
theorem curvedSheet_depth (s : ℝ) (i : Fin 4) (q : Plane) :
    (curvedSheet s i q).2 = (i.val : ℝ) :=
  sheet_depth 2 (s + q.2 ^ 2) i q

/-- Distinct sheets of the curved MM10 model are disjoint in ambient space. -/
theorem curvedSheet_sheets_disjoint (s : ℝ) {i j : Fin 4} (hij : i ≠ j) (q q' : Plane) :
    curvedSheet s i q ≠ curvedSheet s j q' := by
  intro h
  have hd := congrArg Prod.snd h
  rw [curvedSheet_depth, curvedSheet_depth] at hd
  exact hij (Fin.ext (Nat.cast_injective hd))

/-- At the central slice `(s, t) = (0, 0)`, the curved sheets coincide
pointwise with the affine reference sheets `sheet 2 0`. -/
theorem curvedSheet_central_eq (i : Fin 4) (u : ℝ) :
    curvedSheet 0 i (u, 0) = sheet 2 0 i (u, 0) ∧
    (curvedSheet 0 i (u, 0)).1.1 = u • direction 2 i := by
  refine ⟨by simp [curvedSheet], ?_⟩
  simpa [curvedSheet] using ExceptionalQuadruple.central_strand 2 i u

/-- The curved arrangement has a unique quadruple incidence at `(s, t, p) = (0, 0, 0)`. -/
theorem curvedSheet_quadruple_iff (s t : ℝ) (p : Plane) :
    (∀ i : Fin 4, ∃ u, (curvedSheet s i (u, t)).1.1 = p) ↔ s = 0 ∧ t = 0 ∧ p = 0 := by
  simp only [curvedSheet, ExceptionalQuadruple.mem_projected_sheet_iff,
    ExceptionalQuadruple.quadruple_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by rw [h2] at h1; norm_num at h1; exact h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- No `C²` time–height flag change with nonzero time and height derivatives
straightens the four curved triple tracks into ANY member `p = (m, r)` of the
two-parameter affine chamber `heightSlopeFamily`, even allowing an arbitrary
relabeling `π : Equiv.Perm (Fin 4)` of the four sheets. -/
theorem curved_not_flag_equivalent_to_heightSlopeFamily
    (p : heightSlopeFamily.Parameter) (π : Equiv.Perm (Fin 4))
    {T : Plane → ℝ} {τ : ℝ → ℝ}
    (hT : ContDiffAt ℝ 2 T 0) (hτ : ContDiffAt ℝ 2 τ 0)
    (hvert : fderiv ℝ T 0 (0, 1) ≠ 0) (htime : deriv τ 0 ≠ 0) :
    ¬ ∀ i : Fin 4, (T ∘ curvedPath (tripleHeight 2 1 i)) =ᶠ[𝓝 0]
      fun u => heightSlopeTriple p.val.1 p.val.2
        (τ (curvedPath (tripleHeight 2 1 i) u).1) (π i) := by
  intro h
  have hlin (j : Fin 4) (s' : ℝ) :
      heightSlopeTriple p.val.1 p.val.2 s' j = heightSlopeTriple p.val.1 p.val.2 1 j * s' := by
    fin_cases j <;> dsimp [heightSlopeTriple] <;> ring
  apply ExceptionalQuadruple.curved_triples_not_straightenable hT hτ hvert htime
    (fun i => heightSlopeTriple p.val.1 p.val.2 1 (π i))
  intro i
  exact (h i).mono fun u hu => hu.trans (hlin (π i) _)

/-! #### Quadratic Boundary Rescaling & Obstruction-vs-Resolution Dichotomy -/

/-- At `u = 0`, `quadraticSheet` equals `curvedSheet`; at `u = 1`, it equals
the reference affine model `sheet 2` (and `heightSlopeSheet 2 1`). -/
theorem quadraticSheet_endpoints (s : ℝ) (i : Fin 4) (q : Plane) :
    quadraticSheet 0 s i q = curvedSheet s i q ∧
    quadraticSheet 1 s i q = sheet 2 s i q ∧
    quadraticSheet 1 s i q = heightSlopeSheet 2 1 s i q := by
  refine ⟨by simp [quadraticSheet, curvedSheet], by simp [quadraticSheet], ?_⟩
  simp [quadraticSheet, ExceptionalQuadruple.heightSlopeSheet_one]

/-- `resizeBoundary` fixes the ambient depth coordinate `p.2` and defines a
multiplicative action of nonzero scalars on `Ambient`. -/
theorem resizeBoundary_action (a b : ℝ) (p : Ambient) :
    (resizeBoundary a p).2 = p.2 ∧
    resizeBoundary 1 p = p ∧
    resizeBoundary b (resizeBoundary a p) = resizeBoundary (a * b) p := by
  refine ⟨rfl, by simp [resizeBoundary], ?_⟩
  simp only [resizeBoundary, div_div]

/-- Uniform strict triple-height ordering across the entire quadratic chamber
path `quadraticChamberPath`: for every `u : I` and every `0 < |s| < 1/16`,
there is a unique 4-tuple `v : Fin 4 → ℝ` in `[-2, 2]` of normalized R3 heights
of `quadraticSheet u s`, strictly ordered `v 3 < v 1 < v 0 < v 2`; hence the
physical R3 heights `s * v i` occur in exact order `3 < 1 < 0 < 2` for `s > 0`
and reversed order `2 < 0 < 1 < 3` for `s < 0`. -/
theorem quadraticTriple_unique_and_ordered {s : ℝ} (hs : s ≠ 0) (hsmall : |s| < 1 / 16)
    (u : I) :
    ∃ v : Fin 4 → ℝ,
      (∀ i, v i ∈ Icc (-2 : ℝ) 2 ∧
        (∃ p : Plane, ∀ j, j ≠ i → ∃ x, (quadraticSheet u s j (x, s * v i)).1.1 = p)) ∧
      (∀ i w, w ∈ Icc (-2 : ℝ) 2 →
        (∃ p : Plane, ∀ j, j ≠ i → ∃ x, (quadraticSheet u s j (x, s * w)).1.1 = p) →
        w = v i) ∧
      (v 3 < v 1 ∧ v 1 < v 0 ∧ v 0 < v 2) ∧
      (0 < s → s * v 3 < s * v 1 ∧ s * v 1 < s * v 0 ∧ s * v 0 < s * v 2) ∧
      (s < 0 → s * v 2 < s * v 0 ∧ s * v 0 < s * v 1 ∧ s * v 1 < s * v 3) := by
  choose v hv huniq using fun i =>
    ExceptionalQuadruple.quadraticTriple_existsUnique hs hsmall u i
  let h := (1 - (u : ℝ)) * s
  have hh : |h| < 1 / 16 := ExceptionalQuadruple.abs_boundaryParameter hsmall u
  have hmono := ExceptionalQuadruple.strictMonoOn_boundaryHeight hh
  have hbh (i : Fin 4) : boundaryHeight h (v i) = tripleHeight 2 1 i :=
    (ExceptionalQuadruple.quadraticTriple_iff u s (v i) hs i
      (ExceptionalQuadruple.boundaryFactor_pos hh (hv i).1).ne').mp (hv i).2
  have hlt {i j : Fin 4} (ht : tripleHeight 2 1 i < tripleHeight 2 1 j) : v i < v j := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · rw [← hbh i, ← hbh j, heq] at ht
      exact lt_irrefl _ ht
    · have hbh_gt := hmono (hv j).1 (hv i).1 hgt
      rw [hbh j, hbh i] at hbh_gt
      exact lt_asymm ht hbh_gt
  have hord := ExceptionalQuadruple.triple_order_pos (m := 2) (s := 1) (by norm_num) zero_lt_one
  have hv31 : v 3 < v 1 := hlt hord.1
  have hv10 : v 1 < v 0 := hlt hord.2.1
  have hv02 : v 0 < v 2 := hlt hord.2.2
  refine ⟨v, hv, fun i w hw htr => huniq i w ⟨hw, htr⟩, ⟨hv31, hv10, hv02⟩,
    fun hpos => ⟨mul_lt_mul_of_pos_left hv31 hpos, mul_lt_mul_of_pos_left hv10 hpos,
      mul_lt_mul_of_pos_left hv02 hpos⟩,
    fun hneg => ⟨mul_lt_mul_of_neg_left hv02 hneg, mul_lt_mul_of_neg_left hv10 hneg,
      mul_lt_mul_of_neg_left hv31 hneg⟩⟩

/-- The chamber path `quadraticChamberPath` starts at `Charts.ofPlanar curvedSheet`
and terminates at the exact reference chart of `heightSlopeFamily`. -/
theorem quadraticChamberPath_endpoints :
    quadraticChamberPath.charts 0 = ExceptionalModel.Charts.ofPlanar curvedSheet ∧
    quadraticChamberPath.charts 1 = heightSlopeFamily.charts heightSlopeFamily.reference := by
  refine ⟨ExceptionalQuadruple.quadraticChamberPath_initial, ?_⟩
  rw [quadraticChamberPath.charts_one, ExceptionalQuadruple.heightSlopeFamily_reference_charts]
  rfl

/-- Master Section 3 Obstruction-vs-Resolution Dichotomy:
(1) `curvedSheet` has the identical spacetime first jet as the affine reference
    `sheet 2`, yet is second-order obstructed from smooth `C²` time–height
    straightening into ANY member `p` of `heightSlopeFamily` under ANY sheet
    permutation `π`;
(2) nevertheless, `quadraticChamberPath` smoothly connects `curvedSheet` to
    `heightSlopeFamily.reference` inside `BoundaryRescalingChamber`, pulling
    back both ordered normal coordinates off all four sheets via
    `resizeBoundary_normal`, and comparing both boundary movies to the
    reference under any geometric `BoundaryReading` and `ChamberReading`. -/
theorem quadratic_obstruction_vs_chamber_resolution :
    (∀ i : Fin 4,
      fderiv ℝ (fun z : ℝ × Plane => curvedSheet z.1 i z.2) 0 =
        fderiv ℝ (fun z : ℝ × Plane => sheet 2 z.1 i z.2) 0) ∧
    (∀ (p : heightSlopeFamily.Parameter) (π : Equiv.Perm (Fin 4))
      {T : Plane → ℝ} {τ : ℝ → ℝ},
      ContDiffAt ℝ 2 T 0 → ContDiffAt ℝ 2 τ 0 →
      fderiv ℝ T 0 (0, 1) ≠ 0 → deriv τ 0 ≠ 0 →
      ¬ ∀ i : Fin 4, (T ∘ curvedPath (tripleHeight 2 1 i)) =ᶠ[𝓝 0]
        fun u => heightSlopeTriple p.val.1 p.val.2
          (τ (curvedPath (tripleHeight 2 1 i) u).1) (π i)) ∧
    (quadraticChamberPath.charts 0 = ExceptionalModel.Charts.ofPlanar curvedSheet ∧
      quadraticChamberPath.charts 1 = heightSlopeFamily.charts heightSlopeFamily.reference) ∧
    (∀ {Presentation : Type*} {recut : Presentation → Presentation → Prop}
      {reads : ExceptionalModel.Charts → Presentation × Presentation → Prop}
      (B : ExceptionalModel.BoundaryReading heightSlopeFamily recut reads)
      (actual : Presentation × Presentation),
      let D : ExceptionalModel.ChamberPath BoundaryRescalingChamber
          (heightSlopeFamily.charts heightSlopeFamily.reference) :=
        { sheet := quadraticChamberPath.sheet
          smooth := quadraticChamberPath.smooth
          continuous := quadraticChamberPath.continuous
          stays := quadraticChamberPath.stays
          at_model := by
            funext s i q
            exact congrArg ExceptionalModel.pack (quadraticSheet_endpoints s i q).2.2 }
      ExceptionalModel.ChamberReading D recut reads actual (B.sides heightSlopeFamily.reference) →
      reads (ExceptionalModel.Charts.ofPlanar curvedSheet) actual ∧
        ExceptionalModel.SameSides recut actual (B.sides heightSlopeFamily.reference)) := by
  refine ⟨ExceptionalQuadruple.fderiv_curvedSheet,
    fun p π {_ _} hT hτ hvert htime =>
      curved_not_flag_equivalent_to_heightSlopeFamily p π hT hτ hvert htime,
    quadraticChamberPath_endpoints, ?_⟩
  intro Presentation recut reads B actual D R
  have h0 : D.charts 0 = ExceptionalModel.Charts.ofPlanar curvedSheet :=
    ExceptionalQuadruple.quadraticChamberPath_initial
  obtain ⟨hr0, _, hsame⟩ :=
    ExceptionalModel.exceptional_germ_has_model B heightSlopeFamily.reference D actual R
  exact ⟨h0 ▸ hr0, hsame⟩

/-- Bundled Section 3 package unifying stationary framed collars, ambient
collar shears, second-order curvature obstruction, and quadratic boundary
rescaling. -/
structure CollarCurvatureBoundaryPackage where
  /-- Framed collar and ambient shear package. -/
  collar : FramedCollarShearPackage
  /-- Smooth chamber path from the curved obstruction to the affine reference. -/
  chamberPath : ExceptionalModel.ChamberPath BoundaryRescalingChamber
    (ExceptionalModel.Charts.ofPlanar (sheet 2))
  /-- First-order jet equality between `curvedSheet` and `sheet 2`. -/
  curved_first_jet : ∀ i : Fin 4,
    fderiv ℝ (fun z : ℝ × Plane => curvedSheet z.1 i z.2) 0 =
      fderiv ℝ (fun z : ℝ × Plane => sheet 2 z.1 i z.2) 0
  /-- Second-order straightening obstruction across all of `heightSlopeFamily`. -/
  curvature_obstruction : ∀ (p : heightSlopeFamily.Parameter) (π : Equiv.Perm (Fin 4))
    {T : Plane → ℝ} {τ : ℝ → ℝ},
    ContDiffAt ℝ 2 T 0 → ContDiffAt ℝ 2 τ 0 →
    fderiv ℝ T 0 (0, 1) ≠ 0 → deriv τ 0 ≠ 0 →
    ¬ ∀ i : Fin 4, (T ∘ curvedPath (tripleHeight 2 1 i)) =ᶠ[𝓝 0]
      fun u => heightSlopeTriple p.val.1 p.val.2
        (τ (curvedPath (tripleHeight 2 1 i) u).1) (π i)
  /-- Off-sheet normal coordinate pullback under `resizeBoundary`. -/
  normal_pullback : ∀ u s v, s ≠ 0 → ∀ (i : Fin 4) (p : Ambient),
    p.1.2 = s * v → boundaryFactor ((1 - u) * s) v ≠ 0 →
    let z := resizeBoundary (boundaryFactor ((1 - u) * s) v) p
    (sheetEquation 2 s z.1.2 i z.1.1, z.2 - (i.val : ℝ)) =
      quadraticBoundaryNormal u s i p
  /-- Endpoints of `chamberPath` connect `curvedSheet` to `heightSlopeFamily.reference`. -/
  path_endpoints :
    chamberPath.charts 0 = ExceptionalModel.Charts.ofPlanar curvedSheet ∧
    chamberPath.charts 1 = heightSlopeFamily.charts heightSlopeFamily.reference

/-- Canonical instance of `CollarCurvatureBoundaryPackage`. -/
def canonicalCollarCurvatureBoundaryPackage : CollarCurvatureBoundaryPackage where
  collar := canonicalFramedCollarShearPackage
  chamberPath := quadraticChamberPath
  curved_first_jet := ExceptionalQuadruple.fderiv_curvedSheet
  curvature_obstruction p π {_ _} hT hτ hvert htime :=
    curved_not_flag_equivalent_to_heightSlopeFamily p π hT hτ hvert htime
  normal_pullback u s v hs i p ht hF :=
    ExceptionalQuadruple.resizeBoundary_normal u s v hs i p ht hF
  path_endpoints := quadraticChamberPath_endpoints

end CollarCurvatureBoundary

/-! ### Section 4: Tangent Deformations, Graph Deformations & Depth Levels Package -/

section TangentDeformationDepth

open ExceptionalQuadruple (Plane Ambient sheetEquation heightSlopeSheet heightSlopeEquation
  heightSlopeTriple heightSlopePoint heightSlopeFamily crossingSource gapHeight direction planarDet)
open ExceptionalQuadruple.ReferenceWord (pair positiveSign)
open ExceptionalQuadruple.ReferenceWord.Placed (graph cutoff collaredGraph)
open ExceptionalQuadruple.Tangent (Rows Space Ordered temporal planar heightScale reference column
  slope outerRef heightRef ModelChart Ranked)
open ExceptionalGraphDeformation (rescale supported tripleDifference)
open ExceptionalQuadruple.Depth (Tubes Flattening)

/-! #### Affine MM10 Catalogue Admission into `heightSlopeFamily` -/

section AffineAdmission

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every linear catalogue chart `C : ModelChart F outer height` selects a point
in the contractible two-parameter chamber `heightSlopeFamily.Parameter`. -/
def modelChartParameter {F : E ≃ₗ[ℝ] Rows} {outer height : E →ₗ[ℝ] ℝ}
    (C : ModelChart F outer height) : heightSlopeFamily.Parameter :=
  ⟨(C.m, C.r), C.chamber⟩

/-- In a `ModelChart`, simultaneous vanishing of all four physical sheet
equations—equivalently, all four charted two-parameter sheet equations—holds
uniquely at the origin `z = 0`. -/
theorem modelChart_quadruple_iff {F : E ≃ₗ[ℝ] Rows} {outer height : E →ₗ[ℝ] ℝ}
    (C : ModelChart F outer height) (z : E) :
    ((∀ i : Fin 4, F z i = 0) ↔ z = 0) ∧
    ((∀ i : Fin 4,
      heightSlopeEquation C.m C.r (C.chart z).1.1 (C.chart z).1.2 i (C.chart z).2 = 0) ↔
      z = 0) := by
  have hF : (∀ i : Fin 4, F z i = 0) ↔ z = 0 := by
    constructor
    · intro h
      apply F.injective
      ext i
      simp [h i]
    · rintro rfl i
      simp
  refine ⟨hF, ?_⟩
  have hEq : (∀ i : Fin 4,
      heightSlopeEquation C.m C.r (C.chart z).1.1 (C.chart z).1.2 i (C.chart z).2 = 0) ↔
      ∀ i : Fin 4, F z i = 0 := by
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := C.labels.surjective i
      exact (C.sheet_iff z j).mp (h j)
    · intro h i
      exact (C.sheet_iff z i).mpr (h (C.labels i))
  exact hEq.trans hF

/-- In a `ModelChart`, simultaneous vanishing of the three physical sheet
equations omitting `C.labels i` occurs iff the chart coordinates equal the
labelled triple height and planar triple point of `heightSlopeFamily`. -/
theorem modelChart_triple_iff {F : E ≃ₗ[ℝ] Rows} {outer height : E →ₗ[ℝ] ℝ}
    (C : ModelChart F outer height) (z : E) (i : Fin 4) :
    (∀ j : Fin 4, j ≠ i → F z (C.labels j) = 0) ↔
      (C.chart z).1.2 = heightSlopeTriple C.m C.r (outer z) i ∧
      (C.chart z).2 = heightSlopePoint C.m C.r (outer z) i := by
  have hiff : (∀ j : Fin 4, j ≠ i → F z (C.labels j) = 0) ↔
      ∀ j : Fin 4, j ≠ i →
        heightSlopeEquation C.m C.r (C.chart z).1.1 (C.chart z).1.2 j (C.chart z).2 = 0 :=
    forall_congr' fun j => imp_congr_right fun _ => (C.sheet_iff z j).symm
  rw [hiff, ExceptionalQuadruple.heightSlope_triple_iff C.chamber.1 C.chamber.2, C.time_eq]

/-- At fixed outer time `outer z₁ = outer z₂`, a `ModelChart` preserves strict
order of physical movie height. -/
theorem modelChart_height_lt_iff {F : E ≃ₗ[ℝ] Rows} {outer height : E →ₗ[ℝ] ℝ}
    (C : ModelChart F outer height) {z₁ z₂ : E} (ho : outer z₁ = outer z₂) :
    height z₁ < height z₂ ↔ (C.chart z₁).1.2 < (C.chart z₂).1.2 := by
  rw [C.height_eq z₁, C.height_eq z₂, ho]
  constructor
  · intro h
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right h _) C.increasing
  · intro h
    have hsub := lt_of_mul_lt_mul_left h C.increasing.le
    linarith

/-- Every `ModelChart` lands in `heightSlopeFamily.Parameter` where all ten
regular gap stills share the exact reference crossing orders and signs, and
match the combinatorial crossing signs of `Placed.diagram`. -/
theorem modelChart_stills_match_reference {F : E ≃ₗ[ℝ] Rows} {outer height : E →ₗ[ℝ] ℝ}
    (C : ModelChart F outer height) {s : ℝ} (hs : s ≠ 0) (stage : Fin 5) :
    (∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k →
      (crossingSource C.m C.r s (gapHeight C.m C.r s stage) i j <
          crossingSource C.m C.r s (gapHeight C.m C.r s stage) i k ↔
        crossingSource 2 1 s (gapHeight 2 1 s stage) i j <
          crossingSource 2 1 s (gapHeight 2 1 s stage) i k)) ∧
    (∀ (a : Fin 6) (u v : ℝ),
      positiveSign a = true ↔
        0 < planarDet
          (deriv (fun x => (heightSlopeSheet C.m C.r s (pair a).2
            (x, gapHeight C.m C.r s stage)).1.1) v)
          (deriv (fun x => (heightSlopeSheet C.m C.r s (pair a).1
            (x, gapHeight C.m C.r s stage)).1.1) u)) :=
  chamber_still_order_and_sign_invariance (modelChartParameter C) hs stage

/-- Every canonical two-parameter reference `(m, r)` with `1 < m` and `0 < r`
satisfies the fixed-time rank tests `Tangent.Ranked`. -/
theorem reference_ranked {m r : ℝ} (hm : 1 < m) (hr : 0 < r) :
    Ranked (reference m r) outerRef heightRef where
  triple i v ho hzero := by
    let w : Rows := reference m r v
    have hw : w = w i • Pi.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [w]
      · simp [w, hzero j hji, hji]
    have hv : v = w i • (reference m r).symm (Pi.single i 1) := by
      apply (reference m r).injective
      rw [map_smul, LinearEquiv.apply_symm_apply]
      exact hw
    have hcol : column (reference m r) outerRef i ≠ 0 := by
      rw [ExceptionalQuadruple.Tangent.reference_outer]
      fin_cases i <;> dsimp <;> linarith
    have h0 : w i * column (reference m r) outerRef i = 0 := by
      have h1 := congrArg outerRef hv
      rw [ho, map_smul, smul_eq_mul] at h1
      exact h1.symm
    have hwi : w i = 0 := (mul_eq_zero.mp h0).resolve_right hcol
    rw [hv, hwi, zero_smul]
  pair i j hij v ho hh hi hj := by
    rcases v with ⟨⟨s, t⟩, ⟨x, y⟩⟩
    have hs : s = 0 := ho
    have ht : t = 0 := hh
    subst hs; subst ht
    rw [ExceptionalQuadruple.Tangent.reference_apply] at hi hj
    have hxy : x = 0 ∧ y = 0 := by
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals
        simp only [heightSlopeEquation, sheetEquation, mul_zero, add_zero, sub_zero] at hi hj
        constructor <;> nlinarith
    rcases hxy with ⟨rfl, rfl⟩
    rfl

/-- Bundled Section 4A package for affine MM10 catalogue admission of a
rank-safe linear flag germ `(F, outer, height)`. -/
structure AffineCatalogueAdmissionPackage (F : E ≃ₗ[ℝ] Rows) (outer height : E →ₗ[ℝ] ℝ) where
  /-- The constructed linear flag catalogue chart. -/
  modelChart : ModelChart F outer height
  /-- The reconstructed parameter in `heightSlopeFamily.Parameter`. -/
  parameter : heightSlopeFamily.Parameter
  /-- Compatibility of `parameter` with `modelChart`. -/
  parameter_eq : parameter = modelChartParameter modelChart
  /-- The corresponding two-parameter moduli package in the chamber. -/
  moduliPackage : TwoParameterModuliPackage parameter
  /-- All ten regular gap stills match the reference crossing orders and signs. -/
  stills_match : ∀ {s : ℝ}, s ≠ 0 → ∀ stage : Fin 5,
    (∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k →
      (crossingSource modelChart.m modelChart.r s
            (gapHeight modelChart.m modelChart.r s stage) i j <
          crossingSource modelChart.m modelChart.r s
            (gapHeight modelChart.m modelChart.r s stage) i k ↔
        crossingSource 2 1 s (gapHeight 2 1 s stage) i j <
          crossingSource 2 1 s (gapHeight 2 1 s stage) i k)) ∧
    (∀ (a : Fin 6) (u v : ℝ),
      positiveSign a = true ↔
        0 < planarDet
          (deriv (fun x => (heightSlopeSheet modelChart.m modelChart.r s (pair a).2
            (x, gapHeight modelChart.m modelChart.r s stage)).1.1) v)
          (deriv (fun x => (heightSlopeSheet modelChart.m modelChart.r s (pair a).1
            (x, gapHeight modelChart.m modelChart.r s stage)).1.1) u))

/-- Every rank-safe linear MM10 germ admits a complete
`AffineCatalogueAdmissionPackage`. -/
theorem AffineCatalogueAdmissionPackage.exists_of_ranked {F : E ≃ₗ[ℝ] Rows}
    {outer height : E →ₗ[ℝ] ℝ} (h : Ranked F outer height) :
    Nonempty (AffineCatalogueAdmissionPackage F outer height) := by
  obtain ⟨C⟩ := ExceptionalQuadruple.Tangent.nonempty_modelChart_of_rank h
  exact ⟨⟨C, modelChartParameter C, rfl,
    TwoParameterModuliPackage.ofParameter (modelChartParameter C),
    fun hs stage => modelChart_stills_match_reference C hs stage⟩⟩

end AffineAdmission

/-! #### Supported Hadamard Tangent Graph Deformations & Strict Triple Ordering -/

section GraphDeformationBridge

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- At deformation parameter `u = 0`, `supported χ f 0` equals the original
smooth graph `f` everywhere. -/
@[simp] theorem supported_zero (χ : E → ℝ) {f : E → F} (hf : ContDiff ℝ ∞ f) (z : E) :
    supported χ f 0 z = f z := by
  simp [supported, ExceptionalGraphDeformation.rescale_one hf]

/-- Rescaling leaves every affine map `z ↦ c + L z` identically invariant at
every scale `v : ℝ` (including `v = 0`). -/
theorem rescale_affine_eq (c : F) (L : E →L[ℝ] F) (v : ℝ) (z : E) :
    rescale (fun x => c + L x) v z = c + L z := by
  by_cases hv : v = 0
  · subst hv
    have hf : HasFDerivAt (fun x => c + L x) L 0 := by
      simpa only [zero_add] using (L.hasFDerivAt (x := (0 : E))).const_add c
    simp [ExceptionalGraphDeformation.rescale_zero, hf.fderiv]
  · have hcont : ContDiff ℝ 1 (fun x => c + L x) := contDiff_const.add L.contDiff
    have hs := ExceptionalGraphDeformation.smul_rescale_sub hcont v z
    simp only [map_zero, add_zero, add_sub_cancel_left, map_smul] at hs
    have hcancel := smul_right_injective F hv hs
    exact sub_left_injective (b := c) (by simpa [add_sub_cancel_left] using hcancel)

/-- Consequently, `supported χ` fixes every affine graph pointwise for every
cutoff `χ` and every deformation parameter `u`. -/
theorem supported_affine_eq (χ : E → ℝ) (c : F) (L : E →L[ℝ] F) (u : ℝ) (z : E) :
    supported χ (fun x => c + L x) u z = c + L z :=
  rescale_affine_eq c L (1 - u * χ z) z

/-- View the four collared reference strands at `(s, t, b)` as a 4-strand graph
value `Fin 4 → ℝ × ℝ` recording `(lateral, depth)`. -/
def collaredFourGraph (s : ℝ) (e : ℝ × ℝ) (i : Fin 4) : ℝ × ℝ :=
  (collaredGraph s e.1 e.2 i, (i.val : ℝ))

/-- `tripleDifference i` vanishes on `collaredFourGraph s (t, b)` iff the
collared triple condition holds, which on `|s| ≤ 1, |t| ≤ 2` matches the
untapered affine triple condition `Placed.graph`. -/
theorem tripleDifference_collaredFourGraph_iff {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 2)
    (i : Fin 4) (b : ℝ) :
    tripleDifference i (collaredFourGraph s (t, b)) = 0 ↔
      ∀ j : Fin 3, graph s t b (i.succAbove j) = graph s t b (i.succAbove 0) := by
  rw [ExceptionalGraphDeformation.tripleDifference_eq_zero]
  exact ExceptionalQuadruple.ReferenceWord.Placed.collared_triple_iff hs ht i b

/-- Extract the derivative `fderiv ℝ g 0 1` of an implicit event track `g` from
its linear tangent-graph characterization at scale `v = 0`. -/
private theorem fderiv_track_of_tangent_equiv {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : ℝ × E' → F'} (B : E' ≃L[ℝ] F')
    (hB : fderiv ℝ f 0 ∘L ContinuousLinearMap.inr ℝ ℝ E' = B.toContinuousLinearMap)
    {g : ℝ → E'}
    (he : ∀ᶠ z : ℝ × E' in 𝓝 0,
      fderiv ℝ f 0 z = 0 ↔ z.2 = fderiv ℝ g 0 z.1) :
    fderiv ℝ g 0 1 = B.symm (-fderiv ℝ f 0 (1, 0)) := by
  let w : E' := B.symm (-fderiv ℝ f 0 (1, 0))
  have hcont : Continuous (fun ε : ℝ => (ε, ε • w)) :=
    continuous_id.prodMk (continuous_id.smul continuous_const)
  have htend : Tendsto (fun ε : ℝ => (ε, ε • w)) (𝓝 0) (𝓝 (0 : ℝ × E')) := by
    have h0 : ((0 : ℝ), (0 : ℝ) • w) = (0 : ℝ × E') := by simp
    simpa only [h0] using hcont.continuousAt (x := (0 : ℝ)).tendsto
  have hev : ∀ᶠ ε : ℝ in 𝓝 0,
      fderiv ℝ f 0 (ε, ε • w) = 0 ↔ ε • w = fderiv ℝ g 0 ε :=
    htend.eventually he
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  have hε_pos : (0 : ℝ) < δ / 2 := half_pos hδ
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    linarith
  have htan : fderiv ℝ f 0 (δ / 2, (δ / 2) • w) = 0 :=
    (ExceptionalGraphDeformation.tangent_graph B hB (δ / 2) ((δ / 2) • w)).mpr rfl
  have heq : (δ / 2) • w = fderiv ℝ g 0 (δ / 2) := (hball hmem).mp htan
  have hlin : fderiv ℝ g 0 (δ / 2) = (δ / 2) • fderiv ℝ g 0 1 := by
    simpa only [smul_eq_mul, mul_one] using (fderiv ℝ g 0).map_smul (δ / 2) (1 : ℝ)
  rw [hlin] at heq
  exact (smul_right_injective E' hε_pos.ne' heq).symm

/-- Supported four-graph tangent deformation with uniform strict triple-height
ordering: given four smooth lifted strands with central coincidence, fixed-time
triple minor isomorphisms `B i`, and strictly ordered tangent triple-height
velocities `3 < 1 < 0 < 2`, a single compactly supported Hadamard cutoff `χ`
deforms all four graphs to their affine tangents while maintaining unique
labelled triple points `e i` in a common open box `W` whose heights occur in
exact order `3 < 1 < 0 < 2` for `s > 0` and reversed order `2 < 0 < 1 < 3` for
`s < 0`, uniformly across ALL `u ∈ [0, 1]`. -/
theorem exists_supported_four_graphs_ordered_heights
    {f : ℝ × (ℝ × ℝ) → Fin 4 → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ i : Fin 4, (f 0 i).1 = (f 0 0).1)
    (B : Fin 4 → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (hB : ∀ i, fderiv ℝ (tripleDifference i ∘ f) 0 ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) =
      (B i).toContinuousLinearMap)
    (hord :
      let v (i : Fin 4) := ((B i).symm (-fderiv ℝ (tripleDifference i ∘ f) 0 (1, 0))).1
      v 3 < v 1 ∧ v 1 < v 0 ∧ v 0 < v 2)
    {U : Set (ℝ × (ℝ × ℝ))} (hU : IsOpen U) (hU0 : 0 ∈ U) :
    ∃ (χ : ℝ × (ℝ × ℝ) → ℝ) (g : Fin 4 → ℝ → ℝ × ℝ) (W : Set (ℝ × ℝ)),
      ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ U ∧
      IsOpen W ∧ (0 : ℝ × ℝ) ∈ W ∧
      (∀ z ∉ tsupport χ, ∀ u, supported χ f u z = f z) ∧
      (∀ᶠ z in 𝓝 0, supported χ f 1 z = f 0 + fderiv ℝ f 0 z) ∧
      ∀ᶠ s : ℝ in 𝓝 0, ∀ u ∈ Icc (0 : ℝ) 1,
        (∀ i : Fin 4,
          rescale (g i) (1 - u) s ∈ W ∧
          (∀ j : Fin 3, (supported χ f u (s, rescale (g i) (1 - u) s) (i.succAbove j)).1 =
            (supported χ f u (s, rescale (g i) (1 - u) s) (i.succAbove 0)).1) ∧
          (∀ e ∈ W, (∀ j : Fin 3, (supported χ f u (s, e) (i.succAbove j)).1 =
            (supported χ f u (s, e) (i.succAbove 0)).1) → e = rescale (g i) (1 - u) s)) ∧
        (0 < s →
          (rescale (g 3) (1 - u) s).1 < (rescale (g 1) (1 - u) s).1 ∧
          (rescale (g 1) (1 - u) s).1 < (rescale (g 0) (1 - u) s).1 ∧
          (rescale (g 0) (1 - u) s).1 < (rescale (g 2) (1 - u) s).1) ∧
        (s < 0 →
          (rescale (g 2) (1 - u) s).1 < (rescale (g 0) (1 - u) s).1 ∧
          (rescale (g 0) (1 - u) s).1 < (rescale (g 1) (1 - u) s).1 ∧
          (rescale (g 1) (1 - u) s).1 < (rescale (g 3) (1 - u) s).1) := by
  have hzero (i : Fin 4) : tripleDifference i (f 0) = 0 :=
    (ExceptionalGraphDeformation.tripleDifference_eq_zero ..).mpr
      fun j => (h0 _).trans (h0 _).symm
  obtain ⟨χ, g, hc, hK, hKU, hg, hout, he, hend⟩ :=
    ExceptionalGraphDeformation.exists_supported_event_tracks hf tripleDifference hzero B hB hU hU0
  have hvel (i : Fin 4) :
      fderiv ℝ (g i) 0 1 = (B i).symm (-fderiv ℝ (tripleDifference i ∘ f) 0 (1, 0)) := by
    apply fderiv_track_of_tangent_equiv (B i) (hB i)
    filter_upwards [he, hend] with z hz hz1
    have h1 := hz 1 ⟨zero_le_one, le_rfl⟩ i
    rw [sub_self, ExceptionalGraphDeformation.rescale_zero, (hg i).2, zero_add] at h1
    rw [hz1, map_add, hzero i, zero_add] at h1
    have hcomp : fderiv ℝ (tripleDifference i ∘ f) 0 z =
        tripleDifference i (fderiv ℝ f 0 z) := by
      rw [fderiv_comp (0 : ℝ × (ℝ × ℝ)) (tripleDifference i).differentiableAt
        (hf.differentiable (by simp) _), (tripleDifference i).fderiv]
      rfl
    simpa only [hcomp] using h1
  let htCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hord31 := ExceptionalGraphDeformation.eventually_height_order (hg 3).1 (hg 1).1
    ((hg 3).2.trans (hg 1).2.symm) htCLM (by simpa [htCLM, hvel] using hord.1)
  have hord10 := ExceptionalGraphDeformation.eventually_height_order (hg 1).1 (hg 0).1
    ((hg 1).2.trans (hg 0).2.symm) htCLM (by simpa [htCLM, hvel] using hord.2.1)
  have hord02 := ExceptionalGraphDeformation.eventually_height_order (hg 0).1 (hg 2).1
    ((hg 0).2.trans (hg 2).2.symm) htCLM (by simpa [htCLM, hvel] using hord.2.2)
  obtain ⟨S, W, hS, hS0, hW, hW0, hSW⟩ := mem_nhds_prod_iff'.mp he
  refine ⟨χ, g, W, hc, hK, hKU, hW, hW0, hout, hend, ?_⟩
  filter_upwards [hS.mem_nhds hS0,
    ExceptionalGraphDeformation.eventually_tracks_mem (fun i => (hg i).1) (fun i => (hg i).2)
      ((hS.prod hW).mem_nhds (show (0 : ℝ × (ℝ × ℝ)) ∈ S ×ˢ W from ⟨hS0, hW0⟩)),
    hord31, hord10, hord02] with s hs hmem h31 h10 h02 u hu
  have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  refine ⟨fun i => ?_,
    fun hpos => ⟨(h31 (1 - u) hu').1 hpos, (h10 (1 - u) hu').1 hpos, (h02 (1 - u) hu').1 hpos⟩,
    fun hneg => ⟨(h02 (1 - u) hu').2 hneg, (h10 (1 - u) hu').2 hneg, (h31 (1 - u) hu').2 hneg⟩⟩
  have hw := (hmem (1 - u) hu' i).2
  have hiff (e : ℝ × ℝ) (hew : e ∈ W) :=
    (ExceptionalGraphDeformation.tripleDifference_eq_zero i (supported χ f u (s, e))).symm.trans
      (hSW (a := (s, e)) ⟨hs, hew⟩ u hu i)
  exact ⟨hw, (hiff _ hw).mpr rfl, fun e hew htr => (hiff e hew).mp htr⟩

/-- Bundled Section 4B package for a compactly supported four-strand Hadamard
tangent deformation on an open neighborhood `U ∋ 0`. -/
structure SupportedFourGraphPackage (f : ℝ × (ℝ × ℝ) → Fin 4 → ℝ × ℝ)
    (U : Set (ℝ × (ℝ × ℝ))) where
  /-- Compactly supported smooth cutoff function. -/
  cutoffFn : ℝ × (ℝ × ℝ) → ℝ
  /-- Open `(height, braid-coordinate)` box containing the origin. -/
  eventBox : Set (ℝ × ℝ)
  /-- Smoothness of `cutoffFn`. -/
  smooth_cutoff : ContDiff ℝ ∞ cutoffFn
  /-- Compactness of `tsupport cutoffFn`. -/
  compact_support : IsCompact (tsupport cutoffFn)
  /-- Support stays inside the prescribed open neighborhood `U`. -/
  support_subset : tsupport cutoffFn ⊆ U
  /-- `eventBox` is open and contains `0`. -/
  open_box : IsOpen eventBox
  /-- Origin lies in `eventBox`. -/
  zero_mem_box : (0 : ℝ × ℝ) ∈ eventBox
  /-- Every graph is stationary outside `tsupport cutoffFn`. -/
  stationary_exterior : ∀ z ∉ tsupport cutoffFn, ∀ u, supported cutoffFn f u z = f z
  /-- At `u = 1`, the deformed graphs match the affine tangent graphs near `0`. -/
  affine_endpoint : ∀ᶠ z in 𝓝 0, supported cutoffFn f 1 z = f 0 + fderiv ℝ f 0 z
  /-- Unique labelled triple occurrence in `eventBox` for small outer times. -/
  unique_triples : ∀ᶠ s : ℝ in 𝓝 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
    ∃! e, e ∈ eventBox ∧
      ∀ j : Fin 3, (supported cutoffFn f u (s, e) (i.succAbove j)).1 =
        (supported cutoffFn f u (s, e) (i.succAbove 0)).1

/-- Canonical existence of `SupportedFourGraphPackage` under the fixed-time
triple-minor hypothesis. -/
theorem SupportedFourGraphPackage.exists_of_minors
    {f : ℝ × (ℝ × ℝ) → Fin 4 → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ i : Fin 4, (f 0 i).1 = (f 0 0).1)
    (B : Fin 4 → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (hB : ∀ i, fderiv ℝ (tripleDifference i ∘ f) 0 ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) =
      (B i).toContinuousLinearMap) {U : Set (ℝ × (ℝ × ℝ))} (hU : IsOpen U) (hU0 : 0 ∈ U) :
    Nonempty (SupportedFourGraphPackage f U) := by
  obtain ⟨χ, hc, hK, hKU, hout, hend, W, hW, hW0, huniq⟩ :=
    ExceptionalGraphDeformation.exists_supported_four_graphs hf h0 B hB hU hU0
  exact ⟨⟨χ, W, hc, hK, hKU, hW, hW0, hout, hend, huniq⟩⟩

end GraphDeformationBridge

/-! #### Independent Arbitrary Depth Levels, Fiberwise Flattenings & Tube Shears -/

section DepthLevelsBridge

/-- Zero-displacement independent-depth tube shear is the identity. -/
theorem tubes_shear_self {level : Fin 4 → ℝ} (T : Tubes level) (s b d y : ℝ) :
    T.shear s s b d y = y := by
  unfold Tubes.shear
  ring

/-- Additive group law for independent-depth tube shears. -/
theorem tubes_shear_comp {level : Fin 4 → ℝ} (T : Tubes level) (s s' s'' b d y : ℝ) :
    T.shear s' s'' b d (T.shear s s' b d y) = T.shear s s'' b d y := by
  unfold Tubes.shear
  ring

/-- For every `(s, s', b, d)`, `T.shear s s' b d` is bijective with inverse
`T.shear s' s b d`. -/
theorem tubes_shear_bijective {level : Fin 4 → ℝ} (T : Tubes level) (s s' b d : ℝ) :
    Bijective (T.shear s s' b d) :=
  ⟨LeftInverse.injective (T.shear_inverse s s' b d),
    RightInverse.surjective (T.shear_inverse s' s b d)⟩

/-- The standard integer depth levels `i ↦ (i.val : ℝ)` are injective. -/
theorem standardLevel_injective : Injective (fun i : Fin 4 => (i.val : ℝ)) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective h)

/-- At the standard integer depth levels `i ↦ (i.val : ℝ)`, `Depth.normal`
specializes identically to `ReferenceWord.Placed.normal`. -/
theorem depth_normal_standard_eq_collar (s t b : ℝ) (i : Fin 4) (y d : ℝ) :
    ExceptionalQuadruple.Depth.normal (fun j : Fin 4 => (j.val : ℝ)) s t b i y d =
      ExceptionalQuadruple.ReferenceWord.Placed.normal s t b i y d :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Every flattening stage `u ∈ [0, 1]` strictly preserves over/under depth
order along every fiber `z : E`. -/
theorem flattening_preserves_depth_order {D : E → Fin 4 → ℝ} {U : Set E}
    (T : Flattening D U) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (z : E) {d₁ d₂ : ℝ} (hd : d₁ < d₂) :
    T.move u z d₁ < T.move u z d₂ :=
  let ⟨_, _, hmono⟩ := T.fiber u hu z
  hmono hd

/-- At `u = 1`, a `Flattening D U` produces a global smooth diffeomorphism
`Φ : E × ℝ ≃ₘ^∞ E × ℝ` that fixes the projected base `E`, preserves fiber depth
order strictly, fixes the exterior of `T.baseSupport ×ˢ T.depthSupport`
pointwise, and flattens all four smooth depth graphs `(z, D z i)` to constant
levels `(z, D 0 i)` on a neighborhood of `0`. -/
theorem flattening_final_ambient_diffeomorph {D : E → Fin 4 → ℝ} {U : Set E}
    (T : Flattening D U) (hD : Continuous D) :
    ∃ Φ : (E × ℝ) ≃ₘ^∞⟮𝓘(ℝ, E × ℝ), 𝓘(ℝ, E × ℝ)⟯ (E × ℝ),
      (∀ p, (Φ p).1 = p.1) ∧
      (∀ z d₁ d₂, d₁ < d₂ → (Φ (z, d₁)).2 < (Φ (z, d₂)).2) ∧
      (∀ z d, z ∉ T.baseSupport ∨ d ∉ T.depthSupport → Φ (z, d) = (z, d)) ∧
      (∀ᶠ z in 𝓝 0, ∀ i : Fin 4, Φ (z, D z i) = (z, D 0 i)) := by
  obtain ⟨Φ, hΦ⟩ := T.exists_ambient (u := 1) ⟨zero_le_one, le_rfl⟩
  refine ⟨Φ, fun p => by simp [hΦ], fun z d₁ d₂ hd => ?_, fun z d hx => ?_, ?_⟩
  · simpa only [hΦ] using flattening_preserves_depth_order T ⟨zero_le_one, le_rfl⟩ z hd
  · simp [hΦ, T.fixed 1 z d hx]
  · filter_upwards [T.graph hD] with z hz i
    simp [hΦ, hz i]

/-- Bundled Section 4C package simultaneously supplying (1) a compactly
supported fiberwise-increasing depth flattening of smooth depth graphs `D` to
their distinct central levels `D 0`, (2) the global smooth ambient flattening
diffeomorphism `Φ` at `u = 1`, and (3) smooth depth selector `Tubes (D 0)` with
exterior-fixed collar shear preserving both ordered normal coordinates
`Depth.normal (D 0)` near all four arbitrary levels. -/
structure IndependentDepthLevelPackage (D : E → Fin 4 → ℝ) (U : Set E) where
  /-- Compactly supported fiberwise-increasing depth flattening. -/
  flattening : Flattening D U
  /-- Global smooth ambient diffeomorphism realizing stage `u = 1`. -/
  ambientDiffeo : (E × ℝ) ≃ₘ^∞⟮𝓘(ℝ, E × ℝ), 𝓘(ℝ, E × ℝ)⟯ (E × ℝ)
  /-- Smooth compactly supported depth selectors at the four central levels `D 0`. -/
  tubes : Tubes (D 0)
  /-- `ambientDiffeo` fixes every projected base coordinate. -/
  fixes_base : ∀ p, (ambientDiffeo p).1 = p.1
  /-- `ambientDiffeo` strictly preserves fiberwise depth order. -/
  preserves_order : ∀ z d₁ d₂, d₁ < d₂ → (ambientDiffeo (z, d₁)).2 < (ambientDiffeo (z, d₂)).2
  /-- `ambientDiffeo` fixes the exterior of the compact support pointwise. -/
  fixes_exterior : ∀ z d, z ∉ flattening.baseSupport ∨ d ∉ flattening.depthSupport →
    ambientDiffeo (z, d) = (z, d)
  /-- `ambientDiffeo` flattens all four depth graphs near the origin. -/
  flattens_graphs : ∀ᶠ z in 𝓝 0, ∀ i : Fin 4, ambientDiffeo (z, D z i) = (z, D 0 i)
  /-- The tube collar shear is jointly smooth and fixes `17 ≤ |b|` pointwise. -/
  smooth_tube_shear : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
    tubes.shear z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
  /-- The tube collar shear fixes both padded braid ends pointwise. -/
  tube_shear_end : ∀ s s' d y {b : ℝ}, 17 ≤ |b| → tubes.shear s s' b d y = y
  /-- The tube collar shear preserves both ordered normal coordinates near each
  of the four arbitrary central levels `D 0 i`. -/
  tube_normal_shear : ∀ i : Fin 4, ∀ᶠ d in 𝓝 (D 0 i), ∀ s s' t b y : ℝ,
    ExceptionalQuadruple.Depth.normal (D 0) s' t b i (tubes.shear s s' b d y) d =
      ExceptionalQuadruple.Depth.normal (D 0) s t b i y d

/-- Simultaneous existence of `IndependentDepthLevelPackage` for ANY smooth
4-sheet depth graph `D : E → Fin 4 → ℝ` with distinct central depths and ANY
open base neighborhood `U ∋ 0`. -/
theorem IndependentDepthLevelPackage.exists_of_distinct_depths
    (D : E → Fin 4 → ℝ) (hD : ContDiff ℝ ∞ D) (hi : Injective (D 0))
    {U : Set E} (hU : IsOpen U) (h0 : 0 ∈ U) :
    Nonempty (IndependentDepthLevelPackage D U) := by
  obtain ⟨fl⟩ := ExceptionalQuadruple.Depth.exists_flattening D hD hi hU h0
  obtain ⟨Φ, hbase, hord, hext, hflat⟩ := flattening_final_ambient_diffeomorph fl hD.continuous
  obtain ⟨T⟩ := ExceptionalQuadruple.Depth.exists_tubes (D 0) hi
  exact ⟨⟨fl, Φ, T, hbase, hord, hext, hflat, T.smooth_shear,
    fun s s' d y {_} hb => T.shear_end s s' d y hb, T.normal_shear⟩⟩

end DepthLevelsBridge

end TangentDeformationDepth

/-! ### Section 5: Master Exceptional Quadruple-Model Unifying Assembly -/

section MasterAssembly

open ExceptionalQuadruple (Plane Ambient sheet sheetEquation tripleHeight heightSlopeSheet
  heightSlopeTriple heightSlopeFamily gapHeight curvedSheet curvedPath quadraticSheet
  BoundaryRescalingChamber quadraticChamberPath)
open ExceptionalQuadruple.ReferenceWord (pair positiveSign)
open ExceptionalQuadruple.ReferenceWord.Placed (graph collaredGraph normal)
open ExceptionalQuadruple.Tangent (Rows Space ModelChart Ranked)
open ExceptionalGraphDeformation (supported tripleDifference)
open ExceptionalQuadruple.Depth (Tubes Flattening)

/-- Complete Carter–Saito MM10 Reference Atlas unifying all fifteen
`ExoticS4.Lib.Movie.Exceptional*` leaves for arbitrary coefficient ring `R`,
pigments `P`, color type `k`, and framing corrections `ref : Fin 4 → ℤ`. -/
structure ExceptionalQuadrupleReferenceAtlas (R : Type) [CommRing R] (P : Gl2.Pigments R)
    (k : Type) (ref : Fin 4 → ℤ) where
  /-- Section 1: Complete 16-kind exceptional model catalogue (MM1–MM15 + distant
  exchange), affine MM10 geometry, MM5/MM6 triple models, and MM7/MM8 branch
  models. -/
  catalogue : ExceptionalModelCataloguePackage
  /-- Section 2: Contractible 2-parameter MM10 moduli chamber, regular gap
  stills, signed reference crossing words, certified R3 edits, placed framed
  diagrams, and blackboard transport. -/
  stillsAndWords : QuadrupleStillsWordsPlacedPackage R P k ref
  /-- Section 3: Stationary braid-end collars, triple-free height collars,
  ambient collar shears, second-order curvature obstruction, and quadratic
  boundary-rescaling chamber resolution. -/
  collarAndBoundary : CollarCurvatureBoundaryPackage
  /-- Section 4 (reference slice): Affine catalogue admission of the canonical
  reference `(2, 1)`. -/
  referenceAdmission : AffineCatalogueAdmissionPackage
    (ExceptionalQuadruple.Tangent.reference 2 1)
    ExceptionalQuadruple.Tangent.outerRef
    ExceptionalQuadruple.Tangent.heightRef
  /-- Section 4 (standard depths): Smooth compactly supported depth selectors
  at the standard integer depths `0, 1, 2, 3`. -/
  standardDepthTubes : Tubes (fun i : Fin 4 => (i.val : ℝ))

/-- Canonical existence of `ExceptionalQuadrupleReferenceAtlas` for any coefficient ring `R`,
pigments `P`, color type `k`, and framing corrections `ref`. -/
theorem ExceptionalQuadrupleReferenceAtlas.exists_canonical (R : Type) [CommRing R]
    (P : Gl2.Pigments R) (k : Type) (ref : Fin 4 → ℤ) :
    Nonempty (ExceptionalQuadrupleReferenceAtlas R P k ref) := by
  obtain ⟨adm⟩ := AffineCatalogueAdmissionPackage.exists_of_ranked
    (reference_ranked (m := 2) (r := 1) (by norm_num) zero_lt_one)
  obtain ⟨tubes⟩ := ExceptionalQuadruple.Depth.exists_tubes
    (fun i : Fin 4 => (i.val : ℝ)) standardLevel_injective
  exact ⟨⟨canonicalModelCataloguePackage,
    canonicalStillsWordsPlacedPackage R P k ref,
    canonicalCollarCurvatureBoundaryPackage,
    adm, tubes⟩⟩

/-- Germ-to-reference normalization structure combining affine tangent admission
(`ExceptionalQuadrupleTangent`), compactly supported four-graph Hadamard deformation
(`ExceptionalGraphDeformation`), arbitrary-level ambient depth flattening & tube shear
(`ExceptionalQuadrupleDepth`), chamber-wide still & placed-diagram invariance
(`ExceptionalQuadrupleFamily`, `Stills`, `Word`, `PlacedStills`), and connected family boundary
comparisons (`ExceptionalModelFamily`). -/
structure ExceptionalQuadrupleGermPipeline
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {Presentation : Type*}
    (F : E₁ ≃ₗ[ℝ] Rows) (outer height : E₁ →ₗ[ℝ] ℝ)
    (gFour : ℝ × (ℝ × ℝ) → Fin 4 → ℝ × ℝ) (U₁ : Set (ℝ × (ℝ × ℝ)))
    (D : E₂ → Fin 4 → ℝ) (U₂ : Set E₂)
    (chamber : ExceptionalModel.Charts → Prop)
    (recut : Presentation → Presentation → Prop)
    (reads : ExceptionalModel.Charts → Presentation × Presentation → Prop)
    (R : Type) [CommRing R] (P : Gl2.Pigments R) (k : Type) (ref : Fin 4 → ℤ) where
  /-- Affine catalogue admission recovering `(m, r)` and a linear flag chart. -/
  admission : AffineCatalogueAdmissionPackage F outer height
  /-- Supported four-strand tangent graph deformation with unique triples. -/
  graphDeformation : SupportedFourGraphPackage gFour U₁
  /-- Fiberwise-increasing ambient depth flattening and arbitrary-level tube shear. -/
  depthNormalization : IndependentDepthLevelPackage D U₂
  /-- Complete reference MM10 atlas (all 10 placed framed stills, collars, words). -/
  referenceAtlas : ExceptionalQuadrupleReferenceAtlas R P k ref
  /-- Given any `BoundaryReading` on `heightSlopeFamily` and any `ChamberPath`
  + `ChamberReading` reaching the reconstructed parameter `admission.parameter`,
  both actual boundary movies compare to `heightSlopeFamily.reference` under
  `SameSides recut`. -/
  compare_to_reference :
    ∀ (B : ExceptionalModel.BoundaryReading heightSlopeFamily recut reads)
      (path : ExceptionalModel.ChamberPath chamber
        (heightSlopeFamily.charts admission.parameter))
      (actual : Presentation × Presentation),
      ExceptionalModel.ChamberReading path recut reads actual (B.sides admission.parameter) →
      reads (path.charts 0) actual ∧
      reads (heightSlopeFamily.charts admission.parameter) (B.sides admission.parameter) ∧
      ExceptionalModel.SameSides recut actual (B.sides heightSlopeFamily.reference)

/-- Master existence theorem for `ExceptionalQuadrupleGermPipeline`: every
rank-safe linear MM10 germ, smooth 4-strand lifted graph germ with fixed-time
triple minor isomorphisms, and smooth 4-sheet depth graph with distinct central
levels simultaneously assemble into a complete germ-to-reference normalization
pipeline. -/
theorem ExceptionalQuadrupleGermPipeline.exists_of_hypotheses
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {Presentation : Type*}
    {F : E₁ ≃ₗ[ℝ] Rows} {outer height : E₁ →ₗ[ℝ] ℝ}
    (hRank : Ranked F outer height)
    {gFour : ℝ × (ℝ × ℝ) → Fin 4 → ℝ × ℝ} (hgFour : ContDiff ℝ ∞ gFour)
    (hg0 : ∀ i : Fin 4, (gFour 0 i).1 = (gFour 0 0).1)
    (B : Fin 4 → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (hB : ∀ i, fderiv ℝ (tripleDifference i ∘ gFour) 0 ∘L
        ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) = (B i).toContinuousLinearMap)
    {U₁ : Set (ℝ × (ℝ × ℝ))} (hU₁ : IsOpen U₁) (hU₁0 : 0 ∈ U₁)
    {D : E₂ → Fin 4 → ℝ} (hD : ContDiff ℝ ∞ D) (hDinj : Injective (D 0))
    {U₂ : Set E₂} (hU₂ : IsOpen U₂) (hU₂0 : 0 ∈ U₂)
    (chamber : ExceptionalModel.Charts → Prop)
    (recut : Presentation → Presentation → Prop)
    (reads : ExceptionalModel.Charts → Presentation × Presentation → Prop)
    (R : Type) [CommRing R] (P : Gl2.Pigments R) (k : Type) (ref : Fin 4 → ℤ) :
    Nonempty (ExceptionalQuadrupleGermPipeline F outer height gFour U₁ D U₂
      chamber recut reads R P k ref) := by
  obtain ⟨adm⟩ := AffineCatalogueAdmissionPackage.exists_of_ranked hRank
  obtain ⟨gdef⟩ := SupportedFourGraphPackage.exists_of_minors hgFour hg0 B hB hU₁ hU₁0
  obtain ⟨dnorm⟩ := IndependentDepthLevelPackage.exists_of_distinct_depths D hD hDinj hU₂ hU₂0
  obtain ⟨atlas⟩ := ExceptionalQuadrupleReferenceAtlas.exists_canonical R P k ref
  exact ⟨⟨adm, gdef, dnorm, atlas, fun BR path actual CR =>
    ExceptionalModel.exceptional_germ_has_model BR adm.parameter path actual CR⟩⟩

/-- **Combined Exceptional Quadruple-Model Assembly Theorem**:
Combines fifteen `ExoticS4.Lib.Movie.Exceptional*` modules into one theorem:
1. Full 16-kind smooth Carter–Saito catalogue (`ExceptionalModel`), MM5/MM6
   triple models (`ExceptionalTriple`), MM7/MM8 branch models
   (`ExceptionalBranchMovies`), and contractibility of both the 1-parameter
   (`Family.quadruple`) and 2-parameter (`heightSlopeFamily`) MM10 chambers;
2. Finite-catalogue obstruction outside every finite planar tangent list
   (`ExceptionalQuadruple`) together with simultaneous `(m, r)` flag rigidity
   (`ExceptionalQuadrupleFamily`);
3. Chamber-wide regular still crossing-order and crossing-sign invariance
   (`ExceptionalQuadrupleStills`), certified R3 word edit reversal
   `[3, 1, 0, 2]` vs `[2, 0, 1, 3]` (`ExceptionalQuadrupleWord`), and placed
   framed diagrams with 6 crossings, zero self-writhe, geometric sign match,
   and blackboard transport (`ExceptionalQuadruplePlacedStills`);
4. Stationary braid-end collars (`|b| ≥ 17`), triple-free movie-height collars
   (`1 < |t| ≤ 2`), smooth normal-preserving ambient collar shears
   (`ExceptionalQuadrupleCollar`), and the second-order curvature obstruction
   vs. boundary-rescaling chamber resolution dichotomy
   (`ExceptionalQuadrupleCurvature`, `ExceptionalQuadrupleBoundary`);
5. Canonical reference rank safety and catalogue admission
   (`ExceptionalQuadrupleTangent`), affine invariance of Hadamard graph
   rescaling (`ExceptionalGraphDeformation`), and arbitrary-level depth tube
   existence matching the standard collar normal coordinates
   (`ExceptionalQuadrupleDepth`). -/
theorem master_exceptional_quadruple_model_assembly
    (R : Type) [CommRing R] (P : Gl2.Pigments R) (k : Type) (ref : Fin 4 → ℤ) :
    Nonempty (ExceptionalQuadrupleReferenceAtlas R P k ref) ∧
    (∀ (k₀ : ExceptionalKind) (p : ExceptionalModel.Parameters k₀),
      (ExceptionalModel.charts k₀ p).IsSmooth) ∧
    (∀ {ι : Type*} [Finite ι] (target : ι → Fin 4 → Plane),
      ∃ m > 1, ∀ i (π : Equiv.Perm (Fin 4)),
        m ∉ ExceptionalQuadruple.orderedParameters (target i ∘ π)) ∧
    (∀ (p : heightSlopeFamily.Parameter) {s : ℝ}, s ≠ 0 → ∀ stage : Fin 5,
      (∀ {i j k' : Fin 4}, i ≠ j → i ≠ k' → j ≠ k' →
        (ExceptionalQuadruple.crossingSource p.val.1 p.val.2 s
              (gapHeight p.val.1 p.val.2 s stage) i j <
            ExceptionalQuadruple.crossingSource p.val.1 p.val.2 s
              (gapHeight p.val.1 p.val.2 s stage) i k' ↔
          ExceptionalQuadruple.crossingSource 2 1 s (gapHeight 2 1 s stage) i j <
            ExceptionalQuadruple.crossingSource 2 1 s (gapHeight 2 1 s stage) i k')) ∧
      (∀ (a : Fin 6) (u v : ℝ),
        positiveSign a = true ↔
          0 < ExceptionalQuadruple.planarDet
            (deriv (fun x => (heightSlopeSheet p.val.1 p.val.2 s (pair a).2
              (x, gapHeight p.val.1 p.val.2 s stage)).1.1) v)
            (deriv (fun x => (heightSlopeSheet p.val.1 p.val.2 s (pair a).1
              (x, gapHeight p.val.1 p.val.2 s stage)).1.1) u))) ∧
    (r3EventLabels [none, some 2, some 0, none, some 1, some 3, none, none] =
      (r3EventLabels [none, some 3, some 1, none, some 0, some 2]).reverse) ∧
    (∀ (p : heightSlopeFamily.Parameter) (π : Equiv.Perm (Fin 4))
      {T : Plane → ℝ} {τ : ℝ → ℝ},
      ContDiffAt ℝ 2 T 0 → ContDiffAt ℝ 2 τ 0 →
      fderiv ℝ T 0 (0, 1) ≠ 0 → deriv τ 0 ≠ 0 →
      ¬ ∀ i : Fin 4, (T ∘ curvedPath (tripleHeight 2 1 i)) =ᶠ[𝓝 0]
        fun u => heightSlopeTriple p.val.1 p.val.2
          (τ (curvedPath (tripleHeight 2 1 i) u).1) (π i)) ∧
    (quadraticChamberPath.charts 0 = ExceptionalModel.Charts.ofPlanar curvedSheet ∧
      quadraticChamberPath.charts 1 = heightSlopeFamily.charts heightSlopeFamily.reference) ∧
    (∀ {m r : ℝ}, 1 < m → 0 < r →
      Ranked (ExceptionalQuadruple.Tangent.reference m r)
        ExceptionalQuadruple.Tangent.outerRef
        ExceptionalQuadruple.Tangent.heightRef) ∧
    (∀ (s t b : ℝ) (i : Fin 4) (y d : ℝ),
      ExceptionalQuadruple.Depth.normal (fun j : Fin 4 => (j.val : ℝ)) s t b i y d =
        normal s t b i y d) :=
  ⟨ExceptionalQuadrupleReferenceAtlas.exists_canonical R P k ref,
    ExceptionalModel.smooth_charts,
    fun target => ExceptionalQuadruple.exists_parameter_outside_catalogue target,
    fun p {_} hs stage => chamber_still_order_and_sign_invariance p hs stage,
    by decide,
    fun p π {_ _} hT hτ hvert htime =>
      curved_not_flag_equivalent_to_heightSlopeFamily p π hT hτ hvert htime,
    quadraticChamberPath_endpoints,
    fun hm hr => reference_ranked hm hr,
    depth_normal_standard_eq_collar⟩

end MasterAssembly

end ExoticS4.Movie.ExceptionalQuadrupleModelAssembly
