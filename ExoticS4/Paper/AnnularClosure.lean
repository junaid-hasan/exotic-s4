module

public import ExoticS4.Paper.AnnularComparisonAssembly
public import ExoticS4.Lib.Gluing.SignedDiskReduction
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Meridional closure and the annular existence theorem

Constructing the common marked geometry supplies the remaining C9
existence step (X 1752–1765, 4202–4222, 4294–4302).
-/

@[expose] public noncomputable section

namespace ExoticS4

/-- The coefficient-field qualification of X 3859–3861, in the characteristic-zero
case. One signed disk marking admits an integral comparison for every marked ball
over the same ring of F 1547–1575. -/
def AdmitsSignedDiskComparison (k : Type) [Field k] : Prop :=
  ∃ (G : DerivedGluingTheory k) (b : ℤ), Even b ∧ b ≠ 0 ∧
    ∃ (_algebra : Algebra (Localization.Away b) k)
      (I : IntegralSignedBallOps (Localization.Away b)),
      (∀ ℓ B, I.ordinary ℓ B = I.signed ℓ B) ∧
        Nonempty (I.Fiber G.marking.evaluator G.lasagna G.marking.label)

/-- **Construct node C9** (X 3859–3862, Theorem 7.1): over an algebraically closed
characteristic-zero field admitting the signed disk comparison, choose the geometric
gluing theory and its annular comparison together (F 237–266). -/
theorem exists_annularComparison (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (_signed : AdmitsSignedDiskComparison k) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) := by
  suffices h : Nonempty (AnnularComparisonPlacement.{0, 1} k) by
    exact h.some.exists_comparison_of_placement
  -- The remaining constructions are AnnularCoreGeometry, GeometricLabelCut,
  -- SignedCutPlacement / SignedCutOperations / MarkedExcision, PlacedHeartData,
  -- HeartReconstruction, DefectRealization / DefectProjection, and RadialBoundary.
  -- Character-lift vanishing now follows from the grading comparisons intrinsic
  -- to DefectRealization and the signed empty-disk excision (X 4923–4929).
  sorry

/-- The standalone annular existence assertion follows by forgetting the disk cut of
the same construction (X, Sections 4 and 7). -/
theorem exists_annularTheory (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (signed : AdmitsSignedDiskComparison k) :
    Nonempty (AnnularTheory k) :=
  let ⟨_, A, _⟩ := exists_annularComparison k signed
  ⟨A⟩

end ExoticS4
