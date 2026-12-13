module

public import ExoticS4.Lib.Annular.DerivedModules
public import ExoticS4.Lib.Annular.BigradedShift
public import ExoticS4.Lib.Annular.RationalShifts
public import ExoticS4.Lib.Annular.RationalTensor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict

/-!
# The defect of winding-zero realization

In X l.3890–3896 and 4316–4353 the defect is the value of a right adjoint
on the annular unit. The paper identifies its bounded-below part using
rational cochains. This file specifies that value by the restricted
Yoneda comparison on the actual bounded derived category of graded
finite-dimensional rational representations. Its cohomological shift and
rotation comparisons are required at construction and consumed by the
character-lift calculation of X 4923–4929.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Pretriangulated
open scoped TensorProduct

namespace ExoticS4.Annular

variable {k : Type} [Field k]

/-- Graded winding-zero realization and its right-adjoint value on the empty
core, specified on bounded finite tests (X l.3890–3896, 4325–4353). -/
structure DefectRealization (C : DGCat k) (one : C.Obj) where
  /-- Rational coordinates for the grading-torus extension. -/
  coordinates : GradedArcCoordinates k
  /-- Winding-zero realization on bounded finite rational tests. -/
  L : coordinates.Compact ⥤ C.DerivedRightModules
  /-- Realization preserves cohomological shift (X 4325–4329). -/
  shiftOne : coordinates.shiftCompact 1 ⋙ L ≅ L ⋙ C.derivedBidegShift 1 0
  /-- Rotation weight one realizes as `[2]⟨-2⟩` (X 3868–3871, 4325–4329). -/
  twistOne : coordinates.twistCompact 1 ⋙ L ≅ L ⋙ C.derivedBidegShift 2 (-2)
  /-- Realizations of bounded objects come from the annular dg category. -/
  realization : ∀ X : coordinates.Compact, Σ a : C.Obj, L.obj X ≅ C.derivedRepresentable a
  /-- The source of the adjoint unit is the actual trivial rational representation. -/
  unit_compact : coordinates.boundedFinite coordinates.unit := coordinates.unit_boundedFinite
  /-- Realization sends the trivial representation to the empty core. -/
  unitIso : L.obj ⟨coordinates.unit, unit_compact⟩ ≅ C.derivedRepresentable one
  /-- The bounded-below rational object representing maps to the empty core. -/
  defect : DerivedCategory coordinates.Rep
  /-- The bounded-below rational model of the right-adjoint value (X l.4346–4353). -/
  defect_boundedBelow : ∃ lo : ℤ, defect.IsGE lo
  /-- The adjunction on the unit, natural in every bounded finite test. -/
  adjunctionOnUnit : L.op ⋙ yoneda.obj (C.derivedRepresentable one) ≅
    (ObjectProperty.ι coordinates.boundedFinite).op ⋙ yoneda.obj defect

/-- The projection formula on bounded finite objects (X l.3890–3896, 4330–4332).
The tensor functor is required to be the descent of tensoring with a complex
representing the same defect. The two-variable comparison expresses the
adjunction on objects in the image of realization. -/
structure DefectProjection {C : DGCat k} {one : C.Obj} (D : DefectRealization C one) where
  [coproducts : Limits.HasCoproducts.{0} D.coordinates.Rep]
  /-- A rational cochain model for the defect. -/
  model : CochainComplex D.coordinates.Rep ℤ
  /-- Identification of the model with the adjunction defect. -/
  modelIso : DerivedCategory.Q.obj model ≅ D.defect
  /-- The functor of derived tensor with the defect on the left. -/
  tensorWithDefect : DerivedCategory D.coordinates.Rep ⥤ DerivedCategory D.coordinates.Rep
  /-- This functor descends the total tensor of rational cochain complexes. -/
  tensorModel : DerivedCategory.Q ⋙ tensorWithDefect ≅
    ((rationalTensor k D.coordinates.coordinate).map₂CochainComplex.obj model) ⋙ DerivedCategory.Q
  /-- The Hom comparison, natural in the two bounded finite arguments. -/
  compare : (D.L.op.prod D.L) ⋙ Functor.hom C.DerivedRightModules ≅
    ((ObjectProperty.ι D.coordinates.boundedFinite).op.prod
      (ObjectProperty.ι D.coordinates.boundedFinite ⋙ tensorWithDefect)) ⋙
        Functor.hom (DerivedCategory D.coordinates.Rep)
  /-- Tensoring the defect with the trivial representation recovers the defect. -/
  tensorUnitIso : tensorWithDefect.obj D.coordinates.unit ≅ D.defect
  compareUnit : ∀ (X : D.coordinates.Compact)
    (f : D.L.obj X ⟶ D.L.obj ⟨D.coordinates.unit, D.unit_compact⟩),
    compare.hom.app (Opposite.op X, ⟨D.coordinates.unit, D.unit_compact⟩) f ≫
        tensorUnitIso.hom =
      D.adjunctionOnUnit.hom.app (Opposite.op X) (f ≫ D.unitIso.hom)

namespace DefectRealization

variable {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)

/-- The unit map into `D` is adjoint to the annular unit comparison (X l.4923–4924). -/
def defectUnit : D.coordinates.unit ⟶ D.defect :=
  D.adjunctionOnUnit.hom.app (Opposite.op ⟨D.coordinates.unit, D.unit_compact⟩) D.unitIso.hom

/-- The cofiber of the adjunction unit begins in perverse degree two (X l.3896). -/
def CofiberBound : Prop :=
  ∃ (Dplus : DerivedCategory D.coordinates.Rep) (j : D.defect ⟶ Dplus)
    (boundary : Dplus ⟶ D.coordinates.unit⟦(1 : ℤ)⟧),
    Triangle.mk D.defectUnit j boundary ∈ distTriang (DerivedCategory D.coordinates.Rep) ∧
      Dplus.IsGE 2

/-- The rational `J`-invariants in perverse degree two vanish (X l.3896, 4923–4926). -/
def InvariantsVanish : Prop :=
  let H₂ := (DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect
  let M := D.coordinates.forgetGrading.obj H₂
  ∀ v : M, v ∈ (Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k) M).toSubmodule → v = 0

end DefectRealization

end ExoticS4.Annular
