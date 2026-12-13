module

public import ExoticS4.Lib.Annular.GradedArc
public import ExoticS4.Lib.Annular.RationalTensor
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic

/-!
# Rational coordinates and rotation characters

The grading-torus extension of the arc group, its rational representations,
and the bounded finite-cohomology subcategory of X 3868–3888, 4342–4353.
These definitions precede the realization functor and its defect.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv DerivedCategory
open scoped TensorProduct

namespace ExoticS4.Annular

/-- Coordinate Hopf algebra for the extension by loop rotation (X l.3868–3888).
The presentation is required on all commutative algebras. -/
structure GradedArcCoordinates (k : Type) [Field k] where
  /-- The coordinate Hopf algebra of the semidirect product. -/
  coordinate : CommHopfAlgCat.{0} k
  /-- Its represented points with their multiplication over every value algebra. -/
  points : HopfAlgebra.pointsFunctor (R := k) (H := coordinate) ≅ gradedArcPoints k

variable {k : Type} [Field k]

/-- The arc Hopf algebra represents arcs, naturally in the value algebra. -/
def arcPointsIso (k : Type) [Field k] :
    HopfAlgebra.pointsFunctor (R := k) (H := ArcGroup.PGL2Arc k) ≅
      HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) := by
  let e (A : CommAlgCat.{0} k) :
      (HopfAlgebra.pointsFunctor (R := k) (H := ArcGroup.PGL2Arc k)).obj A ≅
        (HopfAlgebra.positiveLoopGroup k
          (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).obj A :=
    (HopfAlgebra.positiveLoopPointsMulEquiv k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) A).toGrpIso
  refine NatIso.ofComponents e fun {A B} f => GrpCat.ext fun x => ?_
  change HopfAlgebra.positiveLoopPointsMulEquiv k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) B (AlgHom.mapValue f.hom x) =
    AlgHom.mapValue (PowerSeries.mapAlgHom f.hom) (HopfAlgebra.positiveLoopPointsMulEquiv k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) A x)
  exact HopfAlgebra.positiveLoopPointsMulEquiv_naturality f.hom x

/-- The coordinate restriction to the normal subgroup of arcs. -/
def GradedArcCoordinates.restrict (B : GradedArcCoordinates k) :
    B.coordinate ⟶ CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) :=
  TauCeti.CommHopfAlgCat.homOfPointsMap ((arcPointsIso k).hom ≫
    gradedArcInclusion k ≫ B.points.inv)

/-- Rational representations including the grading torus. -/
abbrev GradedArcCoordinates.Rep (B : GradedArcCoordinates k) :=
  ComoduleCat.{0, 0, 0} k B.coordinate

/-- Use the standard localization of rational cochain complexes. -/
scoped instance instDerivedRationalComodules (k H : Type) [Field k] [Ring H] [Bialgebra k H] :
    HasDerivedCategory.{1} (ComoduleCat.{0, 0, 0} k H) := HasDerivedCategory.standard _

/-- Forget the grading torus and retain the rational arc action. -/
def GradedArcCoordinates.forgetGrading (B : GradedArcCoordinates k) :
    B.Rep ⥤ ComoduleCat.{0, 0, 0} k (ArcGroup.PGL2Arc k) :=
  ComoduleCat.corestrict B.restrict.hom.toCoalgHom

/-- The trivial representation in perverse degree zero. -/
def GradedArcCoordinates.unit (B : GradedArcCoordinates k) : DerivedCategory B.Rep :=
  letI : Comodule k B.coordinate k := Comodule.trivial
  (DerivedCategory.singleFunctor B.Rep 0).obj (ComoduleCat.of k B.coordinate k)

/-- Over the grading torus extension, the bounded derived objects of finite-dimensional
representations are tested by perverse bounds and finite-dimensional cohomology. -/
def GradedArcCoordinates.boundedFinite (B : GradedArcCoordinates k)
    (X : DerivedCategory B.Rep) : Prop :=
  (∃ lo hi : ℤ, X.IsGE lo ∧ X.IsLE hi) ∧
    ∀ n : ℤ, Module.Finite k ((DerivedCategory.homologyFunctor B.Rep n).obj X)

/-- The source of compact tests in X l.4330–4353. -/
abbrev GradedArcCoordinates.Compact (B : GradedArcCoordinates k) :=
  ObjectProperty.FullSubcategory B.boundedFinite

open scoped ExoticS4.Annular

/-- A finite rational comodule placed in one perverse degree is a bounded finite test
(X l.4333–4338). -/
def GradedArcCoordinates.finiteSingle (B : GradedArcCoordinates k) (V : B.Rep)
    (hV : Module.Finite k V) (n : ℤ) : B.Compact :=
  ⟨(singleFunctor B.Rep n).obj V, ⟨n, n, inferInstance, inferInstance⟩, by
    intro i
    rcases lt_trichotomy i n with hi | rfl | hi
    · have h := DerivedCategory.isZero_of_isGE ((singleFunctor B.Rep n).obj V) n i hi
      have : Subsingleton ↑((DerivedCategory.homologyFunctor B.Rep i).obj
          ((singleFunctor B.Rep n).obj V)) :=
        ModuleCat.subsingleton_of_isZero ((forget₂ B.Rep (ModuleCat k)).map_isZero h)
      infer_instance
    · let := hV
      have e : V ≅ (DerivedCategory.homologyFunctor B.Rep i).obj
          ((singleFunctor B.Rep i).obj V) :=
        (singleFunctorCompHomologyFunctorIso B.Rep i).symm.app V
      exact Module.Finite.equiv (ComoduleCat.isoToLinearEquiv k B.coordinate e)
    · have h := DerivedCategory.isZero_of_isLE ((singleFunctor B.Rep n).obj V) n i hi
      have : Subsingleton ↑((DerivedCategory.homologyFunctor B.Rep i).obj
          ((singleFunctor B.Rep n).obj V)) :=
        ModuleCat.subsingleton_of_isZero ((forget₂ B.Rep (ModuleCat k)).map_isZero h)
      infer_instance⟩

/-- The trivial rational representation is a bounded finite test; no geometric
hypothesis is needed for this part of realization (X 4342–4353). -/
theorem GradedArcCoordinates.unit_boundedFinite (B : GradedArcCoordinates k) :
    B.boundedFinite B.unit :=
  (B.finiteSingle (letI : Comodule k B.coordinate k := Comodule.trivial;
    ComoduleCat.of k B.coordinate k) (inferInstanceAs (Module.Finite k k)) 0).property

variable (B : GradedArcCoordinates k)

/-- Project the semidirect product of arc points onto loop rotation. -/
def rotationProjection (k : Type) [Field k] : gradedArcPoints k ⟶ gradingTorus k :=
  TauCeti.GrpCat.semidirectProductRightHom
    (HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (gradingTorus k) (gradingAction k) (fun {_ _} f a x => gradingAction_natural k f a x)

/-- Map loop-rotation points to the corresponding Laurent characters. -/
def torusPoints (k : Type) [Field k] :
    gradingTorus k ⟶ HopfAlgebra.pointsFunctor (R := k) (H := LaurentPolynomial k) where
  app A := GrpCat.ofHom (MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).symm.toMonoidHom
  naturality _ _ f := GrpCat.ext fun a =>
    (MultiplicativeGroup.mapValue_pointsMulEquiv_symm_apply f.hom a).symm

/-- The Hopf map classifying the rotation character of the fixed coordinate presentation. -/
def GradedArcCoordinates.rotationPullback :
    CommHopfAlgCat.of k (LaurentPolynomial k) ⟶ B.coordinate :=
  TauCeti.CommHopfAlgCat.homOfPointsMap (B.points.hom ≫ rotationProjection k ≫ torusPoints k)

/-- The actual group-like of rotation weight q on the graded arc group. -/
def GradedArcCoordinates.vacuumCharacter (q : ℤ) : GroupLike k B.coordinate :=
  B.rotationPullback.hom.mapGroupLike (MultiplicativeGroup.groupLikeT k ^ q)

/-- The graded scalar with its actual rotation coaction (X 4345–4353). -/
abbrev GradedArcCoordinates.characterLine (q : ℤ) : B.Rep :=
  letI := Comodule.groupLike (M := k) (B.vacuumCharacter q)
  ComoduleCat.of k B.coordinate k

end ExoticS4.Annular
