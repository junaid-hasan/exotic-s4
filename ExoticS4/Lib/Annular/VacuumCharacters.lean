module

public import ExoticS4.Lib.Annular.VacuumLifts
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic

/-!
# Compact rotation-character lifts of the arc vacuum

Pull the Laurent characters back along the projection of the actual graded
arc group to loop rotation. Their restrictions to the arc subgroup give the
marked trivial comodule in every weight (X 3868–3888, 4342–4353, 4923–4926).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv DerivedCategory
open scoped TensorProduct

namespace ExoticS4.Annular

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

variable {k : Type} [Field k] (B : GradedArcCoordinates k)

theorem GradedArcCoordinates.restrict_vacuumCharacter (q : ℤ) :
    B.restrict.hom (B.vacuumCharacter q).val = 1 := by
  let H := ArcGroup.PGL2Arc k
  let A := CommAlgCat.of k H
  let a : HopfAlgebra.points (R := k) (H := H) A := toConv (AlgHom.id k H)
  let x := (_root_.CommHopfAlgCat.Hom.mapPointsFunctor B.restrict).app A a
  let y := (gradedArcInclusion k).app A ((arcPointsIso k).hom.app A a)
  have hx : B.points.hom.app A x = y := by
    have e := congrArg (fun f => f.app A a)
      (TauCeti.CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
        (H := _root_.CommHopfAlgCat.of k H) (K := B.coordinate)
        ((arcPointsIso k).hom ≫ gradedArcInclusion k ≫ B.points.inv))
    change x = B.points.inv.app A y at e
    rw [e]
    exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom (B.points.inv_hom_id_app A)) y
  have e := congrArg (fun f => (f.app A x).ofConv (LaurentPolynomial.T q))
    (TauCeti.CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
      (H := B.coordinate) (K := _root_.CommHopfAlgCat.of k (LaurentPolynomial k))
      (B.points.hom ≫ rotationProjection k ≫ torusPoints k))
  have point := _root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply
    B.rotationPullback A x (LaurentPolynomial.T q)
  have val := point.symm.trans e
  change x.ofConv (B.rotationPullback.hom (LaurentPolynomial.T q)) =
    ((MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).symm
      ((rotationProjection k).app A (B.points.hom.app A x))).ofConv (LaurentPolynomial.T q) at val
  rw [hx] at val
  have hy : (rotationProjection k).app A y = (1 : Aˣ) := by
    let N := HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
    have proj := TauCeti.GrpCat.semidirectProductRightHom_app_apply N (gradingTorus k)
      (gradingAction k) (fun {_ _} f t z => gradingAction_natural k f t z) A y
    have incl := TauCeti.GrpCat.semidirectProductInl_app_apply N (gradingTorus k)
      (gradingAction k) (fun {_ _} f t z => gradingAction_natural k f t z) A
        ((arcPointsIso k).hom.app A a)
    exact proj.trans ((congrArg SemidirectProduct.right incl).trans (SemidirectProduct.right_inl _))
  rw [hy] at val
  rw [vacuumCharacter, BialgHom.val_mapGroupLike, MultiplicativeGroup.groupLikeT_zpow_val]
  have ex := _root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply B.restrict A a
    (B.rotationPullback.hom (LaurentPolynomial.T q))
  exact ex.symm.trans (val.trans (by simp))

/-- The compact rational scalar of rotation weight q, placed in perverse degree n. -/
def GradedArcCoordinates.vacuumLift (n q : ℤ) : B.Compact :=
  letI := Comodule.groupLike (M := k) (B.vacuumCharacter q)
  B.finiteSingle (ComoduleCat.of k B.coordinate k) (inferInstanceAs (Module.Finite k k)) n

/-- The identity of the underlying field marks the restricted rotation line
before passing to complexes (X 4345–4353). -/
def GradedArcCoordinates.restrictCharacter (q : ℤ) :
    B.forgetGrading.obj (B.characterLine q) ≅ vacuumScalar k (ArcGroup.PGL2Arc k) :=
  ComoduleCat.isoOfLinearEquiv k _ (LinearEquiv.refl k k) (by
    apply LinearMap.ext_ring
    change TensorProduct.map LinearMap.id LinearMap.id (TensorProduct.map LinearMap.id
      B.restrict.hom.toCoalgHom.toLinearMap ((1 : k) ⊗ₜ[k] (B.vacuumCharacter q).val)) =
        (1 : k) ⊗ₜ[k] 1
    simp [B.restrict_vacuumCharacter q])

/-- Restriction to the arcs canonically marks each rotation-character lift. -/
def GradedArcCoordinates.vacuumLiftMark (n q : ℤ) :
    (singleFunctor _ n).obj (vacuumScalar k (ArcGroup.PGL2Arc k)) ≅
      B.arcRestriction.obj (B.vacuumLift n q).obj :=
  (((B.forgetGrading.mapDerivedCategorySingleFunctor n).app (B.characterLine q)) ≪≫
    (singleFunctor _ n).mapIso (B.restrictCharacter q)).symm

/-- For the canonical rotation-character lifts of the trivial arc comodule,
combining additive generation of degree-`n` derived invariants with vanishing
of the Hom spaces from the realized character lifts to the annular unit gives
`VacuumLiftTests D n` (X 4342–4353, 4923–4929). -/
theorem VacuumLiftTests.ofCharacters {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)
    (n : ℤ)
    (generate : ∀ x : D.vacuumSections n, ∃ (weights : Finset ℤ)
      (f : ∀ q, (D.coordinates.vacuumLift n q).obj ⟶ D.defect),
      x = ∑ q ∈ weights, D.restrictLift n _ (D.coordinates.vacuumLiftMark n q) (f q))
    (vanish : ∀ q, Subsingleton (D.L.obj (D.coordinates.vacuumLift n q) ⟶
      C.derivedRepresentable one)) :
    VacuumLiftTests D n :=
  ⟨D.coordinates.vacuumLift n, D.coordinates.vacuumLiftMark n, vanish, generate⟩

end ExoticS4.Annular
