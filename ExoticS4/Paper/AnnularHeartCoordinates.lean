import ExoticS4.Lib.Annular.GradedArcSemidirect
import ExoticS4.Lib.Annular.Heart
import ExoticS4.Lib.ArcGroup.KernelTriviality

/-!
# Coordinates of the reconstructed annular heart

Canonical graded arc coordinates, Hopf-coordinate transport, and the
moving-core action of X 3868–3888, 4355–4470, 4796–4922. These constructions
are separated from the bounded-heart and disk-comparison assembly.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DGCat Strict TensorProduct TauCeti WithConv
open scoped ExoticS4.Annular

/-! ### Section 3: `L⁺PGL₂` Hopf Identification (`KernelTriviality`) → `GradedArcCoordinates` &
`HeartReconstruction` -/

namespace Annular

section CanonicalGradedArcCoordinates

variable (k : Type) [Field k]

/-- Naturality of `gradedProdPointsEquiv` under algebra morphisms (matching
`GradedArcSemidirect.gradedProdPointsEquiv_comp`). -/
private theorem gradedProdPointsEquiv_natural {A A' : CommAlgCat.{0} k} (f : A ⟶ A')
    (g : LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k →ₐ[k] A) :
    gradedProdPointsEquiv A' (f.hom.comp g) =
      ((gradingTorus k).map f (gradedProdPointsEquiv A g).1,
       (HopfAlgebra.positiveLoopGroup k
         (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map f
         (gradedProdPointsEquiv A g).2) := by
  apply Prod.ext
  · change MultiplicativeGroup.pointsMulEquiv (R := k) (A := A')
        (toConv ((f.hom.comp g).comp Algebra.TensorProduct.includeLeft)) =
      Units.map (f.hom : A →* A') (MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)
        (toConv (g.comp Algebra.TensorProduct.includeLeft)))
    have hcomp : (f.hom.comp g).comp Algebra.TensorProduct.includeLeft =
        f.hom.comp (g.comp Algebra.TensorProduct.includeLeft) := rfl
    rw [hcomp, ← AlgHom.mapValue_apply]
    exact MultiplicativeGroup.pointsMulEquiv_mapValue f.hom
      (toConv (g.comp Algebra.TensorProduct.includeLeft))
  · have hnat : (arcPointsIso k).hom.app A'
        (AlgHom.mapValue f.hom (toConv (g.comp Algebra.TensorProduct.includeRight))) =
      (HopfAlgebra.positiveLoopGroup k
        (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map f
        ((arcPointsIso k).hom.app A (toConv (g.comp Algebra.TensorProduct.includeRight))) :=
      congrArg (fun h => h (toConv (g.comp Algebra.TensorProduct.includeRight)))
        (congrArg GrpCat.Hom.hom ((arcPointsIso k).hom.naturality f))
    change (arcPointsIso k).hom.app A'
      (toConv ((f.hom.comp g).comp Algebra.TensorProduct.includeRight)) = _
    have hcomp : (f.hom.comp g).comp Algebra.TensorProduct.includeRight =
        f.hom.comp (g.comp Algebra.TensorProduct.includeRight) := rfl
    rw [hcomp, ← AlgHom.mapValue_apply]
    exact hnat

/-- Corepresentability of the underlying type-valued functor of `gradedArcPoints k` by the
commutative `k`-algebra `LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k`
(paper X, lines 3868–3888). -/
def gradedArcPointsCorepresentableBy :
    (gradedArcPoints k ⋙ forget GrpCat.{0}).CorepresentableBy
      (CommAlgCat.of k (LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k)) where
  homEquiv {A} :=
    { toFun := fun f =>
        let p := gradedProdPointsEquiv (k := k) A f.hom
        SemidirectProduct.mk p.2 p.1
      invFun := fun x =>
        CommAlgCat.ofHom ((gradedProdPointsEquiv (k := k) A).symm (x.right, x.left))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        exact (gradedProdPointsEquiv (k := k) A).symm_apply_apply f.hom
      right_inv := fun x => by
        have h := (gradedProdPointsEquiv (k := k) A).apply_symm_apply (x.right, x.left)
        exact SemidirectProduct.ext (congrArg Prod.snd h) (congrArg Prod.fst h) }
  homEquiv_comp {A A'} f g := by
    change SemidirectProduct.mk
        (gradedProdPointsEquiv (k := k) A' (f.hom.comp g.hom)).2
        (gradedProdPointsEquiv (k := k) A' (f.hom.comp g.hom)).1 =
      (gradedArcPoints k).map f
        (SemidirectProduct.mk
          (gradedProdPointsEquiv (k := k) A g.hom).2
          (gradedProdPointsEquiv (k := k) A g.hom).1)
    rw [gradedProdPointsEquiv_natural k f g.hom]
    rfl

/-- `gradedArcPoints k ⋙ forget GrpCat` is corepresentable over every field `k`. -/
theorem gradedArcPoints_isCorepresentable :
    (gradedArcPoints k ⋙ forget GrpCat.{0}).IsCorepresentable :=
  ⟨CommAlgCat.of k (LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k),
    ⟨gradedArcPointsCorepresentableBy k⟩⟩

/-- **Canonical `GradedArcCoordinates k`** over any field `k`, constructed from corepresentability
of `gradedArcPoints k` via `TauCeti.CommHopfAlgCat.essImage_pointsFunctor`
(paper X, lines 3868–3888). -/
def GradedArcCoordinates.canonical : GradedArcCoordinates k :=
  have hmem : (TauCeti.CommHopfAlgCat.pointsFunctor (R := k)).essImage (gradedArcPoints k) := by
    rw [TauCeti.CommHopfAlgCat.essImage_pointsFunctor]
    exact gradedArcPoints_isCorepresentable k
  { coordinate := hmem.witness.unop
    points := hmem.getIso }

end CanonicalGradedArcCoordinates

section HopfCoordinateTransport

variable {k : Type} [Field k]

/-- Transport a `GradedArcCoordinates k` along any Hopf-algebra isomorphism
`e : B.coordinate ≅ Q`. -/
def GradedArcCoordinates.transport (B : GradedArcCoordinates k) {Q : _root_.CommHopfAlgCat.{0} k}
    (e : B.coordinate ≅ Q) : GradedArcCoordinates k where
  coordinate := Q
  points := (TauCeti.CommHopfAlgCat.pointsFunctor (R := k)).mapIso e.op ≪≫ B.points

theorem GradedArcCoordinates.transport_coordinate (B : GradedArcCoordinates k)
    {Q : _root_.CommHopfAlgCat.{0} k} (e : B.coordinate ≅ Q) :
    (B.transport e).coordinate = Q :=
  rfl

/-- Any Hopf-algebra isomorphism `e : CommHopfAlgCat.of k (PGL2Arc k) ≅ P` (such as from
`ArcGroup.pgl2ArcIsoOfConstDetTrunc` in `Lib/ArcGroup/KernelTriviality.lean`) identifies the
functor of points of `P` with `L⁺PGL₂`. -/
def pgl2PointsIsoOfHopfIso {P : _root_.CommHopfAlgCat.{0} k}
    (e : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P) :
    HopfAlgebra.pointsFunctor (R := k) (H := P) ≅
      HopfAlgebra.positiveLoopGroup k
        (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) :=
  (TauCeti.CommHopfAlgCat.pointsFunctor (R := k)).mapIso e.op ≪≫ arcPointsIso k

/-- Transport the loop-rotation grading action on `L⁺PGL₂` to `Spec P` along a Hopf isomorphism
`e : CommHopfAlgCat.of k (PGL2Arc k) ≅ P`. -/
def gradingActionOfHopfIso {P : _root_.CommHopfAlgCat.{0} k}
    (e : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P) (A : CommAlgCat.{0} k) :
    (gradingTorus k).obj A →*
      MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := P)).obj A) where
  toFun a :=
    let isoA := ((pgl2PointsIsoOfHopfIso e).app A).groupIsoToMulEquiv
    isoA.trans ((gradingAction k A a).trans isoA.symm)
  map_one' := by
    let isoA := ((pgl2PointsIsoOfHopfIso e).app A).groupIsoToMulEquiv
    apply MulEquiv.ext
    intro x
    simp only [MulAut.one_apply, MulEquiv.trans_apply, map_one, MulEquiv.symm_apply_apply]
  map_mul' a b := by
    let isoA := ((pgl2PointsIsoOfHopfIso e).app A).groupIsoToMulEquiv
    apply MulEquiv.ext
    intro x
    simp only [MulAut.mul_apply, MulEquiv.trans_apply, map_mul, MulEquiv.apply_symm_apply]

/-- Naturality of `gradingActionOfHopfIso e` under algebra morphisms. -/
theorem gradingActionOfHopfIso_natural {P : _root_.CommHopfAlgCat.{0} k}
    (e : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P)
    {A B : CommAlgCat.{0} k} (f : A ⟶ B) (a : (gradingTorus k).obj A)
    (x : (HopfAlgebra.pointsFunctor (R := k) (H := P)).obj A) :
    (HopfAlgebra.pointsFunctor (R := k) (H := P)).map f (gradingActionOfHopfIso e A a x) =
      gradingActionOfHopfIso e B ((gradingTorus k).map f a)
        ((HopfAlgebra.pointsFunctor (R := k) (H := P)).map f x) := by
  let ψ := pgl2PointsIsoOfHopfIso e
  apply (ψ.app B).groupIsoToMulEquiv.injective
  have hnat_hom (y : (HopfAlgebra.pointsFunctor (R := k) (H := P)).obj A) :
      ψ.hom.app B ((HopfAlgebra.pointsFunctor (R := k) (H := P)).map f y) =
        (HopfAlgebra.positiveLoopGroup k
          (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map f (ψ.hom.app A y) :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ψ.hom.naturality f)) y
  have hinv (y : (HopfAlgebra.positiveLoopGroup k
      (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).obj B) :
      ψ.hom.app B (ψ.inv.app B y) = y :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ψ.inv_hom_id_app B)) y
  have hinvA (y : (HopfAlgebra.positiveLoopGroup k
      (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).obj A) :
      ψ.hom.app A (ψ.inv.app A y) = y :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ψ.inv_hom_id_app A)) y
  change ψ.hom.app B ((HopfAlgebra.pointsFunctor (R := k) (H := P)).map f
      (ψ.inv.app A (gradingAction k A a (ψ.hom.app A x)))) =
    ψ.hom.app B (ψ.inv.app B (gradingAction k B ((gradingTorus k).map f a)
      (ψ.hom.app B ((HopfAlgebra.pointsFunctor (R := k) (H := P)).map f x))))
  rw [hnat_hom, hinvA, hinv, hnat_hom]
  exact gradingAction_natural k f a (ψ.hom.app A x)

/-- Construct `GradedArcCoordinates k` directly on a coordinate Hopf algebra `Q` whose points
represent the semidirect product `Spec P ⋊ 𝔾ₘ` for a Hopf algebra `P` identified with
`PGL2Arc k` via `e` (paper X, lines 3868–3888, 4796–4826). -/
def GradedArcCoordinates.ofSemidirectHopfIso {P Q : _root_.CommHopfAlgCat.{0} k}
    (e : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P)
    (pointsQ : HopfAlgebra.pointsFunctor (R := k) (H := Q) ≅
      TauCeti.GrpCat.semidirectProductFunctor
        (HopfAlgebra.pointsFunctor (R := k) (H := P))
        (gradingTorus k)
        (gradingActionOfHopfIso e)
        (fun {_ _} f a x => gradingActionOfHopfIso_natural e f a x)) :
    GradedArcCoordinates k where
  coordinate := Q
  points :=
    let ψ := pgl2PointsIsoOfHopfIso e
    let toGraded :
        TauCeti.GrpCat.semidirectProductFunctor
          (HopfAlgebra.pointsFunctor (R := k) (H := P))
          (gradingTorus k)
          (gradingActionOfHopfIso e)
          (fun {_ _} f a x => gradingActionOfHopfIso_natural e f a x) ⟶
        gradedArcPoints k :=
      TauCeti.GrpCat.semidirectProductMap ψ.hom (𝟙 (gradingTorus k)) fun A a x => by
        change ψ.hom.app A (ψ.inv.app A (gradingAction k A a (ψ.hom.app A x))) =
          gradingAction k A a (ψ.hom.app A x)
        exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ψ.inv_hom_id_app A)) _
    let fromGraded :
        gradedArcPoints k ⟶
        TauCeti.GrpCat.semidirectProductFunctor
          (HopfAlgebra.pointsFunctor (R := k) (H := P))
          (gradingTorus k)
          (gradingActionOfHopfIso e)
          (fun {_ _} f a x => gradingActionOfHopfIso_natural e f a x) :=
      TauCeti.GrpCat.semidirectProductMap ψ.inv (𝟙 (gradingTorus k)) fun A a x => by
        change ψ.inv.app A (gradingAction k A a x) =
          ψ.inv.app A (gradingAction k A a (ψ.hom.app A (ψ.inv.app A x)))
        have h := DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ψ.inv_hom_id_app A)) x
        exact congrArg (fun y => ψ.inv.app A (gradingAction k A a y)) h.symm
    let semiIso :
        TauCeti.GrpCat.semidirectProductFunctor
          (HopfAlgebra.pointsFunctor (R := k) (H := P))
          (gradingTorus k)
          (gradingActionOfHopfIso e)
          (fun {_ _} f a x => gradingActionOfHopfIso_natural e f a x) ≅
        gradedArcPoints k :=
      { hom := toGraded
        inv := fromGraded
        hom_inv_id := by
          ext A x
          apply SemidirectProduct.ext
          · exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ψ.hom_inv_id_app A)) x.left
          · rfl
        inv_hom_id := by
          ext A x
          apply SemidirectProduct.ext
          · exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ψ.inv_hom_id_app A)) x.left
          · rfl }
    pointsQ ≪≫ semiIso

/-- Equivalence of rational comodule categories induced by any isomorphism `e : H₁ ≅ H₂` in
`CommHopfAlgCat.{0} k`. -/
def comoduleEquivOfHopfIso {H₁ H₂ : _root_.CommHopfAlgCat.{0} k} (e : H₁ ≅ H₂) :
    ComoduleCat.{0, 0, 0} k H₁ ≌ ComoduleCat.{0, 0, 0} k H₂ where
  functor := ComoduleCat.corestrict e.hom.hom.toCoalgHom
  inverse := ComoduleCat.corestrict e.inv.hom.toCoalgHom
  unitIso := NatIso.ofComponents
    (fun M =>
      { hom :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext m
              change TensorProduct.map LinearMap.id LinearMap.id (Comodule.coact m) =
                TensorProduct.map LinearMap.id e.inv.hom.toLinearMap
                  (TensorProduct.map LinearMap.id e.hom.hom.toLinearMap (Comodule.coact m))
              rw [TensorProduct.map_map, LinearMap.comp_id]
              have hcomp : e.inv.hom.toLinearMap.comp e.hom.hom.toLinearMap = LinearMap.id := by
                ext x
                exact congrArg (fun g : H₁ ⟶ H₁ => g.hom x) e.hom_inv_id
              rw [hcomp] }
        inv :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext m
              simp only [LinearMap.comp_apply, TensorProduct.map_id,
                Comodule.corestrict_coact_apply]
              rw [TensorProduct.map_map, LinearMap.comp_id]
              have hcomp : e.inv.hom.toCoalgHom.toLinearMap.comp
                  e.hom.hom.toCoalgHom.toLinearMap = LinearMap.id := by
                ext x
                exact congrArg (fun g : H₁ ⟶ H₁ => g.hom x) e.hom_inv_id
              rw [hcomp, TensorProduct.map_id]
              rfl }
        hom_inv_id := Comodule.Hom.ext fun _ => rfl
        inv_hom_id := Comodule.Hom.ext fun _ => rfl })
    (fun _ => Comodule.Hom.ext fun _ => rfl)
  counitIso := NatIso.ofComponents
    (fun N =>
      { hom :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext n
              simp only [LinearMap.comp_apply, TensorProduct.map_id,
                Comodule.corestrict_coact_apply]
              rw [TensorProduct.map_map, LinearMap.comp_id]
              have hcomp : e.hom.hom.toCoalgHom.toLinearMap.comp
                  e.inv.hom.toCoalgHom.toLinearMap = LinearMap.id := by
                ext x
                exact congrArg (fun g : H₂ ⟶ H₂ => g.hom x) e.inv_hom_id
              rw [hcomp, TensorProduct.map_id]
              rfl }
        inv :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext n
              change TensorProduct.map LinearMap.id LinearMap.id (Comodule.coact n) =
                TensorProduct.map LinearMap.id e.hom.hom.toLinearMap
                  (TensorProduct.map LinearMap.id e.inv.hom.toLinearMap (Comodule.coact n))
              rw [TensorProduct.map_map, LinearMap.comp_id]
              have hcomp : e.hom.hom.toLinearMap.comp e.inv.hom.toLinearMap = LinearMap.id := by
                ext x
                exact congrArg (fun g : H₂ ⟶ H₂ => g.hom x) e.inv_hom_id
              rw [hcomp] }
        hom_inv_id := Comodule.Hom.ext fun _ => rfl
        inv_hom_id := Comodule.Hom.ext fun _ => rfl })
    (fun _ => Comodule.Hom.ext fun _ => rfl)

/-- Corestriction along a Hopf-algebra isomorphism `e : H₁ ≅ H₂` preserves and reflects
comodule-fixed vectors. -/
theorem mem_fixedSubcomodule_corestrict_iff_of_hopfIso {H₁ H₂ : _root_.CommHopfAlgCat.{0} k}
    (e : H₁ ≅ H₂) (M : ComoduleCat.{0, 0, 0} k H₁) (v : M) :
    v ∈ (Comodule.fixedSubcomodule k H₂
        ((ComoduleCat.corestrict e.hom.hom.toCoalgHom).obj M)).toSubmodule ↔
      v ∈ (Comodule.fixedSubcomodule k H₁ M).toSubmodule := by
  change Comodule.coact (R := k) (C := H₂)
      (M := (ComoduleCat.corestrict e.hom.hom.toCoalgHom).obj M) v = v ⊗ₜ[k] (1 : H₂) ↔
    Comodule.coact (R := k) (C := H₁) (M := M) v = v ⊗ₜ[k] (1 : H₁)
  constructor
  · intro hv
    have happ := congrArg (TensorProduct.map LinearMap.id e.inv.hom.toLinearMap) hv
    change TensorProduct.map LinearMap.id e.inv.hom.toLinearMap
        (TensorProduct.map LinearMap.id e.hom.hom.toLinearMap
          (Comodule.coact (R := k) (C := H₁) (M := M) v)) =
      TensorProduct.map LinearMap.id e.inv.hom.toLinearMap (v ⊗ₜ[k] (1 : H₂)) at happ
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id] at happ
    have hcomp : e.inv.hom.toLinearMap.comp e.hom.hom.toLinearMap = LinearMap.id := by
      ext x
      exact congrArg (fun g : H₁ ⟶ H₁ => g.hom x) e.hom_inv_id
    rw [hcomp, TensorProduct.map_id, LinearMap.id_apply, TensorProduct.map_tmul,
      LinearMap.id_apply] at happ
    exact happ.trans (by
      change v ⊗ₜ[k] e.inv.hom 1 = v ⊗ₜ[k] (1 : H₁)
      rw [map_one])
  · intro hv
    change TensorProduct.map LinearMap.id e.hom.hom.toLinearMap
        (Comodule.coact (R := k) (C := H₁) (M := M) v) = v ⊗ₜ[k] (1 : H₂)
    rw [hv, TensorProduct.map_tmul, LinearMap.id_apply]
    change v ⊗ₜ[k] e.hom.hom 1 = v ⊗ₜ[k] (1 : H₂)
    rw [map_one]

/-- Coordinate restriction `B.coordinate ⟶ P` obtained by transporting `B.restrict` across a
Hopf-algebra isomorphism `e : CommHopfAlgCat.of k (PGL2Arc k) ≅ P`. -/
def GradedArcCoordinates.restrictToHopf (B : GradedArcCoordinates k)
    {P : _root_.CommHopfAlgCat.{0} k}
    (e : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P) :
    B.coordinate ⟶ P :=
  B.restrict ≫ e.hom

/-- Forget-grading functor landing in rational `P`-comodules along a Hopf-algebra isomorphism
`e : CommHopfAlgCat.of k (PGL2Arc k) ≅ P`. -/
def GradedArcCoordinates.forgetGradingToHopf (B : GradedArcCoordinates k)
    {P : _root_.CommHopfAlgCat.{0} k}
    (e : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P) :
    B.Rep ⥤ ComoduleCat.{0, 0, 0} k P :=
  B.forgetGrading ⋙ ComoduleCat.corestrict e.hom.hom.toCoalgHom

/-- `DefectRealization.InvariantsVanish` (vanishing of `L⁺PGL₂`-fixed vectors in `H²(D)`) is
equivalent to vanishing of `P`-fixed vectors in `H²(D)` across any Hopf-algebra isomorphism
`e : CommHopfAlgCat.of k (PGL2Arc k) ≅ P` (paper X, lines 3896, 4796–4826, 4923–4926). -/
theorem DefectRealization.invariantsVanish_iff_of_hopfIso {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) {P : _root_.CommHopfAlgCat.{0} k}
    (e : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P) :
    D.InvariantsVanish ↔
      let H₂ := (DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect
      let M := (D.coordinates.forgetGradingToHopf e).obj H₂
      ∀ v : M, v ∈ (Comodule.fixedSubcomodule k P M).toSubmodule → v = 0 := by
  dsimp only [DefectRealization.InvariantsVanish, GradedArcCoordinates.forgetGradingToHopf,
    Functor.comp_obj]
  refine forall_congr' fun v => ?_
  rw [mem_fixedSubcomodule_corestrict_iff_of_hopfIso e]

/-- Construct a `DefectRealization C one` using `GradedArcCoordinates.canonical k` (eliminating
`GradedArcCoordinates` as a manual input). -/
def DefectRealization.ofCanonicalCoordinates {C : DGCat k} {one : C.Obj}
    (L : (GradedArcCoordinates.canonical k).Compact ⥤ C.DerivedRightModules)
    (shiftOne : (GradedArcCoordinates.canonical k).shiftCompact 1 ⋙ L ≅
      L ⋙ C.derivedBidegShift 1 0)
    (twistOne : (GradedArcCoordinates.canonical k).twistCompact 1 ⋙ L ≅
      L ⋙ C.derivedBidegShift 2 (-2))
    (realization : ∀ X : (GradedArcCoordinates.canonical k).Compact,
      Σ a : C.Obj, L.obj X ≅ C.derivedRepresentable a)
    (unitIso : L.obj ⟨(GradedArcCoordinates.canonical k).unit,
      (GradedArcCoordinates.canonical k).unit_boundedFinite⟩ ≅
      C.derivedRepresentable one)
    (defect : DerivedCategory (GradedArcCoordinates.canonical k).Rep)
    (defect_boundedBelow : ∃ lo : ℤ, defect.IsGE lo)
    (adjunctionOnUnit : L.op ⋙ yoneda.obj (C.derivedRepresentable one) ≅
      (ObjectProperty.ι (GradedArcCoordinates.canonical k).boundedFinite).op ⋙
        yoneda.obj defect) :
    DefectRealization C one where
  coordinates := GradedArcCoordinates.canonical k
  L := L
  shiftOne := shiftOne
  twistOne := twistOne
  realization := realization
  unitIso := unitIso
  defect := defect
  defect_boundedBelow := defect_boundedBelow
  adjunctionOnUnit := adjunctionOnUnit

end HopfCoordinateTransport

section HeartReconstructionTransport

variable {k : Type} [Field k] {C : DGCat k} {one positive : C.Obj}
  {H : AugmentedHeart C one positive}

/-- Reparametrize a `HeartReconstruction H` along any natural isomorphism `e : Pi' ≅ W.Pi` of
group functors. -/
def HeartReconstruction.reparam (W : HeartReconstruction H)
    {Pi' : CommAlgCat k ⥤ GrpCat} (e : Pi' ≅ W.Pi) : HeartReconstruction H where
  Pi := Pi'
  act A := (W.act A).comp (e.hom.app A).hom
  act_injective A :=
    (W.act_injective A).comp (e.app A).groupIsoToMulEquiv.injective
  act_range A g := by
    rw [← W.act_range A g]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e.hom.app A x, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨e.inv.app A y, ?_⟩
      change W.act A (e.hom.app A (e.inv.app A y)) = W.act A y
      have h := DFunLike.congr_fun (congrArg GrpCat.Hom.hom (e.inv_hom_id_app A)) y
      exact congrArg (W.act A) h
  act_baseChange {A B} f g a v := by
    have hnat := DFunLike.congr_fun (congrArg GrpCat.Hom.hom (e.hom.naturality f)) g
    change TensorProduct.map (CommAlgCat.Hom.hom f).toLinearMap LinearMap.id
        (H.actOn A (W.act A (e.hom.app A g)) a v) =
      H.actOn B (W.act B (e.hom.app B (Pi'.map f g))) a
        (TensorProduct.map f.hom.toLinearMap LinearMap.id v)
    rw [W.act_baseChange f (e.hom.app A g) a v]
    exact congrArg (fun y => H.actOn B (W.act B y) a
      (TensorProduct.map f.hom.toLinearMap LinearMap.id v)) hnat.symm
  wire := W.wire
  residueIso := W.residueIso
  reduction := W.reduction
  wireBasis := W.wireBasis
  reduction_read := W.reduction_read
  nu := e ≪≫ W.nu
  nu_eval A g s i j m n := W.nu_eval A (e.hom.app A g) s i j m n

/-- Construct a `HeartReconstruction H` from a natural transformation `nuHom : Pi ⟶ ArcGroup.Jg k`
whose components are pointwise bijective (upgrading `nuHom` automatically to `Pi ≅ Jg k`). -/
def HeartReconstruction.ofPointwiseBijective
    (Pi : CommAlgCat k ⥤ GrpCat)
    (act : ∀ A, Pi.obj A →* Aut (H.fiberAt A))
    (act_injective : ∀ A, Function.Injective (act A))
    (act_range : ∀ A (g : Aut (H.fiberAt A)), g ∈ (act A).range ↔
      ∀ n, g.asIso.hom.hom.app (H.unitShift n) = 𝟙 _)
    (act_baseChange : ∀ {A B} (f : A ⟶ B) (g : Pi.obj A) (a : H.Obj)
      (v : A ⊗[k] H.fiber.obj a),
      TensorProduct.map (CommAlgCat.Hom.hom f).toLinearMap LinearMap.id (H.actOn A (act A g) a v) =
        H.actOn B (act B (Pi.map f g)) a (TensorProduct.map f.hom.toLinearMap LinearMap.id v))
    (wire : ℕ → H.Obj)
    (residueIso : wire 0 ≅ H.core)
    (reduction : ∀ s, wire (s + 1) ⟶ wire s)
    (wireBasis : ∀ s, Module.Basis (Fin 2 × Fin (s + 1)) k (H.fiber.obj (wire s)))
    (reduction_read : ∀ (s : ℕ) (j : Fin 2) (n : Fin (s + 2)),
      H.fiber.map (reduction s) (wireBasis (s + 1) (j, n)) =
        if h : n.val < s + 1 then wireBasis s (j, ⟨n.val, h⟩) else 0)
    (nuHom : Pi ⟶ ArcGroup.Jg k)
    (nu_bijective : ∀ A, Function.Bijective (nuHom.app A))
    (nu_eval : ∀ (A : CommAlgCat k) (g : Pi.obj A) (s : ℕ)
      (i j : Fin 2) (m n : Fin (s + 1)),
      (wireBasis s |>.baseChange A).repr
          (H.actOn A (act A g) (wire s) ((wireBasis s |>.baseChange A) (j, n))) (i, m) =
        if n.val ≤ m.val then PowerSeries.coeff (m.val - n.val) ((nuHom.app A g).val.val i j)
        else 0) :
    HeartReconstruction H where
  Pi := Pi
  act := act
  act_injective := act_injective
  act_range := act_range
  act_baseChange := act_baseChange
  wire := wire
  residueIso := residueIso
  reduction := reduction
  wireBasis := wireBasis
  reduction_read := reduction_read
  nu :=
    haveI : ∀ A, IsIso (nuHom.app A) := fun A =>
      (ConcreteCategory.isIso_iff_bijective (nuHom.app A)).mpr (nu_bijective A)
    haveI : IsIso nuHom := NatIso.isIso_of_isIso_app nuHom
    asIso nuHom
  nu_eval := nu_eval

/-- Any `W : HeartReconstruction H` automatically discharges constant-determinant finite-jet
truncation surjectivity (`htrunc` of `ArcGroup.pgl2ArcIsoOfConstDetTrunc`) via `W.nu.inv`. -/
theorem HeartReconstruction.constDet_trunc_surjective (W : HeartReconstruction H)
    (N : ℕ) (g : ArcGroup.constDetSubgroup k) :
    ∃ z : W.Pi.obj (CommAlgCat.of k k), ∀ i j,
      PowerSeries.trunc N ((W.nu.hom.app (CommAlgCat.of k k) z).val.val i j) =
        PowerSeries.trunc N (g.val.val i j) := by
  refine ⟨W.nu.inv.app (CommAlgCat.of k k) g, fun i j => ?_⟩
  have h : W.nu.hom.app (CommAlgCat.of k k) (W.nu.inv.app (CommAlgCat.of k k) g) = g :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom (W.nu.inv_hom_id_app (CommAlgCat.of k k))) g
  rw [h]

/-- **Faithful flatness of the projective quotient morphism from `HeartReconstruction`**:
wiring `W.constDet_trunc_surjective` into `ArcGroup.faithfullyFlat_of_constDet_trunc`
(`Lib/ArcGroup/ProjectiveQuotientJets.lean`, paper X, lines 4796–4808). -/
theorem HeartReconstruction.faithfullyFlat_of_projectiveQuotient [IsAlgClosed k] [CharZero k]
    (W : HeartReconstruction H) {P : _root_.CommHopfAlgCat.{0} k}
    (f : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ⟶ P)
    (toP : W.Pi.obj (CommAlgCat.of k k) → WithConv (P →ₐ[k] k))
    (hquot : ∀ z, ArcGroup.loopOfSourcePoint f (toP z) =
      ArcGroup.projectiveMatrixPoint k _
        (ArcGroup.projectivizeConstDet (W.nu.hom.app (CommAlgCat.of k k) z))) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat :=
  ArcGroup.faithfullyFlat_of_constDet_trunc two_ne_zero f toP
    (fun z => W.nu.hom.app (CommAlgCat.of k k) z) hquot W.constDet_trunc_surjective

/-- **Hopf-algebra isomorphism `PGL2Arc k ≅ P` directly from `HeartReconstruction`** via
`ArcGroup.pgl2ArcIsoOfConstDetTrunc` (`Lib/ArcGroup/KernelTriviality.lean`, node III.9;
paper X, lines 4796–4826). Constant-determinant jet surjectivity is discharged automatically from
`W.nu : W.Pi ≅ Jg k`. -/
def HeartReconstruction.pgl2ArcIso [IsAlgClosed k] [CharZero k]
    (W : HeartReconstruction H) {P : _root_.CommHopfAlgCat.{0} k}
    (f : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ⟶ P)
    (toP : W.Pi.obj (CommAlgCat.of k k) → WithConv (P →ₐ[k] k))
    (hquot : ∀ z, ArcGroup.loopOfSourcePoint f (toP z) =
      ArcGroup.projectiveMatrixPoint k _
        (ArcGroup.projectivizeConstDet (W.nu.hom.app (CommAlgCat.of k k) z)))
    (hP1 : Limits.IsZero (ArcGroup.rationalCohomology k P 1))
    (htorus :
      letI hf := W.faithfullyFlat_of_projectiveQuotient f toP hquot
      letI := ArcGroup.adjointKernelPrimitiveComodule
        (TauCeti.CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : kˣ) (x : k ⊗[k]
          ArcGroup.Unipotent.PrimitiveFunctions k
            (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))),
        ArcGroup.rationalLoopAction k _
          (ArcGroup.Unipotent.PrimitiveFunctions k
            (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))) k
          (ArcGroup.projectiveMatrixPoint k _ (ArcGroup.constantArcDiagonal u)) x = x)
    (hunip : TauCeti.unipotentCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))) :
    _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P :=
  ArcGroup.pgl2ArcIsoOfConstDetTrunc f toP (fun z => W.nu.hom.app (CommAlgCat.of k k) z)
    hquot W.constDet_trunc_surjective hP1 htorus hunip

theorem HeartReconstruction.pgl2ArcIso_hom [IsAlgClosed k] [CharZero k]
    (W : HeartReconstruction H) {P : _root_.CommHopfAlgCat.{0} k}
    (f : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ⟶ P)
    (toP : W.Pi.obj (CommAlgCat.of k k) → WithConv (P →ₐ[k] k))
    (hquot : ∀ z, ArcGroup.loopOfSourcePoint f (toP z) =
      ArcGroup.projectiveMatrixPoint k _
        (ArcGroup.projectivizeConstDet (W.nu.hom.app (CommAlgCat.of k k) z)))
    (hP1 : Limits.IsZero (ArcGroup.rationalCohomology k P 1))
    (htorus :
      letI hf := W.faithfullyFlat_of_projectiveQuotient f toP hquot
      letI := ArcGroup.adjointKernelPrimitiveComodule
        (TauCeti.CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : kˣ) (x : k ⊗[k]
          ArcGroup.Unipotent.PrimitiveFunctions k
            (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))),
        ArcGroup.rationalLoopAction k _
          (ArcGroup.Unipotent.PrimitiveFunctions k
            (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))) k
          (ArcGroup.projectiveMatrixPoint k _ (ArcGroup.constantArcDiagonal u)) x = x)
    (hunip : TauCeti.unipotentCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))) :
    (W.pgl2ArcIso f toP hquot hP1 htorus hunip).hom = f :=
  ArcGroup.pgl2ArcIsoOfConstDetTrunc_hom f toP (fun z => W.nu.hom.app (CommAlgCat.of k k) z)
    hquot W.constDet_trunc_surjective hP1 htorus hunip

/-- Induced comodule equivalence `ComoduleCat k (PGL2Arc k) ≌ ComoduleCat k P` from
`HeartReconstruction` + `KernelTriviality.pgl2ArcIsoOfConstDetTrunc`. -/
def HeartReconstruction.comoduleEquiv [IsAlgClosed k] [CharZero k]
    (W : HeartReconstruction H) {P : _root_.CommHopfAlgCat.{0} k}
    (f : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ⟶ P)
    (toP : W.Pi.obj (CommAlgCat.of k k) → WithConv (P →ₐ[k] k))
    (hquot : ∀ z, ArcGroup.loopOfSourcePoint f (toP z) =
      ArcGroup.projectiveMatrixPoint k _
        (ArcGroup.projectivizeConstDet (W.nu.hom.app (CommAlgCat.of k k) z)))
    (hP1 : Limits.IsZero (ArcGroup.rationalCohomology k P 1))
    (htorus :
      letI hf := W.faithfullyFlat_of_projectiveQuotient f toP hquot
      letI := ArcGroup.adjointKernelPrimitiveComodule
        (TauCeti.CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : kˣ) (x : k ⊗[k]
          ArcGroup.Unipotent.PrimitiveFunctions k
            (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))),
        ArcGroup.rationalLoopAction k _
          (ArcGroup.Unipotent.PrimitiveFunctions k
            (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))) k
          (ArcGroup.projectiveMatrixPoint k _ (ArcGroup.constantArcDiagonal u)) x = x)
    (hunip : TauCeti.unipotentCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))) :
    ComoduleCat.{0, 0, 0} k (ArcGroup.PGL2Arc k) ≌ ComoduleCat.{0, 0, 0} k P :=
  comoduleEquivOfHopfIso (W.pgl2ArcIso f toP hquot hP1 htorus hunip)

end HeartReconstructionTransport

end Annular

end ExoticS4
