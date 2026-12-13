module

public import ExoticS4.Lib.Annular.BoundedHeartRealization
public import ExoticS4.Lib.Annular.RealizationAdjunction
public import ExoticS4.Lib.Annular.CompactRationalTests
public import ExoticS4.Paper.AnnularComparisonAssembly
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Shift.Localization
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Functor

/-!
# Bridging bounded heart realization to graded realization and C9 comparison

This module connects the bounded Verdier descent of `BoundedHeartRealization` and
`HeartRealizationDescent` to the bigraded shift framework of `RealizationAdjunction`
and the C9 comparison assembly of `AnnularComparisonAssembly` (X 4316–4353, 4923–4929):

1. **Shift identification on `DGCat.DerivedRightModules`**:
   Endows `C.RightModule` with the cohomological shift `n ↦ C.bidegShiftFunctor n 0`,
   proves that `C.rightModuleQuasiIso` is compatible with this shift so
   `C.DerivedRightModules` carries the canonical localized `ℤ`-shift, and constructs the
   natural isomorphism `shiftFunctor C.DerivedRightModules n ≅ C.derivedBidegShift n 0`.
   Consequently, any `CommShift ℤ` functor into `C.DerivedRightModules` whose source
   shift `[1]` matches `D.coordinates.shiftCompact 1` automatically supplies
   `GradedRealizationCompat.shiftOne`.
2. **Descending twist compatibility across `BoundedHeartRealization.boundedDescend`**:
   Given a finite triangulated realization `G : K^b(H) ⥤ C.DerivedRightModules` killing
   bounded acyclics and an endofunctor `T_K` descending to `T_D` along
   `Q = DerivedCategory.Bounded.Qh H`, any homotopy-level intertwining isomorphism
   `T_K ⋙ G ≅ G ⋙ C.derivedBidegShift a b` descends uniquely to
   `T_D ⋙ boundedDescend G kill ≅ boundedDescend G kill ⋙ C.derivedBidegShift a b`.
   When `G` is braided/monoidal (`boundedDescendBraided`), tensoring with a stalk object
   whose image intertwines with `derivedBidegShift 2 (-2)` descends automatically and
   agrees with the localization descent via `boundedDescendIso_monoidal`.
3. **Discharging `GradedRealizationCompat`, `CharacterLiftsVanish`,
   `VacuumSectionComparison`, and C9**:
   Packages the comparison hypotheses in `BoundedHeartRealizationCompat` (with braided
   stalk and rational-representation constructors, plus a dg-induction variant) and wires
   them directly into `AnnularComparisonPlacement.characterLiftsVanish_of_gradedRealization`,
   `AnnularComparisonPlacement.vacuumSectionComparisonOfGradedRealization`,
   `AnnularComparisonPlacement.exists_comparison_of_gradedRealization`, and
   `AnnularComparisonPlacement.exists_comparison_of_dgAdjunction`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

/-! ### Section 1: Shift identification on `DGCat.DerivedRightModules` -/

namespace GComplex

variable {k : Type} [CommRing k]

/-- Shifting a chain map by `(a, b)` preserves and reflects quasi-isomorphisms. -/
theorem Hom.bidegShift_quasiIso_iff {A B : GComplex k} (φ : Hom A B) (a b : ℤ) :
    (φ.bidegShift a b).QuasiIso ↔ φ.QuasiIso := by
  refine ⟨fun h => ?_, fun h => φ.bidegShift_quasiIso h a b⟩
  have heq : φ.mapH =
      (B.bidegShiftHEquiv a b).toLinearMap ∘ₗ (φ.bidegShift a b).mapH ∘ₗ
        (A.bidegShiftHEquiv a b).symm.toLinearMap := by
    apply LinearMap.ext
    intro ξ
    have hmap := φ.bidegShift_mapH a b ((A.bidegShiftHEquiv a b).symm ξ)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using hmap.symm
  change Function.Bijective φ.mapH
  rw [heq]
  exact (B.bidegShiftHEquiv a b).bijective.comp
    (h.comp (A.bidegShiftHEquiv a b).symm.bijective)

end GComplex

namespace DGCat

variable {k : Type} [CommRing k]

/-- The underlying linear map of `eqToHom` between equal cohomological shifts of a right
dg module is the identity. -/
theorem bidegShift_eqToHom_f {C : DGCat k} {a a' : ℤ} (ha : a = a')
    (M : C.RightModule) (c : C.Obj) (y : (M.obj c).V) :
    (((eqToHom (show (C.bidegShiftFunctor a 0).obj M = (C.bidegShiftFunctor a' 0).obj M by
      rw [ha])).app c).f y) = y := by
  subst ha
  rfl

/-- Two morphisms of right dg modules over a commutative ring are equal if their
underlying linear maps agree at every object. -/
theorem RightModule.Hom.ext_f {C : DGCat k} {M N : C.RightModule} {f g : M.Hom N}
    (h : ∀ (c : C.Obj) (y : (M.obj c).V), (f.app c).f y = (g.app c).f y) : f = g := by
  cases f
  cases g
  congr 1
  funext c
  exact GComplex.Hom.ext (LinearMap.ext (h c))

/-- Canonical cohomological `ℤ`-shift on right dg modules given by `bidegShiftFunctor n 0`,
matching the cohomological sign convention `(M[n])^h = M^{h+n}` with differential
`(-1)^n d` (X 3865–3871, 4325–4329). -/
instance rightModuleHasShift (C : DGCat k) : HasShift C.RightModule ℤ :=
  hasShiftMk C.RightModule ℤ
    { F := fun n => C.bidegShiftFunctor n 0
      zero := C.bidegShiftZeroIso
      add := fun m n => (C.bidegShiftCompIso m 0 n 0).symm
      assoc_hom_app := fun m₁ m₂ m₃ M =>
        RightModule.Hom.ext_f fun c y =>
          (bidegShift_eqToHom_f (add_assoc m₁ m₂ m₃) M c y).symm
      zero_add_hom_app := fun n M =>
        RightModule.Hom.ext_f fun c y =>
          (bidegShift_eqToHom_f (zero_add n) M c y).symm
      add_zero_hom_app := fun n M =>
        RightModule.Hom.ext_f fun c y =>
          (bidegShift_eqToHom_f (add_zero n) M c y).symm }

/-- Objectwise quasi-isomorphisms of right dg modules are invariant under cohomological
shifts, endowing `C.DerivedRightModules` with the localized `ℤ`-shift. -/
instance rightModuleQuasiIso_isCompatibleWithShift (C : DGCat k) :
    C.rightModuleQuasiIso.IsCompatibleWithShift ℤ where
  condition n := by
    ext M N f
    exact forall_congr' fun c => GComplex.Hom.bidegShift_quasiIso_iff (f.app c) n 0

/-- The localized cohomological shift `shiftFunctor C.DerivedRightModules n` is canonically
naturally isomorphic to `C.derivedBidegShift n 0` (X 3865–3871, 4325–4329). -/
def derivedShiftIsoBidegShift (C : DGCat k) (n : ℤ) :
    shiftFunctor C.DerivedRightModules n ≅ C.derivedBidegShift n 0 :=
  let Q := C.rightModuleQuasiIso.Q
  letI : Localization.Lifting Q C.rightModuleQuasiIso
      (C.bidegShiftFunctor n 0 ⋙ Q) (shiftFunctor C.DerivedRightModules n) :=
    ⟨(Q.commShiftIso n).symm⟩
  letI : Localization.Lifting Q C.rightModuleQuasiIso
      (C.bidegShiftFunctor n 0 ⋙ Q) (C.derivedBidegShift n 0) :=
    ⟨C.derivedBidegShiftFac n 0⟩
  Localization.liftNatIso Q C.rightModuleQuasiIso
    (C.bidegShiftFunctor n 0 ⋙ Q) (C.bidegShiftFunctor n 0 ⋙ Q)
    (shiftFunctor C.DerivedRightModules n) (C.derivedBidegShift n 0)
    (Iso.refl _)

/-- Evaluation of `derivedShiftIsoBidegShift` on objects in the image of localization. -/
theorem derivedShiftIsoBidegShift_hom_app_Q (C : DGCat k) (n : ℤ) (M : C.RightModule) :
    (C.derivedShiftIsoBidegShift n).hom.app (C.rightModuleQuasiIso.Q.obj M) =
      (C.rightModuleQuasiIso.Q.commShiftIso n).inv.app M ≫
        (C.derivedBidegShiftFac n 0).inv.app M := by
  simp [derivedShiftIsoBidegShift]

/-- Any `CommShift ℤ` functor `F : A ⥤ C.DerivedRightModules` intertwines the source shift
`shiftFunctor A n` with `C.derivedBidegShift n 0` for every `n : ℤ` (X 4325–4329). -/
def commShiftToBidegShift {C : DGCat k} {A : Type*} [Category* A] [HasShift A ℤ]
    (F : A ⥤ C.DerivedRightModules) [F.CommShift ℤ] (n : ℤ) :
    shiftFunctor A n ⋙ F ≅ F ⋙ C.derivedBidegShift n 0 :=
  F.commShiftIso n ≪≫ Functor.isoWhiskerLeft F (C.derivedShiftIsoBidegShift n)

end DGCat

/-! ### Section 2: Automatic `shiftOne` and canonical `compactToBounded` embedding -/

namespace Annular

variable {k : Type} [Field k]

/-- The hand-built shift `B.shiftCompact n` agrees canonically with Mathlib's subcategory
shift `shiftFunctor B.Compact n` for every `n : ℤ`. -/
def GradedArcCoordinates.shiftCompactIsoShiftFunctor (B : GradedArcCoordinates k) (n : ℤ) :
    B.shiftCompact n ≅ shiftFunctor B.Compact n :=
  ((ObjectProperty.fullyFaithfulι B.boundedFinite).whiskeringRight _).preimageIso
    (ObjectProperty.liftCompιIso B.boundedFinite _ _ ≪≫
      ((ObjectProperty.ι B.boundedFinite).commShiftIso n).symm)

/-- Any `CommShift ℤ` functor `F : A ⥤ C.DerivedRightModules` through which `D.L` factors
via `E : D.coordinates.Compact ⥤ A` intertwining `shiftCompact 1` with `shiftFunctor A 1`
automatically supplies the `shiftOne` field of `GradedRealizationCompat D`
(X 4325–4329). -/
def shiftOneOfCommShift {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)
    {A : Type*} [Category* A] [HasShift A ℤ]
    (E : D.coordinates.Compact ⥤ A) (F : A ⥤ C.DerivedRightModules) [F.CommShift ℤ]
    (factor : D.L ≅ E ⋙ F)
    (shiftE : D.coordinates.shiftCompact 1 ⋙ E ≅ E ⋙ shiftFunctor A 1) :
    D.coordinates.shiftCompact 1 ⋙ D.L ≅ D.L ⋙ C.derivedBidegShift 1 0 :=
  Functor.isoWhiskerLeft (D.coordinates.shiftCompact 1) factor ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight shiftE F ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft E (DGCat.commShiftToBidegShift F 1) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight factor.symm (C.derivedBidegShift 1 0)

/-- If `D.L` itself commutes with `ℤ`-shifts on `D.coordinates.Compact`, it automatically
satisfies the `shiftOne` compatibility of `GradedRealizationCompat D`. -/
def shiftOneOfDirectCommShift {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)
    [D.L.CommShift ℤ] :
    D.coordinates.shiftCompact 1 ⋙ D.L ≅ D.L ⋙ C.derivedBidegShift 1 0 :=
  Functor.isoWhiskerRight (D.coordinates.shiftCompactIsoShiftFunctor 1) D.L ≪≫
    DGCat.commShiftToBidegShift D.L 1

/-- Canonical full embedding of `B.Compact` into the bounded derived category
`DerivedCategory.Bounded B.Rep`. -/
abbrev GradedArcCoordinates.compactToBounded (B : GradedArcCoordinates k) :
    B.Compact ⥤ DerivedCategory.Bounded B.Rep :=
  (DerivedCategory.TStructure.t (C := B.Rep)).bounded.lift
    (ObjectProperty.ι B.boundedFinite)
    (fun X => let ⟨⟨lo, hi, hlo, hhi⟩, _⟩ := X.property; ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩)

/-- The bounded finite inclusion preserves the canonical cohomological shift
(X 4316–4332). -/
instance GradedArcCoordinates.compactToBoundedCommShift (B : GradedArcCoordinates k) :
    B.compactToBounded.CommShift ℤ := by
  infer_instance

/-- The bounded finite inclusion preserves distinguished triangles
(X 4316–4332). -/
instance GradedArcCoordinates.compactToBounded_isTriangulated (B : GradedArcCoordinates k) :
    B.compactToBounded.IsTriangulated := by
  infer_instance

/-- The canonical embedding `compactToBounded` intertwines `shiftCompact n` with
`shiftFunctor (DerivedCategory.Bounded B.Rep) n` for every `n : ℤ`. -/
def GradedArcCoordinates.compactToBoundedShiftIso (B : GradedArcCoordinates k) (n : ℤ) :
    B.shiftCompact n ⋙ B.compactToBounded ≅
      B.compactToBounded ⋙ shiftFunctor (DerivedCategory.Bounded B.Rep) n :=
  ((DerivedCategory.TStructure.t (C := B.Rep)).bounded.fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (B.shiftCompact n)
        ((DerivedCategory.TStructure.t (C := B.Rep)).bounded.liftCompιIso _ _) ≪≫
      ObjectProperty.liftCompιIso B.boundedFinite _ _ ≪≫
      Functor.isoWhiskerRight
        ((DerivedCategory.TStructure.t (C := B.Rep)).bounded.liftCompιIso _ _).symm
        (shiftFunctor (DerivedCategory B.Rep) n) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft B.compactToBounded
        (DerivedCategory.Bounded.ι.commShiftIso n).symm ≪≫
      (Functor.associator _ _ _).symm)

/-- The canonical embedding `compactToBounded` intertwines `twistCompact q` with
`(B.characterTwistRep q).mapBoundedDerivedCategory` for every `q : ℤ`. -/
def GradedArcCoordinates.compactToBoundedTwistIso (B : GradedArcCoordinates k) (q : ℤ) :
    B.twistCompact q ⋙ B.compactToBounded ≅
      B.compactToBounded ⋙ (B.characterTwistRep q).mapBoundedDerivedCategory :=
  ((DerivedCategory.TStructure.t (C := B.Rep)).bounded.fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (B.twistCompact q)
        ((DerivedCategory.TStructure.t (C := B.Rep)).bounded.liftCompιIso _ _) ≪≫
      ObjectProperty.liftCompιIso B.boundedFinite _ _ ≪≫
      Functor.isoWhiskerRight
        ((DerivedCategory.TStructure.t (C := B.Rep)).bounded.liftCompιIso _ _).symm
        (B.characterTwist q) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft B.compactToBounded
        (B.characterTwistRep q).mapBoundedDerivedCategoryCompιIso.symm ≪≫
      (Functor.associator _ _ _).symm)

/-- An exact functor between abelian categories induces bounded homotopy and bounded derived
functors intertwining the bounded localization functor `Qh`. -/
def mapBoundedDerivedCategoryFactorsh
    {H₁ H₂ : Type*} [Category* H₁] [Abelian H₁] [HasDerivedCategory H₁]
    [Category* H₂] [Abelian H₂] [HasDerivedCategory H₂]
    (T : H₁ ⥤ H₂) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] :
    TauCeti.DerivedCategory.Bounded.Qh H₁ ⋙ T.mapBoundedDerivedCategory ≅
      T.mapHomotopyCategoryBounded ⋙ TauCeti.DerivedCategory.Bounded.Qh H₂ :=
  ((DerivedCategory.TStructure.t (C := H₂)).bounded.fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (TauCeti.DerivedCategory.Bounded.Qh H₁)
        T.mapBoundedDerivedCategoryCompιIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (TauCeti.DerivedCategory.Bounded.QhCompιIsoιCompQh H₁)
        T.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (TauCeti.HomotopyCategory.Bounded.ι H₁)
        T.mapDerivedCategoryFactorsh ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight T.mapHomotopyCategoryBoundedCompι.symm DerivedCategory.Qh ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft T.mapHomotopyCategoryBounded
        (TauCeti.DerivedCategory.Bounded.QhCompιIsoιCompQh H₂).symm ≪≫
      (Functor.associator _ _ _).symm)

/-! ### Section 3: Descending twist compatibility across `BoundedHeartRealization.boundedDescend` -/

namespace HeartRealization

section GeneralDescent

variable {H E : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
  [Category* E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

local notation "Acyclic" => TauCeti.HomotopyCategory.Bounded.subcategoryAcyclic H
local notation "Q" => TauCeti.DerivedCategory.Bounded.Qh H

omit [HasDerivedCategory H] in
/-- If a finite triangulated realization `G` kills a generating family `tests` whose
triangulated envelope contains all bounded acyclics, then `G` kills all bounded acyclics
(X 4320–4324). -/
theorem killAcyclic_of_triangEnvelope
    (G : TauCeti.HomotopyCategory.Bounded H ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]
    (tests : ObjectProperty (TauCeti.HomotopyCategory.Bounded H))
    (hgen : ∀ K, Acyclic K → tests.triangEnvelope K)
    (killTests : ∀ K, tests K → IsZero (G.obj K)) :
    ∀ K, Acyclic K → IsZero (G.obj K) :=
  fun K hK => isZero_of_triangEnvelope G tests killTests (hgen K hK)

variable (G : TauCeti.HomotopyCategory.Bounded H ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]

/-- Any homotopy-level intertwining isomorphism `T_K ⋙ G ≅ G ⋙ S` descends along the
bounded localization `Q = DerivedCategory.Bounded.Qh H` to an intertwining isomorphism
`T_D ⋙ boundedDescend G kill ≅ boundedDescend G kill ⋙ S` whenever `T_K` descends to `T_D`
(X 4320–4329). -/
def boundedDescendIntertwineIso
    (kill : ∀ K, Acyclic K → IsZero (G.obj K))
    (T_K : TauCeti.HomotopyCategory.Bounded H ⥤ TauCeti.HomotopyCategory.Bounded H)
    (T_D : DerivedCategory.Bounded H ⥤ DerivedCategory.Bounded H)
    (eT : Q ⋙ T_D ≅ T_K ⋙ Q) (S : E ⥤ E)
    (α : T_K ⋙ G ≅ G ⋙ S) :
    T_D ⋙ boundedDescend G kill ≅ boundedDescend G kill ⋙ S := by
  let F := boundedDescend G kill
  let eF : Q ⋙ F ≅ G := boundedDescendIso G kill
  letI : Localization.Lifting Q (Acyclic).trW (T_K ⋙ G) (T_D ⋙ F) :=
    ⟨(Functor.associator Q T_D F).symm ≪≫
      Functor.isoWhiskerRight eT F ≪≫
      Functor.associator T_K Q F ≪≫
      Functor.isoWhiskerLeft T_K eF⟩
  letI : Localization.Lifting Q (Acyclic).trW (G ⋙ S) (F ⋙ S) :=
    ⟨(Functor.associator Q F S).symm ≪≫ Functor.isoWhiskerRight eF S⟩
  exact Localization.liftNatIso Q (Acyclic).trW (T_K ⋙ G) (G ⋙ S) (T_D ⋙ F) (F ⋙ S) α

/-- Explicit formula for `boundedDescendIntertwineIso` on objects in the image of `Qh H`. -/
theorem boundedDescendIntertwineIso_hom_app
    (kill : ∀ K, Acyclic K → IsZero (G.obj K))
    (T_K : TauCeti.HomotopyCategory.Bounded H ⥤ TauCeti.HomotopyCategory.Bounded H)
    (T_D : DerivedCategory.Bounded H ⥤ DerivedCategory.Bounded H)
    (eT : Q ⋙ T_D ≅ T_K ⋙ Q) (S : E ⥤ E)
    (α : T_K ⋙ G ≅ G ⋙ S) (X : TauCeti.HomotopyCategory.Bounded H) :
    (boundedDescendIntertwineIso G kill T_K T_D eT S α).hom.app ((Q).obj X) =
      (boundedDescend G kill).map (eT.hom.app X) ≫
        (boundedDescendIso G kill).hom.app (T_K.obj X) ≫
        α.hom.app X ≫
        S.map ((boundedDescendIso G kill).inv.app X) := by
  simp [boundedDescendIntertwineIso]

/-- Uniqueness of the descended intertwining isomorphism: any isomorphism
`β : T_D ⋙ boundedDescend G kill ≅ boundedDescend G kill ⋙ S` matching `α` on `Q.obj X`
equals `boundedDescendIntertwineIso G kill T_K T_D eT S α`. -/
theorem boundedDescendIntertwineIso_unique
    (kill : ∀ K, Acyclic K → IsZero (G.obj K))
    (T_K : TauCeti.HomotopyCategory.Bounded H ⥤ TauCeti.HomotopyCategory.Bounded H)
    (T_D : DerivedCategory.Bounded H ⥤ DerivedCategory.Bounded H)
    (eT : Q ⋙ T_D ≅ T_K ⋙ Q) (S : E ⥤ E)
    (α : T_K ⋙ G ≅ G ⋙ S)
    (β : T_D ⋙ boundedDescend G kill ≅ boundedDescend G kill ⋙ S)
    (hβ : ∀ X : TauCeti.HomotopyCategory.Bounded H,
      β.hom.app ((Q).obj X) =
        (boundedDescend G kill).map (eT.hom.app X) ≫
          (boundedDescendIso G kill).hom.app (T_K.obj X) ≫
          α.hom.app X ≫
          S.map ((boundedDescendIso G kill).inv.app X)) :
    β = boundedDescendIntertwineIso G kill T_K T_D eT S α := by
  ext1
  apply Localization.natTrans_ext Q (Acyclic).trW
  intro X
  exact (hβ X).trans (boundedDescendIntertwineIso_hom_app G kill T_K T_D eT S α X).symm

end GeneralDescent

section DerivedRightModulesDescent

variable {k : Type} [CommRing k] {C : DGCat k}
  {H : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
  [HasZeroObject C.DerivedRightModules] [Preadditive C.DerivedRightModules]
  [∀ n : ℤ, (shiftFunctor C.DerivedRightModules n).Additive]
  [Pretriangulated C.DerivedRightModules]

local notation "Acyclic" => TauCeti.HomotopyCategory.Bounded.subcategoryAcyclic H
local notation "Q" => TauCeti.DerivedCategory.Bounded.Qh H

variable (G : TauCeti.HomotopyCategory.Bounded H ⥤ C.DerivedRightModules)
  [G.CommShift ℤ] [G.IsTriangulated]

/-- A homotopy-level bigraded shift intertwining `T_K ⋙ G ≅ G ⋙ C.derivedBidegShift a b`
descends uniquely along `Q = DerivedCategory.Bounded.Qh H` to
`T_D ⋙ boundedDescend G kill ≅ boundedDescend G kill ⋙ C.derivedBidegShift a b`
(X 4320–4329). -/
def boundedDescendBidegShiftIso
    (kill : ∀ K, Acyclic K → IsZero (G.obj K))
    (T_K : TauCeti.HomotopyCategory.Bounded H ⥤ TauCeti.HomotopyCategory.Bounded H)
    (T_D : DerivedCategory.Bounded H ⥤ DerivedCategory.Bounded H)
    (eT : Q ⋙ T_D ≅ T_K ⋙ Q) (a b : ℤ)
    (α : T_K ⋙ G ≅ G ⋙ C.derivedBidegShift a b) :
    T_D ⋙ boundedDescend G kill ≅ boundedDescend G kill ⋙ C.derivedBidegShift a b :=
  boundedDescendIntertwineIso G kill T_K T_D eT (C.derivedBidegShift a b) α

/-- The descended realization `boundedDescend G kill` automatically intertwines cohomological
shift `shiftFunctor (DerivedCategory.Bounded H) n` with `C.derivedBidegShift n 0`
(X 4325–4329). -/
def boundedDescendShiftIso (kill : ∀ K, Acyclic K → IsZero (G.obj K)) (n : ℤ) :
    shiftFunctor (DerivedCategory.Bounded H) n ⋙ boundedDescend G kill ≅
      boundedDescend G kill ⋙ C.derivedBidegShift n 0 :=
  DGCat.commShiftToBidegShift (boundedDescend G kill) n

end DerivedRightModulesDescent

section BraidedStalk

/-- An isomorphism `X ≅ Y` in a monoidal category induces a natural isomorphism
`tensorLeft X ≅ tensorLeft Y`. -/
def monoidalTensorLeftIso {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C} (e : X ≅ Y) :
    tensorLeft X ≅ tensorLeft Y :=
  NatIso.ofComponents (fun Z => whiskerRightIso e Z)
    (fun f => MonoidalCategory.whisker_exchange e.hom f)

/-- A monoidal functor intertwines left tensoring with `L` and left tensoring with `F.obj L`. -/
def monoidalTensorLeftIntertwine {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [MonoidalCategory C₁] [MonoidalCategory C₂]
    (F : C₁ ⥤ C₂) [F.Monoidal] (L : C₁) :
    tensorLeft L ⋙ F ≅ F ⋙ tensorLeft (F.obj L) :=
  NatIso.ofComponents
    (fun X => (Functor.Monoidal.μIso F L X).symm)
    (fun f => by
      change F.map (L ◁ f) ≫ (Functor.Monoidal.μIso F L _).inv =
        (Functor.Monoidal.μIso F L _).inv ≫ (F.obj L ◁ F.map f)
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (Functor.LaxMonoidal.μ_natural_right F L f).symm)

/-- A monoidal functor also intertwines right tensoring with `L` and right tensoring with
`F.obj L`. -/
def monoidalTensorRightIntertwine {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [MonoidalCategory C₁] [MonoidalCategory C₂]
    (F : C₁ ⥤ C₂) [F.Monoidal] (L : C₁) :
    tensorRight L ⋙ F ≅ F ⋙ tensorRight (F.obj L) :=
  NatIso.ofComponents
    (fun X => (Functor.Monoidal.μIso F X L).symm)
    (fun f => by
      change F.map (f ▷ L) ≫ (Functor.Monoidal.μIso F _ L).inv =
        (Functor.Monoidal.μIso F _ L).inv ≫ (F.map f ▷ F.obj L)
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (Functor.LaxMonoidal.μ_natural_left F f L).symm)

variable {k : Type} [CommRing k] {C : DGCat k}
  {H : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
  [HasZeroObject C.DerivedRightModules] [Preadditive C.DerivedRightModules]
  [∀ n : ℤ, (shiftFunctor C.DerivedRightModules n).Additive]
  [Pretriangulated C.DerivedRightModules]
  [MonoidalCategory (TauCeti.HomotopyCategory.Bounded H)]
  [BraidedCategory (TauCeti.HomotopyCategory.Bounded H)]
  [MonoidalCategory (DerivedCategory.Bounded H)]
  [BraidedCategory (DerivedCategory.Bounded H)]
  [MonoidalCategory C.DerivedRightModules]
  [BraidedCategory C.DerivedRightModules]
  [Functor.Braided (TauCeti.DerivedCategory.Bounded.Qh H)]

local notation "Acyclic" => TauCeti.HomotopyCategory.Bounded.subcategoryAcyclic H
local notation "Q" => TauCeti.DerivedCategory.Bounded.Qh H

/-- For any heart object `L_H : H` placed in degree `d`, left tensoring with the bounded
homotopy stalk descends along the braided localization `Qh H` to left tensoring with the
bounded derived stalk (X 4323–4329). -/
def qhTensorLeftSingleIso (d : ℤ) (L_H : H) :
    Q ⋙ tensorLeft ((TauCeti.DerivedCategory.Bounded.singleFunctor H d).obj L_H) ≅
      tensorLeft ((TauCeti.HomotopyCategory.Bounded.singleFunctor H d).obj L_H) ⋙ Q :=
  let L_K := (TauCeti.HomotopyCategory.Bounded.singleFunctor H d).obj L_H
  let L_D := (TauCeti.DerivedCategory.Bounded.singleFunctor H d).obj L_H
  let eL : (Q).obj L_K ≅ L_D :=
    (TauCeti.DerivedCategory.Bounded.singleFunctorCompQhIso H d).app L_H
  Functor.isoWhiskerLeft Q (monoidalTensorLeftIso eL.symm) ≪≫
    (monoidalTensorLeftIntertwine Q L_K).symm

variable (G : TauCeti.HomotopyCategory.Bounded H ⥤ C.DerivedRightModules)
  [G.CommShift ℤ] [G.IsTriangulated] [Functor.Braided G]

/-- For a braided finite realization `G` (`boundedDescendBraided`), if left tensoring with
the realized stalk `G.obj (singleFunctor H d |>.obj L_H)` intertwines with
`C.derivedBidegShift a b`, then left tensoring with the derived stalk on `D^b(H)`
automatically intertwines `boundedDescend G kill` with `C.derivedBidegShift a b`
(X 4323–4329). -/
def boundedDescendBraidedStalkTwistIso
    (kill : ∀ K, Acyclic K → IsZero (G.obj K))
    (d a b : ℤ) (L_H : H)
    (hShift : tensorLeft (G.obj ((TauCeti.HomotopyCategory.Bounded.singleFunctor H d).obj L_H)) ≅
      C.derivedBidegShift a b) :
    tensorLeft ((TauCeti.DerivedCategory.Bounded.singleFunctor H d).obj L_H) ⋙
        boundedDescend G kill ≅
      boundedDescend G kill ⋙ C.derivedBidegShift a b := by
  letI : (boundedDescend G kill).Monoidal :=
    Localization.Monoidal.functorMonoidalOfComp Q (Acyclic).trW
      (descend Acyclic G Q kill) G
  letI : (boundedDescend G kill).Braided := boundedDescendBraided G kill
  let L_D := (TauCeti.DerivedCategory.Bounded.singleFunctor H d).obj L_H
  let eSingle : (boundedDescend G kill).obj L_D ≅
      G.obj ((TauCeti.HomotopyCategory.Bounded.singleFunctor H d).obj L_H) :=
    (boundedDescendSingleIso G kill d).app L_H
  exact monoidalTensorLeftIntertwine (boundedDescend G kill) L_D ≪≫
    Functor.isoWhiskerLeft (boundedDescend G kill) (monoidalTensorLeftIso eSingle ≪≫ hShift)

/-- Specialization of `boundedDescendBraidedStalkTwistIso` when the realized degree-zero
stalk is isomorphic to `one[2]⟨-2⟩` and left tensoring with `one[2]⟨-2⟩` acts as
`derivedBidegShift 2 (-2)` (X 3868–3871, 4325–4329). -/
def boundedDescendBraidedStalkTwistIsoOfUnitShift
    (kill : ∀ K, Acyclic K → IsZero (G.obj K))
    {one : C.Obj} (L_H : H)
    (hObj : G.obj ((TauCeti.HomotopyCategory.Bounded.singleFunctor H 0).obj L_H) ≅
      C.bidegShiftedRepresentable one 2 (-2))
    (hTensor : tensorLeft (C.bidegShiftedRepresentable one 2 (-2)) ≅
      C.derivedBidegShift 2 (-2)) :
    tensorLeft ((TauCeti.DerivedCategory.Bounded.singleFunctor H 0).obj L_H) ⋙
        boundedDescend G kill ≅
      boundedDescend G kill ⋙ C.derivedBidegShift 2 (-2) :=
  boundedDescendBraidedStalkTwistIso G kill 0 2 (-2) L_H (monoidalTensorLeftIso hObj ≪≫ hTensor)

/-- Coherence between monoidal descent (`boundedDescendBraided`, `boundedDescendIso_monoidal`)
and localization descent (`boundedDescendBidegShiftIso`): the stalk twist isomorphism
obtained from the braided monoidal structure equals the unique localization descent of the
homotopy-level tensor intertwining (X 4323–4329). -/
theorem boundedDescendBraidedStalkTwistIso_eq_descend
    (kill : ∀ K, Acyclic K → IsZero (G.obj K))
    (d a b : ℤ) (L_H : H)
    (hShift : tensorLeft (G.obj ((TauCeti.HomotopyCategory.Bounded.singleFunctor H d).obj L_H)) ≅
      C.derivedBidegShift a b) :
    let L_K := (TauCeti.HomotopyCategory.Bounded.singleFunctor H d).obj L_H
    let α : tensorLeft L_K ⋙ G ≅ G ⋙ C.derivedBidegShift a b :=
      monoidalTensorLeftIntertwine G L_K ≪≫ Functor.isoWhiskerLeft G hShift
    boundedDescendBraidedStalkTwistIso G kill d a b L_H hShift =
      boundedDescendBidegShiftIso G kill (tensorLeft L_K)
        (tensorLeft ((TauCeti.DerivedCategory.Bounded.singleFunctor H d).obj L_H))
        (qhTensorLeftSingleIso d L_H) a b α := by
  let : (boundedDescend G kill).Monoidal :=
    Localization.Monoidal.functorMonoidalOfComp Q (Acyclic).trW
      (descend Acyclic G Q kill) G
  have : (boundedDescendIso G kill).hom.IsMonoidal := boundedDescendIso_monoidal G kill
  let F := boundedDescend G kill
  let eF := boundedDescendIso G kill
  let L_K := (TauCeti.HomotopyCategory.Bounded.singleFunctor H d).obj L_H
  let L_D := (TauCeti.DerivedCategory.Bounded.singleFunctor H d).obj L_H
  let eL : (Q).obj L_K ≅ L_D :=
    (TauCeti.DerivedCategory.Bounded.singleFunctorCompQhIso H d).app L_H
  let α : tensorLeft L_K ⋙ G ≅ G ⋙ C.derivedBidegShift a b :=
    monoidalTensorLeftIntertwine G L_K ≪≫ Functor.isoWhiskerLeft G hShift
  apply boundedDescendIntertwineIso_unique G kill (tensorLeft L_K) (tensorLeft L_D)
    (qhTensorLeftSingleIso d L_H) (C.derivedBidegShift a b) α
  intro X
  have hmon : Functor.LaxMonoidal.μ (Q ⋙ F) L_K X ≫ eF.hom.app (L_K ⊗ X) =
      (eF.hom.app L_K ⊗ₘ eF.hom.app X) ≫ Functor.LaxMonoidal.μ G L_K X :=
    NatTrans.IsMonoidal.tensor (τ := eF.hom) L_K X
  have hcompμ : Functor.LaxMonoidal.μ (Q ⋙ F) L_K X =
      Functor.LaxMonoidal.μ F ((Q).obj L_K) ((Q).obj X) ≫
        F.map (Functor.LaxMonoidal.μ Q L_K X) :=
    Functor.LaxMonoidal.comp_μ Q F L_K X
  rw [hcompμ, Category.assoc] at hmon
  have hμinv :
      F.map (Functor.LaxMonoidal.μ Q L_K X) ≫ eF.hom.app (L_K ⊗ X) ≫
          (Functor.Monoidal.μIso G L_K X).inv =
        (Functor.Monoidal.μIso F ((Q).obj L_K) ((Q).obj X)).inv ≫
          (eF.hom.app L_K ⊗ₘ eF.hom.app X) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq]
    simpa [Functor.Monoidal.μIso, Category.assoc] using hmon
  have hnatL :
      (Functor.Monoidal.μIso F L_D ((Q).obj X)).inv ≫ (F.map eL.inv ▷ F.obj ((Q).obj X)) =
        F.map (eL.inv ▷ (Q).obj X) ≫ (Functor.Monoidal.μIso F ((Q).obj L_K) ((Q).obj X)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact Functor.LaxMonoidal.μ_natural_left F eL.inv ((Q).obj X)
  have hten :
      (eF.hom.app L_K ⊗ₘ eF.hom.app X) ≫ (G.obj L_K ◁ eF.inv.app X) =
        eF.hom.app L_K ▷ F.obj ((Q).obj X) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id_app, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rfl
  have hnatShift :
      (G.obj L_K ◁ eF.inv.app X) ≫ hShift.hom.app (F.obj ((Q).obj X)) =
        hShift.hom.app (G.obj X) ≫ (C.derivedBidegShift a b).map (eF.inv.app X) :=
    hShift.hom.naturality (eF.inv.app X)
  have hstep :
      (Functor.Monoidal.μIso F L_D ((Q).obj X)).inv ≫
          ((F.map eL.inv ≫ eF.hom.app L_K) ▷ F.obj ((Q).obj X)) =
        F.map (eL.inv ▷ (Q).obj X) ≫ F.map (Functor.LaxMonoidal.μ Q L_K X) ≫
          eF.hom.app (L_K ⊗ X) ≫ (Functor.Monoidal.μIso G L_K X).inv ≫
          (G.obj L_K ◁ eF.inv.app X) := by
    rw [MonoidalCategory.comp_whiskerRight, ← Category.assoc, hnatL, Category.assoc,
      ← hten, ← Category.assoc ((Functor.Monoidal.μIso F ((Q).obj L_K) ((Q).obj X)).inv), ← hμinv]
    simp only [Category.assoc]
  have hcomp :
      (boundedDescendBraidedStalkTwistIso G kill d a b L_H hShift).hom.app ((Q).obj X) =
        (Functor.Monoidal.μIso F L_D ((Q).obj X)).inv ≫
          ((F.map eL.inv ≫ eF.hom.app L_K) ▷ F.obj ((Q).obj X)) ≫
          hShift.hom.app (F.obj ((Q).obj X)) := by
    simp [boundedDescendBraidedStalkTwistIso, monoidalTensorLeftIntertwine,
      boundedDescendSingleIso, monoidalTensorLeftIso, F, eF, L_D, L_K, eL, Category.assoc]
  rw [hcomp, ← Category.assoc, hstep]
  simp only [qhTensorLeftSingleIso, monoidalTensorLeftIntertwine, monoidalTensorLeftIso, α,
    Functor.comp_obj, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
    whiskerRightIso_hom, Functor.map_comp, Category.assoc]
  rw [← hnatShift]
  rfl

/-- Right-tensor variant of `boundedDescendBraidedStalkTwistIso` using the braiding on
`DerivedCategory.Bounded H`. -/
def boundedDescendBraidedStalkRightTwistIso
    (kill : ∀ K, Acyclic K → IsZero (G.obj K))
    (d a b : ℤ) (L_H : H)
    (hShift : tensorLeft (G.obj ((TauCeti.HomotopyCategory.Bounded.singleFunctor H d).obj L_H)) ≅
      C.derivedBidegShift a b) :
    tensorRight ((TauCeti.DerivedCategory.Bounded.singleFunctor H d).obj L_H) ⋙
        boundedDescend G kill ≅
      boundedDescend G kill ⋙ C.derivedBidegShift a b :=
  let L_D := (TauCeti.DerivedCategory.Bounded.singleFunctor H d).obj L_H
  let swap : tensorRight L_D ≅ tensorLeft L_D :=
    NatIso.ofComponents (fun X => β_ X L_D)
      (fun f => braiding_naturality_left f L_D)
  Functor.isoWhiskerRight swap (boundedDescend G kill) ≪≫
    boundedDescendBraidedStalkTwistIso G kill d a b L_H hShift

end BraidedStalk

end HeartRealization

/-! ### Section 4: Packaging `BoundedHeartRealizationCompat` and DG induction -/

section BoundedComparison

variable {k : Type} [Field k] {C : DGCat k} {one : C.Obj}

/-- Packaging the bounded heart realization comparison for a `DefectRealization C one`:
`D.L` factors through the bounded Verdier descent `boundedDescend G kill` of a finite
triangulated realization `G : K^b(H) ⥤ C.DerivedRightModules` killing bounded acyclics,
with the weight-`1` twist descending from a homotopy-level endofunctor `T_K` intertwining
with `C.derivedBidegShift 2 (-2)` (X 4316–4353, 4923–4929). -/
structure BoundedHeartRealizationCompat (D : DefectRealization C one)
    (H : Type*) [Category* H] [Abelian H] [HasDerivedCategory H]
    [HasZeroObject C.DerivedRightModules] [Preadditive C.DerivedRightModules]
    [∀ n : ℤ, (shiftFunctor C.DerivedRightModules n).Additive]
    [Pretriangulated C.DerivedRightModules] where
  /-- The finite realization on the bounded homotopy category of the abelian heart. -/
  G : TauCeti.HomotopyCategory.Bounded H ⥤ C.DerivedRightModules
  [commShiftG : G.CommShift ℤ]
  [triangulatedG : G.IsTriangulated]
  /-- Vanishing of `G` on bounded acyclic complexes. -/
  kill : ∀ K, TauCeti.HomotopyCategory.Bounded.subcategoryAcyclic H K → IsZero (G.obj K)
  /-- Homotopy-level rotation-twist endofunctor on `K^b(H)`. -/
  twistK : TauCeti.HomotopyCategory.Bounded H ⥤ TauCeti.HomotopyCategory.Bounded H
  /-- Derived rotation-twist endofunctor on `D^b(H)`. -/
  twistD : DerivedCategory.Bounded H ⥤ DerivedCategory.Bounded H
  /-- Descent identification of `twistD` from `twistK` along `Qh H`. -/
  twistDescend : TauCeti.DerivedCategory.Bounded.Qh H ⋙ twistD ≅
    twistK ⋙ TauCeti.DerivedCategory.Bounded.Qh H
  /-- Homotopy-level intertwining of `twistK` with the `(2, -2)` bigraded shift. -/
  twistHomotopy : twistK ⋙ G ≅ G ⋙ C.derivedBidegShift 2 (-2)
  /-- Comparison functor from `D.coordinates.Compact` to `D^b(H)`. -/
  E : D.coordinates.Compact ⥤ DerivedCategory.Bounded H
  [commShiftE : E.CommShift ℤ]
  [triangulatedE : E.IsTriangulated]
  /-- Factorization of `D.L` through the descended heart realization. -/
  factor : D.L ≅ E ⋙ HeartRealization.boundedDescend G kill
  /-- Compatibility of `E` with the weight-`1` rotation twist. -/
  twistE : D.coordinates.twistCompact 1 ⋙ E ≅ E ⋙ twistD

attribute [instance] BoundedHeartRealizationCompat.commShiftG
  BoundedHeartRealizationCompat.triangulatedG BoundedHeartRealizationCompat.commShiftE
  BoundedHeartRealizationCompat.triangulatedE

namespace BoundedHeartRealizationCompat

variable {D : DefectRealization C one}
  {H : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
  [HasZeroObject C.DerivedRightModules] [Preadditive C.DerivedRightModules]
  [∀ n : ℤ, (shiftFunctor C.DerivedRightModules n).Additive]
  [Pretriangulated C.DerivedRightModules]

/-- Construct `BoundedHeartRealizationCompat` from a braided finite realization `G`
(`boundedDescendBraided`) and a degree-zero stalk object `L_H : H` whose image under `G`
acts by `C.derivedBidegShift 2 (-2)` under left tensoring (X 4323–4329). -/
def ofBraidedStalk
    [MonoidalCategory (TauCeti.HomotopyCategory.Bounded H)]
    [BraidedCategory (TauCeti.HomotopyCategory.Bounded H)]
    [MonoidalCategory (DerivedCategory.Bounded H)]
    [BraidedCategory (DerivedCategory.Bounded H)]
    [MonoidalCategory C.DerivedRightModules]
    [BraidedCategory C.DerivedRightModules]
    [Functor.Braided (TauCeti.DerivedCategory.Bounded.Qh H)]
    (G : TauCeti.HomotopyCategory.Bounded H ⥤ C.DerivedRightModules)
    [G.CommShift ℤ] [G.IsTriangulated] [Functor.Braided G]
    (kill : ∀ K, TauCeti.HomotopyCategory.Bounded.subcategoryAcyclic H K → IsZero (G.obj K))
    (L_H : H)
    (hShift : tensorLeft (G.obj ((TauCeti.HomotopyCategory.Bounded.singleFunctor H 0).obj L_H)) ≅
      C.derivedBidegShift 2 (-2))
    (E : D.coordinates.Compact ⥤ DerivedCategory.Bounded H)
    [E.CommShift ℤ] [E.IsTriangulated]
    (factor : D.L ≅ E ⋙ HeartRealization.boundedDescend G kill)
    (twistE : D.coordinates.twistCompact 1 ⋙ E ≅
      E ⋙ tensorLeft ((TauCeti.DerivedCategory.Bounded.singleFunctor H 0).obj L_H)) :
    BoundedHeartRealizationCompat D H where
  G := G
  kill := kill
  twistK := tensorLeft ((TauCeti.HomotopyCategory.Bounded.singleFunctor H 0).obj L_H)
  twistD := tensorLeft ((TauCeti.DerivedCategory.Bounded.singleFunctor H 0).obj L_H)
  twistDescend := HeartRealization.qhTensorLeftSingleIso 0 L_H
  twistHomotopy :=
    HeartRealization.monoidalTensorLeftIntertwine G
      ((TauCeti.HomotopyCategory.Bounded.singleFunctor H 0).obj L_H) ≪≫
      Functor.isoWhiskerLeft G hShift
  E := E
  factor := factor
  twistE := twistE

/-- Construct `BoundedHeartRealizationCompat` for the canonical rational-representation
heart `H = D.coordinates.Rep`, using `compactToBounded` and the termwise character twist
`D.coordinates.characterTwistRep 1` (X 3868–3888, 4320–4329). -/
def ofRationalRep
    (G : TauCeti.HomotopyCategory.Bounded D.coordinates.Rep ⥤ C.DerivedRightModules)
    [G.CommShift ℤ] [G.IsTriangulated]
    (kill : ∀ K, TauCeti.HomotopyCategory.Bounded.subcategoryAcyclic D.coordinates.Rep K →
      IsZero (G.obj K))
    (twistHomotopy : (D.coordinates.characterTwistRep 1).mapHomotopyCategoryBounded ⋙ G ≅
      G ⋙ C.derivedBidegShift 2 (-2))
    (factor : D.L ≅ D.coordinates.compactToBounded ⋙ HeartRealization.boundedDescend G kill) :
    BoundedHeartRealizationCompat D D.coordinates.Rep where
  G := G
  kill := kill
  twistK := (D.coordinates.characterTwistRep 1).mapHomotopyCategoryBounded
  twistD := (D.coordinates.characterTwistRep 1).mapBoundedDerivedCategory
  twistDescend := mapBoundedDerivedCategoryFactorsh (D.coordinates.characterTwistRep 1)
  twistHomotopy := twistHomotopy
  E := D.coordinates.compactToBounded
  factor := factor
  twistE := D.coordinates.compactToBoundedTwistIso 1

variable (B : BoundedHeartRealizationCompat D H)

/-- A bounded heart realization comparison automatically supplies `GradedRealizationCompat D`:
`shiftOne` comes from `[CommShift ℤ]` + `derivedShiftIsoBidegShift`, and `twistOne` comes
from descending `twistHomotopy` along `Qh H` (X 4320–4329). -/
def toGradedRealizationCompat : GradedRealizationCompat D where
  shiftOne := shiftOneOfCommShift D B.E (HeartRealization.boundedDescend B.G B.kill)
    B.factor (Functor.isoWhiskerRight (D.coordinates.shiftCompactIsoShiftFunctor 1) B.E ≪≫
      B.E.commShiftIso 1)
  twistOne :=
    Functor.isoWhiskerLeft (D.coordinates.twistCompact 1) B.factor ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight B.twistE (HeartRealization.boundedDescend B.G B.kill) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft B.E
        (HeartRealization.boundedDescendBidegShiftIso B.G B.kill B.twistK B.twistD
          B.twistDescend 2 (-2) B.twistHomotopy) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight B.factor.symm (C.derivedBidegShift 2 (-2))

/-- For all `n, q : ℤ`, `D.L` maps `vacuumLift n q` to
`C.bidegShiftedRepresentable one (-(n - 2 * q)) (-(2 * q))` (X 4325–4353, 4923–4929). -/
def vacuumLiftBidegRepIso (n q : ℤ) :
    D.L.obj (D.coordinates.vacuumLift n q) ≅
      C.bidegShiftedRepresentable one (-(n - 2 * q)) (-(2 * q)) :=
  B.toGradedRealizationCompat.vacuumLiftIso n q

/-- For all `n, q : ℤ`, `D.L` maps `vacuumLift n q` to
`(C.derivedBidegShift (-(n - 2 * q)) (-(2 * q))).obj (C.derivedRepresentable one)`
(X 4325–4353, 4923–4929). -/
def vacuumLiftIso (n q : ℤ) :
    D.L.obj (D.coordinates.vacuumLift n q) ≅
      (C.derivedBidegShift (-(n - 2 * q)) (-(2 * q))).obj (C.derivedRepresentable one) :=
  B.vacuumLiftBidegRepIso n q ≪≫
    ((C.derivedBidegShiftFac (-(n - 2 * q)) (-(2 * q))).app (C.coyoneda one)).symm

/-- For all `n, q : ℤ`, morphisms from `vacuumLift n q` to `D.defect` are canonically
equivalent to `H^{n - 2q, 2q}(End(one))` (X 4923–4929). -/
def vacuumLiftHomEquiv (n q : ℤ) :
    ((D.coordinates.vacuumLift n q).obj ⟶ D.defect) ≃
      ↥((C.Hom one one).Hdeg (n - 2 * q) (2 * q)) :=
  B.toGradedRealizationCompat.vacuumLiftHomEquiv n q

end BoundedHeartRealizationCompat

/-- Bounded heart realization landing in an auxiliary dg category `C₀`, followed by derived
induction `F.derivedInduceRight` along a dg functor `F : DGFunctor C₀ C` sending `u₀` to
`one` (X 4320–4343, 4923–4929). -/
structure BoundedHeartDGInductionCompat (D : DefectRealization C one)
    {C₀ : DGCat k} (F : DGCat.DGFunctor C₀ C) (u₀ : C₀.Obj)
    (H : Type*) [Category* H] [Abelian H] [HasDerivedCategory H]
    [HasZeroObject C₀.DerivedRightModules] [Preadditive C₀.DerivedRightModules]
    [∀ n : ℤ, (shiftFunctor C₀.DerivedRightModules n).Additive]
    [Pretriangulated C₀.DerivedRightModules] where
  /-- The finite realization on `K^b(H)` landing in `C₀.DerivedRightModules`. -/
  G : TauCeti.HomotopyCategory.Bounded H ⥤ C₀.DerivedRightModules
  [commShiftG : G.CommShift ℤ]
  [triangulatedG : G.IsTriangulated]
  /-- Vanishing of `G` on bounded acyclic complexes. -/
  kill : ∀ K, TauCeti.HomotopyCategory.Bounded.subcategoryAcyclic H K → IsZero (G.obj K)
  /-- Homotopy-level rotation-twist endofunctor on `K^b(H)`. -/
  twistK : TauCeti.HomotopyCategory.Bounded H ⥤ TauCeti.HomotopyCategory.Bounded H
  /-- Derived rotation-twist endofunctor on `D^b(H)`. -/
  twistD : DerivedCategory.Bounded H ⥤ DerivedCategory.Bounded H
  /-- Descent identification of `twistD` from `twistK` along `Qh H`. -/
  twistDescend : TauCeti.DerivedCategory.Bounded.Qh H ⋙ twistD ≅
    twistK ⋙ TauCeti.DerivedCategory.Bounded.Qh H
  /-- Homotopy-level intertwining of `twistK` with `C₀.derivedBidegShift 2 (-2)`. -/
  twistHomotopy : twistK ⋙ G ≅ G ⋙ C₀.derivedBidegShift 2 (-2)
  /-- Comparison functor from `D.coordinates.Compact` to `D^b(H)`. -/
  E : D.coordinates.Compact ⥤ DerivedCategory.Bounded H
  /-- Factorization of `D.L` through `E ⋙ boundedDescend G kill ⋙ F.derivedInduceRight`. -/
  factor : D.L ≅ (E ⋙ HeartRealization.boundedDescend G kill) ⋙ F.derivedInduceRight
  /-- Compatibility of `E` with the cohomological shift `[1]`. -/
  shiftE : D.coordinates.shiftCompact 1 ⋙ E ≅ E ⋙ shiftFunctor (DerivedCategory.Bounded H) 1
  /-- Compatibility of `E` with the weight-`1` rotation twist. -/
  twistE : D.coordinates.twistCompact 1 ⋙ E ≅ E ⋙ twistD
  /-- Identification of the unit image in `C₀.DerivedRightModules` with `u₀`. -/
  unitIsoC₀ : (E ⋙ HeartRealization.boundedDescend G kill).obj
      ⟨D.coordinates.unit, D.unit_compact⟩ ≅ C₀.derivedRepresentable u₀

attribute [instance] BoundedHeartDGInductionCompat.commShiftG
  BoundedHeartDGInductionCompat.triangulatedG

namespace BoundedHeartDGInductionCompat

variable {D : DefectRealization C one} {C₀ : DGCat k} {F : DGCat.DGFunctor C₀ C} {u₀ : C₀.Obj}
  {H : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
  [HasZeroObject C₀.DerivedRightModules] [Preadditive C₀.DerivedRightModules]
  [∀ n : ℤ, (shiftFunctor C₀.DerivedRightModules n).Additive]
  [Pretriangulated C₀.DerivedRightModules]
  (B : BoundedHeartDGInductionCompat D F u₀ H)

/-- The composite realization `E ⋙ boundedDescend G kill` into `C₀.DerivedRightModules`. -/
abbrev realizationC₀ : D.coordinates.Compact ⥤ C₀.DerivedRightModules :=
  B.E ⋙ HeartRealization.boundedDescend B.G B.kill

/-- `realizationC₀` intertwines `shiftCompact 1` with `C₀.derivedBidegShift 1 0`. -/
def shiftOneC₀ :
    D.coordinates.shiftCompact 1 ⋙ B.realizationC₀ ≅
      B.realizationC₀ ⋙ C₀.derivedBidegShift 1 0 :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight B.shiftE (HeartRealization.boundedDescend B.G B.kill) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft B.E (HeartRealization.boundedDescendShiftIso B.G B.kill 1) ≪≫
    (Functor.associator _ _ _).symm

/-- `realizationC₀` intertwines `twistCompact 1` with `C₀.derivedBidegShift 2 (-2)`. -/
def twistOneC₀ :
    D.coordinates.twistCompact 1 ⋙ B.realizationC₀ ≅
      B.realizationC₀ ⋙ C₀.derivedBidegShift 2 (-2) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight B.twistE (HeartRealization.boundedDescend B.G B.kill) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft B.E
      (HeartRealization.boundedDescendBidegShiftIso B.G B.kill B.twistK B.twistD
        B.twistDescend 2 (-2) B.twistHomotopy) ≪≫
    (Functor.associator _ _ _).symm

/-- `GradedRealizationCompat D` obtained by combining bounded heart descent in `C₀` with
`GradedRealizationCompat.ofDGInduction` along `F` (X 4325–4332, 4923–4929). -/
def toGradedRealizationCompat : GradedRealizationCompat D :=
  GradedRealizationCompat.ofDGInduction F B.realizationC₀ B.factor B.shiftOneC₀ B.twistOneC₀

/-- On every rotation-character lift `vacuumLift n q`, `D.L` agrees with derived induction
of the bigraded shift `u₀[-(n - 2q)]⟨-2q⟩`, matching the input of
`AnnularComparisonPlacement.exists_comparison_of_dgAdjunction` (X 4330–4343, 4923–4929). -/
def vacuumLiftDGInductionIso (hu : F.obj u₀ = one) (n q : ℤ) :
    D.L.obj (D.coordinates.vacuumLift n q) ≅
      F.derivedInduceRight.obj
        (C₀.bidegShiftedRepresentable u₀ (-(n - 2 * q)) (-(2 * q))) :=
  B.toGradedRealizationCompat.vacuumLiftIso n q ≪≫
    (eqToIso (by rw [hu])) ≪≫
    (F.derivedInduceRightBidegShiftedRepresentable u₀ (-(n - 2 * q)) (-(2 * q))).symm

end BoundedHeartDGInductionCompat

end BoundedComparison

end Annular

/-! ### Section 5: Discharging `CharacterLiftsVanish`, `VacuumSectionComparison`, and C9 -/

section Assembly

variable {k : Type} [Field k]

/-- A bounded heart realization comparison discharges `p.CharacterLiftsVanish n` for every
nonzero perverse degree `n` (X 4320–4353, 4923–4929). -/
theorem AnnularComparisonPlacement.characterLiftsVanish_of_boundedHeartRealization
    (p : AnnularComparisonPlacement k)
    {H : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
    [HasZeroObject p.base.Ann.DerivedRightModules]
    [Preadditive p.base.Ann.DerivedRightModules]
    [∀ n : ℤ, (shiftFunctor p.base.Ann.DerivedRightModules n).Additive]
    [Pretriangulated p.base.Ann.DerivedRightModules]
    (B : Annular.BoundedHeartRealizationCompat p.defect H)
    {n : ℤ} (hn : n ≠ 0) :
    p.CharacterLiftsVanish n :=
  p.characterLiftsVanish_of_gradedRealization B.toGradedRealizationCompat hn

/-- A bounded heart realization comparison discharges the all-degree derived-sections
comparison `RΓ(J, D) = End(1) = k` (`VacuumSectionComparison p.defect`)
(X 4342–4353, 4923–4929). -/
def AnnularComparisonPlacement.vacuumSectionComparisonOfBoundedHeartRealization [CharZero k]
    (p : AnnularComparisonPlacement k)
    {H : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
    [HasZeroObject p.base.Ann.DerivedRightModules]
    [Preadditive p.base.Ann.DerivedRightModules]
    [∀ n : ℤ, (shiftFunctor p.base.Ann.DerivedRightModules n).Additive]
    [Pretriangulated p.base.Ann.DerivedRightModules]
    (B : Annular.BoundedHeartRealizationCompat p.defect H) :
    Annular.VacuumSectionComparison p.defect :=
  p.vacuumSectionComparisonOfGradedRealization B.toGradedRealizationCompat

/-- Construct C9 (`AnnularComparison`) from an `AnnularComparisonPlacement` and a bounded
heart realization comparison, wired directly through
`AnnularComparisonPlacement.exists_comparison_of_gradedRealization`
(X 4316–4353, 4923–4929). -/
theorem AnnularComparisonPlacement.exists_comparison_of_boundedHeartRealization [CharZero k]
    (p : AnnularComparisonPlacement k)
    {H : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
    [HasZeroObject p.base.Ann.DerivedRightModules]
    [Preadditive p.base.Ann.DerivedRightModules]
    [∀ n : ℤ, (shiftFunctor p.base.Ann.DerivedRightModules n).Additive]
    [Pretriangulated p.base.Ann.DerivedRightModules]
    (B : Annular.BoundedHeartRealizationCompat p.defect H) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  p.exists_comparison_of_gradedRealization B.toGradedRealizationCompat

/-- Construct C9 from an `AnnularComparisonPlacement` and a bounded heart realization
landing in an auxiliary dg category `C₀` followed by derived induction along
`F : DGFunctor C₀ p.base.Ann`, wired directly through
`AnnularComparisonPlacement.exists_comparison_of_dgAdjunction` (X 4320–4343, 4923–4929). -/
theorem AnnularComparisonPlacement.exists_comparison_of_boundedHeartDGInduction [CharZero k]
    (p : AnnularComparisonPlacement k) {C₀ : DGCat k}
    (F : DGCat.DGFunctor C₀ p.base.Ann) {u₀ : C₀.Obj} (hu : F.obj u₀ = p.base.core [])
    {H : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
    [HasZeroObject C₀.DerivedRightModules] [Preadditive C₀.DerivedRightModules]
    [∀ n : ℤ, (shiftFunctor C₀.DerivedRightModules n).Additive]
    [Pretriangulated C₀.DerivedRightModules]
    (B : Annular.BoundedHeartDGInductionCompat p.defect F u₀ H) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  p.exists_comparison_of_dgAdjunction F hu fun q => ⟨B.vacuumLiftDGInductionIso hu 2 q⟩

end Assembly

end ExoticS4
