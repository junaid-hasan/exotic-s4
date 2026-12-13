module

public import ExoticS4.Lib.Annular.Defect
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

/-!
# The perverse bound on the annular realization defect

The low-degree comparisons in X l.4333–4338 imply that the cofiber of the
adjunction unit has no cohomology below degree two. Finite rational
representations detect this vanishing through finite subcomodules of cycles.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open DerivedCategory HomologicalComplex Pretriangulated TauCeti

namespace ExoticS4.Annular

section Triangles

variable {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
  [HasShift A ℤ] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [HasZeroObject A] [HasZeroObject B] [Pretriangulated A] [Pretriangulated B]

/-- The splice argument for injectivity in X l.4333–4336. For the shifted triangle of
a short exact sequence, the surjectivity and injectivity hypotheses are the two
degree-one comparisons. -/
theorem splice_eq_zero_of_realization (L : A ⥤ B) [L.CommShift ℤ]
    [L.IsTriangulated] (T : Triangle A) (hT : T ∈ distTriang A) {W : A}
    (x : W ⟶ T.obj₃)
    (surj : Function.Surjective (L.map : (W ⟶ T.obj₂) → _))
    (inj : Function.Injective (L.map : (W ⟶ T.obj₃) → _))
    (hx : L.map (x ≫ T.mor₃) = 0) :
    x ≫ T.mor₃ = 0 := by
  have hz : L.map x ≫ (L.mapTriangle.obj T).mor₃ = 0 := by
    change L.map x ≫ L.map T.mor₃ ≫ (L.commShiftIso (1 : ℤ)).hom.app T.obj₁ = 0
    rw [← L.map_comp_assoc, hx, zero_comp]
  obtain ⟨y, hy⟩ := (L.mapTriangle.obj T).coyoneda_exact₃ (L.map_distinguished T hT) _ hz
  obtain ⟨lift, rfl⟩ := surj y
  have hlift : lift ≫ T.mor₂ = x := inj ((L.map_comp _ _).trans hy.symm)
  rw [← hlift, Category.assoc, comp_distTriang_mor_zero₂₃ T hT, comp_zero]

end Triangles

variable {k H : Type} [Field k] [Ring H] [Bialgebra k H]

/-- A finite subcomodule of cycles can detect each cohomology class. Thus vanishing
of all maps from finite comodules placed in degree `n` implies vanishing of
cohomology in that degree (X l.4336–4347). -/
theorem isZero_homology_of_finite_tests [HasDerivedCategory.{1} (ComoduleCat k H)]
    (X : DerivedCategory (ComoduleCat k H)) (n : ℤ)
    (hX : ∀ (V : ComoduleCat k H) (_ : Module.Finite k V)
      (f : (singleFunctor (ComoduleCat k H) n).obj V ⟶ X), f = 0) :
    IsZero ((DerivedCategory.homologyFunctor (ComoduleCat k H) n).obj X) := by
  let K := Q.objPreimage X
  let e := Q.objObjPreimageIso X
  apply IsZero.of_iso _ ((DerivedCategory.homologyFunctor _ n).mapIso e.symm ≪≫
    (homologyFunctorFactors _ n).app K)
  change IsZero (K.homology n)
  rw [IsZero.iff_id_eq_zero]
  rw [← cancel_epi (K.homologyπ n), comp_id, comp_zero]
  apply ComoduleCat.hom_ext
  intro z
  obtain ⟨V, hV, hz⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) z
  let j : ComoduleCat.of k H V ⟶ K.cycles n := ComoduleCat.ofHom k H V.subtype
  let a := mkHomFromSingle (j ≫ K.iCycles n) (fun i _ => by simp)
  have ha : Q.map a = 0 := by
    have h := hX (ComoduleCat.of k H V) hV (Q.map a ≫ e.hom)
    exact (cancel_mono e.hom).mp (by simpa using h)
  have haH : homologyMap a n = 0 := by
    rw [← cancel_epi ((homologyFunctorFactors (ComoduleCat k H) n).hom.app _),
      ← homologyFunctorFactors_hom_naturality, ha, Functor.map_zero, zero_comp, comp_zero]
  have hj : cyclesMap a n = (singleObjCyclesSelfIso _ n _).hom ≫ j := by
    rw [← cancel_mono (K.iCycles n), cyclesMap_i, mkHomFromSingle_f]
    simp [singleObjCyclesSelfIso_hom]
  have hz' : j ≫ K.homologyπ n = 0 := by
    rw [← cancel_epi (singleObjCyclesSelfIso _ n _).hom, ← Category.assoc, ← hj,
      ← homologyπ_naturality, haH, comp_zero, comp_zero]
  have h := congrArg (fun f : ComoduleCat.of k H V ⟶ K.homology n => f ⟨z, hz⟩) hz'
  change (K.homologyπ n) (V.subtype ⟨z, hz⟩) = 0 at h
  change (K.homologyπ n) z = 0
  simpa only [Subcomodule.subtype_apply] using h

private theorem shift_postcomp_injective [HasDerivedCategory.{1} (ComoduleCat k H)]
    {U D : DerivedCategory (ComoduleCat k H)} (u : U ⟶ D) (V : ComoduleCat k H) (n : ℤ)
    (inj : Function.Injective (fun f : (singleFunctor (ComoduleCat k H) (n + 1)).obj V ⟶ U =>
      f ≫ u)) :
    Function.Injective (fun f : (singleFunctor (ComoduleCat k H) n).obj V ⟶ U⟦(1 : ℤ)⟧ =>
      f ≫ u⟦(1 : ℤ)⟧') := by
  intro f g h
  change f ≫ u⟦(1 : ℤ)⟧' = g ≫ u⟦(1 : ℤ)⟧' at h
  let s := ((singleFunctors (ComoduleCat k H)).shiftIso (1 : ℤ) n (n + 1) (by omega)).app V
  let F := shiftFunctor (DerivedCategory (ComoduleCat k H)) (1 : ℤ)
  obtain ⟨f', hf'⟩ := F.map_surjective (s.hom ≫ f)
  obtain ⟨g', hg'⟩ := F.map_surjective (s.hom ≫ g)
  have h' : f' = g' := by
    apply inj
    apply F.map_injective
    simpa only [Functor.map_comp, hf', hg', Category.assoc] using congrArg (s.hom ≫ ·) h
  exact (cancel_epi s.hom).mp (hf'.symm.trans (congrArg F.map h') |>.trans hg')

/-- Surjectivity through degree one and injectivity through degree two on finite
rational tests give the perverse bound on the cofiber (X l.4333–4338). Shifting the
target by one in the injectivity hypothesis tests degree `n + 1`. -/
theorem cofiber_isGE_two_of_finite_tests [HasDerivedCategory.{1} (ComoduleCat k H)]
    {U D E : DerivedCategory (ComoduleCat k H)}
    {u : U ⟶ D} {j : D ⟶ E} {b : E ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u j b ∈ distTriang _)
    (surj : ∀ (n : ℤ) (_ : n < 2) (V : ComoduleCat k H) (_ : Module.Finite k V),
      Function.Surjective (fun f : (singleFunctor (ComoduleCat k H) n).obj V ⟶ U => f ≫ u))
    (inj : ∀ (n : ℤ) (_ : n ≤ 2) (V : ComoduleCat k H) (_ : Module.Finite k V),
      Function.Injective (fun f : (singleFunctor (ComoduleCat k H) n).obj V ⟶ U => f ≫ u)) :
    E.IsGE 2 := by
  refine (DerivedCategory.isGE_iff E 2).2 fun n hn =>
    isZero_homology_of_finite_tests E n fun V hV f => ?_
  have hfb : f ≫ b = 0 := by
    apply shift_postcomp_injective u V n (inj (n + 1) (by omega) V hV)
    change (f ≫ b) ≫ u⟦(1 : ℤ)⟧' = 0 ≫ u⟦(1 : ℤ)⟧'
    rw [Category.assoc, show b ≫ u⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT,
      comp_zero, zero_comp]
  obtain ⟨g, rfl⟩ := (Triangle.mk u j b).coyoneda_exact₃ hT f hfb
  obtain ⟨a, rfl⟩ := surj n hn V hV g
  simpa [Category.assoc] using
    congrArg (a ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT)

open scoped ExoticS4.Annular

namespace DefectRealization

variable {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)

/-- Realize an arrow to the trivial representation and identify its target with the
actual empty-core representable (X l.4330–4338, 4342–4343). -/
def unitComparison (X : D.coordinates.Compact) (f : X.obj ⟶ D.coordinates.unit) :
    D.L.obj X ⟶ C.derivedRepresentable one :=
  D.L.map (ObjectProperty.homMk (Y := ⟨D.coordinates.unit, D.unit_compact⟩) f) ≫ D.unitIso.hom

/-- The comparison to the empty core is postcomposition with the defect unit under
the restricted adjunction (X l.4330–4338). -/
theorem adjunction_unitComparison (X : D.coordinates.Compact) (f : X.obj ⟶ D.coordinates.unit) :
    D.adjunctionOnUnit.hom.app (Opposite.op X) (D.unitComparison X f) = f ≫ D.defectUnit := by
  let g := ObjectProperty.homMk (X := X) (Y := ⟨D.coordinates.unit, D.unit_compact⟩) f
  exact congrArg (fun p => p D.unitIso.hom) (D.adjunctionOnUnit.hom.naturality g.op)

/-- The finite rational tests bound the particular unit cofiber carrying the
radial comparison maps (X 4333–4338, 4673–4678). -/
theorem isGE_of_unitComparison {E : DerivedCategory D.coordinates.Rep}
    {j : D.defect ⟶ E} {b : E ⟶ D.coordinates.unit⟦(1 : ℤ)⟧}
    (hT : Triangle.mk D.defectUnit j b ∈ distTriang _)
    (surj : ∀ (n : ℤ) (_ : n < 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Surjective (D.unitComparison (D.coordinates.finiteSingle V hV n)))
    (inj : ∀ (n : ℤ) (_ : n ≤ 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Injective (D.unitComparison (D.coordinates.finiteSingle V hV n))) : E.IsGE 2 := by
  apply cofiber_isGE_two_of_finite_tests hT
  · intro n hn V hV f
    let X := D.coordinates.finiteSingle V hV n
    let e := (D.adjunctionOnUnit.app (Opposite.op X)).toEquiv
    obtain ⟨g, hg⟩ := surj n hn V hV (e.symm f)
    exact ⟨g, (D.adjunction_unitComparison X g).symm.trans
      ((congrArg e hg).trans (e.apply_symm_apply f))⟩
  · intro n hn V hV f g hfg
    let X := D.coordinates.finiteSingle V hV n
    let e := (D.adjunctionOnUnit.app (Opposite.op X)).toEquiv
    exact inj n hn V hV (e.injective
      ((D.adjunction_unitComparison X f).trans (hfg.trans (D.adjunction_unitComparison X g).symm)))

/-- The realization comparison on finite rational tests implies the degree-two bound
for the cofiber of its actual adjunction unit (X l.4333–4338). -/
theorem cofiberBound_of_unitComparison
    (surj : ∀ (n : ℤ) (_ : n < 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Surjective (D.unitComparison (D.coordinates.finiteSingle V hV n)))
    (inj : ∀ (n : ℤ) (_ : n ≤ 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Injective (D.unitComparison (D.coordinates.finiteSingle V hV n))) :
    D.CofiberBound := by
  obtain ⟨E, j, b, hT⟩ := distinguished_cocone_triangle D.defectUnit
  exact ⟨E, j, b, hT, D.isGE_of_unitComparison hT surj inj⟩

end DefectRealization

end ExoticS4.Annular
