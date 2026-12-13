module

public import ExoticS4.Lib.Annular.BoundedRealizationComparison

/-!
# Exactness of bounded annular realization

X 4316–4329 constructs an exact realization on the bounded derived category
of the heart and retains the internal grading. A factorization through
this realization gives an exact functor on bounded finite rational tests
only if the comparison with the bounded derived category is itself exact.
The shift structure below is transported through the specified factorization,
so that its compatibility with all shifts, including the third arrow of a
triangle, is part of the conclusion. The geometric category and its excision
comparison (F 237–266) remain inputs.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.BoundedHeartRealizationCompat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {k : Type} [Field k] {C : DGCat k} {one : C.Obj}
  {D : DefectRealization C one}
  {H : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
  [HasZeroObject C.DerivedRightModules] [Preadditive C.DerivedRightModules]
  [∀ n : ℤ, (shiftFunctor C.DerivedRightModules n).Additive]
  [Pretriangulated C.DerivedRightModules]
  (B : BoundedHeartRealizationCompat D H)

/-- Transport the coherent shift structure of the exact composite realization
through its specified identification with `D.L` (X 4320–4329). -/
@[instance_reducible]
def realizationCommShift : D.L.CommShift ℤ :=
  Functor.CommShift.ofIso B.factor.symm ℤ

/-- The same factorization is an isomorphism of functors commuting with shifts,
for this transported structure (X 4323–4329). -/
theorem factor_commShift :
    letI := B.realizationCommShift
    NatTrans.CommShift B.factor.symm.hom ℤ :=
  Functor.CommShift.ofIso_compatibility B.factor.symm ℤ

/-- The shift used by graded realization is the same coherent shift
transported from the exact factorization (X 4325–4329). -/
theorem graded_shiftOne :
    letI := B.realizationCommShift
    B.toGradedRealizationCompat.shiftOne = shiftOneOfDirectCommShift D := by
  ext X
  simp [toGradedRealizationCompat, shiftOneOfCommShift, shiftOneOfDirectCommShift,
    DGCat.commShiftToBidegShift,
    Functor.CommShift.ofIso_commShiftIso_hom_app B.factor.symm ℤ,
    Functor.commShiftIso_comp_hom_app]

/-- The rational realization is exact on bounded finite tests. Exactness of
both the comparison with the heart and bounded descent is used here
(X 4316–4332). -/
theorem realization_isTriangulated :
    letI := B.realizationCommShift
    D.L.IsTriangulated :=
  letI := B.realizationCommShift
  letI := B.factor_commShift
  Functor.isTriangulated_of_iso B.factor.symm

/-- Realization preserves the full distinguished triangle, including its third
arrow and the coherent shift comparison (X 4320–4329). -/
theorem realization_map_distinguished (T : Triangle D.coordinates.Compact)
    (hT : T ∈ distTriang _) :
    letI := B.realizationCommShift
    D.L.mapTriangle.obj T ∈ distTriang C.DerivedRightModules :=
  letI := B.realizationCommShift
  letI := B.realization_isTriangulated
  D.L.map_distinguished T hT

end ExoticS4.Annular.BoundedHeartRealizationCompat
