module

public import ExoticS4.Lib.Annular.Defect
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Category.FGModuleCat.Exact
public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn

/-!
# Triangles of bounded finite rational representations

The source of the realization in X 4316–4353 is stable under cones, as well
as shifts. Finite-dimensional rational representations are closed under
kernels, cokernels and extensions. The long exact cohomology sequence thus
makes bounded complexes with finite-dimensional cohomology a triangulated
subcategory of the rational derived category. The geometric target is the
category constructed by gluing in F 237–266; no geometric gluing comparison
is assumed or proved here.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open CategoryTheory TauCeti

variable {k : Type} [Field k]

/-- Finite-dimensional rational representations are closed under extensions
(X 4346–4353), since the underlying vector-space functor is exact. -/
instance GradedArcCoordinates.finiteRep_isClosedUnderExtensions (B : GradedArcCoordinates k) :
    (ComoduleCat.isFG.{0, 0, 0} k B.coordinate).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ :=
    letI := hS.mono_f
    letI := hS.epi_g
    (ComoduleCat.isFG_iff k B.coordinate _).2 ((ModuleCat.isFG_iff _).1
      ((ModuleCat.isFG k).prop_X₂_of_shortExact
        (hS.map (forget₂ B.Rep (ModuleCat k)))
        ((ModuleCat.isFG_iff _).2 ((ComoduleCat.isFG_iff k B.coordinate _).1 h₁))
        ((ModuleCat.isFG_iff _).2 ((ComoduleCat.isFG_iff k B.coordinate _).1 h₃))))

/-- Bounded finite rational tests are precisely the bounded objects whose
cohomology is finite-dimensional (X 4330–4353). -/
theorem GradedArcCoordinates.boundedFinite_eq (B : GradedArcCoordinates k) :
    B.boundedFinite = (DerivedCategory.TStructure.t (C := B.Rep)).bounded ⊓
      DerivedCategory.homologyIn (ComoduleCat.isFG.{0, 0, 0} k B.coordinate) :=
  funext fun _ => propext
    ⟨fun ⟨⟨lo, hi, hlo, hhi⟩, finite⟩ => ⟨⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩,
        (DerivedCategory.homologyIn_iff _).2 fun n =>
          (ComoduleCat.isFG_iff k B.coordinate _).2 (finite n)⟩,
      fun ⟨⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩, finite⟩ => ⟨⟨lo, hi, hlo, hhi⟩,
        fun n => (ComoduleCat.isFG_iff k B.coordinate _).1
          ((DerivedCategory.homologyIn_iff _).1 finite n)⟩⟩

/-- The bounded finite rational tests form a triangulated subcategory
(X 4316–4353). This supplies their distinguished triangles and makes their
inclusion an exact functor. -/
instance GradedArcCoordinates.boundedFinite_isTriangulated (B : GradedArcCoordinates k) :
    ObjectProperty.IsTriangulated B.boundedFinite :=
  B.boundedFinite_eq.symm ▸ inferInstanceAs
    (((DerivedCategory.TStructure.t (C := B.Rep)).bounded ⊓
      DerivedCategory.homologyIn (ComoduleCat.isFG.{0, 0, 0} k B.coordinate)).IsTriangulated)

end ExoticS4.Annular
