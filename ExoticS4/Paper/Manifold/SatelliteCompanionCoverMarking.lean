import ExoticS4.Paper.Manifold.SatelliteExteriorTorusCover
import ExoticS4.Paper.Manifold.FourPlatExteriorMarking
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-!
# The original torus slopes in the satellite van Kampen cover

The contractible collar coordinate can be kept identically zero when
representing a based overlap loop. In the actual satellite cover, that
slice agrees pointwise with the attaching tori of both compact constituents.
-/

open TauCeti Set Topology FundamentalGroup Multiplicative
open scoped unitInterval Real

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Torus := Circle × Circle

private abbrev classOf {X : Type*} [TopologicalSpace X] {x : X} (q : Path x x) :
    FundamentalGroup X x := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)

private theorem torusCurve_basis (m n : ℤ) :
    torusFundamentalGroupMulEquiv (1,1) (classOf (torusCurve m n)) = (ofAdd m, ofAdd n) := by
  rw [torusFundamentalGroupMulEquiv_fromPath]
  apply Prod.ext <;> apply ofAdd.injective
  · change Circle.degree ((torusCurve m n).map continuous_fst) = m
    apply Circle.degree_eq_of_sub_eq _ (θ := fun t ↦ 2 * π * (m * (t : ℝ)))
    · fun_prop
    · intro t
      rfl
    · simp
      ring
  · change Circle.degree ((torusCurve m n).map continuous_snd) = n
    apply Circle.degree_eq_of_sub_eq _ (θ := fun t ↦ 2 * π * (n * (t : ℝ)))
    · fun_prop
    · intro t
      rfl
    · simp
      ring

namespace TorusCover

variable {X : Type} [TopologicalSpace X] (S : TorusCover X)

private abbrev insertZero : C(Torus, Torus × ℝ) :=
  (ContinuousMap.id Torus).prodMk (ContinuousMap.const Torus 0)

/-- Include the marked central torus in the overlap of a satellite cover. -/
abbrev zeroSlice : C(Torus, ↥((S.linkRegion : Set X) ∩ (S.companionRegion : Set X))) :=
  S.collar.toContinuousMap.comp insertZero

@[simp] theorem zeroSlice_apply (q : Torus) : S.zeroSlice q = S.collar (q,0) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The basis of the overlap reads the original torus degrees on the zero slice. -/
theorem basis_zeroSlice (q : Path ((1 : Circle), (1 : Circle)) (1,1)) :
    S.basis (classOf (q.map S.zeroSlice.continuous)) =
      torusFundamentalGroupMulEquiv (1,1) (classOf q) := by
  let base₀ : Torus × ℝ := ((1,1),0)
  have he : (FundamentalGroup.homeomorphMulEquiv S.collar base₀).symm
      (classOf (q.map S.zeroSlice.continuous)) = classOf (q.map insertZero.continuous) := by
    apply (FundamentalGroup.homeomorphMulEquiv S.collar base₀).injective
    rw [MulEquiv.apply_symm_apply, FundamentalGroup.homeomorphMulEquiv_apply,
      FundamentalGroup.mapOfEq_rfl, FundamentalGroup.map_fromPath]
    rfl
  change torusFundamentalGroupMulEquiv (1,1)
    ((FundamentalGroup.prodMulEquiv (1,1) (0 : ℝ)
      ((FundamentalGroup.homeomorphMulEquiv S.collar base₀).symm _)).1) = _
  rw [he, FundamentalGroup.prodMulEquiv_apply, FundamentalGroup.map_fromPath]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed integral overlap class is represented by its marked torus curve at depth zero. -/
theorem basis_symm_torusCurve (m n : ℤ) :
    S.basis.symm (ofAdd m, ofAdd n) = classOf ((torusCurve m n).map S.zeroSlice.continuous) := by
  apply S.basis.injective
  rw [MulEquiv.apply_symm_apply, basis_zeroSlice, torusCurve_basis]

end TorusCover

namespace MarkedSatellite

variable (p : ℕ) (hp : Odd p)

private abbrev S := exteriorTorusCover p hp
private abbrev e := exteriorTorusCoverCompanionEquiv p hp

/-- The original common attaching point in the compact companion exterior. -/
abbrev companionBoundaryBase : Companion p hp := companionBoundary p hp (1,1)

theorem companionBoundaryBase_in_cover :
    e p hp (companionBoundaryBase p hp) = (S p hp).companionBase := by
  apply Subtype.ext
  exact (exteriorTorusCover_collar_zero_companion p hp (1,1)).symm

private theorem mapOfEq_bijective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {x : X} {y : Y} (h : e x = y) :
    Function.Bijective (FundamentalGroup.mapOfEq e.toFun h) := by
  subst y
  rw [FundamentalGroup.mapOfEq_rfl]
  exact e.fundamentalGroup_map_bijective x

/-- The actual inclusion of the compact companion induces the based group equivalence into
the corresponding thickened region of the marked van Kampen cover. -/
def companionCoverEquiv :
    FundamentalGroup (Companion p hp) (companionBoundaryBase p hp) ≃*
      FundamentalGroup (S p hp).companionRegion (S p hp).companionBase :=
  MulEquiv.ofBijective _ (mapOfEq_bijective (e p hp) (companionBoundaryBase_in_cover p hp))

/-- The based slope on the compact companion torus read in the common link coordinates. -/
def companionBoundarySlope (m n : ℤ) : Path (companionBoundaryBase p hp) (companionBoundaryBase p hp) :=
  (torusCurve m n).map (companionBoundary p hp).continuous

private theorem mapOfEq_classOf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x : X} {y : Y} (h : f x = y) (q : Path x x) :
    FundamentalGroup.mapOfEq f h (classOf q) =
      classOf ((q.map f.continuous).cast h.symm h.symm) := by
  subst y
  rw [FundamentalGroup.mapOfEq_rfl, FundamentalGroup.map_fromPath, Path.cast_rfl_rfl]

set_option backward.isDefEq.respectTransparency false in
/-- Every overlap slope maps to its original native compact companion boundary loop. -/
theorem intoCompanion_basis_symm (m n : ℤ) :
    (S p hp).intoCompanion ((S p hp).basis.symm (ofAdd m, ofAdd n)) =
      companionCoverEquiv p hp (classOf (companionBoundarySlope p hp m n)) := by
  rw [TorusCover.basis_symm_torusCurve]
  change FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) (S p hp).overlapBase
      (classOf ((torusCurve m n).map (S p hp).zeroSlice.continuous)) =
    FundamentalGroup.mapOfEq (e p hp).toFun (companionBoundaryBase_in_cover p hp)
      (classOf (companionBoundarySlope p hp m n))
  rw [FundamentalGroup.map_fromPath, mapOfEq_classOf]
  apply congrArg classOf
  apply Path.ext
  funext t
  apply Subtype.ext
  exact exteriorTorusCover_collar_zero_companion p hp (torusCurve m n t)

private abbrev linkInCover := exteriorTorusCoverLinkEquiv p hp

/-- The marked attaching point in the compact four-plat exterior. -/
abbrev linkBoundaryBase : FourPlat.Exterior := FourPlat.crossingBoundary (1, 1)

theorem linkBoundaryBase_eq :
    linkBoundaryBase = FourPlat.boundaryMap 1 (1, 1) := by
  change FourPlat.boundaryMap 1 (1 * (1 : Circle) ^ _, 1) = _
  simp

theorem linkBoundaryBase_in_cover :
    linkInCover p hp linkBoundaryBase = (S p hp).linkBase := by
  apply Subtype.ext
  exact (exteriorTorusCover_collar_zero p hp (1, 1)).symm

/-- Inclusion of the compact link exterior induces the based group equivalence into
its region in the actual marked cover (X l.953–961). -/
def linkCoverEquiv :
    FundamentalGroup FourPlat.Exterior linkBoundaryBase ≃*
      FundamentalGroup (S p hp).linkRegion (S p hp).linkBase :=
  MulEquiv.ofBijective _ (mapOfEq_bijective (linkInCover p hp) (linkBoundaryBase_in_cover p hp))

/-- The compact link boundary slope in the original preferred torus coordinates. -/
def linkBoundarySlope (m n : ℤ) : Path linkBoundaryBase linkBoundaryBase :=
  (torusCurve m n).map FourPlat.crossingBoundary.continuous

set_option backward.isDefEq.respectTransparency false in
/-- Every overlap slope maps to its original compact link boundary loop. -/
theorem intoLink_basis_symm (m n : ℤ) :
    (S p hp).intoLink ((S p hp).basis.symm (ofAdd m, ofAdd n)) =
      linkCoverEquiv p hp (classOf (linkBoundarySlope m n)) := by
  rw [TorusCover.basis_symm_torusCurve]
  change FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) (S p hp).overlapBase
      (classOf ((torusCurve m n).map (S p hp).zeroSlice.continuous)) =
    FundamentalGroup.mapOfEq (linkInCover p hp).toFun (linkBoundaryBase_in_cover p hp)
      (classOf (linkBoundarySlope m n))
  rw [FundamentalGroup.map_fromPath, mapOfEq_classOf]
  apply congrArg classOf
  apply Path.ext
  funext t
  apply Subtype.ext
  exact exteriorTorusCover_collar_zero p hp (torusCurve m n t)

/-- The positive preferred longitude coordinate agrees with the framing-corrected
compact longitude `FourPlat.exteriorCrossingLongitude` (X l.953–961, l.1034–1039). -/
theorem linkBoundarySlope_longitude :
    linkBoundarySlope 0 1 =
      FourPlat.exteriorCrossingLongitude.cast linkBoundaryBase_eq linkBoundaryBase_eq := by
  apply Path.ext
  funext t
  change FourPlat.boundaryMap 1 (FourPlat.crossingCoordinates (torusCurve 0 1 t)) =
    FourPlat.boundaryMap 1 (torusCurve (-FourPlat.crossingFramingNumber) 1 t)
  apply congrArg (FourPlat.boundaryMap 1)
  rw [torusCurve_apply, torusCurve_apply]
  change (Circle.exp (2 * Real.pi * (↑(0 : ℤ) * (t : ℝ))) *
      Circle.exp (2 * Real.pi * (↑(1 : ℤ) * (t : ℝ))) ^ (-FourPlat.crossingFramingNumber), _) = _
  apply Prod.ext
  · simp only [Int.cast_zero, Int.cast_one, zero_mul, mul_zero, one_mul, Circle.exp_zero,
      ← Circle.exp_zsmul]
    apply congrArg Circle.exp
    rw [zsmul_eq_mul]
    ring
  · rfl

end MarkedSatellite

end ExoticS4.KnotBar.Satellite
