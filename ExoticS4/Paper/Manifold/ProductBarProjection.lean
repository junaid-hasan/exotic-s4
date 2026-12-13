module

public import ExoticS4.Paper.Manifold.ProductBarCut
public import ExoticS4.Paper.Manifold.BarSelfTransport

/-!
# Detecting rounded product-bar loops by their torus coordinate

The actual ambient torus-coordinate map on the rounded bar interior
induces an injection on path groups. The comparison uses both marked
cutting circles (X l.624–632, 720–721, 750–756).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.ProductBar

private theorem roundedCore_avoids_puncture (q : roundedCore) : q.val.1 ∈ puncturedTorus := by
  apply (torusRadiusSq_pos_iff _).mp
  have hq : q.val.2 ^ 2 + 1 / 2 ≤ torusRadiusSq q.val.1 := sub_nonpos.mp q.property
  linarith [sq_nonneg q.val.2]

/-- The torus projection extends over the whole compact rounded core, so it can also
compare paths on its boundary and their inward collar pushes. -/
def roundedCoreTorusProjection : C(roundedCore, puncturedTorus) :=
  ⟨fun q ↦ ⟨q.val.1, roundedCore_avoids_puncture q⟩,
    (continuous_fst.comp continuous_subtypeVal).subtype_mk roundedCore_avoids_puncture⟩

/-- The same torus coordinate on the actual marked boundary (X l.750–756). -/
noncomputable def roundedBoundaryTorusProjection : C(RoundedBoundary, puncturedTorus) :=
  roundedCoreTorusProjection.comp ⟨Subtype.val, continuous_subtypeVal⟩

private theorem roundedInterior_subset_core (q : roundedInterior) : q.val ∈ roundedCore :=
  le_of_lt (show coreEquation q.val < 0 from q.property)

/-- The actual torus projection of the rounded bar, in the punctured torus
(X l.624–632, 750–756). -/
noncomputable def roundedTorusProjection : C(roundedInterior, puncturedTorus) :=
  roundedCoreTorusProjection.comp
    ⟨fun q ↦ ⟨q.val, roundedInterior_subset_core q⟩,
      continuous_subtypeVal.subtype_mk roundedInterior_subset_core⟩

private theorem roundedProjection_horizontal (t : I) :
    roundedTorusProjection (roundedSliceLoop horizontalLoop t) = horizontalLoop t := by
  apply Subtype.ext
  change (roundedSliceLoop horizontalLoop t).val.1 =
    (horizontalLoop t).val
  rw [← roundedInteriorHomeomorph_proj, roundedSliceLoop_coords]
  exact cutTorusHomeomorph_horizontal t

private theorem roundedProjection_vertical (t : I) :
    roundedTorusProjection (roundedSliceLoop verticalLoop t) = verticalLoop t := by
  apply Subtype.ext
  change (roundedSliceLoop verticalLoop t).val.1 =
    (verticalLoop t).val
  rw [← roundedInteriorHomeomorph_proj, roundedSliceLoop_coords]
  exact cutTorusHomeomorph_vertical t

/-- The marked interior basepoint projects to the marked torus basepoint. -/
theorem roundedProjection_base :
    roundedTorusProjection roundedBase = torusBase := by
  have h := roundedProjection_horizontal 0
  rw [(roundedSliceLoop horizontalLoop).source, horizontalLoop.source] at h
  exact h

private noncomputable def projectionWithBase :
    PathGroup roundedInterior roundedBase →* PathGroup puncturedTorus torusBase :=
  PathGroup.mapOfEq roundedTorusProjection roundedProjection_base

private theorem projectionWithBase_horizontal :
    projectionWithBase (pathClass (roundedSliceLoop horizontalLoop)) =
      pathClass horizontalLoop :=
  (PathGroup.mapOfEq_pathClass roundedTorusProjection roundedProjection_base
    (roundedSliceLoop horizontalLoop)).trans
    (congrArg pathClass (Path.ext (funext roundedProjection_horizontal)))

private theorem projectionWithBase_vertical :
    projectionWithBase (pathClass (roundedSliceLoop verticalLoop)) =
      pathClass verticalLoop :=
  (PathGroup.mapOfEq_pathClass roundedTorusProjection roundedProjection_base
    (roundedSliceLoop verticalLoop)).trans
    (congrArg pathClass (Path.ext (funext roundedProjection_vertical)))

/-- The physical torus coordinate reads the chosen free basis at the marked basepoint
(X l.624–632, 1621–1624). -/
theorem roundedProjection_word (g : PathGroup roundedInterior roundedBase) :
    torusGroupEquiv (PathGroup.mapOfEq roundedTorusProjection roundedProjection_base g) =
      roundedGroupEquiv g := by
  let cmp : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    torusGroupEquiv.toMonoidHom.comp (projectionWithBase.comp roundedGroupEquiv.symm.toMonoidHom)
  have h0 : roundedGroupEquiv.symm (FreeGroup.of (0 : Fin 2)) =
      pathClass (roundedSliceLoop horizontalLoop) :=
    roundedGroupEquiv.symm_apply_eq.mpr roundedGroupEquiv_cuttingCircles.1.symm
  have h1 : roundedGroupEquiv.symm (FreeGroup.of (1 : Fin 2)) =
      pathClass (roundedSliceLoop verticalLoop) :=
    roundedGroupEquiv.symm_apply_eq.mpr roundedGroupEquiv_cuttingCircles.2.symm
  have hcmp : cmp = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change torusGroupEquiv (projectionWithBase (roundedGroupEquiv.symm (FreeGroup.of 0))) =
        FreeGroup.of 0
      rw [h0, projectionWithBase_horizontal, torusGroupEquiv_horizontal]
    · change torusGroupEquiv (projectionWithBase (roundedGroupEquiv.symm (FreeGroup.of 1))) =
        FreeGroup.of 1
      rw [h1, projectionWithBase_vertical, torusGroupEquiv_vertical]
  have h := congrFun (congrArg DFunLike.coe hcmp) (roundedGroupEquiv g)
  change torusGroupEquiv
    (projectionWithBase (roundedGroupEquiv.symm (roundedGroupEquiv g))) =
    roundedGroupEquiv g at h
  rwa [MulEquiv.symm_apply_apply] at h

private theorem projectionWithBase_injective : Function.Injective projectionWithBase := by
  intro u v huv
  apply roundedGroupEquiv.injective
  rw [← roundedProjection_word u, ← roundedProjection_word v]
  exact congrArg torusGroupEquiv huv

private theorem roundedProjection_base_injective :
    Function.Injective (PathGroup.map roundedTorusProjection roundedBase) := by
  intro u v h
  apply projectionWithBase_injective
  obtain ⟨α, rfl⟩ := pathClass_surjective roundedBase u
  obtain ⟨β, rfl⟩ := pathClass_surjective roundedBase v
  simp only [PathGroup.map_pathClass] at h
  simp only [projectionWithBase, PathGroup.mapOfEq_pathClass]
  exact pathClass_eq ((pathClass_eq_iff.mp h).pathCast
    roundedProjection_base.symm roundedProjection_base.symm)

/-- A based loop in the rounded interior is determined by its class under the
actual torus projection, at every basepoint (X l.750–756). -/
theorem roundedTorusProjection_injective (x : roundedInterior) :
    Function.Injective (PathGroup.map roundedTorusProjection x) := by
  have : PathConnectedSpace roundedInterior := roundedProductHomeomorph.symm.pathConnectedSpace
  let η := (PathConnectedSpace.joined roundedBase x).somePath
  intro u v huv
  apply (PathGroup.conjPath η).injective
  apply roundedProjection_base_injective
  rw [PathGroup.map_conjPath, PathGroup.map_conjPath, huv]

/-- Membership in a mapped path group can be checked after torus projection. -/
theorem roundedTorusProjection_mem_range_iff {A : Type*} [TopologicalSpace A]
    (m : C(A, roundedInterior)) (p : A) (g : PathGroup roundedInterior (m p)) :
    PathGroup.map roundedTorusProjection (m p) g ∈
        (PathGroup.map (roundedTorusProjection.comp m) p).range ↔
      g ∈ (PathGroup.map m p).range := by
  rw [PathGroup.map_comp]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, roundedTorusProjection_injective (m p) hu⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩

end ExoticS4.KnotBar.ProductBar
