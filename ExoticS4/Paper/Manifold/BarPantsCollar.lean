module

/-
Smooth shears on the actual attaching collars of a knot bar.
-/
public import ExoticS4.Paper.Manifold.KnotBarPiece

/-!
# Sheared geometric attaching collars

The shears of X l.636–648 act on the circle factor of the actual bar `S¹ × H`,
not just on an ambient complex coordinate. We realize them on the entire open
circle-times-pants-times-normal-coordinate manifold and compose with the collars
of `KnotBarPiece` (X l.652–656). No geometric unknot or satellite instance is assumed
implicitly: all declarations involving `H` require a certified `KnotBarPiece`.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.BarPantsCollar

attribute [local instance] finrank_real_complex_fact'

/-- The open planar pants with their induced smooth structure. -/
def pants : TopologicalSpace.Opens ℂ := ⟨PantsShear.pants, PantsShear.isOpen_pants⟩

/-- The actual domain of a four-dimensional attaching collar. -/
abbrev Domain := Circle × (pants × ℝ)

/-- The product model, of real dimension four. -/
noncomputable abbrev model := (𝓡 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))

/-- The multiplier as a circle-valued map on the actual pants. -/
noncomputable def multiplier (a b : ℤ) (z : pants) : Circle :=
  ⟨PantsShear.multiplier a b z,
    mem_sphere_zero_iff_norm.mpr (PantsShear.norm_multiplier a b z.property)⟩

@[simp]
theorem coe_multiplier (a b : ℤ) (z : pants) :
    (multiplier a b z : ℂ) = PantsShear.multiplier a b z := rfl

/-- The actual circle-valued multiplier is smooth. -/
theorem multiplier_smooth (a b : ℤ) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ (multiplier a b) := by
  apply ContMDiff.codRestrict_sphere
  exact (PantsShear.contDiffOn_multiplier a b).contMDiffOn.comp_contMDiff
    contMDiff_subtypeVal (fun z ↦ z.property)

/-- Opposite exponents give the exact inverse in the circle group. -/
theorem multiplier_neg (a b : ℤ) (z : pants) :
    multiplier (-a) (-b) z = (multiplier a b z)⁻¹ :=
  Circle.ext (PantsShear.multiplier_neg a b z)

/-- Coefficient changes compose by addition. -/
theorem multiplier_add (a b c d : ℤ) (z : pants) :
    multiplier (a + c) (b + d) z = multiplier a b z * multiplier c d z :=
  Circle.ext (PantsShear.multiplier_add a b c d z.property)

/-- The shear acts on the actual circle factor and preserves both pants and normal coordinates. -/
noncomputable def shear (a b : ℤ) (p : Domain) : Domain :=
  (p.1 * multiplier a b p.2.1, p.2)

/-- Shears on actual collars have exact inverses. -/
theorem shear_neg_shear (a b : ℤ) (p : Domain) :
    shear (-a) (-b) (shear a b p) = p := by
  simp [shear, multiplier_neg]

/-- The forward collar shear is smooth in the actual product manifold. -/
theorem shear_smooth (a b : ℤ) : ContMDiff model model ∞ (shear a b) :=
  (contMDiff_fst.mul ((multiplier_smooth a b).comp
    (contMDiff_fst.comp contMDiff_snd))).prodMk contMDiff_snd

/-- The global diffeomorphism used to change attaching coefficients (X l.644–646). -/
noncomputable def shearDiffeomorph (a b : ℤ) : Domain ≃ₘ⟮model, model⟯ Domain where
  toFun := shear a b
  invFun := shear (-a) (-b)
  left_inv := shear_neg_shear a b
  right_inv p := by simpa only [neg_neg] using shear_neg_shear (-a) (-b) p
  contMDiff_toFun := shear_smooth a b
  contMDiff_invFun := shear_smooth (-a) (-b)

/-- Composition of actual collar shears adds the exponents. -/
theorem shear_add (a b c d : ℤ) (p : Domain) :
    shear a b (shear c d p) = shear (a + c) (b + d) p := by
  simp [shear, multiplier_add, mul_comm, mul_left_comm]

instance : Nonempty pants := ⟨⟨2, by norm_num [pants, PantsShear.pants]⟩⟩

/-- Inclusion of pants parameters into the ambient complex plane. -/
noncomputable def pantsInclusion : OpenPartialHomeomorph pants ℂ :=
  pants.openPartialHomeomorphSubtypeCoe inferInstance

/-- The inverse inclusion is smooth on its precise open target. -/
theorem pantsInclusion_symm_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ pantsInclusion.symm pantsInclusion.target :=
  fun _p hp ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1
    (contMDiffWithinAt_id.congr (fun _q hq ↦ pantsInclusion.right_inv hq)
      (pantsInclusion.right_inv hp))

/-- The full product domain as an open partial homeomorphism into the ambient collar. -/
noncomputable def inclusion :
    OpenPartialHomeomorph Domain (Circle × (ℂ × ℝ)) :=
  (OpenPartialHomeomorph.refl Circle).prod
    (pantsInclusion.prod (OpenPartialHomeomorph.refl ℝ))

/-- No parameters are discarded by the inclusion. -/
theorem inclusion_source : inclusion.source = univ := by
  simp [inclusion, pantsInclusion]

/-- The precise target is the circle times pants times the normal coordinate. -/
theorem inclusion_target :
    inclusion.target = univ ×ˢ (PantsShear.pants ×ˢ (univ : Set ℝ)) := by
  rw [inclusion, OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.prod_target,
    OpenPartialHomeomorph.refl_target, OpenPartialHomeomorph.refl_target, pantsInclusion,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target, pants]
  rfl

/-- Inclusion of the parameter domain is smooth. -/
theorem inclusion_smooth :
    ContMDiff model model ∞ inclusion :=
  contMDiff_id.prodMap (contMDiff_subtypeVal.prodMap contMDiff_id)

/-- Inverse parameter inclusion is smooth. -/
theorem inclusion_symm_smooth :
    ContMDiffOn model model ∞ inclusion.symm inclusion.target :=
  (contMDiffOn_id : ContMDiffOn (𝓡 1) (𝓡 1) ∞ (id : Circle → Circle) univ).prodMap
    (pantsInclusion_symm_smooth.prodMap
      (contMDiffOn_id : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) univ))

/-- The unsheared geometric collar with its full parameter domain. -/
noncomputable def rawCollar (H : KnotBarPiece) (i : Fin 2) :
    OpenPartialHomeomorph Domain H.Bar := inclusion.trans (H.barPantsCollar i)

/-- The source of the actual geometric collar is the entire parameter manifold. -/
theorem rawCollar_source (H : KnotBarPiece) (i : Fin 2) :
    (rawCollar H i).source = univ := by
  simp only [rawCollar, OpenPartialHomeomorph.trans_source, inclusion_source,
    H.barPantsCollar_source, ← inclusion_target, univ_inter]
  exact eq_univ_of_forall fun p ↦ inclusion.map_source (inclusion_source.symm ▸ mem_univ p)

/-- The parameter inclusion covers precisely the original geometric collar. -/
theorem rawCollar_target (H : KnotBarPiece) (i : Fin 2) :
    (rawCollar H i).target = (H.barPantsCollar i).target :=
  inter_eq_left.mpr fun _ hp ↦
    (inclusion_target.trans (H.barPantsCollar_source i).symm).symm ▸
      (H.barPantsCollar i).map_target hp

/-- The actual collar is smooth on its full domain. -/
theorem rawCollar_smooth (H : KnotBarPiece) (i : Fin 2) :
    ContMDiff model ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) ∞ (rawCollar H i) :=
  (H.barPantsCollar_smooth i).comp_contMDiff inclusion_smooth
    (fun p ↦ ⟨mem_univ _, p.2.1.property, mem_univ _⟩)

/-- The actual collar inverse is smooth on its open image. -/
theorem rawCollar_symm_smooth (H : KnotBarPiece) (i : Fin 2) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) model ∞ (rawCollar H i).symm
      (rawCollar H i).target :=
  inclusion_symm_smooth.comp ((H.barPantsCollar_symm_smooth i).mono inter_subset_left)
    (fun _ hp ↦ hp.2)

/-- The sheared attaching collar in the actual four-manifold `S¹ × H`. -/
noncomputable def collar (H : KnotBarPiece) (i : Fin 2) (a b : ℤ) :
    OpenPartialHomeomorph Domain H.Bar :=
  (shearDiffeomorph a b).toHomeomorph.toOpenPartialHomeomorph.trans (rawCollar H i)

/-- Shearing discards none of the attaching parameters. -/
theorem collar_source (H : KnotBarPiece) (i : Fin 2) (a b : ℤ) :
    (collar H i a b).source = univ := by
  simp [collar, rawCollar_source]

/-- Shearing preserves the geometric image of each attaching pants collar. -/
theorem collar_target (H : KnotBarPiece) (i : Fin 2) (a b : ℤ) :
    (collar H i a b).target = (H.barPantsCollar i).target := by
  simp [collar, rawCollar_target]

/-- The sheared attaching map is smooth. -/
theorem collar_smooth (H : KnotBarPiece) (i : Fin 2) (a b : ℤ) :
    ContMDiff model ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) ∞ (collar H i a b) :=
  (rawCollar_smooth H i).comp (shear_smooth a b)

/-- The inverse sheared attaching map is smooth on its exact image. -/
theorem collar_symm_smooth (H : KnotBarPiece) (i : Fin 2) (a b : ℤ) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) model ∞ (collar H i a b).symm
      (collar H i a b).target :=
  (shearDiffeomorph a b).contMDiff_invFun.comp_contMDiffOn
    ((rawCollar_symm_smooth H i).mono inter_subset_left)

/-- Each sheared attaching collar is an open embedding of the full parameter manifold. -/
theorem isOpenEmbedding_collar (H : KnotBarPiece) (i : Fin 2) (a b : ℤ) :
    IsOpenEmbedding (collar H i a b) :=
  (collar H i a b).isOpenEmbedding (collar_source H i a b)

/-- The two attaching pants are disjoint on the marked genus-two boundary. -/
theorem disjoint_pants (G : GenusTwoMarking) :
    Disjoint (G.pantsChart 0).source (G.pantsChart 1).source :=
  G.disjoint_torusRegions.mono
    (fun _ hp ↦ (G.torusRegion_eq 0).symm ▸ Or.inl hp)
    (fun _ hp ↦ (G.torusRegion_eq 1).symm ▸ Or.inl hp)

/-- The two actual bar collars have disjoint images. -/
theorem disjoint_barPantsCollar_targets (H : KnotBarPiece) :
    Disjoint (H.barPantsCollar 0).target (H.barPantsCollar 1).target :=
  Set.disjoint_left.mpr fun _ hp hq ↦
    Set.disjoint_left.mp (disjoint_pants H.space.boundary) hp.2.2.1 hq.2.2.1

/-- Independent shears on the two pants preserve their disjoint attaching images. -/
theorem disjoint_collar_targets (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    Disjoint (collar H 0 (a 0) (b 0)).target (collar H 1 (a 1) (b 1)).target := by
  simpa only [collar_target] using disjoint_barPantsCollar_targets H

/-- The image of the full collar map is its declared target. -/
theorem range_collar (H : KnotBarPiece) (i : Fin 2) (a b : ℤ) :
    range (collar H i a b) = (collar H i a b).target := by
  simpa only [collar_source, image_univ] using (collar H i a b).image_source_eq_target

/-- The two actual attaching maps together, with their disconnected parameter domain. -/
noncomputable def paired (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    Domain ⊕ Domain → H.Bar :=
  Sum.elim (collar H 0 (a 0) (b 0)) (collar H 1 (a 1) (b 1))

/-- The paired attaching map is injective, including across its two components. -/
theorem paired_injective (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    Function.Injective (paired H a b) :=
  Sum.elim_injective.mpr ⟨(isOpenEmbedding_collar H 0 (a 0) (b 0)).injective,
    (isOpenEmbedding_collar H 1 (a 1) (b 1)).injective,
    Set.disjoint_range_iff.mp (by
      simpa only [range_collar] using disjoint_collar_targets H a b)⟩

/-- The two pants together form one open embedding into the actual bar. -/
theorem isOpenEmbedding_paired (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    IsOpenEmbedding (paired H a b) :=
  (isOpenEmbedding_collar H 0 (a 0) (b 0)).sumElim
    (isOpenEmbedding_collar H 1 (a 1) (b 1)) (paired_injective H a b)

/-- The paired attaching map is smooth on both components. -/
theorem paired_smooth (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    ContMDiff model ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) ∞ (paired H a b) :=
  (collar_smooth H 0 (a 0) (b 0)).sumElim (collar_smooth H 1 (a 1) (b 1))

/-- A single open partial homeomorphism for attaching both pants of the bar. -/
noncomputable def pairedPartial (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    OpenPartialHomeomorph (Domain ⊕ Domain) H.Bar :=
  (isOpenEmbedding_paired H a b).toOpenPartialHomeomorph (paired H a b)

/-- Both components of the full parameter manifold are in the attaching domain. -/
theorem pairedPartial_source (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    (pairedPartial H a b).source = univ := rfl

/-- The paired map covers exactly the two attaching collars, for every coefficient choice. -/
theorem pairedPartial_target (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    (pairedPartial H a b).target =
      (H.barPantsCollar 0).target ∪ (H.barPantsCollar 1).target :=
  show paired H a b '' univ = _ from by
    simp only [image_univ, paired, Set.Sum.elim_range, range_collar, collar_target]

/-- Inverse coordinates on the first attaching pants. -/
theorem pairedPartial_symm_left (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    {p : H.Bar} (hp : p ∈ (collar H 0 (a 0) (b 0)).target) :
    (pairedPartial H a b).symm p = Sum.inl ((collar H 0 (a 0) (b 0)).symm p) :=
  paired_injective H a b
    (((pairedPartial H a b).right_inv
      ⟨Sum.inl ((collar H 0 (a 0) (b 0)).symm p),
        mem_univ _, (collar H 0 (a 0) (b 0)).right_inv hp⟩).trans
      ((collar H 0 (a 0) (b 0)).right_inv hp).symm)

/-- Inverse coordinates on the second attaching pants. -/
theorem pairedPartial_symm_right (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    {p : H.Bar} (hp : p ∈ (collar H 1 (a 1) (b 1)).target) :
    (pairedPartial H a b).symm p = Sum.inr ((collar H 1 (a 1) (b 1)).symm p) :=
  paired_injective H a b
    (((pairedPartial H a b).right_inv
      ⟨Sum.inr ((collar H 1 (a 1) (b 1)).symm p),
        mem_univ _, (collar H 1 (a 1) (b 1)).right_inv hp⟩).trans
      ((collar H 1 (a 1) (b 1)).right_inv hp).symm)

/-- Smooth inverse coordinates near the first pants. -/
theorem pairedPartial_symm_smoothAt_left (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    {p : H.Bar} (hp : p ∈ (collar H 0 (a 0) (b 0)).target) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) model ∞ (pairedPartial H a b).symm p :=
  ((ContMDiff.inl.comp_contMDiffOn (collar_symm_smooth H 0 (a 0) (b 0))).contMDiffAt
    ((collar H 0 (a 0) (b 0)).open_target.mem_nhds hp)).congr_of_eventuallyEq
      (Filter.Eventually.mono ((collar H 0 (a 0) (b 0)).open_target.mem_nhds hp)
        (fun _ hq ↦ pairedPartial_symm_left H a b hq))

/-- Smooth inverse coordinates near the second pants. -/
theorem pairedPartial_symm_smoothAt_right (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    {p : H.Bar} (hp : p ∈ (collar H 1 (a 1) (b 1)).target) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) model ∞ (pairedPartial H a b).symm p :=
  ((ContMDiff.inr.comp_contMDiffOn (collar_symm_smooth H 1 (a 1) (b 1))).contMDiffAt
    ((collar H 1 (a 1) (b 1)).open_target.mem_nhds hp)).congr_of_eventuallyEq
      (Filter.Eventually.mono ((collar H 1 (a 1) (b 1)).open_target.mem_nhds hp)
        (fun _ hq ↦ pairedPartial_symm_right H a b hq))

/-- The single paired attaching map is smooth in the forward direction. -/
theorem pairedPartial_smooth (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    ContMDiff model ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) ∞ (pairedPartial H a b) :=
  paired_smooth H a b

/-- The inverse of the single paired attaching map is smooth on its full open image. -/
theorem pairedPartial_symm_smooth (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) model ∞ (pairedPartial H a b).symm
      (pairedPartial H a b).target :=
  fun _ ⟨q, _, hq⟩ ↦ hq ▸ (match q with
    | Sum.inl p => (pairedPartial_symm_smoothAt_left H a b
        ((collar H 0 (a 0) (b 0)).map_source (collar_source H 0 (a 0) (b 0) ▸ mem_univ p))).contMDiffWithinAt
    | Sum.inr p => (pairedPartial_symm_smoothAt_right H a b
        ((collar H 1 (a 1) (b 1)).map_source (collar_source H 1 (a 1) (b 1) ▸ mem_univ p))).contMDiffWithinAt)

/-- Positive boundary legs lifted into the actual pants parameter manifold. -/
noncomputable def legBase (r : Fin 3) : pants :=
  ⟨PantsShear.legBase r, (PantsShear.legLoop r).source ▸ PantsShear.legLoop_mem r 0⟩

/-- The lifted positive leg loop. -/
noncomputable def legLoop (r : Fin 3) : Path (legBase r) (legBase r) where
  toFun t := ⟨PantsShear.legLoop r t, PantsShear.legLoop_mem r t⟩
  continuous_toFun := (PantsShear.legLoop r).continuous.subtype_mk _
  source' := Subtype.ext (PantsShear.legLoop r).source
  target' := Subtype.ext (PantsShear.legLoop r).target

/-- The actual circle multiplier followed around a positively marked pants leg. -/
noncomputable def legMultiplierLoop (a b : ℤ) (r : Fin 3) :=
  (legLoop r).map (multiplier_smooth a b).continuous

/-- The circle degrees computed in `PantsDegree` apply to the actual collar multipliers. -/
theorem degree_legMultiplierLoop (a b : ℤ) (r : Fin 3) :
    Circle.degree (legMultiplierLoop a b r) = PantsShear.boundaryExponent a b r :=
  (Circle.degree_congr _ (PantsShear.boundaryLoop a b r)
    (fun _ ↦ Circle.ext rfl)).trans (PantsShear.degree_boundaryLoop a b r)

/-- A loop over a positive pants leg with arbitrary circle winding and fixed normal height. -/
noncomputable def sectionLoop {u : Circle} (α : Path u u) (r : Fin 3) (s : ℝ) :=
  α.prod ((legLoop r).prod (Path.refl s))

/-- The actual shear changes fiber winding by the prescribed boundary exponent.
This is the local integral action behind `x_r = x̄_r + h_ir x_i` in X l.636–648. -/
theorem degree_shear_section {u : Circle} (α : Path u u) (a b : ℤ) (r : Fin 3) (s : ℝ) :
    Circle.degree (((sectionLoop α r s).map (shear_smooth a b).continuous).map
      continuous_fst) = Circle.degree α + PantsShear.boundaryExponent a b r :=
  (Circle.degree_congr _ (α.mul (legMultiplierLoop a b r)) (fun _ ↦ rfl)).trans
    (by rw [Circle.degree_mul, degree_legMultiplierLoop])

/-- The exact geometric cuff marking of a sheared attaching leg.
The pants boundary convention and the circle multiplier are identified in the actual bar,
including the reversed self leg and the reversed second external leg (X l.652–656). -/
theorem collar_leg (H : KnotBarPiece) (i : Fin 2) (a b : ℤ)
    (r : Fin 3) (t : I) (u : Circle) (s : ℝ) :
    collar H i a b (u, (legLoop r t, s)) =
      (u * PantsShear.boundaryLoop a b r t,
        H.space.collar
          (H.space.boundary.cuffCollar (pantsLegCuff i r)
            ((if pantsLegReversed i r then Circle.expLoop.symm t else Circle.expLoop t),
              pantsLegHeight i r), s)) :=
  Prod.ext (congrArg (u * ·) (Circle.ext rfl))
    (congrArg (fun z ↦ H.space.collar (z, s)) (H.space.boundary.pants_leg_collar i r t))

/-- Any coefficient change preserving the Euler sum is realized on the actual collar,
with the stated action on every lifted boundary section (X l.636–648). -/
theorem exists_coefficientChange (h h' : Fin 3 → ℤ)
    (he : ∑ r, h r = ∑ r, h' r) :
    ∃ a b : ℤ, ∀ {u : Circle} (α : Path u u) (r : Fin 3) (s : ℝ),
      Circle.degree (((sectionLoop α r s).map (shear_smooth a b).continuous).map
        continuous_fst) = Circle.degree α + (h r - h' r) :=
  let ⟨a, b, hab⟩ := PantsShear.exists_coefficientChange_shear h h' he
  ⟨a, b, fun α r s ↦ (degree_shear_section α a b r s).trans
    (congrArg (Circle.degree α + ·) ((PantsShear.degree_boundaryLoop a b r).symm.trans (hab r)))⟩

/-- The paper's explicit `h_ir` are realized on actual attaching collars relative to the
reference marking with all Euler number on the outer leg. Identifying that reference with a
particular seam's geometric marking is still required before gluing to `OSpace`. -/
theorem sectionCoefficient_shear (i : Fin 8) :
    ∃ a b : ℤ, ∀ {u : Circle} (α : Path u u) (r : Fin 3) (s : ℝ),
      Circle.degree (((sectionLoop α r s).map (shear_smooth a b).continuous).map
        continuous_fst) = Circle.degree α +
          (sectionCoefficient i r - PantsShear.referenceCoefficient (seamEulerNumber i) r) :=
  exists_coefficientChange _ _
    ((sectionCoefficient_sum i).trans (PantsShear.referenceCoefficient_sum _).symm)

end ExoticS4.KnotBar.BarPantsCollar
