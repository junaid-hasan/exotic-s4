module

public import ExoticS4.Paper.Manifold.BarZeroThreeSeparation
public import ExoticS4.Paper.Manifold.SeamBarAttachment

/-!
# The two core-side attaching collars of bar 03

The seam-three normal height runs through a half-line below the separation
height. Its circle and pants coordinates keep their original parametrization.
Together with the filled seam-zero collar this gives a smooth seam pair with
closed bounded normal truncations (X l.610–623).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

open BarPantsCollar BarAttachment

private def height (R t : ℝ) : ℝ := R - Real.exp (-t)
private def unheight (R t : ℝ) : ℝ := -Real.log (R - t)

private theorem height_lt (R t : ℝ) : height R t < R := sub_lt_self _ (Real.exp_pos _)

private theorem unheight_height (R t : ℝ) : unheight R (height R t) = t := by
  simp [unheight, height]

private theorem height_unheight {R t : ℝ} (ht : t < R) : height R (unheight R t) = t := by
  simp [height, unheight, Real.exp_log (sub_pos.mpr ht)]

private theorem height_mono (R : ℝ) : StrictMono (height R) :=
  fun _ _ h ↦ sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) _

private theorem height_smooth (R : ℝ) : ContDiff ℝ ∞ (height R) :=
  contDiff_const.sub (Real.contDiff_exp.comp contDiff_id.neg)

private theorem unheight_smooth (R : ℝ) : ContDiffOn ℝ ∞ (unheight R) (Iio R) :=
  fun t ht ↦ (((Real.contDiffAt_log.mpr (sub_pos.mpr ht).ne').comp t
    (contDiffAt_const.sub contDiffAt_id)).neg).contDiffWithinAt

/-- Compress the normal coordinate onto the open half-line below `R`,
keeping the circle phase and pants point (X l.610–623). -/
def collarBelow (R : ℝ) : OpenPartialHomeomorph Domain Domain where
  toFun p := (p.1, p.2.1, height R p.2.2)
  invFun q := (q.1, q.2.1, unheight R q.2.2)
  source := univ
  target := {p | p.2.2 < R}
  map_source' p _ := height_lt R p.2.2
  map_target' _ _ := mem_univ _
  left_inv' p _ := by simp only [unheight_height]
  right_inv' q hq := by simp only [height_unheight (show q.2.2 < R from hq)]
  open_source := isOpen_univ
  open_target := isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
  continuousOn_toFun := (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((height_smooth R).continuous.comp (continuous_snd.comp continuous_snd)))).continuousOn
  continuousOn_invFun := continuous_fst.continuousOn.prodMk ((continuous_fst.comp continuous_snd).continuousOn.prodMk
    ((unheight_smooth R).continuousOn.comp (continuous_snd.comp continuous_snd).continuousOn (fun _ h ↦ h)))

@[simp] theorem collarBelow_apply (R : ℝ) (p : Domain) :
    collarBelow R p = (p.1, p.2.1, R - Real.exp (-p.2.2)) := rfl

@[simp] theorem collarBelow_symm_apply (R : ℝ) (p : Domain) :
    (collarBelow R).symm p = (p.1, p.2.1, -Real.log (R - p.2.2)) := rfl

@[simp] theorem collarBelow_source (R : ℝ) : (collarBelow R).source = univ := rfl

@[simp] theorem collarBelow_target (R : ℝ) : (collarBelow R).target = {p | p.2.2 < R} := rfl

theorem collarBelow_smooth (R : ℝ) : ContMDiff model model ∞ (collarBelow R) :=
  contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
    ((height_smooth R).contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))

theorem collarBelow_symm_smooth (R : ℝ) :
    ContMDiffOn model model ∞ (collarBelow R).symm (collarBelow R).target :=
  contMDiff_fst.contMDiffOn.prodMk ((contMDiff_fst.comp contMDiff_snd).contMDiffOn.prodMk
    ((unheight_smooth R).contMDiffOn.comp (contMDiff_snd.comp contMDiff_snd).contMDiffOn (fun _ h ↦ h)))

private theorem collarBelow_image_trunc (R S : ℝ) :
    collarBelow R '' {p : Domain | p.2.2 ≤ S} = {p | p.2.2 ≤ height R S} := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (height_mono R).monotone hq
  · intro hp
    have hpt : p ∈ (collarBelow R).target := lt_of_le_of_lt hp (height_lt R S)
    refine ⟨(collarBelow R).symm p, ?_, (collarBelow R).right_inv hpt⟩
    exact (height_mono R).le_iff_le.mp ((height_unheight hpt).le.trans hp)

/-- The seam-three collar with its normal coordinate compressed below `R`. -/
def seamThreeSubcollar (R : ℝ) : OpenPartialHomeomorph Domain OSpace :=
  (collarBelow R).trans seamThreeBarCollar

theorem seamThreeSubcollar_source (R : ℝ) : (seamThreeSubcollar R).source = univ := by
  simp [seamThreeSubcollar, seamThreeBarCollar_source]

private theorem subcollar_range (R : ℝ) :
    range (seamThreeSubcollar R) = seamThreeBarCollar '' {p : Domain | p.2.2 < R} := by
  have he := (collarBelow R).image_source_eq_target
  rw [collarBelow_source, image_univ, collarBelow_target] at he
  change range (seamThreeBarCollar ∘ collarBelow R) = _
  rw [range_comp, he]

private theorem subcollar_closed (R S : ℝ) :
    IsClosed (seamThreeSubcollar R '' {p : Domain | p.2.2 ≤ S}) := by
  change IsClosed ((seamThreeBarCollar ∘ collarBelow R) '' _)
  rw [image_comp, collarBelow_image_trunc]
  exact seamThreeBarCollar_closed_trunc _

private theorem subcollar_smooth (R : ℝ) :
    ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ (seamThreeSubcollar R) := by
  rw [seamThreeSubcollar, OpenPartialHomeomorph.coe_trans]
  exact seamThreeBarCollar_smooth.1.comp (collarBelow_smooth R)

private theorem subcollar_symm_smooth (R : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ (seamThreeSubcollar R).symm (seamThreeSubcollar R).target := by
  rw [seamThreeSubcollar, OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.trans_target]
  exact (collarBelow_symm_smooth R).comp (seamThreeBarCollar_smooth.2.mono inter_subset_left) (fun _ h ↦ h.2)

/-- A separation height for the core-side seam-three collar (X l.610–623). -/
def barZeroThreeHeight : ℝ := exists_disjoint_seamZero_seamThree_subcollar.choose

private theorem ranges_disjoint :
    Disjoint (range seamZeroBarCollar) (range (seamThreeSubcollar barZeroThreeHeight)) := by
  rw [subcollar_range]
  exact exists_disjoint_seamZero_seamThree_subcollar.choose_spec

/-- The actual smooth pair of bar-03 core collars, with seam zero first and
the separated seam-three collar second (X l.610–623). -/
def barZeroThreeSeamPair : SeamPair OSpace :=
  SeamPair.ofEmbeddings seamZeroBarCollar (seamThreeSubcollar barZeroThreeHeight)
    isOpenEmbedding_seamZeroBarCollar
    ((seamThreeSubcollar _).isOpenEmbedding (seamThreeSubcollar_source _)) ranges_disjoint

@[simp] theorem barZeroThreeSeamPair_inl (p : Domain) :
    barZeroThreeSeamPair.chart (.inl p) = seamZeroBarCollar p := rfl

@[simp] theorem barZeroThreeSeamPair_inr (p : Domain) :
    barZeroThreeSeamPair.chart (.inr p) = seamThreeBarCollar (collarBelow barZeroThreeHeight p) := rfl

theorem barZeroThreeSeamPair_smooth :
    ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ barZeroThreeSeamPair.chart :=
  seamZeroBarCollar_smooth.1.sumElim (subcollar_smooth _)

theorem barZeroThreeSeamPair_symm_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ barZeroThreeSeamPair.chart.symm barZeroThreeSeamPair.chart.target :=
  ofEmbeddings_symm_smooth _ _ _ seamZeroBarCollar_source (seamThreeSubcollar_source _)
    _ _ ranges_disjoint seamZeroBarCollar_smooth.2 (subcollar_symm_smooth _)

theorem barZeroThreeSeamPair_hasClosedTruncations : barZeroThreeSeamPair.HasClosedTruncations := by
  constructor
  · intro R
    simp only [barZeroThreeSeamPair_inl]
    exact seamZeroBarCollar_closed_trunc R
  · intro R
    simp only [barZeroThreeSeamPair_inr]
    simpa only [seamThreeSubcollar, OpenPartialHomeomorph.coe_trans, Function.comp_def] using
      subcollar_closed barZeroThreeHeight R

/-- Attaching a knot bar with closed collar rays at the bar-03 core pair gives
a Hausdorff space, for all shear coefficients (X l.610–656). -/
theorem barZeroThreeSpace_t2Space (H : KnotBarPiece) (hH : H.space.IsClosedRays) (a b : Fin 2 → ℤ) :
    T2Space (AttachToO barZeroThreeSeamPair H a b) :=
  t2Space_of_closedTruncations _ barZeroThreeSeamPair_hasClosedTruncations H hH a b

/-- The smooth four-manifold obtained by attaching a certified knot bar to
these two core collars (X l.610–656). -/
theorem barZeroThreeSpace_isManifold (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    letI := BarFourModel.oChartedSpace barZeroThreeSeamPair H a b
    IsManifold (𝓡 4) ∞ (AttachToO barZeroThreeSeamPair H a b) :=
  BarFourModel.oIsManifold _ H a b barZeroThreeSeamPair_smooth barZeroThreeSeamPair_symm_smooth

end ExoticS4.KnotBar
