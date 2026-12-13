module

/-
Smooth logistic collar profiles, universal pants taper, and separation for seams 1, 2, 4, 5.
-/
public import ExoticS4.Paper.Manifold.BarFourModel
public import ExoticS4.Paper.Manifold.SlotCompatibility

/-!
# Tapered stationary seam coordinates

Paper X l.452–453 and l.610–656 attach handle bar `12` to seams `1, 2` and handle bar `45`
to seams `4, 5`, leaving an open collar of every interface slot exposed.

On seams `4` (`2 < ‖f‖, 0 < ‖w‖ < 1/4`) and `5` (`2 < ‖f - 2‖, 0 < ‖w - 1‖ < 1/4`), an untapered
product collar would accumulate at `‖f‖ = 2` (resp. `‖f - 2‖ = 2`) inside `OSpace` while escaping
to the cuffs on the bar side, violating `T2Space`, and untapered collars on seams `1, 2, 4, 5`
would overlap in slots `1|4`, `2|4`, `2|5`. Tapering the collar thickness by the universal
rational factor `pantsTaper` at all three pants punctures (`0, 1, ∞`) resolves both issues:
every boundary degeneration escapes `OSpace`, and all four coordinate images `seamOneImage`,
`seamTwoImage`, `seamFourImage`, `seamFiveImage` are pairwise disjoint in `ℂ × ℂ`.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

open BarPantsCollar

/-! ### Smooth logistic collar radius and universal pants taper -/

/-- Smooth strictly increasing diffeomorphism `ℝ → (0, 1)`, `s ↦ e^s / (1 + e^s)`. -/
noncomputable def unitSigmoid (s : ℝ) : ℝ := Real.exp s / (1 + Real.exp s)

/-- Smooth inverse `(0, 1) → ℝ`, `t ↦ log (t / (1 - t))`. -/
noncomputable def unitLogit (t : ℝ) : ℝ := Real.log (t / (1 - t))

theorem unitSigmoid_pos (s : ℝ) : 0 < unitSigmoid s :=
  div_pos (Real.exp_pos s) (by linarith [Real.exp_pos s])

theorem unitSigmoid_lt_one (s : ℝ) : unitSigmoid s < 1 :=
  (div_lt_one (by linarith [Real.exp_pos s])).mpr (by linarith)

theorem unitLogit_unitSigmoid (s : ℝ) : unitLogit (unitSigmoid s) = s := by
  have h1 : 0 < 1 + Real.exp s := by linarith [Real.exp_pos s]
  have hdiv : unitSigmoid s / (1 - unitSigmoid s) = Real.exp s := by
    dsimp only [unitSigmoid]
    field_simp [h1.ne']
    ring
  rw [unitLogit, hdiv, Real.log_exp]

theorem unitSigmoid_unitLogit {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    unitSigmoid (unitLogit t) = t := by
  have h1 : 0 < 1 - t := sub_pos.mpr ht1
  have hpos : 0 < t / (1 - t) := div_pos ht0 h1
  rw [unitSigmoid, unitLogit, Real.exp_log hpos]
  field_simp [h1.ne']
  ring

theorem unitSigmoid_strictMono : StrictMono unitSigmoid := by
  intro a b hab
  have ha : 0 < 1 + Real.exp a := by linarith [Real.exp_pos a]
  have hb : 0 < 1 + Real.exp b := by linarith [Real.exp_pos b]
  rw [unitSigmoid, unitSigmoid, div_lt_div_iff₀ ha hb]
  linarith [Real.exp_strictMono hab]

theorem contDiff_unitSigmoid : ContDiff ℝ ∞ unitSigmoid := by
  refine Real.contDiff_exp.div (contDiff_const.add Real.contDiff_exp) fun s ↦ ?_
  linarith [Real.exp_pos s]

theorem contDiffOn_unitLogit : ContDiffOn ℝ ∞ unitLogit (Ioo 0 1) := by
  intro t ht
  have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  have hpos : t / (1 - t) ≠ 0 := div_ne_zero ht.1.ne' h1
  have hrat : ContDiffAt ℝ ∞ (fun x : ℝ ↦ x / (1 - x)) t :=
    contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) h1
  exact ((Real.contDiffAt_log.mpr hpos).comp t hrat).contDiffWithinAt

/-- Polynomial squared norm `z.re² + z.im² = ‖z‖²`, smooth everywhere on `ℂ`. -/
def sqNorm (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

theorem sqNorm_eq (z : ℂ) : sqNorm z = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sqNorm]
  ring

theorem contDiff_sqNorm : ContDiff ℝ ∞ sqNorm :=
  (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

/-- Universal rational taper on `ℂ` vanishing quadratically at `0`, `1`, and `∞`. -/
noncomputable def pantsTaper (z : ℂ) : ℝ :=
  sqNorm z * sqNorm (z - 1) / ((1 + sqNorm z) ^ 2 * (1 + sqNorm (z - 1)))

theorem pantsTaper_denom_pos (z : ℂ) :
    0 < (1 + sqNorm z) ^ 2 * (1 + sqNorm (z - 1)) := by
  rw [sqNorm_eq, sqNorm_eq]
  positivity

theorem contDiff_pantsTaper : ContDiff ℝ ∞ pantsTaper := by
  have hz1 : ContDiff ℝ ∞ (fun z : ℂ ↦ sqNorm (z - 1)) :=
    contDiff_sqNorm.comp (contDiff_id.sub contDiff_const)
  exact (contDiff_sqNorm.mul hz1).div
    (((contDiff_const.add contDiff_sqNorm).pow 2).mul (contDiff_const.add hz1))
    fun z ↦ (pantsTaper_denom_pos z).ne'

theorem pantsTaper_nonneg (z : ℂ) : 0 ≤ pantsTaper z := by
  refine div_nonneg ?_ (pantsTaper_denom_pos z).le
  rw [sqNorm_eq, sqNorm_eq]
  positivity

theorem pantsTaper_pos {z : ℂ} (hz : z ∈ PantsShear.pants) : 0 < pantsTaper z := by
  refine div_pos ?_ (pantsTaper_denom_pos z)
  rw [sqNorm_eq, sqNorm_eq]
  exact mul_pos (pow_pos (norm_pos_iff.mpr hz.1) 2)
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)) 2)

theorem pantsTaper_lt_one (z : ℂ) : pantsTaper z < 1 := by
  rw [pantsTaper, div_lt_one (pantsTaper_denom_pos z), sqNorm_eq, sqNorm_eq]
  have ha : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
  have hb : 0 ≤ ‖z - 1‖ ^ 2 := sq_nonneg ‖z - 1‖
  nlinarith [sq_nonneg (‖z‖ ^ 2)]

theorem pantsTaper_le_norm_sq (z : ℂ) : pantsTaper z ≤ ‖z‖ ^ 2 := by
  rw [pantsTaper, div_le_iff₀ (pantsTaper_denom_pos z), sqNorm_eq, sqNorm_eq]
  have ha : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
  have hb : 0 ≤ ‖z - 1‖ ^ 2 := sq_nonneg ‖z - 1‖
  have h1 : 1 ≤ (1 + ‖z‖ ^ 2) ^ 2 * (1 + ‖z - 1‖ ^ 2) - ‖z - 1‖ ^ 2 := by
    nlinarith [sq_nonneg (‖z‖ ^ 2)]
  nlinarith

theorem pantsTaper_le_sub_one_sq (z : ℂ) : pantsTaper z ≤ ‖z - 1‖ ^ 2 := by
  rw [pantsTaper, div_le_iff₀ (pantsTaper_denom_pos z), sqNorm_eq, sqNorm_eq]
  have ha : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
  have hb : 0 ≤ ‖z - 1‖ ^ 2 := sq_nonneg ‖z - 1‖
  have h1 : ‖z‖ ^ 2 ≤ (1 + ‖z‖ ^ 2) ^ 2 * (1 + ‖z - 1‖ ^ 2) := by
    nlinarith [sq_nonneg (‖z‖ ^ 2)]
  nlinarith

theorem pantsTaper_mul_norm_sq_le_one (z : ℂ) : pantsTaper z * ‖z‖ ^ 2 ≤ 1 := by
  rw [pantsTaper, div_mul_eq_mul_div, div_le_one (pantsTaper_denom_pos z), sqNorm_eq, sqNorm_eq]
  have ha : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
  have hb : 0 ≤ ‖z - 1‖ ^ 2 := sq_nonneg ‖z - 1‖
  nlinarith [sq_nonneg (‖z‖ ^ 2)]

/-! ### Stationary pants diffeomorphisms for seams 4 and 5 -/

/-- Radial shift carrying `z ∈ ℂ ∖ {0}` onto `{f : ℂ | 2 < ‖f‖}`, sending `1 ↦ 3`. -/
noncomputable def outerFiberMap (z : ℂ) : ℂ := ((1 + 2 / ‖z‖ : ℝ) : ℂ) * z

/-- Exact inverse carrying `{f : ℂ | 2 < ‖f‖}` back onto `ℂ ∖ {0}`, sending `3 ↦ 1`. -/
noncomputable def outerFiberInv (f : ℂ) : ℂ := ((1 - 2 / ‖f‖ : ℝ) : ℂ) * f

theorem norm_outerFiberMap {z : ℂ} (hz : z ≠ 0) : ‖outerFiberMap z‖ = ‖z‖ + 2 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [outerFiberMap, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 + 2 / ‖z‖)]
  field_simp [hn.ne']

theorem norm_outerFiberInv {f : ℂ} (hf : 2 < ‖f‖) : ‖outerFiberInv f‖ = ‖f‖ - 2 := by
  have hn : 0 < ‖f‖ := lt_trans zero_lt_two hf
  have hpos : 0 < 1 - 2 / ‖f‖ := by
    rw [sub_pos, div_lt_one hn]
    exact hf
  rw [outerFiberInv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  field_simp [hn.ne']

theorem outerFiberInv_map {z : ℂ} (hz : z ≠ 0) : outerFiberInv (outerFiberMap z) = z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hfn : 0 < ‖z‖ + 2 := by linarith
  rw [outerFiberInv, norm_outerFiberMap hz, outerFiberMap, ← mul_assoc]
  have hscalar : ((1 - 2 / (‖z‖ + 2) : ℝ) : ℂ) * ((1 + 2 / ‖z‖ : ℝ) : ℂ) = 1 := by
    norm_cast
    field_simp [hn.ne', hfn.ne']
    ring
  rw [hscalar, one_mul]

theorem outerFiberMap_inv {f : ℂ} (hf : 2 < ‖f‖) : outerFiberMap (outerFiberInv f) = f := by
  have hn : 0 < ‖f‖ := lt_trans zero_lt_two hf
  have hzn : 0 < ‖f‖ - 2 := sub_pos.mpr hf
  rw [outerFiberMap, norm_outerFiberInv hf, outerFiberInv, ← mul_assoc]
  have hscalar : ((1 + 2 / (‖f‖ - 2) : ℝ) : ℂ) * ((1 - 2 / ‖f‖ : ℝ) : ℂ) = 1 := by
    norm_cast
    field_simp [hn.ne', hzn.ne']
    ring
  rw [hscalar, one_mul]

theorem outerFiberMap_mem {z : ℂ} (hz : z ∈ PantsShear.pants) :
    outerFiberMap z ∉ punctures ∧ 2 < ‖outerFiberMap z‖ := by
  have hn : ‖outerFiberMap z‖ = ‖z‖ + 2 := norm_outerFiberMap hz.1
  have hgt : 2 < ‖outerFiberMap z‖ := by linarith [norm_pos_iff.mpr hz.1]
  refine ⟨?_, hgt⟩
  simp only [punctures, mem_insert_iff, mem_singleton_iff]
  rintro (h | h | h)
  · rw [h] at hgt; norm_num at hgt
  · rw [h] at hgt; norm_num at hgt
  · apply hz.2
    have hinv := congrArg outerFiberInv h
    rw [outerFiberInv_map hz.1] at hinv
    rw [hinv, outerFiberInv]
    norm_num

theorem outerFiberInv_mem {f : ℂ} (hf : f ∉ punctures) (hn : 2 < ‖f‖) :
    outerFiberInv f ∈ PantsShear.pants := by
  have hzn : ‖outerFiberInv f‖ = ‖f‖ - 2 := norm_outerFiberInv hn
  refine ⟨norm_pos_iff.mp (by linarith), fun h1 ↦ hf (.inr (.inr ?_))⟩
  simp only [mem_singleton_iff]
  have hm := congrArg outerFiberMap h1
  rw [outerFiberMap_inv hn, outerFiberMap] at hm
  norm_num at hm
  exact hm

theorem contDiffOn_outerFiberMap : ContDiffOn ℝ ∞ outerFiberMap {z : ℂ | z ≠ 0} := by
  intro z hz
  have hn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖w‖) z := contDiffAt_id.norm ℝ hz
  have hc : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ((1 + 2 / ‖w‖ : ℝ) : ℂ)) z := by
    have hr : ContDiffAt ℝ ∞ (fun w : ℂ ↦ 1 + 2 / ‖w‖) z :=
      contDiffAt_const.add (contDiffAt_const.div hn hn0)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z hr
  exact (hc.mul contDiffAt_id).contDiffWithinAt

theorem contDiffOn_outerFiberInv : ContDiffOn ℝ ∞ outerFiberInv {f : ℂ | 2 < ‖f‖} := by
  intro f hf
  have hgt : 2 < ‖f‖ := hf
  have hf0 : f ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_two hgt)
  have hn0 : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf0
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖w‖) f := contDiffAt_id.norm ℝ hf0
  have hc : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ((1 - 2 / ‖w‖ : ℝ) : ℂ)) f := by
    have hr : ContDiffAt ℝ ∞ (fun w : ℂ ↦ 1 - 2 / ‖w‖) f :=
      contDiffAt_const.sub (contDiffAt_const.div hn hn0)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp f hr
  exact (hc.mul contDiffAt_id).contDiffWithinAt

/-- Bound near `f = 3`: `‖outerFiberInv f - 1‖ ≤ 3 ‖f - 3‖` for `2 < ‖f‖`. -/
theorem norm_outerFiberInv_sub_one_le {f : ℂ} (hf : 2 < ‖f‖) :
    ‖outerFiberInv f - 1‖ ≤ 3 * ‖f - 3‖ := by
  have hn0 : 0 < ‖f‖ := lt_trans zero_lt_two hf
  have hrewrite : outerFiberInv f - 1 = (f - 3) + ((2 : ℝ) : ℂ) * (1 - f / (‖f‖ : ℂ)) := by
    dsimp only [outerFiberInv]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hn0.ne']
    ring
  have hunit : ‖(1 : ℂ) - f / (‖f‖ : ℂ)‖ ≤ ‖f - 3‖ := by
    have heq : (1 : ℂ) - f / (‖f‖ : ℂ) = (((‖f‖ - 3 : ℝ) : ℂ) - (f - 3)) / (‖f‖ : ℂ) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hn0.ne']
      ring
    rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hn0.le, div_le_iff₀ hn0]
    have habs : |‖f‖ - 3| ≤ ‖f - 3‖ := by
      have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      simpa only [h3] using abs_norm_sub_norm_le f (3 : ℂ)
    calc ‖((‖f‖ - 3 : ℝ) : ℂ) - (f - 3)‖
        ≤ ‖((‖f‖ - 3 : ℝ) : ℂ)‖ + ‖f - 3‖ := norm_sub_le _ _
      _ = |‖f‖ - 3| + ‖f - 3‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * ‖f - 3‖ := by linarith
      _ ≤ ‖f‖ * ‖f - 3‖ := mul_le_mul_of_nonneg_right hf.le (norm_nonneg _)
      _ = ‖f - 3‖ * ‖f‖ := mul_comm _ _
  calc ‖outerFiberInv f - 1‖
      ≤ ‖f - 3‖ + ‖((2 : ℝ) : ℂ) * (1 - f / (‖f‖ : ℂ))‖ := by
        rw [hrewrite]; exact norm_add_le _ _
    _ = ‖f - 3‖ + 2 * ‖(1 : ℂ) - f / (‖f‖ : ℂ)‖ := by simp
    _ ≤ 3 * ‖f - 3‖ := by linarith

/-- Seam 5 fiber map `z ↦ 2 - outerFiberMap z` onto `{f ∉ punctures ∧ 2 < ‖f - 2‖}`. -/
noncomputable def seamFiveFiberMap (z : ℂ) : ℂ := 2 - outerFiberMap z

/-- Seam 5 fiber inverse `f ↦ outerFiberInv (2 - f)`. -/
noncomputable def seamFiveFiberInv (f : ℂ) : ℂ := outerFiberInv (2 - f)

theorem seamFiveFiberInv_map {z : ℂ} (hz : z ≠ 0) :
    seamFiveFiberInv (seamFiveFiberMap z) = z := by
  simp [seamFiveFiberInv, seamFiveFiberMap, outerFiberInv_map hz]

theorem seamFiveFiberMap_inv {f : ℂ} (hf : 2 < ‖f - 2‖) :
    seamFiveFiberMap (seamFiveFiberInv f) = f := by
  have hf' : 2 < ‖(2 : ℂ) - f‖ := by rwa [norm_sub_rev]
  simp [seamFiveFiberMap, seamFiveFiberInv, outerFiberMap_inv hf']

theorem seamFiveFiberMap_mem {z : ℂ} (hz : z ∈ PantsShear.pants) :
    seamFiveFiberMap z ∉ punctures ∧ 2 < ‖seamFiveFiberMap z - 2‖ := by
  obtain ⟨hnp, hgt⟩ := outerFiberMap_mem hz
  have hn : 2 < ‖seamFiveFiberMap z - 2‖ := by
    simpa only [seamFiveFiberMap, sub_sub_cancel_left, norm_neg] using hgt
  refine ⟨?_, hn⟩
  simp only [punctures, mem_insert_iff, mem_singleton_iff]
  rintro (h | h | h)
  · apply hnp (.inr (.inr ?_))
    simp only [mem_singleton_iff]
    dsimp only [seamFiveFiberMap] at h
    linear_combination -h
  · rw [h] at hn; norm_num at hn
  · rw [h] at hn; norm_num at hn

theorem seamFiveFiberInv_mem {f : ℂ} (hf : f ∉ punctures) (hn : 2 < ‖f - 2‖) :
    seamFiveFiberInv f ∈ PantsShear.pants := by
  refine outerFiberInv_mem ?_ (by rwa [norm_sub_rev])
  simp only [punctures, mem_insert_iff, mem_singleton_iff] at hf ⊢
  rintro (h | h | h)
  · exact hf (.inr (.inr (by linear_combination -h)))
  · exact hf (.inr (.inl (by linear_combination -h)))
  · exact hf (.inl (by linear_combination -h))

theorem isOpen_compl_punctures_set : IsOpen {f : ℂ | f ∉ punctures} :=
  (Set.toFinite ({-1, 1, 3} : Set ℂ)).isClosed.isOpen_compl

/-! ### Injectivity across stationary `OSpace` charts -/

/-- Any two stationary charts in `OSpace` agree on inverse points only at equal `(f, w)`. -/
theorem stationaryRegionOSpaceChart_symm_inj
    (U V : TopologicalSpace.Opens (ℂ × ℂ))
    (hU : ∀ w f, (f, w) ∈ U → pw (-1) w f = f)
    (hV : ∀ w f, (f, w) ∈ V → pw (-1) w f = f)
    {p q : ℂ × ℂ}
    (hp : p ∈ (stationaryRegionOSpaceChart U hU).target)
    (hq : q ∈ (stationaryRegionOSpaceChart V hV).target)
    (heq : (stationaryRegionOSpaceChart U hU).symm p =
      (stationaryRegionOSpaceChart V hV).symm q) : p = q := by
  rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target] at hp hq
  have hb_eq : (stationaryRegionChart U hU).symm p = (stationaryRegionChart V hV).symm q :=
    OpenGlue.inl_injective heq
  have hproj_p : BundleSpace.proj ((stationaryRegionChart U hU).symm p) = p.2 := by
    rcases (Set.ext_iff.mp baseA_union_baseB p.2).mpr hp.2.2 with hb | hb
    · rw [stationaryRegionChart_symm_of_mem_baseA U hU p hp.1 hb hp.2.1]; rfl
    · rw [stationaryRegionChart_symm_of_mem_baseB U hU p hp.1 hb hp.2.1]; rfl
  have hproj_q : BundleSpace.proj ((stationaryRegionChart V hV).symm q) = q.2 := by
    rcases (Set.ext_iff.mp baseA_union_baseB q.2).mpr hq.2.2 with hb | hb
    · rw [stationaryRegionChart_symm_of_mem_baseA V hV q hq.1 hb hq.2.1]; rfl
    · rw [stationaryRegionChart_symm_of_mem_baseB V hV q hq.1 hb hq.2.1]; rfl
  have hw : p.2 = q.2 := hproj_p.symm.trans ((congrArg _ hb_eq).trans hproj_q)
  rcases (Set.ext_iff.mp baseA_union_baseB p.2).mpr hp.2.2 with hb | hb
  · rw [stationaryRegionChart_symm_of_mem_baseA U hU p hp.1 hb hp.2.1,
      stationaryRegionChart_symm_of_mem_baseA V hV q hq.1 (hw ▸ hb) hq.2.1] at hb_eq
    exact congrArg Subtype.val (OpenGlue.inl_injective hb_eq)
  · rw [stationaryRegionChart_symm_of_mem_baseB U hU p hp.1 hb hp.2.1,
      stationaryRegionChart_symm_of_mem_baseB V hV q hq.1 (hw ▸ hb) hq.2.1] at hb_eq
    exact congrArg Subtype.val (OpenGlue.inr_injective hb_eq)

/-! ### Tapered coordinate maps and pairwise-disjoint coordinate images -/

/-- Tapered radius `(1/16) σ(s) pantsTaper(z)` for seams `1` and `2`. -/
noncomputable def fiberSeamRadius (z : ℂ) (s : ℝ) : ℝ :=
  (1 / 16 : ℝ) * unitSigmoid s * pantsTaper z

/-- Tapered radius `(1/64) σ(s) pantsTaper(z)` for seams `4` and `5`. -/
noncomputable def baseSeamRadius (z : ℂ) (s : ℝ) : ℝ :=
  (1 / 64 : ℝ) * unitSigmoid s * pantsTaper z

theorem fiberSeamRadius_pos {z : ℂ} (hz : z ∈ PantsShear.pants) (s : ℝ) :
    0 < fiberSeamRadius z s := by
  unfold fiberSeamRadius
  exact mul_pos (mul_pos (by norm_num) (unitSigmoid_pos s)) (pantsTaper_pos hz)

theorem fiberSeamRadius_lt_bound {z : ℂ} (hz : z ∈ PantsShear.pants) (s : ℝ) :
    fiberSeamRadius z s < (1 / 16 : ℝ) * pantsTaper z := by
  unfold fiberSeamRadius
  nlinarith [unitSigmoid_lt_one s, pantsTaper_pos hz]

theorem baseSeamRadius_pos {z : ℂ} (hz : z ∈ PantsShear.pants) (s : ℝ) :
    0 < baseSeamRadius z s := by
  unfold baseSeamRadius
  exact mul_pos (mul_pos (by norm_num) (unitSigmoid_pos s)) (pantsTaper_pos hz)

theorem baseSeamRadius_lt_bound {z : ℂ} (hz : z ∈ PantsShear.pants) (s : ℝ) :
    baseSeamRadius z s < (1 / 64 : ℝ) * pantsTaper z := by
  unfold baseSeamRadius
  nlinarith [unitSigmoid_lt_one s, pantsTaper_pos hz]

/-- Coordinate map `Domain → ℂ × ℂ` for seam `1`. -/
noncomputable def seamOneCoord (p : Domain) : ℂ × ℂ :=
  (3 + (fiberSeamRadius p.2.1 p.2.2 : ℂ) * (p.1 : ℂ), (p.2.1 : ℂ))

/-- Coordinate image of seam `1` in `ℂ × ℂ`. -/
def seamOneImage : Set (ℂ × ℂ) :=
  {q | q.2 ∈ PantsShear.pants ∧ 0 < ‖q.1 - 3‖ ∧ ‖q.1 - 3‖ < (1 / 16 : ℝ) * pantsTaper q.2}

theorem isOpen_seamOneImage : IsOpen seamOneImage := by
  have hp : IsOpen {q : ℂ × ℂ | q.2 ∈ PantsShear.pants} :=
    PantsShear.isOpen_pants.preimage continuous_snd
  have h0 : IsOpen {q : ℂ × ℂ | (0 : ℝ) < ‖q.1 - 3‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.sub continuous_const))
  have hlt : IsOpen {q : ℂ × ℂ | ‖q.1 - 3‖ < (1 / 16 : ℝ) * pantsTaper q.2} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const))
      (continuous_const.mul (contDiff_pantsTaper.continuous.comp continuous_snd))
  exact hp.inter (h0.inter hlt)

theorem seamOneImage_subset_target : seamOneImage ⊆ seamOneChart.target := by
  intro q ⟨hq2, h0, hlt⟩
  rw [seamOneChart_target]
  exact ⟨⟨h0, lt_trans hlt (by nlinarith [pantsTaper_lt_one q.2])⟩, hq2⟩

theorem seamOneCoord_mem (p : Domain) : seamOneCoord p ∈ seamOneImage := by
  have hr0 := fiberSeamRadius_pos p.2.1.property p.2.2
  have hnorm : ‖(seamOneCoord p).1 - 3‖ = fiberSeamRadius p.2.1 p.2.2 := by
    simp [seamOneCoord, Real.norm_of_nonneg hr0.le]
  exact ⟨p.2.1.property, hnorm ▸ hr0, hnorm ▸ fiberSeamRadius_lt_bound p.2.1.property p.2.2⟩

/-- Coordinate map `Domain → ℂ × ℂ` for seam `2`, using the positive outer-hole meridian `1 / f`. -/
noncomputable def seamTwoCoord (p : Domain) : ℂ × ℂ :=
  (((fiberSeamRadius p.2.1 p.2.2)⁻¹ : ℂ) * ((p.1⁻¹ : Circle) : ℂ), (p.2.1 : ℂ))

/-- Coordinate image of seam `2` in `ℂ × ℂ`. -/
def seamTwoImage : Set (ℂ × ℂ) :=
  {q | q.2 ∈ PantsShear.pants ∧ 16 < pantsTaper q.2 * ‖q.1‖}

theorem seamTwoImage_norm_gt {q : ℂ × ℂ} (hq : q ∈ seamTwoImage) : 16 < ‖q.1‖ := by
  nlinarith [hq.2, pantsTaper_lt_one q.2, norm_nonneg q.1]

theorem seamTwoImage_subset_target : seamTwoImage ⊆ seamTwoChart.target := by
  intro q hq
  rw [seamTwoChart_target]
  exact ⟨lt_trans (by norm_num : (5 : ℝ) < 16) (seamTwoImage_norm_gt hq), hq.1⟩

theorem seamTwoCoord_mem (p : Domain) : seamTwoCoord p ∈ seamTwoImage := by
  have hr0 := fiberSeamRadius_pos p.2.1.property p.2.2
  have hr_lt := fiberSeamRadius_lt_bound p.2.1.property p.2.2
  have hnorm : ‖(seamTwoCoord p).1‖ = (fiberSeamRadius p.2.1 p.2.2)⁻¹ := by
    simp [seamTwoCoord, Real.norm_of_nonneg hr0.le]
  refine ⟨p.2.1.property, ?_⟩
  change 16 < pantsTaper p.2.1 * ‖(seamTwoCoord p).1‖
  rw [hnorm, ← div_eq_mul_inv, lt_div_iff₀ hr0]
  linarith

/-- Coordinate map `Domain → ℂ × ℂ` for seam `4`. -/
noncomputable def seamFourCoord (p : Domain) : ℂ × ℂ :=
  (outerFiberMap p.2.1, (baseSeamRadius p.2.1 p.2.2 : ℂ) * (p.1 : ℂ))

/-- Coordinate image of seam `4` in `ℂ × ℂ`. -/
def seamFourImage : Set (ℂ × ℂ) :=
  {q | q.1 ∉ punctures ∧ 2 < ‖q.1‖ ∧ 0 < ‖q.2‖ ∧
    ‖q.2‖ < (1 / 64 : ℝ) * pantsTaper (outerFiberInv q.1)}

theorem seamFourImage_subset_target : seamFourImage ⊆ seamFourChart.target := by
  intro q ⟨hp, hgt, hw0, hwlt⟩
  rw [seamFourChart_target]
  refine ⟨⟨hp, hgt⟩, ?_, ?_⟩
  · simpa only [sub_zero] using hw0
  · simpa only [sub_zero] using lt_trans hwlt (by nlinarith [pantsTaper_lt_one (outerFiberInv q.1)])

theorem seamFourCoord_mem (p : Domain) : seamFourCoord p ∈ seamFourImage := by
  obtain ⟨hp, hgt⟩ := outerFiberMap_mem p.2.1.property
  have hr0 := baseSeamRadius_pos p.2.1.property p.2.2
  have hnorm : ‖(seamFourCoord p).2‖ = baseSeamRadius p.2.1 p.2.2 := by
    simp [seamFourCoord, Real.norm_of_nonneg hr0.le]
  refine ⟨hp, hgt, hnorm ▸ hr0, ?_⟩
  change ‖(seamFourCoord p).2‖ < (1 / 64 : ℝ) * pantsTaper (outerFiberInv (outerFiberMap p.2.1))
  rw [hnorm, outerFiberInv_map p.2.1.property.1]
  exact baseSeamRadius_lt_bound p.2.1.property p.2.2

/-- Coordinate map `Domain → ℂ × ℂ` for seam `5`. -/
noncomputable def seamFiveCoord (p : Domain) : ℂ × ℂ :=
  (seamFiveFiberMap p.2.1, 1 + (baseSeamRadius p.2.1 p.2.2 : ℂ) * (p.1 : ℂ))

/-- Coordinate image of seam `5` in `ℂ × ℂ`. -/
def seamFiveImage : Set (ℂ × ℂ) :=
  {q | q.1 ∉ punctures ∧ 2 < ‖q.1 - 2‖ ∧ 0 < ‖q.2 - 1‖ ∧
    ‖q.2 - 1‖ < (1 / 64 : ℝ) * pantsTaper (seamFiveFiberInv q.1)}

theorem seamFiveImage_subset_target : seamFiveImage ⊆ seamFiveChart.target := by
  intro q ⟨hp, hgt, hw0, hwlt⟩
  rw [seamFiveChart_target]
  exact ⟨⟨hp, hgt⟩, hw0, lt_trans hwlt (by nlinarith [pantsTaper_lt_one (seamFiveFiberInv q.1)])⟩

theorem seamFiveCoord_mem (p : Domain) : seamFiveCoord p ∈ seamFiveImage := by
  obtain ⟨hp, hgt⟩ := seamFiveFiberMap_mem p.2.1.property
  have hr0 := baseSeamRadius_pos p.2.1.property p.2.2
  have hnorm : ‖(seamFiveCoord p).2 - 1‖ = baseSeamRadius p.2.1 p.2.2 := by
    simp [seamFiveCoord, Real.norm_of_nonneg hr0.le]
  refine ⟨hp, hgt, hnorm ▸ hr0, ?_⟩
  change ‖(seamFiveCoord p).2 - 1‖ <
    (1 / 64 : ℝ) * pantsTaper (seamFiveFiberInv (seamFiveFiberMap p.2.1))
  rw [hnorm, seamFiveFiberInv_map p.2.1.property.1]
  exact baseSeamRadius_lt_bound p.2.1.property p.2.2

theorem disjoint_seamOneImage_seamTwoImage : Disjoint seamOneImage seamTwoImage := by
  rw [Set.disjoint_left]
  intro q h1 h2
  have hn16 : 16 < ‖q.1‖ := seamTwoImage_norm_gt h2
  have hlt : ‖q.1 - 3‖ < 1 / 16 := lt_trans h1.2.2 (by nlinarith [pantsTaper_lt_one q.2])
  have htri : ‖q.1‖ ≤ ‖q.1 - 3‖ + 3 := by
    calc ‖q.1‖ = ‖(q.1 - 3) + 3‖ := congrArg norm (by ring)
      _ ≤ ‖q.1 - 3‖ + ‖(3 : ℂ)‖ := norm_add_le _ _
      _ = ‖q.1 - 3‖ + 3 := by norm_num
  linarith

theorem disjoint_seamFourImage_seamFiveImage : Disjoint seamFourImage seamFiveImage := by
  rw [Set.disjoint_left]
  intro q h4 h5
  have h4lt : ‖q.2‖ < 1 / 64 :=
    lt_trans h4.2.2.2 (by nlinarith [pantsTaper_lt_one (outerFiberInv q.1)])
  have h5lt : ‖q.2 - 1‖ < 1 / 64 :=
    lt_trans h5.2.2.2 (by nlinarith [pantsTaper_lt_one (seamFiveFiberInv q.1)])
  have htri : (1 : ℝ) ≤ ‖q.2‖ + ‖q.2 - 1‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
      _ = ‖q.2 - (q.2 - 1)‖ := congrArg norm (by ring)
      _ ≤ ‖q.2‖ + ‖q.2 - 1‖ := norm_sub_le _ _
  linarith

theorem disjoint_seamOneImage_seamFourImage : Disjoint seamOneImage seamFourImage := by
  rw [Set.disjoint_left]
  intro q h1 h4
  have hq1_lt : ‖q.1 - 3‖ < 1 / 16 := lt_trans h1.2.2 (by nlinarith [pantsTaper_lt_one q.2])
  have hq2_lt : ‖q.2‖ < 1 / 64 :=
    lt_trans h4.2.2.2 (by nlinarith [pantsTaper_lt_one (outerFiberInv q.1)])
  have hb1 : ‖q.1 - 3‖ < (1 / 16 : ℝ) * ‖q.2‖ ^ 2 :=
    lt_of_lt_of_le h1.2.2 (by nlinarith [pantsTaper_le_norm_sq q.2])
  have hinv_le : ‖outerFiberInv q.1 - 1‖ ≤ 3 * ‖q.1 - 3‖ :=
    norm_outerFiberInv_sub_one_le h4.2.1
  have hinv_sq : pantsTaper (outerFiberInv q.1) ≤ 9 * ‖q.1 - 3‖ ^ 2 :=
    le_trans (pantsTaper_le_sub_one_sq _) (by nlinarith [norm_nonneg (outerFiberInv q.1 - 1)])
  have hb4 : ‖q.2‖ < (9 / 64 : ℝ) * ‖q.1 - 3‖ ^ 2 :=
    lt_of_lt_of_le h4.2.2.2 (by linarith)
  nlinarith [norm_nonneg (q.1 - 3), norm_nonneg q.2]

theorem disjoint_seamOneImage_seamFiveImage : Disjoint seamOneImage seamFiveImage := by
  rw [Set.disjoint_left]
  intro q h1 h5
  have hq1_lt : ‖q.1 - 3‖ < 1 / 16 := lt_trans h1.2.2 (by nlinarith [pantsTaper_lt_one q.2])
  have hsub2 : ‖q.1 - 2‖ ≤ ‖q.1 - 3‖ + 1 := by
    calc ‖q.1 - 2‖ = ‖(q.1 - 3) + 1‖ := congrArg norm (by ring)
      _ ≤ ‖q.1 - 3‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖q.1 - 3‖ + 1 := by norm_num
  linarith [h5.2.1]

theorem disjoint_seamTwoImage_seamFourImage : Disjoint seamTwoImage seamFourImage := by
  rw [Set.disjoint_left]
  intro q h2 h4
  have hn16 : 16 < ‖q.1‖ := seamTwoImage_norm_gt h2
  have hq2_lt : ‖q.2‖ < 1 / 64 :=
    lt_trans h4.2.2.2 (by nlinarith [pantsTaper_lt_one (outerFiberInv q.1)])
  have hb2 : 16 < ‖q.2‖ ^ 2 * ‖q.1‖ :=
    lt_of_lt_of_le h2.2 (mul_le_mul_of_nonneg_right (pantsTaper_le_norm_sq q.2) (norm_nonneg q.1))
  have hinv_norm : ‖outerFiberInv q.1‖ = ‖q.1‖ - 2 := norm_outerFiberInv h4.2.1
  have hmul_le : pantsTaper (outerFiberInv q.1) * (‖q.1‖ - 2) ^ 2 ≤ 1 := by
    simpa only [hinv_norm] using pantsTaper_mul_norm_sq_le_one (outerFiberInv q.1)
  have hhalf : (1 / 4 : ℝ) * ‖q.1‖ ^ 2 ≤ (‖q.1‖ - 2) ^ 2 := by nlinarith
  have htp_bound : pantsTaper (outerFiberInv q.1) * ((1 / 4 : ℝ) * ‖q.1‖ ^ 2) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hhalf (pantsTaper_nonneg _)) hmul_le
  have hprod : ‖q.2‖ * ‖q.1‖ ^ 2 < 1 / 16 := by
    have h4' := mul_lt_mul_of_pos_right h4.2.2.2 (sq_pos_of_pos (lt_trans (by norm_num) hn16))
    nlinarith
  nlinarith [norm_nonneg q.2]

theorem disjoint_seamTwoImage_seamFiveImage : Disjoint seamTwoImage seamFiveImage := by
  rw [Set.disjoint_left]
  intro q h2 h5
  have hn16 : 16 < ‖q.1‖ := seamTwoImage_norm_gt h2
  have hq2_lt : ‖q.2 - 1‖ < 1 / 64 :=
    lt_trans h5.2.2.2 (by nlinarith [pantsTaper_lt_one (seamFiveFiberInv q.1)])
  have hb2 : 16 < ‖q.2 - 1‖ ^ 2 * ‖q.1‖ :=
    lt_of_lt_of_le h2.2
      (mul_le_mul_of_nonneg_right (pantsTaper_le_sub_one_sq q.2) (norm_nonneg q.1))
  have h2q : 2 < ‖(2 : ℂ) - q.1‖ := by rw [norm_sub_rev]; exact h5.2.1
  have hinv_norm : ‖seamFiveFiberInv q.1‖ = ‖q.1 - 2‖ - 2 := by
    rw [seamFiveFiberInv, norm_outerFiberInv h2q, norm_sub_rev]
  have htri : ‖q.1‖ - 2 ≤ ‖q.1 - 2‖ := by
    calc ‖q.1‖ - 2 = ‖q.1‖ - ‖(2 : ℂ)‖ := by norm_num
      _ ≤ ‖q.1 - 2‖ := norm_sub_norm_le _ _
  have hmul_le : pantsTaper (seamFiveFiberInv q.1) * (‖q.1 - 2‖ - 2) ^ 2 ≤ 1 := by
    simpa only [hinv_norm] using pantsTaper_mul_norm_sq_le_one (seamFiveFiberInv q.1)
  have hhalf : (1 / 4 : ℝ) * ‖q.1‖ ^ 2 ≤ (‖q.1 - 2‖ - 2) ^ 2 := by nlinarith
  have htp_bound : pantsTaper (seamFiveFiberInv q.1) * ((1 / 4 : ℝ) * ‖q.1‖ ^ 2) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hhalf (pantsTaper_nonneg _)) hmul_le
  have hprod : ‖q.2 - 1‖ * ‖q.1‖ ^ 2 < 1 / 16 := by
    have h5' := mul_lt_mul_of_pos_right h5.2.2.2 (sq_pos_of_pos (lt_trans (by norm_num) hn16))
    nlinarith
  nlinarith [norm_nonneg (q.2 - 1)]

end ExoticS4.KnotBar
