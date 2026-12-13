module

public import ExoticS4.Paper.Manifold.ProductBarPlaneEnds
import TauCeti.Geometry.Manifold.Diffeomorph.Germ
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A smooth change of the normal coordinate at the external cuff

Choose a cut at a regular level of the opened radius. The logarithmic
radius on a neighborhood of that level extends to a smooth increasing odd
coordinate across the middle of the external annulus (X l.649–656,
1619–1624).
-/

public noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

local notation "R" => openedExternalRadius

theorem radius_strictMono : StrictMonoOn R (Ici 0) := by
  intro s hs t _ h
  have hlt : Real.sqrt (1 / 2 : ℝ) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)
  unfold openedExternalRadius
  rw [externalHeightDiffeomorph_val, externalHeightDiffeomorph_val]
  apply collapseRadius_strictMono (Real.sqrt_nonneg _) hlt
  apply Real.sqrt_lt_sqrt (by positivity)
  apply add_lt_add_right
  have hn := div_nonneg (show 0 ≤ Real.arctan s by
    simpa only [Real.arctan_zero] using Real.arctan_mono (show 0 ≤ s from hs))
    Real.pi_div_two_pos.le
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_right (Real.arctan_strictMono h)
    Real.pi_div_two_pos) hn (by decide)

private theorem radius_smooth : ContDiff ℝ ∞ R := by
  have he : R = collapseRadius (Real.sqrt (1 / 2)) 1 ∘
      fun t => Real.sqrt (1 / 2 + (Real.arctan t / (Real.pi / 2)) ^ 2) := by
    funext t
    rw [openedExternalRadius, Function.comp_apply, externalHeightDiffeomorph_val]
  rw [he]
  apply (collapseRadius_contDiff _ _).comp
  apply ContDiff.sqrt
  · have h : ContDiff ℝ ∞ Real.arctan := Real.contDiff_arctan
    fun_prop
  · intro x
    positivity

private theorem radius_regular {ε : ℝ} (he : 0 < ε) :
    ∃ a ∈ Ioo 0 ε, R a < 1 / 3 ∧ 0 < deriv R a := by
  have h : ∀ᶠ s in 𝓝 (0 : ℝ), R s < 1 / 3 :=
    openedExternalRadius_continuous.continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp h
  let b := min δ ε
  have hb : 0 < b := lt_min hδ he
  obtain ⟨a, ha, hda⟩ := exists_deriv_eq_slope R hb openedExternalRadius_continuous.continuousOn
    (radius_smooth.differentiable (by simp)).differentiableOn
  refine ⟨a, ⟨ha.1, ha.2.trans_le (min_le_right _ _)⟩, h ?_, ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_pos ha.1]
    exact ha.2.trans_le (min_le_left _ _)
  · rw [hda, openedExternalRadius_zero, sub_zero, sub_zero]
    exact div_pos (openedExternalRadius_pos hb) hb

private def flip : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toEquiv := Equiv.neg ℝ
  contMDiff_toFun := contMDiff_id.neg
  contMDiff_invFun := contMDiff_id.neg

private theorem odd_extension {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ g t) (hfix : g a = a) (hpos : 0 < deriv g a) :
    ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono φ ∧ (∀ x, φ (-x) = -φ x) ∧ φ =ᶠ[𝓝 a] g := by
  have det : 0 < (fderiv ℝ g a).det := by
    change 0 < LinearMap.det (fderiv ℝ g a).toLinearMap
    rw [LinearMap.det_ring]
    exact hpos
  obtain ⟨ψ, K, _, sub, hψ, heq⟩ :=
    TauCeti.exists_diffeomorph_eventuallyEq_of_det_fderiv_pos (n := ⊤) le_top
      h hfix det (Ioi_mem_nhds ha)
  have fixed (x : ℝ) (hx : x ≤ 0) : ψ x = x := hψ (fun h => hx.not_gt (sub h))
  have pos : StrictMono ψ := by
    refine (ψ.continuous.strictMono_of_inj ψ.injective).resolve_right ?_
    intro hn
    have hlt := hn neg_one_lt_zero
    rw [fixed _ le_rfl, fixed _ neg_one_lt_zero.le] at hlt
    linarith
  let φ := ψ.trans (flip.trans (ψ.trans flip))
  have eq (x) : φ x = ψ x - ψ (-x) - x := by
    change -ψ (-ψ x) = ψ x - ψ (-x) - x
    rcases le_total 0 x with hx | hx
    · have hp := pos.monotone hx
      rw [fixed 0 le_rfl] at hp
      rw [fixed _ (neg_nonpos.mpr hp), fixed _ (neg_nonpos.mpr hx)]
      ring
    · rw [fixed x hx]
      ring
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x y hxy
    change -ψ (-ψ x) < -ψ (-ψ y)
    exact neg_lt_neg (pos (neg_lt_neg (pos hxy)))
  · intro x
    rw [eq, eq, neg_neg]
    ring
  · filter_upwards [heq, Ioi_mem_nhds ha] with x he hx
    have hp := pos hx
    rw [fixed 0 le_rfl] at hp
    change -ψ (-ψ x) = g x
    rw [fixed _ (neg_nonpos.mpr hp.le), neg_neg, he]

/-- Given a positive upper bound for the cut level, choose a regular cut
below it and a constant rescaling of the planar radius that agrees locally
with the exponential of an odd smooth coordinate (X l.649–656). -/
theorem exists_radius {ε : ℝ} (he : 0 < ε) :
    ∃ a ∈ Ioo 0 ε, ∃ k > 0, ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono φ ∧
      (∀ x, φ (-x) = -φ x) ∧ φ a = a ∧ 2 * R a < 1 ∧
      ∀ᶠ t in 𝓝 a, 2 * R t = k * Real.exp (φ t) := by
  obtain ⟨a, ha, hsmall, hd⟩ := radius_regular he
  let g := fun t => a + (Real.log (R t) - Real.log (R a))
  have hg : ∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ g t := by
    filter_upwards [Ioi_mem_nhds ha.1] with t ht
    have hn := (openedExternalRadius_pos ht).ne'
    exact contDiffAt_const.add ((radius_smooth.contDiffAt.log hn).sub contDiffAt_const)
  have hfix : g a = a := by simp [g]
  have hp := openedExternalRadius_pos ha.1
  have hpos : 0 < deriv g a := by
    have hda := (radius_smooth.differentiable (by simp) a).hasDerivAt.log hp.ne'
    rw [show deriv g a = _ from ((hda.sub_const (Real.log (R a))).const_add a).deriv]
    exact div_pos hd hp
  obtain ⟨φ, mono, odd, eq⟩ := odd_extension ha.1 hg hfix hpos
  refine ⟨a, ha, 2 * R a * Real.exp (-a), by positivity, φ, mono, odd,
    eq.eq_of_nhds.trans hfix, by linarith, ?_⟩
  filter_upwards [Ioi_mem_nhds ha.1, eq] with t ht heq
  rw [heq]
  unfold g
  rw [Real.exp_add, Real.exp_sub, Real.exp_log hp,
    Real.exp_log (openedExternalRadius_pos ht), Real.exp_neg]
  field_simp

end ExoticS4.KnotBar.ProductBar.Plane
