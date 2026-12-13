import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Relative smoothing of a signed scalar depth

Choose a common positive affine slope strictly smaller than both slopes at
the seam. The outward-increasing cutoff and the displacement from that line
have matching signs in the derivative error term (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).

Given the smooth functions and positivity hypotheses below, these are
local coordinate results. Identification of the supplied functions with
a particular physical collar comparison remains separate.
-/

open Set Filter Topology TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private def weight (a t : ℝ) := Real.smoothTransition (t/a-1)

private theorem weight_smooth (a : ℝ) : ContDiff ℝ ∞ (weight a) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem weight_mono {a : ℝ} (ha : 0 < a) : Monotone (weight a) :=
  Real.smoothTransition.monotone.comp fun _ _ h ↦
    sub_le_sub_right (div_le_div_of_nonneg_right h ha.le) _

private theorem weight_zero {a t : ℝ} (ha : 0 < a) (ht : t ≤ a) : weight a t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one ha).mpr ht))

private theorem weight_one {a t : ℝ} (ha : 0 < a) (ht : 2 * a ≤ t) : weight a t = 1 :=
  Real.smoothTransition.one_of_one_le (by have := (le_div_iff₀ ha).mpr ht; linarith)

/-- Given two scalar depth functions and a radius and slope, combine them
with cutoffs that equal the affine function on the inner band.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def splice (a c : ℝ) (left right : ℝ → ℝ) (t : ℝ) :=
  c*t + weight a t * (right t-c*t) + weight a (-t) * (left t-c*t)

/-- Given a positive radius and a point in its closed inner interval,
the scalar splice equals the affine function there.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem splice_affine {a : ℝ} (ha : 0 < a) (c : ℝ) (left right : ℝ → ℝ)
    {t : ℝ} (ht : |t| ≤ a) : splice a c left right t = c*t := by
  rw [splice,weight_zero ha (abs_le.mp ht).2,weight_zero ha (by linarith [(abs_le.mp ht).1])]
  ring

/-- Given a positive radius and a point beyond twice that radius,
the scalar splice equals the supplied positive-depth function.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem splice_right {a : ℝ} (ha : 0 < a) (c : ℝ) (left right : ℝ → ℝ)
    {t : ℝ} (ht : 2 * a ≤ t) : splice a c left right t = right t := by
  rw [splice,weight_one ha ht,weight_zero ha (by linarith : -t ≤ a)]
  ring

/-- Given a positive radius and a point below minus twice that radius,
the scalar splice equals the supplied negative-depth function.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem splice_left {a : ℝ} (ha : 0 < a) (c : ℝ) (left right : ℝ → ℝ)
    {t : ℝ} (ht : t ≤ -(2 * a)) : splice a c left right t = left t := by
  rw [splice,weight_zero ha (by linarith : t ≤ a),weight_one ha (by linarith : 2*a ≤ -t)]
  ring

/-- Given two scalar functions smooth on a common domain, their splice
is smooth on that domain.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem splice_smooth {S : Set ℝ} {left right : ℝ → ℝ}
    (hl : ContDiffOn ℝ ∞ left S) (hr : ContDiffOn ℝ ∞ right S) (a c : ℝ) :
    ContDiffOn ℝ ∞ (splice a c left right) S := by
  have hc : ContDiffOn ℝ ∞ (fun t : ℝ ↦ c*t) S := contDiffOn_const.mul contDiffOn_id
  exact (hc.add ((weight_smooth a).contDiffOn.mul (hr.sub hc))).add
    (((weight_smooth a).comp contDiff_id.neg).contDiffOn.mul (hl.sub hc))

private theorem displacement {f : ℝ → ℝ} {c d : ℝ}
    (hf : ∀ t ∈ Ioo (-d) d, DifferentiableAt ℝ f t)
    (hder : ∀ t ∈ Ioo (-d) d, c < deriv f t) :
    MonotoneOn (fun t ↦ f t-c*t) (Ioo (-d) d) := by
  apply (strictMonoOn_of_deriv_pos (convex_Ioo _ _) _ _).monotoneOn
  · exact fun t ht ↦
      ((hf t ht).continuousAt.sub (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
  · intro t ht
    rw [isOpen_Ioo.interior_eq] at ht
    have H := (hf t ht).hasDerivAt.sub ((hasDerivAt_id t).const_mul c)
    change 0 < deriv (f - fun y ↦ c * id y) t
    rw [H.deriv,mul_one]
    exact sub_pos.mpr (hder t ht)

private theorem derivative_pos {a c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    {left right : ℝ → ℝ} (hl₀ : left 0 = 0) (hr₀ : right 0 = 0)
    (hl : ∀ t ∈ Ioo (-d) d, DifferentiableAt ℝ left t)
    (hr : ∀ t ∈ Ioo (-d) d, DifferentiableAt ℝ right t)
    (hl' : ∀ t ∈ Ioo (-d) d, c < deriv left t)
    (hr' : ∀ t ∈ Ioo (-d) d, c < deriv right t)
    (t : ℝ) (ht : t ∈ Ioo (-d) d) : 0 < deriv (splice a c left right) t := by
  have hz : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr hd,hd⟩
  have hw (x : ℝ) := ((weight_smooth a).differentiable (by simp) x).hasDerivAt
  have hlin := (hasDerivAt_id t).const_mul c
  have hp := hlin.add ((hw t).mul ((hr t ht).hasDerivAt.sub hlin))
  have hm := ((hw (-t)).comp t (hasDerivAt_id t).neg).mul ((hl t ht).hasDerivAt.sub hlin)
  have he := (hp.add hm).deriv
  change deriv (splice a c left right) t = _ at he
  rw [he]
  simp only [mul_one,id_eq,mul_neg,Function.comp_apply,Pi.sub_apply]
  have hw' (x : ℝ) : 0 ≤ deriv (weight a) x := (weight_mono ha).deriv_nonneg
  have hw₀ (x : ℝ) : 0 ≤ weight a x := Real.smoothTransition.nonneg _
  have hp' := sub_pos.mpr (hr' t ht)
  have hm' := sub_pos.mpr (hl' t ht)
  have hzero (x : ℝ) (hx : x < a) : deriv (weight a) x = 0 := by
    have heq : weight a =ᶠ[𝓝 x] fun _ ↦ 0 := (gt_mem_nhds hx).mono fun _ hy ↦ weight_zero ha hy.le
    rw [heq.deriv_eq,deriv_const]
  rcases le_total 0 t with hh|hh
  · have hs := displacement hr hr' hz ht hh
    simp only [hr₀,mul_zero,sub_zero] at hs
    rw [hzero (-t) (by linarith),weight_zero ha (by linarith : -t ≤ a)]
    nlinarith [mul_nonneg (hw' t) hs,mul_nonneg (hw₀ t) hp'.le]
  · have hs := displacement hl hl' ht hz hh
    simp only [hl₀,mul_zero,sub_zero] at hs
    rw [hzero t (by linarith),weight_zero ha (by linarith : t ≤ a)]
    nlinarith [mul_nonneg (hw' (-t)) (neg_nonneg.mpr hs),mul_nonneg (hw₀ (-t)) hm'.le]

/-- Given two smooth scalar functions on an open neighborhood of zero,
both vanishing at zero, a positive slope below both derivatives at zero,
and a positive support radius, construct a splice equal to that affine function
near zero and to the supplied functions beyond the transition. Its derivative
is positive and it has local smooth inverses throughout a smaller open interval.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_splice_of_slope {S : Set ℝ} (hS : IsOpen S) (h₀ : (0 : ℝ) ∈ S)
    {left right : ℝ → ℝ} (hl : ContDiffOn ℝ ∞ left S) (hr : ContDiffOn ℝ ∞ right S)
    (hl₀ : left 0 = 0) (hr₀ : right 0 = 0) {c R : ℝ} (hc : 0 < c)
    (hcl : c < deriv left 0) (hcr : c < deriv right 0) (hR : 0 < R) :
    ∃ a d : ℝ, 0 < a ∧ 2*a < d ∧ d < R ∧ Ioo (-d) d ⊆ S ∧
      let g := splice a c left right
      (∀ t, |t| ≤ a → g t = c*t) ∧ (∀ t, t ≤ -(2*a) → g t = left t) ∧
      (∀ t, 2*a ≤ t → g t = right t) ∧ ContDiffOn ℝ ∞ g S ∧
      StrictMonoOn g (Ioo (-d) d) ∧ ∀ t ∈ Ioo (-d) d, 0 < deriv g t ∧
        IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ g t := by
  have hlc := (hl.continuousOn_deriv_of_isOpen hS (by simp)).continuousAt (hS.mem_nhds h₀)
  have hrc := (hr.continuousOn_deriv_of_isOpen hS (by simp)).continuousAt (hS.mem_nhds h₀)
  have hSn : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ S := hS.mem_nhds h₀
  have hln : ∀ᶠ x in 𝓝 (0 : ℝ), c < deriv left x := hlc.preimage_mem_nhds (Ioi_mem_nhds hcl)
  have hrn : ∀ᶠ x in 𝓝 (0 : ℝ), c < deriv right x := hrc.preimage_mem_nhds (Ioi_mem_nhds hcr)
  have he : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ S ∧ c < deriv left x ∧ c < deriv right x :=
    hSn.and (hln.and hrn)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  let d := min ε R / 2
  have hd : 0 < d := half_pos (lt_min hε hR)
  have hdε : d < ε := lt_of_lt_of_le (half_lt_self (lt_min hε hR)) (min_le_left _ _)
  have hdR : d < R := lt_of_lt_of_le (half_lt_self (lt_min hε hR)) (min_le_right _ _)
  have hall (x : ℝ) (hx : x ∈ Ioo (-d) d) : x ∈ S ∧ c < deriv left x ∧ c < deriv right x := by
    apply hball
    simpa [Metric.mem_ball,Real.dist_eq] using (abs_lt.mpr hx).trans hdε
  let a := d/4
  have ha : 0 < a := by dsimp [a]; positivity
  have hsub : Ioo (-d) d ⊆ S := fun x hx ↦ (hall x hx).1
  let g := splice a c left right
  have hg : ContDiffOn ℝ ∞ g S := splice_smooth hl hr a c
  have hpos (t : ℝ) (ht : t ∈ Ioo (-d) d) : 0 < deriv g t :=
    derivative_pos ha hc hd hl₀ hr₀
      (fun x hx ↦ (hl.contDiffAt (hS.mem_nhds (hsub hx))).differentiableAt (by simp))
      (fun x hx ↦ (hr.contDiffAt (hS.mem_nhds (hsub hx))).differentiableAt (by simp))
      (fun x hx ↦ (hall x hx).2.1) (fun x hx ↦ (hall x hx).2.2) t ht
  refine ⟨a,d,ha,by dsimp [a]; linarith,hdR,hsub,fun _ ↦ splice_affine ha c left right,
    fun _ ↦ splice_left ha c left right,fun _ ↦ splice_right ha c left right,hg,
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hg.continuousOn.mono hsub)
      (fun t ht ↦ hpos t (interior_subset ht)),fun t ht ↦ ⟨hpos t ht,?_⟩⟩
  apply isLocalDiffeomorphAt_of_injective_mfderiv hg.contMDiffOn hS (hsub ht)
    BoundarylessManifold.isInteriorPoint (by simp) _ rfl
  rw [mfderiv_eq_fderiv]
  change Function.Injective (fderiv ℝ g t : ℝ → ℝ)
  intro v w h
  change (fderiv ℝ g t) v = (fderiv ℝ g t) w at h
  rw [fderiv_eq_smul_deriv,fderiv_eq_smul_deriv] at h
  exact mul_right_cancel₀ (hpos t ht).ne' h

/-- Given two scalar functions smooth on a common open neighborhood of zero,
both vanishing at zero with positive derivatives, and a positive support radius,
construct an affine central interpolation with positive derivative and local
smooth inverses on a smaller interval containing the transition.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_relative_smoothing {S : Set ℝ} (hS : IsOpen S) (h₀ : (0 : ℝ) ∈ S)
    {left right : ℝ → ℝ} (hl : ContDiffOn ℝ ∞ left S) (hr : ContDiffOn ℝ ∞ right S)
    (hl₀ : left 0 = 0) (hr₀ : right 0 = 0) (hl' : 0 < deriv left 0)
    (hr' : 0 < deriv right 0) {R : ℝ} (hR : 0 < R) :
    ∃ (g : ℝ → ℝ) (c a d : ℝ), 0 < c ∧ 0 < a ∧ 2*a < d ∧ d < R ∧ Ioo (-d) d ⊆ S ∧
      (∀ t, |t| ≤ a → g t = c*t) ∧ (∀ t, t ≤ -(2*a) → g t = left t) ∧
      (∀ t, 2*a ≤ t → g t = right t) ∧ ContDiffOn ℝ ∞ g S ∧
      StrictMonoOn g (Ioo (-d) d) ∧ ∀ t ∈ Ioo (-d) d, 0 < deriv g t ∧
        IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ g t := by
  let c := min (deriv left 0) (deriv right 0) / 2
  have hc : 0 < c := half_pos (lt_min hl' hr')
  have hc' := half_lt_self (lt_min hl' hr')
  obtain ⟨a,d,ha,had,hd,hsub,hg⟩ := exists_splice_of_slope hS h₀ hl hr hl₀ hr₀ hc
    (hc'.trans_le (min_le_left _ _)) (hc'.trans_le (min_le_right _ _)) hR
  exact ⟨splice a c left right,c,a,d,hc,ha,had,hd,hsub,hg⟩

end ExoticS4.KnotBar.SignedDepth
