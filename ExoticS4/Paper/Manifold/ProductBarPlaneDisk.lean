module

public import ExoticS4.Paper.Manifold.ProductBarPlaneCircle
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Configuration
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.Diffeomorph

/-! # The two complementary disks with their marked punctures

Expand the open unit disk to the plane, mapping the circle of radius
`exp (-1)` to the circle of radius two. A diffeomorphism supported in
the latter disk takes the ordered pair of punctures to zero and one
without changing this boundary parametrization (X l.649–656, 1619–1624).
-/

public noncomputable section

open Set Metric OpenPartialHomeomorph
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

private def expand : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ where
  __ := univUnitBall.symm
  contMDiffOn_toFun := contDiffOn_univUnitBall_symm.contMDiffOn
  contMDiffOn_invFun := contDiff_univUnitBall.contMDiff.contMDiffOn

private theorem expand_apply (z : ℂ) :
    expand z = (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • z :=
  univUnitBall_symm_apply z

private theorem expand_source : expand.source = ball 0 1 := univUnitBall_target

private theorem expand_target : expand.target = univ := univUnitBall_source

private theorem rescale {a r : ℝ} (ha : 0 < a) (hr : a < r) (hr1 : r < 1) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      e.source = ball 0 1 ∧ e.target = univ ∧
      ‖e 0‖ < 2 ∧ ‖e a‖ < 2 ∧ ∀ u : Circle, e (r • (u : ℂ)) = 2 * (u : ℂ) := by
  let h := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  have hr0 := ha.trans hr
  have hp : 0 < h r := Real.sqrt_pos.mpr (by nlinarith)
  have hlt : h r < h a :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have ha' := hp.trans hlt
  let c := 2 * h r / r
  have hc : 0 < c := by unfold c; positivity
  let s : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := Diffeomorph.smulAdd ∞ c 0 hc.ne'
  let e := expand.trans s.toPartialDiffeomorph
  have he (z : ℂ) : e z = (c * (h ‖z‖)⁻¹) • z := by
    change s (expand z) = _
    rw [expand_apply]
    simp only [s, Diffeomorph.smulAdd_apply, add_zero, smul_smul, h]
  refine ⟨e, ?_, ?_, ?_, ?_, fun u => ?_⟩
  · change expand.source ∩ expand ⁻¹' univ = _
    rw [expand_source, preimage_univ, inter_univ]
  · change univ ∩ s.symm ⁻¹' expand.target = _
    rw [expand_target, preimage_univ, inter_univ]
  · simp [he]
  · rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg (by positivity)]
    have hmul := (mul_lt_mul_of_pos_right hlt ha).trans (mul_lt_mul_of_pos_left hr ha')
    unfold c
    field_simp
    nlinarith
  · rw [he, norm_smul, Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one, smul_smul]
    have he' : c * (h r)⁻¹ * r = 2 := by unfold c; field_simp
    rw [he', Complex.real_smul, Complex.ofReal_ofNat]

/-- Labels in the plane corresponding to the first and second leg of a
pair of pants (X l.649–656). -/
@[expose] def label (b : Bool) : ℂ := if b then 0 else 1

theorem label_injective : Function.Injective label := by
  intro b c h
  cases b <;> cases c <;> simp_all [label]

private theorem order_points {f : Bool → ℂ} (hf : Function.Injective f)
    (h : ∀ b, ‖f b‖ < 2) :
    ∃ ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, (∀ b, ψ (f b) = label b) ∧
      ∀ z : ℂ, ‖z‖ = 2 → ψ z = z := by
  have hdim : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  obtain ⟨Φ, K, _, hK, hΦ, he⟩ := TauCeti.exists_diffeotopy_final_comp_eq_of_isPreconnected
    (m := ⊤) (n := ⊤) hdim (by simp) le_top isOpen_ball isPreconnected_ball
    hf label_injective (fun b => mem_ball_zero_iff.mpr (h b))
    (by intro b; cases b <;> norm_num [label, mem_ball_zero_iff])
  refine ⟨Φ.final, fun b => congrFun he b, fun z hz => ?_⟩
  rw [TauCeti.Diffeotopy.final_apply]
  exact hΦ 1 (fun h => hz.not_lt (mem_ball_zero_iff.mp (hK h)))

namespace MarkedPlane

variable (m : MarkedPlane)

theorem point_lt (i b : Bool) : ‖point m.r i b‖ < Real.exp (-1) := by
  unfold point
  split
  · rw [norm_zero]; exact Real.exp_pos _
  · rw [Complex.norm_real, Real.norm_of_nonneg m.pos.le]
    exact m.small.trans (Real.exp_lt_exp.mpr (by norm_num))

theorem point_mem (i b) : point m.r i b ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.mpr ((m.point_lt i b).trans
    (Real.exp_lt_one_iff.mpr (by norm_num)))

theorem point_injective (i) : Function.Injective (point m.r i) := by
  intro b c h
  cases i <;> cases b <;> cases c <;>
    simp_all [point, m.pos.ne', (Complex.ofReal_ne_zero.mpr m.pos.ne').symm]

/-- Given a marked planar parametrization and a choice of complementary
disk, construct a diffeomorphism to the plane with the two finite labels
and the parametrized outer leg fixed (X l.649–656, 1619–1624). -/
theorem exists_disk (i : Bool) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      e.source = ball 0 1 ∧ e.target = univ ∧ (∀ b, e (point m.r i b) = label b) ∧
      ∀ u : Circle, e (Real.exp (-1) • (u : ℂ)) = 2 * (u : ℂ) := by
  obtain ⟨e, hs, ht, h0, h1, hc⟩ := rescale (r := Real.exp (-1)) m.pos
    (m.small.trans (Real.exp_lt_exp.mpr (by norm_num))) (Real.exp_lt_one_iff.mpr (by norm_num))
  have hinj : Function.Injective (fun b => e (point m.r i b)) := by
    intro b c he
    exact m.point_injective i (e.toOpenPartialHomeomorph.injOn
      (hs.symm ▸ m.point_mem i b) (hs.symm ▸ m.point_mem i c) he)
  obtain ⟨ψ, hψ, hfix⟩ := order_points hinj (by
    intro b
    unfold point
    split <;> assumption)
  refine ⟨e.trans ψ.toPartialDiffeomorph, ?_, ?_, hψ, fun u => ?_⟩
  · change e.source ∩ e ⁻¹' univ = _
    rw [hs, preimage_univ, inter_univ]
  · change univ ∩ ψ.symm ⁻¹' e.target = _
    rw [ht, preimage_univ, inter_univ]
  · change ψ (e _) = _
    rw [hc, hfix _ (by simp)]

end MarkedPlane
end ExoticS4.KnotBar.ProductBar.Plane
