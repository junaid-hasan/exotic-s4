module

public import ExoticS4.Lib.Movie.FlagAffineDouble

/-! # Ordinary events, distant interchanges and confluences (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily.AffineTime

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A B : FlagFamily M} (c : AffineTime A B)

/-- The configuration with the original height and sources at the new time
(F l.587–601). -/
def config (a : FlagConfiguration A) : FlagConfiguration B where
  parameter := c.time a.parameter
  height := a.height
  sources := a.sources
  support_nonempty := a.support_nonempty
  in_core := by rw [c.core]; exact a.in_core
  height_eq p h := by rw [c.height]; exact a.height_eq p h

theorem ordinaryConfig {a : FlagConfiguration A} (h : a.IsOrdinary) :
    (c.config a).IsOrdinary := by
  rcases h with ⟨p, hp, hs⟩ | ⟨q, hq, hl, hd⟩ | ⟨q, hq, hl, hu, d, ht⟩
  · exact .inl ⟨p, hp, c.single hs⟩
  · exact .inr (.inl ⟨c.multipleMap _ q, congrArg c.time hq, hl, c.regularDouble hd⟩)
  · refine .inr (.inr ⟨c.multipleMap _ q, congrArg c.time hq, hl,
      fun i => ⟨mt (c.branch _ _).mp (hu i).1, mt (c.critical _ _).mp (hu i).2⟩,
      c.stratum d, ?_⟩)
    rw [c.stratum_time, c.deriv_comp]
    exact mul_ne_zero c.pos.ne' ht

theorem exchange {a : FlagConfiguration A} (h : a.IsExceptional .distantExchange) :
    (c.config a).IsExceptional .distantExchange := by
  obtain ⟨u, v, ho, hd, he, hp, hu, hv, hn⟩ := h
  let lift (w : ℝ → FlagConfiguration A) (s : ℝ) := c.config (w (c.time.symm s))
  have hl (w : ℝ → FlagConfiguration A) :
      lift w (c.time a.parameter) = c.config (w a.parameter) := by
    simp only [lift, Equiv.symm_apply_apply]
  have ht : Tendsto c.time.symm (𝓝 (c.time a.parameter)) (𝓝 a.parameter) :=
    c.symm.smooth.continuous.tendsto' _ _ (Equiv.symm_apply_apply _ _)
  have diff (w : ℝ → FlagConfiguration A)
      (hw : DifferentiableAt ℝ (fun t => (w t).height) a.parameter) :
      HasDerivAt (fun s => (lift w s).height)
        (deriv (fun t => (w t).height) a.parameter * c.symm.slope) (c.time a.parameter) :=
    hw.hasDerivAt.comp_of_eq _ (c.symm.hasDerivAt _) (Equiv.symm_apply_apply _ _).symm
  have d₁ := diff u hu
  have d₂ := diff v hv
  refine ⟨lift u, lift v, ?_, ?_, ?_, ?_, d₁.differentiableAt, d₂.differentiableAt, ?_⟩
  · filter_upwards [ht.eventually ho] with t h
    exact ⟨(congrArg c.time h.1).trans (c.time.apply_symm_apply _),
      (congrArg c.time h.2.1).trans (c.time.apply_symm_apply _), c.ordinaryConfig h.2.2.1,
      c.ordinaryConfig h.2.2.2⟩
  · simp only [config, hl]; exact hd
  · simp only [config, hl]; exact he
  · simp only [config, hl, c.projection]; exact hp
  · exact (d₁.deriv.trans_ne (mt (mul_right_cancel₀ c.symm.pos.ne') hn)).trans_eq d₂.deriv.symm

theorem branchConfluence {a : FlagConfiguration A} {P : ℝ → Prop}
    (scale : ∀ r > 0, ∀ x, P x → P (r * x)) (h : a.branchConfluence P) :
    (c.config a).branchConfluence P := by
  obtain ⟨p, hp, hb, hh, hr, b, hf, hs⟩ := h
  refine ⟨p, hp, (c.branch _ _).mpr hb, mt (c.critical _ _).mp hh,
    c.familyBranch hr, c.branchChart b, (c.fold _).mpr hf, ?_⟩
  simp only [branchChart, c.reduced_time, deriv_const_mul_field]
  convert scale _ (mul_pos c.pos c.pos) _ hs using 1
  ring

theorem definite {f : FlagSourcePlane → ℝ} (h : FlagDefinite f 0) :
    FlagDefinite (fun t => c.time (f t)) 0 := by
  simp only [FlagDefinite, c.hessian]
  exact h.imp (fun h v hv => mul_pos c.pos (h v hv))
    fun h v hv => mul_neg_of_pos_of_neg c.pos (h v hv)

theorem indefinite {f : FlagSourcePlane → ℝ} (h : FlagIndefinite f 0) :
    FlagIndefinite (fun t => c.time (f t)) 0 := by
  obtain ⟨⟨v, hv⟩, w, hw⟩ := h
  exact ⟨⟨v, (c.hessian f 0 v).trans_lt (mul_neg_of_pos_of_neg c.pos hv)⟩,
    ⟨w, (mul_pos c.pos hw).trans_eq (c.hessian f 0 w).symm⟩⟩

theorem doubleConfluence {a : FlagConfiguration A} {P : (FlagSourcePlane → ℝ) → Prop}
    (scale : ∀ f, P f → P (fun t => c.time (f t))) (h : a.doubleConfluence P) :
    (c.config a).doubleConfluence P := by
  obtain ⟨q, hq, hl, hr, hu, d, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨c.multipleMap _ q, congrArg c.time hq, hl, c.regularMultiple hr,
    fun i => ⟨mt (c.branch _ _).mp (hu i).1, mt (c.critical _ _).mp (hu i).2⟩,
    c.stratum d, ?_, ?_, scale _ h₃, ?_⟩
  · rw [c.stratum_time, c.fderiv_comp, h₁, smul_zero]
  · rwa [c.stratum_height]
  · rw [c.stratum_height, c.stratum_time]
    intro v hv h
    rw [c.hessian]
    exact mul_ne_zero c.pos.ne' (h₄ v hv h)

theorem mixedMorse {a : FlagConfiguration A} {j : Bool}
    {P : (FlagSourcePlane → ℝ) → FlagSourcePlane → Prop} (h : a.mixedMorse j P) :
    (c.config a).mixedMorse j P := by
  obtain ⟨p, hp, hm, h⟩ := h
  refine ⟨p, (c.critical _ _).mpr hp, ?_, ?_⟩
  · simpa only [config, c.heightInChart] using hm
  cases j
  · obtain ⟨q, he, hn, hq, h₁, h₂, h₃, h₄⟩ := h
    exact ⟨q, he, hn, by simpa only [config, c.projection] using hq,
      mt (c.branch _ _).mp h₁, mt (c.branch _ _).mp h₂, mt (c.critical _ _).mp h₃,
      c.morseSheet h₄⟩
  · obtain ⟨he, hb, hm⟩ := h
    exact ⟨he, (c.branch _ _).mpr hb, c.morseBranch hm⟩

end ExoticS4.Movie.FlagFamily.AffineTime
