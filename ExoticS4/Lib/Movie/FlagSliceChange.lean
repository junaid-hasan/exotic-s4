module

public import ExoticS4.Lib.Movie.FlagSliceImmersion
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-! # Normalizing the time coordinate at an ordinary event (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagStratumChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {k : ℕ} {X Y : Set (ℝ × (Fin k → M))} {q : X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem inj_of_left_inverse {f g : E → E} (h : f 0 = 0)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (he : ∀ᶠ z in 𝓝 0, g (f z) = z) : Injective (fderiv ℝ f 0) := by
  have hm : g ∘ f =ᶠ[𝓝 0] id := he
  have d := hm.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id, fderiv_comp _ (by rw [h]; exact hg.differentiableAt (by simp))
    (hf.differentiableAt (by simp))] at d
  exact (show LeftInverse (fderiv ℝ g (f 0)) (fderiv ℝ f 0) from
    fun x => DFunLike.congr_fun d x).injective

theorem inverse [FiniteDimensional ℝ E] {f : E → E} (h : f 0 = 0)
    (hf : ContDiffAt ℝ ∞ f 0) (hi : Injective (fderiv ℝ f 0)) :
    ∃ g : E → E, g 0 = 0 ∧ ContDiffAt ℝ ∞ g 0 ∧ ∀ᶠ x in 𝓝 0, f (g x) = x := by
  obtain ⟨L, hL⟩ := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).mpr hi
  have hd : HasFDerivAt f (L : E →L[ℝ] E) 0 :=
    hL.symm ▸ (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph _ hd (by simp)
  have he : 0 ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hz : e 0 = 0 := h
  refine ⟨e.symm, ?_, ?_, ?_⟩
  · exact (congrArg e.symm hz.symm).trans (e.left_inv he)
  · have hl := hf.to_localInverse hd (by simp)
    rw [h] at hl
    exact hl
  · have hl := e.eventually_right_inverse' he
    rw [hz] at hl
    exact hl

/-- Make a smooth local change of variables on the parameter space of an
immersed incidence chart. The inverse need only be specified as a germ
(F l.587–601). -/
theorem reparametrize [FiniteDimensional ℝ E] (d : FlagStratumChart X q E)
    {f g : E → E} (h : f 0 = 0) (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) (he : ∀ᶠ z in 𝓝 0, g (f z) = z) :
    ∃ D : FlagStratumChart X q E, ∀ z, D.chart z = d.chart (f z) := by
  have hi := inj_of_left_inverse h hf hg he
  obtain ⟨L, hL⟩ := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).mpr hi
  have hd : HasFDerivAt f (L : E →L[ℝ] E) 0 :=
    hL.symm ▸ (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph _ hd (by simp)
  have h0 : 0 ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  let P (w : E) := ((d.chart w).val.1, fun i =>
    chartAt FlagSourcePlane (q.val.2 i) ((d.chart w).val.2 i))
  have hs : ContDiffAt ℝ ∞ P (f 0) := by rw [h]; exact d.smooth
  refine ⟨⟨e.trans d.chart, ⟨h0, show f 0 ∈ d.chart.source by rw [h]; exact d.zero_mem⟩,
    (congrArg d.chart h).trans d.centered, hs.comp _ hf, ?_⟩, fun _ => rfl⟩
  change Injective (fderiv ℝ (P ∘ f) 0)
  rw [fderiv_comp _ (hs.differentiableAt (by simp)) (hf.differentiableAt (by simp)), h]
  exact d.immersion.comp hi

/-- A triple track regular in outer time has a chart in elapsed time
(F l.587–601). -/
theorem triple_time (d : FlagStratumChart X q ℝ) (h : deriv d.time 0 ≠ 0) :
    ∃ D : FlagStratumChart X q ℝ, ∀ᶠ z in 𝓝 0, D.time z = q.val.1 + z := by
  let f := fun z => d.time z - q.val.1
  have h0 : f 0 = 0 := by simp only [f, time, d.centered, sub_self]
  have hs : ContDiffAt ℝ ∞ f 0 := d.smooth.fst.sub contDiffAt_const
  have hi : Injective (fderiv ℝ f 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have eqn : deriv f 0 = deriv d.time 0 := deriv_sub_const _
    rw [← eqn] at h
    have hmul := DFunLike.congr_fun (hasDerivAt_iff_hasFDerivAt.mp
      (hs.differentiableAt (by simp)).hasDerivAt).fderiv x
    exact (mul_eq_zero.mp (hmul.symm.trans hx)).resolve_right h
  obtain ⟨g, hg, hs', he⟩ := inverse h0 hs hi
  obtain ⟨D, hD⟩ := d.reparametrize hg hs' hs he
  refine ⟨D, ?_⟩
  filter_upwards [he] with x hx
  exact (congrArg (fun z : X => z.val.1) (hD x)).trans
    ((sub_eq_iff_eq_add'.mp hx) : d.time (g x) = q.val.1 + x)

end ExoticS4.Movie.FlagStratumChart
