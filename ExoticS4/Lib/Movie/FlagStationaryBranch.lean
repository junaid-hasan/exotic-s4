module

public import ExoticS4.Lib.Movie.FlagSliceSigned
public import Mathlib.Tactic.FinCases

/-! # The closed double locus at a fixed branch (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagBranchChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {s : ℝ} {p : M}

local notation "V" => FlagSourcePlane

variable {h : (s, fun _ : Fin 2 => p) ∈ closure (A.multiple 2)}
  (d : FlagStratumChart (closure (A.multiple 2)) ⟨(s, fun _ => p), h⟩ V)
  (ht : ∀ᶠ z in 𝓝 0, d.time z = s + z.1)
  (hb : ∀ᶠ z in 𝓝 0, (d.chart z).val.2 0 = (d.chart z).val.2 1 ↔ z.2 = 0)

theorem closure_subset :
    ∀ y ∈ closure ((A.freeze s).multiple 2), (s, y.2) ∈ closure (A.multiple 2) := by
  let f (z : ℝ × (Fin 2 → M)) := (s, z.2)
  have hf : Continuous f := continuous_const.prodMk continuous_snd
  exact fun _ hy => closure_minimal (t := f ⁻¹' closure (A.multiple 2))
    (fun z hz => subset_closure (s := A.multiple 2) (a := f z) hz)
    (isClosed_closure.preimage hf) hy

include ht hb in
/-- Although closure need not commute with a time slice, at an ordinary branch
the two orderings approach the diagonal within that slice (S8 §3, F l.587–601). -/
theorem stationary_closure : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ u : ℝ,
    (u, (d.chart (0, v)).val.2) ∈ closure ((A.freeze s).multiple 2) := by
  have hv : Tendsto (fun v : ℝ => ((0, v) : V)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
  have hmem : ∀ᶠ v in 𝓝 (0 : ℝ), v ≠ 0 → ∀ u : ℝ,
      (u, (d.chart (0, v)).val.2) ∈ (A.freeze s).multiple 2 := by
    filter_upwards [hv.eventually hb, hv.eventually ht] with v hne he
    intro hn u
    have h' : (d.chart (0, v)).val.2 0 ≠ (d.chart (0, v)).val.2 1 := mt hne.mp hn
    have hp := A.projection_eq_of_mem_closure_multiple (d.chart (0, v)).property
    rw [show (d.chart (0, v)).val.1 = s from he.trans (add_zero _)] at hp
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (h' hij).elim
      · exact (h' hij.symm).elim
      · rfl
    · intro i j
      fin_cases i <;> fin_cases j
      · rfl
      · exact hp
      · exact hp.symm
      · rfl
  filter_upwards [hmem] with v hv'
  intro u
  by_cases hn : v = 0
  · subst v
    have he : Tendsto (fun r : ℝ => (u, (d.chart (0, r)).val.2))
        (𝓝[≠] 0) (𝓝 (u, (d.chart (0, 0)).val.2)) :=
      tendsto_const_nhds.prodMk_nhds ((continuousAt_subtypeVal.snd).tendsto.comp
        ((d.chart.continuousAt d.zero_mem).tendsto.comp
          (hv.mono_left nhdsWithin_le_nhds)))
    apply mem_closure_of_tendsto he
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hn
    exact hw hn u
  · exact subset_closure (hv' hn u)

include ht hb in
theorem stationary_signed :
    ∃ h' : (0, fun _ : Fin 2 => p) ∈ closure ((A.freeze s).multiple 2),
    ∃ D : FlagStratumChart (closure ((A.freeze s).multiple 2)) ⟨(0, fun _ => p), h'⟩ V,
      ∀ᶠ z in 𝓝 0, (D.chart z).val = (z.1, (d.chart (0, z.2)).val.2) := by
  let t : d.TimeCoordinate :=
    ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, (1, 0), rfl, ht⟩
  have hf (z : V) : t.frozen z = (z.1, (d.chart (0, z.2)).val.2) := by
    have he : t.fibre z = (0, z.2) := by
      rw [t.fibre_apply]
      change z - z.1 • ((1, 0) : V) = _
      ext <;> simp
    rw [FlagStratumChart.TimeCoordinate.frozen, he]
    rfl
  have he : ∀ᶠ z in 𝓝 (0 : V), t.frozen z ∈ closure ((A.freeze s).multiple 2) := by
    filter_upwards [continuous_snd.continuousAt.eventually
      (stationary_closure d ht hb)] with z hz
    rw [hf]
    exact hz _
  have hh := he.self_of_nhds
  rw [t.center] at hh
  refine ⟨hh, ?_⟩
  obtain ⟨D, hD⟩ := t.exists_chart closure_subset he
    (y := ⟨(0, fun _ => p), hh⟩) rfl
  exact ⟨D, hD.mono fun z hz => hz.trans (hf z)⟩

end ExoticS4.Movie.FlagBranchChart
