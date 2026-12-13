module

public import ExoticS4.Lib.Movie.FlagSliceChange
public import ExoticS4.Lib.Movie.ConfluenceHeightExclusion

/-! # Double and triple points in a stationary family (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {s : ℝ} {k : ℕ}

/-- The fixed embedding at time `s`, keeping the counted core (F l.587–601). -/
def freeze (A : FlagFamily M) (s : ℝ) : FlagFamily M where
  embed _ := A.embed s
  smooth := A.smooth.comp (contMDiff_const.prodMk contMDiff_snd)
  embedding _ := A.embedding s
  immersion _ := A.immersion s
  core := A.core
  compact_core := A.compact_core

namespace freeze

/-- Regard an incidence of the fixed projection as one at the original time
(F l.587–601). -/
def original (q : (A.freeze s).multiple k) : A.multiple k :=
  ⟨(s, q.val.2), q.property⟩

theorem exists_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : (A.freeze s).multiple k} (hq : q.val.1 = 0)
    {d : FlagStratumChart (A.multiple k) (original q) E} (t : d.TimeCoordinate) :
    ∃ D : FlagStratumChart ((A.freeze s).multiple k) q E,
      ∀ᶠ z in 𝓝 0, (D.chart z).val = t.frozen z := by
  apply t.exists_chart (fun _ h => h) _ (Prod.ext hq rfl)
  filter_upwards [t.time_fibre] with x hx
  have h := (d.chart (t.fibre x)).property
  change d.time (t.fibre x) = s at hx
  change (d.time (t.fibre x), (d.chart (t.fibre x)).val.2) ∈ A.multiple k at h
  rw [hx] at h
  exact h

theorem double {q : (A.freeze s).multiple 2} (hq : q.val.1 = 0)
    (d : FlagDoubleTimeChart A (original q)) :
    ∃ D : FlagDoubleTimeChart (A.freeze s) q,
      (fun r => D.chart.height (A.freeze s) 0 (0, r)) =ᶠ[𝓝 0]
      fun r => d.chart.height A 0 (0, r) := by
  let t : d.chart.TimeCoordinate :=
    ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, (1, 0), rfl, d.time_eq⟩
  obtain ⟨e, he⟩ := exists_chart hq t
  have ht : ∀ᶠ z in 𝓝 0, e.time z = q.val.1 + z.1 := by
    filter_upwards [he] with x hx
    rw [hq, zero_add]
    exact congrArg Prod.fst hx
  refine ⟨⟨e, ht⟩, ?_⟩
  have h₀ : Tendsto (fun r : ℝ => ((0, r) : FlagSourcePlane)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
  filter_upwards [h₀.eventually he, h₀.eventually d.time_eq] with r hf hg
  have ef : t.fibre (0, r) = (0, r) := by
    rw [t.fibre_apply, show t.proj (0, r) = 0 from rfl, zero_smul, sub_zero]
  have eg : d.chart.time (0, r) = s := hg.trans (add_zero _)
  change A.height s ((e.chart (0, r)).val.2 0) =
    A.height (d.chart.time (0, r)) ((d.chart.chart (0, r)).val.2 0)
  rw [hf, FlagStratumChart.TimeCoordinate.frozen, ef, eg]

theorem triple {q : (A.freeze s).multiple 3} (hq : q.val.1 = 0)
    (d : FlagStratumChart (A.multiple 3) (original q) ℝ) (hd : deriv d.time 0 ≠ 0) :
    ∃ D : FlagStratumChart ((A.freeze s).multiple 3) q ℝ, deriv D.time 0 ≠ 0 := by
  obtain ⟨D, hD⟩ := d.triple_time hd
  let t : D.TimeCoordinate := ⟨ContinuousLinearMap.id ℝ ℝ, 1, rfl, hD⟩
  obtain ⟨e, he⟩ := exists_chart hq t
  have h : e.time =ᶠ[𝓝 0] id := he.mono fun _ h => congrArg Prod.fst h
  exact ⟨e, by rw [h.deriv_eq, deriv_id]; exact one_ne_zero⟩

theorem double_extremum [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {B : FlagFamily M} {q : B.multiple 2} (d : FlagDoubleTimeChart B q)
    (h : FlagConfiguration.regularDouble q) :
    deriv (fun r => d.chart.height B 0 (0, r)) 0 = 0 := by
  let f (r : ℝ) : FlagSourcePlane := (0, r)
  have he := d.chart.isLocalExtrOn_of_regularDouble d.chart.zero_mem
    (by rwa [d.chart.centered])
  have ht : Tendsto f (𝓝 0) (𝓝[{z | d.chart.time z = d.chart.time 0}] 0) := by
    have hc : Tendsto f (𝓝 0) (𝓝 0) := (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
    refine tendsto_nhdsWithin_iff.mpr ⟨hc, ?_⟩
    filter_upwards [hc.eventually d.time_eq] with z hz
    exact hz.trans d.time_eq.self_of_nhds.symm
  have hl : IsLocalExtr (d.chart.height B 0 ∘ f) 0 := IsExtrFilter.comp_of_tendsto
    (b := (0 : ℝ)) (g := f) he ht
  exact hl.deriv_eq_zero

theorem regularDouble [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (h : RegularFlagSlice A s) {q : (A.freeze s).multiple 2} (hq : q.val.1 = 0)
    (hu : ∀ i, q.val.2 i ∈ A.core) (hr : FlagConfiguration.regularDouble q) :
    FlagConfiguration.regularDouble (original q) := by
  obtain ⟨hn, d, hd⟩ := h.double (original q) rfl hu
  obtain ⟨D, he⟩ := double hq d
  have hz := he.deriv_eq.symm.trans (double_extremum D hr)
  exact ⟨hn, d, hz, hd.resolve_left (not_not.mpr hz)⟩

end freeze

end ExoticS4.Movie.FlagFamily
