module

public import ExoticS4.Lib.Movie.FlagSliceCoordinates

/-! # An incidence chart on a stationary slice (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagStratumChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {k : ℕ} {X Y : Set (ℝ × (Fin k → M))} {q : X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : FlagStratumChart X q E}

namespace TimeCoordinate

variable (t : TimeCoordinate d)

theorem exists_homeomorph (hin : ∀ y ∈ Y, (q.val.1, y.2) ∈ X)
    (hout : ∀ᶠ x in 𝓝 0, t.frozen x ∈ Y) :
    ∃ e : OpenPartialHomeomorph E Y, 0 ∈ e.source ∧
      ∀ᶠ x in 𝓝 0, (e x).val = t.frozen x := by
  classical
  let y : Y := ⟨t.frozen 0, hout.self_of_nhds⟩
  let f (x : E) : Y := if h : t.frozen x ∈ Y then ⟨_, h⟩ else y
  let b (z : Y) : X := ⟨_, hin z.val z.property⟩
  let g (z : Y) := z.val.1 • t.axis + d.chart.symm (b z)
  have ef : (Subtype.val ∘ f) =ᶠ[𝓝 0] t.frozen :=
    hout.mono fun x hx => by simp only [f, comp_apply, dite_eq_left hx]
  have e₀ : f 0 = y := Subtype.ext ef.self_of_nhds
  have cb : Continuous b :=
    (continuous_const.prodMk continuous_subtypeVal.snd).subtype_mk _
  have eqn : b y = q := by
    apply Subtype.ext
    have e := congrArg Prod.snd t.center
    exact Prod.ext rfl e
  have cr : Tendsto b (𝓝 y) (𝓝 q) := cb.tendsto' _ _ eqn
  have cq : q ∈ d.chart.target := by
    simpa only [d.centered] using d.chart.map_source d.zero_mem
  have ns : d.chart.symm q = 0 :=
    (congrArg d.chart.symm d.centered.symm).trans (d.chart.left_inv d.zero_mem)
  have cs : Tendsto (d.chart.symm ∘ b) (𝓝 y) (𝓝 0) :=
    by simpa only [ns] using (d.chart.symm.continuousAt cq).tendsto.comp cr
  have cg : ∀ᶠ z in 𝓝 y, ContinuousAt g z := by
    filter_upwards [cr.eventually (d.chart.open_target.mem_nhds cq)] with z hz
    exact (continuousAt_subtypeVal.fst.smul continuousAt_const).add
      ((d.chart.symm.continuousAt hz).comp cb.continuousAt)
  have cg₀ : Tendsto g (𝓝 y) (𝓝 0) := by
    have ey : y.val.1 = 0 := congrArg Prod.fst t.center
    have eg₀ : g y = 0 := by simp only [g, ey, eqn, ns, zero_smul, zero_add]
    exact eg₀ ▸ cg.self_of_nhds.tendsto
  have cf : ∀ᶠ x in 𝓝 0, ContinuousAt f x := by
    filter_upwards [ef.eventuallyEq_nhds, t.continuous_frozen] with x hx h
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (h.congr hx.symm)
  have hf : ∀ᶠ x in 𝓝 0, ContinuousAt f x ∧ g (f x) = x := by
    have htf : Tendsto t.fibre (𝓝 0) (𝓝 0) := t.fibre.continuous.tendsto' _ _ (map_zero _)
    filter_upwards [cf, ef, t.time_fibre,
      htf.eventually (d.chart.eventually_left_inverse d.zero_mem)] with x hx he ht hl
    have he' := congrArg Prod.snd he
    have e : b (f x) = d.chart (t.fibre x) :=
      Subtype.ext (Prod.ext ht.symm he')
    refine ⟨hx, ?_⟩
    have et := congrArg Prod.fst he
    change (f x).val.1 = t.proj x at et
    unfold g
    rw [e, hl, et, t.fibre_apply]
    abel
  have hg : ∀ᶠ z in 𝓝 y, ContinuousAt g z ∧ f (g z) = z := by
    filter_upwards [cg, cg₀.eventually ef, cr.eventually (d.chart.eventually_right_inverse cq),
      cs.eventually t.time_eq] with z hz hf hrt ht
    have hp : t.proj (d.chart.symm (b z)) = 0 := by
      have e : q.val.1 = q.val.1 + t.proj (d.chart.symm (b z)) :=
        (congrArg (fun u : X => u.val.1) hrt).symm.trans ht
      exact (add_left_cancel (e.symm.trans (add_zero _).symm))
    refine ⟨hz, Subtype.ext (hf.trans (Prod.ext ?_ ?_))⟩
    · change t.proj (g z) = _
      simp only [g, map_add, map_smul, t.unit, hp, smul_eq_mul, mul_one, add_zero]
    · change (d.chart (t.fibre (z.val.1 • t.axis + d.chart.symm (b z)))).val.2 = _
      rw [t.fibre_add, t.fibre_apply, hp, zero_smul, sub_zero, hrt]
  obtain ⟨e, he, h⟩ := of_local_inverses f g e₀ hf hg
  exact ⟨e, he, by rw [h]; exact ef⟩

end TimeCoordinate

end ExoticS4.Movie.FlagStratumChart
