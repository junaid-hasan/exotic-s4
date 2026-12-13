module

public import ExoticS4.Lib.Movie.SmoothDiagramMovies

/-! # Coordinates on an incidence stratum at fixed time (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagStratumChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {k : ℕ} {X Y : Set (ℝ × (Fin k → M))} {q : X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair of continuous local inverses gives a chart after restricting the
neighborhoods of the two centers (F l.587–601). -/
theorem of_local_inverses {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {x : U} {y : V} (f : U → V) (g : V → U) (he : f x = y)
    (hf : ∀ᶠ u in 𝓝 x, ContinuousAt f u ∧ g (f u) = u)
    (hg : ∀ᶠ v in 𝓝 y, ContinuousAt g v ∧ f (g v) = v) :
    ∃ e : OpenPartialHomeomorph U V, x ∈ e.source ∧ ⇑e = f := by
  obtain ⟨S, hS, ho, hx⟩ := mem_nhds_iff.mp hf
  obtain ⟨T, hT, hp, hy⟩ := mem_nhds_iff.mp hg
  let e : OpenPartialHomeomorph U V :=
    { toFun := f
      invFun := g
      source := S ∩ f ⁻¹' T
      target := T ∩ g ⁻¹' S
      map_source' := fun u h => ⟨h.2, show g (f u) ∈ S by rw [(hS h.1).2]; exact h.1⟩
      map_target' := fun v h => ⟨h.2, show f (g v) ∈ T by rw [(hT h.1).2]; exact h.1⟩
      left_inv' := fun _ h => (hS h.1).2
      right_inv' := fun _ h => (hT h.1).2
      continuousOn_toFun := fun _ h => (hS h.1).1.continuousWithinAt
      continuousOn_invFun := fun _ h => (hT h.1).1.continuousWithinAt
      open_source := isOpen_iff_mem_nhds.mpr fun _ h =>
        inter_mem (ho.mem_nhds h.1) ((hS h.1).1 (hp.mem_nhds h.2))
      open_target := isOpen_iff_mem_nhds.mpr fun _ h =>
        inter_mem (hp.mem_nhds h.1) ((hT h.1).1 (ho.mem_nhds h.2)) }
  exact ⟨e, ⟨hx, show f x ∈ T from he.symm ▸ hy⟩, rfl⟩

/-- At an ordinary time the signed double and triple loci both admit a
local parameter equal to elapsed time (F l.587–601). -/
structure TimeCoordinate (d : FlagStratumChart X q E) where
  /-- The linear time coordinate in this chart (F l.587–601). -/
  proj : E →L[ℝ] ℝ
  /-- The unit vector for elapsed time (F l.587–601). -/
  axis : E
  unit : proj axis = 1
  time_eq : ∀ᶠ z in 𝓝 0, d.time z = q.val.1 + proj z

namespace TimeCoordinate

variable {d : FlagStratumChart X q E} (t : TimeCoordinate d)

/-- Project onto the fixed-time fiber in the source of the chart (F l.587–601). -/
def fibre : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - t.proj.smulRight t.axis

theorem fibre_apply (x : E) : t.fibre x = x - t.proj x • t.axis := rfl

theorem proj_fibre (x : E) : t.proj (t.fibre x) = 0 := by
  simp [t.fibre_apply, t.unit]

theorem fibre_add (u : ℝ) (x : E) : t.fibre (u • t.axis + x) = t.fibre x := by
  simp [map_add, t.fibre_apply, t.unit, add_smul]

theorem time_fibre : ∀ᶠ x in 𝓝 (0 : E), d.time (t.fibre x) = q.val.1 := by
  have ht : Tendsto t.fibre (𝓝 0) (𝓝 0) := t.fibre.continuous.tendsto' _ _ (map_zero _)
  filter_upwards [ht.eventually t.time_eq] with x hx
  rw [hx, t.proj_fibre, add_zero]

/-- Keep the sources at the chosen time while the new parameter varies
independently (F l.587–601). -/
def frozen (x : E) : ℝ × (Fin k → M) :=
  (t.proj x, (d.chart (t.fibre x)).val.2)

theorem center : t.frozen 0 = (0, q.val.2) := by
  simp only [frozen, map_zero, d.centered]

theorem continuous_frozen : ∀ᶠ x in 𝓝 0, ContinuousAt t.frozen x := by
  have ht : Tendsto t.fibre (𝓝 0) (𝓝 0) := t.fibre.continuous.tendsto' _ _ (map_zero _)
  filter_upwards [ht.eventually (d.chart.open_source.mem_nhds d.zero_mem)] with x hx
  exact t.proj.continuous.continuousAt.prodMk
    (continuous_subtypeVal.continuousAt.comp
      ((d.chart.continuousAt hx).comp t.fibre.continuous.continuousAt)).snd

end TimeCoordinate

end ExoticS4.Movie.FlagStratumChart
