import ExoticS4.Paper.Manifold.FourPlatCrossingDisk

/-!
# Shifted parallels of the surviving four-plat component

In the straightened coordinates of the original four-plat, a small positive
imaginary displacement gives a parallel to the surviving component. The
displacement can be chosen uniformly around the entire component
(X §3.1, lines 947–961).
-/

open TauCeti Set Topology Metric Complex

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

/-- Shift the round strand in the positive complex-imaginary direction, then
restore the original four-plat coordinates (X §3.1, lines 947–961). -/
def survivingParallelChart : C(ℝ × Circle, ℂ × ℝ) :=
  straightenCoordinates.toContinuousMap.comp
    ⟨fun p ↦ ((p.2.val.re : ℂ) + (p.1 : ℂ) * Complex.I, p.2.val.im), by fun_prop⟩

/-- At displacement zero the family is the original parametrized strand
(X §3.1, lines 947–961). -/
@[simp] theorem survivingParallelChart_zero (z : Circle) :
    survivingParallelChart (0, z) = strand z := by
  change straightenCoordinates ((z.val.re : ℂ) + (0 : ℂ) * Complex.I, z.val.im) = strand z
  simpa only [zero_mul, add_zero] using straightenCoordinates_circle z

private theorem straightenedShift_not_mem_strand {ε : ℝ} (hε : ε ≠ 0) (x s : ℝ) :
    straightenCoordinates ((x : ℂ) + (ε : ℂ) * Complex.I, s) ∉ range strand := by
  rintro ⟨u, hu⟩
  rw [← straightenCoordinates_circle u] at hu
  have he := congrArg (fun q : ℂ × ℝ ↦ q.1.im) (straightenCoordinates.injective hu)
  exact hε (by simpa using he.symm)

private theorem survivingParallelChart_not_mem_strand {ε : ℝ} (hε : ε ≠ 0) (z : Circle) :
    survivingParallelChart (ε, z) ∉ range strand :=
  straightenedShift_not_mem_strand hε z.val.re z.val.im

/-- Every sufficiently small positive displacement avoids both plotted components,
with the same upper bound for every strand parameter (X §3.1, lines 947–961). -/
theorem exists_survivingParallelChart_mem :
    ∃ δ > 0, ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ z : Circle,
      survivingParallelChart (ε, z) ∈ ChartLinkComplement := by
  let U := survivingParallelChart ⁻¹' (range crossing)ᶜ
  have ho : IsOpen U :=
    (isCompact_range crossing_embedding.isEmbedding.continuous).isClosed.isOpen_compl.preimage
      survivingParallelChart.continuous
  have h₀ : ({0} : Set ℝ) ×ˢ (univ : Set Circle) ⊆ U := by
    rintro ⟨s, z⟩ ⟨hs, -⟩
    have he : s = 0 := hs
    subst s
    change survivingParallelChart (0, z) ∉ range crossing
    rw [survivingParallelChart_zero]
    exact disjoint_left.mp disjoint_components (mem_range_self z)
  obtain ⟨A, B, hA, _, hAz, hBz, hAB⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho h₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA 0 (hAz (mem_singleton 0))
  refine ⟨δ, hδ, fun ε hε z ↦ ?_⟩
  have he : ε ∈ Metric.ball (0 : ℝ) δ := by
    simpa [mem_ball, Real.dist_eq, abs_of_nonneg hε.1.le] using hε.2
  have hc : survivingParallelChart (ε, z) ∉ range crossing :=
    hAB ⟨hball he, hBz (mem_univ z)⟩
  exact fun hz ↦ hz.elim (survivingParallelChart_not_mem_strand hε.1.ne' z) hc

/-- The shifted parallel in the spherical complement of the two components
(X §3.1, lines 947–961). -/
def survivingParallel (ε : ℝ)
    (h : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    C(Circle, LinkComplement) :=
  chartIntoSphereComplement.comp
    ⟨fun z ↦ ⟨survivingParallelChart (ε, z), h z⟩,
      (survivingParallelChart.continuous.comp
        (continuous_const.prodMk continuous_id)).subtype_mk h⟩

/-- Given a displacement whose whole parallel avoids both link components, its
spherical parametrization is the positive strand parametrization shifted in
straightened coordinates (X §3.1, lines 947–961). -/
theorem survivingParallel_apply (ε : ℝ) (h) (z : Circle) :
    (survivingParallel ε h z).val = chart (survivingParallelChart (ε, z)) := rfl

end ExoticS4.KnotBar.Satellite.FourPlat
