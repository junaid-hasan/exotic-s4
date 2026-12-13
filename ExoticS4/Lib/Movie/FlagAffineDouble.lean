module

public import ExoticS4.Lib.Movie.FlagAffineBranch
public import ExoticS4.Lib.Movie.FlagAffineMorse

/-! # Time coordinates on double curves and triple tracks (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily.AffineTime

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A B : FlagFamily M} (c : AffineTime A B)

theorem time_offset (s t : ℝ) : c.time (s + c.symm.slope * t) = c.time s + t := by
  rw [c.add, show c.symm.slope = c.slope⁻¹ from rfl, mul_inv_cancel_left₀ c.pos.ne']

variable {q : A.multiple 2}

/-- Change both the parameter and the elapsed time coordinate along the double locus
(F l.587–601). -/
def double (d : FlagDoubleTimeChart A q) : FlagDoubleTimeChart B (c.multipleMap 2 q) where
  chart := c.chart c.multiple_iff d.chart (c.symm.tangent ℝ)
  time_eq := by
    have ht : Tendsto (c.symm.tangent ℝ) (𝓝 0) (𝓝 0) :=
      (c.symm.tangent ℝ).continuous.tendsto' _ _ (map_zero _)
    filter_upwards [ht.eventually d.time_eq] with z hz
    exact (congrArg c.time hz).trans (c.time_offset _ _)

theorem double_height (d : FlagDoubleTimeChart A q) :
    (c.double d).chart.height B 0 =
    fun z => d.chart.height A 0 (c.symm.slope * z.1, z.2) :=
  c.chart_height c.multiple_iff d.chart (c.symm.tangent ℝ) 0

theorem fibre_height (d : FlagDoubleTimeChart A q) :
    (fun r => (c.double d).chart.height B 0 (0, r)) = fun r => d.chart.height A 0 (0, r) := by
  simp only [c.double_height, mul_zero]

theorem double_morse (d : FlagDoubleTimeChart A q)
    (h : FlagConfiguration.IsMorseDoubleHeight (d.chart.height A 0)) :
    FlagConfiguration.IsMorseDoubleHeight ((c.double d).chart.height B 0) := by
  rwa [FlagConfiguration.IsMorseDoubleHeight, c.fibre_height]

theorem regularDouble (h : FlagConfiguration.regularDouble q) :
    FlagConfiguration.regularDouble (c.multipleMap 2 q) := by
  obtain ⟨hne, d, hd⟩ := h
  refine ⟨fun i => ⟨?_, ?_⟩, c.double d, c.double_morse d hd⟩
  · exact mt (c.branch _ _).mp (hne i).1
  · exact mt (c.critical _ _).mp (hne i).2

theorem cusp (d : FlagDoubleTimeChart A q) (h : IsDoubleHeightCusp (d.chart.height A 0)) :
    IsDoubleHeightCusp ((c.double d).chart.height B 0) := by
  unfold IsDoubleHeightCusp
  rw [c.fibre_height]
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [c.double_height]
  have eqn := deriv_comp_mul_left c.symm.slope
    (fun t => deriv (fun r => d.chart.height A 0 (t, r)) 0) 0
  simpa only [mul_zero, smul_eq_mul] using eqn.trans_ne
    (mul_ne_zero c.symm.pos.ne' (by simpa only [mul_zero] using h.2.2.2))

theorem mixedPassage {s : ℝ} {p p' : M}
    (h : FlagConfiguration.ordinaryMixedPassage (A := A) s p p') :
    FlagConfiguration.ordinaryMixedPassage (A := B) (c.time s) p p' := by
  obtain ⟨hh, hb, ⟨b, hm, ht⟩, d, hd, hs, D, he⟩ := h
  refine ⟨⟨mt (c.critical _ _).mp hh.1, mt (c.critical _ _).mp hh.2⟩,
    (c.transverse _ _).mpr hb, ⟨c.branchChart b, c.transverseSheet b hm,
      (c.ordinary _).mpr ht⟩, c.multipleMap _ d, ?_, c.fixedMultiple hs,
        c.double D, c.double_morse D he⟩
  exact congrArg (c.ambient 2) hd

theorem contains {t : A.multiple 3} (h : FlagConfiguration.containsDoubleExtremum t) :
    FlagConfiguration.containsDoubleExtremum (c.multipleMap 3 t) := by
  obtain ⟨d, hd, hs, hr⟩ := h
  exact ⟨c.multipleMap 2 d, congrArg c.time hd, hs, c.regularDouble hr⟩

theorem mm6 {t : A.multiple 3} (h : FlagConfiguration.mm6Passage t) :
    FlagConfiguration.mm6Passage (c.multipleMap 3 t) := by
  obtain ⟨hfix, hne, pick, D, T, r, h0, hr, hg, hd, hc, ht⟩ := h
  refine ⟨c.fixedMultiple hfix, fun i => ⟨mt (c.branch _ _).mp (hne i).1,
    mt (c.critical _ _).mp (hne i).2⟩,
    pick, c.double D, c.chart c.multiple_iff T c.symm.linear, r ∘ c.symm.linear,
    by rw [comp_apply, map_zero, h0], ?_, ?_, c.double_morse D hd, ?_,
    fun i hi => c.transversePair (ht i hi)⟩
  · exact ContDiffAt.comp _ (by rwa [map_zero]) c.symm.linear.contDiff.contDiffAt
  · have hu : Tendsto c.symm.linear (𝓝 0) (𝓝 0) :=
      c.symm.linear.continuous.tendsto' _ _ (map_zero _)
    filter_upwards [hu.eventually hg] with u hu
    exact ⟨(congrArg c.time hu.1).trans (c.time_offset _ _), hu.2⟩
  · unfold FlagConfiguration.CrossesDoubleExtremum at *
    have e := deriv_comp_mul_left c.symm.slope
      (fun u => deriv (fun x => D.chart.height A 0 (u, x)) (r u)) 0
    rw [mul_zero, smul_eq_mul] at e
    erw [c.double_height D]
    exact e.trans_ne (mul_ne_zero c.symm.pos.ne' hc)

end ExoticS4.Movie.FlagFamily.AffineTime
