module

public import ExoticS4.Lib.Movie.FlagAffineConfiguration

/-! # Exceptional configurations in a subinterval (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily.AffineTime

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A B : FlagFamily M} (c : AffineTime A B)

theorem second (f : ℝ → ℝ) :
    iteratedDeriv 2 (fun t => c.time (f t)) 0 = c.slope * iteratedDeriv 2 f 0 := by
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, funext (c.deriv_comp f),
    deriv_const_mul_field]

/-- An exceptional configuration has the same kind after an increasing affine
change of the parameter (F l.599–601, Carter–Rieger–Saito, Theorem 3.3.3). -/
theorem exceptional {a : FlagConfiguration A} {k : ExceptionalKind}
    (h : a.IsExceptional k) : (c.config a).IsExceptional k := by
  cases k
  · exact c.branchConfluence (P := (0 < ·)) (fun _ hr _ hx => mul_pos hr hx) h
  · exact c.branchConfluence (P := (· < 0)) (fun _ hr _ hx => mul_neg_of_pos_of_neg hr hx) h
  · exact c.doubleConfluence (P := fun f => FlagDefinite f 0) (fun _ => c.definite) h
  · exact c.doubleConfluence (P := fun f => FlagIndefinite f 0) (fun _ => c.indefinite) h
  · obtain ⟨q, he, hl, hr, ht, d, h₁, h₂, h₃⟩ := h
    refine ⟨c.multipleMap 3 q, congrArg c.time he, hl, c.regularMultiple hr,
      fun i => c.transversePair (ht i), c.stratum d, ?_, ?_, ?_⟩
    · rw [c.stratum_time, c.deriv_comp, h₁, mul_zero]
    · rw [c.stratum_time, c.second]
      exact mul_ne_zero c.pos.ne' h₂
    · rwa [c.stratum_height]
  · obtain ⟨q, he, hl, hm⟩ := h
    exact ⟨c.multipleMap 3 q, congrArg c.time he, hl, c.mm6 hm⟩
  · obtain ⟨⟨p, he, hb, hh, b, hh'⟩, ht⟩ := h
    exact ⟨⟨p, he, (c.branch _ _).mpr hb, mt (c.critical _ _).mp hh,
      c.branchChart b, (c.horizontal _).mpr hh'⟩, fun i hi => (c.transverse _ _).mpr (ht i hi)⟩
  · obtain ⟨p, q, he, hn, hp, hb, hq, h⟩ := h
    exact ⟨p, q, he, hn, by simpa only [config, c.projection] using hp,
      (c.branch _ _).mpr hb, mt (c.branch _ _).mp hq, c.mixedPassage h⟩
  · obtain ⟨q, he, hl, hu, d, hh⟩ := h
    exact ⟨c.multipleMap 2 q, congrArg c.time he, hl,
      fun i => ⟨mt (c.branch _ _).mp (hu i).1, mt (c.critical _ _).mp (hu i).2⟩,
      c.double d, c.cusp d hh⟩
  · obtain ⟨q, he, hl, hr⟩ := h
    exact ⟨c.multipleMap 4 q, congrArg c.time he, hl, c.regularMultiple hr⟩
  · obtain ⟨p, he, hh, hn⟩ := h
    exact ⟨p, he, c.birthDeath hh, mt (c.branch _ _).mp hn⟩
  · exact c.mixedMorse (j := true) (P := FlagDefinite) h
  · exact c.mixedMorse (j := true) (P := FlagIndefinite) h
  · exact c.mixedMorse (j := false) (P := FlagDefinite) h
  · exact c.mixedMorse (j := false) (P := FlagIndefinite) h
  · exact c.exchange h

/-- Include the events on the open subinterval into the full exceptional set
(F l.599–601). -/
def events (hi : MapsTo c.time (Ioo 0 1) (Ioo 0 1)) : ExceptionalPoint A ↪ ExceptionalPoint B where
  toFun a := ⟨c.config a.toFlagConfiguration, hi a.active, a.kind, c.exceptional a.incidence⟩
  inj' := by
    rintro ⟨⟨t, h, u, hu, ha, he⟩, ht, j, hj⟩ ⟨⟨s, l, v, hv, hb, hf⟩, hs, k, hk⟩
    simp only [ExceptionalPoint.mk.injEq, config, FlagConfiguration.mk.injEq,
      Equiv.apply_eq_iff_eq]
    exact id

theorem nonexceptional {s : ℝ}
    (h : A.IsNonexceptional s) (hi : c.time s ∈ Ioo 0 1 → s ∈ Ioo 0 1) :
    B.IsNonexceptional (c.time s) := by
  intro q hq
  have hm := hi (hq ▸ q.active)
  have ht : c.symm.time q.parameter = s := hq ▸ c.time.symm_apply_apply s
  exact h ⟨c.symm.config q.toFlagConfiguration,
    show c.symm.time q.parameter ∈ Ioo 0 1 from ht.symm ▸ hm, q.kind,
    c.symm.exceptional q.incidence⟩ ht

end ExoticS4.Movie.FlagFamily.AffineTime
