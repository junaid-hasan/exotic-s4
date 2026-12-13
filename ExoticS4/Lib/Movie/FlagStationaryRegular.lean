module

public import ExoticS4.Lib.Movie.FlagStationarySingle

/-! # Regularity of intermediate movies at ordinary times (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {s : ℝ} {k : ℕ}

namespace freeze

/-- Retain the actual sources and physical height of a fixed-slice configuration
at the original parameter (F l.587–601). -/
def configuration (a : FlagConfiguration (A.freeze s)) : FlagConfiguration A where
  parameter := s
  height := a.height
  sources := a.sources
  support_nonempty := a.support_nonempty
  in_core := a.in_core
  height_eq := a.height_eq

theorem core {a : FlagConfiguration (A.freeze s)} {x : Fin k → M} (h : a.lists x) :
    ∀ i, x i ∈ A.core := fun i => a.in_core (h.1.symm ▸ mem_range_self i)

variable [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

theorem ordinary (h : RegularFlagSlice A s) {a : FlagConfiguration (A.freeze s)}
    (ha : a.parameter = 0) (ho : a.IsOrdinary) : (configuration a).IsOrdinary := by
  rcases ho with ⟨p, hp, hs⟩ | ⟨q, hq, hl, hd⟩ | ⟨q, _, hl, _⟩
  · have hc : p ∈ A.core := a.in_core (by rw [hp]; exact mem_singleton _)
    refine .inl ⟨p, hp, h.single p hc ?_⟩
    rcases hs with ⟨he, _⟩ | ⟨he, _⟩
    · exact .inr he
    · exact .inl he
  · exact .inr (.inl ⟨original q, rfl, hl, regularDouble h (hq.trans ha) (core hl) hd⟩)
  · exact .inr (.inr ⟨original q, rfl, hl, h.triple (original q) rfl (core hl)⟩)

end freeze

open freeze in
/-- Any ordinary slice gives an ordinary diagram movie when inspected as a
stationary family, as required at subdivision points (F l.587–601,
Carter–Rieger–Saito, Theorem 3.3.3). -/
theorem regular_freeze [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] (h : RegularFlagSlice A s) :
    RegularFlagSlice (A.freeze s) 0 where
  single p hp he := regularSingle (h.single p hp he)
  isolated_height_critical := h.isolated_height_critical
  double q hq hc := by
    obtain ⟨hn, d, hd⟩ := h.double (original q) rfl hc
    obtain ⟨D, he⟩ := double hq d
    exact ⟨hn, D, hd.imp (mt he.deriv_eq.symm.trans) (mt (he.iteratedDeriv_eq 2).symm.trans)⟩
  triple q hq hc := by
    obtain ⟨hn, d, hd⟩ := h.triple (original q) rfl hc
    exact ⟨hn, triple hq d hd⟩
  regular_multiple_at_time k h₁ h₂ q _ hc :=
    h.regular_multiple_at_time k h₁ h₂ (original q) rfl hc
  no_quadruple q _ := h.no_quadruple (original q) rfl
  distinct_heights a b ha hb hu hv e :=
    h.distinct_heights (configuration a) (configuration b) rfl rfl
      (ordinary h ha hu) (ordinary h hb hv) e

end ExoticS4.Movie.FlagFamily
