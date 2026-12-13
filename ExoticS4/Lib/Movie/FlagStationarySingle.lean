module

public import ExoticS4.Lib.Movie.FlagStationaryBranch

/-! # The reduced flag of a stationary branch (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagBranchChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {s : ℝ} {p : M}

local notation "V" => FlagSourcePlane

/-- A regular branch on a slice stays regular when that slice is made
stationary. The nonzero reduced height slope is taken at fixed physical
time, after passing to the squared separation coordinate (S8 §3,
F l.587–601). -/
theorem stationary (b : FlagBranchChart A s p)
    (ht : fderiv ℝ b.reduced.time 0 (1, 0) ≠ 0) (hj : b.reduced.jacobian 0 ≠ 0) :
    ∃ D : FlagBranchChart (A.freeze s) 0 p,
      fderiv ℝ D.reduced.time 0 (1, 0) ≠ 0 ∧ D.reduced.jacobian 0 ≠ 0 := by
  obtain ⟨r⟩ := b.exists_timeInverse ht
  obtain ⟨d, hd, hh, hb, hi⟩ := r.exists_signed
  obtain ⟨h', D, hD⟩ := stationary_signed d hd hb
  have ht' : Tendsto (fun z : V => ((0, z.2) : V)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
  have ht'' : Tendsto (fun z : V => ((z.1, -z.2) : V)) (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk continuous_snd.neg).tendsto' _ _ (by simp [Prod.mk_zero_zero])
  let R : ReducedBranchFlag :=
    { time := Prod.fst
      height := b.reduced.height ∘ r.level
      smooth_time := contDiffAt_fst
      smooth_height := ContDiffAt.comp _ (by
        rw [show r.level 0 = 0 from r.zero]
        exact b.reduced.smooth_height) r.level_smooth }
  have he : ∀ᶠ z in 𝓝 (0 : V),
      D.time z = R.time (z.1, z.2 ^ 2) ∧
      D.height (A.freeze s) 0 z = R.height (z.1, z.2 ^ 2) := by
    filter_upwards [hD, ht'.eventually hd, ht'.eventually hh] with z hz h₁ h₂
    refine ⟨congrArg Prod.fst hz, ?_⟩
    change A.height s ((D.chart z).val.2 0) = _
    rw [hz]
    have hs : d.time (0, z.2) = s := h₁.trans (add_zero _)
    have e := h₂
    change A.height (d.time (0, z.2)) ((d.chart (0, z.2)).val.2 0) = _ at e
    rw [hs] at e
    exact e
  refine ⟨⟨h', D, R, he, ?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hD, ht'.eventually hb] with z hz he
    rw [hz]
    exact he
  · filter_upwards [hD, ht''.eventually hD, ht'.eventually hi] with z hz hw he
    intro i j hij
    rw [hz, hw]
    exact he i j hij
  · change fderiv ℝ (Prod.fst : V → ℝ) 0 (1, 0) ≠ 0
    rw [fderiv_fst]
    exact one_ne_zero
  · change R.jacobian 0 ≠ 0
    simpa [R, ReducedBranchFlag.jacobian, fderiv_fst] using r.level_regular hj

end ExoticS4.Movie.FlagBranchChart

namespace ExoticS4.Movie.FlagFamily.freeze

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {s : ℝ} {p : M}

theorem regularSingle (h : FlagConfiguration.regularSingle (A := A) s p) :
    FlagConfiguration.regularSingle (A := A.freeze s) 0 p := by
  rcases h with h | ⟨hb, hh, b, ht, hj⟩
  · exact .inl h
  · exact .inr ⟨hb, hh, b.stationary ht hj⟩

end ExoticS4.Movie.FlagFamily.freeze
