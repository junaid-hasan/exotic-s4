module

public import ExoticS4.Lib.Movie.FlagSliceBranch

/-! # Elapsed time on the signed double cover at a branch (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagBranchChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {s : ℝ} {p : M}

local notation "V" => FlagSourcePlane

namespace TimeInverse

variable {b : FlagBranchChart A s p} (r : b.TimeInverse)

/-- Keep signed separation on the double cover, using the inverse in the
squared coordinate for the longitudinal variable (S8 §3, F l.587–601). -/
def lift (z : V) : V := ((r.coord (z.1, z.2 ^ 2)).1, z.2)

theorem lift_zero : r.lift 0 = 0 := by
  simp [lift, Prod.mk_zero_zero, r.zero]

theorem lift_smooth : ContDiffAt ℝ ∞ r.lift 0 := by
  have hs : ContDiff ℝ ∞ (fun z : V => (z.1, z.2 ^ 2)) := by fun_prop
  apply ContDiffAt.prodMk _ contDiffAt_snd
  exact (ContDiffAt.comp _ (by simpa [Prod.mk_zero_zero] using r.smooth)
    hs.contDiffAt).fst

theorem lift_eq : ∀ᶠ z in 𝓝 0,
    b.reduced.time (r.coord (z.1, z.2 ^ 2)) = s + z.1 ∧
    ((r.lift z).1, (r.lift z).2 ^ 2) = r.coord (z.1, z.2 ^ 2) := by
  have ht : Tendsto (fun z : V => ((z.1, z.2 ^ 2) : V)) (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk (continuous_snd.pow 2)).tendsto' _ _ (by simp [Prod.mk_zero_zero])
  exact (ht.eventually r.eqn).mono fun z hz => ⟨hz.1, Prod.ext rfl hz.2.symm⟩

theorem exists_signed :
    ∃ d : FlagStratumChart (closure (A.multiple 2))
        ⟨(s, fun _ => p), b.on_diagonal⟩ V,
      (∀ᶠ z in 𝓝 0, d.time z = s + z.1) ∧
      (∀ᶠ z in 𝓝 0, d.height A 0 z = b.reduced.height (r.coord (z.1, z.2 ^ 2))) ∧
      (∀ᶠ z in 𝓝 0, (d.chart z).val.2 0 = (d.chart z).val.2 1 ↔ z.2 = 0) ∧
      (∀ᶠ z in 𝓝 0, ∀ i j : Fin 2, i ≠ j →
        (d.chart (z.1, -z.2)).val.2 i = (d.chart z).val.2 j) := by
  let g (z : V) := (b.reduced.time (z.1, z.2 ^ 2) - s, z.2)
  have hg : ContDiffAt ℝ ∞ g 0 := by
    have hs : ContDiff ℝ ∞ (fun z : V => (z.1, z.2 ^ 2)) := by fun_prop
    have ht : ContDiffAt ℝ ∞ b.reduced.time ((0 : V).1, (0 : V).2 ^ 2) := by
      simpa [Prod.mk_zero_zero] using b.reduced.smooth_time
    exact ((ht.comp (f := fun z : V => (z.1, z.2 ^ 2)) 0 hs.contDiffAt).sub
      contDiffAt_const).prodMk contDiffAt_snd
  have he : ∀ᶠ z in 𝓝 0, g (r.lift z) = z := by
    filter_upwards [r.lift_eq] with z hz
    exact Prod.ext ((congrArg (fun w => b.reduced.time w - s) hz.2).trans
      (sub_eq_iff_eq_add'.mpr hz.1)) rfl
  obtain ⟨d, hd⟩ := b.signed.reparametrize r.lift_zero r.lift_smooth hg he
  have ht : Tendsto r.lift (𝓝 0) (𝓝 0) := by
    simpa only [r.lift_zero] using r.lift_smooth.continuousAt.tendsto
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ht.eventually b.realizes, r.lift_eq] with z hr he
    exact (congrArg (fun a => (a : closure (A.multiple 2)).val.1) (hd z)).trans
      (hr.1.trans ((congrArg b.reduced.time he.2).trans he.1))
  · filter_upwards [ht.eventually b.realizes, r.lift_eq] with z hr he
    unfold FlagStratumChart.height FlagStratumChart.time
    rw [hd]
    exact hr.2.trans (congrArg b.reduced.height he.2)
  · filter_upwards [ht.eventually b.boundary] with z hz
    rw [hd]
    exact hz
  · filter_upwards [ht.eventually b.interchange] with z hz
    intro i j hn
    rw [hd, hd, show r.lift (z.1, -z.2) = ((r.lift z).1, -(r.lift z).2) by
      simp only [lift, neg_sq]]
    exact hz i j hn

end TimeInverse

end ExoticS4.Movie.FlagBranchChart
