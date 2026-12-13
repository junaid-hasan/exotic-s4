module

public import ExoticS4.Lib.Movie.FlagStationaryMultiple
public import ExoticS4.Lib.Movie.FlagBranchReduction
public import Mathlib.Tactic.LinearCombination

/-! # Inverting time along a resolved branch (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagBranchChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {s : ℝ} {p : M}

local notation "V" => FlagSourcePlane

/-- Inverse of the reduced time coordinate, holding the squared separation
fixed (S8 §3, F l.587–601). -/
structure TimeInverse (b : FlagBranchChart A s p) where
  /-- From elapsed time and squared separation to reduced coordinates (S8 §3). -/
  coord : V → V
  zero : coord 0 = 0
  smooth : ContDiffAt ℝ ∞ coord 0
  eqn : ∀ᶠ z in 𝓝 0, b.reduced.time (coord z) = s + z.1 ∧ (coord z).2 = z.2

variable (b : FlagBranchChart A s p)

/-- At a regular R1 the reduced time and squared separation are coordinates
(F l.587–601, S8 §3). -/
theorem exists_timeInverse (h : fderiv ℝ b.reduced.time 0 (1, 0) ≠ 0) :
    Nonempty b.TimeInverse := by
  let f (z : V) : V := (b.reduced.time z - s, z.2)
  have hc : b.reduced.time 0 = s := by
    have he := b.realizes.self_of_nhds.1
    simpa only [FlagStratumChart.time, b.signed.centered, Prod.fst_zero,
      Prod.snd_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Prod.mk_zero_zero] using he.symm
  have h0 : f 0 = 0 := Prod.ext (sub_eq_zero.mpr hc) rfl
  have hs : ContDiffAt ℝ ∞ f 0 :=
    (b.reduced.smooth_time.sub contDiffAt_const).prodMk contDiffAt_snd
  have hi : Injective (fderiv ℝ f 0) := by
    have hd := (b.reduced.smooth_time.differentiableAt (by simp)).hasFDerivAt
    have df := ((hd.sub_const s).prodMk hasFDerivAt_snd).fderiv
    change Injective (fderiv ℝ (fun z => (b.reduced.time z - s, z.2)) 0)
    rw [df]
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have hsnd : z.2 = 0 := congrArg Prod.snd hz
    have hfst : fderiv ℝ b.reduced.time 0 z = 0 := congrArg Prod.fst hz
    have he : z = z.1 • ((1, 0) : V) := Prod.ext (mul_one _).symm (hsnd.trans (mul_zero _).symm)
    rw [he, map_smul, smul_eq_mul] at hfst
    exact Prod.ext ((mul_eq_zero.mp hfst).resolve_right h) hsnd
  obtain ⟨g, hg, hg', he⟩ := FlagStratumChart.inverse h0 hs hi
  exact ⟨⟨g, hg, hg', he.mono fun z hz =>
    ⟨sub_eq_iff_eq_add'.mp (congrArg Prod.fst hz), by have e := congrArg Prod.snd hz; exact e⟩⟩⟩

namespace TimeInverse

variable {b} (r : b.TimeInverse)

/-- The reduced coordinate along the chosen fixed-time slice (S8 §3). -/
def level (z : V) : V := r.coord (0, z.2)

theorem level_smooth : ContDiffAt ℝ ∞ r.level 0 :=
  r.smooth.comp (f := fun z : V => ((0, z.2) : V)) _ (contDiffAt_const.prodMk contDiffAt_snd)

theorem level_regular (hj : b.reduced.jacobian 0 ≠ 0) :
    fderiv ℝ (b.reduced.height ∘ r.level) 0 (0, 1) ≠ 0 := by
  let w := fderiv ℝ r.level 0 (0, 1)
  have h0 : r.level 0 = 0 := r.zero
  have ht : Tendsto (fun z : V => ((0, z.2) : V)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
  have he := ht.eventually r.eqn
  have e : b.reduced.time ∘ r.level =ᶠ[𝓝 0] Function.const V s :=
    he.mono fun _ h => h.1.trans (add_zero _)
  have e' : Prod.snd ∘ r.level =ᶠ[𝓝 0] Prod.snd := he.mono fun _ h => h.2
  have hd := r.level_smooth.differentiableAt (by simp)
  have ht' := e.fderiv_eq (𝕜 := ℝ)
  have hv := e'.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rw [h0]; exact b.reduced.smooth_time.differentiableAt (by simp))
    hd, h0, fderiv_const] at ht'
  rw [fderiv_comp _ differentiableAt_snd hd, fderiv_snd, fderiv_snd] at hv
  have hw : w.2 = 1 := DFunLike.congr_fun hv (0, 1)
  have ht0 : fderiv ℝ b.reduced.time 0 w = 0 := DFunLike.congr_fun ht' (0, 1)
  rw [fderiv_comp _ (by rw [h0]; exact b.reduced.smooth_height.differentiableAt (by simp))
    hd, h0]
  intro h
  change fderiv ℝ b.reduced.height 0 w = 0 at h
  have ew : w = w.1 • ((1, 0) : V) + (0, 1) := by ext <;> simp [hw]
  rw [ew, map_add, map_smul, smul_eq_mul] at h ht0
  apply hj
  unfold ReducedBranchFlag.jacobian
  linear_combination fderiv ℝ b.reduced.time 0 (1, 0) * h -
    fderiv ℝ b.reduced.height 0 (1, 0) * ht0

end TimeInverse

end ExoticS4.Movie.FlagBranchChart
