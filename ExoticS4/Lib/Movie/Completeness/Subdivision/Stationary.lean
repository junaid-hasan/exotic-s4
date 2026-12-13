module

public import ExoticS4.Lib.Movie.Completeness.Subdivision.SliceCoordinates
public import ExoticS4.Lib.Movie.ConfluenceHeightExclusion
public import ExoticS4.Lib.Movie.FlagBranchReduction
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-! # Ordinary cuts as stationary movies (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Double and triple points in a stationary family -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A : FlagFamily M}
  {s : ℝ} {k : ℕ}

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

/-! ## Inverting time along a resolved branch -/

namespace ExoticS4.Movie.FlagBranchChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A : FlagFamily M}
  {s : ℝ} {p : M}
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

theorem level_jacobian : b.reduced.jacobian 0 =
    fderiv ℝ b.reduced.time 0 (1, 0) *
      fderiv ℝ (b.reduced.height ∘ r.level) 0 (0, 1) := by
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
  change _ = _ * fderiv ℝ b.reduced.height 0 w
  have ew : w = w.1 • ((1, 0) : V) + (0, 1) := by ext <;> simp [hw]
  rw [ew, map_add, map_smul, smul_eq_mul] at ht0 ⊢
  unfold ReducedBranchFlag.jacobian
  linear_combination -fderiv ℝ b.reduced.height 0 (1, 0) * ht0

theorem level_regular (hj : b.reduced.jacobian 0 ≠ 0) :
    fderiv ℝ (b.reduced.height ∘ r.level) 0 (0, 1) ≠ 0 :=
  right_ne_zero_of_mul (r.level_jacobian ▸ hj)

end TimeInverse

end ExoticS4.Movie.FlagBranchChart

/-! ## Elapsed time on the signed double cover at a branch -/

namespace ExoticS4.Movie.FlagBranchChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A : FlagFamily M}
  {s : ℝ} {p : M}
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

/-! ## The closed double locus at a fixed branch -/

namespace ExoticS4.Movie.FlagBranchChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A : FlagFamily M}
  {s : ℝ} {p : M}
local notation "V" => FlagSourcePlane
variable {h : (s, fun _ : Fin 2 => p) ∈ closure (A.multiple 2)}
  (d : FlagStratumChart (closure (A.multiple 2)) ⟨(s, fun _ => p), h⟩ V)
  (ht : ∀ᶠ z in 𝓝 0, d.time z = s + z.1)
  (hb : ∀ᶠ z in 𝓝 0, (d.chart z).val.2 0 = (d.chart z).val.2 1 ↔ z.2 = 0)

theorem closure_subset :
    ∀ y ∈ closure ((A.freeze s).multiple 2), (s, y.2) ∈ closure (A.multiple 2) := by
  let f (z : ℝ × (Fin 2 → M)) := (s, z.2)
  have hf : Continuous f := continuous_const.prodMk continuous_snd
  exact fun _ hy => closure_minimal (t := f ⁻¹' closure (A.multiple 2))
    (fun z hz => subset_closure (s := A.multiple 2) (a := f z) hz)
    (isClosed_closure.preimage hf) hy

include ht hb in
/-- Although closure need not commute with a time slice, at an ordinary branch
the two orderings approach the diagonal within that slice (S8 §3, F l.587–601). -/
theorem stationary_closure : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ u : ℝ,
    (u, (d.chart (0, v)).val.2) ∈ closure ((A.freeze s).multiple 2) := by
  have hv : Tendsto (fun v : ℝ => ((0, v) : V)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
  have hmem : ∀ᶠ v in 𝓝 (0 : ℝ), v ≠ 0 → ∀ u : ℝ,
      (u, (d.chart (0, v)).val.2) ∈ (A.freeze s).multiple 2 := by
    filter_upwards [hv.eventually hb, hv.eventually ht] with v hne he
    intro hn u
    have h' : (d.chart (0, v)).val.2 0 ≠ (d.chart (0, v)).val.2 1 := mt hne.mp hn
    have hp := A.projection_eq_of_mem_closure_multiple (d.chart (0, v)).property
    rw [show (d.chart (0, v)).val.1 = s from he.trans (add_zero _)] at hp
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (h' hij).elim
      · exact (h' hij.symm).elim
      · rfl
    · intro i j
      fin_cases i <;> fin_cases j
      · rfl
      · exact hp
      · exact hp.symm
      · rfl
  filter_upwards [hmem] with v hv'
  intro u
  by_cases hn : v = 0
  · subst v
    have he : Tendsto (fun r : ℝ => (u, (d.chart (0, r)).val.2))
        (𝓝[≠] 0) (𝓝 (u, (d.chart (0, 0)).val.2)) :=
      tendsto_const_nhds.prodMk_nhds ((continuousAt_subtypeVal.snd).tendsto.comp
        ((d.chart.continuousAt d.zero_mem).tendsto.comp
          (hv.mono_left nhdsWithin_le_nhds)))
    apply mem_closure_of_tendsto he
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hn
    exact hw hn u
  · exact subset_closure (hv' hn u)

include ht hb in
theorem stationary_signed :
    ∃ h' : (0, fun _ : Fin 2 => p) ∈ closure ((A.freeze s).multiple 2),
    ∃ D : FlagStratumChart (closure ((A.freeze s).multiple 2)) ⟨(0, fun _ => p), h'⟩ V,
      ∀ᶠ z in 𝓝 0, (D.chart z).val = (z.1, (d.chart (0, z.2)).val.2) := by
  let t : d.TimeCoordinate :=
    ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, (1, 0), rfl, ht⟩
  have hf (z : V) : t.frozen z = (z.1, (d.chart (0, z.2)).val.2) := by
    have he : t.fibre z = (0, z.2) := by
      rw [t.fibre_apply]
      change z - z.1 • ((1, 0) : V) = _
      ext <;> simp
    rw [FlagStratumChart.TimeCoordinate.frozen, he]
    rfl
  have he : ∀ᶠ z in 𝓝 (0 : V), t.frozen z ∈ closure ((A.freeze s).multiple 2) := by
    filter_upwards [continuous_snd.continuousAt.eventually
      (stationary_closure d ht hb)] with z hz
    rw [hf]
    exact hz _
  have hh := he.self_of_nhds
  rw [t.center] at hh
  refine ⟨hh, ?_⟩
  obtain ⟨D, hD⟩ := t.exists_chart closure_subset he
    (y := ⟨(0, fun _ => p), hh⟩) rfl
  exact ⟨D, hD.mono fun z hz => hz.trans (hf z)⟩

end ExoticS4.Movie.FlagBranchChart

/-! ## The reduced flag of a stationary branch -/

namespace ExoticS4.Movie.FlagBranchChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A : FlagFamily M}
  {s : ℝ} {p : M}
local notation "V" => FlagSourcePlane

/-- Freezing the parameter divides the reduced Jacobian by the
nonzero time derivative along the diagonal (F l.587–601). -/
theorem stationary_jacobian (b : FlagBranchChart A s p)
    (ht : fderiv ℝ b.reduced.time 0 (1, 0) ≠ 0) :
    ∃ D : FlagBranchChart (A.freeze s) 0 p,
      fderiv ℝ D.reduced.time 0 (1, 0) ≠ 0 ∧
        b.reduced.jacobian 0 = fderiv ℝ b.reduced.time 0 (1, 0) * D.reduced.jacobian 0 := by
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
  · change _ = _ * R.jacobian 0
    simpa [R, ReducedBranchFlag.jacobian, fderiv_fst] using r.level_jacobian

/-- A regular branch on a slice stays regular when that slice is made
stationary. The nonzero reduced height slope is taken at fixed physical
time, after passing to the squared separation coordinate (S8 §3,
F l.587–601). -/
theorem stationary (b : FlagBranchChart A s p)
    (ht : fderiv ℝ b.reduced.time 0 (1, 0) ≠ 0) (hj : b.reduced.jacobian 0 ≠ 0) :
    ∃ D : FlagBranchChart (A.freeze s) 0 p,
      fderiv ℝ D.reduced.time 0 (1, 0) ≠ 0 ∧ D.reduced.jacobian 0 ≠ 0 := by
  obtain ⟨D, hD, he⟩ := b.stationary_jacobian ht
  exact ⟨D, hD, right_ne_zero_of_mul (he ▸ hj)⟩

end ExoticS4.Movie.FlagBranchChart

namespace ExoticS4.Movie.FlagFamily.freeze

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A : FlagFamily M}
  {s : ℝ} {p : M}

theorem regularSingle (h : FlagConfiguration.regularSingle (A := A) s p) :
    FlagConfiguration.regularSingle (A := A.freeze s) 0 p := by
  rcases h with h | ⟨hb, hh, b, ht, hj⟩
  · exact .inl h
  · exact .inr ⟨hb, hh, b.stationary ht hj⟩

end ExoticS4.Movie.FlagFamily.freeze

/-! ## Regularity of intermediate movies at ordinary times -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A : FlagFamily M}
  {s : ℝ} {k : ℕ}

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
