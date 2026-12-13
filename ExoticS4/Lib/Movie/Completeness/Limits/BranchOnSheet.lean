module

public import ExoticS4.Lib.Movie.Completeness.Limits.Conormals
public import ExoticS4.Lib.Movie.FlagMixedBranch

/-! # The branch boundary and the external extremum at MM8 (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {l : ℕ}

open FlagConfiguration Confluence EventEquations

/-! ## At a noncritical branch, time and height determine projected velocity -/

section

namespace Mixed

open Chart

variable {β : FlagBranchChart B s p}
local notation "foot" => ((s, c p p) : S)

theorem branch_line (hb : B.IsBranch s p) (hc : ¬B.IsHeightCritical s p)
    {v : V} (hz : ht (B.projectedTangent s p v) = 0) : B.projectedTangent s p v = 0 := by
  have h := slope_singular (mem_chart_source _ _) hb
  rw [slope_center] at h
  obtain ⟨b, r, hd⟩ := kernel_dir h
  have he : ht (B.projectedTangent s p (basis (!b))) ≠ 0 := by
    intro hn
    apply hc
    apply (critical_iff _ _ _).mpr
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨a, ha⟩ := axis_range hd w
    rw [ContinuousLinearMap.comp_apply, ha, map_smul, hn, smul_zero, zero_apply]
  obtain ⟨a, ha⟩ := axis_range hd v
  rw [ha, map_smul, smul_eq_mul] at hz
  rw [ha, (mul_eq_zero.mp hz).resolve_right he, zero_smul]

theorem velocity_eq (hb : B.IsBranch s p) (hc : ¬B.IsHeightCritical s p)
    {v w : S} (htime : v.1 = w.1)
    (hh : ht (fderiv ℝ (position B p) foot v) = ht (fderiv ℝ (position B p) foot w)) :
    fderiv ℝ (position B p) foot v = fderiv ℝ (position B p) foot w := by
  have he : fderiv ℝ (position B p) foot (v - w) =
      B.projectedTangent s p (v.2 - w.2) := by
    rw [show v - w = inr ℝ ℝ V (v.2 - w.2) from Prod.ext (sub_eq_zero.mpr htime) rfl]
    have h := (smooth_position B p s).differentiableAt (by simp)
    exact (DFunLike.congr_fun (fderiv_slice_right h).symm _).trans
      (DFunLike.congr_fun (slope_center B p s) _)
  rw [← sub_eq_zero, ← map_sub, he]
  apply branch_line hb hc
  rw [← he, map_sub, map_sub, sub_eq_zero]
  exact hh

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem reduced_zero (β : FlagBranchChart B s p) : β.reduced.time 0 = s := by
  have h := β.realizes.self_of_nhds.1
  simpa [FlagStratumChart.time, β.signed.centered, Prod.mk_zero_zero] using h.symm

theorem projected_velocity {q₀ : B.multiple k}
    (d : FlagStratumChart (B.multiple k) q₀ X) (i : Fin k) (v : X) :
    fderiv ℝ (projected d i) 0 v =
      fderiv ℝ (position B (q₀.val.2 i)) (q₀.val.1, c (q₀.val.2 i) (q₀.val.2 i))
        (fderiv ℝ d.time 0 v, velocity d v i) := by
  unfold Confluence.projected
  rw [fderiv_comp _ ((smooth_projected_base d i).differentiableAt (by simp))
    ((smooth_node d i).differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    node_derivative, node_center]

theorem physical_velocity {q₀ : B.multiple k}
    (d : FlagStratumChart (B.multiple k) q₀ X) (i : Fin k) (v : X) :
    fderiv ℝ (d.height B i) 0 v = ht (fderiv ℝ (projected d i) 0 v) := by
  have he : ht ∘ projected d i =ᶠ[𝓝 0] d.height B i := (projection_germ d i).fun_comp ht
  have hs : ContDiffAt ℝ ∞ (projected d i) 0 :=
    (smooth_projected_base d i).comp 0 (smooth_node d i)
  rw [← he.fderiv_eq, ht.fderiv_comp_left (hs.differentiableAt (by simp))]
  rfl

end Mixed

end

/-! ## Derivatives of the physical projection on the branch boundary -/

section

namespace Mixed

open Chart

variable {β : FlagBranchChart B s p} {γ : V → Q}
local notation "foot" => ((s, c p p) : S)

/-- A smooth extension of the common projection, as supplied by
the transverse sheet test at MM8 (F l.587–601). -/
structure ProjectionExtension (β : FlagBranchChart B s p) (γ : V → Q) : Prop where
  smooth : ContDiffAt ℝ ∞ γ 0
  agrees : ∀ᶠ z in 𝓝 (0 : V), γ (z.1, z.2 ^ 2) =
    B.projection (β.signed.time z) ((β.signed.chart z).val.2 0)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem ProjectionExtension.boundary (h : ProjectionExtension β γ) :
    ∀ᶠ t : ℝ in 𝓝 0, γ (t, 0) = position B p (branchPath β t) ∧
      β.reduced.time (t, 0) = (branchPath β t).1 ∧
      β.reduced.height (t, 0) = ht (γ (t, 0)) := by
  have ht' : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hm := ht'.eventually (in_source β.signed (j := fun _ => p)
    (fun _ => mem_chart_source _ _))
  filter_upwards [ht'.eventually h.agrees, ht'.eventually β.realizes, hm] with t he hh hm
  simp only [zero_pow (by decide : 2 ≠ 0)] at he hh
  rw [he]
  refine ⟨?_, hh.1.symm, hh.2.symm⟩
  unfold position branchPath
  rw [(c p).left_inv (hm 0)]

theorem ProjectionExtension.velocity (h : ProjectionExtension β γ) (u : ℝ) :
    fderiv ℝ γ 0 (u, 0) = fderiv ℝ (position B p) foot (fderiv ℝ (branchPath β) 0 u) ∧
    fderiv ℝ β.reduced.time 0 (u, 0) = (fderiv ℝ (branchPath β) 0 u).1 ∧
    fderiv ℝ β.reduced.height 0 (u, 0) = ht (fderiv ℝ γ 0 (u, 0)) := by
  have e : (fun t : ℝ => γ (t, 0)) =ᶠ[𝓝 0] position B p ∘ branchPath β :=
    h.boundary.mono fun _ h => h.1
  have f : (fun t : ℝ => β.reduced.time (t, 0)) =ᶠ[𝓝 0] (fst ℝ ℝ V) ∘ branchPath β :=
    h.boundary.mono fun _ h => h.2.1
  have g : (fun t : ℝ => β.reduced.height (t, 0)) =ᶠ[𝓝 0] ht ∘ (fun t => γ (t, 0)) :=
    h.boundary.mono fun _ h => h.2.2
  have hb := (branchPath_smooth β).differentiableAt (by simp)
  have hp : ContDiffAt ℝ ∞ (position B p) (branchPath β 0) := by
    rw [branchPath_zero]
    exact smooth_position _ _ _
  have hd := h.smooth.differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fun t : ℝ => γ (t, 0)) 0 :=
    hd.comp (f := fun t : ℝ => (t, 0)) 0
      (differentiableAt_id.prodMk (differentiableAt_const 0))
  have a := e.fderiv_eq (𝕜 := ℝ)
  have b := f.fderiv_eq (𝕜 := ℝ)
  have d := g.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_slice_left hd, fderiv_comp _ (hp.differentiableAt (by simp)) hb,
    branchPath_zero] at a
  rw [fderiv_slice_left (β.reduced.smooth_time.differentiableAt (by simp)),
    (fst ℝ ℝ V).fderiv_comp_left hb] at b
  rw [fderiv_slice_left (β.reduced.smooth_height.differentiableAt (by simp)),
    ht.fderiv_comp_left hc, fderiv_slice_left hd] at d
  exact ⟨DFunLike.congr_fun a u, DFunLike.congr_fun b u, DFunLike.congr_fun d u⟩

end Mixed

end

/-! ## The external incidence at a branch and its derivative -/

section

namespace Mixed

open Chart

variable {q : M} {β : FlagBranchChart B s p} {γ : V → Q}

theorem ProjectionExtension.derivative (h : ProjectionExtension β γ) (q : M) (u : ℝ) (v : V) :
    fderiv ℝ (fun x => β.sheetIncidence q γ (x, 0)) 0 (u, v) =
      fderiv ℝ γ 0 (u, 0) -
      fderiv ℝ (position B q) (s, c q q) (fderiv ℝ β.reduced.time 0 (u, 0), v) := by
  let r : S →L[ℝ] V := (fst ℝ ℝ V).prod 0
  let y (x : S) := (β.reduced.time (r x), c q q + x.2)
  have hr : r 0 = 0 := map_zero _
  have hy : y 0 = (s, c q q) := by simp [y, reduced_zero]
  have hd : HasFDerivAt (γ ∘ r) ((fderiv ℝ γ (r 0)).comp r) 0 :=
    ((show ContDiffAt ℝ ∞ γ (r 0) by rw [hr]; exact h.smooth).differentiableAt
      (by simp)).hasFDerivAt.comp _ r.hasFDerivAt
  have ht : ContDiffAt ℝ ∞ β.reduced.time (r 0) := by rw [hr]; exact β.reduced.smooth_time
  have hn := ((ht.differentiableAt (by simp)).hasFDerivAt.comp (0 : S) r.hasFDerivAt).prodMk
    (hasFDerivAt_snd.const_add (c q q))
  have hp : ContDiffAt ℝ ∞ (position B q) (y 0) := by
    rw [hy]
    exact smooth_position _ _ _
  have he := hd.sub ((hp.differentiableAt (by simp)).hasFDerivAt.comp (f := y) 0 hn)
  have e := DFunLike.congr_fun he.fderiv (u, v)
  rw [hr, hy] at e
  exact e

variable {q₂ : B.multiple 2} {D : FlagDoubleTimeChart B q₂}

theorem boundary_rank {β : FlagBranchChart B q₂.val.1 (q₂.val.2 0)}
    (h : β.IsTransverseSheet (q₂.val.2 1)) (hc : ¬B.IsHeightCritical q₂.val.1 (q₂.val.2 0))
    (u : ℝ) (v : V)
    (ht : fderiv ℝ β.reduced.time 0 (u, 0) = fderiv ℝ D.chart.time 0 v)
    (hh : fderiv ℝ β.reduced.height 0 (u, 0) = fderiv ℝ (D.chart.height B 0) 0 v) :
    u = 0 := by
  obtain ⟨γ, hγ, he, L, hL, _⟩ := h
  have hg : ProjectionExtension β γ := ⟨hγ, he⟩
  obtain ⟨hp, hτ, hh'⟩ := hg.velocity u
  rw [physical_velocity, projected_velocity, hh', hp] at hh
  have hd := velocity_eq (actual_branch β) hc (hτ.symm.trans ht) hh
  have eq := DFunLike.congr_fun ((projected_eq D.chart 0 1).fderiv_eq (𝕜 := ℝ)) v
  rw [projected_velocity, projected_velocity] at eq
  have hn : (u, velocity D.chart v 1) = (0 : S) := by
    apply L.injective
    rw [map_zero]
    change (L : S →L[ℝ] Q) _ = _
    rw [← hL, hg.derivative, ht, hp, hd, eq, sub_self]
  exact congrArg Prod.fst hn

end Mixed

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets FlagFamily BranchJet

variable {B : FlagFamily M} {s : ℝ} {p : M} {r : ℝ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## Equal heights on the branch and external double sheet -/

section

namespace Mixed

open Chart

variable {β : FlagBranchChart B s p} {q₂ : B.multiple 2} {D : FlagDoubleTimeChart B q₂}

theorem vertical_zero (h : IsMorseDoubleHeight (D.chart.height B 0))
    (v : V) (ht : fderiv ℝ D.chart.time 0 v = 0)
    (hd : fderiv ℝ (fibre (D.chart.height B 0)) 0 v = 0) : v = 0 := by
  have e : D.chart.time =ᶠ[𝓝 0] fun z => q₂.val.1 + z.1 := D.time_eq
  rw [e.fderiv_eq, (hasFDerivAt_fst.const_add _).fderiv] at ht
  have hn := h.2
  rw [← second_fibre, (fibre_eq (smooth_fibre D.contDiffAt_height)).eq_of_nhds] at hn
  change v.1 = 0 at ht
  rw [BranchJet.Change.compose_row _ v, ht, zero_mul, zero_add] at hd
  exact Prod.ext ht ((mul_eq_zero.mp hd).resolve_right hn)

theorem external_immersion {β : FlagBranchChart B q₂.val.1 (q₂.val.2 0)}
    (h : β.IsTransverseSheet (q₂.val.2 1)) (hc : ¬B.IsHeightCritical q₂.val.1 (q₂.val.2 0))
    (hm : IsMorseDoubleHeight (D.chart.height B 0)) :
    let F (z : S) := (β.reduced.time (z.1, 0) - D.chart.time z.2,
      β.reduced.height (z.1, 0) - D.chart.height B 0 z.2, fibre (D.chart.height B 0) z.2)
    ∃ U ∈ 𝓝 (0 : S), InjOn F U := by
  let r : S →L[ℝ] V := (fst ℝ ℝ V).prod 0
  let π := snd ℝ ℝ V
  have a : ContDiffAt ℝ ∞ β.reduced.time (r 0) := by rw [map_zero]; exact β.reduced.smooth_time
  have b : ContDiffAt ℝ ∞ β.reduced.height (r 0) := by rw [map_zero]; exact β.reduced.smooth_height
  have d : ContDiffAt ℝ ∞ D.chart.time (π 0) := D.chart.smooth.fst
  have e : ContDiffAt ℝ ∞ (D.chart.height B 0) (π 0) := D.contDiffAt_height
  have f : ContDiffAt ℝ ∞ (fibre (D.chart.height B 0)) (π 0) := smooth_fibre D.contDiffAt_height
  have hr := r.contDiff.contDiffAt (n := ∞) (x := 0)
  have hπ := π.contDiff.contDiffAt (n := ∞) (x := 0)
  refine near_inj (((a.comp 0 hr).sub (d.comp 0 hπ)).prodMk
    (((b.comp 0 hr).sub (e.comp 0 hπ)).prodMk (f.comp 0 hπ))) ?_
  have hd {g : V → ℝ} {L : S →L[ℝ] V} (h : ContDiffAt ℝ ∞ g (L 0)) :
      HasFDerivAt (g ∘ L) ((fderiv ℝ g 0).comp L) 0 := by
    simpa only [map_zero] using (h.differentiableAt (by simp)).hasFDerivAt.comp
      (f := L) (0 : S) L.hasFDerivAt
  have hF := ((hd a).sub (hd d)).prodMk (((hd b).sub (hd e)).prodMk (hd f))
  rw [injective_iff_map_eq_zero]
  rintro ⟨u, v⟩ hz
  erw [hF.fderiv] at hz
  have ht := sub_eq_zero.mp (show fderiv ℝ β.reduced.time 0 (u, 0) -
    fderiv ℝ D.chart.time 0 v = 0 from congrArg Prod.fst hz)
  have hh := sub_eq_zero.mp (show fderiv ℝ β.reduced.height 0 (u, 0) -
    fderiv ℝ (D.chart.height B 0) 0 v = 0 from congrArg (fun z => z.2.1) hz)
  have hu := boundary_rank (D := D) h hc u v ht hh
  subst u
  have h₀ : fderiv ℝ D.chart.time 0 v = 0 := ht.symm.trans (map_zero _)
  exact Prod.ext rfl (vertical_zero hm v h₀ (congrArg (fun z => z.2.2) hz))

end Mixed

end

/-! ## Local exclusion of an R1 level tied with an external R2 level -/

section

namespace Mixed

open Chart

variable {β : FlagBranchChart B s p} {q₂ : B.multiple 2} {D : FlagDoubleTimeChart B q₂}

theorem no_external {β : FlagBranchChart B q₂.val.1 (q₂.val.2 0)}
    (h : β.IsTransverseSheet (q₂.val.2 1)) (hc : ¬B.IsHeightCritical q₂.val.1 (q₂.val.2 0))
    (hm : IsMorseDoubleHeight (D.chart.height B 0)) :
    ∀ᶠ z : V × V in 𝓝 0, (β.signed.chart z.1).val.2 0 = (β.signed.chart z.1).val.2 1 →
      jac (flag B D.chart) z.2 = 0 → flag B β.signed z.1 = flag B D.chart z.2 →
      β.signed.time z.1 = q₂.val.1 := by
  obtain ⟨U, hU, hi⟩ := external_immersion h hc hm
  have hl : Tendsto Prod.fst (𝓝 (0 : V × V)) (𝓝 (0 : V)) := continuousAt_fst
  have hr : Tendsto Prod.snd (𝓝 (0 : V × V)) (𝓝 (0 : V)) := continuousAt_snd
  have ht := hl.fst_nhds.prodMk_nhds hr
  have he : β.reduced.height 0 = D.chart.height B 0 0 := by
    have e : β.signed.height B 0 0 = β.reduced.height 0 := by
      simpa [Prod.mk_zero_zero] using β.realizes.self_of_nhds.2
    rw [← e]
    unfold FlagStratumChart.height FlagStratumChart.time
    rw [β.signed.centered, D.chart.centered]
  have h₀ : D.chart.time 0 = q₂.val.1 := by rw [FlagStratumChart.time, D.chart.centered]
  filter_upwards [ht.eventually_mem hU, hl.eventually β.boundary, hl.eventually β.realizes,
    hr.eventually (jac_fibre D)] with z hz hb heq hj hs hd hflag
  have ha : β.signed.time z.1 = D.chart.time z.2 := by
    have h := congrArg Prod.fst hflag
    exact h
  have hh : β.signed.height B 0 z.1 = D.chart.height B 0 z.2 := by
    have h := congrArg Prod.snd hflag
    exact h
  have hu := hb.mp hs
  rw [hu, zero_pow (by decide : 2 ≠ 0)] at heq
  have hv : (z.1.1, z.2) = (0 : S) := by
    apply hi hz (mem_of_mem_nhds hU)
    have hf : fibre (D.chart.height B 0) 0 = 0 := hm.1
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.mk_zero_zero, reduced_zero, h₀, he, hf,
      ← heq.1, ← heq.2, ha, hh, hj.symm.trans hd, sub_self]
  exact ha.trans ((congrArg D.chart.time (congrArg Prod.snd hv)).trans h₀)

end Mixed

end

/-! ## Separation of branch and double heights at a common limiting sheet -/

section

namespace Approach

variable {A : Approach G} {D : Test} {a b d e : A.Sheet}

open Chart

theorem Branch.no_double_tie (h : Branch a) (hp : CriticalPair a a (closure (B.multiple 2)))
    (hd : Double b d) (hc : b.center = a.center) (ht : Tie a b)
    (hn : Different a b) (hm : Different a d) : False := by
  by_cases he : d.center = b.center
  · exact no_signed_tie hp hd.critical Subset.rfl subset_closure h.limit rfl hc (he.trans hc)
      ht hn hm
  have hb : B.IsBranch A.t b.center := hc.symm ▸ h.limit
  obtain ⟨_, _, ⟨hn, _⟩, _, ⟨β, hβ, _⟩, q', hq, _, D, hD⟩ :=
    G.tests.passage _ A.interval _ b.core _ d.core (Ne.symm he) hb hd.cross.same.limit
  let q : B.multiple 2 := ⟨_, pair_mem (Ne.symm he) hd.cross.same.limit⟩
  have eq : q' = q := Subtype.ext hq
  subst q'
  have hu := Mixed.no_external (D := D) (β := β) hβ hn hD
  obtain ⟨z, hz, h₁⟩ := hp.coordinates β.signed (by
    change (A.t, fun _ => b.center) = _
    rw [hc]
    exact Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)) Subset.rfl
  obtain ⟨w, hw, h₂⟩ := hd.critical.coordinates D.chart rfl Subset.rfl
  obtain ⟨n, hn, hi, h₁, h₂, ht⟩ := (A.avoids.and (((hz.prodMk_nhds hw).eventually hu).and
    (h₁.and (h₂.and ht)))).exists
  have he : flag B β.signed (z n) = flag B D.chart (w n) := by
    unfold flag FlagStratumChart.height FlagStratumChart.time
    rw [h₁.1, h₂.1]
    exact Prod.ext rfl ht
  apply hn
  have hsv : (β.signed.chart (z n)).val.2 0 = (β.signed.chart (z n)).val.2 1 := by
    rw [h₁.1]
    rfl
  have e := hi hsv h₂.2 he
  change (β.signed.chart (z n)).val.1 = A.t at e
  rwa [h₁.1] at e

end Approach

end

end ExoticS4.Movie.EventLimits
