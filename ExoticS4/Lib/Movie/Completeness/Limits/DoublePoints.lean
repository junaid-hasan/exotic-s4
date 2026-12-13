module

public import ExoticS4.Lib.Movie.Completeness.Limits.Coordinates
public import ExoticS4.Lib.Movie.FlagDiagonalFiniteness
public import ExoticS4.Lib.Movie.MM7CriticalHeights
public import ExoticS4.Lib.Movie.BranchCollisionLimits

/-! # Separation at confluences and on the diagonal (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily BranchJet

local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {m l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration EventEquations

/-! ## Tangent equations and persistence of full rank -/

section

namespace Chart

variable {L R : Set (ℝ × (Fin k → M))}

open BranchJet.Change

variable {f : V → V} {z : V}

theorem row_zero {L R : Dual} {v : V} (hL : L ≠ 0)
    (h : L east * R north - L north * R east = 0) (hv : L v = 0) : R v = 0 := by
  rw [compose_row _ v] at hv ⊢
  by_cases he : L east = 0
  · have hn : L north ≠ 0 := fun hn => hL (ContinuousLinearMap.ext fun w => by
      rw [compose_row _ w, he, hn, mul_zero, mul_zero, zero_add, zero_apply])
    apply mul_left_cancel₀ hn
    linear_combination R north * hv - v.1 * h
  · apply mul_left_cancel₀ he
    linear_combination R east * hv + v.2 * h

theorem dependent {L R : Dual} {v : V} (hv : v ≠ 0) (hl : L v = 0) (hr : R v = 0) :
    L east * R north - L north * R east = 0 := by
  rw [compose_row _ v] at hl hr
  by_cases he : v.1 = 0
  · apply mul_left_cancel₀ (show v.2 ≠ 0 from fun hn => hv (Prod.ext he hn))
    linear_combination L east * hr - R east * hl
  · apply mul_left_cancel₀ he
    linear_combination R north * hl - L north * hr

theorem immersion_near [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {f : X → Y} {x : X}
    (hs : ContDiffAt ℝ ∞ f x) (hi : Injective (fderiv ℝ f x)) :
    ∀ᶠ z in 𝓝 x, Injective (fderiv ℝ f z) := by
  obtain ⟨ρ, hρ, hr⟩ := exists_smooth_local_leftInverse hs hi
  have he : ρ ∘ f =ᶠ[𝓝 x] id := hr
  filter_upwards [he.fderiv (𝕜 := ℝ), (hs.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually
    (by simp), hs.continuousAt.eventually ((hρ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually
      (by simp))] with z hz hf hg
  rw [fderiv_comp _ (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
    fderiv_id] at hz
  intro v w h
  have he := congrArg (fderiv ℝ ρ (f z)) h
  exact (DFunLike.congr_fun hz v).symm.trans (he.trans (DFunLike.congr_fun hz w))

theorem pair_immersion {g h : V → ℝ} {x : V}
    (hg : ContDiffAt ℝ ∞ g x) (hh : ContDiffAt ℝ ∞ h x)
    (hi : ∀ v, fderiv ℝ g x v = 0 → fderiv ℝ h x v = 0 → v = 0) :
    ∀ᶠ z in 𝓝 x, ∀ v, fderiv ℝ g z v = 0 → fderiv ℝ h z v = 0 → v = 0 := by
  have hin : Injective (fderiv ℝ (fun z => (g z, h z)) x) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [((hg.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hh.differentiableAt (by simp)).hasFDerivAt).fderiv] at hv
    exact hi v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  filter_upwards [immersion_near (hg.prodMk hh) hin,
    (hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
    (hh.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with z hz hg hh v hv hw
  apply hz
  rw [((hg.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hh.differentiableAt (by simp)).hasFDerivAt).fderiv, map_zero]
  exact Prod.ext hv hw

end Chart

end

/-! ## The time fold and the Jacobian of the double flag -/

section

namespace Chart

variable {R : Set (ℝ × (Fin k → M))} {F : V → V} {z : V} {g h : V → ℝ}

theorem jac_smooth (hs : ContDiffAt ℝ ∞ F z) : ContDiffAt ℝ ∞ (jac F) z := by
  have h := hs.fderiv_right (m := ∞) (by simp)
  have a := h.clm_apply (contDiffAt_const («c» := east))
  have b := h.clm_apply (contDiffAt_const («c» := north))
  exact (a.fst.mul b.snd).sub (b.fst.mul a.snd)

theorem jac_pair (hg : ContDiffAt ℝ ∞ g 0) (hh : ContDiffAt ℝ ∞ h 0) :
    jac (fun z => (g z, h z)) =ᶠ[𝓝 0] fun z =>
      fderiv ℝ g z east * fderiv ℝ h z north - fderiv ℝ g z north * fderiv ℝ h z east := by
  filter_upwards [(hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
    (hh.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with z hg hh
  unfold jac
  rw [((hg.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hh.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

theorem jac_stationary (hg : ContDiffAt ℝ ∞ g 0) (hh : ContDiffAt ℝ ∞ h 0)
    (hz : fderiv ℝ g 0 = 0) (v : V) :
    fderiv ℝ (jac (fun z => (g z, h z))) 0 v =
      fderiv ℝ (fderiv ℝ g) 0 v east * fderiv ℝ h 0 north -
      fderiv ℝ (fderiv ℝ g) 0 v north * fderiv ℝ h 0 east := by
  have a (u : V) := (hg.hasFDerivAt_fderiv (by simp)).clm_apply (hasFDerivAt_const u 0)
  have b (u : V) := (hh.hasFDerivAt_fderiv (by simp)).clm_apply (hasFDerivAt_const u 0)
  have e := ((a east).mul (b north)).sub ((a north).mul (b east))
  rw [(jac_pair hg hh).fderiv_eq]
  erw [e.fderiv]
  simp [hz, mul_comm]

theorem fold_rank (hg : ContDiffAt ℝ ∞ g 0) (hh : ContDiffAt ℝ ∞ h 0)
    (hz : fderiv ℝ g 0 = 0) (hn : fderiv ℝ h 0 ≠ 0)
    (hv : ∀ v ≠ 0, fderiv ℝ h 0 v = 0 → flagHessian g 0 v ≠ 0) :
    ∀ v, fderiv ℝ h 0 v = 0 → fderiv ℝ (jac (fun z => (g z, h z))) 0 v = 0 → v = 0 := by
  intro v he hj
  by_contra hne
  apply hv v hne he
  rw [flagHessian, iteratedFDeriv_two_apply]
  rw [jac_stationary hg hh hz] at hj
  exact row_zero (R := fderiv ℝ (fderiv ℝ g) 0 v) (v := v) hn (by linarith only [hj]) he

end Chart

end

/-! ## Separation and isolation at a confluence -/

section

namespace Chart

variable {F : V → V} {z : V}

/-- The singular flag is isolated, and two nearby critical points of
the same height on the same time slice must coincide (F l.587–601). -/
structure Stable (F : V → V) : Prop where
  isolated : ∀ᶠ z in 𝓝 0, Singular F z → z = 0
  unique : ∃ U ∈ 𝓝 (0 : V), InjOn F {z ∈ U | jac F z = 0}

theorem fold_stable {g h : V → ℝ} (hg : ContDiffAt ℝ ∞ g 0)
    (hh : ContDiffAt ℝ ∞ h 0) (hc : IsNondegenerateCriticalPoint g 0)
    (hn : fderiv ℝ h 0 ≠ 0)
    (hv : ∀ v ≠ 0, fderiv ℝ h 0 v = 0 → flagHessian g 0 v ≠ 0) :
    Stable fun z => (g z, h z) := by
  have hs := jac_smooth (hg.prodMk hh)
  have hr := fold_rank hg hh hc.fderiv_eq_zero hn hv
  constructor
  · obtain ⟨U, hU, hi⟩ := near_inj (hg.fderiv_right (m := ∞) (by simp))
      hc.isInvertible.injective
    filter_upwards [hU, pair_immersion hh hs hr, jac_pair hg hh,
      (hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hh.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with z hz hr he hg hh
    rintro ⟨hj, v, hv, ht, hd⟩
    refine hi hz (mem_of_mem_nhds hU) ?_
    rw [hc.fderiv_eq_zero]
    by_contra hne
    rw [((hg.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hh.differentiableAt (by simp)).hasFDerivAt).fderiv] at ht
    exact hv (hr v (row_zero hne (he.symm.trans hj) ht) hd)
  · obtain ⟨U, hU, hi⟩ := pair_inj hh hs hr
    refine ⟨U, hU, fun _ ha _ hb he => hi ha.1 hb.1 ?_⟩
    have e := congrArg Prod.snd he
    exact Prod.ext e (ha.2.trans hb.2.symm)

end Chart

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets CriticalProjection FlagFamily BranchJet

variable {B : FlagFamily M} {s : ℝ} {p : M}
local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)

open Confluence EventEquations

/-! ## Resolving the Jacobian along the branch boundary -/

section

namespace Chart

variable {L : Set (ℝ × (Fin k → M))}

open BranchJet.Change

variable {z : V} {β : FlagBranchChart B s p}

theorem square_tends : Tendsto squareSep (𝓝 0) (𝓝 0) := by
  simpa only [squareSep_zero] using (smooth_squareSep.continuous.continuousAt (x := 0)).tendsto

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem signed_pair (β : FlagBranchChart B s p) :
    flag B β.signed =ᶠ[𝓝 0] pair β.reduced ∘ squareSep :=
  β.realizes.mono fun _ h => Prod.ext h.1 h.2

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem signed_jac (β : FlagBranchChart B s p) :
    jac (flag B β.signed) =ᶠ[𝓝 0] fun z => 2 * z.2 * β.reduced.jacobian (squareSep z) := by
  have hs : ContDiffAt ℝ 2 (pair β.reduced) (squareSep 0) := by
    rw [squareSep_zero]
    exact (β.reduced.smooth_time.prodMk β.reduced.smooth_height).of_le (by simp)
  have hf : ContDiffAt ℝ 2 squareSep 0 := smooth_squareSep.contDiffAt.of_le (by simp)
  filter_upwards [jac_change hf hs (signed_pair β), square_tends.eventually
    (jac_det β.reduced)] with z he hj
  rw [he, Pi.mul_apply, Function.comp_apply, jac, jac, det_square, hj.2, mul_comm]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem signed_derivatives (β : FlagBranchChart B s p) :
    ∀ᶠ z in 𝓝 0, z.2 = 0 → ∀ v,
      (fderiv ℝ (flag B β.signed) z v).1 =
        v.1 * fderiv ℝ β.reduced.time (squareSep z) east ∧
      fderiv ℝ (jac (flag B β.signed)) z v =
        β.reduced.jacobian (squareSep z) * (2 * v.2) := by
  let L := β.reduced
  have hs : ContDiffAt ℝ ∞ (pair L) 0 := L.smooth_time.prodMk L.smooth_height
  filter_upwards [(signed_pair β).fderiv (𝕜 := ℝ), (signed_jac β).fderiv (𝕜 := ℝ),
    square_tends.eventually ((hs.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)),
    square_tends.eventually ((L.smooth_jacobian.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually
      (by simp))] with z he hj ha hb hz v
  have hd := smooth_squareSep.differentiable (by simp) z
  constructor
  · have hp := ha.differentiableAt (by simp)
    rw [he, fderiv_comp _ hp hd, ContinuousLinearMap.comp_apply, derivative_square, hz,
      mul_zero, zero_mul]
    have h : fderiv ℝ L.time (squareSep z) =
        (fst ℝ ℝ ℝ).comp (fderiv ℝ (pair L) (squareSep z)) := hp.hasFDerivAt.fst.fderiv
    have hv := DFunLike.congr_fun h (v.1, 0)
    rw [← show fderiv ℝ L.time (squareSep z) (v.1, 0) =
      (fderiv ℝ (pair L) (squareSep z) (v.1, 0)).1 from hv, compose_row]
    simp [L]
  · have h := (hasFDerivAt_snd.const_mul (2 : ℝ)).mul
      ((hb.differentiableAt (by simp)).hasFDerivAt.comp z hd.hasFDerivAt)
    rw [hj]
    erw [h.fderiv]
    simp [hz, L]

end Chart

end

/-! ## Singularities at and near the diagonal -/

section

namespace Chart

variable {L : Set (ℝ × (Fin k → M))}

open BranchJet.Change

variable {f : V → V} {z : V} {β : FlagBranchChart B s p}

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem boundary_singular (β : FlagBranchChart B s p)
    (h : β.reduced.IsBranchFold ∨ β.reduced.IsHorizontal) :
    Singular (flag B β.signed) 0 := by
  have e := (signed_derivatives β).self_of_nhds rfl
  constructor
  · rw [(signed_jac β).eq_of_nhds]
    simp
  · rcases h with h | h
    · exact ⟨east, by simp, (e _).1.trans (by simp [h.1]), (e _).2.trans (by simp)⟩
    · exact ⟨north, by simp, (e _).1.trans (by simp), (e _).2.trans (by simp [h.2.1])⟩

theorem singular_reduced (L : ReducedBranchFlag) :
    ∀ᶠ z in 𝓝 0, Singular (pair L) z →
      L.jacobian z = 0 ∧ fderiv ℝ L.jacobian z (L.timeLeafDirection z) = 0 := by
  have he : jac (pair L) =ᶠ[𝓝 0] L.jacobian := (jac_det L).mono fun _ h => h.2
  filter_upwards [jac_det L, he.fderiv (𝕜 := ℝ)] with z hz hd
  rintro ⟨hj, v, hv, ht, hdv⟩
  rw [hd] at hdv
  have hv' : fderiv ℝ L.time z v = 0 :=
    (DFunLike.congr_fun hz.1.hasFDerivAt.fst.fderiv v).trans ht
  refine ⟨hz.2.symm.trans hj, ?_⟩
  rw [compose_row]
  simp only [ReducedBranchFlag.timeLeafDirection]
  linear_combination dependent hv hv' hdv

theorem square_inj (hz : z.2 ≠ 0) : Injective (fderiv ℝ squareSep z) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [derivative_square] at hv
  have h₁ := congrArg Prod.fst hv
  have h₂ := congrArg Prod.snd hv
  exact Prod.ext h₁ ((mul_eq_zero.mp
    (show 2 * z.2 * v.2 = 0 from h₂)).resolve_left (mul_ne_zero two_ne_zero hz))

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem signed_exception (β : FlagBranchChart B s p) :
    ∀ᶠ z in 𝓝 0, Singular (flag B β.signed) z →
      squareSep z ∈ β.reduced.diagonalExceptions := by
  let L := β.reduced
  have hs : ContDiffAt ℝ 2 (pair L) 0 := (L.smooth_time.prodMk L.smooth_height).of_le (by simp)
  filter_upwards [signed_derivatives β, (signed_pair β).eventuallyEq_nhds,
    square_tends.eventually (singular_reduced L),
    square_tends.eventually (hs.eventually (by simp))] with z hd he hj hs h
  by_cases hz : z.2 = 0
  · refine Or.inl ⟨by simp [squareSep, hz], ?_⟩
    obtain ⟨_, v, hv, ht, hj⟩ := h
    obtain ⟨e, f⟩ := hd hz v
    rw [e] at ht
    rw [f] at hj
    by_contra! hn
    exact hv (Prod.ext ((mul_eq_zero.mp ht).resolve_right hn.1)
      ((mul_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left hn.2)).resolve_left two_ne_zero))
  · exact Or.inr ⟨sq_pos_of_ne_zero hz, hj (singular_change
      (smooth_squareSep.contDiffAt.of_le (by simp)) (square_inj hz) hs he h)⟩

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem signed_isolated (h : Typical β.reduced) :
    ∀ᶠ z in 𝓝 0, Singular (flag B β.signed) z → z = 0 := by
  have hi : ∀ᶠ z in 𝓝 0, z ∈ β.reduced.diagonalExceptions → z = 0 :=
    h.elim (fun ho => (β.reduced.eventually_notMem_diagonalExceptions_of_regular
      ho.1 ho.2).mono fun _ h x => (h x).elim) fun he =>
      he.elim β.reduced.eventually_diagonalExceptions_eq_origin_of_fold
        β.reduced.eventually_diagonalExceptions_eq_origin_of_horizontal
  filter_upwards [signed_exception β, square_tends.eventually hi] with z he hz h
  simpa [squareSep, Prod.ext_iff] using hz (he h)

end Chart

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "c" => chartAt V (M := M)

open FlagFamily ProjectionRank BranchJet

variable {B : FlagFamily M} {s : ℝ} {p : M}
local notation "east" => ((1, 0) : V)

open FlagConfiguration FlagNormals Confluence EventEquations

/-! ## Height separation on the inward side of a horizontal branch -/

section

namespace Chart

variable {L : Set (ℝ × (Fin k → M))}

open BranchJet.Change

variable {H f : V → V} {z : V}

theorem horizontal_fibre {L : ReducedBranchFlag} {u : V → ℝ}
    (h₀ : u 0 = 0) (hu : ContDiffAt ℝ ∞ u 0)
    (ht : ∀ᶠ z in 𝓝 0, L.time (u z, z.2) = L.time 0 + z.1) :
    ∀ᶠ z in 𝓝 0, L.jacobian (u z, z.2) = 0 →
      deriv (fun x => L.height (u (z.1, x), x)) z.2 = 0 := by
  let f (z : V) := (u z, z.2)
  have hf : ContDiffAt ℝ ∞ f 0 := hu.prodMk contDiffAt_snd
  have he : f 0 = 0 := Prod.ext h₀ rfl
  have hF : ContDiffAt ℝ 2 (pair L) (f 0) := by
    rw [he]
    exact (L.smooth_time.prodMk L.smooth_height).of_le (by simp)
  have hj := jac_change (H := pair L ∘ f) (hf.of_le (by simp)) hF EventuallyEq.rfl
  have hh : ContDiffAt ℝ ∞ (L.height ∘ f) 0 :=
    (show ContDiffAt ℝ ∞ L.height (f 0) by rw [he]; exact L.smooth_height).comp _ hf
  have ha : ContDiffAt ℝ ∞ (L.time ∘ f) 0 :=
    (show ContDiffAt ℝ ∞ L.time (f 0) by rw [he]; exact L.smooth_time).comp _ hf
  have htime : L.time ∘ f =ᶠ[𝓝 0] fun z => L.time 0 + z.1 := ht
  have hn : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [he] using hf.continuousAt.tendsto
  filter_upwards [hn.eventually (jac_det L), hj, jac_pair ha hh,
    htime.fderiv (𝕜 := ℝ), fibre_eq hh] with z he hj hp hd hv hz
  have h : jac (pair L ∘ f) z = 0 := hj.trans (by
    rw [Pi.mul_apply, Function.comp_apply,
      show jac (pair L) (f z) = 0 from he.2.trans hz, zero_mul])
  have e := hp.symm.trans h
  rw [hd, (hasFDerivAt_fst.const_add _).fderiv] at e
  exact hv.trans (by simpa using e)

theorem based_gap {L : ReducedBranchFlag} (h : L.IsHorizontal) :
    ∃ U ∈ 𝓝 (0 : V), InjOn (pair L) {z ∈ U | z.2 = 0 ∨ L.jacobian z = 0} := by
  obtain ⟨u, a, h₀, hu, ha, _, ht, hi, hj, hgap⟩ := h.exists_time_height_gap
  let t (z : V) := L.time z - L.time 0
  let f (z : V) := (t z, z.2)
  have ht₀ : Tendsto t (𝓝 0) (𝓝 0) := by
    simpa only [sub_self] using (L.smooth_time.continuousAt.sub_const (L.time 0))
  have hf : Tendsto f (𝓝 0) (𝓝 0) := ht₀.prodMk_nhds continuousAt_snd
  have hg : Tendsto (fun z => (f z, z.1)) (𝓝 0) (𝓝 0) := hf.prodMk_nhds continuousAt_fst
  have hU : ∀ᶠ z in 𝓝 0, z.1 = u (f z) ∧
      (L.jacobian z = 0 → z.2 = a (t z)) ∧
      (L.height (u (t z, 0), 0) = L.height (u (t z, a (t z)), a (t z)) → t z = 0) := by
    filter_upwards [hg.eventually hi, hf.eventually hj,
      hf.eventually (horizontal_fibre (L := L) h₀ hu ht), ht₀.eventually hgap]
        with z hz he hv hw
    have hu : z.1 = u (f z) := hz (by simp [f, t])
    refine ⟨hu, fun h => he.mp (hv ?_), hw⟩
    rw [← hu]
    exact h
  refine ⟨_, hU, ?_⟩
  rintro x ⟨⟨hx, hjx, hg⟩, ex⟩ y ⟨⟨hy, hjy, _⟩, ey⟩ e
  have et : t x = t y := congrArg (fun z : V => z.1 - L.time 0) e
  have eh : L.height x = L.height y := by have h := congrArg Prod.snd e; exact h
  have h₁ : L.height (u (t x, x.2), x.2) = L.height (u (t x, y.2), y.2) := by
    conv_rhs => rw [et]
    change L.height (u (f x), x.2) = L.height (u (f y), y.2)
    rwa [← hx, ← hy]
  have h₂ : x.2 = y.2 := by
    have px := ex.imp_right hjx
    have py := ey.imp_right hjy
    rw [← et] at py
    rcases px with hx | hx <;> rcases py with hy | hy
    · exact hx.trans hy.symm
    · rw [hx, hy] at h₁ ⊢
      rw [hg h₁, ha]
    · rw [hx, hy] at h₁ ⊢
      rw [hg h₁.symm, ha]
    · exact hx.trans hy.symm
  exact Prod.ext (hx.trans ((congrArg u (show f x = f y from Prod.ext et h₂)).trans hy.symm)) h₂

end Chart

end

/-! ## Uniqueness of a critical pair up to the signed involution -/

section

namespace Chart

open BranchJet.Change

variable {z : V} {β : FlagBranchChart B s p}

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem signed_square (h : Typical β.reduced) :
    ∃ U ∈ 𝓝 (0 : V), ∀ z ∈ U, ∀ w ∈ U, jac (flag B β.signed) z = 0 →
      jac (flag B β.signed) w = 0 → flag B β.signed z = flag B β.signed w →
      squareSep z = squareSep w := by
  by_cases hr : β.reduced.jacobian 0 ≠ 0
  · obtain ⟨U, hU, hi⟩ := β.exists_equal_squared_coordinates hr
    refine ⟨U, hU, fun z hz w hw _ _ he => ?_⟩
    have ha := congrArg Prod.fst he
    have hb := congrArg Prod.snd he
    exact hi z hz w hw ha hb
  have hh := (h.resolve_left (fun h => hr h.2)).resolve_left fun h => hr h.2.2
  obtain ⟨U, hU, hi⟩ := based_gap hh
  have he : ∀ᶠ z in 𝓝 0, jac (flag B β.signed) z = 0 →
      squareSep z ∈ {w ∈ U | w.2 = 0 ∨ β.reduced.jacobian w = 0} ∧
        flag B β.signed z = pair β.reduced (squareSep z) := by
    filter_upwards [signed_pair β, signed_jac β, square_tends.eventually_mem hU]
      with z hp hj hu hz
    refine ⟨⟨hu, ?_⟩, hp⟩
    rcases mul_eq_zero.mp (hj.symm.trans hz) with h | h
    · exact Or.inl (by simp [squareSep, (mul_eq_zero.mp h).resolve_left two_ne_zero])
    · exact Or.inr h
  exact ⟨_, he, fun _ ha _ hb hz hw e => hi (ha hz).1 (hb hw).1
    ((ha hz).2.symm.trans (e.trans (hb hw).2))⟩

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem signed_unique (h : Typical β.reduced) :
    ∃ U ∈ 𝓝 (0 : V), ∀ z ∈ U, ∀ w ∈ U, jac (flag B β.signed) z = 0 →
      jac (flag B β.signed) w = 0 → flag B β.signed z = flag B β.signed w →
      (β.signed.chart z).val.2 0 = (β.signed.chart w).val.2 0 ∨
      (β.signed.chart z).val.2 0 = (β.signed.chart w).val.2 1 := by
  obtain ⟨U, hU, hi⟩ := signed_square h
  refine ⟨_, (eventually_mem_set.mpr hU).and β.interchange, ?_⟩
  rintro z ⟨hz, hs⟩ w ⟨hw, _⟩ ha hb he
  have h := hi z hz w hw ha hb he
  have h₁ := congrArg Prod.fst h
  have h₂ : z.2 ^ 2 = w.2 ^ 2 := by have a := congrArg Prod.snd h; exact a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₂ with h₂ | h₂
  · rw [show z = w from Prod.ext h₁ h₂]
    exact Or.inl rfl
  · rw [show w = (z.1, -z.2) from Prod.ext h₁.symm (by simp [h₂])]
    exact Or.inr (hs 1 0 one_ne_zero).symm

end Chart

end

/-! ## An ordered pair is determined by one of its sources -/

section

namespace Chart

variable {L R : Set (ℝ × (Fin k → M))}

open BranchJet.Change

variable {F f : V → V} {z : V} {β : FlagBranchChart B s p}

theorem first_source (h : fderiv ℝ β.reduced.time 0 east ≠ 0) :
    ∃ U ∈ 𝓝 (0 : V), ∀ z ∈ U, ∀ w ∈ U, β.signed.time z = β.signed.time w →
      (β.signed.chart z).val.2 0 = (β.signed.chart w).val.2 0 → z = w := by
  let F (z : V) := coords (fun _ : Fin 2 => p) (β.signed.chart z).val
  let R := ℝ × (Fin 2 → V)
  let f : R →L[ℝ] ℝ := fst ℝ ℝ _
  let g (i : Fin 2) : R →L[ℝ] V := (proj i).comp (snd ℝ ℝ _)
  let a := f.prod (g 0)
  have hf : ContDiffAt ℝ ∞ F 0 := β.signed.smooth
  have hd := hf.differentiableAt (by simp)
  have he : (g 0) ∘ F ∘ turn =ᶠ[𝓝 0] (g 1) ∘ F :=
    β.interchange.mono fun z e => congrArg (c p) (e 0 1 zero_ne_one)
  have eq (v : V) : g 0 (fderiv ℝ F 0 (turn v)) = g 1 (fderiv ℝ F 0 v) := by
    have h₁ : DifferentiableAt ℝ F (turn 0) := (map_zero turn).symm ▸ hd
    have h₂ := he.fderiv_eq (𝕜 := ℝ)
    rw [(g 0).fderiv_comp_left (h₁.comp 0 turn.differentiableAt),
      (g 1).fderiv_comp_left hd, fderiv_comp _ h₁ turn.differentiableAt, map_zero,
      turn.fderiv] at h₂
    exact DFunLike.congr_fun h₂ v
  have hi : Injective (fderiv ℝ (a ∘ F) 0) := by
    rw [a.fderiv_comp_left hd, injective_iff_map_eq_zero]
    intro v hv
    have ht : fderiv ℝ β.signed.time 0 v = 0 :=
      (DFunLike.congr_fun hd.hasFDerivAt.fst.fderiv v).trans (congrArg Prod.fst hv)
    have ht' := (flag_time ((smooth_flag B β.signed).differentiableAt (by simp)) v).trans ht
    rw [((signed_derivatives β).self_of_nhds rfl v).1, squareSep_zero] at ht'
    have hn := (mul_eq_zero.mp ht').resolve_right h
    have et : turn v = -v := Prod.ext (by change v.1 = -v.1; rw [hn, neg_zero]) rfl
    have h₀ : g 0 (fderiv ℝ F 0 v) = 0 := congrArg Prod.snd hv
    have h₁ := (eq v).symm
    rw [et, map_neg, map_neg, h₀, neg_zero] at h₁
    have hin : Injective (fderiv ℝ F 0) := β.signed.immersion
    apply hin
    rw [map_zero]
    have he := congrArg Prod.fst hv
    refine Prod.ext he (funext fun i => ?_)
    fin_cases i
    · exact h₀
    · exact h₁
  obtain ⟨U, hU, hU'⟩ := near_inj (a.contDiff.contDiffAt.comp _ hf) hi
  exact ⟨U, hU, fun _ hz _ hw ht he => hU' hz hw (Prod.ext ht (congrArg (c p) he))⟩

end Chart

end

end ExoticS4.Movie.EventLimits
