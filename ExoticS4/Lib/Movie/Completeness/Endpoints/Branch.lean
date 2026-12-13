module

public import ExoticS4.Lib.Movie.Completeness.Endpoints.Resolution
public import ExoticS4.Lib.Movie.Completeness.Planar.LocalModel

/-! # Height and depth coordinates at an interior branch (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
local notation "Ambient" => FlagAmbientSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {B : FlagFamily M} {s : ℝ} {p y : M} {b : Bool} {r : ℝ}
local notation "c" => chartAt V (M := M)

open SpatialJets FlagFamily BranchJet FlagConfiguration ProjectionRank
open scoped unitInterval

/-! ## The two physical coordinates at a regular-height branch -/

section

/-- Coordinates consisting of the movie height and the omitted depth (F l.587–601). -/
def verticalPlane : Ambient →L[ℝ] V :=
  (ht.comp (fst ℝ Q ℝ)).prod (snd ℝ Q ℝ)

theorem vertical_inverse (hb : B.IsBranch s p) (hh : ¬B.IsHeightCritical s p) :
    Nonempty (Inverse (verticalPlane ∘ B.sheetAt s p) (c p p) (verticalPlane (B.embed s p))) := by
  have hf := B.smooth_sheetAt s p
  apply Inverse.exists_of_injective (by simp [sheetAt_center])
    (verticalPlane.contDiff.contDiffAt.comp _ hf)
  rw [fderiv_comp _ verticalPlane.differentiableAt (hf.differentiableAt (by simp)),
    ContinuousLinearMap.fderiv]
  have he : (fst ℝ Q ℝ).comp (B.tangentMap s p) = B.projectedTangent s p :=
    ContinuousLinearMap.ext fun v => (B.projectedTangent_apply s p v).symm
  apply injective_branchSourceCoordinates (B.tangentMap s p) ht
  · unfold FlagFamily.tangentMap sheetAt
    rw [fderiv_comp_chartAt_symm]
    exact B.immersion s p
  · rw [he]
    exact fun hi => hb (injective_mvfderiv_iff.mp hi)
  · rw [he]
    exact mt (critical_iff B s p).mpr hh

end

/-! ## Using movie height to measure signed separation -/

section

theorem smooth_quotient {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) :
    ContDiffAt ℝ ∞ (dslope f 0) 0 := by
  rw [contDiffAt_infty]
  intro k
  obtain ⟨g, hg, _, he⟩ := ContDiffAt.exists_contDiff_eventuallyEq_of_finiteDimensional
    (k + 1) (contDiffAt_infty.mp h _)
  have hd : ContDiff ℝ k (hadamardFactor g 0) :=
    ContDiff.contDiff_hadamardFactor_of_succ k g (by simpa using hg) 0
  refine (hd.contDiffAt.clm_apply (contDiffAt_const («c» := (1 : ℝ)))).congr_of_eventuallyEq ?_
  filter_upwards [he] with u hu
  by_cases hz : u = 0
  · subst u
    rw [dslope_same, hadamardFactor_self, fderiv_apply_one_eq_deriv, he.deriv_eq]
  have hh := ContDiff.sub_eq_hadamardFactor_apply g
    (hg.of_le (by simp)) 0 u
  rw [hu, he.eq_of_nhds, sub_zero] at hh
  rw [dslope_of_ne _ hz, slope_def_field, sub_zero, hh, div_eq_iff hz, mul_comm, ← smul_eq_mul,
    ← map_smul, smul_eq_mul, mul_one]

theorem inverse_of_deriv {f : ℝ → ℝ} {x y : ℝ} (he : f x = y) (hf : ContDiffAt ℝ ∞ f x)
    (hi : deriv f x ≠ 0) : Nonempty (Inverse f x y) := by
  apply Inverse.exists_of_injective he hf
  rw [(hf.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.fderiv]
  intro u v h
  exact mul_right_cancel₀ hi h

/-- The new separation is odd. Its square is the change of physical height
divided by the derivative of the reduced height (F l.587–601). -/
theorem signed_square {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (hi : deriv f 0 ≠ 0) :
    ∃ g : ℝ → ℝ, Nonempty (Inverse g 0 0) ∧ (∀ v, g (-v) = -g v) ∧
      ∀ᶠ v in 𝓝 0, f (v ^ 2) = f 0 + deriv f 0 * g v ^ 2 := by
  let r (v : ℝ) := dslope f 0 (v ^ 2) / deriv f 0
  have h₀ : r 0 = 1 := by simp [r, dslope_same, div_self hi]
  have h₁ : ContDiffAt ℝ ∞ r 0 :=
    ((show ContDiffAt ℝ ∞ (dslope f 0) ((0 : ℝ) ^ 2) by
        simpa using smooth_quotient hf).comp 0 (f := fun v => v ^ 2) (by fun_prop)).div_const _
  have h₂ := h₁.sqrt (by simp [h₀])
  let g (v : ℝ) := v * √(r v)
  have hg : deriv g 0 = 1 := by
    have hd := (hasDerivAt_id' (0 : ℝ)).mul (h₂.differentiableAt (by simp)).hasDerivAt
    exact hd.deriv.trans (by simp [h₀])
  refine ⟨g, inverse_of_deriv (by simp [g]) (contDiffAt_id.mul h₂) (by simp [hg]),
    fun v => by simp [g, r], ?_⟩
  filter_upwards [h₁.continuousAt.eventually (lt_mem_nhds (show 0 < r 0 by simp [h₀]))]
    with v hv
  have hh := sub_smul_dslope f 0 (v ^ 2)
  rw [sub_zero, smul_eq_mul] at hh
  unfold g
  rw [mul_pow, Real.sq_sqrt (le_of_lt hv)]
  unfold r
  rw [← mul_assoc, mul_comm (deriv f 0), mul_assoc, mul_div_cancel₀ _ hi, hh, add_sub_cancel]

end

end ExoticS4.Movie.BranchEnd

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {B : FlagFamily M} {s : ℝ} {j p : M}
local notation "Actual" => (ℝ × (Fin 2 → M))
local notation "c" => chartAt V (M := M)

open SpatialJets FlagFamily BranchJet FlagConfiguration ProjectionRank CriticalProjection
open scoped unitInterval

variable {m : SmoothDiagramMovie M}

/-! ## The spatial velocity of the signed double curve -/

section

/-- One ordering of the double curve. The reverse parameter gives the
other sheet, and every nearby pair is obtained (F l.587–601). -/
structure DoubleArc (B : FlagFamily M) (s : ℝ) (p : M) where
  /-- The lift of the first point. -/
  point : ℝ → M
  /-- The height as a function of squared separation. -/
  level : ℝ → ℝ
  center : point 0 = p
  tends : Tendsto point (𝓝 0) (𝓝 p)
  smooth : ContDiffAt ℝ ∞ (chartAt V p ∘ point) 0
  moving : deriv (chartAt V p ∘ point) 0 ≠ 0
  regular : ContDiffAt ℝ ∞ level 0
  speed : deriv level 0 ≠ 0
  height : ∀ᶠ v in 𝓝 0, B.height s (point v) = level (v ^ 2)
  pair : ∀ᶠ v in 𝓝 0, B.projection s (point v) = B.projection s (point (-v))
  covers : ∀ U ∈ 𝓝 (0 : ℝ), ∀ᶠ x : M × M in 𝓝 (p, p),
    B.projection s x.1 = B.projection s x.2 → x.1 ≠ x.2 →
      ∃ v ∈ U, point v = x.1 ∧ point (-v) = x.2

namespace DoubleArc

variable {hd : BranchJet.diagonal s p ∈ closure (B.multiple 2)}
  (d : FlagStratumChart (closure (B.multiple 2)) ⟨BranchJet.diagonal s p, hd⟩ V)
  (ht : ∀ᶠ z in 𝓝 0, d.time z = s + z.1)
  (hr : ∀ᶠ z in 𝓝 0, ∀ i j : Fin 2, i ≠ j →
    (d.chart (z.1, -z.2)).val.2 i = (d.chart z).val.2 j)

theorem axis : Tendsto (fun v : ℝ => ((0, v) : V)) (𝓝 0) (𝓝 0) :=
  (continuous_const.prodMk continuous_id).tendsto' _ _ rfl

/-- The first sheet in the parameter of the signed chart (F l.587–601). -/
def lift (v : ℝ) : M := (d.chart (0, v)).val.2 0

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem lifted : ContDiffAt ℝ ∞ (c p ∘ lift d) 0 := by
  have hs : ContDiffAt ℝ ∞ (fun z => (d.time z, fun i => c p ((d.chart z).val.2 i))) 0 :=
    d.smooth
  exact (contDiffAt_pi.mp hs.snd 0).comp 0 (f := fun v : ℝ => ((0, v) : V))
    (by fun_prop)

include ht hr

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem velocity : deriv (c p ∘ lift d) 0 ≠ 0 := by
  intro h
  let F := fun z => (d.time z, fun i => c p ((d.chart z).val.2 i))
  have hs : ContDiffAt ℝ ∞ F 0 := d.smooth
  have hi : Injective (fderiv ℝ F 0) := d.immersion
  have hv : HasDerivAt (c p ∘ lift d) 0 0 := h ▸
    ((lifted d).differentiableAt (by simp)).hasDerivAt
  have hw : HasDerivAt (fun v : ℝ => c p ((d.chart (0, v)).val.2 1)) 0 0 := by
    have he : HasDerivAt (fun v : ℝ => c p (lift d (-v))) 0 0 := by
      have hj : HasDerivAt (c p ∘ lift d) 0 (- (0 : ℝ)) := by simpa using hv
      have hm := hj.scomp (h := fun v : ℝ => -v) 0 (hasDerivAt_id' (0 : ℝ)).neg
      exact (by simpa [Function.comp_def] using hm)
    apply he.congr_of_eventuallyEq
    filter_upwards [axis.eventually hr] with v hx
    exact congrArg (c p) (hx 0 1 (by decide)).symm
  have ha : HasDerivAt (fun v : ℝ => F (0, v)) 0 0 := by
    have h₀ : HasDerivAt (fun v : ℝ => d.time (0, v)) 0 0 := by
      apply (hasDerivAt_const _ s).congr_of_eventuallyEq
      exact (axis.eventually ht).mono fun _ hx => hx.trans (add_zero _)
    apply h₀.prodMk
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hv
    · exact hw
  have he := ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun v : ℝ => ((0, v) : V)) 0
    ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))).unique ha
  exact one_ne_zero (congrArg Prod.snd (hi (he.trans (map_zero _).symm)))

end DoubleArc

end

/-! ## Both orderings on the signed double curve -/

section

namespace DoubleArc

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem of_signed (h : Signed B s p) : Nonempty (DoubleArc B s p) := by
  obtain ⟨β, hβ⟩ := h
  obtain ⟨u⟩ := β.exists_timeInverse hβ.1
  obtain ⟨d, ht, hh, _, hr⟩ := u.exists_signed
  have h₀ : lift d 0 = p := by
    unfold lift
    rw [show ((0, 0) : V) = 0 from rfl, d.centered]
  let f := fun v : ℝ => (β.reduced.height ∘ u.level) (0, v)
  have hs : ContDiffAt ℝ ∞ (β.reduced.height ∘ u.level) 0 := by
    apply ContDiffAt.comp _ _ u.level_smooth
    rw [show u.level 0 = 0 from u.zero]
    exact β.reduced.smooth_height
  refine ⟨⟨lift d, f, h₀, ?_, lifted d, velocity d ht hr,
    hs.comp 0 (f := fun v : ℝ => ((0, v) : V)) (by fun_prop), ?_, ?_, ?_, ?_⟩⟩
  · have hv := (d.chart.continuousAt d.zero_mem).tendsto.comp axis
    have hu : Tendsto (lift d) (𝓝 0) (𝓝 (lift d 0)) :=
      (continuous_apply 0).continuousAt.tendsto.comp
        (continuousAt_snd.tendsto.comp (continuousAt_subtypeVal.tendsto.comp hv))
    rwa [h₀] at hu
  · have he := ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun v : ℝ => ((0, v) : V)) 0
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))).deriv
    exact he.symm ▸ u.level_regular hβ.2
  · filter_upwards [axis.eventually hh, axis.eventually ht] with v hh ht
    unfold FlagStratumChart.height at hh
    rw [ht, add_zero] at hh
    exact hh
  · filter_upwards [axis.eventually ht, axis.eventually hr] with v ht hr
    have hp := B.projection_eq_of_mem_closure_multiple (d.chart (0, v)).property
    rw [show (d.chart (0, v)).val.1 = s from ht.trans (add_zero _), ← hr 0 1 (by decide)] at hp
    exact hp
  · intro U hU
    let K := {x : M × M | B.projection s x.1 = B.projection s x.2 ∧ x.1 ≠ x.2}
    let F (x : M × M) : Actual := (s, ![x.1, x.2])
    have hF : Continuous F := by
      refine continuous_const.prodMk (continuous_pi ?_)
      intro i
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    have hc : F (p, p) = BranchJet.diagonal s p := by
      exact Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
    have hm : ∀ᶠ x in 𝓝[K] (p, p), F x ∈ closure (B.multiple 2) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      obtain ⟨he, hn⟩ := hx
      apply subset_closure
      constructor
      · intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact (hn hij).elim
        · exact (hn hij.symm).elim
        · rfl
      · intro i j
        fin_cases i <;> fin_cases j
        · rfl
        · exact he
        · exact he.symm
        · rfl
    obtain ⟨z, hz, he⟩ := EventLimits.Chart.parametrize d
      ((hF.tendsto' _ _ hc).mono_left nhdsWithin_le_nhds) hm
    simp only [← and_imp]
    apply (eventually_nhdsWithin_iff (s := K)).mp
    filter_upwards [he, hz.eventually ht, hz.eventually hr,
      hz.snd_nhds.eventually (show ∀ᶠ v in 𝓝 (0 : ℝ), v ∈ U from hU)] with x he ht hr hU
    have e : d.time (z x) = s := congrArg Prod.fst he.2
    have h₁ := add_left_cancel (ht.symm.trans (e.trans (add_zero s).symm))
    refine ⟨(z x).2, hU, ?_, ?_⟩
    · unfold lift
      rw [← h₁, Prod.mk.eta, he.2]
      rfl
    · unfold lift
      rw [← h₁, hr 0 1 (by decide), he.2]
      rfl

end DoubleArc

end

/-! ## Depth separates the two lifts to first order -/

section

namespace DoubleArc

variable (a : DoubleArc B s p)

/-- The depth of the first lift of the signed double curve (F l.587–601). -/
def depth (v : ℝ) : ℝ := (B.embed s (a.point v)).2

theorem depth_regular (hb : B.IsBranch s p) (hh : ¬B.IsHeightCritical s p) :
    Nonempty (Inverse a.depth 0 (B.embed s p).2) := by
  obtain ⟨d⟩ := vertical_inverse hb hh
  let u := c p ∘ a.point
  have hu : u 0 = c p p := by simp [u, a.center]
  have hv : ContDiffAt ℝ ∞ (verticalPlane ∘ B.sheetAt s p) (u 0) := hu.symm ▸ d.smooth
  have hg : ContDiffAt ℝ ∞ (fun v => (B.height s (a.point v), a.depth v)) 0 := by
    apply (hv.comp 0 a.smooth).congr_of_eventuallyEq
    filter_upwards [a.tends.eventually ((c p).eventually_left_inverse (mem_chart_source V p))]
      with v hx
    simp only [Function.comp_apply, sheetAt, u, hx]
    rfl
  apply inverse_of_deriv (f := a.depth) (by simp [depth, a.center]) hg.snd
  intro hz
  have hy : HasDerivAt (fun v => B.height s (a.point v)) 0 0 := by
    have h := (a.regular.differentiableAt (by simp)).hasDerivAt
    have h' : HasDerivAt (fun v : ℝ => v ^ 2) 0 0 := by
      simpa [Pi.pow_def] using (hasDerivAt_id' (0 : ℝ)).pow 2
    have hx : HasDerivAt (fun v : ℝ => a.level (v ^ 2)) 0 0 := by
      have ht : HasDerivAt a.level (deriv a.level 0) ((0 : ℝ) ^ 2) := by simpa using h
      simpa [Function.comp_def] using ht.comp (h := fun v : ℝ => v ^ 2) 0 h'
    exact hx.congr_of_eventuallyEq a.height
  have hd : HasDerivAt a.depth 0 0 := by
    have hv := (show DifferentiableAt ℝ a.depth 0 from hg.snd.differentiableAt
      (by simp)).hasDerivAt
    rwa [hz] at hv
  have he : HasDerivAt ((verticalPlane ∘ B.sheetAt s p) ∘ u) 0 0 := by
    apply (hy.prodMk hd).congr_of_eventuallyEq
    filter_upwards [a.tends.eventually ((c p).eventually_left_inverse (mem_chart_source V p))]
      with v hx
    simp only [Function.comp_apply, sheetAt, u, hx]
    rfl
  have hl := ((hv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := u) 0
    (a.smooth.differentiableAt (by simp)).hasDerivAt).unique he
  rw [hu] at hl
  exact a.moving (d.bijective_near.self_of_nhds.2.1 (hl.trans (map_zero _).symm))

end DoubleArc

end

/-! ## Signed separation in physical height and depth -/

section

/-- The two sheets meet at signed parameters `v, -v` over physical
height `h₀ + rate * v²` (F l.587–601). -/
structure Arc (m : SmoothDiagramMovie M) (p : M) where
  /-- The signed lift. -/
  point : ℝ → M
  /-- The nonzero coefficient of the height change. -/
  rate : ℝ
  nonzero : rate ≠ 0
  tends : Tendsto point (𝓝 0) (𝓝 p)
  /-- The signed coordinate as a function of depth. -/
  inverse : Inverse (m.surface.depth ∘ point) 0 (m.surface.depth p)
  height : ∀ᶠ v in 𝓝 0, m.surface.height (point v) = m.surface.height p + rate * v ^ 2
  pair : ∀ᶠ v in 𝓝 0, m.surface.projection (point v) = m.surface.projection (point (-v))
  covers : ∀ U ∈ 𝓝 (0 : ℝ), ∀ᶠ x : M × M in 𝓝 (p, p),
    m.surface.projection x.1 = m.surface.projection x.2 → x.1 ≠ x.2 →
      ∃ v ∈ U, point v = x.1 ∧ point (-v) = x.2

theorem exists_arc (hp : p ∈ m.surface.band) (hb : m.surface.stationary.IsBranch 0 p) :
    Nonempty (Arc m p) := by
  have hs := of_stationary m hp hb 0
  obtain ⟨_, hh, _⟩ := (m.generic.single p hp (.inl hb)).resolve_left fun h => h.2.1 hb
  obtain ⟨a⟩ := DoubleArc.of_signed hs
  obtain ⟨d⟩ := a.depth_regular hb hh
  obtain ⟨g, ⟨u⟩, ho, he⟩ := signed_square a.regular a.speed
  have hf : m.surface.height p = a.level 0 := by
    have h := a.height.self_of_nhds
    rw [a.center, zero_pow (by decide)] at h
    exact h
  refine ⟨⟨a.point ∘ u.back, deriv a.level 0, a.speed,
    a.tends.comp u.tends_back,
    u.symm.thenMap d, ?_, ?_, ?_⟩⟩
  · filter_upwards [u.tends_back.eventually a.height, u.tends_back.eventually he, u.right]
      with v h₁ h₂ h₃
    rw [hf]
    exact h₁.trans (h₂.trans (by rw [h₃]))
  · have hn := (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).comp u.tends_back
    filter_upwards [u.tends_back.eventually a.pair, hn.eventually u.left, u.right] with v hx hy hz
    change u.back (g (-u.back v)) = -u.back v at hy
    rw [ho, hz] at hy
    simp only [Function.comp_apply, hy]
    exact hx
  · intro U hU
    have h₁ := u.tends.eventually (show ∀ᶠ v in 𝓝 (0 : ℝ), v ∈ U from hU)
    have h₂ := (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually u.left
    filter_upwards [a.covers _ (h₁.and (u.left.and h₂))] with x hx
    intro he hn
    obtain ⟨v, ⟨hv, hy, hz⟩, h₃, h₄⟩ := hx he hn
    exact ⟨g v, hv, (congrArg a.point hy).trans h₃,
      (congrArg a.point ((congrArg u.back (ho v).symm).trans hz)).trans h₄⟩

end

end ExoticS4.Movie.BranchEnd

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {t : ℝ}
  {p : M}
local notation "c" => chartAt V (M := M)

open SpatialJets FlagFamily BranchJet FlagConfiguration ProjectionRank
open scoped unitInterval

variable {m : SmoothDiagramMovie M}

/-! ## The height and depth graph at an ordinary branch -/

section

/-- Height and depth coordinates centered at one branch, normalized by
the actual signed double curve of the movie (F l.587–601). -/
structure Graph (m : SmoothDiagramMovie M) (p : M) where
  /-- The signed double curve. -/
  arc : Arc m p
  /-- Recovery of source coordinates from height and depth. -/
  vert : Inverse (verticalPlane ∘ m.surface.stationary.sheetAt 0 p)
    (chartAt V p p) (verticalPlane (m.surface.embed p))

theorem exists_graph (hp : p ∈ m.surface.band) (hb : m.surface.stationary.IsBranch 0 p) :
    Nonempty (Graph m p) := by
  obtain ⟨_, hh, _⟩ := (m.generic.single p hp (.inl hb)).resolve_left fun h => h.2.1 hb
  exact (exists_arc hp hb).elim fun a => (vertical_inverse hb hh).elim fun d => ⟨⟨a, d⟩⟩

namespace Graph

variable (d : Graph m p) {z : V}

/-- Movie height in the normalized time coordinate (F l.587–601). -/
def level (t : ℝ) : ℝ := m.surface.height p + d.arc.rate * t

theorem speed (t : ℝ) : HasDerivAt d.level d.arc.rate t := by
  have h := ((hasDerivAt_id' t).const_mul d.arc.rate).const_add (m.surface.height p)
  rw [mul_one] at h
  exact h

theorem level_inj : Injective d.level :=
  fun _ _ h => mul_left_cancel₀ d.arc.nonzero (add_left_cancel h)

/-- The vertical plane parametrized by normalized height and signed depth (F l.587–601). -/
def layout : V → V := Prod.map d.level (m.surface.depth ∘ d.arc.point)

/-- The change between the physical and the normalized coordinates (F l.587–601). -/
def coords : Inverse d.layout 0 (verticalPlane (m.surface.embed p)) :=
  let a : Inverse d.level 0 (m.surface.height p) :=
    ⟨fun t => (t - m.surface.height p) / d.arc.rate, by simp [level],
      by unfold level; fun_prop, by fun_prop,
      Eventually.of_forall fun _ => by simp [level, d.arc.nonzero],
      Eventually.of_forall fun _ => by
        simp [level, mul_div_cancel₀ _ d.arc.nonzero]⟩
  a.paired d.arc.inverse

/-- Standard chart coordinates as a function of height and signed depth (F l.587–601). -/
def chart : V → V := d.vert.back ∘ d.layout

/-- The normalized height and depth as a function of chart coordinates (F l.587–601). -/
def coord : Inverse d.chart 0 (c p p) := d.coords.thenMap d.vert.symm

/-- Parametrization of the original movie near its branch (F l.587–601). -/
def lift : V → M := (c p).symm ∘ d.chart

theorem origin : d.lift 0 = p :=
  (congrArg (c p).symm d.coord.center).trans ((c p).left_inv (mem_chart_source V p))

theorem tends : Tendsto d.lift (𝓝 0) (𝓝 p) := by
  have h := ((c p).continuousAt_symm (mem_chart_target V p)).tendsto.comp d.coord.tends
  rwa [(c p).left_inv (mem_chart_source V p)] at h

/-- The source parametrization in the vertical plane (F l.587–601). -/
def source (x : M) : V := d.coords.back (verticalPlane (m.surface.embed x))

theorem near : Tendsto d.source (𝓝 p) (𝓝 0) :=
  d.coords.tends_back.comp (verticalPlane.continuous.comp m.surface.smooth.continuous).continuousAt

theorem right : ∀ᶠ z in 𝓝 0, verticalPlane (m.surface.embed (d.lift z)) = d.layout z :=
  d.coords.tends.eventually d.vert.right

theorem source_lift : ∀ᶠ z in 𝓝 0, d.source (d.lift z) = z := by
  filter_upwards [d.right, d.coords.left] with z hx hy
  rw [source, hx, hy]

theorem left : ∀ᶠ x in 𝓝 p, d.lift (d.source x) = x := by
  have ht := (verticalPlane.continuous.comp m.surface.smooth.continuous).continuousAt (x := p)
  filter_upwards [ht.eventually d.coords.right,
    ((c p).continuousAt (mem_chart_source V p)).eventually d.vert.left,
    (c p).eventually_left_inverse (mem_chart_source V p)] with x hv hw hu
  change d.vert.back (verticalPlane (m.surface.embed ((c p).symm (c p x)))) = c p x at hw
  rw [hu] at hw
  change (c p).symm (d.vert.back (d.layout (d.source x))) = x
  simp only [Function.comp_apply] at hv
  rw [source, hv, hw, hu]

end Graph

end

/-! ## The exact local double locus in normalized coordinates -/

section

namespace Graph

variable (d : Graph m p)

theorem on_arc :
    ∀ᶠ v in 𝓝 0, d.source (d.arc.point v) = parabola v ∧
      d.lift (parabola v) = d.arc.point v := by
  filter_upwards [d.arc.height, tends_parabola.eventually d.coords.left,
    d.arc.tends.eventually d.left] with v h₁ h₂ h₃
  have he : verticalPlane (m.surface.embed (d.arc.point v)) = d.layout (parabola v) :=
    Prod.ext h₁ rfl
  have hh : d.source (d.arc.point v) = parabola v := (congrArg d.coords.back he).trans h₂
  exact ⟨hh, (congrArg d.lift hh.symm).trans h₃⟩

theorem double_arc :
    ∀ᶠ v in 𝓝 0, m.surface.projection (d.lift (parabola v)) =
      m.surface.projection (d.lift (parabola (-v))) := by
  filter_upwards [d.on_arc, (continuous_neg.tendsto' _ _ neg_zero).eventually d.on_arc,
    d.arc.pair] with v hv hw hp
  rw [hv.2, hw.2, hp]

theorem related :
    ∀ᶠ q : V × V in 𝓝 0, m.surface.projection (d.lift q.1) =
      m.surface.projection (d.lift q.2) ↔ Related q.1 q.2 := by
  have h₁ := d.on_arc.and ((continuous_neg.tendsto' _ _ neg_zero).eventually d.on_arc)
  have ht : Tendsto (fun q : V × V => (d.lift q.1, d.lift q.2)) (𝓝 0) (𝓝 (p, p)) :=
    (d.tends.comp continuousAt_fst.tendsto).prodMk_nhds (d.tends.comp continuousAt_snd.tendsto)
  filter_upwards [ht.eventually (d.arc.covers _ h₁),
    continuousAt_fst.eventually d.source_lift, continuousAt_snd.eventually d.source_lift,
    continuousAt_fst.snd.eventually d.double_arc] with q hc ha hb hd
  constructor
  · intro h
    by_cases he : d.lift q.1 = d.lift q.2
    · exact .inl (ha.symm.trans ((congrArg d.source he).trans hb))
    obtain ⟨v, ⟨hv, hw⟩, hy, hz⟩ := hc h he
    exact .inr ⟨v, ha.symm.trans ((congrArg d.source hy.symm).trans hv.1),
      hb.symm.trans ((congrArg d.source hz.symm).trans hw.1)⟩
  · rintro (h | ⟨v, hv, hw⟩)
    · rw [h]
    · change m.surface.projection (d.lift (parabola q.1.2)) =
        m.surface.projection (d.lift (parabola (-q.1.2))) at hd
      rw [hv] at hd
      rw [hv, hw]
      exact hd

end Graph

end

end ExoticS4.Movie.BranchEnd
