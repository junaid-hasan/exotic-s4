module

public import ExoticS4.Lib.Movie.Completeness.Endpoints.Branch

/-! # The Whitney condition in normalized coordinates (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {B : FlagFamily M} {s t : ℝ} {j p y : M} {b : Bool}
local notation "c" => chartAt V (M := M)
local notation "north" => ((0, 1) : V)

open SpatialJets FlagFamily BranchJet FlagConfiguration CriticalProjection
open scoped unitInterval

variable {m : SmoothDiagramMovie M}

/-! ## Tangents in the coordinates of the double curve -/

section

namespace Graph

variable (d : Graph m p) {z : V}

/-- Regularity of the change of source at a nearby point (F l.587–601). -/
structure Valid (d : Graph m p) (z : V) : Prop where
  target : d.chart z ∈ (chartAt V p).target
  smooth : ContDiffAt ℝ 1 d.chart z
  bij : Bijective (fderiv ℝ d.chart z)
  height : m.surface.height ∘ d.lift =ᶠ[𝓝 z] d.level ∘ Prod.fst

theorem valid : ∀ᶠ z in 𝓝 0, d.Valid z := by
  have he : m.surface.height ∘ d.lift =ᶠ[𝓝 0] d.level ∘ Prod.fst :=
    d.right.mono fun _ hx => congrArg Prod.fst hx
  filter_upwards [d.coord.tends.eventually ((c p).open_target.eventually_mem
      (mem_chart_target V p)), d.coord.bijective_near, he.eventuallyEq_nhds] with z hz h h'
  exact ⟨hz, h.1, h.2, h'⟩

/-- The projection of another family using this same source chart (F l.587–601). -/
def image (B : FlagFamily M) (s : ℝ) : V → Q := B.projection s ∘ d.lift

/-- The actual planar position expressed in the two new coordinates (F l.587–601). -/
def planar (B : FlagFamily M) (s : ℝ) : V → V := plane ∘ d.image B s

variable {d}

namespace Valid

variable (h : d.Valid z)

include h

theorem derivImage (B : FlagFamily M) (s : ℝ) :
    HasFDerivAt (d.image B s)
      ((slope B p (s, d.chart z)).comp (fderiv ℝ d.chart z)) z :=
  ((smooth_projection B p s h.target).differentiableAt (by simp)).hasFDerivAt.comp z
    (h.smooth.differentiableAt (by simp)).hasFDerivAt

theorem differentiable (B : FlagFamily M) (s : ℝ) :
    DifferentiableAt ℝ (d.image B s) z := (h.derivImage B s).differentiableAt

theorem via (B : FlagFamily M) (s : ℝ) :
    ∃ e : V →L[ℝ] V, Bijective e ∧
      ∀ v, B.projectedTangent s (d.lift z) v = fderiv ℝ (d.image B s) z (e v) := by
  obtain ⟨L, hL⟩ := (isInvertible_iff_injective_of_finrank_eq rfl).mpr h.bij.1
  have hs : d.lift z ∈ (c p).source := (c p).map_target h.target
  have he : c p (d.lift z) = d.chart z := (c p).right_inv h.target
  refine ⟨(L.symm : V →L[ℝ] V).comp (transitionD (d.lift z) p),
    L.symm.bijective.comp (change_bijective hs), fun v => ?_⟩
  rw [first_change B s hs, he, (h.derivImage B s).fderiv, ← hL,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact (congrArg (slope B p (s, d.chart z)) (L.apply_symm_apply _)).symm

theorem height_deriv (he : B.height s = m.surface.height) (v : V) :
    ht (fderiv ℝ (d.image B s) z v) = d.arc.rate * v.1 := by
  have heq : ht ∘ d.image B s =ᶠ[𝓝 z] d.level ∘ Prod.fst :=
    show B.height s ∘ d.lift =ᶠ[𝓝 z] d.level ∘ Prod.fst from he.symm ▸ h.height
  have ha := heq.fderiv_eq (𝕜 := ℝ)
  rw [ht.fderiv_comp_left (h.differentiable B s),
    ((d.speed z.1).hasFDerivAt.comp z hasFDerivAt_fst).fderiv] at ha
  exact (DFunLike.congr_fun ha v).trans (mul_comm v.1 d.arc.rate)

theorem plane_deriv (B : FlagFamily M) (s : ℝ) (v : V) :
    plane (fderiv ℝ (d.image B s) z v) = fderiv ℝ (d.planar B s) z v :=
  DFunLike.congr_fun (plane.fderiv_comp_left (h.differentiable B s)).symm v

end Valid

end Graph

end

/-! ## The rank tests in normalized source coordinates -/

section

namespace Graph

variable {d : Graph m p} {z : V}

namespace Valid

theorem branch_iff (h : d.Valid z) (he : B.height s = m.surface.height) :
    B.IsBranch s (d.lift z) ↔ fderiv ℝ (d.planar B s) z north = 0 := by
  obtain ⟨e, hy, hv⟩ := h.via B s
  constructor
  · intro hb
    have hi : ¬Injective (B.projectedTangent s (d.lift z)) :=
      fun i => hb (injective_mvfderiv_iff.mp i)
    rw [injective_iff_map_eq_zero] at hi
    push Not at hi
    obtain ⟨v, hz, hn⟩ := hi
    rw [hv] at hz
    have hf := (h.height_deriv he (e v)).symm
    rw [hz, map_zero] at hf
    have h₁ := (mul_eq_zero.mp hf).resolve_left d.arc.nonzero
    have he' : e v = (e v).2 • north := Prod.ext (h₁.trans (mul_zero _).symm) (mul_one _).symm
    have h₂ : (e v).2 ≠ 0 := fun h₂ => hn (hy.1 ((Prod.ext h₁ h₂).trans (map_zero _).symm))
    have hw := (h.plane_deriv B s (e v)).symm
    rw [hz, map_zero, he', map_smul] at hw
    exact (smul_eq_zero.mp hw).resolve_left h₂
  · intro hv'
    by_contra hn
    obtain ⟨v, he'⟩ := hy.2 north
    have hz : B.projectedTangent s (d.lift z) v = 0 := by
      rw [hv, he']
      exact eq_of_plane_height ((h.plane_deriv B s north).trans (hv'.trans (map_zero _).symm))
        ((h.height_deriv he north).trans ((mul_zero _).trans (map_zero _).symm))
    have hv₀ := projectedTangent_injective hn (hz.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd (he'.symm.trans ((congrArg e hv₀).trans (map_zero e))))

theorem rank_iff {w : V} (h : d.Valid z) (k : d.Valid w) (B : FlagFamily M) (s : ℝ)
    {x : Fin 2 → M} (h₀ : x 0 = d.lift z) (h₁ : x 1 = d.lift w) :
    B.IsRegularMultipleAtTime s x ↔
      ∀ q : Q, ∃ u v, fderiv ℝ (d.image B s) w v - fderiv ℝ (d.image B s) z u = q := by
  obtain ⟨e, he, hu⟩ := h.via B s
  obtain ⟨f, hf, hv⟩ := k.via B s
  have hr (a : Fin 2 → V) (i : Fin 1) :
      B.fixedD s x a i =
        fderiv ℝ (d.image B s) w (f (a 1)) - fderiv ℝ (d.image B s) z (e (a 0)) := by
    rw [B.fixedD_apply, show i.succ = 1 by fin_cases i; rfl, h₀, h₁, hu, hv]
  change Surjective (B.fixedD s x) ↔ _
  constructor
  · intro hi q
    obtain ⟨a, ha⟩ := hi (fun _ => q)
    exact ⟨_, _, (hr a 0).symm.trans (congrFun ha 0)⟩
  · intro hi y
    obtain ⟨u, v, hv⟩ := hi (y 0)
    obtain ⟨a, ha⟩ := he.2 u
    obtain ⟨b, hb⟩ := hf.2 v
    refine ⟨![a, b], funext fun i => ?_⟩
    rw [hr]
    exact (show fderiv ℝ (d.image B s) w (f b) - fderiv ℝ (d.image B s) z (e a) = y i by
      rw [hb, ha, hv, Subsingleton.elim i 0])

end Valid

end Graph

end

/-! ## The two planes over a punctured double curve -/

section

namespace Graph

variable (d : Graph m p) {z : V}

/-- The difference of the projections and the height of the first
source have full rank at this ordered pair (F l.587–601). -/
def Full (d : Graph m p) (z w : V) : Prop :=
  let D := fderiv ℝ (d.image m.surface.stationary 0)
  ∀ q : Q, ∀ t : ℝ, ∃ u v, D w v - D z u = q ∧ ht (D z u) = t

theorem valid_band (hp : m.surface.height p ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ z in 𝓝 0, d.Valid z ∧ d.lift z ∈ m.surface.band ∧ d.source (d.lift z) = z := by
  have hs : Continuous m.surface.height := m.surface.smooth.continuous.fst.snd.snd
  filter_upwards [d.valid, d.tends.eventually (hs.continuousAt.eventually
    (isOpen_Ioo.eventually_mem hp)), d.source_lift] with z hz hh he
  exact ⟨hz, Ioo_subset_Icc_self hh, he⟩

theorem full (hp : m.surface.height p ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ v in 𝓝 0, v ≠ 0 → d.Full (parabola v) (parabola (-v)) := by
  let B := m.surface.stationary
  let D := fderiv ℝ (d.image B 0)
  have hv := tends_parabola.eventually (d.valid_band hp)
  have he : d.image B 0 ∘ parabola =ᶠ[𝓝 0] (d.image B 0 ∘ parabola) ∘ Neg.neg := d.double_arc
  filter_upwards [hv, (continuous_neg.tendsto' _ _ neg_zero).eventually hv,
    he.eventuallyEq_nhds] with v ⟨hz, hz', h₀⟩ ⟨hw, hw', h₁⟩ he
  intro hn
  let z := parabola v
  let w := parabola (-v)
  have hne : d.lift z ≠ d.lift w := by
    intro hh
    have e : v = -v := congrArg Prod.snd (h₀.symm.trans ((congrArg d.source hh).trans h₁))
    exact hn (by linarith)
  have hq : (0, ![d.lift z, d.lift w]) ∈ B.multiple 2 := by
    refine ⟨?_, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · rfl
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact he.eq_of_nhds
    · exact he.eq_of_nhds.symm
    · rfl
  have hf := m.generic.regular_multiple_at_time 1 le_rfl (by decide) ⟨_, hq⟩ rfl
    (by
      intro i
      fin_cases i
      · exact hz'
      · exact hw')
  have ha (u : ℝ) : HasDerivAt parabola (2 * u, 1) u := by
    apply HasDerivAt.prodMk _ (hasDerivAt_id' u)
    simpa [Pi.pow_def] using (hasDerivAt_id' u).pow 2
  let a : V := (2 * v, 1)
  let b : V := -(2 * (-v), 1)
  have hb : HasDerivAt (parabola ∘ Neg.neg) b v := by
    simpa [b] using (ha (-v)).scomp (h := Neg.neg) v (hasDerivAt_id' v).neg
  have hvel : D z a = D w b := by
    have hz₁ := (hz.differentiable B 0).hasFDerivAt.comp_hasDerivAt v (ha v)
    have hw₁ := (hw.differentiable B 0).hasFDerivAt.comp_hasDerivAt
      (f := parabola ∘ Neg.neg) v hb
    exact hz₁.unique (hw₁.congr_of_eventuallyEq he)
  have h₁ : ht (D z a) ≠ 0 := by
    rw [show ht (D z a) = d.arc.rate * (2 * v) from hz.height_deriv
      (B := B) (s := 0) rfl a]
    exact mul_ne_zero d.arc.nonzero (mul_ne_zero two_ne_zero hn)
  intro q t
  obtain ⟨x, y, hxy⟩ := (hz.rank_iff hw B 0 rfl rfl).mp hf q
  let l := (t - ht (D z x)) / ht (D z a)
  refine ⟨x + l • a, y + l • b, ?_, ?_⟩
  · change D w _ - D z _ = _
    change D w y - D z x = q at hxy
    rw [map_add, map_add, map_smul, map_smul, hvel, add_sub_add_right_eq_sub, hxy]
  · change ht (D z _) = _
    rw [map_add, map_smul, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h₁, add_sub_cancel]

end Graph

end

end ExoticS4.Movie.BranchEnd

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {t : ℝ}
  {p : M} {b : Bool}
local notation "c" => chartAt V (M := M)

open SpatialJets FlagFamily BranchJet FlagConfiguration ProjectionRank
open scoped unitInterval

variable {m : SmoothDiagramMovie M}

/-! ## Smooth coordinates on the punctured double curve -/

section

namespace Graph

variable (d : Graph m p) {z : V}

/-- The difference and physical height from the two original
source charts (F l.587–601). -/
def values (m : SmoothDiagramMovie M) (p : M) (x : V × V) : Q × ℝ :=
  let P := m.surface.projection ∘ (c p).symm
  (P x.2 - P x.1, ht (P x.1))

variable {d} {w : V}

theorem Full.inverse (h : d.Full z w) (ha : d.Valid z) (hb : d.Valid w) :
    ∃ ρ : Q × ℝ → V × V, ContDiffAt ℝ ∞ ρ (values m p (d.chart z, d.chart w)) ∧
      ρ ∘ values m p =ᶠ[𝓝 (d.chart z, d.chart w)] id := by
  let a := (d.chart z, d.chart w)
  let P := m.surface.projection ∘ (c p).symm
  have h₁ : ContDiffAt ℝ ∞ P a.1 := smooth_projection m.surface.stationary p 0 ha.target
  have h₂ : ContDiffAt ℝ ∞ P a.2 := smooth_projection m.surface.stationary p 0 hb.target
  have hf := (h₁.differentiableAt (by simp)).hasFDerivAt.comp (f := Prod.fst) a hasFDerivAt_fst
  have hg := (h₂.differentiableAt (by simp)).hasFDerivAt.comp (f := Prod.snd) a hasFDerivAt_snd
  apply exists_smooth_local_leftInverse
  · exact ((h₂.comp a contDiffAt_snd).sub (h₁.comp a contDiffAt_fst)).prodMk
      (ht.contDiff.contDiffAt.comp a (h₁.comp a contDiffAt_fst))
  apply ((isInvertible_iff_injective_of_finrank_eq
    (by simp [Module.finrank_prod, FlagSourcePlane, FlagProjectionSpace])).mp
    ((isInvertible_iff_surjective_of_finrank_eq
      (by simp [Module.finrank_prod, FlagSourcePlane, FlagProjectionSpace])).mpr ?_))
  rintro ⟨q, t⟩
  obtain ⟨u, v, hu, hv⟩ := h q t
  rw [(ha.derivImage m.surface.stationary 0).fderiv,
    (hb.derivImage m.surface.stationary 0).fderiv] at hu
  rw [(ha.derivImage m.surface.stationary 0).fderiv] at hv
  refine ⟨(fderiv ℝ d.chart z u, fderiv ℝ d.chart w v), ?_⟩
  have hj := ((hg.sub hf).prodMk (ht.hasFDerivAt.comp a hf)).fderiv
  change fderiv ℝ (values m p) a _ = _
  change fderiv ℝ (values m p) a = _ at hj
  rw [hj]
  exact Prod.ext hu hv

end Graph

end

/-! ## Smoothness on a whole neighborhood of the branch -/

section

namespace Graph

variable (d : Graph m p) {z : V}

theorem sheet_smooth (x : V) (h : x ∈ (c p).target) :
    ContDiffAt ℝ ∞ (m.surface.stationary.sheetAt 0 p) x :=
  ((contDiffOn_family_chart m.surface.stationary.smooth p).contDiffAt
    ((isOpen_univ.prod (c p).open_target).mem_nhds
      (show ((0 : ℝ), x) ∈ univ ×ˢ (c p).target from ⟨trivial, h⟩))).comp
    x (contDiffAt_const.prodMk contDiffAt_id)

theorem depth_smooth (hp : m.surface.height p ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (m.surface.depth ∘ d.arc.point) v := by
  let a (v : ℝ) := (d.chart (parabola v), d.chart (parabola (-v)))
  let b (v : ℝ) : Q × ℝ := (0, d.level (v ^ 2))
  let P := m.surface.stationary.sheetAt 0 p
  have he : (values m p) ∘ a =ᶠ[𝓝 0] b := by
    filter_upwards [d.double_arc, tends_parabola.eventually d.right] with v h₁ h₂
    exact Prod.ext (sub_eq_zero.mpr h₁.symm) (congrArg Prod.fst h₂)
  have hd : (m.surface.depth ∘ d.arc.point) =ᶠ[𝓝 0] fun v => (P (a v).1).2 := by
    filter_upwards [tends_parabola.eventually d.right] with v h
    exact (congrArg Prod.snd h).symm
  have hv := tends_parabola.eventually d.valid
  filter_upwards [d.full hp, hv, (continuous_neg.tendsto' _ _ neg_zero).eventually hv,
    he.eventuallyEq_nhds, hd.eventuallyEq_nhds] with v hf hz hw he hd
  by_cases hn : v = 0
  · exact hn.symm ▸ d.arc.inverse.smooth
  obtain ⟨ρ, hρ, hg⟩ := (hf hn).inverse hz hw
  have h₁ : Continuous parabola := by unfold parabola; fun_prop
  have h₂ : ContinuousAt a v := (hz.smooth.continuousAt.comp h₁.continuousAt).prodMk
    ((hw.smooth.continuousAt.comp h₁.continuousAt).comp (f := Neg.neg) continuousAt_neg)
  have h₃ : ContDiffAt ℝ ∞ b v := by unfold b level; fun_prop
  have h₄ : ContDiffAt ℝ ∞ ρ (b v) := by rw [← he.eq_of_nhds]; exact hρ
  have h₅ : ContDiffAt ℝ ∞ a v :=
    (h₄.comp v h₃).congr_of_eventuallyEq ((h₂.eventually hg).and he |>.mono fun _ h =>
      h.1.symm.trans (congrArg ρ h.2))
  have h₆ : ContDiffAt ℝ ∞ P (a v).1 := sheet_smooth (m := m) _ hz.target
  have h₇ : ContDiffAt ℝ ∞ (fun u => (P (a u).1).2) v :=
    (h₆.comp (g := P) v h₅.fst).snd
  exact h₇.congr_of_eventuallyEq hd

theorem layout_smooth (hp : m.surface.height p ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ d.layout z := by
  filter_upwards [continuousAt_snd.eventually (d.depth_smooth hp)] with z hz
  exact ContDiffAt.prodMk (f := fun z : V => d.level z.1) (by unfold level; fun_prop)
    (hz.comp z contDiffAt_snd)

theorem chart_smooth (hp : m.surface.height p ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ d.chart z := by
  have h := d.vert.smooth_back (by
    filter_upwards [(c p).open_target.eventually_mem (mem_chart_target V p)] with x hx
    exact verticalPlane.contDiff.contDiffAt.comp x (sheet_smooth x hx))
  filter_upwards [d.layout_smooth hp, d.coords.tends.eventually h] with x hx hy
  exact hy.comp x hx

end Graph

end

end ExoticS4.Movie.BranchEnd

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {B : FlagFamily M} {s : ℝ} {p y : M} {b : Bool}
local notation "c" => chartAt V (M := M)
local notation "north" => ((0, 1) : V)

open SpatialJets FlagFamily BranchJet FlagConfiguration ProjectionRank CriticalProjection
open scoped unitInterval

variable {m : SmoothDiagramMovie M}

/-! ## Transverse crossings of the planar curves -/

section

namespace Graph

variable {d : Graph m p} {z w : V}

theorem Full.crossing (h : d.Full z w) (hz : d.Valid z) (hw : d.Valid w) :
    Crossing (d.planar m.surface.stationary 0) z w := by
  let B := m.surface.stationary
  let D := fderiv ℝ (d.image B 0)
  intro y
  obtain ⟨u, v, h₁, h₂⟩ := h (y.1, y.2, 0) 0
  have hu : u.1 = 0 :=
    (mul_eq_zero.mp ((hz.height_deriv (B := B) (s := 0) rfl u).symm.trans h₂)).resolve_left
      d.arc.nonzero
  have he : ht (D w v) - ht (D z u) = 0 :=
    (map_sub ht _ _).symm.trans (congrArg ht h₁)
  have hv : v.1 = 0 :=
    (mul_eq_zero.mp ((hw.height_deriv (B := B) (s := 0) rfl v).symm.trans
      ((sub_eq_zero.mp he).trans h₂))).resolve_left d.arc.nonzero
  have hp : plane (D w v) - plane (D z u) = y :=
    (map_sub plane _ _).symm.trans (congrArg plane h₁)
  refine ⟨u.2, v.2, ?_⟩
  change _ • fderiv ℝ (d.planar B 0) _ _ - _ • fderiv ℝ (d.planar B 0) _ _ = _
  rw [← hz.plane_deriv, ← hw.plane_deriv, ← map_smul, ← map_smul, ← map_smul, ← map_smul]
  have hu' : u.2 • north = u := Prod.ext ((mul_zero _).trans hu.symm) (mul_one _)
  have hv' : v.2 • north = v := Prod.ext ((mul_zero _).trans hv.symm) (mul_one _)
  rw [hu', hv']
  exact hp

theorem Valid.rank_of_crossing (hz : d.Valid z) (hw : d.Valid w)
    (he : B.height s = m.surface.height) (h : Crossing (d.planar B s) z w)
    {x : Fin 2 → M} (h₀ : x 0 = d.lift z) (h₁ : x 1 = d.lift w) :
    B.IsRegularMultipleAtTime s x := by
  apply (hz.rank_iff hw B s h₀ h₁).mpr
  intro q
  let v : V := (ht q / d.arc.rate, 0)
  let y := plane q - fderiv ℝ (d.planar B s) w v
  obtain ⟨a, b, hab⟩ := h y
  refine ⟨a • north, v + b • north, eq_of_plane_height ?_ ?_⟩
  · rw [map_sub, hw.plane_deriv, hz.plane_deriv, map_add, map_smul, map_smul, add_sub_assoc, hab]
    exact add_sub_cancel _ _
  · rw [map_sub, hw.height_deriv he, hz.height_deriv he]
    simp [v, mul_div_cancel₀ _ d.arc.nonzero]

end Graph

end

/-! ## Local data of the planar kink -/

section

namespace Graph

variable (d : Graph m p) {z : V}

theorem isolated (hp : m.surface.height p ∈ Ioo (0 : ℝ) 1)
    (hb : m.surface.stationary.IsBranch 0 p) :
    ∀ᶠ z in 𝓝 0, m.surface.stationary.IsBranch 0 (d.lift z) ↔ z = 0 := by
  have hs := of_stationary m (Ioo_subset_Icc_self hp) hb 0
  filter_upwards [d.tends.eventually hs.isolated, d.valid_band hp] with z hx hz
  constructor
  · intro h
    obtain ⟨β, _⟩ := of_stationary m hz.2.1 h 0
    exact hz.2.2.symm.trans ((congrArg d.source (hx β.on_diagonal)).trans d.coords.at_center)
  · rintro rfl
    rwa [d.origin]

theorem same_iff (B : FlagFamily M) (s : ℝ) (he : B.height s = m.surface.height)
    {w : V} (hz : d.Valid z) (hw : d.Valid w) :
    d.planar B s z = d.planar B s w ∧ z.1 = w.1 ↔ d.image B s z = d.image B s w := by
  have hh {u : V} (h : d.Valid u) : ht (d.image B s u) = d.level u.1 := by
    change B.height s (d.lift u) = _
    rw [he]
    exact h.height.eq_of_nhds
  exact ⟨fun h => eq_of_plane_height h.1 ((hh hz).trans ((congrArg d.level h.2).trans
    (hh hw).symm)), fun h => ⟨congrArg plane h, d.level_inj ((hh hz).symm.trans
      ((congrArg ht h).trans (hh hw)))⟩⟩

theorem kink (hp : m.surface.height p ∈ Ioo (0 : ℝ) 1)
    (hb : m.surface.stationary.IsBranch 0 p) :
    ∃ U ∈ 𝓝 0, Kink (d.planar m.surface.stationary 0) U := by
  have h := d.chart_smooth hp
  have ht : Tendsto (Prod.snd : V → ℝ) (𝓝 0) (𝓝 0) := continuousAt_snd
  have hq : ∀ᶠ z in 𝓝 (0 : V), d.Valid z ∧ ContDiffAt ℝ ∞ d.chart z ∧
      (m.surface.stationary.IsBranch 0 (d.lift z) ↔ z = 0) ∧
      (z.2 ≠ 0 → d.Full (parabola z.2) (parabola (-z.2))) :=
    d.valid.and (h.and ((d.isolated hp hb).and (ht.eventually (d.full hp))))
  obtain ⟨S₁, h₁, S₂, h₂, he⟩ := mem_nhds_prod_iff.mp (show _ ∈ 𝓝 ((0, 0) : V × V) from d.related)
  let U := {z | d.Valid z ∧ ContDiffAt ℝ ∞ d.chart z ∧
      (m.surface.stationary.IsBranch 0 (d.lift z) ↔ z = 0) ∧
      (z.2 ≠ 0 → d.Full (parabola z.2) (parabola (-z.2)))} ∩ (S₁ ∩ S₂)
  refine ⟨U, inter_mem hq (inter_mem h₁ h₂), ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact plane.contDiff.contDiffAt.comp z
      ((smooth_projection m.surface.stationary p 0 hz.1.1.target).comp z hz.1.2.1)
  · intro z hz
    exact (hz.1.1.branch_iff (B := m.surface.stationary) (s := 0) rfl).symm.trans hz.1.2.2.1
  · intro z hz w hw
    rw [d.same_iff _ _ rfl hz.1.1 hw.1.1]
    exact he (show (z, w) ∈ S₁ ×ˢ S₂ from ⟨hz.2.1, hw.2.2⟩)
  · rintro z hz w hw hn (he | ⟨v, rfl, rfl⟩)
    · exact (hn he).elim
    exact (hz.1.2.2.2 (show v ≠ 0 from fun h => hn (by simp [h]))).crossing hz.1.1 hw.1.1

end Graph

end

/-! ## The Whitney test in normalized height and depth -/

section

namespace Graph

variable (d : Graph m p)

theorem smooth_image (B : FlagFamily M) (s : ℝ) : ContDiffAt ℝ 2 (d.image B s) 0 :=
  (ContDiffAt.comp (f := d.chart) (g := B.projection s ∘ (c p).symm) 0
    (by rw [d.coord.center]; exact smooth_projection B p s (mem_chart_target V p))
    d.coord.smooth).of_le (by simp)

theorem flat_height (he : B.height s = m.surface.height) (v w : V) :
    ht (fderiv ℝ (fderiv ℝ (d.image B s)) 0 w v) = 0 := by
  let G := fun z => ht (fderiv ℝ (d.image B s) z v)
  have eq : G =ᶠ[𝓝 0] Function.const V (d.arc.rate * v.1) :=
    d.valid.mono fun _ hz => hz.height_deriv he v
  have h := ((d.smooth_image B s).hasFDerivAt_fderiv (by simp)).clm_apply
    (hasFDerivAt_const v 0)
  have hf := (ht.hasFDerivAt.comp 0 h).fderiv
  change fderiv ℝ G 0 = _ at hf
  rw [eq.fderiv_eq, fderiv_const] at hf
  simpa using (DFunLike.congr_fun hf.symm w)

theorem raw (he : B.height s = m.surface.height) (hr : Strong (d.planar B s))
    (v : V) (hv : v ≠ 0) (hz : fderiv ℝ (d.image B s) 0 v = 0) (w u : V)
    (hu : fderiv ℝ (fderiv ℝ (d.image B s)) 0 w v + fderiv ℝ (d.image B s) 0 u = 0) :
    w = 0 := by
  have h₁ : v.1 = 0 := (mul_eq_zero.mp ((d.valid.self_of_nhds.height_deriv he v).symm.trans
    ((congrArg ht hz).trans (map_zero _)))).resolve_left d.arc.nonzero
  have hn : v.2 ≠ 0 := fun h => hv (Prod.ext h₁ h)
  have h₂ := congrArg ht hu
  rw [map_add, d.flat_height he, zero_add, d.valid.self_of_nhds.height_deriv he, map_zero] at h₂
  have hh := (mul_eq_zero.mp h₂).resolve_left d.arc.nonzero
  rw [vertical_of_fst_eq_zero h₁, map_smul] at hz
  rw [vertical_of_fst_eq_zero h₁, vertical_of_fst_eq_zero hh, map_smul, map_smul,
    (smul_eq_zero.mp hz).resolve_left hn, smul_zero, add_zero] at hu
  apply hr
  unfold planar Function.comp
  rw [plane.fderiv_fderiv_comp_apply (d.smooth_image _ _),
    (smul_eq_zero.mp hu).resolve_left hn, map_zero]

theorem whitney (he : B.height s = m.surface.height) (hr : Strong (d.planar B s)) :
    Whitney B s p := by
  let L := fderiv ℝ d.chart 0
  let D := fderiv ℝ (d.image B s) 0
  have hi : Bijective L := d.valid.self_of_nhds.bij
  have hl (v : V) : D v = B.projectedTangent s p (L v) := by
    unfold D
    rw [(d.valid.self_of_nhds.derivImage B s).fderiv,
      ContinuousLinearMap.comp_apply, d.coord.center, slope_center]
  intro v hv hz w u hu
  obtain ⟨v, rfl⟩ := hi.2 v
  obtain ⟨w, rfl⟩ := hi.2 w
  have hs : ContDiffAt ℝ 2 (B.projection s ∘ (c p).symm) (d.chart 0) := by
    rw [d.coord.center]
    exact (smooth_projection B p s (mem_chart_target V p)).of_le (by simp)
  have h₂ := TauCeti.fderiv_fderiv_comp_apply hs (d.coord.smooth.of_le (by simp)) w v
  rw [d.coord.center, fderiv_comp_chartAt_symm] at h₂
  let z := fderiv ℝ (fderiv ℝ d.chart) 0 w v
  have hx : fderiv ℝ (fderiv ℝ (d.image B s)) 0 w v =
      second B s p (L w) (L v) + B.projectedTangent s p z := h₂
  obtain ⟨x, hx'⟩ := hi.2 (u - z)
  have hw : w = 0 := by
    apply d.raw he hr v (fun h => hv (by rw [h, map_zero])) ((hl v).trans hz) w x
    rw [hx, hl x, hx', map_sub, add_assoc, add_sub_cancel]
    exact hu
  rw [hw, map_zero]

end Graph

end

end ExoticS4.Movie.BranchEnd
