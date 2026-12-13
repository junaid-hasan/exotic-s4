module

public import ExoticS4.Lib.Movie.Completeness.Branches.Rank
public import ExoticS4.Lib.Movie.FlagImplicitBranch
public import ExoticS4.Lib.Movie.FlagBranchReduction
public import TauCeti.Analysis.Calculus.ImplicitFunction.Basic

/-! # Signed separation on the double locus (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchJet

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace

open SpatialJets

local notation "DMap" => (V →L[ℝ] Q)

open CriticalProjection CerfTest FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "T" => (S × ℝ)

/-! ## The signed secant equation in an arbitrary source chart -/

section

local notation "Blow" => (T × ℝ)

/-- First source at a prescribed half-difference from the midpoint (F l.587–601). -/
def plus (z : S) (d : V) : S := (z.1, z.2 + d)
/-- Second source at a prescribed half-difference from the midpoint (F l.587–601). -/
def minus (z : S) (d : V) : S := (z.1, z.2 - d)

/-- A linear map factoring the difference of the projections at fixed time (F l.587–601). -/
def secant (f : S → Q) (z : S) (d : V) : DMap :=
  (hadamardFactor f (minus z d) (plus z d)).comp (inr ℝ ℝ V)

/-- Half-difference from a projective direction and a signed scalar (F l.587–601). -/
def offset (b : Bool) (a : Blow) : V := a.2 • dir b a.1.2

/-- The smooth divided difference in a fixed projective chart (F l.587–601). -/
def divided (f : S → Q) (b : Bool) (a : Blow) : Q :=
  secant f a.1.1 (offset b a) (dir b a.1.2)

variable {f : S → Q}

theorem smooth_secant (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (uncurry (secant f)) := by
  have h : ContDiff ℝ ∞ (fun q : S × V => (minus q.1 q.2, plus q.1 q.2)) := by
    unfold minus plus
    fun_prop
  exact ((ContDiff.contDiff_hadamardFactor_uncurry f hf).comp h).clm_comp contDiff_const

theorem smooth_offset (b : Bool) : ContDiff ℝ ∞ (offset b) :=
  contDiff_snd.smul ((smooth_dir b).comp contDiff_fst.snd)

theorem smooth_divided (b : Bool) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (divided f b) :=
  ((smooth_secant hf).comp (contDiff_fst.fst.prodMk (smooth_offset b))).clm_apply
    ((smooth_dir b).comp contDiff_fst.snd)

theorem secant_zero (f : S → Q) (z : S) :
    secant f z 0 = (fderiv ℝ f z).comp (inr ℝ ℝ V) := by
  simp [secant, minus, plus, hadamardFactor_self]

theorem divided_zero (f : S → Q) (b : Bool) (x : T) :
    divided f b (x, 0) = fderiv ℝ f x.1 (0, dir b x.2) := by
  unfold divided
  rw [show offset b (x, 0) = 0 from zero_smul ℝ _, secant_zero]
  rfl

theorem difference (hf : ContDiff ℝ ∞ f) (z : S) (d : V) :
    f (plus z d) - f (minus z d) = (2 : ℝ) • secant f z d d := by
  have e : plus z d - minus z d = (2 : ℝ) • inr ℝ ℝ V d := by
    ext <;> simp [plus, minus, two_smul]
  rw [ContDiff.sub_eq_hadamardFactor_apply f (hf.of_le (by simp)), e, map_smul]
  rfl

theorem divided_even (hf : ContDiff ℝ ∞ f) (b : Bool) (x : T) (u : ℝ) :
    divided f b (x, -u) = divided f b (x, u) := by
  by_cases h : u = 0
  · simp [h]
  let d := offset b (x, u)
  have h₁ := difference hf x.1 d
  have h₂ := difference hf x.1 (-d)
  have em : minus x.1 (-d) = plus x.1 d := Prod.ext rfl (sub_neg_eq_add _ _)
  have ep : plus x.1 (-d) = minus x.1 d := Prod.ext rfl (sub_eq_add_neg _ _).symm
  rw [em, ep, ← neg_sub, h₁, map_neg, smul_neg, neg_inj, smul_right_inj (by norm_num :
    (2 : ℝ) ≠ 0)] at h₂
  have ed : offset b (x, -u) = -d := neg_smul _ _
  unfold divided
  rw [ed]
  change secant f x.1 (-d) (dir b x.2) = secant f x.1 d (dir b x.2)
  exact (smul_right_inj h).mp ((map_smul _ _ _).symm.trans
    (h₂.symm.trans (map_smul _ _ _)))

end

/-! ## Implicit graphs with one smooth neighbourhood -/

section

theorem complete_rows {L : T →L[ℝ] Q} (hr : Surjective L) :
    ∃ κ : T →L[ℝ] ℝ, (κ.prod L).IsInvertible := by
  have h : ¬Injective L := by
    intro h
    have d := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) h
    simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod] at d
  rw [injective_iff_map_eq_zero] at h
  push Not at h
  obtain ⟨w, hw, hn⟩ := h
  obtain ⟨κ, _, hκ⟩ := exists_dual_vector ℝ w (norm_ne_zero_iff.mpr hn)
  refine ⟨κ, (isInvertible_iff_injective_of_finrank_eq
    (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod])).mpr
      ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)⟩
  have h : v ∈ L.ker := congrArg Prod.snd hv
  rw [kernel_line hr
    (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod]) hn hw] at h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h
  have h₀ : κ (a • w) = 0 := congrArg Prod.fst hv
  rw [map_smul, hκ, smul_eq_mul] at h₀
  rw [(mul_eq_zero.mp h₀).resolve_right (norm_ne_zero_iff.mpr hn), zero_smul]

theorem smooth_graph {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {f : X × Y → Z} {x : X} {y : Y} (hf : ContDiff ℝ ∞ f) (hz : f (x, y) = 0)
    (hi : (fderiv ℝ (fun u => f (x, u)) y).IsInvertible) :
    ∃ g : X → Y, g x = y ∧ (∀ᶠ v in 𝓝 x, ContDiffAt ℝ ∞ g v) ∧
      ∀ᶠ z in 𝓝 (x, y), f z = 0 ↔ g z.1 = z.2 := by
  have ha := hf.contDiffAt (x := (x, y))
  have hv : ((fderiv ℝ f (x, y)).comp (inr ℝ X Y)).IsInvertible :=
    (fderiv_slice_right (ha.differentiableAt (by simp))) ▸ hi
  let g := ha.implicitFunction (by simp) hv
  obtain ⟨U, hU, hm, hs⟩ := hf.contDiffOn.exists_isOpen_contDiffOn_implicitFunction
    isOpen_univ (mem_univ (x, y)) (by simp) hv
  refine ⟨g, ha.implicitFunction_apply_self (by simp) hv, ?_, ?_⟩
  · exact (hU.eventually_mem hm).mono fun z hz => hs.contDiffAt (hU.mem_nhds hz)
  · exact hz ▸ ha.eventually_apply_eq_iff_implicitFunction (by simp) hv

end

/-! ## A smooth solution of the signed secant equation -/

section

local notation "Blow" => (T × ℝ)

/-- A smooth implicit solution of the divided difference equations (F l.587–601). -/
structure Resolution (f : S → Q) (b : Bool) (x : T) where
  /-- The linear parameter on the resolved boundary (F l.587–601). -/
  κ : T →L[ℝ] ℝ
  /-- Time, midpoint and slope on the implicit graph (F l.587–601). -/
  g : V → T
  center : g 0 = x
  smooth : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ g z
  solve : ∀ᶠ p : V × T in 𝓝 (0, x),
    (κ (p.2 - x) = p.1.1 ∧ divided f b (p.2, p.1.2) = 0) ↔ g p.1 = p.2

variable {f : S → Q} {b : Bool} {x : T}

theorem resolve_with (hf : ContDiff ℝ ∞ f) (hz : divided f b (x, 0) = 0)
    {κ : T →L[ℝ] ℝ} (hκ : (κ.prod (fderiv ℝ (fun z => divided f b (z, 0)) x)).IsInvertible) :
    ∃ d : Resolution f b x, d.κ = κ := by
  let F (p : V × T) := (κ (p.2 - x) - p.1.1, divided f b (p.2, p.1.2))
  have hs : ContDiff ℝ ∞ F :=
    ((κ.contDiff.comp (contDiff_snd.sub contDiff_const)).sub contDiff_fst.fst).prodMk
      ((smooth_divided b hf).comp (contDiff_snd.prodMk contDiff_fst.snd))
  have h₀ : F (0, x) = 0 := by simp [F, hz, Prod.mk_zero_zero]
  have h : HasFDerivAt (fun z => κ (z - x) - 0) κ x := by
    simp only [sub_zero]
    exact (κ.hasFDerivAt (x := x - x)).comp (f := fun z => z - x) x
        ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x)
  have hd : DifferentiableAt ℝ (fun z => divided f b (z, 0)) x :=
    ((smooth_divided b hf).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  have he := (h.prodMk hd.hasFDerivAt).fderiv
  have hi : (fderiv ℝ (fun z => F (0, z)) x).IsInvertible := he.symm ▸ hκ
  obtain ⟨g, hg, sm, solve⟩ := smooth_graph hs h₀ hi
  refine ⟨⟨κ, g, hg, sm, ?_⟩, rfl⟩
  filter_upwards [solve] with p hp
  simpa only [F, Prod.mk_eq_zero, sub_eq_zero] using hp

theorem resolve (hf : ContDiff ℝ ∞ f) (hz : divided f b (x, 0) = 0)
    (hr : Surjective (fderiv ℝ (fun z => divided f b (z, 0)) x)) :
    Nonempty (Resolution f b x) := by
  obtain ⟨κ, hκ⟩ := complete_rows hr
  obtain ⟨d, _⟩ := resolve_with hf hz hκ
  exact ⟨d⟩

namespace Resolution

variable (d : Resolution f b x)

/-- The graph together with its signed separation coordinate (F l.587–601). -/
def lift (z : V) : Blow := (d.g z, z.2)
/-- Boundary coordinate and signed separation of a resolved pair (F l.587–601). -/
def params (a : Blow) : V := (d.κ (a.1 - x), a.2)

@[simp] theorem lift_zero : d.lift 0 = (x, 0) := by simp [lift, d.center]
@[simp] theorem params_zero : d.params (x, 0) = 0 := by simp [params, Prod.mk_zero_zero]

theorem smooth_params : ContDiff ℝ ∞ d.params := by unfold params; fun_prop

theorem smooth_lift : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ d.lift z :=
  d.smooth.mono fun _ h => h.prodMk contDiffAt_snd

theorem level : ∀ᶠ z in 𝓝 0, d.params (d.lift z) = z ∧ divided f b (d.lift z) = 0 := by
  have hg : Tendsto d.g (𝓝 0) (𝓝 x) := by
    simpa only [d.center] using d.smooth.self_of_nhds.continuousAt.tendsto
  filter_upwards [(tendsto_id.prodMk_nhds hg).eventually d.solve] with z hz
  exact ⟨Prod.ext (hz.mpr rfl).1 rfl, (hz.mpr rfl).2⟩

theorem inverse : ∀ᶠ a in 𝓝 (x, 0), divided f b a = 0 → d.lift (d.params a) = a := by
  have hr : Tendsto d.params (𝓝 (x, 0)) (𝓝 0) := by
    simpa only [d.params_zero] using (d.smooth_params.continuous.continuousAt (x := (x, 0))).tendsto
  filter_upwards [(hr.prodMk_nhds continuousAt_fst).eventually d.solve] with a ha
  exact fun h => Prod.ext (ha.mp ⟨rfl, h⟩) rfl

theorem even (hf : ContDiff ℝ ∞ f) : ∀ᶠ z in 𝓝 0, d.g (z.1, -z.2) = d.g z := by
  have hg : Tendsto d.g (𝓝 0) (𝓝 x) := by
    simpa only [d.center] using d.smooth.self_of_nhds.continuousAt.tendsto
  have h : Tendsto (fun z : V => (z.1, -z.2)) (𝓝 0) (𝓝 0) := by
    simpa [Prod.mk_zero_zero] using
      ((continuous_fst.prodMk continuous_snd.neg).continuousAt (x := (0 : V))).tendsto
  filter_upwards [(h.prodMk_nhds hg).eventually d.solve, d.level] with z hz he
  exact hz.mp ⟨congrArg Prod.fst he.1, (divided_even hf _ _ _).trans he.2⟩

end Resolution

end

/-! ## Recovering the projective direction from an actual incident pair -/

section

local notation "Blow" => (T × ℝ)
local notation "Pair" => (S × V)

/-- The midpoint and half-difference determined by the resolved variables (F l.587–601). -/
def place (b : Bool) (a : Blow) : Pair := (a.1.1, offset b a)

/-- The slope solving one component of the kernel equation (F l.587–601). -/
def ratio (b : Bool) (n : Cov) (D : DMap) :=
  -n (D (basis b)) / n (D (basis (!b)))

/-- Reconstruction of slope and signed separation in a projective chart (F l.587–601). -/
def recover (f : S → Q) (b : Bool) (n : Cov) (p : Pair) : Blow :=
  ((p.1, ratio b n (secant f p.1 p.2)), axis b p.2)

/-- Equality of the projections of the two ordered sources (F l.587–601). -/
def incident (f : S → Q) (p : Pair) : Prop :=
  f (plus p.1 p.2) = f (minus p.1 p.2)

theorem smooth_place (b : Bool) : ContDiff ℝ ∞ (place b) :=
  contDiff_fst.fst.prodMk (smooth_offset b)

variable {f : S → Q} {n : Cov} {b : Bool}

theorem smooth_recover (hf : ContDiff ℝ ∞ f) {p : Pair}
    (hn : n (secant f p.1 p.2 (basis (!b))) ≠ 0) :
    ContDiffAt ℝ ∞ (recover f b n) p := by
  have hs (v : V) := n.contDiff.contDiffAt.comp p
    ((smooth_secant hf).contDiffAt.clm_apply (contDiffAt_const (c := v)))
  exact (contDiffAt_fst.prodMk ((hs _).neg.div (hs _) hn)).prodMk
    ((axis b).contDiff.comp contDiff_snd).contDiffAt

theorem recover_dir {D : DMap} (hn : n (D (basis (!b))) ≠ 0) {r : ℝ}
    (hr : D (dir b r) = 0) : ratio b n D = r := by
  apply (div_eq_iff hn).mpr
  have h := congrArg n hr
  rw [dir, map_add, map_smul, map_add, map_smul, smul_eq_mul, map_zero] at h
  exact (neg_eq_of_add_eq_zero_right h)

theorem recover_place {a : Blow}
    (hn : n (secant f a.1.1 (offset b a) (basis (!b))) ≠ 0)
    (hz : divided f b a = 0) : recover f b n (place b a) = a := by
  refine Prod.ext (Prod.ext rfl (recover_dir hn hz)) ?_
  change axis b (a.2 • dir b a.1.2) = a.2
  rw [map_smul, axis_dir, smul_eq_mul, mul_one]

theorem place_recover {p : Pair}
    (hn : n (secant f p.1 p.2 (basis (!b))) ≠ 0) (hf : ContDiff ℝ ∞ f)
    (hp : incident f p) (hd : p.2 ≠ 0) :
    place b (recover f b n p) = p ∧ divided f b (recover f b n p) = 0 := by
  let D := secant f p.1 p.2
  let r := ratio b n D
  have he : D p.2 = 0 :=
    (smul_eq_zero.mp ((difference hf p.1 p.2).symm.trans (sub_eq_zero.mpr hp))).resolve_left
      (by norm_num)
  have h₀ : n (D (dir b r)) = 0 := by
    rw [dir, map_add, map_smul, map_add, map_smul, smul_eq_mul]
    rw [show r = -n (D (basis b)) / n (D (basis (!b))) from rfl,
      div_mul_cancel₀ _ hn, add_neg_cancel]
  have e : p.2 = axis b p.2 • dir b r := by
    have h := expand b r p.2
    rw [h, map_add, map_smul, map_smul] at he
    have hz := congrArg n he
    rw [map_add, map_smul, map_smul, h₀, smul_zero, zero_add, map_zero] at hz
    rw [(smul_eq_zero.mp hz).resolve_right hn, zero_smul, add_zero] at h
    exact h
  have a : axis b p.2 ≠ 0 := fun h => hd (e.trans (by rw [h, zero_smul]))
  have el : D (dir b r) = 0 := by
    rw [e, map_smul] at he
    exact (smul_eq_zero.mp he).resolve_left a
  refine ⟨Prod.ext rfl e.symm, ?_⟩
  change secant f p.1 (axis b p.2 • dir b r) (dir b r) = 0
  rw [← e]
  exact el

end

/-! ## Secant coordinates on the unresolved double locus -/

section

local notation "Pair" => (S × V)
variable {f : S → Q} {b : Bool} {x : T} {n : Cov}

theorem admissible (hf : ContDiff ℝ ∞ f)
    (hn : n (secant f x.1 0 (basis (!b))) ≠ 0) :
    ∀ᶠ p : Pair in 𝓝 (x.1, 0), n (secant f p.1 p.2 (basis (!b))) ≠ 0 :=
  (n.continuous.comp ((smooth_secant hf).continuous.clm_apply
    continuous_const)).continuousAt.eventually_ne hn

namespace Resolution

variable (d : Resolution f b x)

/-- The pair of source coordinates corresponding to a point of the graph (F l.587–601). -/
def source : V → Pair := place b ∘ d.lift

/-- Parameters of a pair on the implicit graph (F l.587–601). -/
def param (n : Cov) : Pair → V := d.params ∘ recover f b n

@[simp] theorem source_zero : d.source 0 = (x.1, 0) := by
  simp [source, place, offset]

theorem smooth_source : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ d.source z :=
  d.smooth_lift.mono fun z hz => (smooth_place b).contDiffAt.comp z hz

theorem source_tendsto : Tendsto d.source (𝓝 0) (𝓝 (x.1, 0)) := by
  simpa only [d.source_zero] using d.smooth_source.self_of_nhds.continuousAt.tendsto

theorem smooth_param (hf : ContDiff ℝ ∞ f)
    (hn : n (secant f x.1 0 (basis (!b))) ≠ 0) :
    ∀ᶠ p in 𝓝 (x.1, 0), ContDiffAt ℝ ∞ (d.param n) p :=
  (admissible hf hn).mono fun p hp => d.smooth_params.contDiffAt.comp p (smooth_recover hf hp)

theorem apart (z : V) : (d.source z).2 = 0 ↔ z.2 = 0 := by
  change z.2 • dir b (d.g z).2 = 0 ↔ _
  simp [smul_eq_zero, dir_ne]

theorem left (hf : ContDiff ℝ ∞ f) (hn : n (secant f x.1 0 (basis (!b))) ≠ 0) :
    ∀ᶠ z in 𝓝 0, d.param n (d.source z) = z ∧ incident f (d.source z) := by
  filter_upwards [d.source_tendsto.eventually (admissible hf hn), d.level] with z hz hl
  refine ⟨(congrArg d.params (recover_place (a := d.lift z) hz hl.2)).trans hl.1, ?_⟩
  apply sub_eq_zero.mp
  rw [difference hf]
  have h := hl.2
  change (2 : ℝ) • secant f (d.lift z).1.1 (offset b (d.lift z))
    ((d.lift z).2 • dir b (d.lift z).1.2) = 0
  rw [map_smul, show secant _ _ _ _ = 0 from h, smul_zero, smul_zero]

theorem right (hf : ContDiff ℝ ∞ f) (hn : n (secant f x.1 0 (basis (!b))) ≠ 0) :
    ∀ᶠ p in 𝓝 (x.1, 0), incident f p → p.2 ≠ 0 → d.source (d.param n p) = p := by
  have hs := smooth_recover (p := (x.1, 0)) hf hn
  have h₀ : recover f b n (x.1, 0) = (x, 0) := by
    have h := recover_place (a := d.lift 0)
      (d.source_tendsto.eventually (admissible hf hn)).self_of_nhds d.level.self_of_nhds.2
    change recover f b n (d.source 0) = d.lift 0 at h
    rwa [source_zero, lift_zero] at h
  have ht := hs.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [admissible hf hn, ht.eventually d.inverse] with p hn hi hp he
  obtain ⟨h₁, h₂⟩ := place_recover hn hf hp he
  exact (congrArg (place b) (hi h₂)).trans h₁

end Resolution

end

end ExoticS4.Movie.BranchJet
