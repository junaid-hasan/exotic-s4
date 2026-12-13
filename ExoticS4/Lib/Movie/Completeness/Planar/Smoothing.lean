module

public import ExoticS4.Lib.Movie.Completeness.Planar.Dilation
public import TauCeti.Analysis.Calculus.SecondDerivative

/-! # Smoothing a replacement at the origin (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Preservation of crossings and of the unique branch -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
variable {δ : ℝ} {u t : ℝ} {y p z w : V} {f : V → V}

theorem map_kink {H : S → V} {A : Set V} (hc : ContDiff ℝ ∞ H)
    (hj : ∀ t : ℝ, Injective (fun y => H (t, y)))
    (hi : ∀ {z : V}, z ∈ A → z ≠ 0 → Injective (fderiv ℝ (fun y => H (z.1, y)) (f z)))
    (h : Kink f A) : Kink (H ∘ trace f) A := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun z hz => hc.contDiffAt.comp z
      (contDiffAt_fst.prodMk (h.smooth _ hz))
  · intro z hz
    rw [vertical hc (h.smooth _ hz)]
    constructor
    · intro hv
      by_contra hn
      exact hn ((h.branch _ hz).mp ((hi hz hn) (hv.trans (map_zero _).symm)))
    · intro hz'
      rw [(h.branch _ hz).mpr hz', map_zero]
  · intro z hz w hw
    rw [← h.same _ hz _ hw]
    change (H (z.1, f z) =
      H (w.1, f w) ∧ _) ↔ _
    constructor
    · rintro ⟨h₁, h₂⟩
      rw [h₂] at h₁
      exact ⟨hj _ h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂]
      exact ⟨rfl, rfl⟩
  · intro z hz w hw hn hr y
    obtain ⟨h₁, h₂⟩ := (h.same _ hz _ hw).mpr hr
    have h₃ : w ≠ 0 := by
      intro hw'
      obtain h' | ⟨v, hv, hw⟩ := hr
      · exact hn h'
      have ht : v = 0 := neg_eq_zero.mp (congrArg Prod.snd (hw.symm.trans hw'))
      exact hn (hv.trans ((by simp [ht] : parabola v = parabola (-v)).trans hw.symm))
    obtain ⟨q, hq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun y => H (w.1, y)) (f w)).toLinearMap) rfl).mp
        (hi hw h₃) y
    obtain ⟨l, k, hl⟩ := h.cross _ hz _ hw hn hr q
    refine ⟨l, k, ?_⟩
    rw [vertical hc (h.smooth _ hz), vertical hc (h.smooth _ hw), h₁, h₂,
      ← map_smul _ l, ← map_smul _ k, ← map_sub, hl]
    exact hq

namespace Profile

variable (b : Profile δ) {s : ℝ} {A : Set V}

theorem at_nonzero (h : Kink f A) (h₀ : 0 ∈ A) (hp : s = 0 → f 0 = p)
    (hz : z ∈ A) (hn : z ≠ 0) :
    0 < s ^ 2 + z.1 ^ 2 + radius (f z - p) := by
  by_cases hs : s = 0
  · by_cases ht : z.1 = 0
    · have he : f z ≠ p := by
        intro he
        have hu := (h.same _ hz _ h₀).mp ⟨he.trans (hp hs).symm, ht⟩
        rcases hu with h' | ⟨v, hv, hw⟩
        · exact hn h'
        have h' : v = 0 := neg_eq_zero.mp (congrArg Prod.snd hw.symm)
        exact hn (hv.trans (by rw [h', parabola_zero]))
      exact add_pos_of_nonneg_of_pos (by positivity) (radius_pos (sub_ne_zero.mpr he))
    exact add_pos_of_pos_of_nonneg (by positivity) (radius_nonneg _)
  exact add_pos_of_pos_of_nonneg (by positivity) (radius_nonneg _)

theorem change_kink (hu : u ∈ Icc (0 : ℝ) 1) (h : Kink f A) (h₀ : 0 ∈ A)
    (hp : s = 0 → f 0 = p) : Kink (b.field p u s ∘ trace f) A := by
  exact map_kink (b.field_smooth p u s)
    (fun t => b.plane_injective p hu (add_nonneg (sq_nonneg s) (sq_nonneg t)))
    (fun {_} hz hn => b.plane_rank hu (by positivity) (at_nonzero h h₀ hp hz hn)) h

end Profile

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The regular branch after smoothing -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "north" => ((0, 1) : V)
variable {δ : ℝ} {u : ℝ} {x y p w : V} {f : V → V}

theorem map_strong {H : S → V} {A : Set V} (hc : ContDiff ℝ ∞ H)
    (hi : Injective (fderiv ℝ (fun y => H (0, y)) (f 0)))
    (h : Kink f A) (h₀ : 0 ∈ A) (hf : Strong f) :
    Strong (H ∘ trace f) := by
  have h₁ : ContDiffAt ℝ 2 (trace f) 0 := contDiffAt_fst.prodMk
    ((h.smooth _ h₀).of_le (by simp))
  have h₂ : ContDiffAt ℝ 2 H (trace f 0) :=
    hc.contDiffAt.of_le (by simp)
  have h₃ : fderiv ℝ (trace f) 0 north = 0 := by
    have he := (hasFDerivAt_fst.prodMk
      ((h.smooth _ h₀).differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (trace f) 0 = _ at he
    rw [he]
    exact Prod.ext rfl ((h.branch _ h₀).mpr rfl)
  intro w hw
  have h₄ : fderiv ℝ (fderiv ℝ (trace f)) 0 w north =
      (0, fderiv ℝ (fderiv ℝ f) 0 w north) := by
    refine Prod.ext ?_ ?_
    · have he := (ContinuousLinearMap.fst ℝ ℝ V).fderiv_fderiv_comp_apply h₁ w north
      change fderiv ℝ (fderiv ℝ (Prod.fst : V → ℝ)) 0 w north =
        (fderiv ℝ (fderiv ℝ (trace f)) 0 w north).1 at he
      have hv : fderiv ℝ (Prod.fst : V → ℝ) = fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ :=
        funext fun _ => hasFDerivAt_fst.fderiv
      rw [← he, hv, (hasFDerivAt_const _ _).fderiv]
      rfl
    · exact ((ContinuousLinearMap.snd ℝ ℝ V).fderiv_fderiv_comp_apply h₁ w north).symm
  rw [TauCeti.fderiv_fderiv_comp_apply h₂ h₁, h₃, map_zero, zero_add, h₄] at hw
  have h₅ := field_vertical hc 0 (f 0) (fderiv ℝ (fderiv ℝ f) 0 w north)
  exact hf w (hi (h₅.symm.trans (hw.trans (map_zero _).symm)))

namespace Profile

variable (b : Profile δ) {s : ℝ} {A : Set V}

theorem change_strong (p : V) (hu : u ∈ Icc (0 : ℝ) 1) (hs : s ≠ 0)
    (h : Kink f A) (h₀ : 0 ∈ A) (hf : Strong f) :
    Strong (b.field p u s ∘ trace f) := by
  exact map_strong (b.field_smooth p u s)
    (b.plane_rank (x := f 0) (p := p) hu (add_nonneg (sq_nonneg s) (sq_nonneg 0))
      (add_pos_of_pos_of_nonneg (by positivity) (radius_nonneg _))) h h₀ hf

end Profile

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Continuous replacement at a single branch germ -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
variable {δ : ℝ} {x y z : V} {f : V → V}

/-- A replacement that is smooth away from the single point at which
the old branch is attached. The projection retains its exact incidences
also at the limiting time (F l.587–601). -/
structure Replacement (f : V → V) (A : Set V) (ε : ℝ) where
  /-- The planar curves at each scale. -/
  curve : ℝ → V → V
  start : ∀ z ∈ A, curve 0 z = f z
  continuous : ContinuousAt (uncurry curve) 0
  smooth : ∀ z : S, z.2 ∈ A → z ≠ 0 → ContDiffAt ℝ ∞ (uncurry curve) z
  ordinary : ∀ s, Kink (curve s) A
  near : ∀ s z, z ∈ A → ‖curve s z - f z‖ < ε
  support : ∀ s z, z ∈ A → ε ≤ ‖z‖ → curve s z = f z
  final : Strong (curve 1)

/-- A continuous replacement is required only at the initial branch,
and can be made arbitrarily small (F l.587–601). -/
def Replaceable : Prop :=
  ∀ (f : V → V), (∃ O ∈ 𝓝 0, Kink f O) →
    ∃ A ∈ 𝓝 0, ∀ ε > 0, Nonempty (Replacement f A ε)

namespace Replacement

variable {A : Set V} {ε : ℝ} (g : Replacement f A ε)

/-- Radius in the projection including scale, measured from the
singularity of the replacement (F l.587–601). -/
def size (z : S) : ℝ := z.1 ^ 2 + z.2.1 ^ 2 + radius (uncurry g.curve z - f 0)

theorem smooth_size {z : S} (h : ContDiffAt ℝ ∞ (uncurry g.curve) z) :
    ContDiffAt ℝ ∞ g.size z := by
  have hr := smooth_radius
  unfold size
  fun_prop

theorem size_zero (h₀ : 0 ∈ A) : g.size 0 = 0 := by
  change (0 : ℝ) ^ 2 + 0 ^ 2 + radius (g.curve 0 0 - f 0) = 0
  rw [g.start _ h₀, sub_self, radius_zero]
  norm_num

theorem smooth_field (hA : A ∈ 𝓝 0) (hδ : 0 < δ) :
    ∃ b : Profile δ, ∀ z : S, z.2 ∈ A →
      ContDiffAt ℝ ∞ (fun y : S => b.field (f 0) 1 y.1 (trace (g.curve y.1) y.2)) z := by
  have hc : ContinuousAt g.size 0 := by
    have h := g.continuous
    have hr := smooth_radius.continuous
    unfold size
    fun_prop
  have ht : Tendsto g.size (𝓝 0) (𝓝 0) := by
    simpa only [g.size_zero (mem_of_mem_nhds hA)] using hc.tendsto
  have hu : ∀ᶠ x in 𝓝 (0 : S), x ≠ 0 → ContDiffAt ℝ ∞ g.size x ∧
      ContDiffAt ℝ ∞ (fun z => uncurry g.curve z - f 0) x := by
    filter_upwards [continuousAt_snd.eventually (show ∀ᶠ x in 𝓝 0, x ∈ A from hA)]
      with x hx
    exact fun hn => ⟨g.smooth_size (g.smooth x hx hn), (g.smooth x hx hn).sub contDiffAt_const⟩
  obtain ⟨b, hb⟩ := exists_profile hδ ht hu
  refine ⟨b, fun z hz => ?_⟩
  have he : (fun y : S => b.field (f 0) 1 y.1 (trace (g.curve y.1) y.2)) =
      fun y => f 0 + b.val (g.size y) • (uncurry g.curve y - f 0) := by
    ext y <;> simp [Profile.field, Profile.onPlane, Profile.weight, trace, size, uncurry]
  rw [he]
  apply contDiffAt_const.add
  by_cases hn : z = 0
  · subst z
    exact hb
  have hs := g.smooth z hz hn
  exact (b.smooth.contDiffAt.comp z (g.smooth_size hs)).smul (hs.sub contDiffAt_const)

end Replacement

end ExoticS4.Movie.BranchEnd.Smoothing

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
variable {δ : ℝ} {u t r : ℝ} {x y p z w : V} {f : V → V}

/-! ## Joining the smooth flattening to the replacement -/

section

namespace Replacement

variable {A : Set V} {ε : ℝ} (g : Replacement f A ε) (b : Profile δ)

/-- Fraction of the initial flattening (F l.587–601). -/
def amount (s : ℝ) : ℝ := Real.smoothTransition (2 * s)

/-- Scale of the replacement, positive only in the second half (F l.587–601). -/
def scale (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1)

theorem amount_range (s : ℝ) : amount s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem stages (s : ℝ) : amount s = 1 ∨ scale s = 0 :=
  (le_total 1 (2 * s)).imp Real.smoothTransition.one_of_one_le
    fun h => Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

/-- The smooth planar displacement before extending by zero (F l.587–601). -/
def displacement (s : ℝ) (z : V) : V :=
  amount s • (b.field (f 0) 1 (scale s) (trace (g.curve (scale s)) z) - f z)

theorem zero (z : V) : g.displacement b 0 z = 0 := by
  simp [displacement, amount, Real.smoothTransition.zero]

theorem value (s : ℝ) (hz : z ∈ A) :
    f z + g.displacement b s z =
      b.field (f 0) (amount s) (scale s) (trace (g.curve (scale s)) z) := by
  unfold displacement
  rcases stages s with h | h
  · rw [h, one_smul, add_sub_cancel]
  · rw [h]
    simp only [Profile.field, Profile.onPlane, Profile.weight, trace, g.start _ hz, sub_self,
      zero_add, one_mul, add_smul, sub_smul, one_smul, mul_smul, smul_add, smul_sub]
    abel

theorem smooth_displacement {O : Set V} (h : Kink f O)
    (hb : ∀ z : S, z.2 ∈ A →
      ContDiffAt ℝ ∞ (fun y : S => b.field (f 0) 1 y.1 (trace (g.curve y.1) y.2)) z)
    {z : S} (hz : z.2 ∈ A) (ho : z.2 ∈ O) :
    ContDiffAt ℝ ∞ (uncurry (g.displacement b)) z := by
  let v := fun z : S => (scale z.1, z.2)
  have ha : ContDiffAt ℝ ∞ (fun x : S => amount x.1) z :=
    Real.smoothTransition.contDiff.contDiffAt.comp z (f := fun x : S => 2 * x.1) (by fun_prop)
  have hv : ContDiffAt ℝ ∞ v z :=
    (Real.smoothTransition.contDiff.contDiffAt.comp z (f := fun x : S => 2 * x.1 - 1)
      (by fun_prop)).prodMk contDiffAt_snd
  exact ha.smul (((hb (v z) hz).comp z hv).sub ((h.smooth _ ho).comp z contDiffAt_snd))

theorem changed (h₀ : 0 ∈ A) (s : ℝ) :
    Kink (b.field (f 0) (amount s) (scale s) ∘ trace (g.curve (scale s))) A :=
  b.change_kink (amount_range s) (g.ordinary _) h₀ (fun e => by rw [e]; exact g.start _ h₀)

theorem strong (h₀ : 0 ∈ A) :
    Strong (b.field (f 0) (amount 1) (scale 1) ∘ trace (g.curve (scale 1))) := by
  rw [show scale 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num)]
  exact b.change_strong _ (amount_range 1) one_ne_zero (g.ordinary _) h₀ g.final

end Replacement

end

/-! ## Size and support of smoothing the replacement -/

section

namespace Profile

variable (b : Profile δ) {s : ℝ}

theorem unchanged (hr : δ ≤ s ^ 2 + t ^ 2 + radius (x - p)) :
    b.onPlane p 1 (s ^ 2 + t ^ 2) x = x := by
  rw [onPlane, weight, b.one _ hr]
  simp

theorem near {ε : ℝ} (hε : 0 < ε) (hδ : δ ≤ ε ^ 2) (p : V) (s t : ℝ) (x : V) :
    ‖b.onPlane p 1 (s ^ 2 + t ^ 2) x - x‖ < ε := by
  by_cases h : δ ≤ s ^ 2 + t ^ 2 + radius (x - p)
  · rwa [b.unchanged h, sub_self, norm_zero]
  have h₁ : ‖x - p‖ ^ 2 < ε ^ 2 :=
    (radius_norm _).trans_lt ((le_add_of_nonneg_left (show 0 ≤ s ^ 2 + t ^ 2 by positivity)
      (a := radius (x - p))).trans_lt ((not_le.mp h).trans_le hδ))
  have h₂ : ‖x - p‖ < ε := by nlinarith [norm_nonneg (x - p)]
  let a := s ^ 2 + t ^ 2 + radius (x - p)
  have ha : 0 ≤ b.val a := b.nonneg (add_nonneg (by positivity) (radius_nonneg _))
  have hb : ‖b.val a - 1‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_le.mpr (by
    constructor <;> linarith [b.le_one a])
  have he : b.onPlane p 1 (s ^ 2 + t ^ 2) x - x = (b.val a - 1) • (x - p) := by
    unfold a onPlane weight
    rw [sub_self, zero_add, one_mul, sub_smul, one_smul]
    abel
  rw [he, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt h₂

end Profile

namespace Replacement

variable {A : Set V} {ε : ℝ} (g : Replacement f A ε) (b : Profile δ)

theorem small (hε : 0 < ε) (hδ : δ ≤ ε ^ 2) (s : ℝ) (hz : z ∈ A) :
    ‖g.displacement b s z‖ < ε + ε := by
  let y := g.curve (scale s) z
  let x := b.onPlane (f 0) 1 (scale s ^ 2 + z.1 ^ 2) y
  have hh : ‖x - f z‖ < ε + ε :=
    (norm_sub_le_norm_sub_add_norm_sub x y (f z)).trans_lt (add_lt_add
      (b.near hε hδ (f 0) (scale s) z.1 y) (g.near _ _ hz))
  rw [displacement, norm_smul, Real.norm_of_nonneg (amount_range s).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (amount_range s).2).trans_lt hh

theorem unaltered (hz : z ∈ A) (he : ε ≤ ‖z‖)
    (hδ : δ ≤ z.1 ^ 2 + radius (f z - f 0)) (s : ℝ) : g.displacement b s z = 0 := by
  have h : δ ≤ scale s ^ 2 + z.1 ^ 2 + radius (f z - f 0) :=
    hδ.trans (add_le_add_left (le_add_of_nonneg_left (sq_nonneg _)) _)
  rw [displacement, Profile.field, trace, g.support _ _ hz he]
  simp only [b.unchanged h, sub_self, smul_zero]

end Replacement

end

/-! ## Keeping the radial change inside a fixed source neighborhood -/

section

theorem separated {A : Set V} (h : Kink f A) {R ε : ℝ} (hR : 0 < R)
    (hA : closedBall (0 : V) R ⊆ A) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ^ 2 ∧ ∀ z ∈ ball (0 : V) R, ε ≤ ‖z‖ → δ ≤ z.1 ^ 2 + radius (f z - f 0) := by
  let K := closedBall (0 : V) R ∩ {z | ε ≤ ‖z‖}
  let F (z : V) := z.1 ^ 2 + radius (f z - f 0)
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have h₀ : 0 ∈ A := hA (mem_closedBall_self hR.le)
  have hc : ContinuousOn F K := by
    intro z hz
    exact ((continuousAt_fst.pow 2).add (smooth_radius.continuous.continuousAt.comp
      ((h.smooth z (hA hz.1)).continuousAt.sub continuousAt_const))).continuousWithinAt
  by_cases hn : K.Nonempty
  · obtain ⟨z, hz, hm⟩ := hk.exists_isMinOn hn hc
    have he : z ≠ 0 := fun he => hε.not_ge (by simpa [he] using (show ε ≤ ‖z‖ from hz.2))
    have ht := Profile.at_nonzero (s := 0) (p := f 0) h h₀ (fun _ => rfl) (hA hz.1) he
    have hp : 0 < F z := by simpa [F] using ht
    exact ⟨min (F z) (ε ^ 2), lt_min hp (by positivity), min_le_right _ _,
      fun w hw hw' => (min_le_left _ _).trans (hm ⟨ball_subset_closedBall hw, hw'⟩)⟩
  exact ⟨ε ^ 2, by positivity, le_rfl, fun w hw hw' =>
    (hn ⟨w, ball_subset_closedBall hw, hw'⟩).elim⟩

theorem extend {R ε : ℝ} (h : ε < R) {u : ℝ → V → V}
    (hs : ∀ z : S, z.2 ∈ ball (0 : V) R → ContDiffAt ℝ ∞ (uncurry u) z)
    (hu : ∀ z ∈ ball (0 : V) R, ε ≤ ‖z‖ → ∀ s, u s z = 0) :
    ∃ w : ℝ → V → V, ContDiff ℝ ∞ (uncurry w) ∧
      (∀ s z, z ∈ ball (0 : V) R → w s z = u s z) ∧
      ∀ s z, ε ≤ ‖z‖ → w s z = 0 := by
  let w := fun s z => if ‖z‖ < R then u s z else (0 : V)
  have he (s : ℝ) (z : V) (hz : z ∈ ball (0 : V) R) : w s z = u s z :=
    ite_eq_left (by simpa using hz)
  have h₀ (s : ℝ) (z : V) (he : ε ≤ ‖z‖) : w s z = 0 := by
    by_cases hz : ‖z‖ < R
    · exact (ite_eq_left hz).trans (hu z (by simpa using hz) he s)
    · exact ite_eq_right hz
  refine ⟨w, contDiff_iff_contDiffAt.mpr fun z => ?_, he, h₀⟩
  by_cases hz : z.2 ∈ ball (0 : V) R
  · apply (hs z hz).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (isOpen_ball.eventually_mem hz)] with x hx
    exact he _ _ hx
  simp only [mem_ball, dist_zero_right, not_lt] at hz
  apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.norm.eventually (lt_mem_nhds (h.trans_le hz))] with x hx
  exact h₀ _ _ hx.le

end

/-! ## Recovering smooth resolution from continuous replacement -/

section

theorem Replaceable.planar (h : Replaceable) : PlanarResolution := by
  intro f hh
  obtain ⟨A, hA, hg⟩ := h f hh
  obtain ⟨O, hO, ho⟩ := hh
  obtain ⟨R, hR, h₁⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hA hO)
  have h₂ : closedBall (0 : V) R ⊆ A := h₁.trans inter_subset_left
  have h₃ : closedBall (0 : V) R ⊆ O := h₁.trans inter_subset_right
  have h₄ := ball_subset_closedBall.trans h₂
  have h₅ : Kink f (ball 0 R) :=
    ho.congr (ball_subset_closedBall.trans h₃) (fun _ _ => EventuallyEq.rfl)
  refine ⟨ball 0 R, ball_mem_nhds _ hR, fun ε hε => ?_⟩
  let r := min (ε / 2) (R / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hR)
  have hr' : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hr₂ : r + r ≤ ε := (add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq (add_halves _)
  obtain ⟨g⟩ := hg r hr
  obtain ⟨δ, hδ, hδ', hd⟩ := separated ho hR h₃ hr
  obtain ⟨b, hb⟩ := g.smooth_field hA hδ
  obtain ⟨w, hw, he, h₀⟩ := extend (u := g.displacement b) hr'
    (fun z hz => g.smooth_displacement b h₅ hb (h₄ hz) hz)
    (fun z hz hu => g.unaltered b (h₄ hz) hu (hd _ hz hu))
  have he' (s : ℝ) (z : V) (hz : z ∈ ball (0 : V) R) :
      f + w s =ᶠ[𝓝 z] b.field (f 0) (Replacement.amount s) (Replacement.scale s) ∘
        trace (g.curve (Replacement.scale s)) := by
    filter_upwards [isOpen_ball.eventually_mem hz] with y hy
    rw [Pi.add_apply, he _ _ hy]
    exact g.value _ _ (h₄ hy)
  have hz : 0 ∈ ball (0 : V) R := mem_ball_self hR
  refine ⟨⟨w, hw, ?_, ?_, ?_, fun s => (g.changed b (h₄ hz) s).congr h₄ (he' s),
    (g.strong b (h₄ hz)).congr (he' 1 0 hz)⟩⟩
  · intro z
    by_cases h : ‖z‖ < r
    · rw [he _ _ (by simpa using h.trans hr'), g.zero]
    exact h₀ _ _ (not_lt.mp h)
  · intro s z
    by_cases h : ‖z‖ < r
    · rw [he _ _ (by simpa using h.trans hr')]
      exact (g.small b hr hδ' s (h₄ (by simpa using h.trans hr'))).trans_le hr₂
    rw [h₀ _ _ (not_lt.mp h), norm_zero]
    exact hε
  · intro s z h
    exact h₀ s z (((le_add_of_nonneg_right hr.le).trans hr₂).trans h)

end

end ExoticS4.Movie.BranchEnd.Smoothing
