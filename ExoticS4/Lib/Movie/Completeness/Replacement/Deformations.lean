module

public import ExoticS4.Lib.Movie.Completeness.Replacement.TimeChange

/-! # Joining the model to the original levels (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Gluing two smooth families along a constant level -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {z : ℂ} {U : Set ℂ} {s r : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ} {m : ℝ}
variable {x : ℝ}
local notation "V" => FlagSourcePlane
variable {G : ℝ → ℝ → ℂ} {H J : ℝ → ℝ → ℂ} {z : V}

/-- The family obtained by cutting at time `m` (F l.587–601). -/
def joinAt (m : ℝ) (H J : ℝ → ℝ → ℂ) (s : ℝ) := if s ≤ m then H s else J s

/-- Equality of both germs along the cut, including its ends (F l.587–601). -/
def MeetAt (H J : ℝ → ℝ → ℂ) (m R : ℝ) : Prop :=
  ∀ x ∈ Icc (-R) R, uncurry H =ᶠ[𝓝 (m, x)] uncurry J

theorem join_left (H J : ℝ → ℝ → ℂ) (h : t < m) (x : ℝ) :
    uncurry (joinAt m H J) =ᶠ[𝓝 (t, x)] uncurry H := by
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h)] with z hz
  simp only [uncurry, joinAt, ite_eq_left (show z.1 ≤ m from le_of_lt hz)]

theorem join_right (H J : ℝ → ℝ → ℂ) (h : m < t) (x : ℝ) :
    uncurry (joinAt m H J) =ᶠ[𝓝 (t, x)] uncurry J := by
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h)] with z hz
  simp only [uncurry, joinAt, ite_eq_right (show ¬ z.1 ≤ m from not_le.mpr hz)]

namespace MeetAt

theorem extend (q : MeetAt F H t R) (h : t < m) (J : ℝ → ℝ → ℂ) :
    MeetAt F (joinAt m H J) t R :=
  fun x hx => (q x hx).trans (join_left _ _ h _).symm

theorem stage {D : Region G R r U} (q : MeetAt H J m R)
    (hl : s ≤ m → D.Stage H s t) (hr : m < s → D.Stage J s t) :
    D.Stage (joinAt m H J) s t := by
  rcases lt_trichotomy s m with h | rfl | h
  · exact (hl h.le).congr (ite_eq_left h.le) fun x _ => join_left _ _ h x
  · apply (hl le_rfl).congr (ite_eq_left le_rfl)
    intro x hx
    filter_upwards [q x hx] with z hz
    change (if z.1 ≤ s then H z.1 else J z.1) z.2 = H z.1 z.2
    split
    · rfl
    exact hz.symm
  exact (hr h).congr (ite_eq_right h.not_ge) fun x _ => join_right _ _ h x

end MeetAt

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Inserting one deformation in a stopped interval -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t a b : ℝ} {h : ℝ → ℂ} {z : ℂ} {U : Set ℂ} {s r : ℝ} {R : ℝ} {F : ℝ → ℝ → ℂ} {d m : ℝ}
variable {x : ℝ}
local notation "V" => FlagSourcePlane
variable {G : ℝ → ℝ → ℂ} {φ : ℝ → ℝ} {H J : ℝ → ℝ → ℂ} {z : V} {w : V} {L : ℝ}

theorem Shift.transition {D : Region G R r U}
    (q : Shift (H m) (J m) a b R (G 0 0) ε F)
    (hq : ∀ s, D.Stage F s m) (hd : 0 < d)
    (hp : ∀ t, |t - m| < 2 * d → ∀ᶠ s in 𝓝 t, φ s = m) :
    ∃ L, MeetAt (H ∘ φ) L (m - d) R ∧ MeetAt L (J ∘ φ) (m + d) R ∧
      ∀ t ∈ Icc (m - d) (m + d), D.Stage L t (φ t) := by
  obtain ⟨w, hw, _, _, hl, hr⟩ := ramp (show m - d / 2 < m + d / 2 by linarith)
  have h : ∀ t ∈ Icc (m - d) (m + d), ∀ᶠ s in 𝓝 t, φ s = m :=
    fun _ ht => hp _ (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hab : m - d ≤ m + d := by linarith
  refine ⟨F ∘ w, ?_, ?_, ?_⟩
  · intro x hx
    have h₁ := h _ (left_mem_Icc.mpr hab)
    have h₂ := gt_mem_nhds (show m - d < m - d / 2 by linarith)
    filter_upwards [continuousAt_fst.eventually h₁, continuousAt_fst.eventually h₂,
      continuousAt_snd.eventually (q.start _ hx)] with z hz hz' he
    change H (φ z.1) z.2 = F (w z.1) z.2
    rw [hz, he _ (hl _ (le_of_lt hz')).le]
  · intro x hx
    have h₁ := h _ (right_mem_Icc.mpr hab)
    have h₂ := lt_mem_nhds (show m + d / 2 < m + d by linarith)
    filter_upwards [continuousAt_fst.eventually h₁, continuousAt_fst.eventually h₂,
      continuousAt_snd.eventually (q.finish _ hx)] with z hz hz' he
    change F (w z.1) z.2 = J (φ z.1) z.2
    rw [hz, he _ (hr _ (le_of_lt hz')).ge]
  intro t ht
  rw [(h _ ht).self_of_nhds]
  exact (hq _).time hw.contDiffAt

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A regular deformation on each side of the singular level -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {T ε t : ℝ} {h : ℝ → ℂ} {U : Set ℂ} {r : ℝ} {R : ℝ} {F : ℝ → ℝ → ℂ} {d : ℝ}
variable {G : ℝ → ℝ → ℂ} {φ : ℝ → ℝ} {H J : ℝ → ℝ → ℂ} {L : ℝ}

namespace Region.Pieces

variable {D : Region G R r U} (A' : D.Pieces)

theorem stopped (C' : Pause (A'.depth ^ 2) ε) :
    ∃ F, (∀ t, |t| ≤ 3 * A'.depth ^ 2 → D.Stage F t (C'.tick t)) ∧
      (∀ t, 3 * A'.depth ^ 2 / 2 < |t| → F t = A'.frozen t) ∧
      ∀ t, |t| < A'.depth ^ 2 / 2 → F t = A'.model.full t := by
  let T := A'.depth ^ 2
  let d := C'.span
  have hd : d ∈ Ioo 0 (T / 4) := C'.radius
  have hp : 0 < T := C'.pos
  have h₁ : -T - d < -T + d := by linarith [hd.1]
  have h₂ : -T + d < T - d := by linarith [hd.2]
  have h₃ : T - d < T + d := by linarith [hd.1]
  obtain ⟨L, hl, hl', hl''⟩ := A'.first.transition A'.first_stage hd.1
    (φ := C'.tick) (fun _ h => C'.negative (by rwa [sub_neg_eq_add] at h))
  obtain ⟨N, hn, hn', hn''⟩ := A'.last.transition A'.last_stage hd.1
    (φ := C'.tick) (fun _ h => C'.positive h)
  let H := A'.frozen ∘ C'.tick
  let J := A'.model.full ∘ C'.tick
  let I₄ := joinAt (T + d) N H
  let I₃ := joinAt (T - d) J I₄
  let I₂ := joinAt (-T + d) L I₃
  let I₁ := joinAt (-T - d) H I₂
  refine ⟨I₁, ?_, ?_, ?_⟩
  · intro t ht
    have hh : D.Stage H t (C'.tick t) := by
      have h : |C'.tick t| ≤ A'.bound :=
        (C'.small_time ht).trans (by linarith [A'.short, A'.freeze.small.1])
      exact (A'.frozen_stage h).time C'.tick_smooth.contDiffAt
    apply (hl.extend h₁ I₃).stage (fun _ => hh)
    intro h
    apply (hl'.extend h₂ I₄).stage (fun h' => hl'' t ⟨h.le, h'⟩)
    intro h'
    apply (hn.extend h₃ H).stage
    · intro hu
      have hi := C'.inner (t := t) (abs_le.mpr
        ⟨by change -T + d < t at h'; change -(T + d) ≤ t; linarith [hd.1],
          by change t ≤ T - d at hu; change t ≤ T + d; linarith [hd.1]⟩)
      exact (A'.inner_stage hi).time C'.tick_smooth.contDiffAt
    intro hu
    exact hn'.stage (fun h'' => hn'' t ⟨hu.le, h''⟩) (fun _ => hh)
  · intro t ht
    have he : H t = A'.frozen t :=
      congrArg A'.frozen ((C'.outside (Or.inr ht)).self_of_nhds.1)
    change 3 * T / 2 < |t| at ht
    rcases lt_abs.mp ht with h | h
    · simp only [I₁, I₂, I₃, I₄, joinAt, ite_eq_right (show ¬ t ≤ -T - d by linarith),
        ite_eq_right (show ¬ t ≤ -T + d by linarith),
        ite_eq_right (show ¬ t ≤ T - d by linarith),
        ite_eq_right (show ¬ t ≤ T + d by linarith [hd.2]), he]
    simp only [I₁, joinAt, ite_eq_left (show t ≤ -T - d by linarith [hd.2]), he]
  intro t ht
  have he : J t = A'.model.full t :=
    congrArg A'.model.full ((C'.outside (Or.inl ht)).self_of_nhds.1)
  obtain ⟨hl₀, hu₀⟩ := abs_lt.mp (show |t| < T / 2 from ht)
  simp only [I₁, I₂, I₃, joinAt, ite_eq_right (show ¬ t ≤ -T - d by linarith),
    ite_eq_right (show ¬ t ≤ -T + d by linarith [hd.2]),
    ite_eq_left (show t ≤ T - d by linarith [hd.2]), he]

end Region.Pieces

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The replacement on a short interval of levels -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {z : ℂ} {U : Set ℂ} {r : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ} {A : Set ℂ}
local notation "V" => FlagSourcePlane
variable {G : ℝ → ℝ → ℂ} {z : V}

namespace Region.Pieces

variable {D : Region G R r U} (A' : D.Pieces)

/-- A replacement with the original levels near both ends and
the standard local model at the branch (F l.587–601). -/
structure Replacement (F : ℝ → ℝ → ℂ) : Prop where
  stage : ∀ t, |t| ≤ 3 * A'.depth ^ 2 → D.Stage F t t
  unchanged : ∀ t, 3 * A'.depth ^ 2 / 2 < |t| → F t = A'.frozen t
  standard : Standard F

theorem replacement : ∃ F, A'.Replacement F := by
  obtain ⟨Z⟩ := timing A'.positive A'.narrow D.ambient
  obtain ⟨F, hF, h₁, h₂⟩ := A'.stopped Z.pause
  refine ⟨fun t => F t ∘ Z.move t, fun _ ht => (hF _ ht).adjust Z ht, ?_, ?_⟩
  · intro t ht
    have h := (Z.pause.outside (Or.inr ht)).self_of_nhds.2
    rw [h₁ t ht, Timing.move, h, stretch_one, comp_id]
  apply A'.model.full_standard.congr
  have hh : |(0 : ℝ)| < A'.depth ^ 2 / 2 := by rw [abs_zero]; exact half_pos Z.pause.pos
  have hc : ContinuousAt (fun z : V => |z.1|) 0 := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds hh),
    continuousAt_fst.eventually (Z.pause.outside (Or.inl hh))] with z hz hz'
  change F z.1 (Z.move z.1 z.2) = A'.model.full z.1 z.2
  rw [h₂ _ hz, Timing.move, hz'.2, stretch_one, id]

end Region.Pieces

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
