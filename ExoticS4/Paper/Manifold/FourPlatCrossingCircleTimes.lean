import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crossing times for the two annular boundaries

The squared radius of the crossing circle from X, lines 947–955 and 1034–1039,
is a sinusoid. The two boundary levels each occur once on the decreasing interval
and once on the increasing interval.
-/

namespace CrossingCircleTimes

open Real

/-- The squared norm of `(-1) + (13 / 12) I exp(2πtI)` as a function of `t`. -/
noncomputable def f (t : ℝ) : ℝ := 313 / 144 + (13 / 6) * Real.sin (2 * π * t)

/-- Descent time of `f` through level `c` in `(1 / 2, 3 / 4)`, as an offset from `1 / 2`. -/
noncomputable def a (c : ℝ) : ℝ := Real.arcsin (6 / 13 * (313 / 144 - c)) / (2 * π)

lemma a_pos {c : ℝ} (h2 : c < 313 / 144) : 0 < a c := by
  unfold a
  have : 0 < Real.arcsin (6 / 13 * (313 / 144 - c)) :=
    Real.arcsin_pos.mpr (by nlinarith)
  positivity

lemma a_lt {c : ℝ} (h1 : 1 / 144 < c) : a c < 1 / 4 := by
  unfold a
  have h : Real.arcsin (6 / 13 * (313 / 144 - c)) < π / 2 := by
    apply Real.arcsin_lt_pi_div_two.mpr; linarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

lemma a_strictAnti {c d : ℝ} (hcd : c < d) (hc : 1 / 144 < c) (hd : d < 313 / 144) :
    a d < a c := by
  unfold a
  apply div_lt_div_of_pos_right _ (by positivity)
  apply Real.arcsin_lt_arcsin <;> linarith

lemma f_down {c : ℝ} (h1 : 1 / 144 < c) (h2 : c < 313 / 144) : f (1 / 2 + a c) = c := by
  unfold f
  have : 2 * π * (1 / 2 + a c) = Real.arcsin (6 / 13 * (313 / 144 - c)) + π := by
    unfold a; field_simp; ring
  rw [this, Real.sin_add_pi, Real.sin_arcsin (by linarith) (by linarith)]
  ring

lemma f_up {c : ℝ} (h1 : 1 / 144 < c) (h2 : c < 313 / 144) : f (1 - a c) = c := by
  unfold f
  have : 2 * π * (1 - a c) = -Real.arcsin (6 / 13 * (313 / 144 - c)) + 2 * π := by
    unfold a; field_simp; ring
  rw [this, Real.sin_add_two_pi, Real.sin_neg, Real.sin_arcsin (by linarith) (by linarith)]
  ring

/-- Exact ordered crossing times of `f` through the outer and inner annular levels
for `-1 / 12 < h < 1 / 12`. -/
theorem crossing_times (h : ℝ) (hl : -1 / 12 < h) (hu : h < 1 / 12) :
    ∃ t₁ t₂ t₃ t₄ : ℝ,
      1 / 2 < t₁ ∧ t₁ < t₂ ∧ t₂ < 3 / 4 ∧ 3 / 4 < t₃ ∧ t₃ < t₄ ∧ t₄ < 1 ∧
      f t₁ = h / 2 + 7 / 16 ∧ f t₂ = h / 2 + 3 / 8 ∧
      f t₃ = h / 2 + 3 / 8 ∧ f t₄ = h / 2 + 7 / 16 := by
  have c1l : 1 / 144 < h / 2 + 3 / 8 := by linarith
  have c1u : h / 2 + 3 / 8 < 313 / 144 := by linarith
  have c2l : 1 / 144 < h / 2 + 7 / 16 := by linarith
  have c2u : h / 2 + 7 / 16 < 313 / 144 := by linarith
  have hlt := a_strictAnti (c := h / 2 + 3 / 8) (d := h / 2 + 7 / 16) (by linarith) c1l c2u
  have p1 := a_pos c1u
  have p2 := a_pos c2u
  have q1 := a_lt c1l
  have q2 := a_lt c2l
  refine ⟨1 / 2 + a (h / 2 + 7 / 16), 1 / 2 + a (h / 2 + 3 / 8), 1 - a (h / 2 + 3 / 8),
    1 - a (h / 2 + 7 / 16), ?_, ?_, ?_, ?_, ?_, ?_, f_down c2l c2u, f_down c1l c1u,
    f_up c1l c1u, f_up c2l c2u⟩ <;> linarith

/-- `f` is strictly decreasing on `[1 / 2, 3 / 4]`, since `sin` is strictly decreasing on
`[π, 3π / 2]`. -/
lemma f_strictAntiOn : StrictAntiOn f (Set.Icc (1 / 2) (3 / 4)) := by
  intro x hx y hy hxy
  unfold f
  have key : ∀ t : ℝ, Real.sin (2 * π * t) = -Real.sin (2 * π * t - π) := by
    intro t; rw [Real.sin_sub_pi]; ring
  rw [key x, key y]
  have hpi := Real.pi_pos
  have hs : Real.sin (2 * π * x - π) < Real.sin (2 * π * y - π) := by
    apply Real.strictMonoOn_sin
    · constructor <;> nlinarith [hx.1, hx.2]
    · constructor <;> nlinarith [hy.1, hy.2]
    · nlinarith
  linarith

/-- `f` is strictly increasing on `[3 / 4, 1]`, since `sin` is strictly increasing on
`[3π / 2, 2π]`. -/
lemma f_strictMonoOn : StrictMonoOn f (Set.Icc (3 / 4) 1) := by
  intro x hx y hy hxy
  unfold f
  have key : ∀ t : ℝ, Real.sin (2 * π * t) = Real.sin (2 * π * t - 2 * π) := by
    intro t; rw [Real.sin_sub_two_pi]
  rw [key x, key y]
  have hpi := Real.pi_pos
  have hs : Real.sin (2 * π * x - 2 * π) < Real.sin (2 * π * y - 2 * π) := by
    apply Real.strictMonoOn_sin
    · constructor <;> nlinarith [hx.1, hx.2]
    · constructor <;> nlinarith [hy.1, hy.2]
    · nlinarith
  linarith

/-- On `[0, 1 / 2]` we have `sin (2πt) ≥ 0`, hence `f t ≥ 313 / 144`. -/
lemma f_ge_of_le_half {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 313 / 144 ≤ f t := by
  unfold f
  have hpi := Real.pi_pos
  have : 0 ≤ Real.sin (2 * π * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  linarith

/-- Crossing times of `f` through both annular boundaries, with the position of `f` relative
to both levels on each of the five resulting subintervals of `[0, 1]`. -/
theorem crossing_times_bands (h : ℝ) (hl : -1 / 12 < h) (hu : h < 1 / 12) :
    ∃ t₁ t₂ t₃ t₄ : ℝ,
      1 / 2 < t₁ ∧ t₁ < t₂ ∧ t₂ < 3 / 4 ∧ 3 / 4 < t₃ ∧ t₃ < t₄ ∧ t₄ < 1 ∧
      f t₁ = h / 2 + 7 / 16 ∧ f t₂ = h / 2 + 3 / 8 ∧
      f t₃ = h / 2 + 3 / 8 ∧ f t₄ = h / 2 + 7 / 16 ∧
      (∀ t ∈ Set.Icc 0 t₁, h / 2 + 7 / 16 ≤ f t) ∧
      (∀ t ∈ Set.Icc t₁ t₂, h / 2 + 3 / 8 ≤ f t ∧ f t ≤ h / 2 + 7 / 16) ∧
      (∀ t ∈ Set.Icc t₂ t₃, f t ≤ h / 2 + 3 / 8) ∧
      (∀ t ∈ Set.Icc t₃ t₄, h / 2 + 3 / 8 ≤ f t ∧ f t ≤ h / 2 + 7 / 16) ∧
      (∀ t ∈ Set.Icc t₄ 1, h / 2 + 7 / 16 ≤ f t) := by
  obtain ⟨t₁, t₂, t₃, t₄, h1, h12, h2, h3, h34, h4, e1, e2, e3, e4⟩ := crossing_times h hl hu
  have anti := f_strictAntiOn.antitoneOn
  have mono := f_strictMonoOn.monotoneOn
  refine ⟨t₁, t₂, t₃, t₄, h1, h12, h2, h3, h34, h4, e1, e2, e3, e4, ?_, ?_, ?_, ?_, ?_⟩
  · rintro t ⟨ht0, ht1⟩
    rcases le_or_gt t (1 / 2) with ht | ht
    · have := f_ge_of_le_half ht0 ht; linarith
    · rw [← e1]
      exact anti ⟨ht.le, by linarith⟩ ⟨h1.le, by linarith⟩ ht1
  · rintro t ⟨ht1, ht2⟩
    constructor
    · rw [← e2]; exact anti ⟨by linarith, by linarith⟩ ⟨by linarith, h2.le⟩ ht2
    · rw [← e1]; exact anti ⟨h1.le, by linarith⟩ ⟨by linarith, by linarith⟩ ht1
  · rintro t ⟨ht2, ht3⟩
    rcases le_or_gt t (3 / 4) with ht | ht
    · rw [← e2]; exact anti ⟨by linarith, h2.le⟩ ⟨by linarith, ht⟩ ht2
    · rw [← e3]; exact mono ⟨ht.le, by linarith⟩ ⟨h3.le, by linarith⟩ ht3
  · rintro t ⟨ht3, ht4⟩
    constructor
    · rw [← e3]; exact mono ⟨h3.le, by linarith⟩ ⟨by linarith, by linarith⟩ ht3
    · rw [← e4]; exact mono ⟨by linarith, by linarith⟩ ⟨by linarith, h4.le⟩ ht4
  · rintro t ⟨ht4, ht1⟩
    rw [← e4]; exact mono ⟨by linarith, h4.le⟩ ⟨by linarith, ht1⟩ ht4

end CrossingCircleTimes
