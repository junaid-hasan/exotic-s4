import ExoticS4.Paper.Manifold.SatelliteRadialCollar
import ExoticS4.Paper.Manifold.SatelliteRadialAngleSlopes

/-!
# The end-pants radial profile on the real angle parameter

For `w = Circle.exp θ` the rim distance `RadialCollar.rimRadius b w` and the chord slope
`RadialCollar.chord b w` are the smooth functions `RadialAngle.rim b θ` and
`RadialAngle.slopeB b θ` of `SatelliteRadialAngleSlopes`, so `EndPantsAnnuli.outerRadius b w`
is `outerSlopeRadius b θ` and the collar profile `RadialCollar.profile cutoff b w` is
`RadialAngle.radius b θ` (X l.652–656, 864–883).  Consequently:

* `(θ, t) ↦ profile cutoff b (Circle.exp θ) t` is smooth jointly for `t < 1`;
* its inverse `(θ, r) ↦ radiusInv b θ r` is smooth jointly on
  `1/4 < r < outerRadius b (Circle.exp θ)`;
* for `t ≤ 1/3` the profile is exactly `1/4 + t/8`, and for `r ≤ 1/4 + 1/24` the inverse is
  exactly `8 (r - 1/4)`;
* for `t ∈ [0,1]` the point `ray b (Circle.exp θ) (radius b θ t)` lies in the closed radius-two
  disk and the closed half-plane of the strand.

These are statements about one end-pants half on the open collar; nothing is claimed at `t = 1`
or about smoothness of the glued pants.
-/

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace EndPantsAnnuli
namespace RadialAngle

open SmoothRadialModel RadialCollar

theorem rimRadius_exp (b : Bool) (θ : ℝ) : rimRadius b (Circle.exp θ) = rim b θ :=
  (rim_eq_re b θ).symm

theorem chord_exp (b : Bool) (θ : ℝ) : chord b (Circle.exp θ) = slopeB b θ :=
  (slopeB_eq_re b θ).symm

theorem outerRadius_exp (b : Bool) (θ : ℝ) :
    outerRadius b (Circle.exp θ) = outerSlopeRadius b θ := by
  simp only [outerRadius_eq, rimRadius_exp, chord_exp, outerSlopeRadius, slopeA]

theorem profile_exp (b : Bool) (θ : ℝ) :
    RadialCollar.profile cutoff b (Circle.exp θ) = radius b θ := by
  funext t
  simp only [RadialCollar.profile, radius, slopeA, rimRadius_exp, chord_exp]

/-- **Joint smoothness of the end-pants radius** in the angle and the collar parameter. -/
theorem contDiffAt_profile_exp {n : ℕ∞} (b : Bool) {θ t : ℝ} (ht : t < 1) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => RadialCollar.profile cutoff b (Circle.exp p.1) p.2)
      (θ, t) := by
  have h : (fun p : ℝ × ℝ => RadialCollar.profile cutoff b (Circle.exp p.1) p.2) =
      fun p => radius b p.1 p.2 := funext fun p => by rw [profile_exp]
  rw [h]
  exact contDiffAt_radius b ht

/-- **Joint smoothness of the inverse end-pants radius** in the angle and the radius, at every
point with `1/4 < r < outerRadius b (Circle.exp θ)`. -/
theorem contDiffAt_radiusInv_exp {n : ℕ∞} (b : Bool) {θ r : ℝ}
    (hr : r ∈ Set.Ioo (1 / 4 : ℝ) (outerRadius b (Circle.exp θ))) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => radiusInv b p.1 p.2) (θ, r) :=
  contDiffAt_radiusInv b ⟨hr.1, by rw [← outerRadius_exp]; exact hr.2⟩

theorem contDiffOn_radiusInv_exp {n : ℕ∞} (b : Bool) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => radiusInv b p.1 p.2)
      {p | 1 / 4 < p.2 ∧ p.2 < outerRadius b (Circle.exp p.1)} :=
  fun p hp => (contDiffAt_radiusInv_exp (θ := p.1) (r := p.2) b hp).contDiffWithinAt

/-- The inverse undoes the end-pants profile on `[0,1]`. -/
theorem radiusInv_profile_exp (b : Bool) (θ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    radiusInv b θ (RadialCollar.profile cutoff b (Circle.exp θ) t) = t := by
  rw [profile_exp]; exact radiusInv_radius b θ ht

/-- Sector containment for the angle-dependent profile. -/
theorem radius_mem_sector (b : Bool) (θ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖ray b (Circle.exp θ) (radius b θ t)‖ ≤ 2 ∧ inHalf b (ray b (Circle.exp θ) (radius b θ t)) :=
  sector_contained b _ (by linarith [(radius_mem_Icc b θ ht).1])
    (by rw [outerRadius_exp]; exact (radius_mem_Icc b θ ht).2)

end RadialAngle
end EndPantsAnnuli
end ExoticS4.KnotBar.Satellite.MarkedSatellite
