module

public import ExoticS4.Paper.Manifold.ProductBarPlaneSelf
import all ExoticS4.Paper.Manifold.ProductBarPantsLegs
import all ExoticS4.Paper.Manifold.ProductBarPlaneSelf

import all ExoticS4.Paper.Manifold.ProductBarPlanePolar
/-! # Smooth disk germs at the four punctures of the twice-cut product bar

The same radial parameter serves on both sides of each cut circle. The
Möbius formulas extend to local diffeomorphisms at the punctures, using
the reciprocal coordinate at infinity (X l.649–656, 1619–1624).
-/

public noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

open private selfCollarAngle selfCollarAxial
  from ExoticS4.Paper.Manifold.ProductBarPantsLegs

/-- A smooth coordinate at an end, in the parametrization of the self
collar (X l.649–656). -/
@[expose] def AtEnd (f : RoundedBoundary → ℂ) (b s : Bool) (z : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g 0 ∧ g 0 = z ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u : Circle, f (level b s u t) = g (radius t • (u : ℂ))

namespace AtEnd

variable {f : RoundedBoundary → ℂ} {b s : Bool} {z : ℂ}

theorem eventually (h : AtEnd f b s z) {P : ℂ → Prop} (hp : ∀ᶠ w in 𝓝 z, P w) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u, P (f (level b s u t)) := by
  obtain ⟨g, hg, rfl, he⟩ := h
  filter_upwards [he, radius_eventually (hg.contMDiffAt.continuousAt.eventually hp)]
    with t ht h
  intro u
  rw [ht u]
  exact h u

theorem tendsto (h : AtEnd f b s z) (u : Circle) :
    Tendsto (fun t => f (level b s u t)) (𝓝[>] 0) (𝓝 z) := by
  intro S hs
  exact (h.eventually (P := fun w => w ∈ S) hs).mono fun _ he => he u

theorem comp (h : AtEnd f b s z) {g : ℂ → ℂ}
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z) :
    AtEnd (g ∘ f) b s (g z) := by
  obtain ⟨a, ha, rfl, e⟩ := h
  refine ⟨g ∘ a, IsLocalDiffeomorphAt.comp (hf := ha) (hg := hg), rfl, ?_⟩
  exact e.mono fun t ht u => congrArg g (ht u)

theorem congr (h : AtEnd f b s z) {f' : RoundedBoundary → ℂ}
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u, f' (level b s u t) = f (level b s u t)) :
    AtEnd f' b s z := by
  obtain ⟨a, ha, rfl, e⟩ := h
  exact ⟨a, ha, rfl, (he.and e).mono fun _ ht u => (ht.1 u).trans (ht.2 u)⟩

theorem inv (h : AtEnd f b s z) (hz : z ≠ 0) :
    AtEnd (fun x => (f x)⁻¹) b s z⁻¹ := h.comp (side_local false hz)

end AtEnd

/-- Translation of a marked puncture to or from zero (X l.649–656). -/
@[expose] def shift (z : ℂ) : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun w := z + w
  invFun w := w - z
  left_inv _ := add_sub_cancel_left _ _
  right_inv _ := add_sub_cancel _ _
  contMDiff_toFun := contMDiff_const.add contMDiff_id
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

@[simp] theorem shift_apply (z w : ℂ) : shift z w = z + w := rfl

/-- Reflection through the midpoint of the finite punctures (X l.649–656). -/
@[expose] def reflect : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun w := 1 - w
  invFun w := 1 - w
  left_inv _ := sub_sub_cancel _ _
  right_inv _ := sub_sub_cancel _ _
  contMDiff_toFun := contMDiff_const.sub contMDiff_id
  contMDiff_invFun := contMDiff_const.sub contMDiff_id

private def disk (s : Bool) (w : ℂ) := if s then (1 + w)⁻¹ else 1 - (1 + w)⁻¹

private theorem disk_local (s) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (disk s) 0 := by
  have h := IsLocalDiffeomorphAt.comp (hf := (shift 1).isLocalDiffeomorph 0)
    (hg := side_local false (by simp))
  cases s
  · exact IsLocalDiffeomorphAt.comp (hf := h) (hg := reflect.isLocalDiffeomorph _)
  · exact h

private theorem axial_neg (t) : selfCollarAxial (-t) = -selfCollarAxial t := by
  have he : selfCollarAngle (-t) = -selfCollarAngle t := by
    simp [selfCollarAngle, externalHeightDiffeomorph_val, neg_div]
  simp [selfCollarAxial, he, neg_div]

private theorem level_chart (b s : Bool) (u : Circle) {t : ℝ} (ht : 0 < t)
    (hne : 1 + radius t • (u : ℂ) ≠ 0) :
    roundedPantsChart b (level b s u t) = disk s (radius t • (u : ℂ)) := by
  cases s
  · rw [level, roundedPantsChart_self_apply _ _ _ (by simpa using ht.ne')]
    simp only [Bool.false_eq_true, ↓reduceIte, axial_neg, Real.exp_neg, disk]
    change (1 - (radius t)⁻¹ • (-(u : ℂ)⁻¹))⁻¹ = _
    rw [Complex.real_smul, Complex.ofReal_inv, mul_neg, sub_neg_eq_add,
      ← mul_inv, ← Complex.real_smul]
    have hn : radius t • (u : ℂ) ≠ 0 := smul_ne_zero (radius_pos t).ne' (Circle.coe_ne_zero _)
    generalize radius t • (u : ℂ) = w at *
    have he : 1 + w⁻¹ = (1 + w) / w := by field_simp; ring
    rw [he, inv_div]
    field_simp
    ring
  · rw [level, roundedPantsChart_self_apply _ _ _ (by simpa using ht.ne')]
    simp [disk, radius]

private theorem p_end (d : Coordinates) (b s : Bool) :
    AtEnd (d.p b) b s (if s then 1 else 0) := by
  have hsmall : ‖disk s 0‖ < 3 / 2 := by cases s <;> norm_num [disk]
  have ha : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + w ≠ 0 :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (eventually_ne_nhds (by simp))
  have hb : ∀ᶠ w in 𝓝 (0 : ℂ), ‖disk s w‖ < 3 / 2 :=
    (disk_local s).contMDiffAt.continuousAt.norm.eventually (gt_mem_nhds hsmall)
  refine ⟨disk s, disk_local s, by cases s <;> simp [disk], ?_⟩
  filter_upwards [self_mem_nhdsWithin, radius_eventually (ha.and hb)] with t ht h
  intro u
  have he := level_chart b s u ht (h u).1
  exact (d.finite b _ (level_mem b s u ht) (he.symm ▸ (h u).2.le)).trans he

namespace Coordinates

variable (d : Coordinates)

private theorem plane_end (b s : Bool) :
    AtEnd (fun x => side b (d.plane x)) b s (if s then d.k else (0 : ℂ)) := by
  have h := (p_end d b s).comp
    ((scale d.k (Complex.ofReal_ne_zero.mpr d.hk.ne')).isLocalDiffeomorph _)
  change AtEnd (fun x => (d.k : ℂ) * d.p b x) b s (d.k * if s then 1 else 0) at h
  rw [mul_ite, mul_one, mul_zero] at h
  apply h.congr
  filter_upwards [self_mem_nhdsWithin] with t ht
  intro u
  rw [d.plane_apply, d.coord_sheet (level_mem b s u ht) (level_outside d b s u t), side_side]

theorem upper_end (s : Bool) :
    AtEnd d.plane true s (if s then d.k else (0 : ℂ)) := d.plane_end true s

theorem lower_finite_end :
    AtEnd d.plane false true (d.k : ℂ)⁻¹ := by
  simpa using (d.plane_end false true).inv
    (by simp [d.hk.ne'])

theorem lower_infinite_end :
    AtEnd (fun x => (d.plane x)⁻¹) false false 0 := d.plane_end false false

end Coordinates
end ExoticS4.KnotBar.ProductBar.Plane
