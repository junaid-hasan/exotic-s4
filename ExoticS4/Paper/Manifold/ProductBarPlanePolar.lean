module

public import ExoticS4.Paper.Manifold.ProductBarPlaneBand
import all Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-! # Polar coordinates on the middle annulus of bar 45

The positive sheet is scaled by a constant and the negative sheet is
inverted after the same scaling. Both agree with exponential polar
coordinates near their respective cut levels (X l.649–656, 1619–1624).
-/

public noncomputable section

open Set Topology Filter TauCeti
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

/-- Keep the finite coordinate on the positive sheet and invert on the
negative sheet (X l.649–656). -/
@[expose] def side (b : Bool) (z : ℂ) : ℂ := if b then z else z⁻¹

@[simp] theorem side_true (z : ℂ) : side true z = z := rfl

@[simp] theorem side_false (z : ℂ) : side false z = z⁻¹ := rfl

@[simp] theorem side_side (b : Bool) (z : ℂ) : side b (side b z) = z := by
  cases b <;> simp

@[simp] theorem side_ne_zero {b : Bool} {z : ℂ} : side b z ≠ 0 ↔ z ≠ 0 := by
  cases b <;> simp

theorem side_injective (b : Bool) : Function.Injective (side b) :=
  Function.LeftInverse.injective (side_side b)

theorem side_local (b : Bool) {z : ℂ} (hz : z ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (side b) z := by
  have sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (side b) {0}ᶜ := by
    intro w hw
    cases b
    · exact (contDiffAt_id.inv (show w ≠ 0 from hw)).contMDiffAt.contMDiffWithinAt
    · exact contMDiff_id.contMDiffOn _ hw
  let e : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { toFun := side b
      invFun := side b
      source := {0}ᶜ
      target := {0}ᶜ
      map_source' := fun _ h => side_ne_zero.mpr h
      map_target' := fun _ h => side_ne_zero.mpr h
      left_inv' := fun z _ => side_side b z
      right_inv' := fun z _ => side_side b z
      open_source := isOpen_compl_singleton
      open_target := isOpen_compl_singleton
      contMDiffOn_toFun := sm
      contMDiffOn_invFun := sm }
  exact e.isLocalDiffeomorphAt _ _ _ hz

/-- Given a nonzero factor, rescale the planar coordinates (X l.649–656). -/
def scale (k : ℂ) (hk : k ≠ 0) : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun z := k * z
  invFun z := k⁻¹ * z
  left_inv _ := inv_mul_cancel_left₀ hk _
  right_inv _ := mul_inv_cancel_left₀ hk _
  contMDiff_toFun := contMDiff_const.mul contMDiff_id
  contMDiff_invFun := contMDiff_const.mul contMDiff_id

namespace Coordinates

variable (d : Coordinates)

attribute [local instance] finrank_real_complex_fact'

private abbrev cuffM := (𝓡 1).prod 𝓘(ℝ)
local notation "R" => openedExternalRadius

private def flipAxis : (Circle × ℝ) ≃ₘ⟮cuffM, cuffM⟯ (Circle × ℝ) where
  toFun p := (p.1⁻¹, -d.φ p.2)
  invFun p := (p.1⁻¹, d.φ.symm (-p.2))
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_fst.inv.prodMk (d.φ.contMDiff.comp contMDiff_snd).neg
  contMDiff_invFun := contMDiff_fst.inv.prodMk (d.φ.symm.contMDiff.comp contMDiff_snd.neg)

private def cylinder : (Circle × ℝ) ≃ₘ⟮cuffM, 𝓘(ℝ, ℂ)⟯ puncturedSpace ℂ :=
  d.flipAxis.trans (sphereProdRealDiffeomorph (V := ℂ) (n := 1))

/-- Given compatible annulus coordinates, construct polar coordinates with
radius decreasing towards the positive sheet (X l.649–656). -/
def polar (p : Circle × ℝ) := (d.cylinder p).val

theorem polar_apply (u : Circle) (s : ℝ) :
    d.polar (u, s) = Real.exp (-d.φ s) • (↑(u⁻¹) : ℂ) := by
  exact coe_sphereProdRealDiffeomorph_apply (u⁻¹, -d.φ s)

theorem polar_local (p : Circle × ℝ) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ d.polar p := by
  exact IsLocalDiffeomorphAt.comp (hf := d.cylinder.isLocalDiffeomorph p)
    (hg := isLocalDiffeomorph_subtype_val (d.cylinder p))

theorem polar_bij : BijOn d.polar univ {0}ᶜ := by
  refine ⟨fun p _ => mem_puncturedSpace.mp (d.cylinder p).property,
    (Subtype.val_injective.comp d.cylinder.injective).injOn, ?_⟩
  intro z hz
  exact ⟨d.cylinder.symm ⟨z, mem_puncturedSpace.mpr hz⟩, trivial,
    congrArg Subtype.val (d.cylinder.apply_symm_apply _)⟩

theorem polar_norm (p : Circle × ℝ) : ‖d.polar p‖ = Real.exp (-d.φ p.2) := by
  rcases p with ⟨u, t⟩
  rw [d.polar_apply, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem polar_range (p : Circle × ℝ) :
    |p.2| ≤ d.a ↔ ∀ b, Real.exp (-d.a) ≤ ‖side b (d.polar p)‖ := by
  simp only [Bool.forall_bool, side_false, side_true, norm_inv, d.polar_norm, ← Real.exp_neg,
    neg_neg, Real.exp_le_exp, neg_le_neg_iff, abs_le]
  rw [← d.fixed, ← d.odd, d.mono.le_iff_le, d.mono.le_iff_le, d.odd, d.fixed]

theorem match_polar (b : Bool) :
    ∀ᶠ t in 𝓝 d.a, ∀ u : Circle,
      side b (d.k * d.p b (waist b u t)) =
        d.polar ((if b then u else u⁻¹), if b then t else -t) := by
  filter_upwards [d.match_radius, Ioi_mem_nhds d.ha, Iio_mem_nhds d.small] with t he ht hε
  intro u
  have he' : 2 * (R t • (u : ℂ)) = d.k * (Real.exp (d.φ t) : ℂ) * (u : ℂ) := by
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, he,
      Complex.ofReal_mul]
  rw [d.radial b u t ht hε, he', d.polar_apply]
  have hk := d.hk.ne'
  have h0 : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, side_false, d.odd, inv_inv, neg_neg,
      Complex.real_smul]
    field_simp
  · simp only [↓reduceIte, side_true, Real.exp_neg, Complex.real_smul, Complex.ofReal_inv,
      Circle.coe_inv]
    field_simp

end Coordinates
end ExoticS4.KnotBar.ProductBar.Plane
