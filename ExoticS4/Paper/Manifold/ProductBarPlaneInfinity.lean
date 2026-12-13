module

public import ExoticS4.Paper.Manifold.ProductBarPlaneGerms
import all ExoticS4.Paper.Manifold.ProductBarPlanePolar

/-! # Changes of planar coordinates at infinity

Translating one finite puncture to zero and applying a compactly supported
diffeomorphism still gives a smooth germ in the reciprocal coordinate at
the infinite end of the lower sheet (X l.649–656, 1619–1624).
-/

public noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

namespace AtEnd

variable {f : RoundedBoundary → ℂ} {b s : Bool}

private theorem large (h : AtEnd (fun x => (f x)⁻¹) b s 0)
    (hf : ∀ x ∈ cut, f x ≠ 0) (R : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u, R < ‖f (level b s u t)‖ := by
  let r := max R 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < r⁻¹ := continuous_norm.continuousAt.eventually
    (gt_mem_nhds (by simp [hr]))
  filter_upwards [h.eventually hs, self_mem_nhdsWithin] with t ht ht'
  intro u
  have hu := ht u
  rw [norm_inv, inv_lt_inv₀ (norm_pos_iff.mpr (hf _ (level_cut b s u ht'))) hr] at hu
  exact (le_max_left _ _).trans_lt hu

theorem compact_change (h : AtEnd (fun x => (f x)⁻¹) b s 0)
    (hf : ∀ x ∈ cut, f x ≠ 0) {ψ : ℂ → ℂ} {R : ℝ} (he : ∀ z, R < ‖z‖ → ψ z = z) :
    AtEnd (fun x => (ψ (f x))⁻¹) b s 0 :=
  h.congr ((h.large hf R).mono fun _ ht u => congrArg Inv.inv (he _ (ht u)))

theorem translate (h : AtEnd (fun x => (f x)⁻¹) b s 0) {a : ℂ}
    (hf : ∀ x ∈ cut, f x ≠ 0) (ha : ∀ x ∈ cut, f x ≠ a) :
    AtEnd (fun x => (f x - a)⁻¹) b s 0 := by
  by_cases h0 : a = 0
  · simpa [h0] using h
  have h1 : AtEnd (fun x => a * (f x)⁻¹) b s 0 := by
    have e := h.comp ((scale a h0).isLocalDiffeomorph _)
    change AtEnd (fun x => a * (f x)⁻¹) b s (a * 0) at e
    rwa [mul_zero] at e
  have h2 : AtEnd (fun x => 1 - a * (f x)⁻¹) b s 1 := by
    have e := h1.comp (reflect.isLocalDiffeomorph _)
    change AtEnd (fun x => 1 - a * (f x)⁻¹) b s (1 - 0) at e
    rwa [sub_zero] at e
  have h3 : AtEnd (fun x => (1 - a * (f x)⁻¹)⁻¹ - 1) b s 0 := by
    have e := (h2.inv one_ne_zero).comp ((shift 1).symm.isLocalDiffeomorph _)
    change AtEnd (fun x => (1 - a * (f x)⁻¹)⁻¹ - 1) b s (1⁻¹ - 1) at e
    rwa [inv_one, sub_self] at e
  have h4 := h3.comp ((scale a⁻¹ (inv_ne_zero h0)).isLocalDiffeomorph _)
  change AtEnd (fun x => a⁻¹ * ((1 - a * (f x)⁻¹)⁻¹ - 1)) b s (a⁻¹ * 0) at h4
  rw [mul_zero] at h4
  apply h4.congr
  filter_upwards [self_mem_nhdsWithin] with t ht
  intro u
  let x := level b s u t
  have hx := level_cut b s u ht
  have hne := hf x hx
  have hn := sub_ne_zero.mpr (ha x hx)
  change (f x - a)⁻¹ = a⁻¹ * ((1 - a * (f x)⁻¹)⁻¹ - 1)
  have he : 1 - a * (f x)⁻¹ = (f x - a) / f x := by field_simp
  rw [he, inv_div]
  field_simp
  ring

end AtEnd
end ExoticS4.KnotBar.ProductBar.Plane
