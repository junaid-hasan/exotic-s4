module

public import ExoticS4.Paper.Manifold.ProductBarPlaneCircle
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.Diffeomorph

/-! # Matching a finite self leg with its prescribed parametrization

A small circle in the self collar bounds a parametrized disk in the
plane. Apply the smooth disc theorem inside a ball of radius one third,
choosing the angular direction according to the determinant of the
parametrization (X l.649–656, 1619–1624).
-/

public noncomputable section

open Set Topology Filter Metric
open scoped Manifold ContDiff ComplexConjugate

namespace ExoticS4.KnotBar.ProductBar.Plane

open StandardMarking

private abbrev DiskEmbedding := TauCeti.SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ℂ ℂ

private theorem det_ne (f : DiskEmbedding) : (fderiv ℝ f 0).det ≠ 0 := by
  have h := (f.isLocalDiffeomorph rfl (by simp) 0).isInvertible_mfderiv (by simp)
  rw [mfderiv_eq_fderiv] at h
  exact fun he => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he)
    (LinearMap.ker_eq_bot.mpr h.injective)

private def reverse (f : DiskEmbedding) : DiskEmbedding :=
  f.transDiffeomorph Complex.conjCLE.toDiffeomorph

private theorem reverse_apply (f : DiskEmbedding) (z : ℂ) : reverse f z = conj (f z) := by
  rw [reverse, TauCeti.SmoothEmbedding.transDiffeomorph_apply]
  rfl

private theorem reverse_det (f : DiskEmbedding) :
    (fderiv ℝ (reverse f) 0).det = -(fderiv ℝ f 0).det := by
  have he : ⇑(reverse f) = Complex.conjCLE ∘ f := funext (reverse_apply f)
  rw [he, fderiv_comp _ (Complex.conjCLE.differentiableAt)
    (f.contMDiff.contDiff.differentiable (by simp) _), ContinuousLinearEquiv.fderiv]
  change LinearMap.det (Complex.conjAe.toLinearEquiv.toLinearMap.comp
    (fderiv ℝ f 0).toLinearMap) = _
  rw [LinearMap.det_comp, Complex.det_conjAe, neg_one_mul]

private theorem match_disk (f : DiskEmbedding) (hf : range f ⊆ ball (0 : ℂ) (1 / 3))
    (hf0 : f 0 = 0) :
    ∃ (ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (j : Bool), ψ 0 = 0 ∧
      (∀ z : ℂ, 1 / 3 ≤ ‖z‖ → ψ z = z) ∧
      ∀ u : Circle, ψ (f u) = (1 / 4 : ℂ) * (angle j u : ℂ) := by
  let g := radialDiskEmbedding (show (0 : ℝ) < 1 / 4 by norm_num)
    (show (1 : ℝ) / 4 < 1 / 3 by norm_num)
  have hg : range g ⊆ ball (0 : ℂ) (1 / 3) := by
    rintro _ ⟨z, rfl⟩
    exact mem_ball_zero_iff.mpr (radialDiskEmbedding_norm_lt _ _ _)
  have hd : 0 < (fderiv ℝ g 0).det := radialDiskEmbedding_det_pos _ _
  have he (u : Circle) : g u = (1 / 4 : ℂ) * (u : ℂ) := by
    simp [g, radialDiskEmbedding_circle]
  obtain ⟨G, j, hG, hG0, hdet, hGj⟩ : ∃ (G : DiskEmbedding) (j : Bool),
      range G ⊆ ball 0 (1 / 3) ∧ G 0 = 0 ∧
      0 < (fderiv ℝ f 0).det * (fderiv ℝ G 0).det ∧
      ∀ u : Circle, G u = (1 / 4 : ℂ) * (angle j u : ℂ) := by
    rcases lt_or_gt_of_ne (det_ne f) with hn | hp
    · refine ⟨reverse g, false, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨z, rfl⟩
        rw [reverse_apply, mem_ball_zero_iff, Complex.norm_conj]
        exact mem_ball_zero_iff.mp (hg (mem_range_self _))
      · simp [reverse_apply, g]
      · rw [reverse_det]
        exact mul_pos_of_neg_of_neg hn (neg_neg_of_pos hd)
      · intro u
        rw [reverse_apply, he, map_mul, angle_neg, Circle.coe_inv_eq_conj]
        rw [map_div₀, map_one, map_ofNat]
    · exact ⟨g, true, hg, radialDiskEmbedding_zero _ _, mul_pos hp hd, he⟩
  obtain ⟨ψ, K, _, sub, hfix, h0, heq⟩ :=
    exists_diskAdjustment_matching f G hf hG hf0 hG0 hdet (isCompact_sphere 0 1)
  exact ⟨ψ, j, h0, fun z hz => hfix _ (fun h => hz.not_gt (mem_ball_zero_iff.mp (sub h))),
    fun u => (heq _ u.property).trans (hGj u)⟩

private theorem small_disk {g : ℂ → ℂ} (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g 0)
    (h0 : g 0 = 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ f : DiskEmbedding, range f ⊆ ball 0 (1 / 3) ∧ f 0 = 0 ∧
      ∀ u : Circle, f u = g (radius t • (u : ℂ)) := by
  obtain ⟨e, he, _, heq⟩ := hg.exists_partialDiffeomorph_eqOn isOpen_univ (mem_univ _)
  have hsmall : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ e.source ∧ g w ∈ ball (0 : ℂ) (1 / 3) :=
    (e.open_source.eventually_mem he).and (hg.contMDiffAt.continuousAt.eventually
      (by rw [h0]; exact Metric.ball_mem_nhds _ (by norm_num)))
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff.mp hsmall
  filter_upwards [radius_tendsto.eventually (gt_mem_nhds hR)] with t ht
  let k := radialDiskEmbedding (radius_pos t) ht
  have hk (z) : k z ∈ e.source ∧ g (k z) ∈ ball (0 : ℂ) (1 / 3) :=
    h (by rw [dist_zero_right]; exact radialDiskEmbedding_norm_lt _ _ z)
  let f := k.transLocalDiffeomorph e (fun _ hx => e.isLocalDiffeomorphAt _ _ _ hx)
    e.toOpenPartialHomeomorph.isEmbedding_restrict
    (by rintro _ ⟨z, rfl⟩; exact (hk z).1)
  have hf (z) : f z = g (k z) := by
    exact (TauCeti.SmoothEmbedding.transLocalDiffeomorph_apply k e _ _ _ z).trans
      (heq (hk z).1).symm
  refine ⟨f, ?_, by rw [hf, radialDiskEmbedding_zero, h0], ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [hf]
    exact (hk z).2
  · intro u
    rw [hf, radialDiskEmbedding_circle]

/-- Given a smooth end germ, all sufficiently small levels can be matched
to the prescribed leg by a diffeomorphism supported in its puncture disk.
The angular sign is chosen by the disk orientation (X l.649–656). -/
theorem AtEnd.straighten {f : RoundedBoundary → ℂ} {b s : Bool} {z : ℂ}
    (h : AtEnd f b s z) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ (ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (j : Bool), ψ z = z ∧
      (∀ w : ℂ, 1 / 3 ≤ ‖w - z‖ → ψ w = w) ∧
      ∀ u : Circle, ψ (f (level b s u t)) = z + (1 / 4 : ℂ) * (angle j u : ℂ) := by
  have h' := h.comp ((shift z).symm.isLocalDiffeomorph _)
  change AtEnd (fun x => f x - z) b s (z - z) at h'
  rw [sub_self] at h'
  obtain ⟨g, hg, hg0, he⟩ := h'
  filter_upwards [he, small_disk hg hg0] with t he hf
  obtain ⟨F, hF, hF0, hFu⟩ := hf
  obtain ⟨ψ, j, h0, hfix, hj⟩ := match_disk F hF hF0
  refine ⟨(shift z).symm.trans (ψ.trans (shift z)), j, ?_, ?_, fun u => ?_⟩
  · change z + ψ (z - z) = z
    rw [sub_self, h0, add_zero]
  · intro w hw
    change z + ψ (w - z) = w
    rw [hfix _ hw, add_sub_cancel]
  · change z + ψ (f (level b s u t) - z) = _
    rw [he, ← hFu, hj]

end ExoticS4.KnotBar.ProductBar.Plane
