module

public import ExoticS4.Paper.Manifold.ProductBarPlaneMotion
public import ExoticS4.Paper.Manifold.ProductBarPlaneIncidence

/-! # Position of the marked third circle relative to the four ends

Translate the puncture paired with the finite lower end to zero. Moving
one point in each of the two components then places the two remaining
finite punctures at reciprocal radii, on opposite sides of the annulus
containing the third circle (X l.1619–1624).
-/

public noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

open ThetaBand

/-- Side of the upper cuff in the component indexed by the side of the
lower cuff (X l.1619–1624). -/
def upperSign (s : Bool) := thetaSide (component s) 0

theorem upperSign_injective : Function.Injective upperSign := by
  intro b c h
  cases b <;> cases c
  · rfl
  · exact (upper_side_ne h.symm).elim
  · exact (upper_side_ne h).elim
  · rfl

theorem upperSign_surjective : Function.Surjective upperSign :=
  Finite.surjective_of_injective upperSign_injective

namespace Coordinates

variable (d : Coordinates)

/-- The two finite punctures of the upper sheet, in the order prescribed
by the lower sheet (X l.649–656, 1619–1624). -/
def upper (s : Bool) : ℂ := if upperSign s then d.k else 0

theorem upper_ne : d.upper false ≠ d.upper true := by
  have h : upperSign true ≠ upperSign false := upper_side_ne
  unfold upper
  cases he : upperSign true <;> cases hf : upperSign false <;>
    simp_all [d.hk.ne', (Complex.ofReal_ne_zero.mpr d.hk.ne').symm]

theorem low_ne (s : Bool) : d.upper s ≠ (d.k : ℂ)⁻¹ := by
  have hi := one_lt_inv₀ d.hk |>.mpr d.k_lt_one
  unfold upper
  split
  · exact fun e => (d.k_lt_one.trans hi).ne (by exact_mod_cast
      (show (d.k : ℂ) = ↑(d.k⁻¹) by rwa [Complex.ofReal_inv]))
  · exact (inv_ne_zero (Complex.ofReal_ne_zero.mpr d.hk.ne')).symm

theorem plane_mem {x} (hx : x ∈ cut) :
    d.plane x ≠ 0 ∧ d.plane x ≠ d.k ∧ d.plane x ≠ (d.k : ℂ)⁻¹ := by
  rw [d.plane_apply]
  exact mem_region.mp (d.coord_map hx)

theorem plane_ne_upper {x} (hx : x ∈ cut) (s : Bool) : d.plane x ≠ d.upper s := by
  unfold upper
  split
  · exact (d.plane_mem hx).2.1
  · exact (d.plane_mem hx).1

private def shifted (x : RoundedBoundary) := d.plane x - d.upper true

private theorem shifted_cont : ContinuousOn d.shifted cut :=
  (d.plane.toOpenPartialHomeomorph.continuousOn.mono d.plane_source.ge).sub
    continuousOn_const

private theorem shifted_inj : InjOn d.shifted cut :=
  fun _ hx _ hy h => d.plane.toOpenPartialHomeomorph.injOn
    (d.plane_source.symm ▸ hx) (d.plane_source.symm ▸ hy) (sub_left_inj.mp h)

private theorem shifted_upper (s) :
    d.upper s - d.upper true ∈ closure (d.shifted '' thetaComponent (component s)) := by
  have h : AtEnd d.shifted true (upperSign s) (d.upper s - d.upper true) :=
    (d.upper_end (upperSign s)).comp ((shift (d.upper true)).symm.isLocalDiffeomorph _)
  exact h.closure_component rfl

private theorem shifted_lower :
    (d.k : ℂ)⁻¹ - d.upper true ∈ closure (d.shifted '' thetaComponent (component true)) := by
  have h : AtEnd d.shifted false true ((d.k : ℂ)⁻¹ - d.upper true) :=
    d.lower_finite_end.comp ((shift (d.upper true)).symm.isLocalDiffeomorph _)
  exact h.closure_component (side_component true)

private theorem shifted_unbounded (R : ℝ) :
    ∃ z ∈ d.shifted '' thetaComponent (component false), R < ‖z‖ := by
  obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := unbounded_lower d (R + ‖d.upper true‖)
  exact ⟨d.shifted x, ⟨x, hx, rfl⟩,
    (lt_sub_iff_add_lt.mpr he).trans_le (norm_sub_norm_le _ _)⟩

/-- Given compatible planar coordinates, construct a diffeomorphism with
compact support fixing the translated third circle and normalizing the
other two finite punctures (X l.1619–1624). -/
theorem position :
    ∃ r : ℝ, 0 < r ∧ r < Real.exp (-2) ∧
      ∃ ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, ψ 0 = 0 ∧
        ψ ((d.k : ℂ)⁻¹ - d.upper true) = r ∧
        ψ (d.upper false - d.upper true) = (r : ℂ)⁻¹ ∧
        (∀ u, r < ‖ψ (d.plane (smoothThetaCuff u) - d.upper true)‖ ∧
          ‖ψ (d.plane (smoothThetaCuff u) - d.upper true)‖ < r⁻¹) ∧
        ∃ R : ℝ, ∀ z, R < ‖z‖ → ψ z = z := by
  let K := range (d.shifted ∘ smoothThetaCuff)
  let S (i) := d.shifted '' thetaComponent i
  have hk : IsCompact K := isCompact_range
    (d.shifted_cont.comp_continuous smoothThetaCuff.continuous smooth_mem_cut)
  have hc (i) : IsPreconnected (S i) :=
    isPreconnected_connectedComponentIn.image _ (d.shifted_cont.mono
      ((component_subset i).trans sdiff_subset))
  have hs (i) : S i ⊆ Kᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨u, hu⟩
    obtain ⟨hx', hn⟩ := component_subset i hx
    exact hn ⟨u, d.shifted_inj (smooth_mem_cut u) hx' hu⟩
  have hu (s) : d.upper s - d.upper true ∉ K := by
    rintro ⟨u, hu⟩
    exact d.plane_ne_upper (smooth_mem_cut u) s (sub_left_inj.mp hu)
  have hl : (d.k : ℂ)⁻¹ - d.upper true ∉ K := by
    rintro ⟨u, hu⟩
    exact (d.plane_mem (smooth_mem_cut u)).2.2 (sub_left_inj.mp hu)
  have h0 := d.shifted_upper true
  have h0' := hu true
  rw [sub_self] at h0 h0'
  obtain ⟨r, hr, hr', hK, ψ, hψ0, hψb, hψa, hψK, hψ⟩ :=
    move_punctures hk (hc _) (hs _) (hc _) (hs _) h0 h0' d.shifted_lower hl
      (d.shifted_upper false) (hu false) d.shifted_unbounded (sub_ne_zero.mpr d.upper_ne)
      (sub_ne_zero.mpr (d.low_ne true).symm) (mt sub_left_inj.mp (d.low_ne false))
  refine ⟨r, hr, hr', ψ, hψ0, hψb, hψa, fun u => ?_, hψ⟩
  have hm : d.plane (smoothThetaCuff u) - d.upper true ∈ K := ⟨u, rfl⟩
  rw [hψK hm]
  exact hK _ hm

end Coordinates
end ExoticS4.KnotBar.ProductBar.Plane
