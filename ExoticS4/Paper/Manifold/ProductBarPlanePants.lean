module

public import ExoticS4.Paper.Manifold.ProductBarPlaneAnnulus
import all ExoticS4.Paper.Manifold.ProductBarPlaneCircle

/-! # Complementary pairs of pants in bar 45

The two sides of the round cuff are the preimages of the open unit disk
under the coordinate and its reciprocal. Each is diffeomorphic to the
twice-punctured plane with the specified ends (X l.649–656, 1619–1624).
-/

public noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane.MarkedPlane

variable (m : MarkedPlane)

/-- The two open pants, indexed by the side of the lower self circle
(X l.1619–1624). -/
def piece (i : Bool) := {x ∈ cut | ‖side i (m.p x)‖ < 1}

theorem mem_piece {x : RoundedBoundary} {i} :
    x ∈ m.piece i ↔ x ∈ cut ∧ ‖side i (m.p x)‖ < 1 := Iff.rfl

theorem plane_range {x} (hx : x ∈ cut) : m.p x ∈ region m.r := by
  rw [← m.target]
  exact m.p.map_source (m.source.symm ▸ hx)

private theorem local_side (i) {x} (hx : x ∈ cut) :
    IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (side i ∘ m.p) x :=
  IsLocalDiffeomorphAt.comp (hf := m.p.isLocalDiffeomorphAt _ _ _ (m.source.symm ▸ hx))
    (hg := side_local i (mem_region.mp (m.plane_range hx)).1)

theorem piece_open (i) : IsOpen (m.piece i) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, hy⟩
  exact Filter.inter_mem (cut_open.mem_nhds hx)
    ((m.local_side i hx).contMDiffAt.continuousAt.norm (gt_mem_nhds hy))

theorem piece_disjoint : Disjoint (m.piece true) (m.piece false) := by
  refine disjoint_left.mpr ?_
  rintro x ⟨hx, hp⟩ ⟨_, hn⟩
  have h := norm_pos_iff.mpr (mem_region.mp (m.plane_range hx)).1
  rw [side_false, norm_inv, inv_lt_one₀ h] at hn
  exact hn.not_ge hp.le

theorem piece_union (o) :
    m.piece true ∪ m.piece false = cut \ range (m.unitCuff.comp (angle o)) := by
  ext x
  by_cases hx : x ∈ cut
  · have hp := norm_pos_iff.mpr (mem_region.mp (m.plane_range hx)).1
    have he : x ∈ range (m.unitCuff.comp (angle o)) ↔ ‖m.p x‖ = 1 := by
      constructor
      · rintro ⟨u, rfl⟩
        exact (congrArg norm (m.p.right_inv (m.unit_mem (angle o u)))).trans (Circle.norm_coe _)
      · intro h
        let u : Circle := ⟨m.p x, mem_sphere_zero_iff_norm.mpr h⟩
        refine ⟨angle o u, ?_⟩
        rw [ContinuousMap.comp_apply, angle_angle]
        exact m.p.left_inv (m.source.symm ▸ hx)
    simp only [mem_union, mem_piece, hx, true_and, side_true, side_false, norm_inv,
      inv_lt_one₀ hp, mem_sdiff, he]
    exact ne_iff_lt_or_gt.symm
  · simp only [mem_union, mem_piece, mem_sdiff, hx, false_and, or_false]

private theorem mem_disk_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (i : Bool) :
    z ∈ region m.r ↔ ∀ b, z ≠ point m.r i b := by
  have hh := (mem_ball_zero_iff.mp hz).trans m.one_mem.2
  have he : z ≠ (m.r : ℂ)⁻¹ := fun e => hh.ne (by rw [e, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg m.pos.le])
  rw [mem_region]
  cases i <;> simp [he, point, Bool.forall_bool, and_comm]

namespace LegDisk

variable {m} {t : ℝ} {i : Bool} (l : LegDisk m t i)

private theorem mem_source {x} (hx : x ∈ m.piece i) : side i (m.p x) ∈ l.e.source := by
  rw [l.source, mem_ball_zero_iff]
  exact hx.2

private theorem local_pants : IsLocalDiffeomorphOn (𝓡 2) 𝓘(ℝ, ℂ) ∞
    (l.e ∘ (side i ∘ m.p)) (m.piece i) := by
  rintro ⟨x, hx⟩
  exact IsLocalDiffeomorphAt.comp (hf := m.local_side _ hx.1)
    (hg := l.e.isLocalDiffeomorphAt _ _ _ (l.mem_source hx))

private theorem inj_pants : InjOn (l.e ∘ (side i ∘ m.p)) (m.piece i) := by
  intro x hx y hy he
  have h := l.e.toOpenPartialHomeomorph.injOn (l.mem_source hx) (l.mem_source hy) he
  exact m.p.toOpenPartialHomeomorph.injOn (m.source.symm ▸ hx.1) (m.source.symm ▸ hy.1)
    (side_injective i h)

private theorem pants_iff {z : ℂ} (hz : z ∈ l.e.source) :
    l.e z ∈ PantsShear.pants ↔ z ∈ region m.r := by
  rw [m.mem_disk_iff (l.source ▸ hz) i]
  have he (b : Bool) : l.e z ≠ label b ↔ z ≠ point m.r i b := by
    rw [← l.points]
    exact not_congr ⟨l.e.toOpenPartialHomeomorph.injOn hz
      (l.source.symm ▸ m.point_mem i b), congrArg _⟩
  change (l.e z ≠ label true ∧ l.e z ≠ label false) ↔ _
  rw [he, he, Bool.forall_bool, and_comm]

private theorem image_pants :
    (l.e ∘ (side i ∘ m.p)) '' m.piece i = PantsShear.pants := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (l.pants_iff (l.mem_source hx)).mpr
      ((side_region i).mpr (m.plane_range hx.1))
  · intro z hz
    have ht : z ∈ l.e.target := by rw [l.target]; trivial
    let y := l.e.symm z
    have hy : y ∈ l.e.source := l.e.map_target ht
    have he : l.e y = z := l.e.right_inv ht
    have hr := (l.pants_iff hy).mp (he.symm ▸ hz)
    have hp : side i y ∈ m.p.target := m.target.symm ▸ (side_region i).mpr hr
    let x := m.p.symm (side i y)
    have hx : x ∈ cut := m.source ▸ m.p.map_target hp
    have he' : side i (m.p x) = y := by
      rw [show m.p x = _ from m.p.right_inv hp, side_side]
    refine ⟨x, ⟨hx, ?_⟩, ?_⟩
    · rw [he']
      exact mem_ball_zero_iff.mp (l.source ▸ hy)
    · exact (congrArg l.e he').trans he

local instance : Nonempty RoundedBoundary := ⟨selfCuff true 1⟩

/-- Given a disk parametrization matching the three legs, construct the
normalized parametrization of its open pair of pants
(X l.649–656, 1619–1624). -/
def pants : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) RoundedBoundary ℂ ∞ :=
  l.local_pants.partialDiffeomorphOfInjOn (m.piece_open i) l.inj_pants

theorem pants_source : l.pants.source = m.piece i := by simp [pants]

theorem pants_target : l.pants.target = PantsShear.pants := by
  simp only [pants, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target, l.image_pants]

theorem pants_apply (x) : l.pants x = l.e (side i (m.p x)) := by simp [pants]

end LegDisk
end ExoticS4.KnotBar.ProductBar.Plane.MarkedPlane
