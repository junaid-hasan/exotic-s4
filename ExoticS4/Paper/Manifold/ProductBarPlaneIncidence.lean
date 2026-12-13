module

public import ExoticS4.Paper.Manifold.ProductBarPlaneGerms
public import ExoticS4.Paper.Manifold.ProductBarThetaSides
import all ExoticS4.Paper.Manifold.ProductBarThetaCollars
import all ExoticS4.Paper.Manifold.ProductBarThetaSides
import all ExoticS4.Paper.Manifold.ProductBarThetaSeparation

/-! # The punctures approached by the two components of the theta cut

We use the signed self levels in each component to approach the punctures
in the planar coordinate. In particular the negative side of the lower
self circle approaches infinity (X l.649–656, 1619–1624).
-/

public noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

open ThetaBand
open private thetaCut_eq from ExoticS4.Paper.Manifold.ProductBarThetaSeparation
open private positive_mem negative_mem from ExoticS4.Paper.Manifold.ProductBarThetaSides

theorem smooth_mem_cut (u : Circle) : smoothThetaCuff u ∈ cut := by
  have h (b) := disjoint_left.mp (smoothThetaCuff_disjoint_self b) (mem_range_self u)
  exact fun he => he.elim (h true) (h false)

theorem component_subset (i : Fin 2) : thetaComponent i ⊆ cut \ range smoothThetaCuff := by
  apply (connectedComponentIn_subset thetaCut _).trans
  rw [thetaCut_eq]
  exact fun _ h => ⟨fun h' => h (.inl h'), fun h' => h (.inr h')⟩

/-- Index of a self cuff in the theta marking (X l.1619–1624). -/
@[expose] def edge (b : Bool) : Fin 3 := if b then 0 else 1

/-- The component incident to each signed side of the lower self circle
(X l.1619–1624). -/
def component (s : Bool) : Fin 2 := (thetaSide_unique 1 s).choose.1

theorem side_component (s : Bool) : thetaSide (component s) 1 = s := by
  let p := (thetaSide_unique 1 s).choose
  have hr : p.2 = 1 := (thetaSide_unique 1 s).choose_spec.1.1
  have he : thetaSide p.1 p.2 = s := (thetaSide_unique 1 s).choose_spec.1.2
  rw [hr] at he
  exact he

theorem upper_side_ne : thetaSide (component true) 0 ≠ thetaSide (component false) 0 := by
  intro h
  have hne : component true ≠ component false := by
    intro he
    have hs := side_component true
    rw [he, side_component] at hs
    contradiction
  exact disjoint_left.mp (thetaComponent_pairwise hne)
    ((thetaSide_iff _ 0 _).mpr h) ((thetaSide_iff _ 0 _).mpr rfl)

private def depth (b : Bool) (t : ℝ) := thetaWidth b * (2 / Real.pi * Real.arctan t)

private theorem depth_pos (b) {t} (ht : 0 < t) : 0 < depth b t :=
  mul_pos (outerCollar_spec.1 _) (mul_pos (by positivity) (Real.arctan_pos.mpr ht))

private theorem depth_limit (b) : Tendsto (depth b) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc : Continuous (depth b) := by unfold depth; fun_prop
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h0 : depth b 0 = 0 := by simp [depth]
    simpa only [h0] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · exact eventually_mem_nhdsWithin.mono fun _ ht => depth_pos _ ht

private theorem level_component {i : Fin 2} {b s : Bool} (he : thetaSide i (edge b) = s)
    {t : ℝ} (ht : 0 < t) : level b s 1 (depth b t) ∈ thetaComponent i := by
  have h := (thetaSide_iff _ _ _).mpr he
  have hm : thetaCollar (edge b) (1, if s then t else -t) ∈ thetaComponent i := by
    cases s
    · exact negative_mem h _ (neg_neg_of_pos ht)
    · exact positive_mem h _ ht
  have e : thetaCollar (edge b) (1, if s then t else -t) = level b s 1 (depth b t) := by
    cases b <;> cases s <;> simp [thetaCollar, thetaAnnulus, edge, level,
      thinSelfCollar_apply, depth]
  rwa [e] at hm

theorem AtEnd.closure_component {f : RoundedBoundary → ℂ} {b s : Bool} {z : ℂ}
    (h : AtEnd f b s z) {i : Fin 2} (he : thetaSide i (edge b) = s) :
    z ∈ closure (f '' thetaComponent i) := by
  apply mem_closure_of_tendsto ((h.tendsto 1).comp (depth_limit b))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨_, level_component he ht, rfl⟩

theorem unbounded_lower (d : Coordinates) (R : ℝ) :
    ∃ z ∈ d.plane '' thetaComponent (component false), R < ‖z‖ := by
  have hu := (d.lower_infinite_end.tendsto 1).norm.comp (depth_limit false)
  let r := max R 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  have ht := hu.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < r⁻¹ by simp [hr]))
  obtain ⟨t, ht, he⟩ := (ht.and eventually_mem_nhdsWithin).exists
  let x := level false false 1 (depth false t)
  have hx : x ∈ cut := level_cut _ _ _ (depth_pos _ he)
  have hz : d.plane x ≠ 0 := by
    rw [d.plane_apply]
    exact (mem_region.mp (d.coord_map hx)).1
  refine ⟨d.plane x, ⟨x, level_component (side_component false) he, rfl⟩,
    (le_max_left R 1).trans_lt ?_⟩
  change ‖(d.plane x)⁻¹‖ < r⁻¹ at ht
  rwa [norm_inv, inv_lt_inv₀ (norm_pos_iff.mpr hz) hr] at ht

end ExoticS4.KnotBar.ProductBar.Plane
