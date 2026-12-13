module

public import ExoticS4.Paper.Manifold.ProductBarPlaneGerms
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Configuration
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-! # Moving the punctures while fixing the third circle

One of the remaining finite punctures can be moved into a small disk
about zero, the other outside a large disk. We use compactly supported
diffeomorphisms of the complement of the third circle, so its free
homotopy class is retained (X l.1619–1624).
-/

public noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

private theorem move_point {K F : Set ℂ} (hk : IsClosed K) (hf : F.Finite)
    {x y : ℂ} (hy : y ∈ connectedComponentIn Kᶜ x) (hxF : x ∉ F) (hyF : y ∉ F) :
    ∃ ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, ψ x = y ∧ EqOn ψ id K ∧ EqOn ψ id F ∧
      ∃ R : ℝ, ∀ z, R < ‖z‖ → ψ z = z := by
  have hx : x ∈ connectedComponentIn Kᶜ x :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_, hy⟩)
  have ho := hk.isOpen_compl.connectedComponentIn (x := x)
  obtain ⟨Φ, L, hL, sub, hΦL, hΦ⟩ :=
    TauCeti.exists_diffeotopy_final_apply_eq_of_isPreconnected
      (I := 𝓘(ℝ, ℂ)) (m := ⊤) (n := ⊤) (by simp) le_top (ho.sdiff hf.isClosed)
      (TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
        (E := ℂ) (by simp [Complex.rank_real_complex]) ho isPreconnected_connectedComponentIn
        hf.isClosed hf.isDiscrete) ⟨hx, hxF⟩ ⟨hy, hyF⟩
  have fix (z) (hz : z ∉ L) : Φ.final z = z := by
    rw [TauCeti.Diffeotopy.final_apply]
    exact hΦL 1 hz
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  exact ⟨Φ.final, hΦ,
    fun z hz => fix z (fun h => connectedComponentIn_subset _ _ (sub h).1 hz),
    fun z hz => fix z (fun h => (sub h).2 hz),
    R, fun z hz => fix z (fun h => hz.not_ge (mem_closedBall_zero_iff.mp (hR h)))⟩

private theorem closure_component {S K : Set ℂ} (hs : IsPreconnected S) (h : S ⊆ Kᶜ)
    {x y : ℂ} (hx : x ∈ closure S) (hx' : x ∉ K) (hy : y ∈ closure S) (hy' : y ∉ K) :
    y ∈ connectedComponentIn Kᶜ x := by
  have hc : IsPreconnected (closure S ∩ Kᶜ) :=
    hs.subset_closure (subset_inter subset_closure h) inter_subset_left
  exact hc.subset_connectedComponentIn ⟨hx, hx'⟩ inter_subset_right ⟨hy, hy'⟩

private theorem exterior_component {K T : Set ℂ} {A : ℂ}
    (ht : IsPreconnected T) (hsub : T ⊆ Kᶜ) (ha : A ∈ closure T) (ha' : A ∉ K)
    (hu : ∀ R : ℝ, ∃ z ∈ T, R < ‖z‖) {r : ℝ} (hr : K ⊆ closedBall 0 r) :
    (closedBall 0 r)ᶜ ⊆ connectedComponentIn Kᶜ A := by
  obtain ⟨z, hz, hz'⟩ := hu r
  rw [connectedComponentIn_eq (closure_component ht hsub ha ha' (subset_closure hz) (hsub hz))]
  have hd : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  exact (TauCeti.isPreconnected_compl_closedBall hd 0 r).subset_connectedComponentIn
    (fun h => hz'.not_ge (mem_closedBall_zero_iff.mp h)) (compl_subset_compl.mpr hr)

/-- Given two punctures approachable in the component of zero and another
finite puncture approachable in the unbounded component, normalize their
positions while fixing zero and the marked circle (X l.1619–1624). -/
theorem move_punctures {K S T : Set ℂ} {A B : ℂ} (hk : IsCompact K)
    (hs : IsPreconnected S) (hs' : S ⊆ Kᶜ) (ht : IsPreconnected T) (ht' : T ⊆ Kᶜ)
    (h0 : (0 : ℂ) ∈ closure S) (h0' : (0 : ℂ) ∉ K)
    (hb : B ∈ closure S) (hb' : B ∉ K) (ha : A ∈ closure T) (ha' : A ∉ K)
    (hu : ∀ R : ℝ, ∃ z ∈ T, R < ‖z‖)
    (ha0 : A ≠ 0) (hb0 : B ≠ 0) (hab : A ≠ B) :
    ∃ d : ℝ, 0 < d ∧ d < Real.exp (-2) ∧
      (∀ z ∈ K, d < ‖z‖ ∧ ‖z‖ < d⁻¹) ∧
      ∃ ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, ψ 0 = 0 ∧ ψ B = d ∧
        ψ A = (d : ℂ)⁻¹ ∧ EqOn ψ id K ∧ ∃ R : ℝ, ∀ z, R < ‖z‖ → ψ z = z := by
  obtain ⟨r, hr, hK⟩ := hk.isBounded.subset_closedBall_lt (max 1 ‖B‖) 0
  have hr1 := (le_max_left _ _).trans_lt hr
  have hrB := (le_max_right _ _).trans_lt hr
  have h0B := closure_component hs hs' hb hb' h0 h0'
  obtain ⟨ε, he, hε⟩ := Metric.isOpen_iff.mp hk.isClosed.isOpen_compl.connectedComponentIn 0 h0B
  have hr0 : 0 < r := zero_lt_one.trans hr1
  obtain ⟨d, hd, hd'⟩ := exists_between
    (lt_min (lt_min he (inv_pos.mpr hr0)) (Real.exp_pos (-2)))
  simp only [lt_min_iff] at hd'
  have hdr := (lt_inv_comm₀ hd hr0).mp hd'.1.2
  have norm : ‖(d : ℂ)‖ = d := by simp [abs_of_pos hd]
  have hi : ‖(d : ℂ)⁻¹‖ = d⁻¹ := by rw [norm_inv, norm]
  have hB : B ≠ (d : ℂ)⁻¹ := fun e => (hrB.trans hdr).ne ((congrArg (fun z : ℂ => ‖z‖) e).trans hi)
  have hd1 := hd'.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have hdne : (d : ℂ) ≠ (d : ℂ)⁻¹ :=
    fun e => (hd1.trans (hr1.trans hdr)).ne
      (norm.symm.trans ((congrArg (fun z : ℂ => ‖z‖) e).trans hi))
  have hi' : (d : ℂ)⁻¹ ∈ (closedBall 0 r)ᶜ :=
    fun h => hdr.not_ge (hi ▸ mem_closedBall_zero_iff.mp h)
  obtain ⟨φ, hφ, hφK, hφF, R, hR⟩ := move_point hk.isClosed (F := {0, B}) (by simp)
    (exterior_component ht ht' ha ha' hu hK hi') (by simp [ha0, hab])
    (by simp [hd.ne', hB.symm])
  obtain ⟨ψ, hψ, hψK, hψF, L, hL⟩ := move_point hk.isClosed
    (F := {0, (d : ℂ)⁻¹}) (by simp)
    (hε (show (d : ℂ) ∈ ball 0 ε by rw [mem_ball_zero_iff, norm]; exact hd'.1.1))
    (by simp [hb0, hB]) (by simp [hd.ne', hdne])
  refine ⟨d, hd, hd'.2, fun z hz => ⟨?_, (mem_closedBall_zero_iff.mp (hK hz)).trans_lt hdr⟩,
    φ.trans ψ, ?_, ?_, ?_, ?_, max R L, ?_⟩
  · by_contra! h
    exact connectedComponentIn_subset _ _ (hε (mem_ball_zero_iff.mpr (h.trans_lt hd'.1.1))) hz
  · exact (congrArg ψ (hφF (show (0 : ℂ) ∈ ({0, B} : Set ℂ) by simp))).trans (hψF (by simp))
  · exact (congrArg ψ (hφF (show B ∈ ({0, B} : Set ℂ) by simp))).trans hψ
  · exact (congrArg ψ hφ).trans (hψF (by simp))
  · exact fun z hz => (congrArg ψ (hφK hz)).trans (hψK hz)
  · exact fun z hz => (congrArg ψ (hR z (max_lt_iff.mp hz).1)).trans (hL z (max_lt_iff.mp hz).2)

end ExoticS4.KnotBar.ProductBar.Plane
