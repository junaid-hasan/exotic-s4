import ExoticS4.Paper.Manifold.FourPlatLink
import Mathlib.LinearAlgebra.Alternating.Curry

/-!
# Orientation of the four-plat tubes in the plotted coordinates

The ambient volume form fixes the relative signs of the two normal-disc and
positive-core frames (X l.947–961 and 1034–1039).
-/

open TauCeti Set Topology Manifold Function Metric Complex
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

attribute [local instance] finrank_euclideanSpace_fin_succ_fact finrank_real_complex_fact'

private abbrev V := ℂ × ℝ
private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev c (v : V) : E := (chart v : E)
private abbrev dc (v : V) := fderiv ℝ c v
private abbrev frame : Fin 3 → V := ![(1,0), (I,0), (0,1)]

private theorem c_smooth : ContDiff ℝ ∞ c :=
  contMDiff_iff_contDiff.mp ((contMDiff_coe_sphere (n := 3) (m := ∞)).comp chart_embedding.contMDiff)

/-- The ambient oriented volume of the three coordinate vectors of the plotted chart,
with the outward radius as first vector, for the link of X Figure 4, lines 947–961. -/
def plottedVolume (v : ℂ × ℝ) : ℝ :=
  ambientOrientation.volumeForm ![c v, dc v (1,0), dc v (I,0), dc v (0,1)]

private theorem volume_cont : Continuous plottedVolume := by
  let A := ambientOrientation.volumeForm.toMultilinearMap.mkContinuous 1 (fun v ↦ by
    simpa [Real.norm_eq_abs] using ambientOrientation.abs_volumeForm_apply_le v)
  apply A.cont.comp
  apply continuous_pi
  intro i
  have hd := c_smooth.continuous_fderiv (by simp)
  fin_cases i
  · exact c_smooth.continuous
  all_goals exact hd.clm_apply continuous_const

private theorem sphereGerm_volume_ne_zero (G : V → CompanionSphere) (x : V)
    (hG : IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡 3) ∞ G x) :
    let g (u : V) : E := G u
    let L := fderiv ℝ g x
    ambientOrientation.volumeForm ![g x, L (1,0), L (I,0), L (0,1)] ≠ 0 := by
  let g : V → E := fun v ↦ (G v : E)
  let L := fderiv ℝ g x
  have hc := (contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiable (by simp) (G x)
  have hd := hG.contMDiffAt.mdifferentiableAt (by simp)
  have hi : Injective (mvfderiv 𝓘(ℝ, V) (((↑) : CompanionSphere → E) ∘ G) x) := by
    rw [mvfderiv_comp _ hc hd]
    exact (injective_mvfderiv_subtypeVal_sphere _).comp (hG.isInvertible_mfderiv (by simp)).injective
  rw [mvfderiv_eq_fderiv] at hi
  have hf : LinearIndependent ℝ ![L (1,0), L (I,0), L (0,1)] := by
    convert Complex.linearIndependent_one_zero_I_zero_zero_one.map' (L : V →ₗ[ℝ] E)
      (LinearMap.ker_eq_bot.2 hi) using 1
    ext j
    fin_cases j <;> simp
  have ho (u) : ⟪g x, L u⟫ = 0 :=
    IsLocalExtr.inner_fderiv_eq_zero (ψ := g) (w := x)
      (isLocalExtr_const.congr (.of_forall fun y ↦ (norm_eq_of_mem_sphere (G y)).symm)) _
  exact Orientation.volumeForm_apply_ne_zero_iff.2 (hf.finCons_of_inner_eq_zero
    (ne_zero_of_mem_unit_sphere _) fun j ↦ by fin_cases j <;> exact ho _)

/-- The three chart derivatives form a tangent frame at every plotted point
of the coordinates used for X Figure 4, lines 947–961. -/
theorem plottedVolume_ne_zero (v : ℂ × ℝ) : plottedVolume v ≠ 0 :=
  sphereGerm_volume_ne_zero chart v (chart_isLocalDiffeomorph v)

private theorem same_sign {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → ℝ}
    (hf : Continuous f) (hn : ∀ x, f x ≠ 0) (x y : X) : 0 < f x * f y := by
  have H (a b : X) (ha : f a < 0) (hb : 0 < f b) : False := by
    obtain ⟨z, hz⟩ := intermediate_value_univ a b hf (show 0 ∈ Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
    exact hn z hz
  rcases (hn x).lt_or_gt with hx | hx <;> rcases (hn y).lt_or_gt with hy | hy
  · exact mul_pos_of_neg_of_neg hx hy
  · exact (H x y hx hy).elim
  · exact (H y x hy hx).elim
  · exact mul_pos hx hy

/-- The oriented chart volume has one sign throughout the plotted space
used for X Figure 4, lines 947–961. -/
theorem plottedVolume_same_sign (x y : ℂ × ℝ) : 0 < plottedVolume x * plottedVolume y :=
  same_sign volume_cont plottedVolume_ne_zero x y

private theorem scale_three (v : V) (L : V →L[ℝ] V) :
    ambientOrientation.volumeForm ![c v, dc v (L (1,0)), dc v (L (I,0)), dc v (L (0,1))] =
      plottedVolume v * LinearMap.det (L : V →ₗ[ℝ] V) := by
  let A := (ambientOrientation.volumeForm.curryLeft (c v)).compLinearMap (dc v : V →ₗ[ℝ] E)
  let e := basisOfLinearIndependentOfCardEqFinrank Complex.linearIndependent_one_zero_I_zero_zero_one
    (by simp [Module.finrank_prod, Complex.finrank_real_complex] : Fintype.card (Fin 3) = Module.finrank ℝ V)
  have he : ⇑e = frame := coe_basisOfLinearIndependentOfCardEqFinrank ..
  have H := congrArg (fun (a : V [⋀^Fin 3]→ₗ[ℝ] ℝ) ↦ a ((L : V →ₗ[ℝ] V) ∘ e)) (A.eq_smul_basis_det e)
  simp only [smul_apply, Module.Basis.det_comp, Module.Basis.det_self, mul_one, smul_eq_mul] at H
  rw [he] at H
  have hA (w : Fin 3 → V) : A w = ambientOrientation.volumeForm
      ![c v, dc v (w 0), dc v (w 1), dc v (w 2)] := by
    apply congrArg ambientOrientation.volumeForm
    ext i
    fin_cases i <;> rfl
  rw [hA, hA] at H
  exact H

private abbrev tubeMap (i : Fin 2) := SolidTorus.coreReading (fun q ↦ (tubes i q : E))
private abbrev tubeD (i : Fin 2) (t : ℝ) := fderiv ℝ (tubeMap i) (0,t)

private def tubeVolume (i : Fin 2) (t : ℝ) : ℝ :=
  ambientOrientation.volumeForm ![tubeMap i (0,t), tubeD i t (1,0), tubeD i t (I,0), tubeD i t (0,1)]

private theorem tube_smooth (i : Fin 2) (t : ℝ) : ContDiffAt ℝ ∞ (tubeMap i) (0,t) := by
  obtain ⟨G, hG, he⟩ := NormalFraming.exists_core_germ_at (tubes_smooth i) t
  exact ((contMDiff_coe_sphere (n := 3) (m := ∞)).contMDiffAt.comp _ hG.contMDiffAt).contDiffAt.congr_of_eventuallyEq he

private theorem tubeVolume_cont (i : Fin 2) : Continuous (tubeVolume i) := by
  rw [continuous_iff_continuousAt]
  intro t
  let A := ambientOrientation.volumeForm.toMultilinearMap.mkContinuous 1 (fun v ↦ by
    simpa [Real.norm_eq_abs] using ambientOrientation.abs_volumeForm_apply_le v)
  apply A.cont.continuousAt.comp
  apply continuousAt_pi.mpr
  intro j
  have hc : ContinuousAt (fun s : ℝ ↦ ((0,s) : V)) t := by fun_prop
  have hd := (tube_smooth i t).continuousAt_fderiv (by simp) |>.comp hc
  fin_cases j
  · exact (tube_smooth i t).continuousAt.comp hc
  all_goals exact hd.clm_apply continuousAt_const

private theorem tubeVolume_ne (i : Fin 2) (t : ℝ) : tubeVolume i t ≠ 0 := by
  obtain ⟨G, hG, he⟩ := NormalFraming.exists_core_germ_at (tubes_smooth i) t
  unfold tubeVolume tubeD tubeMap
  rw [he.eq_of_nhds, he.fderiv_eq]
  exact sphereGerm_volume_ne_zero G (0,t) hG

private theorem tubeVolume_pos (i : Fin 2) (t : ℝ) : 0 < tubeVolume i t := by
  obtain ⟨L,hL,hpos⟩ := tubes_oriented i
  have h0 : 0 < tubeVolume i 0 := by
    unfold tubeVolume tubeD
    change 0 < ambientOrientation.volumeForm ![tubeMap i 0, fderiv ℝ (tubeMap i) 0 (1,0),
      fderiv ℝ (tubeMap i) 0 (I,0), fderiv ℝ (tubeMap i) 0 (0,1)]
    rw [hL.fderiv, tubeMap, SolidTorus.coreReading_zero]
    exact hpos
  exact pos_of_mul_pos_right (same_sign (tubeVolume_cont i) (tubeVolume_ne i) 0 t) h0.le

/-- Given a map differentiable at zero that agrees near zero with a selected
four-plat tube in plotted coordinates, its Jacobian determinant multiplied by
the chart volume is positive. The frame order is real normal, imaginary normal,
positive core parameter (X Figure 4, lines 947–961, and §3.2, lines 1034–1039). -/
theorem tubeGerm_det_mul_volume_pos (i : Fin 2) (z : Circle) (G : ℂ × ℝ → ℂ × ℝ)
    (hG : DifferentiableAt ℝ G 0)
    (he : ∀ᶠ v : V in 𝓝 0, ∃ hv : v.1 ∈ closedBall (0 : ℂ) 1,
      chart (G v) = tubes i (⟨v.1, hv⟩, z * Circle.exp v.2)) :
    0 < plottedVolume (G 0) * LinearMap.det (fderiv ℝ G 0 : V →ₗ[ℝ] V) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  let shift (v : V) := (0,t) + v
  have hshift : HasFDerivAt shift (ContinuousLinearMap.id ℝ V) 0 :=
    (hasFDerivAt_id (0 : V)).const_add (0,t)
  have e : (c ∘ G) =ᶠ[𝓝 0] tubeMap i ∘ shift := by
    filter_upwards [he] with v hv
    obtain ⟨hm, h⟩ := hv
    change c (G v) = SolidTorus.coreReading (fun q ↦ (tubes i q : E)) (shift v)
    rw [SolidTorus.coreReading_of_norm_le _ (show ‖(shift v).1‖ ≤ 1 by
      simpa [shift] using (mem_closedBall_zero_iff.mp hm))]
    simpa [c, shift, Circle.exp_add] using congrArg Subtype.val h
  have hs : shift 0 = (0,t) := add_zero _
  have hd := (c_smooth.differentiable (by simp) (G 0)).hasFDerivAt.comp 0 hG.hasFDerivAt
  have ht := ((tube_smooth i t).differentiableAt (by simp)).hasFDerivAt
  have htr : HasFDerivAt (tubeMap i ∘ shift) (tubeD i t) 0 := by
    have H := (show HasFDerivAt (tubeMap i) (tubeD i t) (shift 0) from hs.symm ▸ ht).comp 0 hshift
    simpa only [ContinuousLinearMap.comp_id] using H
  have hD := (hd.congr_of_eventuallyEq e.symm).unique htr
  have hbase : c (G 0) = tubeMap i (0,t) := by simpa only [comp_apply, hs] using e.eq_of_nhds
  rw [← scale_three]
  have hvec (u : V) : dc (G 0) (fderiv ℝ G 0 u) = tubeD i t u :=
    DFunLike.congr_fun hD u
  rw [hbase, hvec, hvec, hvec]
  exact tubeVolume_pos i t

/-- Given two maps differentiable at zero that agree near zero with selected
four-plat tubes in plotted coordinates, their Jacobian determinants have positive
product. The components and core longitudes may differ
(X Figure 4, lines 947–961, and §3.2, lines 1034–1039). -/
theorem tubeGerm_det_same_sign (i j : Fin 2) (z w : Circle) (G H : ℂ × ℝ → ℂ × ℝ)
    (hG : DifferentiableAt ℝ G 0) (hH : DifferentiableAt ℝ H 0)
    (eG : ∀ᶠ v : V in 𝓝 0, ∃ hv : v.1 ∈ closedBall (0 : ℂ) 1,
      chart (G v) = tubes i (⟨v.1, hv⟩, z * Circle.exp v.2))
    (eH : ∀ᶠ v : V in 𝓝 0, ∃ hv : v.1 ∈ closedBall (0 : ℂ) 1,
      chart (H v) = tubes j (⟨v.1, hv⟩, w * Circle.exp v.2)) :
    0 < LinearMap.det (fderiv ℝ G 0 : V →ₗ[ℝ] V) * LinearMap.det (fderiv ℝ H 0 : V →ₗ[ℝ] V) := by
  have hp := mul_pos (tubeGerm_det_mul_volume_pos i z G hG eG) (tubeGerm_det_mul_volume_pos j w H hH eH)
  rw [mul_mul_mul_comm] at hp
  exact pos_of_mul_pos_right hp (plottedVolume_same_sign _ _).le

end ExoticS4.KnotBar.Satellite.FourPlat
