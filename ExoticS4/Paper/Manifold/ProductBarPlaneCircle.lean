module

public import ExoticS4.Paper.Manifold.ProductBarPlaneTransfer
import all ExoticS4.Paper.Manifold.ProductBarThetaDegree
import TauCeti.Topology.Circle.Lift

/-! # Replacing the marked band sum by a round circle

Radial projection of the marked circle has degree one or minus one,
since its composite with a torus coordinate has degree one. The round
circle with this orientation therefore represents the same free loop
on the rounded surface (X l.1619–1624).
-/

public noncomputable section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.ProductBar.Plane

open ThetaBand
open private exists_outer_coordinate from ExoticS4.Paper.Manifold.ProductBarThetaDegree

/-- The two angular directions on a circle (X l.1619–1624). -/
@[expose] def angle (b : Bool) : C(Circle, Circle) :=
  ⟨fun u => if b then u else u⁻¹, by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop⟩

@[simp] theorem angle_pos (u) : angle true u = u := rfl
@[simp] theorem angle_neg (u) : angle false u = u⁻¹ := rfl
@[simp] theorem angle_angle (b u) : angle b (angle b u) = u := by cases b <;> simp

private theorem homotopic_angle (f : C(Circle, Circle))
    (h : f.circleDegree = 1 ∨ f.circleDegree = -1) :
    ∃ b : Bool, f.Homotopic (angle b) := by
  obtain ⟨H⟩ := Circle.freeLoopHomotopyEquiv.left_inv
  let p := PathConnectedSpace.somePath (f 1) (1 : Circle)
  let g := Circle.freeLoopHomotopyEquiv.symm (f.circleDegree, 1)
  let q : Path f g := (H.evalAt f).symm.trans {
    toFun t := Circle.freeLoopHomotopyEquiv.symm (f.circleDegree, p t)
    continuous_toFun := by fun_prop
    source' := by
      change _ = Circle.freeLoopHomotopyEquiv.symm (Circle.freeLoopHomotopyEquiv f)
      rw [Circle.freeLoopHomotopyEquiv_apply, p.source]
    target' := by rw [p.target]
  }
  have hq : f.Homotopic g := ⟨{
    toFun x := q x.1 x.2
    continuous_toFun := by fun_prop
    map_zero_left u := by simp
    map_one_left u := by simp
  }⟩
  rcases h with h | h
  · exact ⟨true, (show g = angle true by ext; simp [g, h]) ▸ hq⟩
  · exact ⟨false, (show g = angle false by ext; simp [g, h]) ▸ hq⟩

namespace MarkedPlane

variable (m : MarkedPlane)

theorem lt_one : m.r < 1 := m.small.trans (Real.exp_lt_one_iff.mpr (by norm_num))

theorem one_mem : (1 : ℝ) ∈ Ioo m.r m.r⁻¹ := ⟨m.lt_one, (one_lt_inv₀ m.pos).mpr m.lt_one⟩

theorem mem_annulus {z : ℂ} (h : ‖z‖ ∈ Ioo m.r m.r⁻¹) : z ∈ m.p.target := by
  rw [m.target, mem_region]
  have hr : ‖(m.r : ℂ)‖ = m.r := by simp [m.pos.le]
  refine ⟨norm_pos_iff.mp (m.pos.trans h.1), ?_, ?_⟩
  · intro he
    exact h.1.ne (hr.symm.trans (congrArg norm he.symm))
  · intro he
    exact h.2.ne (by rw [he, norm_inv, hr])

theorem unit_mem (u : Circle) : (u : ℂ) ∈ m.p.target :=
  m.mem_annulus (by rw [Circle.norm_coe]; exact m.one_mem)

/-- Given a marked planar parametrization, transport the unit circle
to the rounded surface (X l.1619–1624). -/
def unitCuff : C(Circle, RoundedBoundary) :=
  ⟨fun u => m.p.symm (u : ℂ),
    m.p.symm.toOpenPartialHomeomorph.continuousOn.comp_continuous
      continuous_subtypeVal m.unit_mem⟩

private def curve : C(Circle, ℂ) :=
  ⟨fun u => m.p (smoothThetaCuff u),
    m.p.toOpenPartialHomeomorph.continuousOn.comp_continuous
      smoothThetaCuff.continuous (fun u => m.source.symm ▸ smooth_mem_cut u)⟩

private theorem curve_ne (u : Circle) : m.curve u ≠ 0 :=
  norm_pos_iff.mp (m.pos.trans (m.cuff u).1)

private def direction : C(Circle, Circle) :=
  ⟨fun u => ⟨NormedSpace.normalize (m.curve u),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (m.curve_ne u))⟩,
    Continuous.subtype_mk ((m.curve.continuous.norm.inv₀
      (fun u => norm_ne_zero_iff.mpr (m.curve_ne u))).smul m.curve.continuous) _⟩

private def line (q : I × Circle) : ℂ :=
  ((1 - q.1.val) * ‖m.curve q.2‖ + q.1.val) • (m.direction q.2 : ℂ)

private theorem line_mem (q) : m.line q ∈ m.p.target := by
  have hm : ‖m.curve q.2‖ ∈ Ioo m.r m.r⁻¹ := m.cuff q.2
  have h := convex_Ioo m.r m.r⁻¹ hm m.one_mem (sub_nonneg.mpr q.1.property.2)
    q.1.property.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_one] at h
  apply m.mem_annulus
  rw [line, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (m.pos.trans h.1).le]
  exact h

private theorem project : smoothThetaCuff.Homotopic (m.unitCuff.comp m.direction) := by
  have hc : Continuous m.line := by unfold line; fun_prop
  refine ⟨{
    toFun q := m.p.symm (m.line q)
    continuous_toFun := m.p.symm.toOpenPartialHomeomorph.continuousOn.comp_continuous
      hc m.line_mem
    map_zero_left u := ?_
    map_one_left u := ?_
  }⟩
  · have h : m.line (0, u) = m.curve u := by
      change ((1 - (0 : ℝ)) * ‖m.curve u‖ + 0) •
        NormedSpace.normalize (m.curve u) = m.curve u
      rw [sub_zero, one_mul, add_zero, NormedSpace.norm_smul_normalize]
    rw [h]
    exact m.p.left_inv (m.source.symm ▸ smooth_mem_cut u)
  · have h : m.line (1, u) = (m.direction u : ℂ) := by simp [line]
    rw [h]
    rfl

/-- Given a marked planar parametrization, choose the orientation of the
round circle so that its free homotopy class is that of the original band sum
(X l.1619–1624). -/
theorem unit_homotopic :
    ∃ b, smoothThetaCuff.Homotopic (m.unitCuff.comp (angle b)) := by
  obtain ⟨f, _, hf⟩ := exists_outer_coordinate true
  have h := (((ContinuousMap.Homotopic.refl f).comp m.project).symm.trans hf).circleDegree_eq
  change ((f.comp m.unitCuff).comp m.direction).circleDegree = _ at h
  rw [ContinuousMap.circleDegree_comp, ContinuousMap.circleDegree_id, mul_comm] at h
  obtain ⟨b, hb⟩ := homotopic_angle _ (Int.eq_one_or_neg_one_of_mul_eq_one h)
  exact ⟨b, m.project.trans ((ContinuousMap.Homotopic.refl _).comp hb)⟩

end MarkedPlane
end ExoticS4.KnotBar.ProductBar.Plane
