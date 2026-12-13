module

public import ExoticS4.Paper.Manifold.ProductBarPlaneLegs
import all ExoticS4.Paper.Manifold.ProductBarThetaSelfCollars
import all ExoticS4.Paper.Manifold.ProductBarPlaneCircle
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.Diffeomorph

import all TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-! # The round annulus on the marked product bar

The logarithm of the radius ranges from minus two to two. Its signed
unit levels are exactly the circles used for the outer legs of the
two disks, and the annulus misses both closed self collars
(X l.649–656, 1619–1624).
-/

public noncomputable section

open Set Topology TauCeti
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

open ThetaBand
open private thinHeight thinHeight_lt thinHeight_apply thinHeight_source
  from ExoticS4.Paper.Manifold.ProductBarThetaSelfCollars

attribute [local instance] finrank_real_complex_fact'

private def orient (o : Bool) : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun := angle o
  invFun := angle o
  left_inv := angle_angle o
  right_inv := angle_angle o
  contMDiff_toFun := by
    cases o
    · exact contMDiff_id.inv
    · exact contMDiff_id
  contMDiff_invFun := by
    cases o
    · exact contMDiff_id.inv
    · exact contMDiff_id

private def strip (o : Bool) :
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) (Circle × ℝ) ℂ ∞ :=
  let a := (orient o).toPartialDiffeomorph.prod (thinHeight 2 (by norm_num))
  let c := sphereProdRealDiffeomorph (V := ℂ) (n := 1)
  (a.trans c.toPartialDiffeomorph).trans
    (PartialDiffeomorph.subtypeVal _ ∞ (puncturedSpace ℂ)
      ⟨⟨1, mem_puncturedSpace.mpr one_ne_zero⟩⟩)

private theorem strip_source (o) : (strip o).source = univ := by
  apply eq_univ_of_forall
  intro p
  refine ⟨⟨⟨mem_univ _, ?_⟩, mem_univ _⟩, ?_⟩
  · exact (thinHeight_source _).symm ▸ mem_univ _
  · simp

private theorem strip_apply (o) (u : Circle) (t : ℝ) :
    strip o (u, t) = Real.exp (thinHeight 2 (by norm_num) t) • (angle o u : ℂ) := by
  exact coe_sphereProdRealDiffeomorph_apply (n := 1)
    (angle o u, thinHeight 2 (by norm_num) t)

private theorem strip_norm (o) (p : Circle × ℝ) :
    ‖strip o p‖ ∈ Ioo (Real.exp (-2)) (Real.exp 2) := by
  rcases p with ⟨u, t⟩
  rw [strip_apply, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le, mem_Ioo, Real.exp_lt_exp, Real.exp_lt_exp]
  exact thinHeight_lt (by norm_num) t

namespace MarkedPlane

variable (m : MarkedPlane)

private theorem strip_mem (o) (p) : strip o p ∈ m.p.target := by
  apply m.mem_annulus
  have hi := inv_lt_inv₀ (Real.exp_pos (-2)) m.pos
  have h : Real.exp 2 < m.r⁻¹ := by
    simpa only [Real.exp_neg, inv_inv] using hi.mpr m.small
  exact ⟨m.small.trans (strip_norm o p).1, (strip_norm o p).2.trans h⟩

/-- Given a marked planar parametrization and angular direction `o`,
construct the third annulus (X l.1619–1624). -/
def annulus (o : Bool) : Collar := (strip o).trans m.p.symm

theorem annulus_source (o) : (m.annulus o).source = univ := by
  rw [annulus, PartialDiffeomorph.trans_source, strip_source, univ_inter]
  exact eq_univ_of_forall (m.strip_mem o)

private theorem annulus_apply (o) (p) :
    m.p (m.annulus o p) = strip o p := m.p.right_inv (m.strip_mem o p)

theorem annulus_zero (o) (u : Circle) :
    m.annulus o (u, 0) = m.unitCuff (angle o u) := by
  change m.p.symm (strip o (u, 0)) = m.p.symm (angle o u : ℂ)
  simp [strip_apply, thinHeight_apply]

theorem annulus_level (o i : Bool) (u : Circle) :
    side i (m.p (m.annulus o (u, if i then -1 else 1))) =
      Real.exp (-1) • (angle i (angle o u) : ℂ) := by
  have h : (2 : ℝ) * (2 / Real.pi * (Real.pi / 4)) = 1 := by field_simp; norm_num
  rw [m.annulus_apply]
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte, strip_apply, thinHeight_apply,
      Real.arctan_one, h, side_false, angle_neg, Real.exp_neg, Complex.real_smul, mul_inv,
      Complex.ofReal_inv, Circle.coe_inv]
  · simp only [↓reduceIte, strip_apply, thinHeight_apply, Real.arctan_neg, Real.arctan_one,
      mul_neg, h, side_true, angle_pos]

theorem annulus_cut (o) : (m.annulus o).target ⊆ cut := by
  rintro x hx
  obtain ⟨p, _, rfl⟩ := (m.annulus o).toOpenPartialHomeomorph.image_source_eq_target.symm ▸ hx
  rw [← m.source]
  exact m.p.map_target (m.strip_mem o p)

private theorem annulus_bound (o i) {x} (hx : x ∈ (m.annulus o).target) :
    Real.exp (-2) < ‖side i (m.p x)‖ := by
  obtain ⟨p, _, rfl⟩ := (m.annulus o).toOpenPartialHomeomorph.image_source_eq_target.symm ▸ hx
  change Real.exp (-2) < ‖side i (m.p (m.annulus o p))‖
  rw [m.annulus_apply]
  have h := strip_norm o p
  cases i
  · rw [side_false, norm_inv, Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos _) ((Real.exp_pos _).trans h.1)).mpr h.2
  · exact h.1

theorem annulus_disjoint (w : Width m) (o b) :
    Disjoint (m.annulus o).target (closedSelfCollar b w.δ) := by
  have h (s : Bool) (u : Circle) {t : ℝ} (ht : t ∈ Ioc 0 w.δ) :
      level b s u t ∉ (m.annulus o).target := by
    obtain ⟨i, rfl⟩ := (sign_bijective b).surjective s
    intro hx
    exact (w.small i b u t ht).not_ge (m.annulus_bound o i hx).le
  apply disjoint_left.mpr
  rintro x hx ⟨⟨u, t⟩, ⟨_, ht⟩, rfl⟩
  change t ∈ Icc (-w.δ) w.δ at ht
  rcases lt_trichotomy 0 t with hpos | rfl | hneg
  · exact h true u⁻¹ ⟨hpos, ht.2⟩ (by simpa [level] using hx)
  · have hc := m.annulus_cut o hx
    rw [selfCuffCollar_zero] at hc
    apply hc
    cases b
    · exact Or.inr (mem_range_self u)
    · exact Or.inl (mem_range_self u)
  · exact h false u ⟨neg_pos.mpr hneg, neg_le.mp ht.1⟩ (by simpa [level] using hx)

end MarkedPlane
end ExoticS4.KnotBar.ProductBar.Plane
