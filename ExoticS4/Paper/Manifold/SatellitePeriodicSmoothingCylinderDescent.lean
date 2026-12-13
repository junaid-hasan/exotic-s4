import ExoticS4.Paper.Manifold.SatelliteNontriangularLiftSmoothing
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.Instances.AddCircle.Circle

/-!
# Descent of periodic collar lifts to the cylinder

Equivariance for one turn makes the real-angle formula descend at every
signed depth in the prescribed strip. The covering coordinates transport
the local smooth inverse. In particular the relative nontriangular splice
retains the two given cylinder formulas away from its transition, and fixes
the central circle (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).

Given the smooth functions and positivity hypotheses below, these are
local coordinate results. Identification of the supplied functions with
a particular physical collar comparison remains separate.
-/

open TauCeti Function Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev LiftPlane := ℝ × ℝ
private abbrev Cylinder := Circle × ℝ
private abbrev LiftModel := 𝓘(ℝ, ℝ × ℝ)
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)

/-- Given a real angle in turns and a signed depth, project to the cylinder.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def cylinderProjection (q : LiftPlane) : Cylinder :=
  (Circle.exp (2 * Real.pi * q.1), q.2)

private def chooseAngle (q : Cylinder) : LiftPlane :=
  (Complex.arg (q.1 : ℂ) / (2 * Real.pi), q.2)

private theorem cylinderProjection_chooseAngle (q : Cylinder) :
    cylinderProjection (chooseAngle q) = q := by
  refine Prod.ext ?_ rfl
  change Circle.exp (2 * Real.pi * ((Complex.arg (q.1 : ℂ)) / (2 * Real.pi))) = q.1
  have h : (2 * Real.pi) ≠ 0 := by positivity
  have he : 2 * Real.pi * (Complex.arg (q.1 : ℂ) / (2 * Real.pi)) = Complex.arg (q.1 : ℂ) := by
    field_simp
  rw [he, Circle.exp_arg]

/-- Every cylinder point has a real-angle lift with the same signed depth.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem cylinderProjection_surjective : Surjective cylinderProjection :=
  fun q ↦ ⟨chooseAngle q, cylinderProjection_chooseAngle q⟩

/-- The real-angle cylinder projection is a smooth local diffeomorphism.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem cylinderProjection_local :
    IsLocalDiffeomorph LiftModel CylinderModel ∞ cylinderProjection := by
  intro q
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let d := AddCircle.diffeomorphCircle (1 : ℝ) ∞
  have ha := (AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞ q.1).comp
    (hg := d.isLocalDiffeomorph (q.1 : AddCircle (1 : ℝ)))
  have he : (fun t : ℝ ↦ Circle.exp (2 * Real.pi * t)) =
      d ∘ (fun t : ℝ ↦ (t : AddCircle (1 : ℝ))) := by
    funext t
    change _ = AddCircle.diffeomorphCircle (1 : ℝ) ∞ (t : AddCircle (1 : ℝ))
    rw [AddCircle.diffeomorphCircle_apply_mk, div_one]
  rw [← he] at ha
  have h : IsLocalDiffeomorphAt (𝓘(ℝ).prod 𝓘(ℝ)) CylinderModel ∞ cylinderProjection q :=
    ha.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph q.2)
  rw [show LiftModel = 𝓘(ℝ).prod 𝓘(ℝ) from modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h

private theorem cylinderProjection_translate (p : LiftPlane) (n : ℤ) :
    cylinderProjection (p + ((n : ℝ), 0)) = cylinderProjection p := by
  apply Prod.ext
  · change Circle.exp (2 * Real.pi * (p.1 + (n : ℝ))) = Circle.exp (2 * Real.pi * p.1)
    rw [mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
  · exact add_zero _

private theorem cylinderProjection_eq {q p : LiftPlane}
    (h : cylinderProjection q = cylinderProjection p) :
    ∃ n : ℤ, q = p + ((n : ℝ), 0) := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst h)
  have he : 2 * Real.pi * q.1 = 2 * Real.pi * (p.1 + (n : ℝ)) := by
    change 2 * Real.pi * q.1 = 2 * Real.pi * p.1 + (n : ℝ) * (2 * Real.pi) at hn
    rw [hn]
    ring
  exact ⟨n, Prod.ext (mul_left_cancel₀ (by positivity) he)
    ((congrArg Prod.snd h).trans (add_zero p.2).symm)⟩

private theorem lift_add_int {S : Set ℝ} {F : LiftPlane → LiftPlane}
    (hF : ∀ x t, t ∈ S → F (x + 1, t) = F (x, t) + (1, 0))
    (p : LiftPlane) (hp : p.2 ∈ S) (n : ℤ) :
    F (p + ((n : ℝ), 0)) = F p + ((n : ℝ), 0) := by
  have hper : Periodic (fun x : ℝ ↦ F (x, p.2) - (x, 0)) 1 := by
    intro x
    change F (x + 1, p.2) - (x + 1, 0) = F (x, p.2) - (x, 0)
    rw [hF x p.2 hp, show (x + 1, (0 : ℝ)) = (x, 0) + (1, 0) from Prod.ext rfl (zero_add _).symm]
    abel
  have he := (hper.int_mul n) p.1
  change F (p.1 + (n : ℝ) * 1, p.2) - (p.1 + (n : ℝ) * 1, 0) = F p - (p.1, 0) at he
  simp only [mul_one] at he
  change F (p.1 + (n : ℝ), p.2 + 0) = F p + ((n : ℝ), 0)
  rw [add_zero, ← sub_add_cancel (F (p.1 + (n : ℝ), p.2)) (p.1 + (n : ℝ), 0), he,
    show (p.1 + (n : ℝ), (0 : ℝ)) = (p.1, 0) + ((n : ℝ), 0) from
      Prod.ext rfl (zero_add _).symm]
  abel

/-- Given a planar function, define its cylinder formula using a chosen
angle representative. The deck law is needed for independence from that choice.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def cylinderDescent (F : LiftPlane → LiftPlane) (q : Cylinder) : Cylinder :=
  cylinderProjection (F (chooseAngle q))

/-- Given the unit deck law on a strip and a point in that strip,
the descended formula agrees with projection of its real-angle lift.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem cylinderDescent_projection {S : Set ℝ} {F : LiftPlane → LiftPlane}
    (hF : ∀ x t, t ∈ S → F (x + 1, t) = F (x, t) + (1, 0))
    (p : LiftPlane) (hp : p.2 ∈ S) :
    cylinderDescent F (cylinderProjection p) = cylinderProjection (F p) := by
  obtain ⟨n, hn⟩ := cylinderProjection_eq
    (cylinderProjection_chooseAngle (cylinderProjection p))
  unfold cylinderDescent
  rw [hn, lift_add_int hF p hp n, cylinderProjection_translate]

/-- Given a cylinder map agreeing with the projected lift on the strip,
it equals the formula defined using a chosen angle representative there.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem cylinderDescent_eqOn {S : Set ℝ} {F : LiftPlane → LiftPlane} {G : Cylinder → Cylinder}
    (hG : ∀ p : LiftPlane, p.2 ∈ S → G (cylinderProjection p) = cylinderProjection (F p)) :
    EqOn (cylinderDescent F) G (Prod.snd ⁻¹' S) := by
  intro q hq
  have he := hG (chooseAngle q) hq
  rw [cylinderProjection_chooseAngle] at he
  exact he.symm

private theorem cylinderDescent_eventuallyEq {S : Set ℝ} (hS : IsOpen S) {F : LiftPlane → LiftPlane}
    (hF : ∀ x t, t ∈ S → F (x + 1, t) = F (x, t) + (1, 0))
    (p : LiftPlane) (hp : p.2 ∈ S) :
    cylinderDescent F ∘ cylinderProjection =ᶠ[𝓝 p] cylinderProjection ∘ F := by
  filter_upwards [(hS.preimage continuous_snd).mem_nhds
    (show p ∈ Prod.snd ⁻¹' S from hp)] with q hq
  exact cylinderDescent_projection hF q hq

/-- Given a smooth lift on an open strip satisfying the unit deck law,
the descended cylinder map is smooth on that strip.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem cylinderDescent_smoothOn {S : Set ℝ} (hS : IsOpen S) {F : LiftPlane → LiftPlane}
    (hF : ∀ x t, t ∈ S → F (x + 1, t) = F (x, t) + (1, 0))
    (hs : ContDiffOn ℝ ∞ F (Prod.snd ⁻¹' S)) :
    ContMDiffOn CylinderModel CylinderModel ∞ (cylinderDescent F) (Prod.snd ⁻¹' S) := by
  intro q hq
  obtain ⟨p, rfl⟩ := cylinderProjection_surjective q
  have hp : p.2 ∈ S := hq
  have h := (cylinderProjection_local.contMDiff.contMDiffAt).comp p
    (hs.contDiffAt ((hS.preimage continuous_snd).mem_nhds hp)).contMDiffAt
  have hcomp := h.congr_of_eventuallyEq (cylinderDescent_eventuallyEq hS hF p hp)
  exact (((cylinderProjection_local p).contMDiffAt_comp_iff le_rfl).mp hcomp).contMDiffWithinAt

/-- Given a lift satisfying the unit deck law on an open strip and
a smooth local diffeomorphism at the chosen point in that strip,
the descended map is a smooth local diffeomorphism at the projected point.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem cylinderDescent_local {S : Set ℝ} (hS : IsOpen S) {F : LiftPlane → LiftPlane}
    (hF : ∀ x t, t ∈ S → F (x + 1, t) = F (x, t) + (1, 0))
    (p : LiftPlane) (hp : p.2 ∈ S) (hloc : IsLocalDiffeomorphAt LiftModel LiftModel ∞ F p) :
    IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ (cylinderDescent F)
      (cylinderProjection p) := by
  have h := (hloc.comp (hg := cylinderProjection_local (F p))).congr_of_eventuallyEq
    (cylinderDescent_eventuallyEq hS hF p hp)
  exact IsLocalDiffeomorphAt.of_comp_right (f := cylinderDescent F) h (cylinderProjection_local p)

/-- Given two `RegularLift` functions on a common open neighborhood of
zero and a positive support radius, descend their smooth interpolation
to the cylinder. It has the supplied formulas beyond the transition and
affine central depth, and is a local diffeomorphism on a uniform smaller
strip. No global cylinder diffeomorphism or physical collar comparison is constructed.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_nontriangular_cylinder_smoothing {S : Set ℝ} (hS : IsOpen S) (h₀ : (0 : ℝ) ∈ S)
    {L U : LiftPlane → LiftPlane} (hl : RegularLift S L) (hu : RegularLift S U)
    {R : ℝ} (hR : 0 < R) :
    ∃ (F : LiftPlane → LiftPlane) (c a d : ℝ), 0 < c ∧ 0 < a ∧ 2 * a < d ∧ d < R ∧
      Ioo (-d) d ⊆ S ∧
      ContMDiffOn CylinderModel CylinderModel ∞ (cylinderDescent F) (Prod.snd ⁻¹' S) ∧
      (∀ p : LiftPlane, p.2 ∈ S →
        cylinderDescent F (cylinderProjection p) = cylinderProjection (F p)) ∧
      (∀ q : Cylinder, |q.2| ≤ a → cylinderDescent F q = (q.1, c * q.2)) ∧
      (∀ q : Cylinder, q.2 ≤ -(2 * a) → cylinderDescent F q = cylinderDescent L q) ∧
      (∀ q : Cylinder, 2 * a ≤ q.2 → cylinderDescent F q = cylinderDescent U q) ∧
      (∀ q : Cylinder, |q.2| < d →
        IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ (cylinderDescent F) q) := by
  obtain ⟨F, c, a, d, hc, ha, had, hdR, hsub, hs, hm, hL, hU, hF, hf⟩ :=
    exists_nontriangular_smoothing hS h₀ hl hu hR
  refine ⟨F, c, a, d, hc, ha, had, hdR, hsub, cylinderDescent_smoothOn hS hF hs,
    cylinderDescent_projection hF, ?_, ?_, ?_, ?_⟩
  · rintro ⟨w, t⟩ ht
    obtain ⟨⟨x, y⟩, h⟩ := cylinderProjection_surjective (w, t)
    have hy : y = t := congrArg Prod.snd h
    subst y
    have hts : t ∈ S := hsub (abs_lt.mp (ht.trans_lt (by linarith)))
    rw [← h, cylinderDescent_projection hF (x, t) hts, hm x t ht]
    rfl
  · intro q ht
    exact congrArg cylinderProjection (hL (chooseAngle q).1 q.2 ht)
  · intro q ht
    exact congrArg cylinderProjection (hU (chooseAngle q).1 q.2 ht)
  · intro q hq
    obtain ⟨p, rfl⟩ := cylinderProjection_surjective q
    exact cylinderDescent_local hS hF p (hsub (abs_lt.mp hq)) (hf p.1 p.2 hq).2

end ExoticS4.KnotBar.SignedDepth
