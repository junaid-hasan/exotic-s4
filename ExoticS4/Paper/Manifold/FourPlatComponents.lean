import TauCeti.Analysis.Complex.Euclidean.Prod
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.LowDimTopology.SolidTorusNeighborhood.Link.Sphere
import TauCeti.LowDimTopology.SolidTorusNeighborhood.Link.Exterior
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The two-component crossing-circle link of X Figure 4

In horizontal complex and vertical real coordinates, start with the planar circle
`(x,s)` with height `2x²−1+s/2`. Rotate the inner pair of descending strands through
two full turns, and put the crossing circle at height zero around the left two strands.
The one-component slice and the crossing circle below are embedded independently of `p`.
-/

open TauCeti Manifold Set Topology Metric Complex
open scoped Manifold ContDiff

noncomputable section
namespace ExoticS4.KnotBar.Satellite.FourPlat

attribute [local instance] finrank_euclideanSpace_fin_succ_fact finrank_real_complex_fact'

/-- Rotation of strands 2 and 3 in the box of X l.926–930, 947–950. -/
def turn (s : ℝ) : Circle := Circle.exp (2 * Real.pi * (2 * Real.smoothTransition (4 * s - 1)))

/-- At and above the start of the box the rotation is trivial. -/
theorem turn_low {s : ℝ} (hs : s ≤ 1 / 4) : turn s = 1 := by
  simp [turn, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * s - 1 ≤ 0)]

/-- At the bottom the chosen lift of the angle has made two full turns. -/
theorem turn_high {s : ℝ} (hs : 1 / 2 ≤ s) : turn s = 1 := by
  simpa [turn, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * s - 1)] using
    Circle.exp_two_pi_mul_int 2

/-- The four-plat component with the two turns on the inner strands. -/
def strand (z : Circle) : ℂ × ℝ :=
  ((z : ℂ).re * (turn (z : ℂ).im : ℂ), 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2)

/-- The horizontal crossing circle has centre `-1` and radius one (X Figure 4). -/
def crossing (z : Circle) : ℂ × ℝ := ((z : ℂ) - 1, 0)

private def readS (q : ℂ × ℝ) : ℝ := 2 * (q.2 - 2 * normSq q.1 + 1)

private theorem readS_strand (z : Circle) : readS (strand z) = (z : ℂ).im := by
  simp [readS, strand, Complex.normSq_eq_norm_sq]
  ring

private def recover (q : ℂ × ℝ) : ℂ :=
  q.1 * (↑((turn (readS q))⁻¹) : ℂ) + (readS q : ℂ) * I

private theorem recover_strand (z : Circle) : recover (strand z) = (z : ℂ) := by
  rw [recover, readS_strand]
  change (↑(z : ℂ).re * (turn (z : ℂ).im : ℂ)) * _ + _ = _
  simp

private theorem smooth_phase : ContDiff ℝ ∞ (fun s : ℝ ↦ (turn s : ℂ)) := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  have hc : ContDiff ℝ ∞ Complex.ofReal := ofRealCLM.contDiff
  simp only [turn, Circle.coe_exp]
  fun_prop

private theorem normSq_rotate (w : ℂ) (v : Circle) : normSq (w * (v : ℂ)) = normSq w := by
  simp

/-- Ambient coordinates straighten the four-plat component to the round vertical circle
when the crossing circle is forgotten, as asserted for `D(0)` in X l.929–930. -/
def straightenCoordinates : (ℂ × ℝ) ≃ₜ ℂ × ℝ where
  toFun q := (q.1 * (turn q.2 : ℂ), 2 * normSq q.1 - 1 + q.2 / 2)
  invFun q := (q.1 * ((turn (readS q))⁻¹ : Circle), readS q)
  left_inv q := by
    have h : readS (q.1 * (turn q.2 : ℂ), 2 * normSq q.1 - 1 + q.2 / 2) = q.2 := by
      simp [readS, normSq_rotate]; ring
    simp [h]
  right_inv q := by
    obtain ⟨w, y⟩ := q
    apply Prod.ext
    · simp
    · change 2 * normSq (w * (↑((turn (readS (w, y)))⁻¹) : ℂ)) - 1 + readS (w, y) / 2 = y
      rw [normSq_rotate]
      simp [readS]
  continuous_toFun := by
    have h := smooth_phase.continuous
    exact (continuous_fst.mul (h.comp continuous_snd)).prodMk (by fun_prop)
  continuous_invFun := by
    have hs : Continuous readS := by unfold readS; fun_prop
    simp only [Circle.coe_inv_eq_conj]
    exact (continuous_fst.mul (Complex.continuous_conj.comp
      (smooth_phase.continuous.comp hs))).prodMk hs

/-- The parametrization itself is preserved by the ambient straightening. -/
theorem straightenCoordinates_circle (z : Circle) :
    straightenCoordinates ((↑(z : ℂ).re : ℂ), (z : ℂ).im) = strand z := by
  apply Prod.ext
  · rfl
  · simp [straightenCoordinates, strand, sq]

private theorem smooth_strand : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ × ℝ) ∞ strand := by
  have hc : ContDiff ℝ ∞ Complex.ofReal := ofRealCLM.contDiff
  have hr : ContDiff ℝ ∞ Complex.re := reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := imCLM.contDiff
  have h₁ := (hc.comp hr).mul (smooth_phase.comp hi)
  have hf : ContDiff ℝ ∞ (fun z : ℂ ↦ ((z.re : ℂ) * (turn z.im : ℂ),
      2 * z.re ^ 2 - 1 + z.im / 2)) := h₁.prodMk (by fun_prop)
  exact hf.contMDiff.comp (contMDiff_coe_sphere (n := 1) (E := ℂ))

private theorem smooth_recover : ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) ∞ recover := by
  have hc : ContDiff ℝ ∞ Complex.ofReal := ofRealCLM.contDiff
  have hr : ContDiff ℝ ∞ Complex.re := reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := imCLM.contDiff
  have hconj : ContDiff ℝ ∞ (starRingEnd ℂ) := conjCLE.contDiff
  have hs : ContDiff ℝ ∞ readS := by
    unfold readS
    simp only [Complex.normSq_apply]
    fun_prop
  suffices ContDiff ℝ ∞ recover from this.contMDiff
  unfold recover
  simp only [Circle.coe_inv_eq_conj]
  exact (contDiff_fst.mul (hconj.comp (smooth_phase.comp hs))).add
    ((hc.comp hs).mul contDiff_const)

private theorem smoothEmbedding_of_recovery {f : Circle → ℂ × ℝ} {g : ℂ × ℝ → ℂ}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ × ℝ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) ∞ g) (he : ∀ z, g (f z) = (z : ℂ)) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ × ℝ) ∞ f := by
  have hc : g ∘ f = ((↑) : Circle → ℂ) := funext he
  exact ⟨hf.isImmersion_of_isImmersion_comp (by simp)
      (fun z ↦ (hg (f z)).mdifferentiableAt (by simp))
      (hc ▸ (contMDiff_coe_sphere.isImmersion_of_injective_mfderiv (by simp)
        (fun z ↦ by convert! injective_mvfderiv_subtypeVal_sphere z))),
    (hf.continuous.isClosedEmbedding (fun _ _ h ↦ Subtype.ext
      (((he _).symm.trans (congrArg g h)).trans (he _)))).isEmbedding⟩

/-- The rotated four-plat has no self-intersections or singular points. -/
theorem strand_embedding : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ × ℝ) ∞ strand :=
  smoothEmbedding_of_recovery smooth_strand smooth_recover recover_strand

/-- The crossing circle is smoothly embedded in its horizontal plane. -/
theorem crossing_embedding : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ × ℝ) ∞ crossing :=
  smoothEmbedding_of_recovery (g := fun q ↦ q.1 + 1)
    ((show ContDiff ℝ ∞ (fun z : ℂ ↦ (z - 1, (0 : ℝ))) by fun_prop).contMDiff.comp
      contMDiff_coe_sphere)
    ((show ContDiff ℝ ∞ (fun q : ℂ × ℝ ↦ q.1 + 1) by fun_prop).contMDiff) (by simp [crossing])

private theorem height_zero {z : Circle} (hz : (strand z).2 = 0) :
    turn (z : ℂ).im = 1 ∧ (z : ℂ).re ≠ 0 := by
  have hs : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
  change 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2 = 0 at hz
  constructor
  · by_cases h : (z : ℂ).im ≤ 1 / 4
    · exact turn_low h
    · apply turn_high
      by_contra! h'
      nlinarith [mul_pos (by linarith : 0 < 1/2 - (z : ℂ).im)
        (by linarith : 0 < 1/2 + (z : ℂ).im)]
  · intro h
    rw [h] at hz hs
    nlinarith

/-- The four points on the level of the crossing disk have two possible imaginary
coordinates, one on each side of the rotation box (X l.947–954). -/
theorem at_crossing_level (z : Circle) :
    (strand z).2 = 0 ↔ (z : ℂ).im = (1 - Real.sqrt 33) / 8 ∨
      (z : ℂ).im = (1 + Real.sqrt 33) / 8 := by
  have hs : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
  have hd := Real.sq_sqrt (by norm_num : 0 ≤ (33 : ℝ))
  change 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2 = 0 ↔ _
  constructor
  · intro h
    have hprod : ((z : ℂ).im - (1 - Real.sqrt 33) / 8) *
        ((z : ℂ).im - (1 + Real.sqrt 33) / 8) = 0 := by nlinarith
    simpa only [mul_eq_zero, sub_eq_zero] using hprod
  · rintro (h | h) <;> rw [h] at hs ⊢ <;> nlinarith

/-- At the crossing disk the two negative real strands are in its interior and the
two positive real strands are outside. No strand meets its boundary (X l.947–955). -/
theorem inside_crossingDisk {z : Circle} (hz : (strand z).2 = 0) :
    ‖(strand z).1 + 1‖ < 1 ↔ (z : ℂ).re < 0 := by
  have ht := (height_zero hz).1
  have hb := Complex.abs_re_le_norm (z : ℂ)
  rw [Circle.norm_coe] at hb
  change ‖↑(z : ℂ).re * (turn (z : ℂ).im : ℂ) + 1‖ < 1 ↔ _
  rw [ht]
  change ‖↑(z : ℂ).re * (1 : ℂ) + 1‖ < 1 ↔ _
  rw [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs, abs_lt]
  constructor <;> intro h <;> grind [abs_le.mp hb]

private theorem sqrt33_bounds : 5 < Real.sqrt 33 ∧ Real.sqrt 33 < 6 := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (33 : ℝ))
  constructor <;> nlinarith [Real.sqrt_nonneg 33]

private def leftPoint (s : ℝ) (hs : s ^ 2 < 1) : Circle :=
  ⟨⟨-Real.sqrt (1 - s ^ 2), s⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, one_pow]
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 - s ^ 2 by linarith)]⟩

private theorem re_leftPoint_neg {s : ℝ} (hs : s ^ 2 < 1) :
    ((leftPoint s hs : Circle) : ℂ).re < 0 := by
  exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith))

/-- Exactly two points of the component pass through the open crossing disk (X l.953–955).
Their imaginary coordinates distinguish the two strands. -/
theorem crossingDisk_points :
    ∃ a b : Circle, (a : ℂ).im = (1 - Real.sqrt 33) / 8 ∧
      (b : ℂ).im = (1 + Real.sqrt 33) / 8 ∧ a ≠ b ∧
      ∀ z : Circle, ((strand z).2 = 0 ∧ ‖(strand z).1 + 1‖ < 1) ↔ z = a ∨ z = b := by
  obtain ⟨hl, hu⟩ := sqrt33_bounds
  have hd := Real.sq_sqrt (by norm_num : 0 ≤ (33 : ℝ))
  have ha : ((1 - Real.sqrt 33) / 8) ^ 2 < 1 := by nlinarith
  have hb : ((1 + Real.sqrt 33) / 8) ^ 2 < 1 := by nlinarith
  refine ⟨leftPoint _ ha, leftPoint _ hb, rfl, rfl, ?_, ?_⟩
  · intro h
    have := congrArg (fun z : Circle ↦ (z : ℂ).im) h
    change (1 - Real.sqrt 33) / 8 = (1 + Real.sqrt 33) / 8 at this
    linarith
  · intro z
    have unique {s : ℝ} (hs : s ^ 2 < 1) (him : (z : ℂ).im = s) (hr : (z : ℂ).re < 0) :
        z = leftPoint s hs := by
      apply Subtype.ext
      apply Complex.ext _ him
      change (z : ℂ).re = -Real.sqrt (1 - s ^ 2)
      have hn := Circle.normSq_coe z
      rw [Complex.normSq_apply, him] at hn
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 - s ^ 2 by linarith),
        Real.sqrt_nonneg (1 - s ^ 2)]
    constructor
    · rintro ⟨hz, hin⟩
      have hr := (inside_crossingDisk hz).mp hin
      rcases (at_crossing_level z).mp hz with ha' | hb'
      · exact Or.inl (unique ha ha' hr)
      · exact Or.inr (unique hb hb' hr)
    · rintro (rfl | rfl)
      · have hz := (at_crossing_level (leftPoint _ ha)).mpr (Or.inl rfl)
        exact ⟨hz, (inside_crossingDisk hz).mpr (re_leftPoint_neg ha)⟩
      · have hz := (at_crossing_level (leftPoint _ hb)).mpr (Or.inr rfl)
        exact ⟨hz, (inside_crossingDisk hz).mpr (re_leftPoint_neg hb)⟩

/-- The vertical velocity for the positive orientation of the parameter circle. -/
theorem height_derivative (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 2 * Real.cos u ^ 2 - 1 + Real.sin u / 2)
      (Real.cos t * (1 / 2 - 4 * Real.sin t)) t := by
  convert (((Real.hasDerivAt_cos t).pow 2).const_mul 2 |>.sub_const 1).add
    ((Real.hasDerivAt_sin t).div_const 2) using 1; ring

/-- The disk crossings are transverse with opposite signs (X l.953–955).
Here the signed vertical velocity is computed by `height_derivative`. -/
theorem crossingDisk_signs {z : Circle} (hz : (strand z).2 = 0)
    (hd : ‖(strand z).1 + 1‖ < 1) :
    ((z : ℂ).im = (1 - Real.sqrt 33) / 8 ∧
      (z : ℂ).re * (1 / 2 - 4 * (z : ℂ).im) < 0) ∨
    ((z : ℂ).im = (1 + Real.sqrt 33) / 8 ∧
      0 < (z : ℂ).re * (1 / 2 - 4 * (z : ℂ).im)) := by
  have hr := (inside_crossingDisk hz).mp hd
  have hl := sqrt33_bounds.1
  rcases (at_crossing_level z).mp hz with h | h
  · exact Or.inl ⟨h, mul_neg_of_neg_of_pos hr (by linarith)⟩
  · exact Or.inr ⟨h, mul_pos_of_neg_of_neg hr (by linarith)⟩

/-- The two geometric components have disjoint images. -/
theorem disjoint_components : Disjoint (range strand) (range crossing) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, rfl⟩ ⟨u, hu⟩
  have hzero : (strand z).2 = 0 := (congrArg Prod.snd hu).symm
  obtain ⟨ht, hn⟩ := height_zero hzero
  have hw := congrArg Prod.fst hu
  change (u : ℂ) - 1 = ↑(z : ℂ).re * (turn (z : ℂ).im : ℂ) at hw
  rw [ht] at hw
  change (u : ℂ) - 1 = ↑(z : ℂ).re * (1 : ℂ) at hw
  rw [mul_one] at hw
  have hu' : (u : ℂ) = ↑((z : ℂ).re + 1) := by push_cast; linear_combination hw
  have hunit := Circle.normSq_coe u
  rw [hu', Complex.normSq_ofReal] at hunit
  have hb := Complex.abs_re_le_norm (z : ℂ)
  rw [Circle.norm_coe, abs_le] at hb
  exact hn (by nlinarith)

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)
private abbrev Sphere₃ := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The stereographic pole of the plotted link (X l.947–955). -/
def north : Sphere₃ := ⟨EuclideanSpace.single 3 1, by simp⟩

private def coordinates : (ℂ × ℝ) ≃L[ℝ] E₃ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.trans
    complexProdRealLinearIsometryEquiv.toContinuousLinearEquiv

/-- The common stereographic chart taking both labeled link components into the round sphere. -/
def chart : ℂ × ℝ → Sphere₃ := (stereographic' 3 north).symm ∘ coordinates

/-- The stereographic placement is an embedding of the whole plotted chart. -/
theorem chart_embedding : IsSmoothEmbedding 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ chart :=
  isSmoothEmbedding_comp_continuousLinearEquiv coordinates (isSmoothEmbedding_stereographic'_symm _)

/-- The plotted chart is a local diffeomorphism at every point of its
Euclidean domain (X, lines 947–955). -/
theorem chart_isLocalDiffeomorph (x : ℂ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ chart x := by
  let e := (stereographicDiffeomorph (n := 3) north).symm
  have hf := (coordinates.toDiffeomorph.isLocalDiffeomorph x).comp
    (hg := e.isLocalDiffeomorph (coordinates x))
  exact hf.comp (hg := isLocalDiffeomorph_subtype_val (e (coordinates x)))

/-- The plotted coordinates cover the sphere off the stereographic pole
(X l.947–955). -/
theorem range_chart : range chart = {north}ᶜ := by
  rw [chart, Set.range_comp, coordinates.surjective.range_eq]
  simpa using (stereographic' 3 north).symm.image_source_eq_target

private def compactifiedChart : OnePoint (ℂ × ℝ) ≃ₜ Sphere₃ :=
  OnePoint.equivOfIsEmbeddingOfRangeEq north chart chart_embedding.isEmbedding range_chart

private theorem compactifiedChart_coe (q : ℂ × ℝ) :
    compactifiedChart (q : OnePoint (ℂ × ℝ)) = chart q :=
  OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe _ _ _ _ q

private def extendChart (e : (ℂ × ℝ) ≃ₜ ℂ × ℝ) : Sphere₃ ≃ₜ Sphere₃ :=
  compactifiedChart.symm.trans (e.onePointCongr.trans compactifiedChart)

private theorem extendChart_apply (e : (ℂ × ℝ) ≃ₜ ℂ × ℝ) (q : ℂ × ℝ) :
    extendChart e (chart q) = chart (e q) := by
  rw [← compactifiedChart_coe, ← compactifiedChart_coe]
  simp [extendChart, Homeomorph.onePointCongr]
  rfl

private def translateCircle : (ℂ × ℝ) ≃ₜ ℂ × ℝ where
  toFun q := (q.1 - 1, q.2)
  invFun q := (q.1 + 1, q.2)
  left_inv _ := by simp
  right_inv _ := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def inSphere {f : Circle → ℂ × ℝ} (hf : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ × ℝ) ∞ f) :
    SmoothCircleEmbedding (𝓡 3) Sphere₃ :=
  SmoothEmbedding.ofIsSmoothEmbedding (chart ∘ f)
    ⟨(chart_embedding.contMDiff.comp hf.contMDiff).isImmersion_of_injective_mfderiv (by simp)
        (fun z ↦ by
          rw [mfderiv_comp z (chart_embedding.contMDiff.mdifferentiableAt (by simp))
            (hf.contMDiff.mdifferentiableAt (by simp))]
          exact (chart_embedding.isImmersion.mfderiv_injective (by simp) _).comp
            (hf.isImmersion.mfderiv_injective (by simp) _)),
      chart_embedding.isEmbedding.comp hf.isEmbedding⟩

/-- The two labeled smooth components in the round sphere, in the order `(D(0), J)`
of X l.947–955. -/
def link : SmoothLinkEmbedding (𝓡 3) Sphere₃ 2 where
  component := ![inSphere strand_embedding, inSphere crossing_embedding]
  pairwiseDisjoint_range := by
    have h : Disjoint (range (inSphere strand_embedding))
        (range (inSphere crossing_embedding)) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨z, rfl⟩ ⟨u, hu⟩
      exact Set.disjoint_left.mp disjoint_components (mem_range_self z)
        ⟨u, chart_embedding.isEmbedding.injective hu⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h
    · exact h.symm
    · exact (hij rfl).elim

/-- After forgetting the other component, each knot in the round sphere is an ambient
homeomorphic image of the stereographic image of a round planar circle (X l.929–930, 958–960).
The homeomorphisms carry the full parametrizations. -/
theorem components_unknotted :
    (∃ e : Sphere₃ ≃ₜ Sphere₃,
      ∀ z : Circle, e (chart (↑(z : ℂ).re, (z : ℂ).im)) = link 0 z) ∧
    (∃ e : Sphere₃ ≃ₜ Sphere₃,
      ∀ z : Circle, e (chart (z, 0)) = link 1 z) := by
  constructor
  · exact ⟨extendChart straightenCoordinates, fun z ↦
      (extendChart_apply _ _).trans (congrArg chart (straightenCoordinates_circle z))⟩
  · exact ⟨extendChart translateCircle, fun _ ↦ extendChart_apply _ _⟩

/-- The coordinate orientation of the ambient Euclidean four-space. -/
abbrev ambientOrientation := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation

end ExoticS4.KnotBar.Satellite.FourPlat
