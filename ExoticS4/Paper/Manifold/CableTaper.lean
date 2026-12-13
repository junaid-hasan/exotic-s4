module

public import ExoticS4.Paper.Manifold.CableEndExchange

/-!
# Radial taper at the filled C end

At the cone the raw annular radius reaches the endpoint of the filling
annulus. Away from the cone the transverse coordinate tends to zero toward
the omitted bundle base point. This is the radial reparametrization for a
tapered cable attachment (X l.514–523, 619–623).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.CableBar

noncomputable section

private def taperLower (z : ℂ) : ℝ := 1 / 2 + 200 * Complex.normSq z

/-- The raw C annular radius, using the orbit and the bar collar radius. -/
def taperedRadius (z : ℂ) (r : Band) : ℝ :=
  5 / 2 - r.val + 200 * Complex.normSq z +
    Complex.normSq z * ((2 - r.val) / (r.val - 1 / 2))

private theorem continuous_taperedRadius :
    Continuous (fun p : ℂ × Band ↦ taperedRadius p.1 p.2) := by
  have hz : Continuous (fun p : ℂ × Band ↦ Complex.normSq p.1) :=
    Complex.continuous_normSq.comp continuous_fst
  have hr : Continuous (fun p : ℂ × Band ↦ p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  exact ((continuous_const.sub hr).add (continuous_const.mul hz)).add
    (hz.mul ((continuous_const.sub hr).div (hr.sub continuous_const)
      (fun p ↦ sub_ne_zero.mpr p.2.property.1.ne')))

private theorem taperedRadius_gt (z : ℂ) (r : Band) :
    taperLower z < taperedRadius z r := by
  have h := mul_nonneg (Complex.normSq_nonneg z)
    (div_nonneg (sub_nonneg.mpr r.property.2.le) (sub_nonneg.mpr r.property.1.le))
  unfold taperLower taperedRadius
  linarith [r.property.2]

private theorem taperedRadius_antitone (z : ℂ) {r s : Band} (hrs : r.val < s.val) :
    taperedRadius z s < taperedRadius z r := by
  have h : (2 - s.val) / (s.val - 1 / 2) ≤ (2 - r.val) / (r.val - 1 / 2) := by
    rw [div_le_div_iff₀ (sub_pos.mpr s.property.1) (sub_pos.mpr r.property.1)]
    nlinarith
  unfold taperedRadius
  linarith [mul_le_mul_of_nonneg_left h (Complex.normSq_nonneg z)]

/-- Possible raw annular radii in the tapered C chart. At zero orbit the
radius must remain within the filling block (X l.514–523). -/
def TaperedRadii : TopologicalSpace.Opens (ℂ × ℝ) :=
  ⟨{p | taperLower p.1 < p.2 ∧ (p.1 ≠ 0 ∨ p.2 < 2)},
    (isOpen_lt (continuous_const.add (continuous_const.mul
      (Complex.continuous_normSq.comp continuous_fst))) continuous_snd).inter
      ((isOpen_ne_fun continuous_fst continuous_const).union
        (isOpen_lt continuous_snd continuous_const))⟩

private theorem taperedRadius_mem (z : ℂ) (r : Band) :
    (z, taperedRadius z r) ∈ TaperedRadii := by
  refine ⟨taperedRadius_gt z r, ?_⟩
  by_cases hz : z = 0
  · right
    have hr := r.property.1
    simp [taperedRadius, hz]
    linarith
  · exact Or.inl hz

private def taperDiscriminant (z : ℂ) (ρ : ℝ) : ℝ :=
  2 + 199 * Complex.normSq z - ρ

private def taperTime (z : ℂ) (ρ : ℝ) : ℝ :=
  let a := taperDiscriminant z ρ
  (a + Real.sqrt (a ^ 2 + 6 * Complex.normSq z)) / 2

private theorem taperTime_pos (p : TaperedRadii) : 0 < taperTime p.val.1 p.val.2 := by
  let a := taperDiscriminant p.val.1 p.val.2
  change 0 < (a + Real.sqrt (a ^ 2 + 6 * Complex.normSq p.val.1)) / 2
  apply div_pos _ (by norm_num)
  rcases p.property.2 with hz | hρ
  · have hd : 0 < Complex.normSq p.val.1 := Complex.normSq_pos.mpr hz
    have hs : |a| < Real.sqrt (a ^ 2 + 6 * Complex.normSq p.val.1) := by
      apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [sq_abs, Real.sq_sqrt (by positivity)]
      linarith
    linarith [neg_le_abs a]
  · have ha : 0 < a := by
      dsimp [a, taperDiscriminant]
      linarith [Complex.normSq_nonneg p.val.1]
    exact add_pos_of_pos_of_nonneg ha (Real.sqrt_nonneg _)

private theorem taperTime_sq (z : ℂ) (ρ : ℝ) :
    let t := taperTime z ρ
    t ^ 2 - taperDiscriminant z ρ * t = (3 / 2) * Complex.normSq z := by
  let a := taperDiscriminant z ρ
  have h : 0 ≤ a ^ 2 + 6 * Complex.normSq z :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
  have hs := Real.sq_sqrt h
  change ((a + Real.sqrt (a ^ 2 + 6 * Complex.normSq z)) / 2) ^ 2 -
    a * ((a + Real.sqrt (a ^ 2 + 6 * Complex.normSq z)) / 2) = _
  nlinarith

private theorem taperTime_radius (p : TaperedRadii) :
    let t := taperTime p.val.1 p.val.2
    p.val.2 = 2 - t + 200 * Complex.normSq p.val.1 +
      Complex.normSq p.val.1 * ((3 / 2 - t) / t) := by
  let t := taperTime p.val.1 p.val.2
  let d := Complex.normSq p.val.1
  have ht : 0 < t := taperTime_pos p
  have hd : t ^ 2 - (2 + 199 * d - p.val.2) * t = (3 / 2) * d :=
    taperTime_sq p.val.1 p.val.2
  change p.val.2 = 2 - t + 200 * d + d * ((3 / 2 - t) / t)
  apply mul_right_cancel₀ ht.ne'
  rw [add_mul, mul_assoc d, div_mul_cancel₀ _ ht.ne']
  nlinarith [hd]

private theorem taperTime_lt (p : TaperedRadii) : taperTime p.val.1 p.val.2 < 3 / 2 := by
  let t := taperTime p.val.1 p.val.2
  let d := Complex.normSq p.val.1
  have ht : 0 < t := taperTime_pos p
  have he : p.val.2 = 2 - t + 200 * d + d * ((3 / 2 - t) / t) := taperTime_radius p
  have hlow : 1 / 2 + 200 * d < p.val.2 := p.property.1
  by_contra! h
  have hm : d * ((3 / 2 - t) / t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht.le)
  linarith

private def inverseRadius (p : TaperedRadii) : Band :=
  ⟨taperTime p.val.1 p.val.2 + 1 / 2, by
    constructor
    · linarith [taperTime_pos p]
    · linarith [taperTime_lt p]⟩

private theorem taperedRadius_inverseRadius (p : TaperedRadii) :
    taperedRadius p.val.1 (inverseRadius p) = p.val.2 := by
  let t := taperTime p.val.1 p.val.2
  let d := Complex.normSq p.val.1
  change 5 / 2 - (t + 1 / 2) + 200 * d + d * ((2 - (t + 1 / 2)) /
    ((t + 1 / 2) - 1 / 2)) = _
  rw [show (5 / 2 : ℝ) - (t + 1 / 2) = 2 - t by ring,
    show (2 : ℝ) - (t + 1 / 2) = 3 / 2 - t by ring, add_sub_cancel_right]
  exact (taperTime_radius p).symm

private theorem inverseRadius_taperedRadius (z : ℂ) (r : Band) :
    inverseRadius ⟨(z, taperedRadius z r), taperedRadius_mem z r⟩ = r := by
  let p : TaperedRadii := ⟨(z, taperedRadius z r), taperedRadius_mem z r⟩
  have he : taperedRadius z (inverseRadius p) = taperedRadius z r :=
    taperedRadius_inverseRadius p
  apply Subtype.ext
  rcases lt_trichotomy (inverseRadius p).val r.val with h | h | h
  · exact ((taperedRadius_antitone z h).ne he.symm).elim
  · exact h
  · exact ((taperedRadius_antitone z h).ne he).elim

/-- The inverse taper works also over the filled cone. Its formula is the
positive solution of the quadratic equation for the collar radius. -/
def taperRadiiHomeomorph : (ℂ × Band) ≃ₜ TaperedRadii where
  toFun p := ⟨(p.1, taperedRadius p.1 p.2), taperedRadius_mem p.1 p.2⟩
  invFun p := (p.val.1, inverseRadius p)
  left_inv p := Prod.ext rfl (inverseRadius_taperedRadius _ _)
  right_inv p := Subtype.ext (Prod.ext rfl (taperedRadius_inverseRadius p))
  continuous_toFun := (continuous_fst.prodMk continuous_taperedRadius).subtype_mk _
  continuous_invFun := by
    have hval : Continuous (Subtype.val : TaperedRadii → ℂ × ℝ) := continuous_subtypeVal
    have hz := continuous_fst.comp hval
    have hρ := continuous_snd.comp hval
    have hd := Complex.continuous_normSq.comp hz
    have ha : Continuous (fun p : TaperedRadii ↦ taperDiscriminant p.val.1 p.val.2) :=
      (continuous_const.add (continuous_const.mul hd)).sub hρ
    refine hz.prodMk (?_ : Continuous inverseRadius)
    apply Continuous.subtype_mk
    change Continuous fun p : TaperedRadii ↦ taperTime p.val.1 p.val.2 + 1 / 2
    exact ((ha.add (Real.continuous_sqrt.comp ((ha.pow 2).add (continuous_const.mul hd)))).div_const
      2).add continuous_const

/-- The image of the tapered collar in the original weighted C coordinates. -/
def TaperedBlock : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{q | (seamSevenOrbitValue q, ‖q.2‖) ∈ TaperedRadii ∧
      seamSevenOrbitValue q ∈ RightOrbit},
    (TaperedRadii.isOpen.preimage
      (contDiff_seamSevenOrbitValue.continuous.prodMk continuous_snd.norm)).inter
      (RightOrbit.isOpen.preimage contDiff_seamSevenOrbitValue.continuous)⟩

private def taperedCoordinates (p : Section × Band) : ℂ × ℂ :=
  let r := taperedRadius (sectionOrbit p.1.val) p.2
  (p.1.val.1 / (Real.sqrt r : ℂ), (r : ℂ) * (p.1.val.2 : ℂ))

private theorem taper_rpos (z : ℂ) (r : Band) : 0 < taperedRadius z r :=
  (show 0 ≤ taperLower z from by unfold taperLower; linarith [Complex.normSq_nonneg z]).trans_lt
    (taperedRadius_gt z r)

private theorem taperedCoordinates_beta (p : Section × Band) :
    ‖(taperedCoordinates p).2‖ = taperedRadius (sectionOrbit p.1.val) p.2 := by
  simp [taperedCoordinates, Real.norm_of_nonneg (taper_rpos _ _).le]

private theorem taperedCoordinates_orbit (p : Section × Band) :
    seamSevenOrbitValue (taperedCoordinates p) = sectionOrbit p.1.val := by
  simp only [taperedCoordinates, seamSevenOrbitValue, div_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (taper_rpos _ _).le, sectionOrbit]
  let r := taperedRadius (sectionOrbit p.1.val) p.2
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (taper_rpos _ _).ne'
  change p.1.val.1 ^ 2 / (r : ℂ) * ((r : ℂ) * (p.1.val.2 : ℂ)) = _
  field_simp [hr]

private theorem taperedCoordinates_mem (p : Section × Band) :
    taperedCoordinates p ∈ TaperedBlock := by
  change (seamSevenOrbitValue (taperedCoordinates p), ‖(taperedCoordinates p).2‖) ∈
    TaperedRadii ∧ seamSevenOrbitValue (taperedCoordinates p) ∈ RightOrbit
  rw [taperedCoordinates_orbit, taperedCoordinates_beta]
  exact ⟨taperedRadius_mem _ _, p.1.property⟩

private theorem taperedBlock_pos (q : TaperedBlock) : 0 < ‖q.val.2‖ := by
  have h := q.property.1.1
  change taperLower (seamSevenOrbitValue q.val) < ‖q.val.2‖ at h
  unfold taperLower at h
  linarith [Complex.normSq_nonneg (seamSevenOrbitValue q.val)]

private def taperSplit (q : TaperedBlock) : ℂ × Circle :=
  ((Real.sqrt ‖q.val.2‖ : ℂ) * q.val.1,
    PantsShear.circlePhase q.val.2 (norm_pos_iff.mp (taperedBlock_pos q)))

private theorem taperSplit_orbit (q : TaperedBlock) :
    sectionOrbit (taperSplit q) = seamSevenOrbitValue q.val := by
  simp only [taperSplit, sectionOrbit, PantsShear.circlePhase, PantsShear.phase,
    seamSevenOrbitValue, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (taperedBlock_pos q).le]
  field_simp [Complex.ofReal_ne_zero.mpr (taperedBlock_pos q).ne']

private def taperUnsplit (q : TaperedBlock) : Section × Band :=
  (⟨taperSplit q, by
      change sectionOrbit (taperSplit q) ∈ RightOrbit
      rw [taperSplit_orbit]
      exact q.property.2⟩,
    inverseRadius ⟨(seamSevenOrbitValue q.val, ‖q.val.2‖), q.property.1⟩)

private theorem taperUnsplit_radius (q : TaperedBlock) :
    taperedRadius (sectionOrbit (taperUnsplit q).1.val) (taperUnsplit q).2 = ‖q.val.2‖ :=
  (congrArg (fun z ↦ taperedRadius z (taperUnsplit q).2) (taperSplit_orbit q)).trans
    (taperedRadius_inverseRadius ⟨(seamSevenOrbitValue q.val, ‖q.val.2‖), q.property.1⟩)

private theorem taperRight_inverse (q : TaperedBlock) :
    taperedCoordinates (taperUnsplit q) = q.val := by
  let r := ‖q.val.2‖
  have hr : 0 < r := taperedBlock_pos q
  have h1 : (Real.sqrt r : ℂ) * q.val.1 / (Real.sqrt r : ℂ) = q.val.1 :=
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne')
  have h2 : (r : ℂ) * (q.val.2 / (r : ℂ)) = q.val.2 := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  unfold taperedCoordinates
  rw [taperUnsplit_radius]
  exact Prod.ext h1 h2

private theorem taperLeft_inverse (p : Section × Band) :
    taperUnsplit ⟨taperedCoordinates p, taperedCoordinates_mem p⟩ = p := by
  let q : TaperedBlock := ⟨taperedCoordinates p, taperedCoordinates_mem p⟩
  let r := taperedRadius (sectionOrbit p.1.val) p.2
  have hr : 0 < r := taper_rpos _ _
  have hb : ‖q.val.2‖ = r := taperedCoordinates_beta p
  have ho : seamSevenOrbitValue q.val = sectionOrbit p.1.val := taperedCoordinates_orbit p
  have h1 : (taperSplit q).1 = p.1.val.1 := calc
    _ = (Real.sqrt ‖q.val.2‖ : ℂ) * (p.1.val.1 / (Real.sqrt r : ℂ)) := rfl
    _ = (Real.sqrt r : ℂ) * (p.1.val.1 / (Real.sqrt r : ℂ)) := by rw [hb]
    _ = _ := by rw [← mul_div_assoc,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne')]
  have h2 : ((taperSplit q).2 : ℂ) = (p.1.val.2 : ℂ) := calc
    _ = (r : ℂ) * (p.1.val.2 : ℂ) / (‖q.val.2‖ : ℂ) := rfl
    _ = (r : ℂ) * (p.1.val.2 : ℂ) / (r : ℂ) := by rw [hb]
    _ = _ := mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')
  have hs : (taperUnsplit q).1 = p.1 := Subtype.ext (Prod.ext h1 (Circle.ext h2))
  have he : (⟨(seamSevenOrbitValue q.val, ‖q.val.2‖), q.property.1⟩ : TaperedRadii) =
      ⟨(sectionOrbit p.1.val, r), taperedRadius_mem _ _⟩ := Subtype.ext (Prod.ext ho hb)
  have ht : (taperUnsplit q).2 = p.2 :=
    (congrArg inverseRadius he).trans (inverseRadius_taperedRadius _ _)
  exact Prod.ext hs ht

/-- The full C section and its bar radius parametrize an open tapered collar
in the weighted coordinates, including the exceptional axis. -/
def taperedProduct : Section × Band ≃ₜ TaperedBlock where
  toFun p := ⟨taperedCoordinates p, taperedCoordinates_mem p⟩
  invFun := taperUnsplit
  left_inv := taperLeft_inverse
  right_inv q := Subtype.ext (taperRight_inverse q)
  continuous_toFun := by
    have hz : Continuous (fun p : Section × Band ↦ sectionOrbit p.1.val) :=
      continuous_sectionOrbit.comp (continuous_subtypeVal.comp continuous_fst)
    have hv : Continuous (fun p : Section × Band ↦
        (sectionOrbit p.1.val, p.2)) := hz.prodMk continuous_snd
    have hr := continuous_taperedRadius.comp hv
    have hf : Continuous (fun p : Section × Band ↦ p.1.val.1) :=
      continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)
    have hq : Continuous (fun p : Section × Band ↦ (p.1 : ℂ × Circle)) :=
      continuous_subtypeVal.comp continuous_fst
    have hφ : Continuous (fun p : Section × Band ↦ (p.1.val.2 : ℂ)) :=
      continuous_subtypeVal.comp (continuous_snd.comp hq)
    exact ((hf.div (Complex.ofRealCLM.continuous.comp (Real.continuous_sqrt.comp hr))
      (fun p ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (taper_rpos _ _)).ne')).prodMk
      ((Complex.ofRealCLM.continuous.comp hr).mul hφ)).subtype_mk _
  continuous_invFun := by
    have hq : Continuous (fun q : TaperedBlock ↦ q.val) := continuous_subtypeVal
    have hβ := continuous_snd.comp hq
    have hα := continuous_fst.comp hq
    have hz := contDiff_seamSevenOrbitValue.continuous.comp hq
    have hR : Continuous (fun q : TaperedBlock ↦
        (⟨(seamSevenOrbitValue q.val, ‖q.val.2‖), q.property.1⟩ : TaperedRadii)) :=
      (hz.prodMk hβ.norm).subtype_mk _
    have ht := continuous_snd.comp (taperRadiiHomeomorph.symm.continuous.comp hR)
    have hp : Continuous (fun q : TaperedBlock ↦ taperSplit q) :=
      (((Complex.ofRealCLM.continuous.comp (Real.continuous_sqrt.comp hβ.norm)).mul hα).prodMk
        ((PantsShear.contDiffOn_phase.continuousOn.comp_continuous hβ
          (fun q ↦ norm_pos_iff.mp (taperedBlock_pos q))).subtype_mk _))
    exact (hp.subtype_mk _).prodMk ht

theorem taperedBlock_subset (q : TaperedBlock) : q.val ∈ seamSevenWeightedChart.target := by
  have hβ := taperedBlock_pos q
  have hρ := q.property.1.1
  have ho := q.property.2
  rw [seamSevenWeightedChart_target]
  refine ⟨?_, ho.1, ho.2, ?_⟩
  · have hEq : ‖seamSevenOrbitValue q.val‖ = ‖q.val.1‖ ^ 2 * ‖q.val.2‖ := by
      rw [seamSevenOrbitValue, norm_mul, norm_pow]
    change 1 / 2 + 200 * Complex.normSq (seamSevenOrbitValue q.val) < ‖q.val.2‖ at hρ
    rw [Complex.normSq_eq_norm_sq] at hρ
    have hBound : 16 * ‖seamSevenOrbitValue q.val‖ < ‖q.val.2‖ := by
      nlinarith [sq_nonneg (20 * ‖seamSevenOrbitValue q.val‖ - 4 / 5)]
    rw [hEq] at hBound
    have hs : ‖q.val.1‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      apply lt_of_mul_lt_mul_right _ hβ.le
      nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hs
  · rcases q.property.1.2 with hz | hsmall
    · exact Or.inl ⟨fun h ↦ hz (by simp [seamSevenOrbitValue, h]), norm_pos_iff.mp hβ⟩
    · have hρ' : 1 / 2 + 200 * Complex.normSq (seamSevenOrbitValue q.val) < ‖q.val.2‖ := hρ
      exact Or.inr ⟨by linarith [Complex.normSq_nonneg (seamSevenOrbitValue q.val), hρ'], hsmall⟩

private abbrev diskModel := 𝓘(ℝ, ℂ)
private abbrev weightedModel := 𝓘(ℝ, ℂ × ℂ)
private abbrev sectionModel := diskModel.prod (𝓡 1)
private abbrev collarModel := sectionModel.prod 𝓘(ℝ)

attribute [local instance] finrank_real_complex_fact'

private instance : ContMDiffMul diskModel ∞ ℂ where
  contMDiff_mul := by
    change ContMDiff (diskModel.prod diskModel) diskModel ∞ (fun p : ℂ × ℂ ↦ p.1 * p.2)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd).contMDiff

private instance : ContMDiffInv₀ diskModel ∞ ℂ where
  contMDiffAt_inv₀ _ h := (contDiffAt_inv ℝ h).contMDiffAt

private theorem smooth_normSq : ContDiff ℝ ∞ Complex.normSq := by
  change ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.normSq z)
  rw [show (fun z : ℂ ↦ Complex.normSq z) = fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 from
    funext (fun z ↦ by simp [Complex.normSq_apply, sq])]
  exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

private theorem contMDiff_taperedCoordinates :
    ContMDiff collarModel weightedModel ∞ taperedCoordinates := by
  have hr : ContMDiff collarModel 𝓘(ℝ) ∞ (fun p : Section × Band ↦ p.2.val) :=
    (contMDiff_subtypeVal (U := bandOpens)).comp contMDiff_snd
  have hp : ContMDiff collarModel sectionModel ∞ (fun p : Section × Band ↦ p.1.val) :=
    contMDiff_subtypeVal.comp contMDiff_fst
  have hz : ContMDiff collarModel diskModel ∞ (fun p : Section × Band ↦ sectionOrbit p.1.val) :=
    (OrbitMatch.sectionOrbit_contMDiff Section).comp contMDiff_fst
  have hd : ContMDiff collarModel 𝓘(ℝ) ∞
      (fun p : Section × Band ↦ Complex.normSq (sectionOrbit p.1.val)) :=
    smooth_normSq.contMDiff.comp hz
  have hf : ContMDiff collarModel 𝓘(ℝ) ∞
      (fun p : Section × Band ↦ taperedRadius (sectionOrbit p.1.val) p.2) :=
    ((contMDiff_const.sub hr).add (contMDiff_const.mul hd)).add
      (hd.mul ((contMDiff_const.sub hr).div₀ (hr.sub contMDiff_const)
        (fun p ↦ sub_ne_zero.mpr p.2.property.1.ne')))
  have hs := Complex.ofRealCLM.contDiff.contMDiff.comp
    (hf.sqrt fun p ↦ (taper_rpos _ _).ne')
  have hβ := (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp (contMDiff_snd.comp hp)
  exact ((contMDiff_fst.comp hp).div₀ hs (fun p ↦
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (taper_rpos _ _)).ne')).prodMk_space
      ((Complex.ofRealCLM.contDiff.contMDiff.comp hf).mul hβ)

private theorem taperedDiscriminant_pos (p : TaperedRadii) :
    0 < taperDiscriminant p.val.1 p.val.2 ^ 2 + 6 * Complex.normSq p.val.1 := by
  rcases p.property.2 with hz | hρ
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (by norm_num) (Complex.normSq_pos.mpr hz))
  · have ha : 0 < taperDiscriminant p.val.1 p.val.2 := by
      unfold taperDiscriminant
      linarith [Complex.normSq_nonneg p.val.1]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos ha)
      (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))

private theorem contMDiff_taperUnsplit :
    ContMDiff weightedModel collarModel ∞ taperUnsplit := by
  have hq : ContMDiff weightedModel weightedModel ∞ (Subtype.val : TaperedBlock → ℂ × ℂ) :=
    contMDiff_subtypeVal
  have hα : ContMDiff weightedModel diskModel ∞ (fun q : TaperedBlock ↦ q.val.1) :=
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℂ × ℂ → ℂ)).contMDiff.comp hq
  have hβ : ContMDiff weightedModel diskModel ∞ (fun q : TaperedBlock ↦ q.val.2) :=
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℂ × ℂ → ℂ)).contMDiff.comp hq
  have hβ₀ (q : TaperedBlock) : q.val.2 ≠ 0 :=
    norm_pos_iff.mp (taperedBlock_pos q)
  have hρ : ContMDiff weightedModel 𝓘(ℝ) ∞ (fun q : TaperedBlock ↦ ‖q.val.2‖) := by
    rw [← contMDiffOn_univ]
    exact ((contDiffOn_id : ContDiffOn ℝ ∞ (id : ℂ → ℂ) {z | z ≠ 0}).norm ℂ
      (fun _ hz ↦ hz)).contMDiffOn.comp hβ.contMDiffOn (fun q _ ↦ hβ₀ q)
  have hz := contDiff_seamSevenOrbitValue.contMDiff.comp hq
  have hd := smooth_normSq.contMDiff.comp hz
  have ha : ContMDiff weightedModel 𝓘(ℝ) ∞ (fun q : TaperedBlock ↦
      taperDiscriminant (seamSevenOrbitValue q.val) ‖q.val.2‖) :=
    (contMDiff_const.add (contMDiff_const.mul hd)).sub hρ
  have hrad : ContMDiff weightedModel 𝓘(ℝ) ∞ (fun q : TaperedBlock ↦
      taperDiscriminant (seamSevenOrbitValue q.val) ‖q.val.2‖ ^ 2 +
        6 * Complex.normSq (seamSevenOrbitValue q.val)) :=
    (ha.pow 2).add (contMDiff_const.mul hd)
  have hs := hrad.sqrt (fun q ↦ (taperedDiscriminant_pos
    ⟨(seamSevenOrbitValue q.val, ‖q.val.2‖), q.property.1⟩).ne')
  have ht : ContMDiff weightedModel 𝓘(ℝ) ∞ (fun q : TaperedBlock ↦ (taperUnsplit q).2.val) :=
    ((ha.add hs).div_const 2).add contMDiff_const
  have hroot := Complex.ofRealCLM.contDiff.contMDiff.comp
    (hρ.sqrt fun q ↦ (taperedBlock_pos q).ne')
  have hϕ : ContMDiff weightedModel diskModel ∞ (fun q : TaperedBlock ↦
      ((taperSplit q).2 : ℂ)) :=
    PantsShear.contDiffOn_phase.contMDiffOn.comp_contMDiff hβ hβ₀
  have hsect : ContMDiff weightedModel sectionModel ∞ (fun q : TaperedBlock ↦
      (taperUnsplit q).1) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff Section _).mp
      ((hroot.mul hα).prodMk (hϕ.codRestrict_sphere (fun q ↦ (taperSplit q).2.property)))
  exact hsect.prodMk ((TauCeti.ContMDiff.subtypeVal_comp_iff bandOpens _).mp ht)

/-- The taper is a smooth product collar including at the exceptional axis
(X l.514–523, 619–623). -/
def taperedProductDiffeomorph : (Section × Band) ≃ₘ⟮collarModel, weightedModel⟯ TaperedBlock where
  toEquiv := taperedProduct.toEquiv
  contMDiff_toFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff TaperedBlock _).mp contMDiff_taperedCoordinates
  contMDiff_invFun := contMDiff_taperUnsplit

/-- The actual B-to-C weighted coordinate comparison of the tapered product.
It includes the two exceptional axes (X l.619–623, 646–647). -/
def taperedOverlapDiffeomorph : seamSixSet ≃ₘ⟮weightedModel, weightedModel⟯ TaperedBlock :=
  seamSixProductDiffeomorph.trans (matchedLeftDiffeomorph.trans taperedProductDiffeomorph)

theorem taperedProduct_radius (p : Section × Band) :
    ‖(taperedProduct p).val.2‖ = taperedRadius (sectionOrbit p.1.val) p.2 :=
  taperedCoordinates_beta p

theorem taperedProduct_orbit (p : Section × Band) :
    seamSevenOrbitValue (taperedProduct p).val = sectionOrbit p.1.val :=
  taperedCoordinates_orbit p

/-- Tapering changes only the positive size of the transverse coordinate.
Its phase continues to read the same slopes (X l.619–623, 646–647). -/
theorem taperedProduct_transverse_phase (p : Section × Band) :
    PantsShear.phase (taperedProduct p).val.1 = PantsShear.phase p.1.val.1 := by
  let r := taperedRadius (sectionOrbit p.1.val) p.2
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr (taper_rpos _ _)
  change PantsShear.phase (p.1.val.1 / (Real.sqrt r : ℂ)) = PantsShear.phase p.1.val.1
  rw [PantsShear.phase, PantsShear.phase, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hs.le, Complex.ofReal_div]
  by_cases hz : p.1.val.1 = 0
  · simp [hz]
  · field_simp [Complex.ofReal_ne_zero.mpr hs.ne',
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]

theorem taperedProduct_second_phase (p : Section × Band) :
    PantsShear.phase (taperedProduct p).val.2 = p.1.val.2 := by
  change PantsShear.phase ((taperedRadius (sectionOrbit p.1.val) p.2 : ℂ) *
    (p.1.val.2 : ℂ)) = p.1.val.2
  exact PantsShear.phase_pos_mul (taper_rpos _ _) _

/-- Normal tapering commutes with the C regular-fiber action, including at the
cone (X l.620–623). -/
theorem taperedProduct_weightedRotate (u : Circle) (p : Section × Band) :
    let q : Section := ⟨OrbitMatch.weightedRotate u p.1.val, by
      change sectionOrbit (OrbitMatch.weightedRotate u p.1.val) ∈ RightOrbit
      rw [OrbitMatch.weightedRotate_orbit]
      exact p.1.property⟩
    (taperedProduct (q, p.2)).val = seamSevenRotate u (taperedProduct p).val := by
  intro q
  have hq : sectionOrbit q.val = sectionOrbit p.1.val := OrbitMatch.weightedRotate_orbit _ _
  change taperedCoordinates (q, p.2) = seamSevenRotate u (taperedCoordinates p)
  unfold taperedCoordinates seamSevenRotate
  dsimp only
  rw [hq]
  refine Prod.ext ?_ ?_
  · change ((u : ℂ) * p.1.val.1) / _ = (u : ℂ) * (p.1.val.1 / _)
    ring
  · simp only [q, OrbitMatch.weightedRotate, Circle.coe_mul, Circle.coe_inv, Circle.coe_pow,
      ← inv_pow]
    ring

/-- The actual tapered match reverses the regular fiber in the weighted
coordinates, including its action at either exceptional axis (X l.620). -/
theorem taperedOverlap_regular (u : Circle) (q : seamSixSet) :
    let q' : seamSixSet := ⟨seamSixRotate u q.val, seamSixRotate_mem u q.property⟩
    (taperedOverlapDiffeomorph q').val =
      seamSevenRotate u⁻¹ (taperedOverlapDiffeomorph q).val := by
  intro q'
  let b := seamSixProduct q
  let b' : LeftSection := ⟨OrbitMatch.weightedRotate u⁻¹ b.1.val, by
    change sectionOrbit (OrbitMatch.weightedRotate u⁻¹ b.1.val) ∈ LeftOrbit
    rw [OrbitMatch.weightedRotate_orbit]
    exact b.1.property⟩
  have h₁ : (seamSixProduct q').1 = b' := by
    obtain ⟨hα, hβ⟩ := seamSixProduct_regular_reverse u q
    apply Subtype.ext
    apply Prod.ext hα
    exact Circle.ext (by simpa [b', b, OrbitMatch.weightedRotate, inv_pow] using hβ)
  have h₂ : (seamSixProduct q').2 = b.2 := by
    apply Subtype.ext
    change ‖(u : ℂ) ^ (2 : ℤ) * q.val.2‖ = ‖q.val.2‖
    simp
  have h : seamSixProduct q' = (b', b.2) := Prod.ext h₁ h₂
  change (taperedProduct (matchedLeftParameters (seamSixProduct q'))).val =
    seamSevenRotate u⁻¹ (taperedProduct (matchedLeftParameters b)).val
  rw [h]
  let p := matchedLeftParameters b
  have hs : (matchedLeftParameters (b', b.2)).1.val =
      OrbitMatch.weightedRotate u⁻¹ p.1.val :=
    sectionEndExchange_weightedRotate u⁻¹ b.1
  have hp : matchedLeftParameters (b', b.2) =
      (⟨OrbitMatch.weightedRotate u⁻¹ p.1.val, by
        change sectionOrbit (OrbitMatch.weightedRotate u⁻¹ p.1.val) ∈ RightOrbit
        rw [OrbitMatch.weightedRotate_orbit]
        exact p.1.property⟩, p.2) := Prod.ext (Subtype.ext hs) rfl
  rw [hp]
  exact taperedProduct_weightedRotate u⁻¹ p

/-- The tapered right end in the original corner-filled core (X l.514–523,
619–623). -/
def taperedRightCollar (p : Section × Band) : OSpace :=
  seamSevenWeightedChart.symm (taperedProduct p).val

theorem isOpenEmbedding_taperedRightCollar : IsOpenEmbedding taperedRightCollar := by
  let f : TaperedBlock → seamSevenWeightedChart.target := fun p ↦
    ⟨p.val, taperedBlock_subset p⟩
  have hf : IsOpenEmbedding f :=
    (seamSevenWeightedChart.open_target.isOpenEmbedding_subtypeVal).of_comp f
      TaperedBlock.isOpen.isOpenEmbedding_subtypeVal
  exact seamSevenWeightedChart.open_source.isOpenEmbedding_subtypeVal.comp
    (seamSevenWeightedChart.symm.toHomeomorphSourceTarget.isOpenEmbedding.comp
      (hf.comp taperedProduct.isOpenEmbedding))

/-- Bar 67 with the original B end and the tapered C end, in the same
section and interval parameters (X l.619–623). -/
def taperedEndCollars : EndCollars where
  left := matchedEndCollars.left
  left_open := matchedEndCollars.left_open
  right := taperedRightCollar
  right_open := isOpenEmbedding_taperedRightCollar
  disjoint := leftProductCollar_disjoint_weightedC.mono
    matchedEndCollars_left_subset (by
      rintro _ ⟨p, rfl⟩
      exact seamSevenWeightedChart.map_target (taperedBlock_subset (taperedProduct p)))

/-- The open cable product attached using the tapered end parameters. -/
abbrev TaperedSpace := Space taperedEndCollars

end

end ExoticS4.KnotBar.CableBar
