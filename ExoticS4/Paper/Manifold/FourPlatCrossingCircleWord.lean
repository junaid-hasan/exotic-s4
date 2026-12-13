import ExoticS4.Paper.Manifold.FourPlatCrossingAnnularTurnWord

/-!
# The crossing circle in the straightened crossing halves

The crossing circle `|w + 1| = 13 / 12` of a horizontal slice, traversed counterclockwise from its
topmost point `-1 + (13 / 12) i`, is mapped to a half by the straight slice coordinates
`w ↦ (Im w, realRoundPoint (Re w))` (no untwisting is applied here). It meets the real axis at
`-25 / 12` (after a quarter turn, going down) and at `1 / 12` (after three quarters, going up).
Its positive pieces lie in `roundCover b true`, its negative piece in `roundCover b false`.
The real gap at `-25 / 12` is outside the outer puncture and the gap at `1 / 12` is inside the inner
puncture. Their stable letters give the identity in the upper half and `g₀ * g₁⁻¹` in the
lower half. See X, lines 947–955 and 1034–1039.
-/

open TauCeti Set Topology Complex
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The point of the crossing circle `|w + 1| = 13 / 12` with the given unit phase `i * z`. -/
def crossingCirclePoint (z : Circle) : ℂ :=
  -1 + ((13 / 12 : ℝ) : ℂ) * Complex.I * (z : ℂ)

theorem norm_crossingCirclePoint_add_one (z : Circle) :
    ‖crossingCirclePoint z + 1‖ = 13 / 12 := by
  have he : crossingCirclePoint z + 1 = ((13 / 12 : ℝ) : ℂ) * Complex.I * (z : ℂ) := by
    unfold crossingCirclePoint
    ring
  rw [he, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_I, mul_one, mul_one,
    Complex.norm_real]
  norm_num

theorem crossingCirclePoint_not_mem (h : Height) (z : Circle) :
    crossingCirclePoint z ∉ strandSlice h.val := by
  intro hm
  have hn := norm_crossingCirclePoint_add_one z
  obtain ⟨hi1, hi2, ho1, ho2⟩ := strand_windows h
  have key : ∀ x : ℝ, crossingCirclePoint z = (x : ℂ) → |x + 1| = 13 / 12 := by
    intro x hx
    rw [hx] at hn
    have : (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs] at hn
    exact hn
  rw [strandSlice_eq h] at hm
  rcases hm with he | he | he | he
  · have := (abs_eq (by norm_num : (0:ℝ) ≤ 13 / 12)).1 (key _ he)
    rcases this with h1 | h1 <;> linarith
  · have := (abs_eq (by norm_num : (0:ℝ) ≤ 13 / 12)).1 (key _ he)
    rcases this with h1 | h1 <;> linarith
  · have := (abs_eq (by norm_num : (0:ℝ) ≤ 13 / 12)).1 (key _ he)
    rcases this with h1 | h1 <;> linarith
  · have := (abs_eq (by norm_num : (0:ℝ) ≤ 13 / 12)).1 (key _ he)
    rcases this with h1 | h1 <;> linarith

/-- The crossing circle as a continuous map from the unit circle to the punctured slice. -/
def crossingCircleMap (h : Height) : C(Circle, Slice h) where
  toFun z := ⟨crossingCirclePoint z, crossingCirclePoint_not_mem h z⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold crossingCirclePoint
    fun_prop

/-- The counterclockwise crossing circle in the horizontal slice, based at its top point. -/
def crossingCircleSlice (h : Height) :
    Path (crossingCircleMap h 1) (crossingCircleMap h 1) :=
  Circle.expLoop.map (crossingCircleMap h).continuous

/-- The crossing circle in the round half given by the straight slice coordinates. -/
def roundCrossingCircle (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    Path (roundSliceLevel b h hh (crossingCircleMap h 1))
      (roundSliceLevel b h hh (crossingCircleMap h 1)) :=
  (crossingCircleSlice h).map (roundSliceLevel b h hh).continuous

private def cLeft : I := ⟨1 / 4, by norm_num, by norm_num⟩
private def cRight : I := ⟨3 / 4, by norm_num, by norm_num⟩

theorem roundCrossingCircle_coordinates (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) (t : I) :
    (roundCrossingCircle b h hh t).val =
      (13 / 12 * Real.cos (2 * Real.pi * t.val),
        realRoundPoint h (-1 - 13 / 12 * Real.sin (2 * Real.pi * t.val))) := by
  change ((crossingCirclePoint (Circle.expLoop t)).im,
    realRoundPoint h (crossingCirclePoint (Circle.expLoop t)).re) = _
  unfold crossingCirclePoint
  rw [Circle.expLoop_apply, Circle.coe_exp, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
    Complex.one_im, mul_zero, zero_mul, mul_one, sub_zero, zero_sub, add_zero, zero_add, neg_zero]
  congr 2

theorem roundCrossingCircle_left (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    (roundCrossingCircle b h hh cLeft).val = (0, realRoundPoint h (-25 / 12)) := by
  rw [roundCrossingCircle_coordinates]
  have he : 2 * Real.pi * cLeft.val = Real.pi / 2 := by change 2 * Real.pi * (1 / 4)=_; ring
  rw [he, Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine Prod.ext (by simp) ?_
  exact congrArg (realRoundPoint h) (by norm_num)

theorem roundCrossingCircle_right (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    (roundCrossingCircle b h hh cRight).val = (0, realRoundPoint h (1 / 12)) := by
  rw [roundCrossingCircle_coordinates]
  have he : 2 * Real.pi * cRight.val = Real.pi / 2 + Real.pi := by
    change 2 * Real.pi * (3 / 4)=_
    ring
  rw [he, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine Prod.ext (by simp) ?_
  exact congrArg (realRoundPoint h) (by norm_num)

private theorem cover_of_weak_sign (b side : Bool) (q : roundHalf b)
    (h : 0 ≤ directed side q.val.1) : q ∈ roundCover b side := by
  by_cases hz : q.val.1 = 0
  · have hn : roundRadius q.val.2 ≠ 1 := q.property.2.resolve_left (by simp [hz])
    have hg : 0 < roundGap q.val.2 := abs_pos.mpr (sub_ne_zero.mpr hn)
    exact add_pos_of_nonneg_of_pos h hg
  · have hp : 0 < directed side q.val.1 := by
      refine lt_of_le_of_ne h ?_
      cases side
      · intro he
        exact hz (by linarith [show 0 = -q.val.1 from he])
      · exact fun he ↦ hz he.symm
    exact add_pos_of_pos_of_nonneg hp (abs_nonneg _)

/-- On the first quarter turn the circle lies in the positive transverse piece. -/
theorem roundCrossingCircle_first_mem (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) (t : I) (ht : t ≤ cLeft) :
    roundCrossingCircle b h hh t ∈ roundCover b true := by
  apply cover_of_weak_sign
  change 0 ≤ (roundCrossingCircle b h hh t).val.1
  rw [roundCrossingCircle_coordinates]
  apply mul_nonneg (by norm_num)
  apply Real.cos_nonneg_of_mem_Icc
  have hpi := Real.pi_pos
  have ht' : t.val ≤ 1 / 4 := ht
  exact ⟨by nlinarith [t.property.1], by nlinarith⟩

/-- On the lower half turn the circle lies in the negative transverse piece. -/
theorem roundCrossingCircle_middle_mem (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) (t : I) (htl : cLeft ≤ t) (htr : t ≤ cRight) :
    roundCrossingCircle b h hh t ∈ roundCover b false := by
  apply cover_of_weak_sign
  change 0 ≤ -(roundCrossingCircle b h hh t).val.1
  rw [roundCrossingCircle_coordinates]
  apply neg_nonneg.mpr
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
  have hpi := Real.pi_pos
  have htl' : 1 / 4 ≤ t.val := htl
  have htr' : t.val ≤ 3 / 4 := htr
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)

/-- On the last quarter turn the circle lies in the positive transverse piece. -/
theorem roundCrossingCircle_final_mem (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) (t : I) (ht : cRight ≤ t) :
    roundCrossingCircle b h hh t ∈ roundCover b true := by
  apply cover_of_weak_sign
  change 0 ≤ (roundCrossingCircle b h hh t).val.1
  rw [roundCrossingCircle_coordinates]
  apply mul_nonneg (by norm_num)
  rw [← Real.cos_sub_two_pi]
  apply Real.cos_nonneg_of_mem_Icc
  have hpi := Real.pi_pos
  have ht' : 3 / 4 ≤ t.val := ht
  exact ⟨by nlinarith, by nlinarith [t.property.2]⟩

private theorem circleLeft_inter (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundCrossingCircle b h hh cLeft ∈ roundIntersection b :=
  ⟨roundCrossingCircle_first_mem b h hh _ le_rfl,
    roundCrossingCircle_middle_mem b h hh _ le_rfl (by change (1:ℝ) / 4 ≤ 3 / 4; norm_num)⟩

private theorem circleRight_inter (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundCrossingCircle b h hh cRight ∈ roundIntersection b :=
  ⟨roundCrossingCircle_final_mem b h hh _ le_rfl,
    roundCrossingCircle_middle_mem b h hh _ (by change (1:ℝ) / 4 ≤ 3 / 4; norm_num) le_rfl⟩

private theorem gap_left_ne (h : Height) :
    |(-25 / 12 : ℝ)| ≠ inner h ∧ |(-25 / 12 : ℝ)| ≠ outer h := by
  obtain ⟨hi1, hi2, ho1, ho2⟩ := strand_windows h
  have : |(-25 / 12 : ℝ)| = 25 / 12 := by rw [abs_of_neg (by norm_num)]; norm_num
  rw [this]
  constructor <;> intro he <;> linarith

private theorem gap_right_ne (h : Height) :
    |(1 / 12 : ℝ)| ≠ inner h ∧ |(1 / 12 : ℝ)| ≠ outer h := by
  obtain ⟨hi1, hi2, ho1, ho2⟩ := strand_windows h
  have : |(1 / 12 : ℝ)| = 1 / 12 := abs_of_pos (by norm_num)
  rw [this]
  constructor <;> intro he <;> linarith

private theorem circleLeft_label (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundIntersectionComponent b ⟨_, circleLeft_inter b h hh⟩ = if b then 2 else 0 := by
  obtain ⟨hi1, hi2, ho1, ho2⟩ := strand_windows h
  have hn := gap_left_ne h
  have he : ((roundIntersectionProduct b ⟨_, circleLeft_inter b h hh⟩).2 : roundCut b) =
      realRoundCut b h hh (-25 / 12) hn :=
    Subtype.ext (congrArg Prod.snd (roundCrossingCircle_left b h hh))
  have habs : |(-25 / 12 : ℝ)| = 25 / 12 := by rw [abs_of_neg (by norm_num)]; norm_num
  unfold roundIntersectionComponent
  rw [he]
  cases b
  · rw [realRoundCut_lower, habs, ite_eq_left (by linarith)]
    rfl
  · rw [realRoundCut_upper, habs, ite_eq_right (by intro hc; linarith [hc.2])]
    rfl

private theorem circleRight_label (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundIntersectionComponent b ⟨_, circleRight_inter b h hh⟩ = if b then 2 else 1 := by
  obtain ⟨hi1, hi2, ho1, ho2⟩ := strand_windows h
  have hn := gap_right_ne h
  have he : ((roundIntersectionProduct b ⟨_, circleRight_inter b h hh⟩).2 : roundCut b) =
      realRoundCut b h hh (1 / 12) hn :=
    Subtype.ext (congrArg Prod.snd (roundCrossingCircle_right b h hh))
  have habs : |(1 / 12 : ℝ)| = 1 / 12 := abs_of_pos (by norm_num)
  unfold roundIntersectionComponent
  rw [he]
  cases b
  · rw [realRoundCut_lower, habs, ite_eq_right (by intro hc; linarith),
      ite_eq_left (by linarith)]
    rfl
  · rw [realRoundCut_upper, habs, ite_eq_right (by intro hc; linarith [hc.1])]
    rfl

private theorem path_three' {X : Type} [TopologicalSpace X] {a c : X}
    (γ : Path a c) (s t : I) :
    (((γ.subpath 0 s).cast γ.source.symm rfl).trans
      ((γ.subpath s t).trans ((γ.subpath t 1).cast rfl γ.target.symm))).Homotopic γ := by
  have ha := (Path.Homotopic.refl (γ.subpath 0 s)).hcomp
    (Path.Homotopic.subpath_trans_subpath γ s t 1)
  have hc := (ha.trans (Path.Homotopic.subpath_trans_subpath γ 0 s 1)).pathCast
    γ.source.symm γ.target.symm
  rw [Path.subpath_zero_one, Path.cast_trans _ _ _ rfl, Path.cast_trans _ _ _ rfl] at hc
  change (((γ.subpath 0 s).cast γ.source.symm rfl).trans
      ((γ.subpath s t).trans ((γ.subpath t 1).cast rfl γ.target.symm))).Homotopic _ at hc
  have he : (γ.cast γ.source γ.target).cast γ.source.symm γ.target.symm = γ := Path.ext rfl
  rwa [he] at hc

private def circleLeftRegion (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundOverlapRegion b (if b then 2 else 0) :=
  ⟨_, circleLeft_inter b h hh, circleLeft_label b h hh⟩

private def circleRightRegion (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundOverlapRegion b (if b then 2 else 1) :=
  ⟨_, circleRight_inter b h hh, circleRight_label b h hh⟩

private theorem cLeft_le_cRight : cLeft ≤ cRight := by
  change (1:ℝ) / 4 ≤ 3 / 4
  norm_num

private theorem circleFirst_mem (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (t : I) : (roundCrossingCircle b h hh).subpath 0 cLeft t ∈ roundCover b true := by
  have hm : ((roundCrossingCircle b h hh).subpath 0 cLeft) t ∈
      range (((roundCrossingCircle b h hh).subpath 0 cLeft) : I → roundHalf b) :=
    mem_range_self t
  rw [Path.range_subpath_of_le _ _ _ (zero_le : 0 ≤ cLeft)] at hm
  obtain ⟨s, hs, he⟩ := hm
  rw [← he]
  exact roundCrossingCircle_first_mem b h hh s hs.2

private theorem circleMiddle_mem (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (t : I) : (roundCrossingCircle b h hh).subpath cLeft cRight t ∈ roundCover b false := by
  have hm : ((roundCrossingCircle b h hh).subpath cLeft cRight) t ∈
      range (((roundCrossingCircle b h hh).subpath cLeft cRight) : I → roundHalf b) :=
    mem_range_self t
  rw [Path.range_subpath_of_le _ _ _ cLeft_le_cRight] at hm
  obtain ⟨s, hs, he⟩ := hm
  rw [← he]
  exact roundCrossingCircle_middle_mem b h hh s hs.1 hs.2

private theorem circleLast_mem (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (t : I) : (roundCrossingCircle b h hh).subpath cRight 1 t ∈ roundCover b true := by
  have hm : ((roundCrossingCircle b h hh).subpath cRight 1) t ∈
      range (((roundCrossingCircle b h hh).subpath cRight 1) : I → roundHalf b) :=
    mem_range_self t
  rw [Path.range_subpath_of_le _ _ _ (unitInterval.le_one cRight)] at hm
  obtain ⟨s, hs, he⟩ := hm
  rw [← he]
  exact roundCrossingCircle_final_mem b h hh s hs.1

/-- The top point of the crossing circle, as a point of the positive transverse piece. -/
def roundCrossingCircleBase (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundCover b true :=
  ⟨roundSliceLevel b h hh (crossingCircleMap h 1), by
    rw [← (roundCrossingCircle b h hh).source]
    exact roundCrossingCircle_first_mem b h hh 0 (zero_le : 0 ≤ cLeft)⟩

private def circleLeftPoint (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (side : Bool) : roundCover b side :=
  ⟨roundCrossingCircle b h hh cLeft, by
    cases side
    · exact (circleLeft_inter b h hh).2
    · exact (circleLeft_inter b h hh).1⟩

private def circleRightPoint (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (side : Bool) : roundCover b side :=
  ⟨roundCrossingCircle b h hh cRight, by
    cases side
    · exact (circleRight_inter b h hh).2
    · exact (circleRight_inter b h hh).1⟩

private def circleFirstArc (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    Path (roundCrossingCircleBase b h hh) (circleLeftPoint b h hh true) :=
  (restrictPath ((roundCrossingCircle b h hh).subpath 0 cLeft) (roundCover b true)
    (circleFirst_mem b h hh)).cast
      (Subtype.ext (roundCrossingCircle b h hh).source.symm) rfl

private def circleMiddleArc (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    Path (circleLeftPoint b h hh false) (circleRightPoint b h hh false) :=
  restrictPath ((roundCrossingCircle b h hh).subpath cLeft cRight) (roundCover b false)
    (circleMiddle_mem b h hh)

private def circleLastArc (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    Path (circleRightPoint b h hh true) (roundCrossingCircleBase b h hh) :=
  (restrictPath ((roundCrossingCircle b h hh).subpath cRight 1) (roundCover b true)
    (circleLast_mem b h hh)).cast rfl
      (Subtype.ext (roundCrossingCircle b h hh).target.symm)

/-- The crossing circle with an arbitrary basing in the positive transverse piece. -/
def roundCrossingCircleLoop (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (l : Arrow (roundStar b).center (roundCrossingCircleBase b h hh)) :
    Loops (roundHalf b) (roundHalfMark b 2) :=
  toLoop (l.map (into (roundCover b true)) ▷
    Path.Homotopic.Quotient.mk (roundCrossingCircle b h hh) ▷
    (l.map (into (roundCover b true))).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The counterclockwise crossing circle gives the stable letter of the gap at `-25 / 12`
times the inverse letter of the gap at `1 / 12`. -/
theorem roundCrossingCircleLoop_word (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (l : Arrow (roundStar b).center (roundCrossingCircleBase b h hh)) :
    roundCrossingCircleLoop b h hh l =
      (roundStar b).stableLetter () (if b then 2 else 0) *
        ((roundStar b).stableLetter () (if b then 2 else 1))⁻¹ := by
  let f := Path.Homotopic.Quotient.mk (circleFirstArc b h hh)
  let d := Path.Homotopic.Quotient.mk (circleMiddleArc b h hh)
  let k := Path.Homotopic.Quotient.mk (circleLastArc b h hh)
  have hword := roundPassage_eq b (circleLeftRegion b h hh) (circleRightRegion b h hh)
    (l ▷ f) d (l ▷ k.symm)
  refine Eq.trans ?_ hword
  apply toPathClass_injective
  let γ := roundCrossingCircle b h hh
  have hfirst : f.map (into (roundCover b true)) =
      Path.Homotopic.Quotient.mk ((γ.subpath 0 cLeft).cast γ.source.symm rfl) := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  have hmiddle : d.map (into (roundCover b false)) =
      Path.Homotopic.Quotient.mk (γ.subpath cLeft cRight) := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  have hlast : k.map (into (roundCover b true)) =
      Path.Homotopic.Quotient.mk ((γ.subpath cRight 1).cast rfl γ.target.symm) := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  have hsplit : f.map (into (roundCover b true)) ▷ d.map (into (roundCover b false)) ▷
      k.map (into (roundCover b true)) = Path.Homotopic.Quotient.mk γ := by
    rw [hfirst, hmiddle, hlast,← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr (path_three' γ cLeft cRight)
  change toPathClass (roundCrossingCircleLoop b h hh l) =
    (l ▷ f).map (into (roundCover b true)) ▷ d.map (into (roundCover b false)) ▷
      ((l ▷ k.symm).map (into (roundCover b true))).symm
  simp only [roundCrossingCircleLoop, toPathClass_toLoop, map_trans, map_rev, rev_trans, rev_rev,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← hsplit]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- The counterclockwise crossing circle is trivial in the upper straightened half and equals
`g₀ * g₁⁻¹` in the lower straightened half. -/
theorem roundCrossingCircleLoop_words (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val)
    (l : Arrow (roundStar b).center (roundCrossingCircleBase b h hh)) :
    roundCrossingCircleLoop b h hh l = if b then 1 else
      (roundStar b).stableLetter () 0 * ((roundStar b).stableLetter () 1)⁻¹ := by
  rw [roundCrossingCircleLoop_word]
  have hp : (roundStar b).stableLetter () 2 = 1 := (roundStar b).stableLetter_preferred ()
  cases b <;> simp [hp] <;> rfl

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
