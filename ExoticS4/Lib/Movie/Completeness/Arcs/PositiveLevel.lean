module

public import ExoticS4.Lib.Movie.Completeness.Arcs.SingularLevel

/-! # Changing a loop with fixed crossing germs (F l.587–601). -/

@[expose] public noncomputable section

/-! ## A smooth plane curve with one transverse pair -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t a b : ℝ} {h : ℝ → ℂ} {z p : ℂ} {f : ℝ → ℂ} {l R : ℝ} {F : ℝ → ℝ → ℂ} {A : Set ℂ}
variable {e x y : ℝ}

/-- The two marked tangent vectors span the real plane (F l.587–601). -/
def Spans (f : ℝ → ℂ) (a b : ℝ) :=
  ∀ z : ℂ, ∃ x y : ℝ, x • deriv f a + y • deriv f b = z

theorem Spans.congr (q : Spans f a b) (ha : h =ᶠ[𝓝 a] f) (hb : h =ᶠ[𝓝 b] f) :
    Spans h a b := by
  unfold Spans
  rw [ha.deriv_eq, hb.deriv_eq]
  exact q

/-- A single regular level, possibly with crossings (F l.587–601). -/
structure ImmersedArc (f : ℝ → ℂ) (R : ℝ) : Prop where
  smooth : ∀ t ∈ Icc (-R) R, ContDiffAt ℝ ∞ f t
  regular : ∀ t ∈ Icc (-R) R, deriv f t ≠ 0

theorem ImmersedArc.continuous (q : ImmersedArc f R) : ContinuousOn f (Icc (-R) R) :=
  fun _ ht => (q.smooth _ ht).continuousAt.continuousWithinAt

/-- A curve with one double point, at the marked depths (F l.587–601). -/
structure Crossed (f : ℝ → ℂ) (e R : ℝ) : Prop extends ImmersedArc f R where
  pos : 0 < e
  lt : e < R
  meet : f (-e) = f e
  only : ∀ y ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R, f y = f t → y = t ∨ y = -e ∨ y = e
  span : Spans f (-e) e

namespace Crossed

variable (q : Crossed f e R)

include q

theorem neg_mem : -e ∈ Ioo (-R) R := ⟨neg_lt_neg q.lt, by linarith [q.pos, q.lt]⟩

theorem pos_mem : e ∈ Ioo (-R) R := ⟨by linarith [q.pos, q.lt], q.lt⟩

theorem marked (ht : t ∈ Icc (-R) R) (he : f t = f e) : t = -e ∨ t = e :=
  (q.only t ht e (Ioo_subset_Icc_self q.pos_mem) he).elim Or.inr id

theorem free (ht : t ∈ Ioo (-e) e) (hy : y ∈ Icc (-R) R) (he : f t = f y) : t = y := by
  have h : t ∈ Icc (-R) R := ⟨(q.neg_mem.1.trans ht.1).le, (ht.2.trans q.lt).le⟩
  exact (q.only t h y hy he).resolve_right (not_or.mpr ⟨ht.1.ne', ht.2.ne⟩)

theorem strand (ha : -e < a) (hb : b < e) (hab : a < b)
    (hi : MapsTo f (Icc (-e) e) (ball p ε))
    (hl : f (-R) ∉ ball p ε) (hr : f R ∉ ball p ε) : Strand f a b R p ε :=
  ⟨hab, q.smooth, q.regular, fun _ ht _ hy =>
    q.free ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩ hy,
    hi.mono (Icc_subset_Icc ha.le hb.le) Subset.rfl, hl, hr⟩

end Crossed

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Plane coordinates adapted to a crossing -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a : ℝ} {h : ℝ → ℂ} {z : ℂ} {f : ℝ → ℂ} {l R : ℝ} {F : ℝ → ℝ → ℂ} {e x y : ℝ}

/-- The imaginary coordinate axis in a crossing chart (F l.587–601). -/
def upright (t : ℝ) : ℂ := ⟨0, t⟩

theorem upright_smooth : ContDiff ℝ ∞ upright := trace_smooth contDiff_const contDiff_id

theorem upright_zero : upright 0 = 0 := rfl

/-- Coordinates at the double point. The two positive half-axes
point into the loop (F l.587–601). -/
def frame (f : ℝ → ℂ) (e : ℝ) (z : ℂ) :=
  f (-e + z.re) + f (e - z.im) - f e

theorem frame_real (f : ℝ → ℂ) (e t : ℝ) : frame f e t = f (-e + t) := by
  simp [frame]

theorem frame_up (he : f (-e) = f e) (t : ℝ) : frame f e (upright t) = f (e - t) := by
  change f (-e + 0) + f (e - t) - f e = _
  rw [add_zero, he, add_sub_cancel_left]

theorem frame_zero (he : f (-e) = f e) : frame f e 0 = f e := by simp [frame, he]

theorem frame_near (q : Crossed f e R) : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (frame f e) z := by
  have h₁ := (show Continuous (fun z : ℂ => -e + z.re) by fun_prop).tendsto' 0 (-e) (by simp)
  have h₂ := (show Continuous (fun z : ℂ => e - z.im) by fun_prop).tendsto' 0 e (by simp)
  filter_upwards [h₁.eventually (Icc_mem_nhds q.neg_mem.1 q.neg_mem.2),
    h₂.eventually (Icc_mem_nhds q.pos_mem.1 q.pos_mem.2)] with z h h'
  exact (((q.smooth _ h).comp (f := fun z : ℂ => -e + z.re) z
      (contDiffAt_const.add Complex.reCLM.contDiff.contDiffAt)).add
    ((q.smooth _ h').comp (f := fun z : ℂ => e - z.im) z
      (contDiffAt_const.sub Complex.imCLM.contDiff.contDiffAt))).sub
      contDiffAt_const

theorem frame_change (q : Crossed f e R) : Change (frame f e) 0 := by
  have h₁ : DifferentiableAt ℝ f (-e + (0 : ℂ).re) := by
    simpa using (q.smooth _ (Ioo_subset_Icc_self q.neg_mem)).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ f (e - (0 : ℂ).im) := by
    simpa using (q.smooth _ (Ioo_subset_Icc_self q.pos_mem)).differentiableAt (by simp)
  have h := ((h₁.hasDerivAt.hasFDerivAt.comp (f := fun z : ℂ => -e + z.re) 0
    (Complex.reCLM.hasFDerivAt.const_add (-e))).add
    (h₂.hasDerivAt.hasFDerivAt.comp (f := fun z : ℂ => e - z.im) 0
      (Complex.imCLM.hasFDerivAt.const_sub e))).sub_const (f e)
  refine ⟨frame_near q, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (frame f e) 0).toLinearMap) rfl).mpr ?_⟩
  intro z
  obtain ⟨x, y, he⟩ := q.span z
  refine ⟨⟨x, -y⟩, ?_⟩
  change fderiv ℝ (frame f e) 0 _ = _
  rw [show fderiv ℝ (frame f e) 0 = _ from h.fderiv]
  change x • deriv f (-e + (0 : ℂ).re) + -(-y) • deriv f (e - (0 : ℂ).im) = z
  simpa using he

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The only parts of the two strands in the crossing chart -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a : ℝ} {h : ℝ → ℂ} {u : ℂ → ℂ} {z : ℂ} {f : ℝ → ℂ} {l R : ℝ} {F : ℝ → ℝ → ℂ}
variable {d : ℝ} {W : Set ℂ} {e x y : ℝ}

theorem Change.inj_near (h : Change u z) : ∃ W ∈ 𝓝 z, InjOn u W := by
  obtain ⟨d⟩ := Inverse.exists_of_injective rfl h.smooth h.rank
  exact ⟨_, d.left, fun x hx y hy e => (show d.back (u x) = x from hx).symm.trans
    ((congrArg d.back e).trans hy)⟩

theorem Change.sector (h : Change u 0) : Sector u univ := by
  obtain ⟨W, hw, hi⟩ := h.inj_near
  exact ⟨h.smooth.continuousAt.continuousWithinAt, ⟨W, hw, hi.mono inter_subset_left⟩,
    h.nhds.mono fun _ hy _ _ => ⟨_, hy.smooth, hy.rank, EventuallyEq.rfl⟩⟩

/-- The preimages of a point on the given curve, in coordinates that
straighten the two marked branches (F l.587–601). -/
def onAxes (e t : ℝ) (z : ℂ) : Prop := z = ↑(t + e) ∨ z = upright (e - t)

theorem Crossed.axes (q : Crossed f e R) :
    ∀ᶠ z in 𝓝 0, ∀ t ∈ Icc (-R) R, frame f e z = f t ↔ onAxes e t z := by
  obtain ⟨W, hw, hi⟩ := (frame_change q).inj_near
  have he (t : ℝ) : frame f e (t + e : ℝ) = f t := by rw [frame_real]; congr 1; ring
  have he' (t : ℝ) : frame f e (upright (e - t)) = f t := by rw [frame_up q.meet, sub_sub_cancel]
  have hh : ∀ᶠ w in 𝓝 (f e), ∀ t ∈ Icc (-R) R, f t = w →
      ((t + e : ℝ) : ℂ) ∈ W ∨ upright (e - t) ∈ W := by
    apply limit_preimages isCompact_Icc q.continuous
    intro y hy h
    rcases q.marked hy h with hy' | hy' <;> subst y
    · have h₁ := (show Continuous (fun t : ℝ => ((t + e : ℝ) : ℂ)) by fun_prop).tendsto'
        (-e) 0 (by simp)
      exact (h₁.eventually hw).mono fun _ h => Or.inl h
    have h₂ := (upright_smooth.continuous.comp
      (show Continuous (fun t : ℝ => e - t) by fun_prop)).tendsto' e 0 (by simp [upright_zero])
    exact (h₂.eventually hw).mono fun _ h => Or.inr h
  have hm : Tendsto (frame f e) (𝓝 0) (𝓝 (f e)) := by
    simpa only [frame_zero q.meet] using (frame_change q).smooth.continuousAt.tendsto
  filter_upwards [hw, hm.eventually hh] with z hz h t ht
  constructor
  · intro heq
    rcases h t ht heq.symm with h | h
    · exact Or.inl (hi hz h (heq.trans (he t).symm))
    exact Or.inr (hi hz h (heq.trans (he' t).symm))
  rintro (rfl | rfl)
  · exact he _
  exact he' _

theorem frame_congr (ha : f =ᶠ[𝓝 (-e)] h) (hb : f =ᶠ[𝓝 e] h) :
    frame f e =ᶠ[𝓝 0] frame h e := by
  have h₁ := (show Continuous (fun z : ℂ => -e + z.re) by fun_prop).tendsto' 0 (-e) (by simp)
  have h₂ := (show Continuous (fun z : ℂ => e - z.im) by fun_prop).tendsto' 0 e (by simp)
  filter_upwards [h₁.eventually ha, h₂.eventually hb] with z hz h
  unfold frame
  rw [hz, h, hb.eq_of_nhds]

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A flat-ended rounding of a quadrant -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {l : ℝ} {F : ℝ → ℝ → ℂ} {A : Set ℂ} {e x y : ℝ}

/-- Distance along the first axis in the rounded quadrant (F l.587–601). -/
def cornerX (t : ℝ) := expNegInvGlue (1 + t)

/-- Distance along the second axis in the rounded quadrant (F l.587–601). -/
def cornerY (t : ℝ) := expNegInvGlue (1 - t)

/-- A smooth turn between the two positive axes (F l.587–601). -/
def corner := tracePair cornerX cornerY

theorem cornerX_smooth : ContDiff ℝ ∞ cornerX :=
  expNegInvGlue.contDiff.comp (contDiff_const.add contDiff_id)
theorem cornerY_smooth : ContDiff ℝ ∞ cornerY :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

theorem cornerX_pos (ht : -1 < t) : 0 < deriv cornerX t := by
  have hh := glue_forward (show 0 < 1 + t by linarith)
  have hd := (hh.1.differentiableAt (by simp)).hasDerivAt.comp
    (h := fun x => 1 + x) t ((hasDerivAt_id' t).const_add 1)
  exact hd.deriv.symm ▸ mul_pos hh.2 one_pos

theorem cornerY_neg (ht : t < 1) : deriv cornerY t < 0 := by
  have hh := glue_forward (show 0 < 1 - t by linarith)
  have hd := (hh.1.differentiableAt (by simp)).hasDerivAt.comp
    (h := fun x => 1 - x) t ((hasDerivAt_id' t).const_sub 1)
  exact hd.deriv.symm ▸ mul_neg_of_pos_of_neg hh.2 neg_one_lt_zero

theorem corner_segment : Segment corner (-2) 2 := by
  refine ⟨by norm_num, fun _ _ => Eventually.of_forall fun _ =>
    (trace_smooth cornerX_smooth cornerY_smooth).contDiffAt, ?_, ?_⟩
  · intro t _
    apply trace_regular cornerX_smooth cornerY_smooth
    rcases lt_or_ge t 1 with h | h
    · exact Or.inr (cornerY_neg h).ne
    exact Or.inl (cornerX_pos (by linarith : -1 < t)).ne'
  intro t _ y _ e
  rcases lt_or_ge t 1 with h | h
  · have he : cornerY t = cornerY y := congrArg Complex.im e
    exact sub_right_inj.mp (glue_eq (sub_pos.mpr h) he)
  have he : cornerX t = cornerX y := congrArg Complex.re e
  exact add_left_cancel (glue_eq (show 0 < 1 + t by linarith) he)

theorem corner_ne (t : ℝ) : corner t ≠ 0 := by
  intro e
  have h₁ : cornerX t = 0 := congrArg Complex.re e
  have h₂ : cornerY t = 0 := congrArg Complex.im e
  linarith [expNegInvGlue.zero_iff_nonpos.mp h₁, expNegInvGlue.zero_iff_nonpos.mp h₂]

theorem corner_up (ht : t ≤ -1) : cornerX t = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

theorem corner_real (ht : 1 ≤ t) : cornerY t = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The cuts of a scaled rounding on the two axes -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {j : ℝ → ℝ} {s : ℝ} {e x y : ℝ}

theorem cornerX_range (hs : 0 < s) :
    (fun y => s * cornerX y) '' Icc (1 : ℝ) 2 =
      Icc (s * expNegInvGlue 2) (s * expNegInvGlue 3) := by
  have hf (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) : Forward (fun y => s * cornerX y) t :=
    Forward.scale (j := cornerX) ⟨cornerX_smooth.contDiffAt,
      cornerX_pos (by linarith [ht.1])⟩ hs
  rw [Forward.image_Icc (by norm_num) hf]
  norm_num [cornerX]

theorem scaled_corner_re (s t : ℝ) : (scaled corner s t).re = s * cornerX t := by
  rw [scaled, Complex.smul_re, smul_eq_mul]
  rfl

theorem scaled_corner_im (s t : ℝ) : (scaled corner s t).im = s * cornerY t := by
  rw [scaled, Complex.smul_im, smul_eq_mul]
  rfl

theorem cornerX_meets (hs : 0 < s) (x : ℝ) :
    (x : ℂ) ∈ scaled corner s '' Icc (-2) 2 ↔
      x ∈ Icc (s * expNegInvGlue 2) (s * expNegInvGlue 3) := by
  rw [← cornerX_range hs]
  constructor
  · rintro ⟨t, ht, e⟩
    have h : s * cornerY t = 0 := (scaled_corner_im s t).symm.trans (congrArg Complex.im e)
    have h' := expNegInvGlue.zero_iff_nonpos.mp ((mul_eq_zero.mp h).resolve_left hs.ne')
    exact ⟨t, ⟨sub_nonpos.mp h', ht.2⟩,
      (scaled_corner_re s t).symm.trans (congrArg Complex.re e)⟩
  rintro ⟨t, ht, rfl⟩
  refine ⟨t, ⟨by linarith [ht.1], ht.2⟩, Complex.ext (scaled_corner_re s t) ?_⟩
  rw [scaled_corner_im, corner_real ht.1, mul_zero]
  rfl

theorem cornerY_meets (hs : 0 < s) (x : ℝ) :
    upright x ∈ scaled corner s '' Icc (-2) 2 ↔
      x ∈ Icc (s * expNegInvGlue 2) (s * expNegInvGlue 3) := by
  rw [← cornerX_range hs]
  have hh (t : ℝ) : cornerY t = cornerX (-t) := rfl
  constructor
  · rintro ⟨t, ht, e⟩
    have h : s * cornerX t = 0 := (scaled_corner_re s t).symm.trans (congrArg Complex.re e)
    have h' := expNegInvGlue.zero_iff_nonpos.mp ((mul_eq_zero.mp h).resolve_left hs.ne')
    refine ⟨-t, ⟨by linarith, by linarith [ht.1]⟩, ?_⟩
    exact (congrArg (s * ·) (hh t).symm).trans
      ((scaled_corner_im s t).symm.trans (congrArg Complex.im e))
  rintro ⟨t, ht, rfl⟩
  refine ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, Complex.ext ?_ ?_⟩
  · rw [scaled_corner_re, corner_up (show -t ≤ -1 by linarith [ht.1]), mul_zero]
    rfl
  rw [scaled_corner_im, hh, neg_neg]
  rfl

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Speeds of the rounded ends in the crossing chart -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {f : ℝ → ℂ} {s : ℝ} {e : ℝ}

theorem corner_last (hs : 0 < s) (e : ℝ) (f : ℝ → ℂ) :
    (∀ᶠ t in 𝓝 (2 : ℝ), Forward (fun t => -e + s * cornerX t) t) ∧
    ∀ᶠ t in 𝓝 (2 : ℝ), (frame f e ∘ scaled corner s) t = f (-e + s * cornerX t) := by
  constructor
  · filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 2 by norm_num)] with t ht
    have hd := ((cornerX_smooth.differentiable (by simp) t).hasDerivAt.const_mul s).const_add (-e)
    exact ⟨contDiffAt_const.add (contDiffAt_const.mul cornerX_smooth.contDiffAt),
      hd.deriv.symm ▸ mul_pos hs (cornerX_pos ht)⟩
  filter_upwards [lt_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with t ht
  have he : scaled corner s t = ((s * cornerX t : ℝ) : ℂ) := by
    refine Complex.ext ?_ ?_
    · rw [scaled, Complex.smul_re, smul_eq_mul]; rfl
    rw [scaled, Complex.smul_im, smul_eq_mul]
    change s * cornerY t = 0
    rw [corner_real (le_of_lt ht), mul_zero]
  rw [comp_apply, he, frame_real]

theorem corner_first (hs : 0 < s) (he : f (-e) = f e) :
    (∀ᶠ t in 𝓝 (-2 : ℝ), Forward (fun t => e - s * cornerY t) t) ∧
    ∀ᶠ t in 𝓝 (-2 : ℝ), (frame f e ∘ scaled corner s) t = f (e - s * cornerY t) := by
  constructor
  · filter_upwards [gt_mem_nhds (show (-2 : ℝ) < 1 by norm_num)] with t ht
    have hd := ((cornerY_smooth.differentiable (by simp) t).hasDerivAt.const_mul s).const_sub e
    exact ⟨contDiffAt_const.sub (contDiffAt_const.mul cornerY_smooth.contDiffAt),
      hd.deriv.symm ▸ neg_pos.mpr (mul_neg_of_pos_of_neg hs (cornerY_neg ht))⟩
  filter_upwards [gt_mem_nhds (show (-2 : ℝ) < -1 by norm_num)] with t ht
  have h : scaled corner s t = upright (s * cornerY t) := by
    refine Complex.ext ?_ ?_
    · rw [scaled, Complex.smul_re, smul_eq_mul]
      change s * cornerX t = 0
      rw [corner_up (le_of_lt ht), mul_zero]
    rw [scaled, Complex.smul_im, smul_eq_mul]
    rfl
  rw [comp_apply, h, frame_up he]

theorem corner_width : expNegInvGlue 2 ∈ Ioo 0 (expNegInvGlue 3) := by
  have h : 0 < (2 : ℝ) := by norm_num
  exact ⟨expNegInvGlue.pos_of_pos h, (expNegInvGlue.monotone (by norm_num :
    (2 : ℝ) ≤ 3)).lt_of_ne (fun e => (by norm_num : (2 : ℝ) ≠ 3) (glue_eq h e))⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Joining the rounded arc to the two strands -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {g h : ℝ → ℂ} {u : ℂ → ℂ} {z : ℂ} {f : ℝ → ℂ} {s r : ℝ} {l R : ℝ} {e y : ℝ}

theorem corner_attach (hs : 0 < s) (ht : t ∈ Icc (-R) R)
    (ha : ∀ z ∈ scaled corner s '' Icc (-2) 2, ∀ y ∈ Icc (-R) R,
      u z = f y ↔ onAxes e y z) :
    f t ∈ (u ∘ scaled corner s) '' Icc (-2) 2 ↔
      t ∈ Icc (-e + s * expNegInvGlue 2) (-e + s * expNegInvGlue 3) ∨
      t ∈ Icc (e - s * expNegInvGlue 3) (e - s * expNegInvGlue 2) := by
  let K := scaled corner s '' Icc (-2) 2
  have h : f t ∈ u '' K ↔ ((t + e : ℝ) : ℂ) ∈ K ∨ upright (e - t) ∈ K := by
    constructor
    · rintro ⟨z, hz, he⟩
      rcases (ha z hz t ht).mp he with e | e
      · exact Or.inl (e ▸ hz)
      exact Or.inr (e ▸ hz)
    rintro (h | h)
    · exact ⟨_, h, (ha _ h t ht).mpr (Or.inl rfl)⟩
    exact ⟨_, h, (ha _ h t ht).mpr (Or.inr rfl)⟩
  unfold K at h
  rw [image_comp, h, cornerX_meets hs, cornerY_meets hs]
  simp only [mem_Icc]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    exact Or.inr ⟨by linarith, by linarith⟩
  rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · exact Or.inl ⟨by linarith, by linarith⟩
  exact Or.inr ⟨by linarith, by linarith⟩

theorem Crossed.closingArc (q : Crossed f e R) (hs : 0 < s)
    (hseg : Segment (frame f e ∘ scaled corner s) (-2) 2)
    (ha : ∀ z ∈ scaled corner s '' Icc (-2) 2, ∀ y ∈ Icc (-R) R,
      frame f e z = f y ↔ onAxes e y z) :
    ∃ g, ClosingArc f g (-e + s * expNegInvGlue 3) (e - s * expNegInvGlue 3) R ∧
      g '' Icc (-1) 1 = (frame f e ∘ scaled corner s) '' Icc (-2) 2 := by
  obtain ⟨h₁, e₁⟩ := corner_first hs q.meet
  obtain ⟨h₂, e₂⟩ := corner_last hs e f
  have hp := mul_pos hs corner_width.1
  have hw := mul_lt_mul_of_pos_left corner_width.2 hs
  apply closingArc_of_segment hseg h₁ h₂ e₁ e₂ (by norm_num [cornerY]) (by norm_num [cornerX])
    (l := -e + s * expNegInvGlue 2) (r := e - s * expNegInvGlue 2)
    ⟨by linarith [q.lt], by linarith⟩ ⟨by linarith, by linarith [q.lt]⟩
  exact fun _ ht => corner_attach hs ht ha

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A common closing arc at a crossing with fixed germs -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {u v : ℂ → ℂ} {z : ℂ} {U : Set ℂ} {f : ℝ → ℂ} {s : ℝ} {R : ℝ}
variable {d : ℝ} {e x : ℝ}

theorem narrower (he : ∀ t ∈ Icc (-R) R, t ∉ Ioo a b → f =ᶠ[𝓝 t] h)
    (ha : a ∈ Icc (-R) R) (hb : b ∈ Icc (-R) R) :
    ∀ᶠ x in 𝓝 0, ∀ t ∈ Icc (-R) R, t ∉ Ioo (a + x) (b - x) → f =ᶠ[𝓝 t] h := by
  obtain ⟨u, hu, h₁⟩ := Metric.mem_nhds_iff.mp (he _ ha (by simp)).eventuallyEq_nhds
  obtain ⟨v, hv, h₂⟩ := Metric.mem_nhds_iff.mp (he _ hb (by simp)).eventuallyEq_nhds
  filter_upwards [gt_mem_nhds hu, gt_mem_nhds hv] with x hx hx' t ht h
  by_cases e : t ∈ Ioo a b
  · rcases le_or_gt t (a + x) with h' | h'
    · apply h₁
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr e.1)]
      linarith
    apply h₂
    have h'' : b - x ≤ t := le_of_not_gt fun h₃ => h ⟨h', h₃⟩
    rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr e.2)]
    linarith
  exact he _ ht e

theorem Crossed.common (q : Crossed f e R) (q' : Crossed h e R)
    (hh : ∀ t ∈ Icc (-R) R, t ∉ Ioo (-e) e → f =ᶠ[𝓝 t] h) (hU : U ∈ 𝓝 (f e)) :
    ∃ a b g, -e < a ∧ a < b ∧ b < e ∧ ClosingArc f g a b R ∧ MapsTo g (Icc (-1) 1) U ∧
      (∀ t ∈ Icc (-R) R, t ∉ Ioo a b → f =ᶠ[𝓝 t] h) ∧
      ∀ t ∈ Ioo a b, h t ∉ g '' Icc (-1) 1 := by
  have hl := Ioo_subset_Icc_self q.neg_mem
  have hr := Ioo_subset_Icc_self q.pos_mem
  have h₁ := hh _ hl (by simp)
  have h₂ := hh _ hr (by simp)
  have d := (frame_change q).sector
  have he : ∀ᶠ z in 𝓝 0, ∀ t ∈ Icc (-R) R, frame f e z = h t ↔ onAxes e t z := by
    filter_upwards [q'.axes, frame_congr h₁ h₂] with z hz e t ht
    rw [e]; exact hz t ht
  have h₃ := d.small corner_segment (fun _ _ _ _ => mem_univ _)
    (show U ∈ 𝓝 (frame f e 0) by rwa [frame_zero q.meet])
  have h₄ := d.push corner_segment (fun _ _ _ => mem_univ _) (fun t _ => corner_ne t)
  have h₅ := corner_segment.small (q.axes.and he)
  have ht := (show Continuous (fun s : ℝ => s * expNegInvGlue 3) by fun_prop).tendsto'
    0 0 (zero_mul _)
  have h₆ := ht.eventually (gt_mem_nhds q.pos)
  have h₇ := ht.eventually (narrower hh hl hr)
  obtain ⟨s, hs, hc, hseg, hs', hsmall, h₈⟩ :=
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
      (h₃.and (h₄.and ((h₅.and (h₆.and h₇)).filter_mono nhdsWithin_le_nhds)))).exists
  change 0 < s at hs
  change s * expNegInvGlue 3 < e at hsmall
  have ha := hs'.image_subset
  obtain ⟨g, hg, eg⟩ := q.closingArc hs hseg (fun _ hz => (ha hz).1)
  have hpos := mul_pos hs (expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 3))
  refine ⟨_, _, g, by linarith, by linarith, by linarith, hg, mapsTo_iff_image_subset.mpr
    (eg.subset.trans hc.image_subset), h₈, ?_⟩
  intro t h
  rw [eg, corner_attach hs (show t ∈ Icc (-R) R from
    Ioo_subset_Icc_self (hg.subset (Ioo_subset_Icc_self h))) (fun _ hz => (ha hz).2)]
  exact fun e => e.elim (fun e => h.1.not_ge e.2) (fun e => h.2.not_ge e.1)

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Moving between two loops with the same crossing germs -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t a b : ℝ} {g h : ℝ → ℂ} {p : ℂ} {f : ℝ → ℂ} {s c : ℝ} {R : ℝ} {F : ℝ → ℝ → ℂ} {d : ℝ}
variable {e : ℝ}

theorem Shift.widen (w : Shift f h a b R p ε F) (hl : c ≤ a) (hr : b ≤ d)
    (hi : MapsTo f (Icc c d) (ball p ε)) : Shift f h c d R p ε F := by
  refine ⟨w.smooth, w.regular, w.same, ?_,
    fun _ ht => w.outer _ (fun h => ht (Ioo_subset_Ioo hl hr h)), w.start, w.finish⟩
  intro s t ht
  by_cases h : t ∈ Ioo a b
  · exact w.inside s h
  rw [(w.outer _ h).self_of_nhds s]
  exact hi (Ioo_subset_Icc_self ht)

theorem Crossed.shift (q : Crossed f e R) (q' : Crossed h e R)
    (hh : ∀ t ∈ Icc (-R) R, t ∉ Ioo (-e) e → f =ᶠ[𝓝 t] h)
    (hi : MapsTo f (Icc (-e) e) (ball p ε))
    (hi' : MapsTo h (Icc (-e) e) (ball p ε))
    (hl : f (-R) ∉ ball p ε) (hr : f R ∉ ball p ε) :
    ∃ F, Shift f h (-e) e R p ε F := by
  have h₀ := hi (right_mem_Icc.mpr (neg_le_self q.pos.le))
  have hp := dist_nonneg.trans_lt (mem_ball.mp h₀)
  obtain ⟨a, b, g, ha, hab, hb, hg, hc, he, ho⟩ := q.common q' hh (isOpen_ball.mem_nhds h₀)
  have hR := q.pos.trans q.lt
  have hl' : h (-R) ∉ ball p ε := by
    rw [← (hh _ (left_mem_Icc.mpr (neg_le_self hR.le))
      (fun h => q.neg_mem.1.not_ge h.1.le)).eq_of_nhds]
    exact hl
  have hr' : h R ∉ ball p ε := by
    rw [← (hh _ (right_mem_Icc.mpr (neg_le_self hR.le))
      (fun h => q.lt.not_ge h.2.le)).eq_of_nhds]
    exact hr
  obtain ⟨F, hF⟩ := hg.shift (q.strand ha hb hab hi hl hr)
    (q'.strand ha hb hab hi' hl' hr') hp hc he ho
  exact ⟨F, hF.widen ha.le hb.le hi⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
