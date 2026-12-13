import ExoticS4.Paper.Manifold.SatelliteAngularLiftSmoothing

/-!
# Relative smoothing of planar lifts with angle-dependent depth

Evaluate each old lift at a smoothly compressed signed depth k(t) and add
c(t-k(t)) to its second coordinate. The Jacobian is c times the old horizontal
angular derivative plus k'(t) times the excess of the old determinant over
that quantity (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).

Given the smooth functions and positivity hypotheses below, these are
local coordinate results. Identification of the supplied functions with
a particular physical collar comparison remains separate.
-/

open TauCeti Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev P := ℝ × ℝ
private abbrev J := 𝓘(ℝ,ℝ × ℝ)
private abbrev X : P := (1,0)
private abbrev Y : P := (0,1)

/-- Given a continuous linear map of the real plane, define its oriented
Jacobian determinant in angle-depth coordinate order.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def jacobian (A : P →L[ℝ] P) : ℝ := (A X).1*(A Y).2 - (A X).2*(A Y).1

private theorem inj_of_jac {A : P →L[ℝ] P} (h : 0 < jacobian A) : Function.Injective A := by
  intro v w hEq
  have he : v-w = (v.1-w.1) • X + (v.2-w.2) • Y := by ext <;> simp
  have hz : A (v-w) = 0 := by rw [map_sub,hEq,sub_self]
  rw [he,map_add,map_smul,map_smul] at hz
  have h₁ := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  change (v.1-w.1)*(A X).1 + (v.2-w.2)*(A Y).1 = 0 at h₁
  change (v.1-w.1)*(A X).2 + (v.2-w.2)*(A Y).2 = 0 at h₂
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_right h.ne'
    unfold jacobian
    linear_combination (A Y).2*h₁ - (A Y).1*h₂
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_right h.ne'
    unfold jacobian
    linear_combination (A X).1*h₂ - (A X).2*h₁

/-- Given an inner radius, define a smooth compression of signed depth.
For a positive radius it is zero on the central band and equals the input
depth beyond twice the radius.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def compressedDepth (a t : ℝ) := t * Real.smoothTransition ((t/a)^2-1)

private theorem kc (a : ℝ) : ContDiff ℝ ∞ (compressedDepth a) := by
  unfold compressedDepth
  fun_prop

private theorem ksmall {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ a) : compressedDepth a t = 0 := by
  have hh : |t/a| ≤ 1 := by rw [abs_div,abs_of_pos ha]; exact (div_le_one ha).mpr ht
  have hb : (t/a)^2 ≤ 1 := by nlinarith [sq_abs (t/a), abs_nonneg (t/a)]
  rw [compressedDepth,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]

private theorem klarge {a t : ℝ} (ha : 0 < a) (ht : 2 * a ≤ |t|) : compressedDepth a t = t := by
  have hh : 2 ≤ |t/a| := by rw [abs_div,abs_of_pos ha]; exact (le_div_iff₀ ha).mpr ht
  rw [compressedDepth,Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs (t/a)]),mul_one]

private theorem kbound (a t : ℝ) : |compressedDepth a t| ≤ |t| := by
  rw [compressedDepth,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)

private theorem kmono (a : ℝ) : Monotone (compressedDepth a) := by
  intro x y h
  let W (t : ℝ) := Real.smoothTransition ((t/a)^2-1)
  have hw {p q : ℝ} (hp : p^2 ≤ q^2) : W p ≤ W q := by
    apply Real.smoothTransition.monotone
    simp only [div_pow]
    exact sub_le_sub_right (div_le_div_of_nonneg_right hp (sq_nonneg a)) _
  change x*W x ≤ y*W y
  rcases le_or_gt y 0 with hy|hy
  · exact (mul_le_mul_of_nonpos_left (hw (by nlinarith)) (h.trans hy)).trans
      (mul_le_mul_of_nonneg_right h (Real.smoothTransition.nonneg _))
  rcases le_or_gt 0 x with hx|hx
  · exact (mul_le_mul_of_nonneg_left (hw (by nlinarith)) hx).trans
      (mul_le_mul_of_nonneg_right h (Real.smoothTransition.nonneg _))
  exact (mul_nonpos_of_nonpos_of_nonneg hx.le (Real.smoothTransition.nonneg _)).trans
    (mul_nonneg hy.le (Real.smoothTransition.nonneg _))

private def depthMap (k : ℝ → ℝ) (p : P) : P := (p.1,k p.2)

/-- Given a planar function, a depth compression and a scalar slope,
compose with the depth map and add the omitted affine depth.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def compressLift (c : ℝ) (k : ℝ → ℝ) (T : P → P) (p : P) : P :=
  T (depthMap k p) + (0,c*(p.2-k p.2))

/-- Given differentiability of the scalar compression and planar function
at the stated points, the compressed function has the displayed Jacobian formula.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem compressLift_jacobian {c : ℝ} {k : ℝ → ℝ} {T : P → P} {p : P}
    (hk : DifferentiableAt ℝ k p.2) (hT : DifferentiableAt ℝ T (depthMap k p)) :
    jacobian (fderiv ℝ (compressLift c k T) p) =
      let A := fderiv ℝ T (depthMap k p)
      c*(A X).1 + deriv k p.2*(jacobian A-c*(A X).1) := by
  let A := fderiv ℝ T (depthMap k p)
  let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let B := π₁.prod ((fderiv ℝ k p.2).comp π₂)
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hk' := hk.hasFDerivAt.comp p hs
  have hB : HasFDerivAt (depthMap k) B p := hasFDerivAt_fst.prodMk hk'
  have hC := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).prodMk ((hs.sub hk').const_mul c)
  have h := (hT.hasFDerivAt.comp p hB).add hC
  change HasFDerivAt (compressLift c k T) _ p at h
  rw [h.fderiv]
  unfold jacobian
  have hy : (0,deriv k p.2) = deriv k p.2 • Y := by ext <;> simp
  have hBX : B X = X := by
    ext <;> simp [B, π₁, π₂, X, fderiv_eq_smul_deriv]
  have hBY : B Y = (0, deriv k p.2) := by
    ext <;> simp [B, π₁, π₂, Y, fderiv_eq_smul_deriv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, hBX, hBY, ContinuousLinearMap.prod_apply,
    zero_apply, smul_apply, sub_apply, ContinuousLinearMap.coe_snd', fderiv_eq_smul_deriv,
    smul_eq_mul, zero_mul, sub_self, mul_zero, Prod.fst_add, add_zero, one_mul, Prod.snd_add]
  rw [hy,map_smul]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-- Conditions on a supplied lifted collar function: smoothness on the strip,
unit deck translation, pointwise identity on the zero section and positive
central normal derivative. These are hypotheses for the smoothing construction.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
structure RegularLift (S : Set ℝ) (T : P → P) : Prop where
  /-- Joint smoothness on the open angle-depth strip. -/
  smooth : ContDiffOn ℝ ∞ T (Prod.snd ⁻¹' S)
  /-- A unit angular turn advances the output angle by one. -/
  deck : ∀ x t, t ∈ S → T (x+1,t) = T (x,t)+X
  /-- Exact agreement with the central angular parametrization. -/
  center : ∀ x, T (x,0) = (x,0)
  /-- The normal depth increases across the central line. -/
  normal_pos : ∀ x, 0 < ((fderiv ℝ T (x,0)) Y).2

private theorem dx_center {S : Set ℝ} {T : P → P} (h : RegularLift S T)
    (hS : IsOpen S) (h₀ : (0 : ℝ) ∈ S) (x : ℝ) : fderiv ℝ T (x, 0) X = X := by
  have hd := (h.smooth.contDiffAt ((hS.preimage continuous_snd).mem_nhds
    (show (x,(0:ℝ)) ∈ Prod.snd ⁻¹' S from h₀))).differentiableAt (by simp)
  have he := (hasDerivAt_id x).prodMk (hasDerivAt_const x (0:ℝ))
  have dh := hd.hasFDerivAt.comp_hasDerivAt x he
  exact dh.unique (he.congr_of_eventuallyEq (Eventually.of_forall h.center))

private theorem fder_deck {S : Set ℝ} {T : P → P} (h : RegularLift S T)
    (hS : IsOpen S) {t : ℝ} (ht : t ∈ S) :
    Function.Periodic (fun x : ℝ ↦ fderiv ℝ T (x,t)) 1 := by
  intro x
  have he : (fun z : P ↦ T (z+X)) =ᶠ[𝓝 (x,t)] (fun z ↦ T z+X) := by
    filter_upwards [(hS.preimage continuous_snd).mem_nhds (show (x, t) ∈ Prod.snd ⁻¹' S from ht)]
      with z hz
    change T (z.1+1,z.2+0) = _
    rw [add_zero]
    exact h.deck z.1 z.2 hz
  have H := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right,fderiv_add_const] at H
  simpa [X] using H

private def jacobianBound (c : ℝ) (A : P →L[ℝ] P) :=
  0 < (A X).1 ∧ c*(A X).1 < jacobian A

private theorem exists_uniform_jacobianBound {S : Set ℝ} {T : P → P} (h : RegularLift S T)
    (hS : IsOpen S) (h₀ : (0 : ℝ) ∈ S) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ Ioo (-d) d ⊆ S ∧
      ∀ x t : ℝ, |t| < d → jacobianBound c (fderiv ℝ T (x,t)) := by
  let V : Set P := Prod.snd ⁻¹' S
  have hV : IsOpen V := hS.preimage continuous_snd
  have hD := h.smooth.continuousOn_fderiv_of_isOpen hV (by simp)
  have hX : ContinuousOn (fun p ↦ ((fderiv ℝ T p) X).1) V :=
    (hD.clm_apply continuousOn_const).fst
  have hY : ContinuousOn (fun p ↦ ((fderiv ℝ T p) Y).2) V :=
    (hD.clm_apply continuousOn_const).snd
  have hJ : ContinuousOn (fun p ↦ jacobian (fderiv ℝ T p)) V :=
    (hX.mul hY).sub (((hD.clm_apply (continuousOn_const (c := X))).snd).mul
      ((hD.clm_apply (continuousOn_const (c := Y))).fst))
  have hline : Continuous (fun x : ℝ ↦ ((fderiv ℝ T (x,0)) Y).2) :=
    hY.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ h₀
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hline.continuousOn
  let c := ((fderiv ℝ T (z,0)) Y).2 / 2
  have hc : 0 < c := half_pos (h.normal_pos z)
  let W := {p : P | p ∈ V ∧ jacobianBound c (fderiv ℝ T p)}
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨hv,hx,hj⟩ := hp
    have hvn : ∀ᶠ q in 𝓝 p, q ∈ V := hV.mem_nhds hv
    have hxn : ∀ᶠ q in 𝓝 p, 0 < ((fderiv ℝ T q) X).1 :=
      (hX.continuousAt hvn).preimage_mem_nhds (Ioi_mem_nhds hx)
    have hjn :=
      (continuousAt_const.mul (hX.continuousAt hvn)).eventually_lt (hJ.continuousAt hvn) hj
    exact hvn.and (hxn.and hjn)
  have lineMem : Icc (0:ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    obtain rfl : t = 0 := ht
    refine ⟨h₀,?_,?_⟩
    · rw [dx_center h hS h₀]; norm_num
    · unfold jacobian
      rw [dx_center h hS h₀]
      change c*1 < 1 * _ - 0 * _
      simpa using (half_lt_self (h.normal_pos z)).trans_le (hmin hx)
  obtain ⟨u, v, _, hv, hu₁, hv₀, huv⟩ :=
    generalized_tube_lemma isCompact_Icc (isCompact_singleton (X := ℝ) (x := 0)) hW lineMem
  obtain ⟨d, hd, hball⟩ :=
    Metric.mem_nhds_iff.mp (hv.mem_nhds (hv₀ (show (0 : ℝ) ∈ ({0} : Set ℝ) from rfl)))
  have mem_fundamentalStrip (x t : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (ht : |t| < d) : (x,t) ∈ W :=
    huv ⟨hu₁ hx,hball (by simpa [Metric.mem_ball,Real.dist_eq] using ht)⟩
  have hsub : Ioo (-d) d ⊆ S := fun t ht ↦
    (mem_fundamentalStrip 0 t (by constructor <;> norm_num) (abs_lt.mpr ht)).1
  refine ⟨c,d,hc,hd,hsub,fun x t ht ↦ ?_⟩
  have hf := (mem_fundamentalStrip (Int.fract x) t ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩ ht).2
  have hp := ((fder_deck h hS (hsub (abs_lt.mp ht))).int_mul ⌊x⌋) (Int.fract x)
  simp only [mul_one,Int.fract_add_floor] at hp
  exact hp.symm ▸ hf

/-- Given two planar functions and a radius and slope, use one function
on each side of zero after depth compression, with the same affine central model.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def spliceLift (a c : ℝ) (L U : P → P) (p : P) : P :=
  compressLift c (compressedDepth a) (if p.2 < 0 then L else U) p

private theorem central_branch {T : P → P} (hT : ∀ x, T (x, 0) = (x, 0))
    {a : ℝ} (ha : 0 < a) (c : ℝ) (p : P) (hp : |p.2| ≤ a) :
    compressLift c (compressedDepth a) T p = (p.1,c*p.2) := by
  simp [compressLift,depthMap,ksmall ha hp,hT,Prod.mk_add_mk]

private theorem far_branch (T : P → P) {a : ℝ} (ha : 0 < a) (c : ℝ) (p : P)
    (hp : 2 * a ≤ |p.2|) : compressLift c (compressedDepth a) T p = T p := by
  simp [compressLift,depthMap,klarge ha hp]

private theorem local_branch {S : Set ℝ} {L U : P → P} (hl : RegularLift S L)
    (hu : RegularLift S U) {a : ℝ} (ha : 0 < a) (c : ℝ) (p : P) :
    spliceLift a c L U =ᶠ[𝓝 p] compressLift c (compressedDepth a) (if p.2 < 0 then L else U) := by
  rcases lt_trichotomy p.2 0 with h|h|h
  · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with q hq
    simp [spliceLift,h,(show q.2 < 0 from hq)]
  · have hh : |p.2| < a := by simpa [h] using ha
    filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds hh)] with q hq
    have hb : |q.2| ≤ a := (show |q.2| < a from hq).le
    simp only [h,lt_irrefl,ite_false,spliceLift]
    split
    · exact (central_branch hl.center ha c q hb).trans (central_branch hu.center ha c q hb).symm
    · rfl
  · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)] with q hq
    simp [spliceLift,h.not_gt,(show 0 < q.2 from hq).not_gt]

private theorem branch_smoothAt {S : Set ℝ} {T : P → P} (h : RegularLift S T)
    (hS : IsOpen S) (a c : ℝ) (p : P) (ht : compressedDepth a p.2 ∈ S) :
    ContDiffAt ℝ ∞ (compressLift c (compressedDepth a) T) p := by
  have H := h.smooth.contDiffAt ((hS.preimage continuous_snd).mem_nhds
    (show depthMap (compressedDepth a) p ∈ Prod.snd ⁻¹' S from ht))
  have hr : ContDiff ℝ ∞ (depthMap (compressedDepth a)) :=
    contDiff_fst.prodMk ((kc a).comp contDiff_snd)
  exact (H.comp p hr.contDiffAt).add (contDiffAt_const.prodMk
    (contDiffAt_const.mul (contDiffAt_snd.sub (((kc a).comp contDiff_snd).contDiffAt))))

/-- Given two `RegularLift` functions on a common open neighborhood of
zero and a positive support radius, construct a smooth interpolation equal
to the supplied functions outside its transition and affine centrally.
The Jacobian is positive and smooth local inverses exist on a uniform
smaller strip containing the transition; no global injectivity is asserted.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_nontriangular_smoothing {S : Set ℝ} (hS : IsOpen S) (h₀ : (0 : ℝ) ∈ S)
    {L U : P → P} (hl : RegularLift S L) (hu : RegularLift S U)
    {R : ℝ} (hR : 0 < R) :
    ∃ (F : P → P) (c a d : ℝ), 0 < c ∧ 0 < a ∧ 2*a < d ∧ d < R ∧ Ioo (-d) d ⊆ S ∧
      ContDiffOn ℝ ∞ F (Prod.snd ⁻¹' S) ∧
      (∀ x t, |t| ≤ a → F (x,t) = (x,c*t)) ∧
      (∀ x t, t ≤ -(2*a) → F (x,t) = L (x,t)) ∧ (∀ x t, 2*a ≤ t → F (x,t) = U (x,t)) ∧
      (∀ x t, t ∈ S → F (x+1,t) = F (x,t)+X) ∧
      ∀ x t, |t| < d → 0 < jacobian (fderiv ℝ F (x,t)) ∧ IsLocalDiffeomorphAt J J ∞ F (x,t) := by
  obtain ⟨cl,dl,hcl,hdl,hsl,gl⟩ := exists_uniform_jacobianBound hl hS h₀
  obtain ⟨cu,du,hcu,hdu,_,gu⟩ := exists_uniform_jacobianBound hu hS h₀
  let c := min cl cu
  let d := min (min dl du) R / 2
  let a := d/4
  have hc : 0 < c := lt_min hcl hcu
  have hd : 0 < d := half_pos (lt_min (lt_min hdl hdu) hR)
  have hdm : d < min (min dl du) R := half_lt_self (lt_min (lt_min hdl hdu) hR)
  have hdl' := (hdm.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hdu' := (hdm.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have ha : 0 < a := by dsimp [a]; positivity
  have had : 2*a < d := by dsimp [a]; linarith
  have hsub : Ioo (-d) d ⊆ S := fun t ht ↦ hsl ⟨by linarith [ht.1],ht.2.trans hdl'⟩
  let k := compressedDepth a
  let F := spliceLift a c L U
  have maps (t : ℝ) (ht : t ∈ S) : k t ∈ S := by
    rcases lt_or_ge |t| d with hh|hh
    · exact hsub (abs_lt.mp ((kbound a t).trans_lt hh))
    · rwa [show k t = t from klarge ha (had.le.trans hh)]
  have reg (t : ℝ) : RegularLift S (if t < 0 then L else U) := by split <;> assumption
  have sm : ContDiffOn ℝ ∞ F (Prod.snd ⁻¹' S) := fun p hp ↦
    ((branch_smoothAt (reg p.2) hS a c p (maps p.2 hp)).congr_of_eventuallyEq
      (local_branch hl hu ha c p)).contDiffWithinAt
  refine ⟨F,c,a,d,hc,ha,had,hdm.trans_le (min_le_right _ _),hsub,sm,
    fun x t ht ↦ central_branch (reg t).center ha c (x,t) ht,?_,?_,?_,?_⟩
  · intro x t ht
    have hn : t < 0 := by linarith
    change compressLift c k (if t < 0 then L else U) (x,t) = _
    rw [ite_eq_left hn]
    exact far_branch L ha c _ (by simpa [abs_of_neg hn] using neg_le_neg ht)
  · intro x t ht
    have hn : 0 ≤ t := by linarith
    change compressLift c k (if t < 0 then L else U) (x,t) = _
    rw [ite_eq_right hn.not_gt]
    exact far_branch U ha c _ (by simpa [abs_of_nonneg hn] using ht)
  · intro x t ht
    change (if t < 0 then L else U) (x+1,k t) + _ = ((if t < 0 then L else U) (x,k t) + _) + X
    rw [(reg t).deck x (k t) (maps t ht),add_right_comm]
  · intro x t ht
    let T := if t < 0 then L else U
    let p : P := (x,t)
    let A := fderiv ℝ T (depthMap k p)
    have hkt := (kbound a t).trans_lt ht
    have hgood : jacobianBound c A := by
      by_cases hn : t < 0
      · have h := gl x (k t) (hkt.trans hdl')
        simpa only [A,depthMap,p,T,ite_eq_left hn] using
          (show jacobianBound c (fderiv ℝ L (x,k t)) from ⟨h.1,
            (mul_le_mul_of_nonneg_right (min_le_left cl cu) h.1.le).trans_lt h.2⟩)
      · have h := gu x (k t) (hkt.trans hdu')
        simpa only [A,depthMap,p,T,ite_eq_right hn] using
          (show jacobianBound c (fderiv ℝ U (x,k t)) from ⟨h.1,
            (mul_le_mul_of_nonneg_right (min_le_right cl cu) h.1.le).trans_lt h.2⟩)
    have he := (local_branch hl hu ha c p).fderiv_eq (𝕜 := ℝ)
    have hT := (reg t).smooth.contDiffAt ((hS.preimage continuous_snd).mem_nhds
      (show depthMap k p ∈ Prod.snd ⁻¹' S from hsub (abs_lt.mp hkt)))
    have hJ : 0 < jacobian (fderiv ℝ F p) := by
      rw [show fderiv ℝ F p = fderiv ℝ (compressLift c k T) p from he,
        compressLift_jacobian ((kc a).differentiable (by simp) t) (hT.differentiableAt (by simp))]
      exact add_pos_of_pos_of_nonneg (mul_pos hc hgood.1)
        (mul_nonneg (kmono a).deriv_nonneg (sub_nonneg.mpr hgood.2.le))
    refine ⟨hJ,?_⟩
    apply isLocalDiffeomorphAt_of_injective_mfderiv sm.contMDiffOn (hS.preimage continuous_snd)
      (show p ∈ Prod.snd ⁻¹' S from hsub (abs_lt.mp ht))
      BoundarylessManifold.isInteriorPoint (by simp) _ rfl
    rw [mfderiv_eq_fderiv]
    exact inj_of_jac hJ

end ExoticS4.KnotBar.SignedDepth
