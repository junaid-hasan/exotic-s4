module

/-
Path connectedness and groupoid van Kampen for OSpace and iterated knot-bar attachments.
-/
public import ExoticS4.Paper.Manifold.BarVanKampen
public import ExoticS4.Paper.Manifold.NodeCircle

/-!
# Path connectedness and groupoid van Kampen for `OSpace` and `W = O ∪ bars`

Paper X l.513–520, 692–709, 718–732. We prove:
* `BundleSpace`, `fillBlock`, `OSpace`, and the corner overlap
  `leftImage fillGlue ∩ rightImage fillGlue` are all path connected;
* `OSpace` satisfies single-basepoint marked groupoid van Kampen
  (`TauCeti.isPushout_fundamentalGroupoidOn`) at the corner reference point;
* `AttachToO S H a b` satisfies unconditional two-point marked groupoid van Kampen; and
* `BarChain` packages any finite chain of successive two-pants knot-bar attachments onto a
  receiving space (in particular `OSpace` for `W = O ∪ bars`), preserving path connectedness and
  supplying the unconditional marked groupoid pushout at each attachment step.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology CategoryTheory Limits

namespace ExoticS4.KnotBar

attribute [local instance] finrank_real_complex_fact'

/-! ### Path connectedness of `BundleSpace` -/

/-- The punctured fiber `ℂ ∖ {-1, 1, 3}` is path connected. -/
theorem isPathConnected_punctures_compl : IsPathConnected (puncturesᶜ : Set ℂ) := by
  have hfin : punctures.Countable := by
    change ({-1, 1, 3} : Set ℂ).Countable
    exact (Set.toFinite _).countable
  exact hfin.isPathConnected_compl_of_one_lt_rank (E := ℂ)
    (by norm_num [Complex.rank_real_complex])

/-- The first slit base chart `baseA` is star-convex, hence path connected. -/
theorem isPathConnected_baseA : IsPathConnected baseA :=
  starConvex_baseA.isPathConnected (.inr ⟨by norm_num, by norm_num⟩)

/-- The first bundle block `blockA = fiber × baseA` is path connected. -/
theorem isPathConnected_blockA : IsPathConnected (blockA : Set (ℂ × ℂ)) := by
  change IsPathConnected (puncturesᶜ ×ˢ baseA)
  exact isPathConnected_punctures_compl.prod isPathConnected_baseA

instance blockAPathConnected : PathConnectedSpace blockA :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_blockA

/-- The left-hand component of the second slit base chart `baseB`. -/
def leftBaseB : Set ℂ := {w | w.re < 1 / 2 ∧ (w.im ≠ 0 ∨ w.re < 0)}

/-- The left-hand component of `baseB` contracts to `-1/4` to the left of its slit `[0, 1]`. -/
theorem starConvex_leftBaseB : StarConvex ℝ (-1 / 4 : ℂ) leftBaseB := by
  rintro z hz u v hu hv huv
  simp only [leftBaseB, mem_ofPred_eq, Complex.add_im, Complex.add_re,
    Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_div, neg_zero, mul_zero, zero_mul,
    add_zero, zero_add, sub_zero] at hz ⊢
  by_cases hv0 : v = 0
  · subst hv0
    have hu1 : u = 1 := by linarith
    subst hu1
    exact ⟨by norm_num, .inr (by norm_num)⟩
  · have hlt_half : u * (-1 / 4) + v * z.re < 1 / 2 := by
      have hpt : (-1 / 4 : ℝ) ∈ Iio (1 / 2) := by norm_num
      simpa only [smul_eq_mul, mem_Iio] using (convex_Iio (1 / 2)) hpt hz.1 hu hv huv
    refine ⟨hlt_half, ?_⟩
    rcases hz.2 with hzim | hzre
    · exact .inl (mul_ne_zero hv0 hzim)
    · have hpt0 : (-1 / 4 : ℝ) ∈ Iio 0 := by norm_num
      exact .inr (by simpa only [smul_eq_mul, mem_Iio] using
        (convex_Iio 0) hpt0 hzre hu hv huv)

theorem isPathConnected_leftBaseB : IsPathConnected leftBaseB :=
  starConvex_leftBaseB.isPathConnected ⟨by norm_num, .inr (by norm_num)⟩

theorem isPathConnected_nodeBaseB : IsPathConnected nodeBaseB :=
  starConvex_nodeBaseB.isPathConnected ⟨by norm_num, .inr (by norm_num)⟩

/-- `baseB` is the union of its two path-connected halves `leftBaseB` and `nodeBaseB`. -/
theorem baseB_eq_union : baseB = leftBaseB ∪ nodeBaseB := by
  ext w
  simp only [baseB, leftBaseB, nodeBaseB, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨hne, h⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine .inl ⟨hlt, ?_⟩
      rcases h with him | h0 | h1
      · exact .inl him
      · exact .inr h0
      · linarith
    · refine .inr ⟨hgt, ?_⟩
      rcases h with him | h0 | h1
      · exact .inl him
      · linarith
      · exact .inr h1
  · rintro (⟨hlt, h⟩ | ⟨hgt, h⟩)
    · exact ⟨ne_of_lt hlt, h.imp id .inl⟩
    · exact ⟨ne_of_gt hgt, h.imp id Or.inr⟩

/-- `BundleSpace` is path connected: `blockA` is path connected and meets both halves of
`blockB`. -/
instance bundleSpacePathConnected : PathConnectedSpace BundleSpace := by
  apply pathConnectedSpace_iff_univ.mpr
  let SL : Set blockB := {y | y.val.2 ∈ leftBaseB}
  let SR : Set blockB := {y | y.val.2 ∈ nodeBaseB}
  have hA : IsPathConnected (range (OpenGlue.inl bundleGlue)) :=
    isPathConnected_range OpenGlue.continuous_inl
  have hSL_pc : IsPathConnected (OpenGlue.inr bundleGlue '' SL) := by
    have h1 : IsPathConnected (puncturesᶜ ×ˢ leftBaseB) :=
      isPathConnected_punctures_compl.prod isPathConnected_leftBaseB
    have hsub : puncturesᶜ ×ˢ leftBaseB ⊆ (blockB : Set (ℂ × ℂ)) := fun p hp ↦
      ⟨hp.1, baseB_eq_union ▸ .inl hp.2⟩
    let j : ↥(puncturesᶜ ×ˢ leftBaseB) → BundleSpace :=
      fun p ↦ OpenGlue.inr bundleGlue ⟨p.val, hsub p.property⟩
    have hj : Continuous j :=
      OpenGlue.continuous_inr.comp
        (Continuous.subtype_mk continuous_subtypeVal fun p ↦ hsub p.property)
    have hrng : range j = OpenGlue.inr bundleGlue '' SL := by
      ext x
      constructor
      · rintro ⟨⟨p, hp⟩, rfl⟩
        exact ⟨⟨p, hsub hp⟩, hp.2, rfl⟩
      · rintro ⟨⟨p, hpB⟩, hpL, rfl⟩
        exact ⟨⟨p, ⟨hpB.1, hpL⟩⟩, rfl⟩
    let : PathConnectedSpace ↥(puncturesᶜ ×ˢ leftBaseB) :=
      isPathConnected_iff_pathConnectedSpace.mp h1
    exact hrng ▸ isPathConnected_range hj
  have hSR_pc : IsPathConnected (OpenGlue.inr bundleGlue '' SR) := by
    have h1 : IsPathConnected (puncturesᶜ ×ˢ nodeBaseB) :=
      isPathConnected_punctures_compl.prod isPathConnected_nodeBaseB
    have hsub : puncturesᶜ ×ˢ nodeBaseB ⊆ (blockB : Set (ℂ × ℂ)) := fun p hp ↦
      ⟨hp.1, nodeBaseB_subset hp.2⟩
    let j : ↥(puncturesᶜ ×ˢ nodeBaseB) → BundleSpace :=
      fun p ↦ OpenGlue.inr bundleGlue ⟨p.val, hsub p.property⟩
    have hj : Continuous j :=
      OpenGlue.continuous_inr.comp
        (Continuous.subtype_mk continuous_subtypeVal fun p ↦ hsub p.property)
    have hrng : range j = OpenGlue.inr bundleGlue '' SR := by
      ext x
      constructor
      · rintro ⟨⟨p, hp⟩, rfl⟩
        exact ⟨⟨p, hsub hp⟩, hp.2, rfl⟩
      · rintro ⟨⟨p, hpB⟩, hpR, rfl⟩
        exact ⟨⟨p, ⟨hpB.1, hpR⟩⟩, rfl⟩
    let : PathConnectedSpace ↥(puncturesᶜ ×ˢ nodeBaseB) :=
      isPathConnected_iff_pathConnectedSpace.mp h1
    exact hrng ▸ isPathConnected_range hj
  have hmeetL : (range (OpenGlue.inl bundleGlue) ∩ (OpenGlue.inr bundleGlue '' SL)).Nonempty := by
    refine ⟨ptA (fiberBase, wUL), ?_, ?_⟩
    · rw [ptA_of_mem ⟨fiberBase_notMem, wUL_mem⟩]
      exact mem_range_self _
    · have hwB : wUL ∈ leftBaseB := ⟨by norm_num [wUL], .inl (by norm_num [wUL])⟩
      have hovL : (fiberBase, wUL) ∈ overlapSet :=
        ⟨fiberBase_notMem, by norm_num [wUL], by norm_num [wUL]⟩
      have heq : ptA (fiberBase, wUL) = ptB (fiberBase, wUL) := by
        rw [ptA_eq_ptB hovL, pw_fiberBase]
      rw [heq, ptB_of_mem ⟨fiberBase_notMem, baseB_eq_union ▸ .inl hwB⟩]
      exact ⟨⟨(fiberBase, wUL), ⟨fiberBase_notMem, baseB_eq_union ▸ .inl hwB⟩⟩, hwB, rfl⟩
  have hmeetR : ((range (OpenGlue.inl bundleGlue) ∪ OpenGlue.inr bundleGlue '' SL) ∩
      (OpenGlue.inr bundleGlue '' SR)).Nonempty := by
    refine ⟨ptA (fiberBase, wUR), .inl ?_, ?_⟩
    · rw [ptA_of_mem ⟨fiberBase_notMem, .inl (by norm_num [wUR])⟩]
      exact mem_range_self _
    · have hwR : wUR ∈ nodeBaseB := ⟨by norm_num [wUR], .inl (by norm_num [wUR])⟩
      have hovR : (fiberBase, wUR) ∈ overlapSet :=
        ⟨fiberBase_notMem, by norm_num [wUR], by norm_num [wUR]⟩
      have heq : ptA (fiberBase, wUR) = ptB (fiberBase, wUR) := by
        rw [ptA_eq_ptB hovR, pw_fiberBase]
      rw [heq, ptB_of_mem ⟨fiberBase_notMem, nodeBaseB_subset hwR⟩]
      exact ⟨⟨(fiberBase, wUR), ⟨fiberBase_notMem, nodeBaseB_subset hwR⟩⟩, hwR, rfl⟩
  have hcov : (range (OpenGlue.inl bundleGlue) ∪ OpenGlue.inr bundleGlue '' SL) ∪
      OpenGlue.inr bundleGlue '' SR = (univ : Set BundleSpace) := by
    rw [union_assoc, ← image_union]
    have hSLR : SL ∪ SR = univ := by
      ext y
      simp only [SL, SR, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      have hy : y.val.2 ∈ baseB := y.property.2
      rwa [baseB_eq_union] at hy
    rw [hSLR, image_univ]
    exact OpenGlue.range_inl_union_range_inr
  rw [← hcov]
  exact (hA.union hSL_pc hmeetL).union hSR_pc hmeetR

/-! ### Path connectedness and single-basepoint van Kampen for `OSpace` -/

/-- Every open complex annulus `{z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < r₁}` with `0 ≤ r₀ < r₁` is
path connected. -/
theorem isPathConnected_annulus {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (hlt : r₀ < r₁) :
    IsPathConnected {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < r₁} := by
  have hIoo : IsPathConnected (Ioo r₀ r₁) :=
    (convex_Ioo r₀ r₁).isPathConnected ⟨(r₀ + r₁) / 2, by linarith, by linarith⟩
  let : PathConnectedSpace ↥(Ioo r₀ r₁) := isPathConnected_iff_pathConnectedSpace.mp hIoo
  let polar : ↥(Ioo r₀ r₁) × ℝ → ℂ :=
    fun p ↦ ((p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hcont : Continuous polar := by
    change Continuous (fun p : ↥(Ioo r₀ r₁) × ℝ ↦
      ((p.1.val : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
    fun_prop
  have hrng : range polar = {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < r₁} := by
    ext z
    simp only [mem_range, mem_ofPred_eq, polar]
    constructor
    · rintro ⟨⟨⟨r, hr0, hr1⟩, θ⟩, rfl⟩
      have hrpos : 0 < r := lt_of_le_of_lt h0 hr0
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨hr0, hr1⟩
    · rintro ⟨hz0, hz1⟩
      refine ⟨(⟨‖z‖, hz0, hz1⟩, z.arg), ?_⟩
      exact Complex.norm_mul_exp_arg_mul_I z
  exact hrng ▸ isPathConnected_range hcont

/-- The corner filling block `fillSet = {|α| < 1/4} × {1/2 < |β| < 2}` is path connected. -/
theorem isPathConnected_fillSet : IsPathConnected fillSet := by
  have hball : IsPathConnected (Metric.ball (0 : ℂ) (1 / 4)) :=
    (convex_ball (0 : ℂ) (1 / 4)).isPathConnected ⟨0, by norm_num⟩
  have hann : IsPathConnected {β : ℂ | 1 / 2 < ‖β‖ ∧ ‖β‖ < 2} :=
    isPathConnected_annulus (by norm_num) (by norm_num)
  convert hball.prod hann using 1
  ext q
  simp [fillSet, Metric.mem_ball, dist_zero_right]

instance fillBlockPathConnected : PathConnectedSpace fillBlock :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_fillSet

/-- The corner attaching target in `fillBlock` is the entire punctured-disc product `{α ≠ 0}`. -/
theorem fillGlue_target_eq :
    fillGlue.target = {q : fillBlock | q.val.1 ≠ 0} := by
  rw [fillGlue, OpenGlue.partialHomeomorph_target]
  ext q
  simp only [fillA, fillB, Opens.mem_restr_target, fillAmbient, mem_union, mem_ofPred_eq]
  constructor
  · rintro (⟨_, hne, _⟩ | ⟨_, hne, _⟩) <;> exact hne
  · intro hne
    have hα : ‖q.val.1‖ < 1 / 4 := q.property.1
    have hw0 : 1 + q.val.1 ≠ 0 := by
      intro h0
      have h1 : q.val.1 = -1 := eq_neg_of_add_eq_zero_right h0
      rw [h1, norm_neg, norm_one] at hα
      linarith
    have hw1 : 1 + q.val.1 ≠ 1 := by
      intro h1
      exact hne (add_left_cancel (h1.trans (add_zero 1).symm))
    have hab : 1 + q.val.1 ∈ baseA ∪ baseB := by
      rw [baseA_union_baseB]
      exact ⟨hw0, hw1⟩
    rcases hab with hA | hB
    · exact .inl ⟨q.property, hne, hA⟩
    · exact .inr ⟨q.property, hne, hB⟩

/-- The corner overlap `leftImage fillGlue ∩ rightImage fillGlue` in `OSpace` is path connected. -/
theorem isPathConnected_fillOverlap :
    IsPathConnected (OpenGlue.leftImage fillGlue ∩ OpenGlue.rightImage fillGlue) := by
  have h1 : IsPathConnected {α : ℂ | 0 < ‖α‖ ∧ ‖α‖ < 1 / 4} :=
    isPathConnected_annulus (by norm_num) (by norm_num)
  have h2 : IsPathConnected {β : ℂ | 1 / 2 < ‖β‖ ∧ ‖β‖ < 2} :=
    isPathConnected_annulus (by norm_num) (by norm_num)
  have hprod := h1.prod h2
  let S₀ : Set (ℂ × ℂ) := {α : ℂ | 0 < ‖α‖ ∧ ‖α‖ < 1 / 4} ×ˢ {β : ℂ | 1 / 2 < ‖β‖ ∧ ‖β‖ < 2}
  have hsub : S₀ ⊆ fillSet := fun q hq ↦ ⟨hq.1.2, hq.2⟩
  let j : ↥S₀ → OSpace := fun q ↦ OpenGlue.inr fillGlue ⟨q.val, hsub q.property⟩
  have hj : Continuous j :=
    OpenGlue.continuous_inr.comp
      (Continuous.subtype_mk continuous_subtypeVal fun q ↦ hsub q.property)
  have hrng : range j = OpenGlue.leftImage fillGlue ∩ OpenGlue.rightImage fillGlue := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      have ht : (⟨q.val, hsub q.property⟩ : fillBlock) ∈ fillGlue.target := by
        rw [fillGlue_target_eq]
        exact norm_pos_iff.mp q.property.1.1
      rw [← OpenGlue.inr_preimage_range_inl] at ht
      exact ⟨ht, ⟨⟨q.val, hsub q.property⟩, rfl⟩⟩
    · rintro ⟨hxL, ⟨y, rfl⟩⟩
      have ht : y ∈ fillGlue.target := by
        rw [← OpenGlue.inr_preimage_range_inl]
        exact hxL
      rw [fillGlue_target_eq] at ht
      exact ⟨⟨y.val, ⟨norm_pos_iff.mpr ht, y.property.1⟩, y.property.2⟩, rfl⟩
  let : PathConnectedSpace ↥S₀ := isPathConnected_iff_pathConnectedSpace.mp hprod
  exact hrng ▸ isPathConnected_range hj

/-- The corner reference point in `OSpace`. -/
noncomputable def cornerOverlapPoint : OSpace :=
  fillCoordinates (cornerDiscPoint, cornerAnnulusPoint)

/-- The corner reference point belongs to the overlap of `BundleSpace` and `fillBlock`. -/
theorem cornerOverlapPoint_mem :
    cornerOverlapPoint ∈ OpenGlue.leftImage fillGlue ∩ OpenGlue.rightImage fillGlue := by
  refine ⟨?_, ⟨⟨(cornerDiscPoint.val, cornerAnnulusPoint.val),
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using cornerDiscPoint.property,
      cornerAnnulusPoint.property⟩⟩, rfl⟩⟩
  have hinv := bundleInclusion_ptA_fillInv
    (q := (cornerDiscPoint.val, cornerAnnulusPoint.val))
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using cornerDiscPoint.property,
      cornerAnnulusPoint.property⟩
    (by norm_num [cornerDiscPoint])
    (.inl (by norm_num [cornerDiscPoint]))
  exact ⟨ptA (fillInv (cornerDiscPoint.val, cornerAnnulusPoint.val)), hinv⟩

/-- **`OSpace` is path connected.** -/
instance oSpacePathConnected : PathConnectedSpace OSpace := by
  apply pathConnectedSpace_iff_univ.mpr
  change IsPathConnected (univ : Set (OpenGlue fillGlue))
  rw [← OpenGlue.range_inl_union_range_inr (e := fillGlue)]
  exact (isPathConnected_range OpenGlue.continuous_inl).union
    (isPathConnected_range OpenGlue.continuous_inr)
    ⟨cornerOverlapPoint, cornerOverlapPoint_mem⟩

/-- **Single-basepoint groupoid van Kampen for `OSpace`** on `{cornerOverlapPoint}`
(paper X l.513–520, 740–745). Because `BundleSpace`, `fillBlock`, and their punctured-disc
overlap are all path connected, a single basepoint meets every component. -/
theorem OSpace.isPushout_fundamentalGroupoidOn_singleton :
    IsPushout (C := Grpd.{0, 0})
      (Z := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' ({cornerOverlapPoint} : Set OSpace) :
          Set ↥(OpenGlue.leftImage fillGlue ∩ OpenGlue.rightImage fillGlue))))
      (X := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' ({cornerOverlapPoint} : Set OSpace) :
          Set (OpenGlue.leftImage fillGlue))))
      (Y := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' ({cornerOverlapPoint} : Set OSpace) :
          Set (OpenGlue.rightImage fillGlue))))
      (P := Grpd.of (TauCeti.FundamentalGroupoidOn ({cornerOverlapPoint} : Set OSpace)))
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.inclusion inter_subset_left) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.inclusion inter_subset_right) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.subtypeVal (OpenGlue.leftImage fillGlue)) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.subtypeVal (OpenGlue.rightImage fillGlue)) fun _ h ↦ h) := by
  refine OpenGlue.isPushout_fundamentalGroupoidOn fillGlue {cornerOverlapPoint} ?_ ?_ ?_
  · intro x hx
    exact ⟨cornerOverlapPoint, rfl,
      (isPathConnected_range OpenGlue.continuous_inl).joinedIn
        x hx cornerOverlapPoint cornerOverlapPoint_mem.1⟩
  · intro x hx
    exact ⟨cornerOverlapPoint, rfl,
      (isPathConnected_range OpenGlue.continuous_inr).joinedIn
        x hx cornerOverlapPoint cornerOverlapPoint_mem.2⟩
  · intro x hx
    exact ⟨cornerOverlapPoint, rfl,
      isPathConnected_fillOverlap.joinedIn x hx cornerOverlapPoint cornerOverlapPoint_mem⟩

/-! ### Unconditional van Kampen for `AttachToO` and iterated bar chains `W = O ∪ bars` -/

namespace BarAttachment

instance instPathConnectedSpace {M : Type} [TopologicalSpace M] [PathConnectedSpace M]
    (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    PathConnectedSpace (Space S H a b) :=
  pathConnectedSpace S H a b

/-- Marked fundamental groupoid pushout of the two open pieces of an attached knot bar,
with one marking on each component of the overlap (paper X l.718–732). -/
abbrev IsMarkedPushout {M : Type} [TopologicalSpace M]
    (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) : Prop :=
    IsPushout (C := Grpd.{0, 0})
      (Z := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' markings S H a b :
          Set ↥(OpenGlue.leftImage (attachment S H a b) ∩
            OpenGlue.rightImage (attachment S H a b)))))
      (X := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' markings S H a b :
          Set (OpenGlue.leftImage (attachment S H a b)))))
      (Y := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' markings S H a b :
          Set (OpenGlue.rightImage (attachment S H a b)))))
      (P := Grpd.of (TauCeti.FundamentalGroupoidOn (markings S H a b)))
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.inclusion inter_subset_left) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.inclusion inter_subset_right) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.subtypeVal (OpenGlue.leftImage (attachment S H a b))) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.subtypeVal (OpenGlue.rightImage (attachment S H a b))) fun _ h ↦ h)

/-- Marked van Kampen for attaching a knot bar to `OSpace` (paper X l.652–656, 718–732).
Path connectedness of the receiving space follows from `oSpacePathConnected`. -/
theorem AttachToO.isPushout_fundamentalGroupoidOn
    (S : SeamPair OSpace) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    IsMarkedPushout S H a b :=
  BarAttachment.isPushout_fundamentalGroupoidOn S H a b

/-- A telescope of successive two-pants handle/knot-bar attachments starting from a core
manifold `M₀` (paper X l.692–709, 718–732, `W = O ∪ bars`). Each `cons` step attaches one
certified `KnotBarPiece` along a seam pair in the current space and continues from the resulting
`BarAttachment.Space`. -/
inductive BarChain : (M₀ : Type) → [TopologicalSpace M₀] → Type 1 where
  /-- Zero attached bars: the core manifold `M₀` itself. -/
  | nil {M₀ : Type} [TopologicalSpace M₀] : BarChain M₀
  /-- Attach one certified handle/knot bar to `M₀` and continue attaching remaining bars. -/
  | cons {M₀ : Type} [TopologicalSpace M₀]
      (S : SeamPair M₀) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
      (rest : BarChain (Space S H a b)) : BarChain M₀

namespace BarChain

/-- Number of handle/knot bars attached in `W`. -/
def length : {M₀ : Type} → [TopologicalSpace M₀] → BarChain M₀ → ℕ
  | _, _, @BarChain.nil _ _ => 0
  | _, _, @BarChain.cons _ _ _ _ _ _ rest => rest.length + 1

/-- Resulting topological space at the end of the bar chain. -/
abbrev FinalSpace : {M₀ : Type} → [TopologicalSpace M₀] → BarChain M₀ → Type
  | M₀, _, @BarChain.nil _ _ => M₀
  | _, _, @BarChain.cons _ _ _ _ _ _ rest => rest.FinalSpace

/-- Topology on `W.FinalSpace`. -/
instance instTopologicalSpace :
    {M₀ : Type} → [TopologicalSpace M₀] → (W : BarChain M₀) → TopologicalSpace W.FinalSpace
  | _, inst, @BarChain.nil _ _ => inst
  | _, _, @BarChain.cons _ _ _ _ _ _ rest => rest.instTopologicalSpace

/-- Canonical open inclusion of the initial core `M₀` into `W.FinalSpace`. -/
noncomputable def coreInclusion :
    {M₀ : Type} → [TopologicalSpace M₀] → (W : BarChain M₀) → M₀ → W.FinalSpace
  | _, _, @BarChain.nil _ _ => id
  | _, _, @BarChain.cons _ _ S H a b rest =>
      rest.coreInclusion ∘ OpenGlue.inl (attachment S H a b)

/-- `coreInclusion` is an open embedding for every bar chain. -/
theorem isOpenEmbedding_coreInclusion :
    {M₀ : Type} → [TopologicalSpace M₀] → (W : BarChain M₀) → IsOpenEmbedding W.coreInclusion
  | _, _, @BarChain.nil _ _ => Topology.IsOpenEmbedding.id
  | _, _, @BarChain.cons _ _ S H a b rest =>
      rest.isOpenEmbedding_coreInclusion.comp (isOpenEmbedding_core S H a b)

theorem continuous_coreInclusion {M₀ : Type} [TopologicalSpace M₀] (W : BarChain M₀) :
    Continuous W.coreInclusion :=
  (isOpenEmbedding_coreInclusion W).continuous

/-- Every `BarChain` over a path-connected core (in particular `OSpace`) has path-connected
final space. -/
instance instPathConnectedSpace :
    {M₀ : Type} → [TopologicalSpace M₀] → [PathConnectedSpace M₀] →
      (W : BarChain M₀) → PathConnectedSpace W.FinalSpace
  | _, _, instPC, @BarChain.nil _ _ => instPC
  | _, _, _, @BarChain.cons _ _ S H a b rest =>
      letI := BarAttachment.pathConnectedSpace S H a b
      instPathConnectedSpace rest

/-- Append one more bar attachment at the end of an existing `BarChain`. -/
def snoc :
    {M₀ : Type} → [TopologicalSpace M₀] → (W : BarChain M₀) →
      SeamPair W.FinalSpace → KnotBarPiece → (Fin 2 → ℤ) → (Fin 2 → ℤ) → BarChain M₀
  | _, _, @BarChain.nil _ _, S, H, a, b => .cons S H a b .nil
  | _, _, @BarChain.cons _ _ S₀ H₀ a₀ b₀ rest, S, H, a, b =>
      .cons S₀ H₀ a₀ b₀ (rest.snoc S H a b)

/-- **Marked groupoid van Kampen at any step extending a `BarChain` over a path-connected core**
(paper X l.718–732). For `M₀ = OSpace`, `[PathConnectedSpace OSpace]` is automatic. -/
theorem step_isPushout_fundamentalGroupoidOn {M₀ : Type} [TopologicalSpace M₀]
    [PathConnectedSpace M₀] (W : BarChain M₀)
    (S : SeamPair W.FinalSpace) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    IsMarkedPushout S H a b :=
  BarAttachment.isPushout_fundamentalGroupoidOn S H a b

end BarChain

/-- Specialization of `BarChain` to the Route B filled bundle `OSpace` (`W = O ∪ bars`). -/
abbrev OSpaceBarChain := BarChain OSpace

end BarAttachment

end ExoticS4.KnotBar
