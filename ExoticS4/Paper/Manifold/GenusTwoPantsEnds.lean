module

/-
Planar end coordinates for the genus-two boundary marking.
-/
public import ExoticS4.Paper.Manifold.KnotBarPiece

/-!
# End coordinates for two pants

The genus-two boundary marking in X l.652–656 pairs six ends of planar pants
in three annuli. Each end has a punctured disk coordinate: (z), (z-1),
or (1/(2z)). All three positive leg loops have the same counterclockwise
parametrization of radius (1/4) in these coordinates.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.StandardMarking

/-- A common coordinate for an end of the planar pants. -/
noncomputable def endCoord (r : Fin 3) (z : ℂ) : ℂ :=
  if r = 0 then z else if r = 1 then z - 1 else (2 * z)⁻¹

/-- The inverse punctured disk coordinate on each pants end. -/
noncomputable def fromEnd (r : Fin 3) (w : ℂ) : ℂ :=
  if r = 0 then w else if r = 1 then w + 1 else (2 * w)⁻¹

/-- All three coordinate disks have radius (1/3). -/
def endDisk : Set ℂ := {w | 0 < ‖w‖ ∧ ‖w‖ < 1 / 3}

/-- The end coordinate is nonzero throughout the pants. -/
theorem endCoord_ne_zero (r : Fin 3) {z : ℂ} (hz : z ∈ PantsShear.pants) :
    endCoord r z ≠ 0 := by
  fin_cases r <;> simp [endCoord, hz.1, sub_ne_zero.mpr hz.2]

private theorem inv_two_inv (w : ℂ) (hw : w ≠ 0) : (2 * (2 * w)⁻¹)⁻¹ = w := by
  field_simp

/-- The two formulas are inverse on the pants. -/
theorem fromEnd_endCoord (r : Fin 3) {z : ℂ} (hz : z ∈ PantsShear.pants) :
    fromEnd r (endCoord r z) = z := by
  fin_cases r
  · rfl
  · exact sub_add_cancel z 1
  · exact inv_two_inv z hz.1

/-- The two formulas are inverse on the punctured disk. -/
theorem endCoord_fromEnd (r : Fin 3) {w : ℂ} (hw : w ∈ endDisk) :
    endCoord r (fromEnd r w) = w := by
  have hne := norm_pos_iff.mp hw.1
  fin_cases r
  · rfl
  · exact add_sub_cancel_right w 1
  · exact inv_two_inv w hne

theorem norm_outerCoord (w : ℂ) : ‖(2 * w)⁻¹‖ = (2 * ‖w‖)⁻¹ := by
  simp

/-- The disk parameters land in the planar pants. -/
theorem fromEnd_mem_pants (r : Fin 3) {w : ℂ} (hw : w ∈ endDisk) :
    fromEnd r w ∈ PantsShear.pants := by
  have hne := norm_pos_iff.mp hw.1
  have hsmall := hw.2
  fin_cases r
  · change w ≠ 0 ∧ w ≠ 1
    exact ⟨hne, fun h ↦ by norm_num [h] at hsmall⟩
  · change w + 1 ≠ 0 ∧ w + 1 ≠ 1
    constructor
    · intro h
      have h' : w = -1 := eq_neg_of_add_eq_zero_left h
      norm_num [h'] at hsmall
    · simpa using hne
  · change (2 * w)⁻¹ ≠ 0 ∧ (2 * w)⁻¹ ≠ 1
    refine ⟨inv_ne_zero (mul_ne_zero (by norm_num) hne), ?_⟩
    intro he
    have he' : 2 * w = 1 := inv_eq_one.mp he
    have hn := congrArg norm he'
    norm_num [norm_mul] at hn
    linarith

/-- Membership in alternate ends forces disjoint bounds on the same planar point. -/
theorem endCoords_disjoint {z : ℂ} (hz : z ∈ PantsShear.pants) :
    Pairwise fun r s ↦ ¬ (endCoord r z ∈ endDisk ∧ endCoord s z ∈ endDisk) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
  have hout : endCoord 2 z ∈ endDisk → (3 / 2 : ℝ) < ‖z‖ := by
    intro h
    have h' : ‖(2 * z)⁻¹‖ < (1 / 3 : ℝ) := h.2
    rw [norm_outerCoord, ← one_div,
      one_div_lt (by positivity : 0 < 2 * ‖z‖) (by norm_num)] at h'
    norm_num at h'
    linarith
  have h01 : ¬ (endCoord 0 z ∈ endDisk ∧ endCoord 1 z ∈ endDisk) := by
    rintro ⟨h₀, h₁⟩
    have hz₀ : ‖z‖ < (1 / 3 : ℝ) := h₀.2
    have hz₁ : ‖z - 1‖ < (1 / 3 : ℝ) := h₁.2
    have hsum := norm_sub_le z (z - 1)
    rw [sub_sub_cancel, norm_one] at hsum
    linarith
  have h02 : ¬ (endCoord 0 z ∈ endDisk ∧ endCoord 2 z ∈ endDisk) := by
    rintro ⟨h₀, h₂⟩
    have hz₀ : ‖z‖ < (1 / 3 : ℝ) := h₀.2
    linarith [hout h₂]
  have h12 : ¬ (endCoord 1 z ∈ endDisk ∧ endCoord 2 z ∈ endDisk) := by
    rintro ⟨h₁, h₂⟩
    have hz₁ : ‖z - 1‖ < (1 / 3 : ℝ) := h₁.2
    have hsum := norm_add_le (z - 1) 1
    rw [sub_add_cancel, norm_one] at hsum
    linarith [hout h₂]
  intro r s hrs
  fin_cases r <;> fin_cases s
  · exact (hrs rfl).elim
  · exact h01
  · exact h02
  · exact fun h ↦ h01 h.symm
  · exact (hrs rfl).elim
  · exact h12
  · exact fun h ↦ h02 h.symm
  · exact fun h ↦ h12 h.symm
  · exact (hrs rfl).elim

/-- Reversing the exponential loop is pointwise inversion. -/
theorem expLoop_reverse (t : I) : Circle.expLoop.symm t = (Circle.expLoop t)⁻¹ := by
  change Circle.expLoop (unitInterval.symm t) = _
  rw [Circle.expLoop_apply, Circle.expLoop_apply, ← Circle.exp_neg]
  change Circle.exp (2 * Real.pi * (1 - (t : ℝ))) = _
  rw [show 2 * Real.pi * (1 - (t : ℝ)) = 2 * Real.pi + -(2 * Real.pi * (t : ℝ)) by ring]
  simp [Circle.exp_add]

/-- The three marked boundary loops agree pointwise in the normalized end coordinates. -/
theorem endCoord_legLoop (r : Fin 3) (t : I) :
    endCoord r (PantsShear.legLoop r t) = (1 / 4 : ℂ) * (Circle.expLoop t : ℂ) := by
  fin_cases r
  · change 0 + (↑(1 / 4 : ℝ) : ℂ) * (Circle.expLoop t : ℂ) = _
    push_cast
    ring
  · change 1 + (↑(1 / 4 : ℝ) : ℂ) * (Circle.expLoop t : ℂ) - 1 = _
    push_cast
    ring
  · change (2 * (0 + (↑(2 : ℝ) : ℂ) * (Circle.expLoop (unitInterval.symm t) : ℂ)))⁻¹ = _
    change (2 * (0 + (↑(2 : ℝ) : ℂ) * (Circle.expLoop.symm t : ℂ)))⁻¹ = _
    rw [expLoop_reverse, Circle.coe_inv]
    push_cast
    field_simp
    ring

/-- The collar height is rescaled into the punctured disk. The extension by zero on the
other half of the collar will give a closed equation for the graph of the gluing. -/
noncomputable def cuffRadius (h : ℝ) : ℝ :=
  max h 0 / (1 + 3 * max h 0)

/-- The disk coordinate of the positive half collar, extended by zero. -/
noncomputable def cuffDisk (p : Circle × ℝ) : ℂ :=
  (cuffRadius p.2 : ℂ) * p.1

theorem continuous_cuffDisk : Continuous cuffDisk := by
  have hr : Continuous cuffRadius := by
    unfold cuffRadius
    have hm : Continuous (fun h : ℝ ↦ max h 0) := continuous_id.max continuous_const
    refine hm.div (continuous_const.add (continuous_const.mul hm)) fun h ↦ ?_
    have hh : 0 ≤ max h 0 := le_max_right _ _
    exact (show 0 < 1 + 3 * max h 0 by linarith).ne'
  exact ((Complex.continuous_ofReal.comp hr).comp continuous_snd).mul
    (continuous_subtypeVal.comp continuous_fst)

theorem cuffRadius_nonneg (h : ℝ) : 0 ≤ cuffRadius h := by
  unfold cuffRadius
  positivity

theorem norm_cuffDisk (p : Circle × ℝ) : ‖cuffDisk p‖ = cuffRadius p.2 := by
  simp [cuffDisk, abs_of_nonneg (cuffRadius_nonneg _)]

theorem cuffDisk_mem_endDisk (p : Circle × ℝ) (hp : 0 < p.2) :
    cuffDisk p ∈ endDisk := by
  rw [endDisk, mem_ofPred_eq, norm_cuffDisk, cuffRadius, max_eq_left hp.le]
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem cuffDisk_ne_zero_iff (p : Circle × ℝ) : cuffDisk p ≠ 0 ↔ 0 < p.2 := by
  rw [← norm_pos_iff, norm_cuffDisk, cuffRadius, div_pos_iff_of_pos_right (by positivity)]
  simp

private theorem diskHeight_pos {w : ℂ} (hw : w ∈ endDisk) :
    0 < ‖w‖ / (1 - 3 * ‖w‖) :=
  div_pos hw.1 (by linarith [hw.2])

/-- The inverse of the disk coordinates, defined on the punctured disk. -/
noncomputable def cuffDiskInv (w : ℂ) : Circle × ℝ :=
  (if h : w ≠ 0 then PantsShear.circlePhase w h else 1, ‖w‖ / (1 - 3 * ‖w‖))

theorem continuousOn_cuffDiskInv : ContinuousOn cuffDiskInv endDisk := by
  have hphase : ContinuousOn (fun w ↦
      if h : w ≠ 0 then PantsShear.circlePhase w h else 1) endDisk := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    have h : ContinuousOn PantsShear.phase endDisk :=
      PantsShear.contDiffOn_phase.continuousOn.mono fun _ hw ↦ norm_pos_iff.mp hw.1
    refine h.congr fun w hw ↦ ?_
    change ((if h : w ≠ 0 then PantsShear.circlePhase w h else 1 : Circle) : ℂ) = _
    rw [dite_eq_left (norm_pos_iff.mp hw.1)]
    rfl
  exact hphase.prodMk (continuous_norm.continuousOn.div
    (by fun_prop) (fun w hw ↦ (show 0 < 1 - 3 * ‖w‖ by linarith [hw.2]).ne'))

theorem cuffDiskInv_cuffDisk (p : Circle × ℝ) (hp : 0 < p.2) :
    cuffDiskInv (cuffDisk p) = p := by
  have hne := (cuffDisk_ne_zero_iff p).mpr hp
  have hr : 0 < cuffRadius p.2 := by
    rw [cuffRadius, max_eq_left hp.le]
    positivity
  apply Prod.ext
  · apply Circle.ext
    change ((if h : cuffDisk p ≠ 0 then PantsShear.circlePhase (cuffDisk p) h
      else 1 : Circle) : ℂ) = _
    rw [dite_eq_left hne]
    exact PantsShear.phase_pos_mul hr p.1
  · change ‖cuffDisk p‖ / (1 - 3 * ‖cuffDisk p‖) = p.2
    rw [norm_cuffDisk, cuffRadius, max_eq_left hp.le]
    have hd : 0 < 1 + 3 * p.2 := by positivity
    field_simp
    ring

theorem cuffDisk_cuffDiskInv {w : ℂ} (hw : w ∈ endDisk) :
    cuffDisk (cuffDiskInv w) = w := by
  have hne := norm_pos_iff.mp hw.1
  have hr : cuffRadius (cuffDiskInv w).2 = ‖w‖ := by
    change cuffRadius (‖w‖ / (1 - 3 * ‖w‖)) = _
    rw [cuffRadius, max_eq_left (diskHeight_pos hw).le]
    have hd : 0 < 1 - 3 * ‖w‖ := by linarith [hw.2]
    have hsum : 1 + 3 * (‖w‖ / (1 - 3 * ‖w‖)) = 1 / (1 - 3 * ‖w‖) := by
      rw [eq_div_iff hd.ne', add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']
      ring
    rw [hsum, div_div_eq_mul_div]
    simpa using div_mul_cancel₀ ‖w‖ hd.ne'
  unfold cuffDisk
  rw [hr]
  change (‖w‖ : ℂ) * ((if h : w ≠ 0 then PantsShear.circlePhase w h else 1 : Circle) : ℂ) = w
  rw [dite_eq_left hne]
  change (‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) = w
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw.1.ne')

/-- Each open half of a cuff can be identified with a punctured disk. -/
noncomputable def positiveCuffDisk : OpenPartialHomeomorph (Circle × ℝ) ℂ where
  toFun := cuffDisk
  invFun := cuffDiskInv
  source := {p | 0 < p.2}
  target := endDisk
  map_source' := cuffDisk_mem_endDisk
  map_target' := fun _ ↦ diskHeight_pos
  left_inv' := cuffDiskInv_cuffDisk
  right_inv' := fun _ ↦ cuffDisk_cuffDiskInv
  open_source := isOpen_lt continuous_const continuous_snd
  open_target := by
    change IsOpen ({w : ℂ | 0 < ‖w‖} ∩ {w : ℂ | ‖w‖ < 1 / 3})
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  continuousOn_toFun := continuous_cuffDisk.continuousOn
  continuousOn_invFun := continuousOn_cuffDiskInv

/-- The planar pants as an open subset with its inherited chart. -/
def planarPants : TopologicalSpace.Opens ℂ :=
  ⟨PantsShear.pants, PantsShear.isOpen_pants⟩

instance : Nonempty planarPants :=
  ⟨⟨2, by change (2 : ℂ) ≠ 0 ∧ (2 : ℂ) ≠ 1; norm_num⟩⟩

open Classical in
/-- The disk end of one pants, with the pants coordinate retained in the target. -/
noncomputable def diskToPants (r : Fin 3) : OpenPartialHomeomorph ℂ planarPants where
  toFun w := if h : w ∈ endDisk then ⟨fromEnd r w, fromEnd_mem_pants r h⟩ else Classical.arbitrary _
  invFun z := endCoord r z
  source := endDisk
  target := {z | endCoord r z ∈ endDisk}
  map_source' w hw := by
    change endCoord r ↑(if h : w ∈ endDisk then
      (⟨fromEnd r w, fromEnd_mem_pants r h⟩ : planarPants) else Classical.arbitrary _) ∈ endDisk
    rw [dite_eq_left hw, endCoord_fromEnd r hw]
    exact hw
  map_target' _ hz := hz
  left_inv' w hw := by simp [hw, endCoord_fromEnd r hw]
  right_inv' z hz := by
    have h := fromEnd_endCoord r z.property
    apply Subtype.ext
    change ((if hh : endCoord r z ∈ endDisk then
      ⟨fromEnd r (endCoord r z), fromEnd_mem_pants r hh⟩ else
      Classical.arbitrary planarPants : planarPants) : ℂ) = z
    rw [dite_eq_left (show endCoord r z ∈ endDisk from hz)]
    exact h
  open_source := positiveCuffDisk.open_target
  open_target := by
    have hc : Continuous (fun z : planarPants ↦ endCoord r z) := by
      fin_cases r
      · exact continuous_subtypeVal
      · exact continuous_subtypeVal.sub continuous_const
      · exact (continuous_const.mul continuous_subtypeVal).inv₀
          fun z ↦ mul_ne_zero (by norm_num) z.property.1
    exact positiveCuffDisk.open_target.preimage hc
  continuousOn_toFun := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    have hc : ContinuousOn (fromEnd r) endDisk := by
      fin_cases r
      · exact continuous_id.continuousOn
      · exact (continuous_id.add continuous_const).continuousOn
      · exact (continuous_const.mul continuous_id).continuousOn.inv₀
          fun w hw ↦ mul_ne_zero (by norm_num) (norm_pos_iff.mp hw.1)
    refine hc.congr fun w hw ↦ ?_
    change ((if h : w ∈ endDisk then ⟨fromEnd r w, fromEnd_mem_pants r h⟩
      else Classical.arbitrary planarPants : planarPants) : ℂ) = _
    rw [dite_eq_left hw]
  continuousOn_invFun := by
    fin_cases r
    · exact continuous_subtypeVal.continuousOn
    · exact (continuous_subtypeVal.sub continuous_const).continuousOn
    · exact ((continuous_const.mul continuous_subtypeVal).inv₀
        fun z : planarPants ↦ mul_ne_zero (by norm_num) z.property.1).continuousOn

/-- Reverse the sign of the height on the negative half of the cuff. -/
noncomputable def cuffFlip : (Circle × ℝ) ≃ₜ (Circle × ℝ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.prodMk continuous_snd.neg

/-- Reverse the circle coordinate on the positive half of the cuff. -/
noncomputable def cuffAngleFlip : (Circle × ℝ) ≃ₜ (Circle × ℝ) where
  toFun p := (p.1⁻¹, p.2)
  invFun p := (p.1⁻¹, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.inv.prodMk continuous_snd
  continuous_invFun := continuous_fst.inv.prodMk continuous_snd

/-- The reversed leg of a cuff uses its positive half. Its other leg uses its negative half. -/
noncomputable def legFlip (reversed : Bool) : (Circle × ℝ) ≃ₜ (Circle × ℝ) :=
  if reversed then cuffAngleFlip else cuffFlip

/-- The disk chart on either half of the cuff, with the specified orientation of the leg. -/
noncomputable def cuffToPants (i : Fin 2) (r : Fin 3) :
    OpenPartialHomeomorph (Circle × ℝ) planarPants :=
  ((legFlip (pantsLegReversed i r)).toOpenPartialHomeomorph.trans positiveCuffDisk).trans
    (diskToPants r)

/-- The norm bound at the marked circle is equivalent to a height bound. -/
theorem cuffRadius_le_quarter_iff {h : ℝ} (hh : 0 < h) :
    cuffRadius h ≤ 1 / 4 ↔ h ≤ 1 := by
  rw [cuffRadius, max_eq_left hh.le, div_le_iff₀ (by positivity)]
  constructor <;> intro h' <;> linarith

theorem cuffToPants_source (i : Fin 2) (r : Fin 3) :
    (cuffToPants i r).source = {p | 0 < (legFlip (pantsLegReversed i r) p).2} := by
  ext p
  let q := legFlip (pantsLegReversed i r) p
  change ((True ∧ 0 < q.2) ∧ cuffDisk q ∈ endDisk) ↔ 0 < q.2
  simp only [true_and]
  exact and_iff_left_of_imp (cuffDisk_mem_endDisk _)

theorem cuffToPants_target (i : Fin 2) (r : Fin 3) :
    (cuffToPants i r).target = {z : planarPants | endCoord r z ∈ endDisk} := by
  ext z
  change (endCoord r z ∈ endDisk ∧ (endCoord r z ∈ endDisk ∧ True)) ↔ endCoord r z ∈ endDisk
  simp

/-- The attaching graph is the equality of the planar and extended cuff disk coordinates.
Nonvanishing of the planar coordinate excludes the zero slice and the wrong half. -/
theorem cuffToPants_eq_iff (i : Fin 2) (r : Fin 3) (p : Circle × ℝ) (z : planarPants) :
    p ∈ (cuffToPants i r).source ∧ cuffToPants i r p = z ↔
      cuffDisk (legFlip (pantsLegReversed i r) p) = endCoord r z := by
  classical
  let p' := legFlip (pantsLegReversed i r) p
  have hg (hp : 0 < p'.2) :
      (cuffToPants i r p : ℂ) = fromEnd r (cuffDisk p') := by
    change ((if h : cuffDisk p' ∈ endDisk then
      ⟨fromEnd r (cuffDisk p'), fromEnd_mem_pants r h⟩ else
      Classical.arbitrary planarPants : planarPants) : ℂ) = _
    rw [dite_eq_left (cuffDisk_mem_endDisk p' hp)]
  rw [cuffToPants_source]
  change (0 < p'.2 ∧ _) ↔ _
  constructor
  · rintro ⟨hp, rfl⟩
    rw [hg hp, endCoord_fromEnd r (cuffDisk_mem_endDisk p' hp)]
  · intro h
    have hp := (cuffDisk_ne_zero_iff p').mp (h ▸ endCoord_ne_zero r z.property)
    refine ⟨hp, Subtype.ext ?_⟩
    rw [hg hp, h, fromEnd_endCoord r z.property]

end ExoticS4.KnotBar.StandardMarking
