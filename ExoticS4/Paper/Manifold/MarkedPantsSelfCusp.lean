module

public import ExoticS4.Paper.Manifold.KnotBarPiece
public import TauCeti.Analysis.Normed.Module.Connected

/-!
# The two physical half-annuli at a marked self cuff

The two normalized small circles of a marked pair of pants occupy opposite
levels of its self-cuff collar (X l.618–623, 640–648, 652–669).
-/

set_option autoImplicit false

public noncomputable section

open Set Metric Topology Filter
open scoped unitInterval Real

namespace ExoticS4.KnotBar.GenusTwoMarking

private theorem pants_inside (c : ℂ) :
    IsPathConnected {z : ℂ | z ∈ PantsShear.pants ∧ ‖z - c‖ < 1 / 4} := by
  have he : {z : ℂ | z ∈ PantsShear.pants ∧ ‖z - c‖ < 1 / 4} = ball c (1 / 4) \ {0, 1} := by
    ext z
    simp [PantsShear.pants, Metric.mem_ball, dist_eq_norm, and_comm, and_assoc]
  rw [he]
  exact ((Set.finite_singleton (1 : ℂ)).insert 0).countable.isPathConnected_ball_sdiff
    (by simp [Complex.rank_real_complex]) c (by norm_num)

/-- Inversion about the centre identifies the exterior component with an open
ball punctured at finitely many points. -/
private theorem pants_outside (c : ℂ) :
    IsPathConnected {z : ℂ | z ∈ PantsShear.pants ∧ 1 / 4 < ‖z - c‖} := by
  let S : Set ℂ := {0, (-c)⁻¹, (1 - c)⁻¹}
  let U := ball (0 : ℂ) 4 \ S
  let f (z : ℂ) := c + z⁻¹
  have hs : S.Finite := ((Set.finite_singleton ((1 - c)⁻¹)).insert ((-c)⁻¹)).insert 0
  have hU : IsPathConnected U := hs.countable.isPathConnected_ball_sdiff (by simp [Complex.rank_real_complex]) 0 (by norm_num)
  have hc : ContinuousOn f U := continuousOn_const.add (continuousOn_inv₀.mono fun z hz h ↦ hz.2 (show z ∈ S from .inl (mem_singleton_iff.mp h)))
  have he : f '' U = {z : ℂ | z ∈ PantsShear.pants ∧ 1 / 4 < ‖z - c‖} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw0 : w ≠ 0 := fun h ↦ hw.2 (by simp [S, h])
      have hrad : ‖w‖ < 4 := mem_ball_zero_iff.mp hw.1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hz
        have h : w⁻¹ = -c := eq_neg_of_add_eq_zero_right hz
        exact hw.2 (by simp [S, ← h])
      · intro hz
        have h : w⁻¹ = 1 - c := by change c + w⁻¹ = 1 at hz; linear_combination hz
        exact hw.2 (by simp [S, ← h])
      · change 1 / 4 < ‖c + w⁻¹ - c‖
        rw [add_sub_cancel_left, norm_inv, ← one_div]
        exact one_div_lt_one_div_of_lt (norm_pos_iff.mpr hw0) hrad
    · rintro ⟨hz, hr⟩
      have hw : z - c ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hr)
      refine ⟨(z - c)⁻¹, ⟨mem_ball_zero_iff.mpr ?_, ?_⟩, ?_⟩
      · rw [norm_inv, ← one_div]
        have hi := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1 / 4) hr
        norm_num at hi
        simpa only [one_div] using hi
      · simp only [S, mem_insert_iff, mem_singleton_iff, inv_eq_zero, inv_inj, not_or]
        exact ⟨hw, (fun he ↦ hz.1 (by linear_combination he)), (fun he ↦ hz.2 (by linear_combination he))⟩
      · change c + ((z - c)⁻¹)⁻¹ = z
        rw [inv_inv, add_sub_cancel]
  rw [← he]
  exact hU.image' hc

private theorem expLoop_onto : Function.Surjective (Circle.expLoop : I → Circle) := by
  intro u
  have hset : Circle.exp '' Icc 0 (2 * π) = univ := by
    simpa only [zero_add, Circle.exp_surjective.range_eq] using Circle.periodic_exp.image_Icc Real.two_pi_pos 0
  obtain ⟨θ, hθ, rfl⟩ := (Set.ext_iff.mp hset u).mpr (mem_univ u)
  refine ⟨⟨θ / (2 * π), div_nonneg hθ.1 Real.two_pi_pos.le, (div_le_one Real.two_pi_pos).mpr hθ.2⟩, ?_⟩
  rw [Circle.expLoop_apply]
  change Circle.exp (2 * π * (θ / (2 * π))) = _
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']

private def center (b : Bool) : ℂ := if b then 1 else 0
private def leg (b : Bool) : Fin 3 := if b then 1 else 0

private def signedTime (b : Bool) : ℝ ≃ₜ ℝ :=
  if b then Homeomorph.refl _ else Homeomorph.neg ℝ

private def cuffParam (M : GenusTwoMarking) (i : Fin 2) (b : Bool) (q : Circle × ℝ) : M.carrier :=
  M.cuffCollar i.castSucc (q.1, signedTime b q.2)

private theorem cuffParam_open (M : GenusTwoMarking) (i : Fin 2) (b : Bool) :
    IsOpenEmbedding (cuffParam M i b) :=
  ((M.cuffCollar i.castSucc).isOpenEmbedding (M.cuffCollar_source i.castSucc)).comp
    ((Homeomorph.refl Circle).prodCongr (signedTime b)).isOpenEmbedding

private theorem level_polar (b : Bool) (t : I) :
    PantsShear.legLoop (leg b) t = center b + ((1 / 4 : ℝ) : ℂ) * (Circle.expLoop t : ℂ) := by
  cases b <;> rfl

private theorem level_radius (b : Bool) (t : I) : ‖PantsShear.legLoop (leg b) t - center b‖ = 1 / 4 := by
  rw [level_polar, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
  norm_num

private theorem native_level_onto (b : Bool) {z : ℂ} (h : ‖z - center b‖ = 1 / 4) :
    ∃ t : I, PantsShear.legLoop (leg b) t = z := by
  have hn : z - center b ≠ 0 := norm_pos_iff.mp (h ▸ (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨t, ht⟩ := expLoop_onto (PantsShear.circlePhase (z - center b) hn)
  refine ⟨t, ?_⟩
  have htc := congrArg (fun u : Circle ↦ (u : ℂ)) ht
  rw [level_polar, htc]
  change center b + ((1 / 4 : ℝ) : ℂ) * ((z - center b) / (‖z - center b‖ : ℂ)) = z
  rw [h, mul_div_assoc', mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by norm_num : (1 / 4 : ℝ) ≠ 0)), add_sub_cancel]

private def loopTime (b : Bool) (t : I) : I := if b then unitInterval.symm t else t

private theorem level_mark (M : GenusTwoMarking) (i : Fin 2) (b : Bool) (t : I) :
    (M.pantsChart i).symm (PantsShear.legLoop (leg b) t) = cuffParam M i b (Circle.expLoop (loopTime b t), 1) := by
  rw [M.pants_leg_collar]
  cases b <;> rfl

private theorem cuff_level_onto (M : GenusTwoMarking) (i : Fin 2) (b : Bool) (u : Circle) :
    ∃ t : I, (M.pantsChart i).symm (PantsShear.legLoop (leg b) t) = cuffParam M i b (u, 1) := by
  obtain ⟨t, rfl⟩ := expLoop_onto u
  refine ⟨loopTime b t, ?_⟩
  rw [level_mark]
  cases b <;> simp [loopTime]

private def halfCuff (M : GenusTwoMarking) (i : Fin 2) (b : Bool) : Set M.carrier :=
  cuffParam M i b '' (univ ×ˢ Ioo 0 1)

private def closedHalf (M : GenusTwoMarking) (i : Fin 2) (b : Bool) : Set M.carrier :=
  cuffParam M i b '' (univ ×ˢ Icc 0 1)

private theorem half_subset (M : GenusTwoMarking) (i : Fin 2) (b : Bool) :
    halfCuff M i b ⊆ closedHalf M i b :=
  image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)

private theorem half_open (M : GenusTwoMarking) (i : Fin 2) (b : Bool) : IsOpen (halfCuff M i b) :=
  (cuffParam_open M i b).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)

private theorem closedHalf_closed (M : GenusTwoMarking) (i : Fin 2) (b : Bool) : IsClosed (closedHalf M i b) :=
  ((isCompact_univ.prod isCompact_Icc).image (cuffParam_open M i b).continuous).isClosed

private theorem cuff_not_in_pants (M : GenusTwoMarking) (i : Fin 2) (r : Fin 3) (u : Circle) :
    M.cuff r u ∉ (M.pantsChart i).source := by
  intro hi
  have hx : M.cuff r u ∈ (M.pantsChart 0).source ∪ (M.pantsChart 1).source := by
    fin_cases i <;> first | exact .inl hi | exact .inr hi
  rw [M.pants_complement] at hx
  exact hx (mem_iUnion_of_mem r (mem_range_self u))

private theorem cuffParam_zero (M : GenusTwoMarking) (i : Fin 2) (b : Bool) (u : Circle) :
    cuffParam M i b (u, 0) = M.cuff i.castSucc u := by
  cases b <;> simp [cuffParam, signedTime, M.cuffCollar_zero]

private theorem cuffParam_flip (M : GenusTwoMarking) (i : Fin 2) (b : Bool) (u : Circle) (t : ℝ) :
    cuffParam M i (!b) (u, t) = cuffParam M i b (u, -t) := by
  cases b <;> simp [cuffParam, signedTime]

private theorem cuff_ne_external (M : GenusTwoMarking) (i : Fin 2) (x : Circle × ℝ) :
    M.cuffCollar i.castSucc x ∉ range (M.cuff 2) := by
  rintro ⟨u, hu⟩
  have hi := (M.cuffCollar i.castSucc).map_source (M.cuffCollar_source i.castSucc ▸ mem_univ x)
  have he := (M.cuffCollar 2).map_source (M.cuffCollar_source 2 ▸ mem_univ (u, 0))
  rw [M.cuffCollar_zero, hu] at he
  exact disjoint_left.mp (M.disjoint_cuffCollars (by fin_cases i <;> decide : i.castSucc ≠ 2)) hi he

/-- All transverse parameters of a self collar lie on its own punctured torus.
Away from zero transverse height the collar is in the open marked pants. -/
theorem selfCollar_mem_pants (M : GenusTwoMarking) (i : Fin 2) (u : Circle) (t : ℝ) (ht : t ≠ 0) :
    M.cuffCollar i.castSucc (u, t) ∈ (M.pantsChart i).source := by
  let C := M.cuffCollar i.castSucc
  have hopen := C.isOpenEmbedding (M.cuffCollar_source i.castSucc)
  have conn : IsPreconnected (range C) := isPreconnected_range hopen.continuous
  have hcov : range C ⊆ (M.torusRegion 0 : Set M.carrier) ∪ M.torusRegion 1 := by
    rw [← M.external_complement]
    rintro _ ⟨x, rfl⟩
    exact cuff_ne_external M i x
  have hhit : (range C ∩ M.torusRegion i).Nonempty :=
    ⟨C (u, 0), mem_range_self _, M.torusRegion_eq i ▸ Or.inr ⟨u, (M.cuffCollar_zero i.castSucc u).symm⟩⟩
  have hown : range C ⊆ M.torusRegion i := by
    fin_cases i
    · exact conn.subset_left_of_subset_union (M.torusRegion 0).isOpen (M.torusRegion 1).isOpen M.disjoint_torusRegions hcov hhit
    · exact conn.subset_right_of_subset_union (M.torusRegion 0).isOpen (M.torusRegion 1).isOpen M.disjoint_torusRegions hcov hhit
  have hm := hown (mem_range_self (u, t))
  rw [M.torusRegion_eq] at hm
  rcases hm with hm | ⟨v, hv⟩
  · exact hm
  · have he : C (v, 0) = C (u, t) := (M.cuffCollar_zero i.castSucc v).trans hv
    exact (ht (congrArg Prod.snd (hopen.injective he)).symm).elim

private theorem half_in_pants (M : GenusTwoMarking) (i : Fin 2) (b : Bool) :
    halfCuff M i b ⊆ (M.pantsChart i).source := by
  rintro _ ⟨q, hq, rfl⟩
  apply selfCollar_mem_pants
  cases b <;> simpa [signedTime] using hq.2.1.ne'

private theorem half_boundary (M : GenusTwoMarking) (i : Fin 2) (b : Bool) {z : ℂ}
    (hz : z ∈ PantsShear.pants) (hneq : ‖z - center b‖ ≠ 1 / 4)
    (hx : (M.pantsChart i).symm z ∈ closedHalf M i b) : (M.pantsChart i).symm z ∈ halfCuff M i b := by
  obtain ⟨⟨u, t⟩, ⟨_, ht, ht'⟩, he⟩ := hx
  have htgt : z ∈ (M.pantsChart i).target := M.pants_target i ▸ hz
  have hn : t ≠ 0 := by
    rintro rfl
    rw [cuffParam_zero] at he
    exact cuff_not_in_pants M i _ u (he.symm ▸ (M.pantsChart i).map_target htgt)
  have hn' : t ≠ 1 := by
    rintro rfl
    obtain ⟨a, ha⟩ := cuff_level_onto M i b u
    have hm : PantsShear.legLoop (leg b) a ∈ (M.pantsChart i).target :=
      M.pants_target i ▸ PantsShear.legLoop_mem _ _
    have hz' := (M.pantsChart i).symm.injOn hm htgt (ha.trans he)
    exact hneq (hz' ▸ level_radius b a)
  exact ⟨(u,t), ⟨trivial, lt_of_le_of_ne ht hn.symm, lt_of_le_of_ne ht' hn'⟩, he⟩

private theorem half_alternatives (M : GenusTwoMarking) (i : Fin 2) (b : Bool) (R : Set ℂ)
    (hconn : IsPreconnected R) (hP : R ⊆ PantsShear.pants) (hn : ∀ z ∈ R, ‖z - center b‖ ≠ 1 / 4) :
    (M.pantsChart i).symm '' R ⊆ halfCuff M i b ∨ (M.pantsChart i).symm '' R ⊆ (closedHalf M i b)ᶜ := by
  have hc := hconn.image _ ((M.pantsChart i).continuousOn_symm.mono (M.pants_target i ▸ hP))
  apply hc.subset_or_subset (half_open M i b) (closedHalf_closed M i b).isOpen_compl
    (disjoint_compl_right.mono_left (half_subset M i b))
  rintro _ ⟨z, hz, rfl⟩
  by_cases hm : (M.pantsChart i).symm z ∈ closedHalf M i b
  · exact .inl (half_boundary M i b (hP hz) (hn z hz) hm)
  · exact .inr hm

private theorem opposite_level_outside (b : Bool) :
    1 / 4 < ‖PantsShear.legLoop (leg (!b)) 0 - center b‖ := by
  rw [level_polar, Circle.expLoop.source]
  cases b <;> norm_num [center, Complex.norm_def, Complex.normSq_apply]

private theorem half_outside (M : GenusTwoMarking) (i : Fin 2) (b : Bool) :
    (M.pantsChart i).symm '' {z : ℂ | z ∈ PantsShear.pants ∧ 1 / 4 < ‖z - center b‖} ⊆
      (closedHalf M i b)ᶜ := by
  rcases half_alternatives M i b _ (pants_outside _).isConnected.isPreconnected
      (fun z hz ↦ hz.1) (fun z hz ↦ hz.2.ne') with h | h
  · have hm := h ⟨_, ⟨PantsShear.legLoop_mem (leg (!b)) 0, opposite_level_outside b⟩, rfl⟩
    rw [level_mark, cuffParam_flip] at hm
    obtain ⟨v, hv, he⟩ := hm
    have hh : v.2 = -1 := congrArg Prod.snd ((cuffParam_open M i b).injective he)
    linarith [hv.2.1]
  · exact h

private theorem half_native_inside (M : GenusTwoMarking) (i : Fin 2) (b : Bool) {x : M.carrier}
    (hx : x ∈ halfCuff M i b) : (M.pantsChart i) x ∈ PantsShear.pants ∧
      ‖(M.pantsChart i) x - center b‖ < 1 / 4 := by
  let P := M.pantsChart i
  have hp : x ∈ P.source := half_in_pants M i b hx
  have hpt : P x ∈ PantsShear.pants := M.pants_target i ▸ P.map_source hp
  refine ⟨hpt, lt_of_not_ge ?_⟩
  intro h
  rcases h.lt_or_eq with hi | hi
  · exact half_outside M i b ⟨P x, ⟨hpt, hi⟩, P.left_inv hp⟩ (half_subset M i b hx)
  · obtain ⟨t, ht⟩ := native_level_onto b hi.symm
    obtain ⟨q, hq, he⟩ := hx
    have hm : cuffParam M i b (Circle.expLoop (loopTime b t), 1) = cuffParam M i b q :=
      (level_mark M i b t).symm.trans ((congrArg P.symm ht).trans ((P.left_inv hp).trans he.symm))
    exact hq.2.2.ne (congrArg Prod.snd ((cuffParam_open M i b).injective hm)).symm

private theorem native_inside_eq_half (M : GenusTwoMarking) (i : Fin 2) (b : Bool) :
    (M.pantsChart i).symm '' {z : ℂ | z ∈ PantsShear.pants ∧ ‖z - center b‖ < 1 / 4} = halfCuff M i b := by
  let P := M.pantsChart i
  have hback : halfCuff M i b ⊆ P.symm '' {z : ℂ | z ∈ PantsShear.pants ∧ ‖z - center b‖ < 1 / 4} :=
    fun x hx ↦ ⟨P x, half_native_inside M i b hx, P.left_inv (half_in_pants M i b hx)⟩
  refine subset_antisymm ?_ hback
  rcases half_alternatives M i b _ (pants_inside _).isConnected.isPreconnected
      (fun z hz ↦ hz.1) (fun z hz ↦ hz.2.ne) with h | h
  · exact h
  · have hx : cuffParam M i b (1, 1 / 2) ∈ halfCuff M i b := ⟨_, ⟨trivial, by norm_num, by norm_num⟩, rfl⟩
    exact (h (hback hx) (half_subset M i b hx)).elim

/-- All native points in the small punctured disk about zero, for either
marked pants, form exactly the negative open half of its actual self collar. -/
theorem pants_zero_end_eq_self_half (M : GenusTwoMarking) (i : Fin 2) :
    (M.pantsChart i).symm '' {z : ℂ | z ∈ PantsShear.pants ∧ ‖z‖ < 1 / 4} =
      M.cuffCollar i.castSucc '' (univ ×ˢ Ioo (-1) 0) := by
  have hh := native_inside_eq_half M i false
  simp only [center, Bool.false_eq_true, ite_false, sub_zero] at hh
  rw [hh]
  ext x
  constructor
  · rintro ⟨⟨u,t⟩, ⟨_, h₀, h₁⟩, rfl⟩
    exact ⟨(u,-t), ⟨trivial, by change -1 < -t; linarith, by change -t < 0; linarith⟩, rfl⟩
  · rintro ⟨⟨u,t⟩, ⟨_, h₀, h₁⟩, rfl⟩
    refine ⟨(u,-t), ⟨trivial, by change 0 < -t; linarith, by change -t < 1; linarith⟩, ?_⟩
    simp [cuffParam, signedTime]

/-- All native points in the small punctured disk about one, for either
marked pants, form exactly the positive open half of its actual self collar. -/
theorem pants_one_end_eq_self_half (M : GenusTwoMarking) (i : Fin 2) :
    (M.pantsChart i).symm '' {z : ℂ | z ∈ PantsShear.pants ∧ ‖z - 1‖ < 1 / 4} =
      M.cuffCollar i.castSucc '' (univ ×ˢ Ioo 0 1) := by
  change _ = halfCuff M i true
  exact native_inside_eq_half M i true

end ExoticS4.KnotBar.GenusTwoMarking
