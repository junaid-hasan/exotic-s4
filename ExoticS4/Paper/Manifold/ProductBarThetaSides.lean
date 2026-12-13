module

public import ExoticS4.Paper.Manifold.ProductBarThetaSeparation
import ExoticS4.Paper.Manifold.ProductBarThetaDegree
import all ExoticS4.Paper.Manifold.ProductBarThetaSeparation

/-! # Each component of the cut meets all three cuffs of bar 45

If both sides of one self cuff belonged to the same component, the sign of
the outer normal coordinate would extend across it. Damping that sign at
the other self cuff would contradict the winding of the outer circle
(X l.1619–1624).
-/

public noncomputable section

open Set Topology Filter

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

open private extendHeight extendHeight_apply extendHeight_continuousAt
  from ExoticS4.Paper.Manifold.ProductBarThetaSeparation

private theorem collar_mem (e : Fin 3) (q : Circle × ℝ) :
    thetaCollar e q ∈ (thetaCollar e).target :=
  (thetaCollar e).map_source (thetaCollar_source _ ▸ mem_univ _)

private theorem collar_off (e : Fin 3) (u : Circle) {t : ℝ} (ht : t ≠ 0) :
    thetaCollar e (u, t) ∈ thetaCut := by
  intro h
  obtain ⟨j, z, hz⟩ := mem_iUnion.mp h
  rw [← thetaCollar_zero] at hz
  by_cases he : e = j
  · subst j
    have h := (thetaCollar e).injOn (thetaCollar_source _ ▸ mem_univ _)
      (thetaCollar_source _ ▸ mem_univ _) hz
    exact ht (congrArg Prod.snd h.symm)
  · exact disjoint_left.mp (thetaCollar_disjoint he) (collar_mem e _)
      (hz ▸ collar_mem j (z, 0))

private theorem component_open (i : Fin 2) : IsOpen (thetaComponent i) := by
  have h : IsOpen thetaCut := (isClosed_iUnion_of_finite
    fun e => (isCompact_range (thetaCuff e).continuous).isClosed).isOpen_compl
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) RoundedBoundary
  exact h.connectedComponentIn

private theorem half_mem {e : Fin 3} {i : Fin 2} {J : Set ℝ} {v : ℝ}
    (hj : IsPreconnected J) (hv : v ∈ J) (hn : ∀ t ∈ J, t ≠ 0)
    (h : thetaCollar e (1, v) ∈ thetaComponent i) (u : Circle) {t : ℝ} (ht : t ∈ J) :
    thetaCollar e (u, t) ∈ thetaComponent i := by
  let c := thetaCollar e
  have cc := (c.isOpenEmbedding (thetaCollar_source e)).continuous
  have conn := ((isPreconnected_univ (α := Circle)).prod hj).image c cc.continuousOn
  have sub : c '' (univ ×ˢ J) ⊆ thetaCut := by
    rintro _ ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
    exact collar_off e z (hn _ hs)
  have hm : c (1, v) ∈ c '' (univ ×ˢ J) := ⟨(1, v), ⟨trivial, hv⟩, rfl⟩
  unfold thetaComponent at h ⊢
  rw [connectedComponentIn_eq h]
  exact conn.subset_connectedComponentIn hm sub ⟨(u, t), ⟨trivial, ht⟩, rfl⟩

private theorem positive_mem {e : Fin 3} {i : Fin 2}
    (h : thetaCollar e (1, 1) ∈ thetaComponent i) (u : Circle) {t : ℝ} (ht : 0 < t) :
    thetaCollar e (u, t) ∈ thetaComponent i :=
  half_mem isPreconnected_Ioi zero_lt_one (fun _ hs => hs.ne') h u ht

private theorem negative_mem {e : Fin 3} {i : Fin 2}
    (h : thetaCollar e (1, -1) ∈ thetaComponent i) (u : Circle) {t : ℝ} (ht : t < 0) :
    thetaCollar e (u, t) ∈ thetaComponent i :=
  half_mem isPreconnected_Iio neg_one_lt_zero (fun _ hs => hs.ne) h u ht

private theorem outer_pos : thetaCollar 2 (1, 1) ∈ thetaComponent 0 :=
  mem_connectedComponentIn (collar_off 2 1 one_ne_zero)

private theorem outer_neg : thetaCollar 2 (1, -1) ∈ thetaComponent 1 :=
  mem_connectedComponentIn (collar_off 2 1 (neg_ne_zero.mpr one_ne_zero))

private def magnitude (e : Fin 3) : C(RoundedBoundary, ℝ) :=
  ⟨extendHeight (thetaCollar e) (fun t => min 1 |t|) 1, by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply extendHeight_continuousAt _ (thetaCollar_source _)
    · intro t ht
      exact min_eq_left (le_of_not_gt fun h => ht (abs_lt.mp h))
    · exact fun _ => (show Continuous (fun s : ℝ => min 1 |s|) by fun_prop).continuousAt⟩

private theorem magnitude_on (e : Fin 3) (u : Circle) (t : ℝ) :
    magnitude e (thetaCollar e (u, t)) = min 1 |t| :=
  extendHeight_apply (thetaCollar e) (thetaCollar_source e) (fun s => min 1 |s|) 1 u t

private theorem magnitude_off {e : Fin 3} {x} (hx : x ∉ (thetaCollar e).target) :
    magnitude e x = 1 := by
  classical
  change extendHeight (thetaCollar e) (fun s => min 1 |s|) 1 x = 1
  rw [extendHeight, piecewise_eq_of_notMem _ _ _ hx]

private theorem magnitude_zero {e : Fin 3} {x} :
    magnitude e x = 0 ↔ x ∈ range (thetaCuff e) := by
  constructor
  · intro h
    by_cases hx : x ∈ (thetaCollar e).target
    · obtain ⟨⟨u, t⟩, _, rfl⟩ := (thetaCollar e).image_source_eq_target.symm ▸ hx
      rw [magnitude_on] at h
      have ht : t = 0 := by
        by_contra hn
        exact (lt_min zero_lt_one (abs_pos.mpr hn)).ne' h
      subst t
      exact ⟨u, (thetaCollar_zero _ _).symm⟩
    · exact (one_ne_zero ((magnitude_off hx).symm.trans h)).elim
  · rintro ⟨u, rfl⟩
    rw [← thetaCollar_zero, magnitude_on, abs_zero, min_eq_right zero_le_one]

private def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

open Classical in
private def cutSign (i : Fin 2) (x : RoundedBoundary) : ℝ :=
  if x ∈ thetaComponent 0 then 1 else if x ∈ thetaComponent 1 then -1 else sign i

private theorem cutSign_on (i : Fin 2) {j : Fin 2} {x} (hx : x ∈ thetaComponent j) :
    cutSign i x = sign j := by
  fin_cases j
  · change x ∈ thetaComponent 0 at hx
    simp [cutSign, hx, sign]
  · change x ∈ thetaComponent 1 at hx
    simp [cutSign, hx, sign, disjoint_left.mp thetaComponent_disjoint.symm hx]

private theorem cutSign_abs (i : Fin 2) (x) : |cutSign i x| = 1 := by
  unfold cutSign sign
  split_ifs <;> simp

private theorem on_component (i : Fin 2) (x : RoundedBoundary) (hx : x ∈ thetaCut) :
    ContinuousAt (cutSign i) x := by
  have cont (j : Fin 2) (hj : x ∈ thetaComponent j) : ContinuousAt (cutSign i) x := by
    apply (continuousAt_const (y := sign j)).congr
    filter_upwards [(component_open j).mem_nhds hj] with y hy
    exact (cutSign_on i hy).symm
  rw [← thetaComponent_cover] at hx
  exact hx.elim (cont 0) (cont 1)

private theorem on_both_halves {e : Fin 3} {i : Fin 2}
    (hp : thetaCollar e (1, 1) ∈ thetaComponent i)
    (hm : thetaCollar e (1, -1) ∈ thetaComponent i)
    {x} (hx : x ∈ range (thetaCuff e)) : ContinuousAt (cutSign i) x := by
  obtain ⟨u, rfl⟩ := hx
  rw [← thetaCollar_zero]
  apply (continuousAt_const (y := sign i)).congr
  filter_upwards [(thetaCollar e).open_target.mem_nhds (collar_mem e (u, 0))] with y hy
  obtain ⟨⟨z, t⟩, _, rfl⟩ := (thetaCollar e).image_source_eq_target.symm ▸ hy
  rcases lt_trichotomy t 0 with h | rfl | h
  · exact (cutSign_on i (negative_mem hm z h)).symm
  · rw [thetaCollar_zero]
    have hn (j) : thetaCuff e z ∉ thetaComponent j := by
      intro hj
      exact connectedComponentIn_subset _ _ hj (mem_iUnion_of_mem e (mem_range_self z))
    simp [cutSign, hn]
  · exact (cutSign_on i (positive_mem hp z h)).symm

private theorem cutSign_mul (i : Fin 2) (w : C(RoundedBoundary, ℝ))
    (x) (hx : w x = 0) : ContinuousAt (fun y => cutSign i y * w y) x := by
  unfold ContinuousAt
  simp only [hx, mul_zero]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h : Tendsto (fun y => |w y|) (𝓝 x) (𝓝 0) := by
    simpa only [hx, abs_zero] using (w.continuous.abs.tendsto x)
  simpa only [Real.norm_eq_abs, abs_mul, cutSign_abs, one_mul] using h

private def selfIndex (b : Bool) : Fin 3 := if b then 0 else 1

private theorem selfIndex_cuff (b : Bool) : thetaCuff (selfIndex b) = selfCuff b := by
  cases b <;> rfl

private theorem selfIndex_cover (b : Bool) (e : Fin 3) :
    e = selfIndex b ∨ e = selfIndex (!b) ∨ e = 2 := by
  cases b <;> fin_cases e <;> decide

private theorem self_halves_separate (b : Bool) (i : Fin 2)
    (hp : thetaCollar (selfIndex b) (1, 1) ∈ thetaComponent i)
    (hm : thetaCollar (selfIndex b) (1, -1) ∈ thetaComponent i) : False := by
  let j := selfIndex (!b)
  let w := magnitude 2 * magnitude j
  have zero (x) : w x = 0 ↔ x ∈ range smoothThetaCuff ∪ range (selfCuff (!b)) := by
    simp only [w, ContinuousMap.mul_apply, mul_eq_zero, magnitude_zero, j, selfIndex_cuff]
    rfl
  let g (x) := cutSign i x * w x
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hz : w x = 0
    · exact cutSign_mul i w x hz
    suffices ContinuousAt (cutSign i) x from this.mul w.continuous.continuousAt
    by_cases hx : x ∈ thetaCut
    · exact on_component i x hx
    have h : x ∈ ⋃ e, range (thetaCuff e) := not_not.mp hx
    obtain ⟨e, he⟩ := mem_iUnion.mp h
    rcases selfIndex_cover b e with rfl | rfl | rfl
    · exact on_both_halves hp hm he
    · rw [selfIndex_cuff] at he
      exact (hz ((zero x).mpr (Or.inr he))).elim
    · exact (hz ((zero x).mpr (Or.inl he))).elim
  apply outerCollar_no_extension (!b) ⟨g, cg⟩
  · intro u t ht
    let x := thetaCollar 2 (u, t)
    have hj : x ∉ (thetaCollar j).target :=
      disjoint_left.mp (thetaCollar_disjoint (show 2 ≠ j by cases b <;> decide))
        (collar_mem 2 (u, t))
    change cutSign i x * (magnitude 2 x * magnitude j x) = t
    rw [magnitude_off hj, mul_one, magnitude_on, min_eq_right ht.le]
    rcases lt_trichotomy t 0 with h | rfl | h
    · rw [cutSign_on i (negative_mem outer_neg u h), abs_of_neg h]
      simp [sign]
    · simp
    · rw [cutSign_on i (positive_mem outer_pos u h), abs_of_pos h]
      simp [sign]
  · intro x hx
    have hn : cutSign i x ≠ 0 := abs_pos.mp (by rw [cutSign_abs]; norm_num)
    exact (zero x).mp ((mul_eq_zero.mp hx).resolve_left hn)

/-- The two unit levels lie on different components at *each* cuff, including
the two self cuffs (X l.1619–1624). -/
theorem thetaLevels_separate (e : Fin 3) (i : Fin 2)
    (hp : thetaCollar e (1, 1) ∈ thetaComponent i)
    (hm : thetaCollar e (1, -1) ∈ thetaComponent i) : False := by
  fin_cases e
  · exact self_halves_separate true i hp hm
  · exact self_halves_separate false i hp hm
  · fin_cases i
    · exact disjoint_left.mp thetaComponent_disjoint hm outer_neg
    · exact disjoint_left.mp thetaComponent_disjoint outer_pos hp

open Classical in
/-- Choose the sign of the half-annulus in the specified component of
the cut, before parametrizing either pair of pants (X l.1619–1624). -/
@[expose] def thetaSide (i : Fin 2) (e : Fin 3) : Bool :=
  decide (thetaCollar e (1, 1) ∈ thetaComponent i)

/-- Each component meets exactly the indicated side of each cuff
(X l.1619–1624). -/
theorem thetaSide_iff (i : Fin 2) (e : Fin 3) (s : Bool) :
    thetaCollar e (1, if s then 1 else -1) ∈ thetaComponent i ↔ thetaSide i e = s := by
  cases s
  · simp only [Bool.false_eq_true, ite_false, thetaSide, decide_eq_false_iff_not]
    refine ⟨fun hm hp => thetaLevels_separate e i hp hm, fun hn => ?_⟩
    have hp := collar_off e 1 (t := 1) one_ne_zero
    have hm := collar_off e 1 (t := -1) (neg_ne_zero.mpr one_ne_zero)
    rw [← thetaComponent_cover] at hp hm
    fin_cases i
    · exact hm.resolve_right (thetaLevels_separate e 1 (hp.resolve_left hn))
    · exact hm.resolve_left (thetaLevels_separate e 0 (hp.resolve_right hn))
  · simp [thetaSide]

/-- The full signed half-annulus is in the same component as its unit
level, so each of the two components meets all three cuffs (X l.1619–1624). -/
theorem thetaSide_mem (i : Fin 2) (e : Fin 3) (u : Circle) {t : ℝ} (ht : 0 < t) :
    thetaCollar e (u, if thetaSide i e then t else -t) ∈ thetaComponent i := by
  cases h : thetaSide i e
  · exact negative_mem ((thetaSide_iff i e false).mpr h) u (neg_lt_zero.mpr ht)
  · exact positive_mem ((thetaSide_iff i e true).mpr h) u ht

/-- Distinct component indices have disjoint interiors (X l.1619–1624). -/
theorem thetaComponent_pairwise : Pairwise fun i j =>
    Disjoint (thetaComponent i) (thetaComponent j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact thetaComponent_disjoint
    | exact thetaComponent_disjoint.symm

/-- Each signed level belongs to exactly one of the two components
(X l.1619–1624). -/
theorem thetaSide_unique (e : Fin 3) (s : Bool) :
    ∃! p : Fin 2 × Fin 3, Theta.pants p.1 p.2 = e ∧ thetaSide p.1 p.2 = s := by
  have h : thetaCollar e (1, if s then 1 else -1) ∈ thetaComponent 0 ∪ thetaComponent 1 := by
    rw [thetaComponent_cover]
    exact collar_off e 1 (by split <;> norm_num)
  rw [mem_union, thetaSide_iff, thetaSide_iff] at h
  obtain ⟨i, hi⟩ : ∃ i, thetaSide i e = s :=
    h.elim (fun he => ⟨0, he⟩) (fun he => ⟨1, he⟩)
  refine ⟨(i, e), ⟨rfl, hi⟩, ?_⟩
  rintro ⟨j, r⟩ ⟨he, hj⟩
  change r = e at he
  subst r
  refine Prod.ext ?_ rfl
  change j = i
  by_contra hne
  exact disjoint_left.mp (thetaComponent_pairwise hne) ((thetaSide_iff j e s).mpr hj)
    ((thetaSide_iff i e s).mpr hi)

end ExoticS4.KnotBar.ProductBar.ThetaBand
