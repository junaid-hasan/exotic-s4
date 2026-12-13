import ExoticS4.Paper.Manifold.GenusTwoSmooth
import ExoticS4.Paper.Manifold.ProductBarThetaCollars
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-! # Planar end charts at the signed theta collar levels (X l.1619–1629)

The three standard planar end coordinates have the same radius at the
prescribed leg. A signed change of cylinder coordinates therefore gives the
pointwise formula, including at the end at infinity.
-/

open Set
open scoped Manifold ContDiff unitInterval
namespace ExoticS4.KnotBar.ProductBar.ThetaBand

open StandardMarking
open private cuffDisk_smooth cuffDiskInv_smooth from ExoticS4.Paper.Manifold.GenusTwoSmooth

private noncomputable def polar : PartialDiffeomorph cuffModel 𝓘(ℝ, ℂ) (Circle × ℝ) ℂ ∞ where
  toPartialEquiv := positiveCuffDisk.toPartialEquiv
  open_source := positiveCuffDisk.open_source
  open_target := positiveCuffDisk.open_target
  contMDiffOn_toFun := cuffDisk_smooth
  contMDiffOn_invFun := cuffDiskInv_smooth

private noncomputable def signedCylinder (rev : Bool) (s : ℝ) (hs : s ≠ 0) :
    (Circle × ℝ) ≃ₘ⟮cuffModel, cuffModel⟯ (Circle × ℝ) where
  toFun p := (if rev then p.1⁻¹ else p.1, s * p.2)
  invFun p := (if rev then p.1⁻¹ else p.1, p.2 / s)
  left_inv p := by cases rev <;> simp [hs]
  right_inv p := by cases rev <;> simp [hs, mul_comm s]
  contMDiff_toFun := by
    cases rev
    · exact contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd)
    · exact contMDiff_fst.inv.prodMk (contMDiff_const.mul contMDiff_snd)
  contMDiff_invFun := by
    cases rev
    · exact contMDiff_fst.prodMk (contMDiff_snd.div_const _)
    · exact contMDiff_fst.inv.prodMk (contMDiff_snd.div_const _)

private noncomputable def diskParam (r : Fin 3) :
    PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) planarPants ℂ ∞ :=
  ((PartialDiffeomorph.subtypeVal _ ∞ (planarPantsEnd r) ⟨
    (planarPantsEndDiffeomorph r).symm ⟨(1/4 : ℂ), by
      change 0 < ‖(1/4 : ℂ)‖ ∧ ‖(1/4 : ℂ)‖ < 1/3
      norm_num⟩⟩).symm.trans (planarPantsEndDiffeomorph r).toPartialDiffeomorph).trans
    (PartialDiffeomorph.subtypeVal _ ∞ endDiskOpens ⟨(1/4 : ℂ), by
      change 0 < ‖(1/4 : ℂ)‖ ∧ ‖(1/4 : ℂ)‖ < 1/3
      norm_num⟩)

private theorem diskParam_leg (r : Fin 3) (t : I) :
    pantsLegPoint r t ∈ (diskParam r).source ∧
      diskParam r (pantsLegPoint r t) = cuffDisk (Circle.expLoop t, 1) := by
  have he := endCoord_legLoop r t
  have hrad : cuffDisk (Circle.expLoop t, 1) = (1 / 4 : ℂ) * Circle.expLoop t := by
    norm_num [cuffDisk, cuffRadius]
  have h : pantsLegPoint r t ∈ planarPantsEnd r := by
    change endCoord r (PantsShear.legLoop r t) ∈ endDisk
    rw [he, ← hrad]
    exact cuffDisk_mem_endDisk _ zero_lt_one
  have hv := PartialDiffeomorph.subtypeVal_symm_apply («I» := 𝓘(ℝ, ℂ)) (n := ∞) (planarPantsEnd r) ⟨⟨_, h⟩⟩ h
  constructor
  · simp [diskParam, Diffeomorph.toPartialDiffeomorph, h]
  · exact (congrArg (fun x : planarPantsEnd r => ((planarPantsEndDiffeomorph r x).val)) hv).trans
      (he.trans hrad.symm)

/-- The smooth inverse end chart, restricted to physical heights below twice
the marked depth. The normalization retains the chosen level pointwise on
each of the three planar legs (X l.1619–1624). -/
noncomputable def thetaLegParam (r : Fin 3) (rev : Bool) (s : ℝ) (hs : s ≠ 0)
    (c : PartialDiffeomorph cuffModel (𝓡 2) (Circle × ℝ) RoundedBoundary ∞) :
    PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) planarPants RoundedBoundary ∞ :=
  (((diskParam r).trans (polar.symm.trans
    ((signedCylinder rev s hs).toPartialDiffeomorph))).trans
    (c.restrOpen {p | |p.2| < 2 * |s|} (isOpen_lt continuous_snd.abs continuous_const)))

/-- Evaluation includes membership in the source, so equality cannot use an
off-domain value of a partial chart (X l.1621–1624). -/
theorem thetaLegParam_leg (r : Fin 3) (rev : Bool) {s : ℝ} (hs : s ≠ 0)
    (c : PartialDiffeomorph cuffModel (𝓡 2) (Circle × ℝ) RoundedBoundary ∞)
    (hc : ∀ z : Circle, (z, s) ∈ c.source) (t : I) :
    pantsLegPoint r t ∈ (thetaLegParam r rev s hs c).source ∧
      thetaLegParam r rev s hs c (pantsLegPoint r t) =
        c ((if rev then Circle.expLoop.symm t else Circle.expLoop t), s) := by
  obtain ⟨hm, he⟩ := diskParam_leg r t
  have hp : cuffDisk (Circle.expLoop t, 1) ∈ polar.target := cuffDisk_mem_endDisk _ zero_lt_one
  have hi : polar.symm (cuffDisk (Circle.expLoop t, 1)) = (Circle.expLoop t, 1) :=
    cuffDiskInv_cuffDisk _ zero_lt_one
  have hlt : |s| < 2 * |s| := by linarith [abs_pos.mpr hs]
  let z := pantsLegPoint r t
  let q := signedCylinder rev s hs (polar.symm (diskParam r z))
  have hq : q = ((if rev then Circle.expLoop.symm t else Circle.expLoop t), s) := by
    dsimp only [q, z]
    rw [he, hi, expLoop_reverse]
    exact Prod.ext rfl (mul_one s)
  have hmem : q ∈ c.source := hq ▸ hc _
  have htarget : diskParam r z ∈ polar.target := he.symm ▸ hp
  have hheight : |q.2| < 2 * |s| := by rw [hq]; exact hlt
  exact ⟨⟨⟨hm, htarget, trivial⟩, hmem, hheight⟩, congrArg c hq⟩

/-- Every point of the planar chart is on the specified open side of the
physical cuff, inside the protected width (X l.1621–1624). -/
theorem thetaLegParam_target (r : Fin 3) (rev : Bool) {s : ℝ} (hs : s ≠ 0)
    (c : Collar) {x : RoundedBoundary} (hx : x ∈ (thetaLegParam r rev s hs c).target) :
    ∃ q ∈ c.source, c q = x ∧ 0 < s * q.2 ∧ |q.2| < 2 * |s| := by
  let e := thetaLegParam r rev s hs c
  obtain ⟨z, hz, rfl⟩ := e.toOpenPartialHomeomorph.image_source_eq_target.symm ▸ hx
  let u := polar.symm (diskParam r z)
  let q := signedCylinder rev s hs u
  have h : 0 < u.2 := polar.map_target hz.1.2.1
  refine ⟨q, hz.2.1, rfl, ?_, hz.2.2⟩
  change 0 < s * (s * u.2)
  rw [← mul_assoc]
  exact mul_pos (mul_self_pos.mpr hs) h

private theorem diskParam_target (r : Fin 3) : (diskParam r).target = endDisk := by
  ext w
  have ne : Nonempty endDiskOpens := ⟨(1/4 : ℂ), by
    change 0 < ‖(1/4 : ℂ)‖ ∧ ‖(1/4 : ℂ)‖ < 1/3
    norm_num⟩
  have ht : (PartialDiffeomorph.subtypeVal 𝓘(ℝ, ℂ) ∞ endDiskOpens ne).target = endDisk :=
    PartialDiffeomorph.subtypeVal_target _ _
  unfold diskParam
  constructor
  · intro h
    exact ht ▸ h.1
  · intro hw
    refine ⟨?_, trivial, ?_⟩
    · exact ht.symm ▸ hw
    · let z := (planarPantsEndDiffeomorph r).symm ⟨w, hw⟩
      change z ∈ (PartialDiffeomorph.subtypeVal 𝓘(ℝ, ℂ) ∞ (planarPantsEnd r) ⟨z⟩).source
      rw [PartialDiffeomorph.subtypeVal_source]
      exact mem_univ _

/-- The entire punctured half collar is covered, with the sharp open cutoff
at twice the marked depth. This includes arbitrarily short normal rays to
every point of the actual cuff (X l.1619–1624). -/
theorem thetaLegParam_mem_target_iff (r : Fin 3) (rev : Bool) {s : ℝ} (hs : s ≠ 0)
    (c : Collar) (x : RoundedBoundary) :
    x ∈ (thetaLegParam r rev s hs c).target ↔
      ∃ q ∈ c.source, c q = x ∧ 0 < s * q.2 ∧ |q.2| < 2 * |s| := by
  refine ⟨thetaLegParam_target r rev hs c, ?_⟩
  rintro ⟨q, hq, rfl, hsign, habs⟩
  let u := (signedCylinder rev s hs).symm q
  have hu : 0 < u.2 := by
    change 0 < q.2 / s
    rw [div_pos_iff]
    rcases mul_pos_iff.mp hsign with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  let w := polar u
  have hw : w ∈ polar.target := polar.map_source hu
  have hw' : w ∈ (diskParam r).target := diskParam_target r ▸ hw
  let z := (diskParam r).symm w
  have hz : diskParam r z = w := (diskParam r).right_inv hw'
  have hp : polar.symm w = u := polar.left_inv hu
  have he : signedCylinder rev s hs (polar.symm (diskParam r z)) = q := by
    rw [hz, hp]
    exact (signedCylinder rev s hs).apply_symm_apply q
  let e := thetaLegParam r rev s hs c
  change c q ∈ e.toOpenPartialHomeomorph.target
  rw [← e.toOpenPartialHomeomorph.image_source_eq_target]
  have hzw : diskParam r z ∈ polar.target := hz.symm ▸ hw
  let v := signedCylinder rev s hs (polar.symm (diskParam r z))
  have hvq : v = q := he
  have hv : v ∈ c.source := hvq.symm ▸ hq
  have hvh : |v.2| < 2 * |s| := hvq.symm ▸ habs
  refine ⟨z, ⟨⟨(diskParam r).map_target hw', hzw, trivial⟩, hv, hvh⟩, ?_⟩
  exact congrArg c he

/-- Joining the two opposite end charts and the central circle fills an
open tubular neighborhood. This geometric equality is independent of both
angular orientations (X l.1619–1624). -/
theorem thetaLegParam_filled_open (r : Fin 3) (a b : Bool) {s : ℝ} (hs : 0 < s)
    (c : Collar) (hc : c.source = univ) :
    IsOpen ((thetaLegParam r a s hs.ne' c).target ∪
      (thetaLegParam r b (-s) (neg_ne_zero.mpr hs.ne') c).target ∪
      range (fun z : Circle => c (z, 0))) := by
  let V : Set (Circle × ℝ) := {q | |q.2| < 2*s}
  have hV : IsOpen V := isOpen_lt continuous_snd.abs continuous_const
  convert c.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV (hc ▸ subset_univ _) using 1
  ext x
  simp only [mem_union, thetaLegParam_mem_target_iff]
  constructor
  · rintro ((⟨q, _, rfl, _, h⟩ | ⟨q, _, rfl, _, h⟩) | ⟨z, rfl⟩)
    · exact ⟨q, by simpa [V, abs_of_pos hs] using h, rfl⟩
    · exact ⟨q, by simpa [V, abs_of_pos hs] using h, rfl⟩
    · exact ⟨(z,0), by change |(0:ℝ)| < 2*s; rw [abs_zero]; positivity, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    rcases lt_trichotomy q.2 0 with h | h | h
    · exact Or.inl (Or.inr ⟨q, hc ▸ mem_univ _, rfl, mul_pos_of_neg_of_neg (neg_lt_zero.mpr hs) h,
        by simpa [V, abs_of_pos hs] using hq⟩)
    · exact Or.inr ⟨q.1, congrArg c (Prod.ext rfl h.symm)⟩
    · exact Or.inl (Or.inl ⟨q, hc ▸ mem_univ _, rfl, mul_pos hs h,
        by simpa [V, abs_of_pos hs] using hq⟩)

/-- Height on the positive or negative side of a cuff (X l.1621–1624). -/
def signedDepth (side : Bool) (a : ℝ) := if side then a else -a

private theorem signedDepth_ne (side : Bool) {a : ℝ} (ha : 0 < a) : signedDepth side a ≠ 0 := by
  cases side <;> simp [signedDepth, ha.ne']

/-- Six smooth parametrized neighborhoods in the actual cut surface, with
the four self levels at ±δ/2 and the outer levels at ±1 (X l.1621–1624). -/
def HasSixThetaEnds (d : C(Circle, RoundedBoundary)) (δ : Bool → ℝ)
    (c : Collar) (rev : Bool → Fin 3 → Bool) : Prop :=
  let collars : Fin 3 → Collar := ![selfCuffCollar true, selfCuffCollar false, c]
  let depths : Fin 3 → ℝ := ![δ true / 2, δ false / 2, 1]
  let curves : Fin 3 → C(Circle, RoundedBoundary) := ![selfCuff true, selfCuff false, d]
  ∃ chart : Bool → Fin 3 → PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) planarPants RoundedBoundary ∞,
    (∀ side r t, pantsLegPoint r t ∈ (chart side r).source ∧
      chart side r (pantsLegPoint r t) = collars r
        ((if rev side r then Circle.expLoop.symm t else Circle.expLoop t),
          signedDepth side (depths r))) ∧
    (∀ side r, (chart side r).target ⊆ (⋃ j, range (curves j))ᶜ) ∧
    IsCompact ((⋃ r, (chart true r).target ∪ (chart false r).target ∪
      range (curves r))ᶜ : Set RoundedBoundary) ∧
    Pairwise fun i j : Bool × Fin 3 => Disjoint (chart i.1 i.2).target (chart j.1 j.2).target

/-- Put two planar ends on the opposite sides of each of the two self circles
and the rounded outer circle. The self levels are exactly ±δ/2; the outer
levels are ±1 in the supplied tubular chart. The index `side` denotes a
normal sign on the individual cuff (X l.1621–1624). -/
theorem six_theta_end_charts {d : C(Circle, RoundedBoundary)} {δ : Bool → ℝ}
    (hδ : ∀ b, 0 < δ b) (c : Collar) (hc : c.source = univ)
    (hc0 : ∀ z : Circle, c (z, 0) = d z)
    (hcDisj : ∀ b, Disjoint c.target (closedSelfCollar b (δ b))) (rev : Bool → Fin 3 → Bool) :
    HasSixThetaEnds d δ c rev := by
  unfold HasSixThetaEnds
  intro collars depths curves
  have pos (r) : 0 < depths r := by
    fin_cases r
    · exact half_pos (hδ true)
    · exact half_pos (hδ false)
    · exact zero_lt_one
  have src (r) : (collars r).source = univ := by fin_cases r <;> simp [collars, hc]
  have center (r) (z : Circle) : collars r (z, 0) = curves r z := by
    fin_cases r <;> simp [collars, curves, selfCuffCollar_zero, hc0]
  let chart side r := thetaLegParam r (rev side r) (signedDepth side (depths r))
    (signedDepth_ne side (pos r)) (collars r)
  let zone : Fin 3 → Set RoundedBoundary := ![closedSelfCollar true (δ true),
    closedSelfCollar false (δ false), c.target]
  have inZone (r) (z : Circle × ℝ) (h : |z.2| ≤ 2 * depths r) : collars r z ∈ zone r := by
    fin_cases r
    · exact ⟨z, ⟨trivial, abs_le.mp (by simpa [depths, mul_div_cancel₀, mul_div_assoc', two_ne_zero] using h)⟩, rfl⟩
    · exact ⟨z, ⟨trivial, abs_le.mp (by simpa [depths, mul_div_cancel₀, mul_div_assoc', two_ne_zero] using h)⟩, rfl⟩
    · exact c.map_source (hc ▸ mem_univ z)
  have subsetStrip (b) : closedSelfCollar b (δ b) ⊆ (selfStrip b : Set RoundedBoundary) := by
    rintro x ⟨z, _, rfl⟩
    rw [← selfCuffCollar_target]
    exact (selfCuffCollar b).map_source (by simp)
  have disj : Pairwise fun i j => Disjoint (zone i) (zone j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact (h rfl).elim
      | exact (hcDisj _).symm
      | exact hcDisj _
      | exact selfStrips_disjoint.mono (subsetStrip _) (subsetStrip _)
      | exact selfStrips_disjoint.symm.mono (subsetStrip _) (subsetStrip _)
  have info (side r x) (hx : x ∈ (chart side r).target) :
      ∃ z ∈ (collars r).source, collars r z = x ∧
        0 < signedDepth side (depths r) * z.2 ∧ x ∈ zone r := by
    obtain ⟨z, hz, rfl, hsign, hlt⟩ := thetaLegParam_target _ _ _ _ hx
    refine ⟨z, hz, rfl, hsign, inZone r z ?_⟩
    cases side <;> simpa [signedDepth, abs_of_pos (pos r)] using hlt.le
  have hasCompactCore : IsCompact ((⋃ r, (chart true r).target ∪ (chart false r).target ∪
      range (curves r))ᶜ : Set RoundedBoundary) := by
    let := roundedGenusTwoMarking.compact
    apply IsClosed.isCompact
    apply IsOpen.isClosed_compl
    apply isOpen_iUnion
    intro r
    have centerRange : range (fun z : Circle => collars r (z, 0)) = range (curves r) :=
      congrArg range (funext (center r))
    simpa only [chart, signedDepth, Bool.false_eq_true, ite_false, ite_true, centerRange] using
      thetaLegParam_filled_open r (rev true r) (rev false r) (pos r) (collars r) (src r)
  refine ⟨chart, fun side r => thetaLegParam_leg r _ _ _ (fun z => src r ▸ mem_univ _), ?_, hasCompactCore, ?_⟩
  · intro side r x hx hm
    obtain ⟨j, z, hz⟩ := mem_iUnion.mp hm
    obtain ⟨q, hq, he, hs, hzone⟩ := info side r x hx
    have hz' : collars j (z, 0) = x := (center j z).trans hz
    have hzZone : x ∈ zone j := hz' ▸ inZone j (z, 0) (by simpa using (mul_pos two_pos (pos j)).le)
    by_cases hij : r = j
    · subst j
      have eq := (collars r).toOpenPartialHomeomorph.injOn hq (src r ▸ mem_univ _) (he.trans hz'.symm)
      simp [congrArg Prod.snd eq] at hs
    · exact disjoint_left.mp (disj hij) hzone hzZone
  · rintro ⟨a,i⟩ ⟨b,j⟩ hab
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨z, hz, hzx, hsign, hzone⟩ := info a i x hx
    obtain ⟨w, hw, hwx, ht, hwzone⟩ := info b j x hy
    by_cases hij : i = j
    · subst j
      have he := (collars i).toOpenPartialHomeomorph.injOn hz hw (hzx.trans hwx.symm)
      subst w
      cases a <;> cases b <;> first
        | exact hab rfl
        | simp only [signedDepth, Bool.false_eq_true, ite_false, ite_true, neg_mul] at hsign ht
          linarith
    · exact disjoint_left.mp (disj hij) hzone hwzone

/-- All six end charts at once on the three fixed cuffs. The same outer
annulus works for every angular convention (X l.1619–1624). -/
theorem exists_six_theta_ends :
    ∃ (δ : Bool → ℝ) (d : C(Circle, RoundedBoundary)) (c : Collar),
      Nonempty (outerCuff.Homotopy d) ∧ (∀ b, 0 < δ b) ∧ (∀ z : Circle, c (z, 0) = d z) ∧
        ∀ rev, HasSixThetaEnds d δ c rev := by
  obtain ⟨hp, hs, h0, hd⟩ := outerCollar_spec
  exact ⟨thetaWidth, smoothThetaCuff, outerCollar, exists_marked_smooth_outerCuff.choose_spec.1,
    hp, h0, six_theta_end_charts hp outerCollar hs h0 hd⟩

end ExoticS4.KnotBar.ProductBar.ThetaBand
