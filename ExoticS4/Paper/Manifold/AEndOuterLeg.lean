module

public import ExoticS4.Paper.Manifold.GenusTwoPantsEnds
public import ExoticS4.Paper.Manifold.SeamThreeTaper
public import ExoticS4.Paper.Manifold.StationaryMidpointHomology

/-!
# The exterior leg of the seam-three collar

The positive outer pants leg makes one clockwise turn in the orbit coordinate.
We compare it with a far model section, where both base puncture windings and
the centered fiber winding can be read in the stationary exterior.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

open PantsShear BarPantsCollar

private theorem outerLeg_apply (t : I) :
    PantsShear.legLoop 2 t = 2 * (((Circle.expLoop t)⁻¹ : Circle) : ℂ) := by
  change 0 + (↑(2 : ℝ) : ℂ) * (Circle.expLoop.symm t : ℂ) = _
  rw [zero_add, StandardMarking.expLoop_reverse]
  norm_num

private abbrev farCore (R : ℝ) : C(AEndFarModel R, OSpace) :=
  aEndModelInCore.comp ⟨Subtype.val, continuous_subtypeVal⟩

private theorem farOuter_tableOne : ∃ (R : ℝ) (hR : 4 < R),
    ∀ β : Path oBase (farCore R (aEndFarOuterPoint R hR 1)),
      oLoopClass (basedLoop β ((aEndFarOuterLoop R hR).map (farCore R).continuous)) =
        tableOneImage 9 := by
  obtain ⟨R, hR, F, hbase, hbundle, hsquare⟩ := aEndModel_farExterior
  refine ⟨R, hR, fun β ↦ ?_⟩
  let δ := (aEndFarOuterLoop R hR).map F.continuous
  let J := bundleInclusion.comp stationaryExteriorMap
  have he (q : AEndFarModel R) : J (F q) = farCore R q := by
    change bundleInclusion (stationaryExteriorMap (F q)) = aEndModelInCore q.val
    rw [hbundle, aEndModelInCore_eq]
  let α := β.cast rfl (he _)
  have hw (t : I) : (δ t).2.val = PantsShear.legLoop 2 t :=
    (hbase (aEndFarOuterLoop R hR t)).trans (outerLeg_apply t).symm
  have hB : Circle.degree (δ.map ((basePuncturePhase 0 (.inl rfl)).continuous.comp continuous_snd)) = -1 := by
    refine (Circle.degree_congr _ (phaseLoop (PantsShear.legLoop 2) (fun t ↦ (legLoop_mem 2 t).1)) ?_).trans
      (degree_leg_zero 2)
    intro t
    apply Circle.ext
    change phase ((δ t).2.val - 0) = phase (PantsShear.legLoop 2 t)
    rw [sub_zero, hw]
  have hC : Circle.degree (δ.map ((basePuncturePhase 1 (.inr rfl)).continuous.comp continuous_snd)) = -1 := by
    refine (Circle.degree_congr _ (phaseLoop (subOneLoop (PantsShear.legLoop 2))
      (fun t ↦ sub_ne_zero.mpr (legLoop_mem 2 t).2)) ?_).trans (degree_leg_one 2)
    intro t
    apply Circle.ext
    change phase ((δ t).2.val - 1) = phase (PantsShear.legLoop 2 t - 1)
    rw [hw]
  exact (basedClass_of_pointwise β α (γ := (aEndFarOuterLoop R hR).map (farCore R).continuous)
    (δ := δ.map J.continuous) (fun t ↦ (he (aEndFarOuterLoop R hR t)).symm)).trans
    (exteriorLoop_tableOneNine δ α (aEndFarOuterLoop_degree R hR F hsquare) hB hC)

private abbrev OuterRadii := ↥(Ioi (4 : ℝ) ×ˢ Ioo (0 : ℝ) 1)
private abbrev OuterDomain := Circle × OuterRadii

private instance : SimplyConnectedSpace OuterRadii :=
  ((convex_Ioi (𝕜 := ℝ) (4 : ℝ)).prod (convex_Ioo (𝕜 := ℝ) (0 : ℝ) 1)).isSimplyConnected
    ⟨(8, 1 / 2), by constructor <;> norm_num⟩

private def outerDisc : C(OuterDomain, ℂ × ℂ) :=
  ⟨fun p ↦ (↑p.2.val.2, (p.2.val.1 : ℂ) * (p.1 : ℂ)), by fun_prop⟩

private theorem outerDisc_mem (p : OuterDomain) : outerDisc p ∈ aEndDiscProductChart.target := by
  obtain ⟨hA, hρ⟩ := p.2.property
  change 4 < p.2.val.1 at hA
  have hn : ‖(p.2.val.1 : ℂ) * (p.1 : ℂ)‖ = p.2.val.1 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ p.2.val.1)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change dist (p.2.val.2 : ℂ) 0 < 1
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
    exact hρ.2
  · exact Complex.ofReal_ne_zero.mpr hρ.1.ne'
  · change (p.2.val.1 : ℂ) * (p.1 : ℂ) ∉ ({0, 4} : Set ℂ)
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    constructor <;> intro he <;> rw [he] at hn <;> norm_num at hn <;> linarith

private def outerCore : C(OuterDomain, OSpace) :=
  aEndModelInCore.comp ⟨fun p ↦ ⟨aEndDiscProductChart.symm (outerDisc p),
    aEndDiscProductChart.map_target (outerDisc_mem p)⟩,
    (aEndDiscProductChart.continuousOn_symm.comp_continuous outerDisc.continuous outerDisc_mem).subtype_mk _⟩

private theorem outerLoops_transport {p q : OuterDomain} (γ : Path p p) (δ : Path q q)
    (α : Path oBase (outerCore p)) (τ : Path p q)
    (h : Circle.degree (γ.map continuous_fst) = Circle.degree (δ.map continuous_fst)) :
    oLoopClass (basedLoop α (γ.map outerCore.continuous)) =
      oLoopClass (basedLoop (α.trans (τ.map outerCore.continuous)) (δ.map outerCore.continuous)) := by
  let η := basedLoop τ δ
  have hs : γ.Homotopic η := by
    suffices he : FundamentalGroup.fromPath (.mk γ) = FundamentalGroup.fromPath (.mk η) from
      Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath he)
    apply (FundamentalGroup.prodMulEquiv p.1 p.2).injective
    apply Prod.ext
    · simp only [FundamentalGroup.prodMulEquiv_apply, TauCeti.FundamentalGroup.map_fromPath]
      apply (Circle.fundamentalGroupMulEquiv _).injective
      rw [Circle.fundamentalGroupMulEquiv_fromPath, Circle.fundamentalGroupMulEquiv_fromPath]
      exact congrArg Multiplicative.ofAdd (h.trans (degree_basedLoop_map τ δ ContinuousMap.fst).symm)
    · exact Subsingleton.elim _ _
  have he := basedLoop_homotopic α (hs.map outerCore)
  dsimp only [η] at he
  rw [path_map_basedLoop] at he
  exact congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq
    (he.trans (basedLoop_nested_exterior α (τ.map outerCore.continuous) _)))

private def collarRadii (h : ℝ) : C(↥PantsShear.pants, OuterRadii) := by
  have hc : Continuous (fun z : ↥PantsShear.pants ↦ fiberSeamRadius z.val h) :=
    continuous_const.mul (contDiff_pantsTaper.continuous.comp continuous_subtypeVal)
  have hm (z : ↥PantsShear.pants) : (8, fiberSeamRadius z h) ∈ Ioi (4 : ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
    refine ⟨by norm_num, fiberSeamRadius_pos z.property h, ?_⟩
    linarith [fiberSeamRadius_lt_bound z.property h, pantsTaper_lt_one z.val]
  exact ⟨fun z ↦ ⟨_, hm z⟩, (continuous_const.prodMk hc).subtype_mk hm⟩

private abbrev outerCollarLoop (h : ℝ) :=
  Circle.expLoop.inv.prod ((BarPantsCollar.legLoop 2).map (collarRadii h).continuous)

private theorem outerCollarLoop_apply (h : ℝ) (t : I) :
    outerCore (outerCollarLoop h t) = seamThreeBarCollar (BarPantsCollar.sectionLoop (Path.refl (1 : Circle)) 2 h t) := by
  let p := BarPantsCollar.sectionLoop (Path.refl (1 : Circle)) 2 h t
  have hx := seamThreeBarCollar.map_source (seamThreeBarCollar_source ▸ mem_univ p)
  have hc := ((mem_seamThreeBarCollar_target _).mp hx).1
  have hm := aEndChart.map_source hc
  rw [aEndChart_target] at hm
  have he : outerDisc (outerCollarLoop h t) = aEndDiscProductChart (aEndChart (seamThreeBarCollar p)) := by
    rw [seamThreeBarCollar_coordinates]
    apply Prod.ext
    · change _ = _ * (1 : ℂ)
      rw [mul_one]
      rfl
    · change 8 * (((Circle.expLoop t)⁻¹ : Circle) : ℂ) = 4 * (PantsShear.legLoop 2 t)
      rw [outerLeg_apply]
      ring
  change aEndChart.symm (aEndDiscProductChart.symm (outerDisc (outerCollarLoop h t))) = _
  rw [he, aEndDiscProductChart.left_inv hm, aEndChart.left_inv hc]

private def farRadii (R : ℝ) (hR : 4 < R) : OuterRadii :=
  ⟨((R + 1) ^ 2 * 2, (Real.sqrt 2)⁻¹), by
    refine ⟨?_, inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)), ?_⟩
    · change 4 < (R + 1) ^ 2 * 2
      nlinarith [sq_nonneg (R - 4)]
    · exact inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two⟩

private abbrev outerFarLoop (R : ℝ) (hR : 4 < R) :=
  Circle.expLoop.inv.prod (Path.refl (farRadii R hR))

private theorem outerFarLoop_apply (R : ℝ) (hR : 4 < R) (t : I) :
    outerCore (outerFarLoop R hR t) = farCore R (aEndFarOuterLoop R hR t) := by
  let q := aEndFarOuterLoop R hR t
  let u := (Circle.expLoop t)⁻¹
  have ha : 0 < R + 1 := by linarith
  have hn : ‖q.val.val.1 ^ 2 * q.val.val.2‖ = (R + 1) ^ 2 * 2 := by
    change ‖(↑(R + 1 : ℝ) : ℂ) ^ 2 * (2 * (u : ℂ))‖ = _
    rw [norm_mul, norm_mul, norm_pow, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ha.le]
    norm_num
  have he : outerDisc (outerFarLoop R hR t) = aEndDiscProductChart q.val.val := by
    apply Prod.ext
    · change (↑((Real.sqrt 2)⁻¹) : ℂ) = q.val.val.1 / (Real.sqrt ‖q.val.val.1 ^ 2 * q.val.val.2‖ : ℂ)
      rw [hn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
      change (↑((Real.sqrt 2)⁻¹) : ℂ) = (↑(R + 1 : ℝ) : ℂ) / ↑((R + 1) * Real.sqrt 2)
      rw [← Complex.ofReal_div]
      apply congrArg Complex.ofReal
      field_simp [ha.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    · change (↑((R + 1) ^ 2 * 2 : ℝ) : ℂ) * (u : ℂ) = (↑(R + 1 : ℝ) : ℂ) ^ 2 * (2 * (u : ℂ))
      push_cast
      ring
  change aEndChart.symm (aEndDiscProductChart.symm (outerDisc (outerFarLoop R hR t))) = aEndChart.symm q.val.val
  rw [he, aEndDiscProductChart.left_inv q.val.property]

/-- At every normal height, the actual seam-3 exterior pants leg represents row 9
of Table 1, for every basing path into the corner-filled core (X l.525–535, 593, 610–617). -/
theorem seamThree_outerLeg_tableOne (h : ℝ)
    (α : Path oBase (seamThreeBarCollar (1, BarPantsCollar.legBase 2, h))) :
    oLoopClass (basedLoop α ((BarPantsCollar.sectionLoop (Path.refl (1 : Circle)) 2 h).map
      isOpenEmbedding_seamThreeBarCollar.continuous)) = tableOneImage 9 := by
  obtain ⟨R, hR, hfar⟩ := farOuter_tableOne
  let γ := outerCollarLoop h
  let δ := outerFarLoop R hR
  have hg := outerCollarLoop_apply h 0
  rw [Path.source, Path.source] at hg
  let β := α.cast rfl hg
  let τ := PathConnectedSpace.somePath (X := OuterDomain)
    ((1 : Circle)⁻¹, collarRadii h (BarPantsCollar.legBase 2)) ((1 : Circle)⁻¹, farRadii R hR)
  have he := outerLoops_transport γ δ β τ rfl
  have hd := outerFarLoop_apply R hR 0
  rw [Path.source, Path.source] at hd
  let c := β.trans (τ.map outerCore.continuous)
  let c' := c.cast rfl hd.symm
  exact (basedClass_of_pointwise α β (γ := (BarPantsCollar.sectionLoop (Path.refl (1 : Circle)) 2 h).map _)
    (δ := γ.map outerCore.continuous) (fun t ↦ (outerCollarLoop_apply h t).symm)).trans
    (he.trans ((basedClass_of_pointwise c c' (γ := δ.map outerCore.continuous)
      (δ := (aEndFarOuterLoop R hR).map (farCore R).continuous) (outerFarLoop_apply R hR)).trans (hfar c')))

end ExoticS4.KnotBar
