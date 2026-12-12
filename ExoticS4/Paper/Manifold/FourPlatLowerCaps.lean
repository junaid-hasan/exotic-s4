import ExoticS4.Paper.Manifold.FourPlatPeripheral

/-!
# The common crossing meridian for the four-plat lower caps

At the upper point of the crossing-disk parallel, the normal circle first
travels above the cutting disk. The longitude used in the lower-cap equations
lives on the same torus (X l.947–958, l.1034–1039).
-/

open Set Topology unitInterval

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

/-- The normal-plane coordinates of the plotted crossing torus, with a radial scale
parameter and an axial direction rotated to the disk's upper mark (X, lines 947–955). -/
def crossingNormalCoord (s : ℝ) (q : Circle × Circle) : ℂ × ℝ :=
  ((1 - s * ((q.1 : ℂ).re / 12)) • (Complex.I * (q.2 : ℂ)) - 1,
    s * ((q.1 : ℂ).im / 12))

/-- The scaled plotted normal coordinates vary continuously (X, lines 947–955). -/
theorem crossingNormalCoord_continuous : Continuous (fun p : ℝ × (Circle × Circle) ↦
    crossingNormalCoord p.1 p.2) := by
  unfold crossingNormalCoord
  fun_prop

private theorem scale_bounds (s : I) (x : ℝ) (h : |x| ≤ 1) :
    -1 / 12 ≤ (s : ℝ) * (x / 12) ∧ (s : ℝ) * (x / 12) ≤ 1 / 12 := by
  rw [neg_div]
  rw [← abs_le, abs_mul, abs_of_nonneg s.property.1, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  calc
    (s : ℝ) * (|x| / 12) ≤ 1 * (|x| / 12) :=
      mul_le_mul_of_nonneg_right s.property.2 (by positivity)
    _ ≤ 1 / 12 := by linarith

private theorem crossingNormalCoord_radius (s : I) (q : Circle × Circle) :
    ‖(crossingNormalCoord s q).1 + 1‖ = 1 - (s : ℝ) * ((q.1 : ℂ).re / 12) := by
  have h := (scale_bounds s _ ((Complex.abs_re_le_norm (q.1 : ℂ)).trans_eq
    (Circle.norm_coe q.1))).2
  rw [crossingNormalCoord, sub_add_cancel, norm_smul, norm_mul, Complex.norm_I, Circle.norm_coe,
    mul_one, Real.norm_of_nonneg (by linarith), mul_one]

private theorem strand_re_abs_ge {z : Circle} (h : -1 / 12 ≤ (strand z).2) :
    1 / 4 ≤ |(z : ℂ).re| := by
  apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp
  rw [sq_abs]
  change -1 / 12 ≤ 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2 at h
  nlinarith [Complex.im_le_norm (z : ℂ), Circle.norm_coe z]

/-- The box of circular normal coordinates used by the plotted crossing torus
is disjoint from the other strand (X, lines 947–955). -/
private theorem crossingNormalBox_avoids_strand (w : ℂ) (z : ℝ)
    (hz₀ : -1 / 12 ≤ z) (hz₁ : z ≤ 1 / 12)
    (hr₀ : 11 / 12 ≤ ‖w + 1‖) (hr₁ : ‖w + 1‖ ≤ 13 / 12) :
    (w, z) ∉ range strand := by
  rintro ⟨u, hu⟩
  have hh : (strand u).2 = z := congrArg Prod.snd hu
  have hre := lowerStrand_real (by linarith : (strand u).2 ≤ 3 / 4)
  have hw : w = ((u : ℂ).re : ℂ) := (congrArg Prod.fst hu).symm.trans hre
  have hu₀ := (abs_le.mp ((Complex.abs_re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))).1
  have hm : ‖w + 1‖ = (u : ℂ).re + 1 := by
    rw [hw, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  have hs := strand_re_abs_ge (hz₀.trans_eq hh.symm)
  rw [hm] at hr₀ hr₁
  have hb : |(u : ℂ).re| ≤ 1 / 12 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private theorem crossingNormalCoord_avoids_crossing (s : I) (hs : 0 < (s : ℝ))
    (q : Circle × Circle) : crossingNormalCoord s q ∉ range crossing := by
  rintro ⟨z, hz⟩
  have hh : (s : ℝ) * ((q.1 : ℂ).im / 12) = 0 := (congrArg Prod.snd hz).symm
  have hr := crossingNormalCoord_radius s q
  rw [← hz] at hr
  have hr' : 1 - (s : ℝ) * ((q.1 : ℂ).re / 12) = 1 := hr.symm.trans (by simp [crossing])
  have hc : (q.1 : ℂ).re ^ 2 + (q.1 : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe q.1
  have hx : (q.1 : ℂ).re = 0 := by
    have hm : (s : ℝ) * ((q.1 : ℂ).re / 12) = 0 := by linarith
    have he := (mul_eq_zero.mp hm).resolve_left hs.ne'
    linarith
  have hy : (q.1 : ℂ).im = 0 := by
    have he := (mul_eq_zero.mp hh).resolve_left hs.ne'
    linarith
  simp [hx, hy] at hc

/-- At every positive scale up to the plotted radius, the normal torus lies in the
link complement (X, lines 947–955). -/
theorem crossingNormalCoord_mem (s : I) (hs : 0 < (s : ℝ)) (q : Circle × Circle) :
    chart (crossingNormalCoord s q) ∈ LinkComplement := by
  intro h
  obtain ⟨i, z, hz⟩ := mem_iUnion.mp h
  fin_cases i
  · have hh := scale_bounds s _ ((Complex.abs_im_le_norm (q.1 : ℂ)).trans_eq
      (Circle.norm_coe q.1))
    have hr := scale_bounds s _ ((Complex.abs_re_le_norm (q.1 : ℂ)).trans_eq
      (Circle.norm_coe q.1))
    exact crossingNormalBox_avoids_strand _ _ hh.1 hh.2 (by
      change 11 / 12 ≤ ‖(crossingNormalCoord s q).1 + 1‖
      rw [crossingNormalCoord_radius]
      linarith [hr.2]) (by
      change ‖(crossingNormalCoord s q).1 + 1‖ ≤ 13 / 12
      rw [crossingNormalCoord_radius]
      linarith [hr.1]) ⟨z, chart_embedding.isEmbedding.injective hz⟩
  · exact crossingNormalCoord_avoids_crossing s hs q ⟨z, chart_embedding.isEmbedding.injective hz⟩

/-- An explicit torus around the plotted crossing circle. The first coordinate
runs in its normal plane and the second goes along its disk parallel (X l.947–958). -/
def crossingPeripheralTorus : C(Circle × Circle, LinkComplement) :=
  ⟨fun q ↦ ⟨chart (crossingNormalCoord 1 q), crossingNormalCoord_mem 1 (by norm_num) q⟩,
    ((chart_embedding.contMDiff.continuous.comp crossingNormalCoord_continuous).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- The marked base of the plotted torus (X, lines 947–955). -/
theorem crossingPeripheralTorus_base :
    crossingPeripheralTorus (1, 1) = crossingParallelBase := by
  apply Subtype.ext
  rw [← crossingDiskParallel.source, crossingDiskParallel_chart]
  norm_num [crossingPeripheralTorus, crossingNormalCoord, Complex.real_smul]

/-- The normal circle of the crossing component, based at the disk parallel and
traversing the upper half of the normal plane first (X l.947–958). -/
def crossingDiskMeridian : Path crossingParallelBase crossingParallelBase :=
  ((Circle.expLoop.prod (Path.refl (1 : Circle))).map crossingPeripheralTorus.continuous).cast
    crossingPeripheralTorus_base.symm crossingPeripheralTorus_base.symm

/-- The same crossing meridian based at the upper annular point (X l.1034–1039). -/
def capCrossingMeridian : PathGroup LinkComplement capTwistBase :=
  PathGroup.conjPath twistToCrossingParallel (pathClass crossingDiskMeridian)

/-- The axial loop of the plotted crossing torus is the disk parallel (X, lines 947–955). -/
theorem torusLongitude_loop :
    (((Path.refl (1 : Circle)).prod Circle.expLoop).map crossingPeripheralTorus.continuous).cast
      crossingPeripheralTorus_base.symm crossingPeripheralTorus_base.symm =
        crossingDiskParallel := by
  apply Path.ext
  funext t
  apply Subtype.ext
  rw [crossingDiskParallel_chart]
  change chart (crossingNormalCoord 1 (1, Circle.expLoop t)) = _
  have hi : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by simp [Circle.coe_exp]
  have hr : (1 - 12⁻¹ : ℂ) = 11 / 12 := by ring
  simp [crossingNormalCoord, Circle.expLoop, Circle.exp_add, hi, hr]

/-- The two loops on the plotted crossing torus commute in the link complement
(X l.953–958, l.1034–1037). -/
theorem crossingDiskMeridian_commutes :
    Commute (pathClass crossingDiskMeridian) (pathClass crossingDiskParallel) := by
  let m := pathClass (Circle.expLoop.prod (Path.refl (1 : Circle)))
  let l := pathClass ((Path.refl (1 : Circle)).prod Circle.expLoop)
  let e := pathGroupEquiv.trans (TauCeti.torusFundamentalGroupMulEquiv (1, 1))
  have h := (Commute.all (e m) (e l)).map e.symm
  simp only [MulEquiv.symm_apply_apply] at h
  rw [crossingDiskMeridian, ← torusLongitude_loop, ← PathGroup.mapOfEq_pathClass,
    ← PathGroup.mapOfEq_pathClass]
  exact h.map (PathGroup.mapOfEq crossingPeripheralTorus crossingPeripheralTorus_base)

/-- The common meridian commutes with the positive disk longitude in the upper
cap marking (X l.953–958, l.1036–1039). -/
theorem capCrossingMeridian_commutes :
    Commute capCrossingMeridian
      (pathClass upperMeridian₁ * upperTwistWord⁻¹ *
        (pathClass upperMeridian₁)⁻¹ * upperTwistWord) := by
  rw [← crossingParallel_word]
  exact crossingDiskMeridian_commutes.map (PathGroup.conjPath twistToCrossingParallel)

private theorem cap_relations_iff {G : Type*} [Group G] (u v m : G)
    (h : Commute m (u * ((u⁻¹ * v) ^ 2)⁻¹ * u⁻¹ * (u⁻¹ * v) ^ 2)) :
    let d := (u⁻¹ * v) ^ 2
    m * u * m⁻¹ = v ↔ m * (d⁻¹ * u⁻¹ * d) * m⁻¹ = d⁻¹ * v⁻¹ * d := by
  dsimp only
  let d := (u⁻¹ * v) ^ 2
  have hv : u * (d⁻¹ * u⁻¹ * d) = v * (d⁻¹ * v⁻¹ * d) := by
    simp only [d, pow_two]
    group
  have hprod : (m * u * m⁻¹) * (m * (d⁻¹ * u⁻¹ * d) * m⁻¹) =
      v * (d⁻¹ * v⁻¹ * d) := calc
    _ = m * (u * d⁻¹ * u⁻¹ * d) * m⁻¹ := by group
    _ = u * (d⁻¹ * u⁻¹ * d) := by
      change Commute m (u * d⁻¹ * u⁻¹ * d) at h
      rw [h.eq]
      group
    _ = _ := hv
  exact ⟨fun h₁ ↦ mul_left_cancel (h₁ ▸ hprod), fun h₂ ↦ mul_right_cancel (h₂ ▸ hprod)⟩

/-- For this geometric crossing meridian either based lower-cap equation
implies the other. The commutation needed for the cancellation comes from
the actual crossing torus (X l.953–958, l.1037–1039). -/
theorem lowerCap_relations_iff :
    capCrossingMeridian * pathClass upperMeridian₁ * capCrossingMeridian⁻¹ =
        pathClass upperMeridian₃ ↔
      capCrossingMeridian *
        (upperTwistWord⁻¹ * (pathClass upperMeridian₁)⁻¹ * upperTwistWord) *
          capCrossingMeridian⁻¹ =
        upperTwistWord⁻¹ * (pathClass upperMeridian₃)⁻¹ * upperTwistWord :=
  cap_relations_iff _ _ _ capCrossingMeridian_commutes

end

end ExoticS4.KnotBar.Satellite.FourPlat
