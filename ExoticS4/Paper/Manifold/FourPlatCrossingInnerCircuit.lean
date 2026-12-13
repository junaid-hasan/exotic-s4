import ExoticS4.Paper.Manifold.FourPlatCrossingCircleUntwist

/-!
# Inner boundary circuits below the crossing

Below the crossing (paper X, lines 947–955 and 1034–1039), the positive circuit of the inner
boundary circle `normSq w = h/2 + 3/8` of the untwisting annulus is null-homotopic in the lower
round crossing half.
-/

open TauCeti Set Topology Complex
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- A loop class whose conjugate by a path class is trivial is itself trivial. -/
private theorem conj_eq_refl {X : Type*} [TopologicalSpace X] {x y : X} (L : Arrow x y)
    (c : Arrow y y) (hc : L ▷ c ▷ L.symm = .refl x) : c = .refl y := by
  have hs : L.symm ▷ L = .refl y := by
    simp
  calc c = c ▷ (L.symm ▷ L) := by rw [hs, Path.Homotopic.Quotient.trans_refl]
    _ = L.symm ▷ (L ▷ c ▷ L.symm) ▷ L := by simp [Path.Homotopic.Quotient.trans_assoc]
    _ = .refl y := by rw [hc, Path.Homotopic.Quotient.refl_trans, hs]

/-- Below the crossing, the positive annular circle is null-homotopic in the round crossing half. -/
theorem roundAnnularCircle_false_homotopic (h : Height) (hh : cutoff ≤ directed false h.val) :
    (roundAnnularCircle false h hh).Homotopic (Path.refl _) := by
  have := (roundStar false).connU
  let l : Arrow (roundStar false).center (roundAnnularBase false h hh) :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
  have hw := congrArg toPathClass (roundAnnularTurn_words false h hh l)
  simp only [Bool.false_eq_true, ite_false] at hw
  change l.map (into (roundCover false true)) ▷
    Path.Homotopic.Quotient.mk (roundAnnularCircle false h hh) ▷
    (l.map (into (roundCover false true))).symm = Path.Homotopic.Quotient.refl _ at hw
  exact Path.Homotopic.Quotient.eq.mp (conj_eq_refl _ _ hw)

/-- A loop class absorbed by a path class on the left is trivial. -/
private theorem eq_refl_of_trans {X : Type*} [TopologicalSpace X] {x y : X} (E : Arrow x y)
    (c : Arrow y y) (hc : E ▷ c = E) : c = .refl y := by
  calc c = E.symm ▷ E ▷ c := by simp
    _ = E.symm ▷ E := by rw [hc]
    _ = .refl y := by simp

/-- **Inner boundary circuits below the crossing** (paper X, lines 947–955 and 1034–1039). Below
the crossing, a positive circuit of the inner boundary circle `normSq w = h/2 + 3/8` of the
untwisting annulus, based at any of its points, is null-homotopic in the round crossing half. -/
theorem innerCircuitAt_false_homotopic (h : Height) (hh : cutoff ≤ directed false h.val)
    (q : Slice h) (hq : Complex.normSq q.val = h.val / 2 + 3 / 8) :
    ((innerCircuitAt h q hq).map (roundSliceLevel false h hh).continuous).Homotopic
      (Path.refl (roundSliceLevel false h hh q)) := by
  set f := roundSliceLevel false h hh
  set r := Real.sqrt (sliceAnnulusRadiusSq h 1)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (sliceAnnulusRadiusSq_pos h 1)
  have hqr : ‖q.val‖ = r := by
    rw [Complex.norm_def, hq]
    unfold r sliceAnnulusRadiusSq
    congr 1
    simp only [Set.Icc.coe_one]
    ring
  have hrI : ((r : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') Complex.I_ne_zero
  let u : Circle := ⟨q.val / (((r : ℝ) : ℂ) * Complex.I), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0, hqr, div_self hr0.ne']⟩
  have hu : ((r : ℝ) : ℂ) * Complex.I * (u : ℂ) = q.val := by
    change ((r : ℝ) : ℂ) * Complex.I * (q.val / (((r : ℝ) : ℂ) * Complex.I)) = q.val
    field_simp
  let Φ : C(Circle, roundHalf false) :=
    ⟨fun z ↦ f (sliceAnnularPoint h (1, z)),
      f.continuous.comp ((sliceAnnularPoint h).continuous.comp
        (continuous_const.prodMk continuous_id))⟩
  let Ψ : C(Circle, roundHalf false) :=
    ⟨fun z ↦ Φ (u * z), Φ.continuous.comp (continuous_const.mul continuous_id)⟩
  let p : Path (1 : Circle) u := PathConnectedSpace.somePath _ _
  let F : ContinuousMap.Homotopy Φ Ψ :=
    { toFun := fun sz ↦ Φ (p sz.1 * sz.2)
      continuous_toFun := Φ.continuous.comp
        ((p.continuous.comp continuous_fst).mul continuous_snd)
      map_zero_left := fun z ↦ by
        change Φ (p 0 * z) = Φ z
        rw [p.source, one_mul]
      map_one_left := fun z ↦ by
        change Φ (p 1 * z) = Φ (u * z)
        rw [p.target] }
  have hs := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt F Circle.expLoop)
  have h0 : Circle.expLoop.map Φ.continuous = roundAnnularCircle false h hh := rfl
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, h0,
    Path.Homotopic.Quotient.eq.mpr (roundAnnularCircle_false_homotopic h hh)] at hs
  have hc := eq_refl_of_trans _ _ (hs.symm.trans (Path.Homotopic.Quotient.refl_trans _))
  have hq1 : f q = Ψ 1 := by
    change f q = f (sliceAnnularPoint h (1, u * 1))
    congr 1
    apply Subtype.ext
    change q.val = ((r : ℝ) : ℂ) * Complex.I * ((u * 1 : Circle) : ℂ)
    rw [mul_one, hu]
  have he : (innerCircuitAt h q hq).map f.continuous =
      (Circle.expLoop.map Ψ.continuous).cast hq1 hq1 := by
    apply Path.ext
    funext t
    change f _ = f (sliceAnnularPoint h (1, u * Circle.expLoop t))
    congr 1
    apply Subtype.ext
    change q.val * (Circle.expLoop t : ℂ) =
      ((r : ℝ) : ℂ) * Complex.I * ((u * Circle.expLoop t : Circle) : ℂ)
    rw [Circle.coe_mul, ← mul_assoc, hu]
  rw [he]
  have hc' := (Path.Homotopic.Quotient.eq.mp hc).pathCast hq1 hq1
  convert hc' using 1
  apply Path.ext
  rw [Path.cast_coe, hq1]

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
