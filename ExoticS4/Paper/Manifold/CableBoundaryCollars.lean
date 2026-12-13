module

/-
The fixed and exchanged cuff collars of the actual cable section.
X l.5840–5849, 5865–5874.
-/
public import ExoticS4.Paper.Manifold.CableHalfTurn
public import ExoticS4.Paper.Manifold.SeamSix

/-!
# The two cable cuff collars

The filled orbit disk has one outer end and one deleted ordinary orbit.
Use the squared fibre coordinate to locate both collars in the actual cable section.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Metric Set Topology

namespace ExoticS4.KnotBar.CableBar

/-- The outer orbit annulus corresponds to the fixed cuff (X l.5865–5867). -/
def fixedCuffBase : TopologicalSpace.Opens ℂ :=
  ⟨{w | 5 / 4 < ‖w - 1‖ ∧ ‖w - 1‖ < 3 / 2},
    (isOpen_lt (f := fun _ : ℂ ↦ (5 / 4 : ℝ)) (g := fun w ↦ ‖w - 1‖)
      continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (f := fun w : ℂ ↦ ‖w - 1‖) (g := fun _ ↦ (3 / 2 : ℝ))
        (continuous_id.sub continuous_const).norm continuous_const)⟩

/-- The annulus at the ordinary hole corresponds to the two exchanged cuffs
(X l.5865–5869). -/
def exchangedCuffBase : TopologicalSpace.Opens ℂ :=
  ⟨{w | 0 < ‖w - 2‖ ∧ ‖w - 2‖ < 1 / 4},
    (isOpen_lt (f := fun _ : ℂ ↦ (0 : ℝ)) (g := fun w ↦ ‖w - 2‖)
      continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (f := fun w : ℂ ↦ ‖w - 2‖) (g := fun _ ↦ (1 / 4 : ℝ))
        (continuous_id.sub continuous_const).norm continuous_const)⟩

private theorem fixedCuffBase_ne_zero (w : fixedCuffBase) : (w : ℂ) ≠ 0 := by
  rintro h
  have hw : (5 / 4 : ℝ) < ‖(w : ℂ) - 1‖ := w.property.1
  norm_num [h] at hw

private theorem fixedCuffBase_inside (w : fixedCuffBase) :
    ‖(w : ℂ) - 1‖ < 3 / 2 ∧ (w : ℂ) ≠ 2 := by
  refine ⟨w.property.2, fun h => ?_⟩
  have hw : (5 / 4 : ℝ) < ‖(w : ℂ) - 1‖ := w.property.1
  norm_num [h] at hw

private theorem exchangedCuffBase_bound (w : exchangedCuffBase) : ‖(w : ℂ) - 1‖ < 5 / 4 :=
  calc
    ‖(w : ℂ) - 1‖ = ‖((w : ℂ) - 2) + 1‖ := congrArg norm (by ring)
    _ ≤ ‖(w : ℂ) - 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ < 5 / 4 := by linarith [w.property.2, norm_one (α := ℂ)]

private theorem exchangedCuffBase_inside (w : exchangedCuffBase) :
    ‖(w : ℂ) - 1‖ < 3 / 2 ∧ (w : ℂ) ≠ 2 :=
  ⟨(exchangedCuffBase_bound w).trans (by norm_num), sub_ne_zero.mp (norm_pos_iff.mp w.property.1)⟩

private theorem exchangedCuffBase_slit (w : exchangedCuffBase) : (w : ℂ) ∈ Complex.slitPlane := by
  have hre : -‖(w : ℂ) - 2‖ ≤ ((w : ℂ) - 2).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
    have hreal : ((w : ℂ) - 2).re = (w : ℂ).re - 2 := by simp
    linarith [w.property.2]))


/-- The open collar in the actual cable section lying over a selected orbit annulus
(X l.5840–5848, 5865–5869). -/
def cuffRegion (U : TopologicalSpace.Opens ℂ) : TopologicalSpace.Opens Section :=
  ⟨{p | sectionOrbit p.val ∈ U},
    U.isOpen.preimage (continuous_sectionOrbit.comp continuous_subtypeVal)⟩

/-- Projection of a cable collar to its marked orbit coordinate (X l.5841–5843). -/
def cuffOrbit {U : TopologicalSpace.Opens ℂ} (p : cuffRegion U) : U :=
  ⟨sectionOrbit p.val.val, p.property⟩

private theorem continuous_cuffOrbit {U : TopologicalSpace.Opens ℂ} :
    Continuous (cuffOrbit (U := U)) :=
  (continuous_sectionOrbit.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _

/-- The angular unfolding restricted to a fibre point in a marked cable collar
(X l.5840–5848, 5866–5869). -/
def cuffUnfold {U : TopologicalSpace.Opens ℂ} (z : HalfTurnFiber)
    (hz : (z : ℂ) ^ 2 ∈ U) (t : ℝ) : cuffRegion U :=
  ⟨unfoldAngle (z, t), by
    change sectionOrbit (unfoldAngle (z, t)).val ∈ U
    rwa [sectionOrbit_unfoldAngle]⟩

@[simp]
theorem cuffOrbit_cuffUnfold {U : TopologicalSpace.Opens ℂ} (z : HalfTurnFiber)
    (hz : (z : ℂ) ^ 2 ∈ U) (t : ℝ) :
    cuffOrbit (cuffUnfold z hz t) = ⟨(z : ℂ) ^ 2, hz⟩ :=
  Subtype.ext (sectionOrbit_unfoldAngle (z, t))

section Product

variable {U : TopologicalSpace.Opens ℂ}
  (hzero : ∀ w : U, (w : ℂ) ≠ 0)
  (root : C(U, ℂ)) (hroot : ∀ w : U, ‖root w‖ ^ 2 = ‖(w : ℂ)‖)

include hzero hroot in
private theorem cuffRoot_ne_zero (w : U) : root w ≠ 0 :=
  fun h ↦ (norm_ne_zero_iff.mpr (hzero w)) ((hroot w).symm.trans (by simp [h]))

include hzero in
private theorem cuffPoint_ne_zero (p : cuffRegion U) : p.val.val.1 ≠ 0 :=
  fun h ↦ hzero (cuffOrbit p) (by simp [cuffOrbit, sectionOrbit, h])

private theorem cuffPoint_norm_sq (p : cuffRegion U) :
    ‖p.val.val.1‖ ^ 2 = ‖(cuffOrbit p : ℂ)‖ := by
  simp [cuffOrbit, sectionOrbit, norm_pow]

/-- In the product chart, `s = r(w) / α` is the regular fibre coordinate
(X l.5845–5848, 5865–5869). -/
private def cuffAngle (p : cuffRegion U) : Circle :=
  ⟨root (cuffOrbit p) / p.val.val.1, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((hroot (cuffOrbit p)).trans (cuffPoint_norm_sq p).symm),
      div_self (norm_ne_zero_iff.mpr (cuffPoint_ne_zero hzero p))])⟩

private def cuffCoordinates (p : U × Circle) : ℂ × Circle :=
  (root p.1 / (p.2 : ℂ),
    ⟨(p.1 : ℂ) / root p.1 ^ 2 * (p.2 : ℂ) ^ 2, mem_sphere_zero_iff_norm.mpr (by
      simp [norm_pow, hroot, norm_ne_zero_iff.mpr (hzero p.1)])⟩)

private theorem cuffCoordinates_orbit (p : U × Circle) :
    sectionOrbit (cuffCoordinates hzero root hroot p) = p.1 := by
  change (root p.1 / (p.2 : ℂ)) ^ 2 * ((p.1 : ℂ) / root p.1 ^ 2 * (p.2 : ℂ) ^ 2) = _
  calc
    _ = (p.1 : ℂ) * (root p.1 ^ 2 / root p.1 ^ 2) * ((p.2 : ℂ) ^ 2 / (p.2 : ℂ) ^ 2) := by
      rw [div_pow]
      ring
    _ = (p.1 : ℂ) := by simp [cuffRoot_ne_zero hzero root hroot]

variable (hinside : ∀ w : U, ‖(w : ℂ) - 1‖ < 3 / 2 ∧ (w : ℂ) ≠ 2)

private def cuffProductToRegion (p : U × Circle) : cuffRegion U :=
  ⟨⟨cuffCoordinates hzero root hroot p, by
    change ‖sectionOrbit (cuffCoordinates hzero root hroot p) - 1‖ < 3 / 2 ∧
      sectionOrbit (cuffCoordinates hzero root hroot p) ≠ 2
    simpa only [cuffCoordinates_orbit] using hinside p.1⟩, by
    change sectionOrbit (cuffCoordinates hzero root hroot p) ∈ U
    rw [cuffCoordinates_orbit]
    exact p.1.property⟩

private theorem cuffOrbit_cuffProductToRegion (p : U × Circle) :
    cuffOrbit (cuffProductToRegion hzero root hroot hinside p) = p.1 :=
  Subtype.ext (cuffCoordinates_orbit hzero root hroot p)

private theorem cuffAngle_cuffProductToRegion (p : U × Circle) :
    cuffAngle hzero root hroot (cuffProductToRegion hzero root hroot hinside p) = p.2 :=
  Circle.ext <| calc
    _ = root p.1 / (root p.1 / (p.2 : ℂ)) :=
      congrArg (fun w : U ↦ root w / (root p.1 / (p.2 : ℂ)))
        (cuffOrbit_cuffProductToRegion hzero root hroot hinside p)
    _ = p.2 := by simp [cuffRoot_ne_zero hzero root hroot]

private theorem cuffProductToRegion_inverse (p : cuffRegion U) :
    cuffProductToRegion hzero root hroot hinside
      (cuffOrbit p, cuffAngle hzero root hroot p) = p :=
  Subtype.ext (Subtype.ext (Prod.ext
    (show root (cuffOrbit p) / (root (cuffOrbit p) / p.val.val.1) = p.val.val.1 by
      simp [cuffRoot_ne_zero hzero root hroot])
    (Circle.ext (show
      (p.val.val.1 ^ 2 * (p.val.val.2 : ℂ)) / root (cuffOrbit p) ^ 2 *
        (root (cuffOrbit p) / p.val.val.1) ^ 2 = p.val.val.2 by
      field_simp [cuffPoint_ne_zero hzero p, cuffRoot_ne_zero hzero root hroot]))))

private theorem continuous_cuffAngle : Continuous (cuffAngle hzero root hroot) :=
  ((root.continuous.comp continuous_cuffOrbit).div
    (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal))
    (cuffPoint_ne_zero hzero)).subtype_mk _

private theorem continuous_cuffProductToRegion :
    Continuous (cuffProductToRegion hzero root hroot hinside) :=
  (((root.continuous.comp continuous_fst).div
    (continuous_subtypeVal.comp continuous_snd) (fun p ↦ Circle.coe_ne_zero p.2)).prodMk
    ((((continuous_subtypeVal.comp continuous_fst).div
      ((root.continuous.comp continuous_fst).pow 2)
      (fun p ↦ pow_ne_zero 2 (cuffRoot_ne_zero hzero root hroot p.1))).mul
      ((continuous_subtypeVal.comp continuous_snd).pow 2)).subtype_mk _)).subtype_mk _
    |>.subtype_mk _

/-- An orbit annulus avoiding the exceptional orbit has a product collar, using a
chosen fibre phase. The first coordinate is the actual orbit value (X l.5865–5869). -/
def cuffProduct : cuffRegion U ≃ₜ U × Circle where
  toFun p := (cuffOrbit p, cuffAngle hzero root hroot p)
  invFun := cuffProductToRegion hzero root hroot hinside
  left_inv := cuffProductToRegion_inverse hzero root hroot hinside
  right_inv p := Prod.ext (cuffOrbit_cuffProductToRegion hzero root hroot hinside p)
    (cuffAngle_cuffProductToRegion hzero root hroot hinside p)
  continuous_toFun := continuous_cuffOrbit.prodMk (continuous_cuffAngle hzero root hroot)
  continuous_invFun := continuous_cuffProductToRegion hzero root hroot hinside

/-- The chosen angular path is a constant rotation in either product collar,
with the orbit parameter held fixed (X l.5845–5848 and 5866–5869). -/
theorem cuffProduct_cuffUnfold (z : HalfTurnFiber) (hz : (z : ℂ) ^ 2 ∈ U) (t : ℝ) :
    cuffProduct hzero root hroot hinside (cuffUnfold z hz t) =
      (⟨(z : ℂ) ^ 2, hz⟩, (cuffProduct hzero root hroot hinside
        (cuffUnfold z hz 0)).2 * Circle.exp (t / 2)) :=
  Prod.ext (cuffOrbit_cuffUnfold z hz t) (Circle.ext (by
    change root (cuffOrbit (cuffUnfold z hz t)) / ((z : ℂ) / (Circle.exp (t / 2) : ℂ)) =
      root (cuffOrbit (cuffUnfold z hz 0)) / ((z : ℂ) / (Circle.exp (0 / 2) : ℂ)) *
        (Circle.exp (t / 2) : ℂ)
    rw [cuffOrbit_cuffUnfold, cuffOrbit_cuffUnfold]
    simp [div_div_eq_mul_div, div_mul_eq_mul_div]))

/-- In both collars one trip around the cut turns the regular-fibre coordinate
by a half turn. On the exchanged collar this interchanges the two banks
(X l.5845–5849 and 5866–5869). -/
theorem cuffProduct_cuffUnfold_return (z : HalfTurnFiber) (hz : (z : ℂ) ^ 2 ∈ U) :
    cuffProduct hzero root hroot hinside (cuffUnfold z hz (2 * Real.pi)) =
      (⟨(z : ℂ) ^ 2, hz⟩, -(cuffProduct hzero root hroot hinside (cuffUnfold z hz 0)).2) := by
  have hπ : Circle.exp ((2 * Real.pi) / 2) = -(1 : Circle) := Circle.ext <| by
    rw [show (2 * Real.pi) / 2 = Real.pi by ring, Circle.coe_exp, Complex.exp_pi_mul_I,
      Circle.coe_neg, Circle.coe_one]
  rw [cuffProduct_cuffUnfold, hπ, mul_neg, mul_one]

end Product


private def fixedRoot : C(fixedCuffBase, ℂ) :=
  ⟨fun w ↦ (Real.sqrt ‖(w : ℂ)‖ : ℂ),
    Complex.ofRealCLM.continuous.comp (Real.continuous_sqrt.comp continuous_subtypeVal.norm)⟩

private theorem norm_fixedRoot (w : fixedCuffBase) : ‖fixedRoot w‖ ^ 2 = ‖(w : ℂ)‖ := by
  change ‖(Real.sqrt ‖(w : ℂ)‖ : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]

private def exchangedRoot : C(exchangedCuffBase, ℂ) :=
  ⟨fun w ↦ Complex.sqrt (w : ℂ),
    let h : ContinuousOn Complex.sqrt Complex.slitPlane :=
      fun _ hw ↦ (contDiffAt_halfTurnRoot hw).continuousAt.continuousWithinAt
    h.comp_continuous continuous_subtypeVal exchangedCuffBase_slit⟩

private theorem norm_exchangedRoot (w : exchangedCuffBase) :
    ‖exchangedRoot w‖ ^ 2 = ‖(w : ℂ)‖ := by
  rw [← norm_pow]
  exact congrArg norm (halfTurnRoot_sq (w : ℂ))

/-- The fixed-cuff collar of the geometric cable in orbit and regular-fibre
coordinates (X l.5865–5867). -/
def fixedCuffProduct : cuffRegion fixedCuffBase ≃ₜ fixedCuffBase × Circle :=
  cuffProduct fixedCuffBase_ne_zero fixedRoot norm_fixedRoot fixedCuffBase_inside

/-- The exchanged pair sweeps out one collar with a circle of regular fibres
(X l.5865–5869). -/
def exchangedCuffProduct : cuffRegion exchangedCuffBase ≃ₜ exchangedCuffBase × Circle :=
  cuffProduct (fun w ↦ Complex.slitPlane_ne_zero (exchangedCuffBase_slit w)) exchangedRoot
    norm_exchangedRoot exchangedCuffBase_inside

/-- The transport in the actual fixed-cuff collar uses the product rotation
and leaves the orbit coordinate fixed (X l.5845–5849, 5865–5867). -/
theorem fixedCuffProduct_unfold (z : HalfTurnFiber) (hz : (z : ℂ) ^ 2 ∈ fixedCuffBase)
    (t : ℝ) :
    fixedCuffProduct (cuffUnfold z hz t) =
      (⟨(z : ℂ) ^ 2, hz⟩, (fixedCuffProduct (cuffUnfold z hz 0)).2 * Circle.exp (t / 2)) :=
  cuffProduct_cuffUnfold _ _ _ _ z hz t

/-- The very same angular move compares the two exchanged banks in the second
product collar (X l.5845–5849, 5866–5869). -/
theorem exchangedCuffProduct_return (z : HalfTurnFiber)
    (hz : (z : ℂ) ^ 2 ∈ exchangedCuffBase) :
    exchangedCuffProduct (cuffUnfold z hz (2 * Real.pi)) =
      (⟨(z : ℂ) ^ 2, hz⟩, -(exchangedCuffProduct (cuffUnfold z hz 0)).2) :=
  cuffProduct_cuffUnfold_return _ _ _ _ z hz

/-- The outer and ordinary-hole collars of the actual section are disjoint
(X l.5865–5869). -/
theorem disjoint_cuffRegions : Disjoint (cuffRegion fixedCuffBase : Set Section)
    (cuffRegion exchangedCuffBase : Set Section) :=
  Set.disjoint_left.mpr fun p hf he ↦ not_lt_of_ge
    (show (5 / 4 : ℝ) ≤ ‖sectionOrbit p.val - 1‖ from hf.1.le)
    (exchangedCuffBase_bound ⟨sectionOrbit p.val, he⟩)

/-- The cut angle on the fixed collar includes the orbit phase and two turns
along the regular fibre (X l.5840–5848, 5865–5867). -/
theorem fixedCuffProduct_cutAngle (p : fixedCuffBase × Circle) :
    (((fixedCuffProduct.symm p).val.val.2 : Circle) : ℂ) =
      PantsShear.phase (p.1 : ℂ) * (p.2 : ℂ) ^ 2 := by
  change (p.1 : ℂ) / (Real.sqrt ‖(p.1 : ℂ)‖ : ℂ) ^ 2 * (p.2 : ℂ) ^ 2 = _
  rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), PantsShear.phase]

/-- The cut angle on the exchanged collar is the square of the fibre
coordinate, so each cut has the two opposite sheets (X l.5866–5869). -/
theorem exchangedCuffProduct_cutAngle (p : exchangedCuffBase × Circle) :
    (exchangedCuffProduct.symm p).val.val.2 = p.2 ^ 2 :=
  Circle.ext <| calc
    _ = (p.1 : ℂ) / (p.1 : ℂ) * (p.2 : ℂ) ^ 2 := by
      change (p.1 : ℂ) / Complex.sqrt (p.1 : ℂ) ^ 2 * (p.2 : ℂ) ^ 2 = _
      rw [halfTurnRoot_sq]
    _ = (p.2 : ℂ) ^ 2 := by
      simp [Complex.slitPlane_ne_zero (exchangedCuffBase_slit p.1)]


/-- At the cut the exchanged collar has precisely its two marked sheets
(X l.5866–5869). -/
theorem exchangedCuffProduct_cutAngle_eq_one (p : exchangedCuffBase × Circle) :
    (exchangedCuffProduct.symm p).val.val.2 = 1 ↔ p.2 = 1 ∨ p.2 = -1 := by
  rw [exchangedCuffProduct_cutAngle]
  simpa only [← Circle.coe_inj, Circle.coe_pow, Circle.coe_one, Circle.coe_neg, one_pow]
    using (sq_eq_sq_iff_eq_or_eq_neg (a := (p.2 : ℂ)) (b := (1 : ℂ)))

private theorem norm_polarPoint (c : ℂ) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (p : Circle × Ioo lo hi) :
    ‖c + (p.2.val : ℂ) * (p.1 : ℂ) - c‖ = p.2.val := by
  simp [Real.norm_of_nonneg (hlo.trans p.2.property.1.le)]

/-- Polar phase and radius on a complex annulus about a marked orbit centre. -/
def orbitAnnulusPolar (c : ℂ) {lo hi : ℝ} (hlo : 0 ≤ lo) :
    {w : ℂ // lo < ‖w - c‖ ∧ ‖w - c‖ < hi} ≃ₜ Circle × Ioo lo hi where
  toFun w :=
    (PantsShear.circlePhase (w.val - c) (norm_pos_iff.mp (hlo.trans_lt w.property.1)),
      ⟨‖w.val - c‖, w.property⟩)
  invFun p := ⟨c + (p.2.val : ℂ) * (p.1 : ℂ), by
    rw [norm_polarPoint c hlo p]
    exact p.2.property⟩
  left_inv w := Subtype.ext <| calc
    _ = c + (‖w.val - c‖ : ℂ) * ((w.val - c) / (‖w.val - c‖ : ℂ)) := rfl
    _ = c + (w.val - c) := congrArg (c + ·) <|
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hlo.trans_lt w.property.1).ne')
    _ = w.val := by abel
  right_inv p := Prod.ext (Circle.ext (by
    change (c + (p.2.val : ℂ) * (p.1 : ℂ) - c) /
      (‖c + (p.2.val : ℂ) * (p.1 : ℂ) - c‖ : ℂ) = p.1
    rw [norm_polarPoint c hlo p, add_sub_cancel_left]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (hlo.trans_lt p.2.property.1).ne')))
    (Subtype.ext (norm_polarPoint c hlo p))
  continuous_toFun :=
    let h : Continuous (fun w : {w : ℂ // lo < ‖w - c‖ ∧ ‖w - c‖ < hi} ↦ w.val - c) :=
      continuous_subtypeVal.sub continuous_const
    ((PantsShear.contDiffOn_phase.continuousOn.comp_continuous h
      (fun w ↦ norm_pos_iff.mp (hlo.trans_lt w.property.1))).subtype_mk _).prodMk
      (h.norm.subtype_mk _)
  continuous_invFun :=
    (continuous_const.add
      ((Complex.ofRealCLM.continuous.comp (continuous_subtypeVal.comp continuous_snd)).mul
        (continuous_subtypeVal.comp continuous_fst))).subtype_mk _

/-- The fixed orbit annulus gives a torus collar in the actual cable section,
with the meridian first and the regular fibre last (X l.5865–5867). -/
def fixedCuffTorus : cuffRegion fixedCuffBase ≃ₜ (Circle × Ioo (5 / 4 : ℝ) (3 / 2)) × Circle :=
  fixedCuffProduct.trans ((orbitAnnulusPolar 1 (by norm_num)).prodCongr (Homeomorph.refl Circle))

/-- The ordinary-hole annulus gives the other torus collar in the actual
section, with the same order of coordinates (X l.5866–5869). -/
def exchangedCuffTorus : cuffRegion exchangedCuffBase ≃ₜ (Circle × Ioo (0 : ℝ) (1 / 4)) × Circle :=
  exchangedCuffProduct.trans ((orbitAnnulusPolar 2 le_rfl).prodCongr (Homeomorph.refl Circle))

end ExoticS4.KnotBar.CableBar
