import ExoticS4.Paper.Manifold.FourPlatCrossingCircleWord
import ExoticS4.Paper.Manifold.FourPlatCrossingSliceTransport

/-!
# The crossing circle after angular untwisting

The angular untwisting `slicePlanarAuto h` rotates the point `w` of a horizontal slice by the angle
`-4π · smoothTransition (4 · sliceTurnParam h w - 1)`. It is the identity on the closed disk
`normSq w ≤ h / 2 + 3 / 8` (rotation by `-4π`) and outside the open annulus
`normSq w < h / 2 + 7 / 16`. The annulus is centered at `0`, while the crossing circle
`|w + 1| = 13 / 12` is centered at `-1`. Along the circle the squared radius is
`313 / 144 + (13 / 6) sin (2πt)`, so the circle crosses the annulus once inward
(for `t` in `(1 / 2, 3 / 4)`) and once outward
(for `t` in `(3 / 4, 1)`), passing through the fixed disk at `1 / 12`.

On each crossing the untwisted arc is homotopic, rel endpoints, to the original arc followed or
preceded by two circuits of the inner boundary circle `normSq w = h / 2 + 3 / 8` through the inner
crossing point: two negative circuits on the inward crossing and two positive circuits on the
outward crossing.
-/

open TauCeti Set Topology Complex
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The rotation factor of the angular untwisting at a point of the slice. -/
private def untwistRotation (h : Height) : C(Slice h, Circle) where
  toFun w := (turn (sliceTurnParam h.val w.val))⁻¹
  continuous_toFun := by
    have hc : Continuous (fun w : Slice h ↦ sliceTurnParam h.val w.val) := by
      unfold sliceTurnParam
      fun_prop
    have ht : Continuous turn := by
      unfold turn
      fun_prop
    exact (ht.comp hc).inv

private theorem untwist_val (h : Height) (w : Slice h) :
    (slicePlanarAuto h w).val = w.val * (untwistRotation h w : ℂ) := rfl

private theorem untwistRotation_eq_one (h : Height) (w : Slice h)
    (hw : normSq w.val ≤ h.val / 2 + 3 / 8 ∨ h.val / 2 + 7 / 16 ≤ normSq w.val) :
    untwistRotation h w = 1 := by
  have ht : turn (sliceTurnParam h.val w.val) = 1 := by
    rcases hw with hw | hw
    · exact turn_high (by unfold sliceTurnParam; linarith)
    · exact turn_low (by unfold sliceTurnParam; linarith)
  change (turn (sliceTurnParam h.val w.val))⁻¹ = 1
  rw [ht, inv_one]

private theorem untwist_fixed (h : Height) (w : Slice h)
    (hw : normSq w.val ≤ h.val / 2 + 3 / 8 ∨ h.val / 2 + 7 / 16 ≤ normSq w.val) :
    slicePlanarAuto h w = w := by
  apply Subtype.ext
  rw [untwist_val, untwistRotation_eq_one h w hw]
  simp

private theorem not_mem_of_normSq (h : Height) {w : ℂ} (h1 : inner h ^ 2 < normSq w)
    (h2 : normSq w < outer h ^ 2) : w ∉ strandSlice h.val := by
  rw [strandSlice_eq h]
  rintro (he | he | he | he) <;>
    · rw [he, Complex.normSq_ofReal] at h1 h2
      nlinarith

private theorem not_mem_of_annulus (h : Height) {w : ℂ} (h1 : h.val / 2 + 3 / 8 ≤ normSq w)
    (h2 : normSq w ≤ h.val / 2 + 7 / 16) : w ∉ strandSlice h.val :=
  not_mem_of_normSq h (lt_of_lt_of_le (inner_sq_lt_fixedDisk h) h1)
    (lt_of_le_of_lt h2 (fixedAnnulus_lt_outer_sq h))

/-- The circle through a point `q` of the inner boundary circle, as the map `v ↦ q v`. -/
private def aboutCircle (h : Height) (q : Slice h) (hq : normSq q.val = h.val / 2 + 3 / 8) :
    C(Circle, Slice h) where
  toFun v := ⟨q.val * v, not_mem_of_annulus h (by rw [Complex.normSq_mul, Circle.normSq_coe,
    mul_one, hq]) (by rw [Complex.normSq_mul, Circle.normSq_coe, mul_one, hq]; linarith)⟩
  continuous_toFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _

private theorem aboutCircle_one (h : Height) (q : Slice h) (hq : normSq q.val = h.val / 2 + 3 / 8) :
    aboutCircle h q hq 1 = q :=
  Subtype.ext (by change q.val * ((1 : Circle) : ℂ) = q.val; simp)

/-- One positive circuit of the inner boundary circle of the untwisting annulus, starting and
ending at the point `q` of that circle. -/
def innerCircuitAt (h : Height) (q : Slice h) (hq : normSq q.val = h.val / 2 + 3 / 8) : Path q q :=
  (Circle.expLoop.map (aboutCircle h q hq).continuous).cast (aboutCircle_one h q hq).symm
    (aboutCircle_one h q hq).symm

private def mulTime (q : I × I) : I :=
  ⟨q.1.val * q.2.val, mul_nonneg q.1.property.1 q.2.property.1,
    (mul_le_of_le_one_left q.2.property.1 q.1.property.2).trans q.2.property.2⟩

private theorem continuous_mulTime : Continuous mulTime :=
  ((continuous_subtypeVal.comp continuous_fst).mul
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

/-- The rotation factor along an inward crossing of the annulus, as a loop in the circle. -/
private def rotationLoop (h : Height) {p q : Slice h} (γ : Path p q)
    (hp : normSq p.val = h.val / 2 + 7 / 16) (hq : normSq q.val = h.val / 2 + 3 / 8) :
    Path (1 : Circle) 1 where
  toFun t := untwistRotation h (γ t)
  continuous_toFun := (untwistRotation h).continuous.comp γ.continuous
  source' := by
    rw [γ.source]
    exact untwistRotation_eq_one h p (Or.inr hp.ge)
  target' := by
    rw [γ.target]
    exact untwistRotation_eq_one h q (Or.inl hq.le)

private theorem rotationLoop_degree (h : Height) {p q : Slice h} (γ : Path p q)
    (hp : normSq p.val = h.val / 2 + 7 / 16) (hq : normSq q.val = h.val / 2 + 3 / 8) :
    Circle.degree (rotationLoop h γ hp hq) = -2 := by
  let θ : I → ℝ := fun t ↦
    -(2 * Real.pi * (2 * Real.smoothTransition (4 * sliceTurnParam h.val (γ t).val - 1)))
  have hθ : Continuous θ := by
    have hc : Continuous (fun t : I ↦ sliceTurnParam h.val (γ t).val) := by
      unfold sliceTurnParam
      have := continuous_subtypeVal.comp γ.continuous
      fun_prop
    exact (continuous_const.mul (continuous_const.mul
      (Real.smoothTransition.continuous.comp ((continuous_const.mul hc).sub continuous_const)))).neg
  refine Circle.degree_eq_of_sub_eq _ hθ (fun t ↦ ?_) ?_
  · change Circle.exp (θ t) = (turn (sliceTurnParam h.val (γ t).val))⁻¹
    rw [Circle.exp_neg]
    rfl
  · have h1 : 4 * sliceTurnParam h.val (γ 1).val - 1 = 1 := by
      rw [γ.target]; unfold sliceTurnParam; rw [hq]; ring
    have h0 : 4 * sliceTurnParam h.val (γ 0).val - 1 = 0 := by
      rw [γ.source]; unfold sliceTurnParam; rw [hp]; ring
    simp only [θ, h1, h0, Real.smoothTransition.one_of_one_le le_rfl,
      Real.smoothTransition.zero_of_nonpos le_rfl]
    push_cast
    ring

private theorem rotationLoop_homotopic (h : Height) {p q : Slice h} (γ : Path p q)
    (hp : normSq p.val = h.val / 2 + 7 / 16) (hq : normSq q.val = h.val / 2 + 3 / 8) :
    (rotationLoop h γ hp hq).Homotopic (Circle.expLoop.symm.trans Circle.expLoop.symm) := by
  have hh : Circle.fundamentalGroupMulEquiv 1
      (FundamentalGroup.fromPath (.mk (rotationLoop h γ hp hq))) =
      Circle.fundamentalGroupMulEquiv 1 (FundamentalGroup.fromPath
        (.mk (Circle.expLoop.symm.trans Circle.expLoop.symm))) := by
    rw [Circle.fundamentalGroupMulEquiv_fromPath, Circle.fundamentalGroupMulEquiv_fromPath,
      rotationLoop_degree, Circle.degree_trans, Circle.degree_symm, Circle.degree_expLoop]
    rfl
  exact Path.Homotopic.Quotient.eq.mp
    (congrArg FundamentalGroup.toPath ((Circle.fundamentalGroupMulEquiv 1).injective hh))

/-- **Inward crossing.** An arc of the closed annulus from its outer to its inner boundary circle,
after untwisting, is homotopic rel endpoints to the original arc followed by two negative circuits
of the inner boundary circle. -/
theorem untwist_inward (h : Height) {p q : Slice h} (γ : Path p q)
    (hγ : ∀ t, h.val / 2 + 3 / 8 ≤ normSq (γ t).val ∧ normSq (γ t).val ≤ h.val / 2 + 7 / 16)
    (hp : normSq p.val = h.val / 2 + 7 / 16) (hq : normSq q.val = h.val / 2 + 3 / 8) :
    ((γ.map (slicePlanarAuto h).continuous).cast (untwist_fixed h p (Or.inr hp.ge)).symm
      (untwist_fixed h q (Or.inl hq.le)).symm).Homotopic
      (γ.trans ((innerCircuitAt h q hq).symm.trans (innerCircuitAt h q hq).symm)) := by
  let u := rotationLoop h γ hp hq
  let f₀ : C(I, Slice h) := ⟨γ, γ.continuous⟩
  let f₁ : C(I, Slice h) := ⟨fun t ↦ slicePlanarAuto h (γ t),
    (slicePlanarAuto h).continuous.comp γ.continuous⟩
  let F : f₀.Homotopy f₁ :=
    { toFun := fun st ↦ ⟨(γ st.2).val * (u (mulTime st) : ℂ), not_mem_of_annulus h
        (by rw [Complex.normSq_mul, Circle.normSq_coe, mul_one]; exact (hγ st.2).1)
        (by rw [Complex.normSq_mul, Circle.normSq_coe, mul_one]; exact (hγ st.2).2)⟩
      continuous_toFun := (((continuous_subtypeVal.comp (γ.continuous.comp continuous_snd)).mul
        (continuous_subtypeVal.comp (u.continuous.comp continuous_mulTime)))).subtype_mk _
      map_zero_left := fun t ↦ by
        apply Subtype.ext
        have h0 : mulTime (0, t) = 0 := Subtype.ext (zero_mul _)
        change (γ t).val * (u (mulTime (0, t)) : ℂ) = (γ t).val
        rw [h0, u.source]
        simp
      map_one_left := fun t ↦ by
        apply Subtype.ext
        have h1 : mulTime (1, t) = t := Subtype.ext (one_mul _)
        change (γ t).val * (u (mulTime (1, t)) : ℂ) = (slicePlanarAuto h (γ t)).val
        rw [h1, untwist_val]
        rfl }
  have hp0 : p = f₀ 0 := γ.source.symm
  have hq0 : q = f₀ 1 := γ.target.symm
  have hp1 : p = f₁ 0 :=
    ((untwist_fixed h p (Or.inr hp.ge)).symm.trans (congrArg (slicePlanarAuto h) γ.source.symm))
  have hq1 : q = f₁ 1 :=
    ((untwist_fixed h q (Or.inl hq.le)).symm.trans (congrArg (slicePlanarAuto h) γ.target.symm))
  have hs := (Path.Homotopic.map_trans_evalAt F Path.id).pathCast hp0 hq1
  rw [Path.cast_trans _ _ hp0 hq0 hq1, Path.cast_trans _ _ hp0 hp1 hq1] at hs
  have e0 : (F.evalAt 0).cast hp0 hp1 = Path.refl p := by
    ext s
    change (γ 0).val * (u (mulTime (s, 0)) : ℂ) = p.val
    have h0 : mulTime (s, 0) = 0 := Subtype.ext (mul_zero _)
    rw [h0, u.source, γ.source]
    simp
  have e1 : (Path.id.map f₀.continuous).cast hp0 hq0 = γ := by
    ext t
    rfl
  have e2 : (Path.id.map f₁.continuous).cast hp1 hq1 =
      (γ.map (slicePlanarAuto h).continuous).cast (untwist_fixed h p (Or.inr hp.ge)).symm
        (untwist_fixed h q (Or.inl hq.le)).symm := by
    ext t
    rfl
  have e3 : (F.evalAt 1).cast hq0 hq1 =
      ((u.map (aboutCircle h q hq).continuous).cast (aboutCircle_one h q hq).symm
        (aboutCircle_one h q hq).symm) := by
    ext s
    change (γ 1).val * (u (mulTime (s, 1)) : ℂ) = q.val * (u s : ℂ)
    have h1 : mulTime (s, 1) = s := Subtype.ext (mul_one _)
    rw [h1, γ.target]
  rw [e0, e1, e2, e3] at hs
  have hu := (rotationLoop_homotopic h γ hp hq).map (aboutCircle h q hq)
  have hu' := hu.pathCast (aboutCircle_one h q hq).symm (aboutCircle_one h q hq).symm
  have he : ((Circle.expLoop.symm.trans Circle.expLoop.symm).map
      (aboutCircle h q hq).continuous).cast (aboutCircle_one h q hq).symm
        (aboutCircle_one h q hq).symm =
      (innerCircuitAt h q hq).symm.trans (innerCircuitAt h q hq).symm := by
    ext t
    simp only [innerCircuitAt, Path.cast_coe, Path.map_coe, Function.comp_apply,
      Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl
  rw [he] at hu'
  exact (Path.Homotopic.refl_trans _).symm.trans
    (hs.symm.trans ((Path.Homotopic.refl γ).hcomp hu'))

/-- **Outward crossing.** An arc of the closed annulus from its inner to its outer boundary circle,
after untwisting, is homotopic rel endpoints to two positive circuits of the inner boundary circle
followed by the original arc. -/
theorem untwist_outward (h : Height) {q p : Slice h} (γ : Path q p)
    (hγ : ∀ t, h.val / 2 + 3 / 8 ≤ normSq (γ t).val ∧ normSq (γ t).val ≤ h.val / 2 + 7 / 16)
    (hq : normSq q.val = h.val / 2 + 3 / 8) (hp : normSq p.val = h.val / 2 + 7 / 16) :
    ((γ.map (slicePlanarAuto h).continuous).cast (untwist_fixed h q (Or.inl hq.le)).symm
      (untwist_fixed h p (Or.inr hp.ge)).symm).Homotopic
      (((innerCircuitAt h q hq).trans (innerCircuitAt h q hq)).trans γ) := by
  have hi := (untwist_inward h γ.symm (fun t ↦ hγ (unitInterval.symm t)) hp hq).symm₂
  have hl : ((γ.symm.map (slicePlanarAuto h).continuous).cast
      (untwist_fixed h p (Or.inr hp.ge)).symm (untwist_fixed h q (Or.inl hq.le)).symm).symm =
      (γ.map (slicePlanarAuto h).continuous).cast (untwist_fixed h q (Or.inl hq.le)).symm
        (untwist_fixed h p (Or.inr hp.ge)).symm := by
    ext t
    simp only [Path.symm_apply, Path.cast_coe, Path.map_coe, Function.comp_apply,
      unitInterval.symm_symm]
  have hr : (γ.symm.trans ((innerCircuitAt h q hq).symm.trans
      (innerCircuitAt h q hq).symm)).symm =
      ((innerCircuitAt h q hq).trans (innerCircuitAt h q hq)).trans γ := by
    simp only [Path.trans_symm, Path.symm_symm]
  rw [hl, hr] at hi
  exact hi

private theorem untwist_map_trans (h : Height) {a m b : Slice h} (γ : Path a m) (γ' : Path m b)
    (ha : slicePlanarAuto h a = a) (hm : slicePlanarAuto h m = m)
    (hb : slicePlanarAuto h b = b) :
    ((γ.trans γ').map (slicePlanarAuto h).continuous).cast ha.symm hb.symm =
      ((γ.map (slicePlanarAuto h).continuous).cast ha.symm hm.symm).trans
        ((γ'.map (slicePlanarAuto h).continuous).cast hm.symm hb.symm) := by
  ext t
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
  split_ifs <;> rfl

private theorem untwist_map_fixed (h : Height) {a b : Slice h} (γ : Path a b)
    (hγ : ∀ t, normSq (γ t).val ≤ h.val / 2 + 3 / 8 ∨ h.val / 2 + 7 / 16 ≤ normSq (γ t).val)
    (ha : slicePlanarAuto h a = a) (hb : slicePlanarAuto h b = b) :
    (γ.map (slicePlanarAuto h).continuous).cast ha.symm hb.symm = γ := by
  ext t
  exact congrArg Subtype.val (untwist_fixed h (γ t) (hγ t))

/-- A path that crosses the untwisting annulus once inward and once outward, and is otherwise
outside the open annulus, is homotopic rel endpoints after untwisting to the original path with
two negative circuits of the inner boundary circle inserted after the inward crossing and two
positive circuits inserted before the outward crossing. -/
theorem untwist_inward_outward (h : Height) {a p₁ q₁ q₂ p₂ b : Slice h}
    (α : Path a p₁) (βi : Path p₁ q₁) (μ : Path q₁ q₂) (βo : Path q₂ p₂) (ε : Path p₂ b)
    (hα : ∀ t, normSq (α t).val ≤ h.val / 2 + 3 / 8 ∨ h.val / 2 + 7 / 16 ≤ normSq (α t).val)
    (hβi : ∀ t, h.val / 2 + 3 / 8 ≤ normSq (βi t).val ∧ normSq (βi t).val ≤ h.val / 2 + 7 / 16)
    (hμ : ∀ t, normSq (μ t).val ≤ h.val / 2 + 3 / 8 ∨ h.val / 2 + 7 / 16 ≤ normSq (μ t).val)
    (hβo : ∀ t, h.val / 2 + 3 / 8 ≤ normSq (βo t).val ∧ normSq (βo t).val ≤ h.val / 2 + 7 / 16)
    (hε : ∀ t, normSq (ε t).val ≤ h.val / 2 + 3 / 8 ∨ h.val / 2 + 7 / 16 ≤ normSq (ε t).val)
    (hp₁ : normSq p₁.val = h.val / 2 + 7 / 16) (hq₁ : normSq q₁.val = h.val / 2 + 3 / 8)
    (hq₂ : normSq q₂.val = h.val / 2 + 3 / 8) (hp₂ : normSq p₂.val = h.val / 2 + 7 / 16)
    (ha : slicePlanarAuto h a = a) (hb : slicePlanarAuto h b = b) :
    (((α.trans (βi.trans (μ.trans (βo.trans ε)))).map (slicePlanarAuto h).continuous).cast
      ha.symm hb.symm).Homotopic
      (α.trans ((βi.trans ((innerCircuitAt h q₁ hq₁).symm.trans
        (innerCircuitAt h q₁ hq₁).symm)).trans (μ.trans ((((innerCircuitAt h q₂ hq₂).trans
          (innerCircuitAt h q₂ hq₂)).trans βo).trans ε)))) := by
  have fp₁ := untwist_fixed h p₁ (Or.inr hp₁.ge)
  have fq₁ := untwist_fixed h q₁ (Or.inl hq₁.le)
  have fq₂ := untwist_fixed h q₂ (Or.inl hq₂.le)
  have fp₂ := untwist_fixed h p₂ (Or.inr hp₂.ge)
  rw [untwist_map_trans h α _ ha fp₁ hb, untwist_map_trans h βi _ fp₁ fq₁ hb,
    untwist_map_trans h μ _ fq₁ fq₂ hb, untwist_map_trans h βo ε fq₂ fp₂ hb,
    untwist_map_fixed h α hα ha fp₁, untwist_map_fixed h μ hμ fq₁ fq₂,
    untwist_map_fixed h ε hε fp₂ hb]
  exact (Path.Homotopic.refl α).hcomp ((untwist_inward h βi hβi hp₁ hq₁).hcomp
    ((Path.Homotopic.refl μ).hcomp ((untwist_outward h βo hβo hq₂ hp₂).hcomp
      (Path.Homotopic.refl ε))))

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
