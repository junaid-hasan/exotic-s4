module

public import ExoticS4.Paper.Characters.Recovery
public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ConjugacyClasses

/-!
# Matching a torus-knot companion to a prescribed meridian

Write `p = 2m + 1` and fix an active eigenvalue `z` with `zᵖ = -1`
and `z² ≠ 1`. For meridian trace `t`, take `r = diag(z,z⁻¹)` and
`b = [[a,1],[-1-a²,-a]]` with `a = t / (z⁻ᵐ-zᵐ)`. The meridian
`b r⁻ᵐ` then has trace `t`. The two entries off the diagonal are both
nonzero precisely when `t² ≠ 2 + z + z⁻¹`. For a regular meridian, a
change of basis identifies the matrix itself with the prescribed one.
In an eigenbasis of `r`, the meridian and axis traces determine the
diagonal entries of `b`, and the determinant fixes the product of its
off-diagonal entries. Diagonal conjugation then identifies every pair
with the displayed model. This gives existence and uniqueness of the
companion character in X §3, following Lemma 3.1.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups

namespace ExoticS4.Characters

open SL2

variable {K : Type*} [Field K]

local notation "M₂" => Matrix (Fin 2) (Fin 2) K
local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) K
local notation:1024 "↑ₘ" g:1024 => ((g : SL₂) : M₂)

private def axis (z : K) (hz : z ≠ 0) : SL₂ :=
  ⟨!![z, 0; 0, z⁻¹], by simp [det_fin_two, hz]⟩

private def halfTurn (a : K) : SL₂ :=
  ⟨!![a, 1; -1 - a ^ 2, -a], by simp [det_fin_two]; ring⟩

private theorem axis_pow {z : K} (hz : z ≠ 0) (n : ℕ) :
    ↑ₘ(axis z hz ^ n) = !![z ^ n, 0; 0, (z ^ n)⁻¹] := by
  induction n with
  | zero => simp [one_fin_two]
  | succ n ih =>
    rw [pow_succ]
    change ↑ₘ(axis z hz ^ n) * !![z, 0; 0, z⁻¹] = _
    rw [ih, pow_succ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem halfTurn_trace (a : K) : tr (halfTurn a) = 0 := by
  simp [tr, halfTurn, trace_fin_two]

private theorem halfTurn_sq (a : K) : ↑ₘ(halfTurn a ^ 2) = -1 := by
  rw [pow_two]
  change ↑ₘ(halfTurn a) * ↑ₘ(halfTurn a) = _
  rw [coe_mul_self, halfTurn_trace, zero_smul, zero_sub]

private theorem not_scalar_of_regular {g : SL₂} (h : tr g ^ 2 ≠ 4) :
    ↑ₘg ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rintro ⟨a, ha⟩
  apply h
  have hd := g.det_coe
  rw [← ha] at hd
  have ht : tr g = 2 * a := by rw [tr, ← ha]; simp
  have ha2 : a ^ 2 = 1 := by simpa using hd
  rw [ht, mul_pow, ha2]
  ring

private def conjSL (C : GL (Fin 2) K) : SL₂ →* SL₂ :=
  SpecialLinearGroup.toGLKerEquiv.symm.toMonoidHom.comp
    (((MulAut.conj C).toMonoidHom.comp SpecialLinearGroup.toGL).codRestrict
      GeneralLinearGroup.det.ker fun g ↦ by
        change GeneralLinearGroup.det (C * SpecialLinearGroup.toGL g * C⁻¹) = 1
        simp)

private theorem conjSL_toGL (C : GL (Fin 2) K) (g : SL₂) :
    SpecialLinearGroup.toGL (conjSL C g) = C * SpecialLinearGroup.toGL g * C⁻¹ := by
  apply Units.ext
  rfl

private theorem conjSL_trace (C : GL (Fin 2) K) (g : SL₂) :
    tr (conjSL C g) = tr g := by
  change ((SpecialLinearGroup.toGL (conjSL C g)).val).trace = _
  rw [conjSL_toGL]
  exact Matrix.trace_units_conj C _

private theorem model_parameters (m : ℕ) (z t : K) (hzp : z ^ (2 * m + 1) = -1)
    (hz : z ^ 2 ≠ 1) (ht : t ^ 2 ≠ 2 + (z + z⁻¹)) :
    z ≠ 0 ∧ (z ^ m)⁻¹ - z ^ m ≠ 0 ∧ 1 + (t / ((z ^ m)⁻¹ - z ^ m)) ^ 2 ≠ 0 ∧ z - z⁻¹ ≠ 0 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hzp
  let u := z ^ m
  have hu : u ≠ 0 := pow_ne_zero m hz0
  have huz : u ^ 2 * z = -1 := by
    change (z ^ m) ^ 2 * z = -1
    rw [← pow_mul, ← pow_succ, Nat.mul_comm m 2]
    exact hzp
  have hu2 : u ^ 2 = -z⁻¹ := by apply (mul_left_inj' hz0).mp; simpa [hz0] using huz
  have hui : (u⁻¹) ^ 2 = -z := by
    simpa only [inv_pow, inv_neg, inv_inv] using congrArg Inv.inv hu2
  let d := u⁻¹ - u
  have hd2 : d ^ 2 = -(2 + (z + z⁻¹)) := by
    dsimp [d]
    rw [sub_sq, hui, hu2]
    field_simp
    ring
  have hd : d ≠ 0 := by
    intro h
    have hueq : u⁻¹ = u := sub_eq_zero.mp h
    have h1 : u ^ 2 = 1 := by
      simpa only [pow_two, hueq] using inv_mul_cancel₀ hu
    rw [h1, one_mul] at huz
    exact hz (by rw [huz]; norm_num)
  let a := t / d
  have ha : 1 + a ^ 2 ≠ 0 := by
    intro he
    apply ht
    have had : a * d = t := div_mul_cancel₀ _ hd
    rw [← had, mul_pow, ← neg_neg (2 + (z + z⁻¹)), ← hd2]
    linear_combination d ^ 2 * he
  have hzz : z - z⁻¹ ≠ 0 := by
    intro h
    exact hz (by simpa only [pow_two, ← sub_eq_zero.mp h] using mul_inv_cancel₀ hz0)
  exact ⟨hz0, hd, ha, hzz⟩

private theorem model_pair (m : ℕ) (z t : K) (hzp : z ^ (2 * m + 1) = -1)
    (hz : z ^ 2 ≠ 1) (ht : t ^ 2 ≠ 2 + (z + z⁻¹)) :
    ∃ r b : SL₂, r ^ (2 * m + 1) = b ^ 2 ∧ tr b = 0 ∧ tr r = z + z⁻¹ ∧
      tr (b * (r ^ m)⁻¹) = t ∧ tr (r * b * r⁻¹ * b⁻¹) ≠ 2 := by
  obtain ⟨hz0, hd, ha, hzz⟩ := model_parameters m z t hzp hz ht
  let u := z ^ m
  let d := u⁻¹ - u
  let a := t / d
  let r := axis z hz0
  let b := halfTurn a
  refine ⟨r, b, Subtype.ext ?_, halfTurn_trace a, ?_, ?_, ?_⟩
  · rw [axis_pow, hzp, halfTurn_sq]
    simp [one_fin_two]
  · simp [r, axis, tr, trace_fin_two]
  · rw [tr_mul_inv, halfTurn_trace, zero_mul, zero_sub]
    change -(↑ₘb * ↑ₘ(axis z hz0 ^ m)).trace = t
    rw [axis_pow]
    simp only [b, halfTurn, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
      cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, add_zero, zero_add,
      neg_mul]
    change -(a * u + -(a * u⁻¹)) = t
    calc
      _ = a * d := by dsimp [d]; ring
      _ = t := div_mul_cancel₀ _ hd
  · have htrb : tr (r * b) = a * (z - z⁻¹) := by
      change (!![z, 0; 0, z⁻¹] * !![a, 1; -1 - a ^ 2, -a] : M₂).trace = _
      simp [trace_fin_two]
      ring
    have htr : tr r = z + z⁻¹ := by simp [r, axis, tr, trace_fin_two]
    rw [trace_commutator, htr, halfTurn_trace, htrb]
    intro he
    apply (mul_ne_zero (pow_ne_zero 2 hzz) ha)
    have hi : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    linear_combination he - 4 * hi

/-- In the active component with axis eigenvalues `z,z⁻¹`, a prescribed
regular meridian `W` is attained by an irreducible companion pair whenever
`(tr W)² ≠ 2 + z + z⁻¹`. The equality `b = W rᵐ` matches the matrix itself. -/
theorem exists_companion_pair_of_regular_meridian (m : ℕ) (z : K) (W : SL₂)
    (hzp : z ^ (2 * m + 1) = -1) (hz : z ^ 2 ≠ 1)
    (hreg : tr W ^ 2 ≠ 4) (hexc : tr W ^ 2 ≠ 2 + (z + z⁻¹)) :
    ∃ r b : SL₂, r ^ (2 * m + 1) = b ^ 2 ∧ ↑ₘ(b ^ 2) = -1 ∧ tr r = z + z⁻¹ ∧
      b = W * r ^ m ∧ ¬ IsReduciblePair ↑ₘr ↑ₘb := by
  obtain ⟨r, b, hrel, hb, hr, hw, hcomm⟩ := model_pair m z (tr W) hzp hz hexc
  let w := b * (r ^ m)⁻¹
  have hrg : tr w ^ 2 ≠ 4 := hw ▸ hreg
  obtain ⟨C, hC⟩ := isConj_iff.mp ((TauCeti.isConj_iff_of_notMem_range_scalar
    (g := SpecialLinearGroup.toGL w) (h := SpecialLinearGroup.toGL W)
    (not_scalar_of_regular hrg) (not_scalar_of_regular hreg)).mpr ⟨hw, by simp⟩)
  have hwC : conjSL C w = W := SpecialLinearGroup.toGL_injective ((conjSL_toGL C w).trans hC)
  refine ⟨conjSL C r, conjSL C b, by simpa using congrArg (conjSL C) hrel, ?_,
    (conjSL_trace C r).trans hr, ?_, not_isReduciblePair_of_trace_commutator ?_⟩
  · rw [pow_two]
    change ↑ₘ(conjSL C b) * ↑ₘ(conjSL C b) = _
    rw [coe_mul_self, conjSL_trace, hb, zero_smul, zero_sub]
  · rw [← hwC, ← map_pow, ← map_mul]
    simp [w]
  · simpa only [← map_inv, ← map_mul, conjSL_trace] using hcomm

/-- In the regular meridian locus the exceptional trace equation excludes
at most two values, counted without multiplicity. -/
theorem exists_companion_exceptional_traces (z : K) :
    ∃ E : Finset K, E.card ≤ 2 ∧ ∀ t : K, t ∈ E ↔ t ^ 2 = 2 + (z + z⁻¹) := by
  classical
  let c := 2 + (z + z⁻¹)
  let P := Polynomial.X ^ 2 - Polynomial.C c
  refine ⟨P.roots.toFinset, P.roots.toFinset_card_le.trans
    (Polynomial.card_roots_X_pow_sub_C (by decide : 0 < 2) c), fun t ↦ ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by decide) c)]
  simp [Polynomial.IsRoot, c, sub_eq_zero]

/-- The torus-knot presentation used by `KnotBarSphere.companion₁` and
`KnotBarSphere.companion₂`. Generator zero is `b`, generator one is `r`. -/
abbrev CompanionPresentation (p : ℕ) :=
  PresentedGroup ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ p)⁻¹} : Set (FreeGroup (Fin 2)))

/-- The oriented companion meridian `b r^{-(p-1)/2}` from (3.1). -/
def companionMeridian (p : ℕ) : CompanionPresentation p :=
  PresentedGroup.of 0 * (PresentedGroup.of 1 ^ ((p - 1) / 2))⁻¹

/-- The preferred longitude from `f = λ μ^{2p}`, with `f = b²`. -/
def companionLongitude (p : ℕ) : CompanionPresentation p :=
  PresentedGroup.of 0 ^ 2 * (companionMeridian p ^ (2 * p))⁻¹

private theorem active_axis_regular {z : K} {p : ℕ} (hzp : z ^ p = -1) (hz : z ≠ -1) :
    z ^ 2 ≠ 1 := by
  intro he
  rcases sq_eq_one_iff.mp he with hz1 | hneg
  · exact hz (hz1.trans (by simpa only [hz1, one_pow] using hzp))
  · exact hz hneg

/-- For every admissible axis eigenvalue and every regular meridian away from
the exceptional trace equation, the actual companion presentation has an
irreducible representation with the prescribed meridian and active marker. -/
theorem exists_companion_representation_of_regular_meridian {p : ℕ} (hodd : Odd p)
    {z : K} (hzp : z ^ p = -1) (hz : z ≠ -1) (W : SL₂)
    (hreg : tr W ^ 2 ≠ 4) (hexc : tr W ^ 2 ≠ 2 + (z + z⁻¹)) :
    ∃ ρ : CompanionPresentation p →* SL₂,
      ρ (companionMeridian p) = W ∧ tr (ρ (PresentedGroup.of 1)) = z + z⁻¹ ∧
      ↑ₘ(ρ (PresentedGroup.of 0) ^ 2) = -1 ∧ ↑ₘ(ρ (companionLongitude p)) = -↑ₘ((W ^ (2 * p))⁻¹) ∧
      ¬ IsReduciblePair ↑ₘ(ρ (PresentedGroup.of 1)) ↑ₘ(ρ (PresentedGroup.of 0)) := by
  obtain ⟨m, hp⟩ := hodd
  have hhalf : (p - 1) / 2 = m := by omega
  obtain ⟨r, b, hrb, hb, hr, hw, hi⟩ := exists_companion_pair_of_regular_meridian m z W
    (hp ▸ hzp) (active_axis_regular hzp hz) hreg hexc
  let g : Fin 2 → SL₂ := ![b, r]
  have hrel : ∀ s ∈ ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ p)⁻¹} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift g s = 1 := by
    rintro _ ⟨⟩
    simp [g, hp, hrb]
  let ρ := PresentedGroup.toGroup hrel
  have hμ : ρ (companionMeridian p) = W := by simp [ρ, companionMeridian, g, hhalf, hw]
  refine ⟨ρ, hμ, ?_, ?_, ?_, ?_⟩
  · simpa [ρ, g] using hr
  · simpa [ρ, g] using hb
  · simp only [companionLongitude, map_mul, map_inv, map_pow, hμ]
    have hgen : ρ (PresentedGroup.of 0) = b := by simp [ρ, g]
    rw [hgen]
    change ↑ₘ(b ^ 2) * ↑ₘ((W ^ (2 * p))⁻¹) = _
    rw [hb, neg_one_mul]
  · simpa [ρ, g] using hi

private theorem conjSL_mul (C D : GL (Fin 2) K) (x : SL₂) :
    conjSL (C * D) x = conjSL C (conjSL D x) := by
  apply SpecialLinearGroup.toGL_injective
  simp [conjSL_toGL, mul_assoc]

private theorem conjSL_inv_cancel (C : GL (Fin 2) K) (x : SL₂) :
    conjSL C⁻¹ (conjSL C x) = x := by
  apply SpecialLinearGroup.toGL_injective
  simp [conjSL_toGL, mul_assoc]

private theorem normalize_halfTurn (m : ℕ) {z t : K} (hz0 : z ≠ 0)
    (hd : (z ^ m)⁻¹ - z ^ m ≠ 0) (ha : 1 + (t / ((z ^ m)⁻¹ - z ^ m)) ^ 2 ≠ 0)
    (B : SL₂) (hB : tr B = 0) (hw : tr (B * (axis z hz0 ^ m)⁻¹) = t) :
    ∃ S : GL (Fin 2) K, conjSL S (axis z hz0) = axis z hz0 ∧
      conjSL S (halfTurn (t / ((z ^ m)⁻¹ - z ^ m))) = B := by
  let a := t / ((z ^ m)⁻¹ - z ^ m)
  have h11 : B 1 1 = -B 0 0 := by
    rw [tr, trace_fin_two] at hB
    linear_combination hB
  have h00 : B 0 0 = a := by
    apply (eq_div_iff hd).2
    rw [tr_mul_inv, hB, zero_mul, zero_sub] at hw
    change -(↑ₘB * ↑ₘ(axis z hz0 ^ m)).trace = t at hw
    rw [axis_pow] at hw
    simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero,
      cons_val_one, cons_val_fin_one, mul_zero, add_zero, zero_add, h11] at hw
    linear_combination hw
  rw [h00] at h11
  have hp := B.det_coe
  rw [det_fin_two, h00, h11] at hp
  have h10 : B 0 1 * B 1 0 = -1 - a ^ 2 := by linear_combination -hp
  have hu : B 0 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h10
    exact ha (by linear_combination h10)
  let S := GeneralLinearGroup.mkOfDetNeZero (!![B 0 1, 0; 0, 1] : M₂)
    (by simpa [det_fin_two] using hu)
  refine ⟨S, ?_, ?_⟩
  · apply SpecialLinearGroup.toGL_injective
    rw [conjSL_toGL, mul_inv_eq_iff_eq_mul]
    apply Units.ext
    change !![B 0 1, 0; 0, 1] * !![z, 0; 0, z⁻¹] = !![z, 0; 0, z⁻¹] * !![B 0 1, 0; 0, 1]
    simp [mul_comm]
  · apply SpecialLinearGroup.toGL_injective
    rw [conjSL_toGL, mul_inv_eq_iff_eq_mul]
    apply Units.ext
    change !![B 0 1, 0; 0, 1] * !![a, 1; -1 - a ^ 2, -a] = ↑ₘB * !![B 0 1, 0; 0, 1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11, mul_comm, h10]

private theorem conjugate_model (m : ℕ) {z t : K} (hz0 : z ≠ 0) (hz : z - z⁻¹ ≠ 0)
    (hd : (z ^ m)⁻¹ - z ^ m ≠ 0) (ha : 1 + (t / ((z ^ m)⁻¹ - z ^ m)) ^ 2 ≠ 0)
    (r b : SL₂) (hr : tr r = z + z⁻¹) (hb : tr b = 0) (hw : tr (b * (r ^ m)⁻¹) = t) :
    ∃ C : GL (Fin 2) K, conjSL C r = axis z hz0 ∧
      conjSL C b = halfTurn (t / ((z ^ m)⁻¹ - z ^ m)) := by
  have haxis : tr (axis z hz0) = z + z⁻¹ := by simp [tr, axis, trace_fin_two]
  have hreg : (z + z⁻¹) ^ 2 ≠ 4 := by
    intro he
    exact (pow_ne_zero 2 hz) (by linear_combination he - 4 * (mul_inv_cancel₀ hz0))
  obtain ⟨Q, hQ⟩ := isConj_iff.mp ((TauCeti.isConj_iff_of_notMem_range_scalar
    (g := SpecialLinearGroup.toGL r) (h := SpecialLinearGroup.toGL (axis z hz0))
    (not_scalar_of_regular (hr ▸ hreg)) (not_scalar_of_regular (haxis ▸ hreg))).mpr
      ⟨hr.trans haxis.symm, by simp⟩)
  have hQr : conjSL Q r = axis z hz0 :=
    SpecialLinearGroup.toGL_injective ((conjSL_toGL Q r).trans hQ)
  have hw' : tr (conjSL Q b * (axis z hz0 ^ m)⁻¹) = t := by
    rw [← hQr, ← map_pow, ← map_inv, ← map_mul, conjSL_trace, hw]
  obtain ⟨S, hSr, hSb⟩ := normalize_halfTurn m hz0 hd ha (conjSL Q b)
    ((conjSL_trace Q b).trans hb) hw'
  refine ⟨S⁻¹ * Q, ?_, ?_⟩
  · rw [conjSL_mul, hQr, ← hSr, conjSL_inv_cancel, hSr]
  · rw [conjSL_mul, ← hSb, conjSL_inv_cancel]

private theorem trace_zero_of_sq_neg_one (b : SL₂) (h : ↑ₘ(b ^ 2) = -1) : tr b = 0 := by
  rw [pow_two] at h
  change ↑ₘb * ↑ₘb = -1 at h
  have he := coe_mul_self b
  rw [h] at he
  have hsv : tr b • ↑ₘb = 0 := by
    have := sub_eq_iff_eq_add.mp he.symm
    simpa using this
  apply (smul_eq_zero.mp hsv).resolve_right
  intro hzero
  have hd := b.det_coe
  rw [hzero, det_zero] at hd
  exact zero_ne_one hd

/-- Two active representations with the same axis trace and meridian trace
away from the exceptional equation are simultaneously conjugate over the
ground field. Consequently their characters agree on every companion word. -/
theorem companion_representations_conjugate {p : ℕ} (hodd : Odd p) {z t : K}
    (hzp : z ^ p = -1) (hz : z ≠ -1) (hexc : t ^ 2 ≠ 2 + (z + z⁻¹))
    (ρ σ : CompanionPresentation p →* SL₂)
    (hρb : ↑ₘ(ρ (PresentedGroup.of 0) ^ 2) = -1) (hσb : ↑ₘ(σ (PresentedGroup.of 0) ^ 2) = -1)
    (hρr : tr (ρ (PresentedGroup.of 1)) = z + z⁻¹) (hσr : tr (σ (PresentedGroup.of 1)) = z + z⁻¹)
    (hρμ : tr (ρ (companionMeridian p)) = t) (hσμ : tr (σ (companionMeridian p)) = t) :
    ∃ C : GL (Fin 2) K, ∀ x, C * SpecialLinearGroup.toGL (ρ x) * C⁻¹ =
      SpecialLinearGroup.toGL (σ x) := by
  obtain ⟨m, hm⟩ := hodd
  have hhalf : (p - 1) / 2 = m := by omega
  obtain ⟨hz0, hd, ha, hzz⟩ := model_parameters m z t (hm ▸ hzp) (active_axis_regular hzp hz) hexc
  simp only [companionMeridian, map_mul, map_inv, map_pow, hhalf] at hρμ hσμ
  obtain ⟨A, hAr, hAb⟩ := conjugate_model m hz0 hzz hd ha _ _ hρr
    (trace_zero_of_sq_neg_one _ hρb) hρμ
  obtain ⟨B, hBr, hBb⟩ := conjugate_model m hz0 hzz hd ha _ _ hσr
    (trace_zero_of_sq_neg_one _ hσb) hσμ
  have he : (conjSL A).comp ρ = (conjSL B).comp σ := by
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · exact hAb.trans hBb.symm
    · exact hAr.trans hBr.symm
  refine ⟨B⁻¹ * A, fun x ↦ ?_⟩
  rw [← conjSL_toGL, conjSL_mul]
  have hx : conjSL A (ρ x) = conjSL B (σ x) := DFunLike.congr_fun he x
  rw [hx, conjSL_inv_cancel]

end ExoticS4.Characters
