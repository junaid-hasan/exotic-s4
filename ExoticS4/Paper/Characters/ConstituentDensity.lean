module

public import ExoticS4.Paper.Handles.ConstantCuffDensity
public import ExoticS4.Paper.Characters.CompanionSignGluing
public import ExoticS4.Paper.Characters.DoubleTwistGenericRepresentation

/-! # Density witnesses on the constituents of the matched bars (X l.1195–1207) -/

@[expose] public section

namespace ExoticS4.Characters

open SL2 Matrix KnotBar.Satellite

variable {K : Type*} [Field K] [IsAlgClosed K]
variable {F : Type*} [Field F] [Algebra F K]
variable {G : Type*} [Group G]

local notation "SL₂" => SpecialLinearGroup (Fin 2) K

/-- Polynomial density in the form consumed by the constituent field of the
matched pin (X l.1156–1157, 1195–1207). -/
def ConstituentDense (ρ : G →* SL₂) : Prop :=
  ∀ P : MvPolynomial (Fin 2 × Fin 2) K,
    (∀ g, MvPolynomial.eval (fun ij => (ρ g).val ij.1 ij.2) P = 0) →
    ∀ a : SL₂, MvPolynomial.eval (fun ij => a.val ij.1 ij.2) P = 0

/-- Two words with the trace and irreducibility witnesses suffice for the
whole constituent (X l.1195–1207). -/
theorem ConstituentDense.of_pair (ρ : G →* SL₂) (u v : G)
    (hirr : ¬ IsReduciblePair (ρ u).val (ρ v).val)
    (hu : Transcendental F (tr (ρ u) ^ 2)) (hv : tr (ρ v) ≠ 0) :
    ConstituentDense ρ := by
  have hsub : Subgroup.closure {ρ u, ρ v} ≤ ρ.range :=
    (Subgroup.closure_le _).mpr (Set.insert_subset ⟨u, rfl⟩ (Set.singleton_subset_iff.mpr ⟨v, rfl⟩))
  intro P hp
  exact Handles.zariski_dense_of_transcendental_nonzero _ _ hirr hu hv P
    (fun g hg => (hsub hg).elim fun w hw => hw ▸ hp w)

/-- On the signed link side any two filled-group words with the generic
meridian traces and nontrivial commutator test give density. The commutator
has trivial sign even when the two individual meridians change sign
(X l.1200–1202). -/
theorem signTwist_constituentDense (ρ : G →* SL₂) (χ : G →* ℤˣ) (u v : G)
    (hu : Transcendental F (tr (ρ u) ^ 2)) (hv : tr (ρ v) ≠ 0)
    (hc : tr (ρ (u * v * u⁻¹ * v⁻¹)) ≠ 2) : ConstituentDense (signTwist χ ρ) := by
  have hs : χ (u * v * u⁻¹ * v⁻¹) = 1 := by simp [mul_comm, mul_left_comm]
  apply ConstituentDense.of_pair (F := F) _ u v
  · apply not_isReduciblePair_of_trace_commutator
    simpa only [← map_inv, ← map_mul, signTwist_positive χ ρ hs] using hc
  · rwa [signTwist_trace_sq]
  · intro hz
    have := signTwist_trace_sq χ ρ v
    exact (pow_ne_zero 2 hv) (by simpa [hz] using this.symm)

omit [IsAlgClosed K] in
private theorem axis_trace_ne_zero {z : K} {p : ℕ} (hp : Odd p)
    (hzp : z ^ p = -1) (hn : (2 : K) ≠ 0) : z + z⁻¹ ≠ 0 := by
  intro h
  have hz : z ≠ 0 := by rintro rfl; simp [zero_pow hp.pos.ne'] at hzp
  have hsq : z ^ 2 = -1 := by
    have hh := congrArg (· * z) h
    rw [add_mul, inv_mul_cancel₀ hz, zero_mul] at hh
    linear_combination hh
  have hbad : (-1 : K) = 1 := calc
    _ = (z ^ 2) ^ p := by rw [hsq, hp.neg_one_pow]
    _ = (z ^ p) ^ 2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ = 1 := by simp [hzp]
  exact hn (by linear_combination -hbad)

/-- On the companion use the meridian and the axis as the two nonzero-trace
words. A common eigenline for these would also be a common eigenline for
the axis and the original half-turn. This proves density for the actual
companion presentation in both prescribed characteristics (X l.1201–1204). -/
theorem companion_constituentDense {p : ℕ} (hp : Odd p) {z : K} (hzp : z ^ p = -1)
    (hn : (2 : K) ≠ 0) (ρ : CompanionPresentation p →* SL₂)
    (hμ : Transcendental F (tr (ρ (companionMeridian p)) ^ 2))
    (hr : tr (ρ (PresentedGroup.of 1)) = z + z⁻¹)
    (hirr : ¬ IsReduciblePair (ρ (PresentedGroup.of 1)).val (ρ (PresentedGroup.of 0)).val) :
    ConstituentDense ρ := by
  apply ConstituentDense.of_pair (F := F) _ (companionMeridian p) (PresentedGroup.of 1) _ hμ
    (hr ▸ axis_trace_ne_zero hp hzp hn)
  rintro ⟨v, hv, ⟨a, ha⟩, b, hb⟩
  let r := ρ (PresentedGroup.of 1)
  have hpow (n : ℕ) : ((r ^ n : SL₂) : Matrix (Fin 2) (Fin 2) K) *ᵥ v = b ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      change (r.val ^ n * r.val) *ᵥ v = _
      change (r.val ^ n) *ᵥ v = _ at ih
      change r.val *ᵥ v = _ at hb
      rw [← Matrix.mulVec_mulVec, hb,
        Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have hword : ρ (PresentedGroup.of 0) = ρ (companionMeridian p) * r ^ ((p - 1) / 2) := by
    simp [r, companionMeridian]
  apply hirr
  refine ⟨v, hv, ⟨b, hb⟩, b ^ ((p - 1) / 2) * a, ?_⟩
  rw [hword]
  change ((ρ (companionMeridian p)).val * (r ^ _).val) *ᵥ v = _
  rw [← Matrix.mulVec_mulVec, hpow, Matrix.mulVec_smul, ha,
    smul_smul]

/-- A generic meridian supplies the regularity and exceptional-trace exclusions
as well as the density witness for the realized companion representation
(X l.1195–1207). -/
theorem exists_dense_companion {p : ℕ} (hp : Odd p) {z : K}
    (hzp : z ^ p = -1) (hz : z ≠ -1) (hn : (2 : K) ≠ 0) (W : SL₂)
    (hW : Transcendental F (tr W ^ 2)) :
    ∃ ρ : CompanionPresentation p →* SL₂, ρ (companionMeridian p) = W ∧
      tr (ρ (PresentedGroup.of 1)) = z + z⁻¹ ∧
      (ρ (companionLongitude p)).val = -((W ^ (2 * p))⁻¹).val ∧ ConstituentDense ρ := by
  have halg : IsAlgebraic F z := IsAlgebraic.of_pow hp.pos
    (hzp ▸ (isAlgebraic_one (R := F) (A := K)).neg)
  obtain ⟨ρ, hμ, hr, _, hl, hi⟩ := exists_companion_representation_of_regular_meridian hp hzp hz W
    (fun e => hW (e ▸ isAlgebraic_natCast 4))
    (fun e => hW (e ▸ (isAlgebraic_natCast 2).add (halg.add halg.inv)))
  exact ⟨ρ, hμ, hr, hl, companion_constituentDense hp hzp hn ρ (hμ ▸ hW) hr hi⟩

private theorem dense_signed_projection {Q : Type*} [Group Q] (q : G →* Q)
    (hq : Function.Surjective q) (τ : Q →* SL₂) (χ : G →* ℤˣ) (u v : Q)
    (hu : Transcendental F (tr (τ u) ^ 2)) (hv : tr (τ v) ≠ 0)
    (hc : tr (τ (u * v * u⁻¹ * v⁻¹)) ≠ 2) : ConstituentDense (signTwist χ (τ.comp q)) := by
  obtain ⟨a, rfl⟩ := hq u
  obtain ⟨b, rfl⟩ := hq v
  apply signTwist_constituentDense (F := F) (τ.comp q) χ a b hu hv
  simpa only [MonoidHom.comp_apply, map_mul, map_inv] using hc

/-- A single active satellite representation realizes both dense restrictions.
The test words may be chosen directly in the filled group since the slope
projection is surjective (X l.1195–1204). -/
theorem exists_active_satellite_dense_restrictions (mJ lJ : G) {p : ℕ} (hp : Odd p)
    (χ : G →* ℤˣ) (hm : χ mJ = -1) (hl : χ lJ = 1) (τ : TwistSlopeGroup mJ lJ p →* SL₂)
    {z : K} (hzp : z ^ p = -1) (hz : z ≠ -1) (hn : (2 : K) ≠ 0)
    (hW : Transcendental F (tr (τ (twistSlopeProjection mJ lJ p lJ)) ^ 2))
    (u v : TwistSlopeGroup mJ lJ p) (hu : Transcendental F (tr (τ u) ^ 2))
    (hv : tr (τ v) ≠ 0) (hc : tr (τ (u * v * u⁻¹ * v⁻¹)) ≠ 2) :
    ∃ σ : ActiveSatellite mJ lJ p →* SL₂,
      let iL := link mJ lJ (companionMeridian p) (companionLongitude p)
      let iT := companion mJ lJ (companionMeridian p) (companionLongitude p)
      σ.comp iL = signTwist χ (τ.comp (twistSlopeProjection mJ lJ p)) ∧
        tr (σ (iT (PresentedGroup.of 1))) = z + z⁻¹ ∧
        ConstituentDense (σ.comp iL) ∧ ConstituentDense (σ.comp iT) := by
  have ha : IsAlgebraic F z := IsAlgebraic.of_pow hp.pos
    (hzp ▸ (isAlgebraic_one (R := F) (A := K)).neg)
  obtain ⟨σ, hL, β, hT, hμ, hr, _, hi⟩ :=
    exists_active_satellite_of_twist_filling mJ lJ hp χ hm hl τ hzp hz
      (fun e => hW (e ▸ isAlgebraic_natCast 4))
      (fun e => hW (e ▸ (isAlgebraic_natCast 2).add (ha.add ha.inv)))
  refine ⟨σ, hL, ?_, ?_, ?_⟩
  · exact (congrArg tr (DFunLike.congr_fun hT (PresentedGroup.of 1))).trans hr
  · rw [hL]
    exact dense_signed_projection (twistSlopeProjection mJ lJ p) (QuotientGroup.mk'_surjective _)
      τ χ u v hu hv hc
  · rw [hT]
    exact companion_constituentDense hp hzp hn β (hμ ▸ hW) hr hi

/-- The generic double-twist construction gives a dense pair at any prescribed
transcendental word trace. This supplies the filled-knot witnesses before
undoing the sign on the link side (X l.1200–1202). -/
theorem exists_dense_doubleTwist [IsAlgClosed F] [CharZero F] {n : ℤ} (hn : 5 ≤ n.natAbs)
    {s : K} (hs : Transcendental F s) :
    ∃ u v : SL₂, tr u = tr v ∧ tr (DoubleTwist.w u v) = s ∧
      DoubleTwist.w u v ^ n * u * (DoubleTwist.w u v ^ n)⁻¹ = v ∧
      tr (u * v * u⁻¹ * v⁻¹) ≠ 2 ∧ Transcendental F (tr u ^ 2) ∧
      ConstituentDense (FreeGroup.lift ![u, v]) := by
  obtain ⟨u, v, huv, hw, hrel, hc, ht, _⟩ :=
    DoubleTwist.exists_generic_peripheral_representation hn hs
  refine ⟨u, v, huv, hw, hrel, hc, ht, ?_⟩
  apply ConstituentDense.of_pair (F := F) _ (FreeGroup.of 0) (FreeGroup.of 1)
  · simpa using not_isReduciblePair_of_trace_commutator hc
  · simpa using ht
  · simpa [← huv] using
      (fun hz => ht.ne_zero (by simp [hz]) : tr u ≠ 0)

end ExoticS4.Characters
