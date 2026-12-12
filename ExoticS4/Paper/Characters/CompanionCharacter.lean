module

public import ExoticS4.Paper.Characters.FreePairConstancy
public import ExoticS4.Paper.Characters.Recovery

/-!
# Rational characters of the torus-knot companions

For `p = 2m+1`, the exceptional generator `b` and the inverse axis power
`d = r⁻ᵐ` generate the companion group, and their product is the marked meridian.
On the active locus the axis is torsion. This leaves only the squared meridian
trace to control rational squared traces on the companion (X 1289–1292).
-/

@[expose] public section

namespace ExoticS4.Characters

open SL2 KnotBar.Satellite

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

private theorem companion_pair_generates (p : ℕ) (hp : Odd p) :
    Subgroup.closure ({companionB p, (companionAxis p ^ ((p - 1) / 2))⁻¹} :
      Set (TorusKnotGroup p)) = ⊤ := by
  obtain ⟨m, rfl⟩ := hp
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm]
  let b := companionB (2 * m + 1)
  let r := companionAxis (2 * m + 1)
  let S := Subgroup.closure ({b, (r ^ m)⁻¹} : Set _)
  have hb : b ∈ S := Subgroup.subset_closure (by simp)
  have hd : (r ^ m)⁻¹ ∈ S := Subgroup.subset_closure (by simp)
  have hr : r ∈ S := by
    have he : b ^ 2 * ((r ^ m)⁻¹) ^ 2 = r := by
      rw [show b ^ 2 = r ^ (2 * m + 1) from companionB_sq_eq_axis_pow _,
        inv_pow, ← pow_mul, Nat.mul_comm m 2, pow_succ', mul_assoc, mul_inv_cancel, mul_one]
    exact he ▸ S.mul_mem (S.pow_mem hb 2) (S.pow_mem hd 2)
  apply top_unique
  rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hb
  · exact hr

variable {L E : Type*} [Field L] [Field E]

/-- Algebraic axis and meridian traces force every companion word trace to be algebraic.
The statement includes reducible representations. -/
theorem companion_trace_integral_of_axis_meridian [Algebra L E] {p : ℕ} (hp : Odd p)
    (ρ : TorusKnotGroup p →* SL₂ E)
    (ha : IsIntegral L (tr (ρ (companionAxis p))))
    (hm : IsIntegral L (tr (ρ (KnotBar.Satellite.companionMeridian p))))
    (w : TorusKnotGroup p) : IsIntegral L (tr (ρ w)) := by
  let S := integralClosure L E
  let a := companionAxis p
  let b := companionB p
  let d := (a ^ ((p - 1) / 2))⁻¹
  have ha' : tr (ρ a) ∈ S := ha
  have hpow (n : ℕ) : tr (ρ (a ^ n)) ∈ S := by
    apply trace_mem_of_mem_closure_pair ρ S (b := 1) ha' (by simp) (by simpa using ha')
    exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) n
  have hd : tr (ρ d) ∈ S := by simpa [d] using hpow ((p - 1) / 2)
  have hb : tr (ρ b) ∈ S := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    have H := tr_mul_inv (ρ b) (ρ b)
    have hsq : tr (ρ b) ^ 2 = tr (ρ (a ^ p)) + 2 := by
      rw [← companionB_sq_eq_axis_pow, map_pow]
      change tr (ρ b) ^ 2 = tr (ρ b ^ 2) + 2
      rw [pow_two (ρ b)]
      simp only [mul_inv_cancel, tr_one] at H
      linear_combination -H
    rw [hsq]
    exact S.add_mem (hpow p) (by simp)
  apply trace_mem_of_mem_closure_pair ρ S hb hd hm
  rw [show Subgroup.closure ({b, d} : Set _) = ⊤ from companion_pair_generates p hp]
  exact Subgroup.mem_top _

private theorem integral_of_square_in_constants [Algebra L E] {x : E}
    (h : x ^ 2 ∈ (algebraMap L E).range) : IsIntegral L x := by
  obtain ⟨c, hc⟩ := h
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [← hc]
  exact isIntegral_algebraMap

private theorem rational_companion_descent [Algebra L E] (f : RatFunc L →ₐ[L] E)
    {p : ℕ} (hp : Odd p) (ρ : TorusKnotGroup p →* SL₂ E)
    (ha : IsIntegral L (tr (ρ (companionAxis p))))
    (hm : IsIntegral L (tr (ρ (KnotBar.Satellite.companionMeridian p))))
    (w : TorusKnotGroup p) {q : RatFunc L} (hq : f q = tr (ρ w) ^ 2) : ∃ c, q = RatFunc.C c := by
  have hw := (companion_trace_integral_of_axis_meridian hp ρ ha hm w).pow 2
  rw [← hq] at hw
  by_contra hn
  exact RatFunc.transcendental_of_ne_C q hn
    ((isAlgebraic_algHom_iff f f.injective).mp hw.isAlgebraic)

variable [Algebra (RatFunc L) E]

/-- Two constant squared markers suffice for every rational companion squared trace,
even when the signed traces lie in an extension of the parameter field. -/
theorem companion_square_trace_constant {p : ℕ} (hp : Odd p) (ρ : TorusKnotGroup p →* SL₂ E)
    (ha : tr (ρ (companionAxis p)) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (hm : tr (ρ (KnotBar.Satellite.companionMeridian p)) ^ 2 ∈
      ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (w : TorusKnotGroup p) {q : RatFunc L} (hq : algebraMap (RatFunc L) E q = tr (ρ w) ^ 2) :
    ∃ c, q = RatFunc.C c := by
  let φ := algebraMap (RatFunc L) E
  let : Algebra L E := (φ.comp RatFunc.C).toAlgebra
  let f : RatFunc L →ₐ[L] E := { φ with commutes' := fun _ ↦ rfl }
  exact rational_companion_descent f hp ρ (integral_of_square_in_constants ha)
    (integral_of_square_in_constants hm) w hq

/-- On an active companion the axis is torsion, so the meridian is the only squared
trace whose constancy must be supplied. The conclusion includes every companion word. -/
theorem active_companion_square_trace_constant [IsAlgClosed E] {p : ℕ} (hp : Odd p)
    (ρ : TorusKnotGroup p →* SL₂ E) (hb : ((ρ (companionB p) ^ 2 : SL₂ E) :
      Matrix (Fin 2) (Fin 2) E) = -1)
    (hm : tr (ρ (KnotBar.Satellite.companionMeridian p)) ^ 2 ∈
      ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (w : TorusKnotGroup p) {q : RatFunc L} (hq : algebraMap (RatFunc L) E q = tr (ρ w) ^ 2) :
    ∃ c, q = RatFunc.C c := by
  let φ := algebraMap (RatFunc L) E
  let : Algebra L E := (φ.comp RatFunc.C).toAlgebra
  let f : RatFunc L →ₐ[L] E := { φ with commutes' := fun _ ↦ rfl }
  have ht : ρ (companionAxis p) ^ (p * 2) = 1 := by
    apply Subtype.ext
    rw [pow_mul, ← map_pow, ← companionB_sq_eq_axis_pow, map_pow,
      Matrix.SpecialLinearGroup.coe_pow, hb]
    simp
  have hpos : 0 < p * 2 := by obtain ⟨m, rfl⟩ := hp; omega
  exact rational_companion_descent f hp ρ
    (IsIntegral.tower_top (isIntegral_tr_of_pow_eq_one hpos ht))
    (integral_of_square_in_constants hm) w hq

/-- On the three concrete satellite bars, active companions introduce no further
character inputs once the two link characters and the marked free-pair coordinates
are constant. The companion meridian is the gluing circle from the link. -/
theorem satellite_external_family_constant_of_active_companions
    {L E : Type} [Field L] [Field E] [IsAlgClosed E] [Algebra (RatFunc L) E]
    (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) :
    let B := satelliteBarGroups p₁ p₂ hp₁ hp₂
    ∀ (ρ : ∀ i, B.H i →* SL₂ E) (q : ∀ i, ExternalWord B i → RatFunc L) (t : Fin 4 → E),
      (∀ i w, algebraMap (RatFunc L) E (q i w) = tr (ρ i w.eval) ^ 2) →
      PolygonMatched B (fun i u ↦ tr (ρ i u) ^ 2) t →
      (∀ i, ∀ u ∈ ({B.selfA i, B.selfB i, B.selfA i * B.selfB i} : Set (B.H i)),
        tr (ρ i u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range) →
      ((ρ 0 (B.incl 0 2 (companionB p₁)) ^ 2 : SL₂ E) : Matrix (Fin 2) (Fin 2) E) = -1 →
      ((ρ 1 (B.incl 1 2 (companionB p₂)) ^ 2 : SL₂ E) : Matrix (Fin 2) (Fin 2) E) = -1 →
      (∀ (i : Fin 2) (u : B.piece i.castSucc 1), ∃ c, q i.castSucc (.piece 1 u) = RatFunc.C c) →
      ∀ i w, ∃ c, q i w = RatFunc.C c := by
  intro B ρ q t hq hm htr hb₁ hb₂ hlink
  have hmer (i : Fin 2) : tr (ρ i.castSucc (B.gluingMeridian i)) ^ 2 ∈
      ((algebraMap (RatFunc L) E).comp RatFunc.C).range := by
    obtain ⟨g, hg⟩ := (B.gluingMeridian_mem i).1
    obtain ⟨c, hc⟩ := hlink i g
    refine ⟨c, ?_⟩
    change algebraMap (RatFunc L) E (RatFunc.C c) = _
    rw [← hc, hq, ← hg]
    rfl
  have H (p : ℕ) (hp : Odd p) (σ : SatelliteBarGroup p →* SL₂ E)
      (hb : ((σ (satelliteKnotIncl p (satelliteCompanionHom p (companionB p))) ^ 2 : SL₂ E) :
        Matrix (Fin 2) (Fin 2) E) = -1)
      (hμ : tr (σ (satelliteKnotIncl p (satelliteGluingMeridian p))) ^ 2 ∈
        ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
      (w : TorusKnotGroup p) {s : RatFunc L}
      (hs : algebraMap (RatFunc L) E s =
        tr (σ (satelliteKnotIncl p (satelliteCompanionHom p w))) ^ 2) : ∃ c, s = RatFunc.C c := by
    rw [satelliteGluingMeridian_eq_companion] at hμ
    exact active_companion_square_trace_constant hp
      ((σ.comp (satelliteKnotIncl p)).comp (satelliteCompanionHom p)) hb hμ w hs
  apply satellite_external_family_constant p₁ p₂ hp₁ hp₂ ρ q t hq hm htr
  intro i j
  fin_cases j
  · exact hlink i
  · intro w
    fin_cases i
    · exact H p₁ hp₁ (ρ 0) hb₁ (hmer 0) w (hq 0 (.piece 2 w))
    · exact H p₂ hp₂ (ρ 1) hb₂ (hmer 1) w (hq 1 (.piece 2 w))

end ExoticS4.Characters
