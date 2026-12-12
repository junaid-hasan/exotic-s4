module

public import ExoticS4.Paper.MatchedPin
public import ExoticS4.Paper.Characters.Recovery

/-! # Irreducibility of the oriented cuff pair at a narrow pin -/

@[expose] public section

namespace ExoticS4

open Matrix

private theorem cuff_eigenratio {K : Type} [Field K]
    (g : SpecialLinearGroup (Fin 2) K) {x : Fin 2 → K} {z : K}
    (hx : x ≠ 0) (hz : g.val *ᵥ x = z • x) :
    z ^ 2 ≠ 0 ∧ z ^ 2 + (z ^ 2)⁻¹ = g.val.trace ^ 2 - 2 := by
  have hg := Characters.eigenvalue_sq g hx hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hg
  have ht : g.val.trace = z + z⁻¹ := by
    apply mul_right_cancel₀ hz0
    rw [add_mul, inv_mul_cancel₀ hz0]
    linear_combination -hg
  refine ⟨pow_ne_zero _ hz0, ?_⟩
  rw [ht]
  field_simp
  ring

/-- At the matched pin, the eigenvalue-ratio independence of a narrow
marking excludes a common invariant line for its two oriented cuff
holonomies. The third cuff is the product up to inversion
(X l.1456–1473, 5615–5619). -/
theorem NarrowMarking.irreducible_cuff_pair {k : Type} [Field k] [CharZero k]
    {B : BarGroups} {i : Fin 3} {ρ : B.H i →* SpecialLinearGroup (Fin 2) k}
    (M : NarrowMarking B i ρ) (P : Fin (2 * M.genus - 2)) {u v : B.H i}
    (hu : M.cuff (M.pants P 0) = u ∨ M.cuff (M.pants P 0) = u⁻¹)
    (hv : M.cuff (M.pants P 1) = v ∨ M.cuff (M.pants P 1) = v⁻¹)
    (hw : M.cuff (M.pants P 2) = u * v ∨ M.cuff (M.pants P 2) = (u * v)⁻¹) :
    let K := AlgebraicClosure k
    let σ := (SpecialLinearGroup.map (algebraMap k K)).comp ρ
    ¬ Characters.IsReduciblePair (σ u).val (σ v).val := by
  intro K σ h
  obtain ⟨x, hx, ⟨a, ha⟩, b, hb⟩ := h
  have hab : (σ (u * v)).val *ᵥ x = (a * b) • x := by
    rw [map_mul]
    change ((σ u).val * (σ v).val) *ᵥ x = (a * b) • x
    rw [← mulVec_mulVec, hb, mulVec_smul, ha, smul_smul, mul_comm b a]
  have htrace (t : Fin 3) (g : B.H i)
      (hword : M.cuff (M.pants P t) = g ∨ M.cuff (M.pants P t) = g⁻¹) :
      (σ g).val.trace ^ 2 - 2 = algebraMap k K
        ((ρ (M.cuff (M.pants P t))).val.trace ^ 2 - 2) := by
    have hmap : (σ g).val.trace = algebraMap k K (ρ g).val.trace :=
      (AddMonoidHom.map_trace (algebraMap k K) (ρ g).val).symm
    rw [hmap, ← map_pow, ← map_ofNat (algebraMap k K) 2, ← map_sub]
    rcases hword with hword | hword
    · rw [hword]
    · rw [hword, map_inv]
      change algebraMap k K (Characters.SL2.tr (ρ g) ^ 2 - 2) =
        algebraMap k K (Characters.SL2.tr (ρ g)⁻¹ ^ 2 - 2)
      rw [Characters.SL2.tr_inv]
  let r : Fin 3 → K := ![a ^ 2, b ^ 2, (a * b) ^ 2]
  have hratio : ∀ t, r t ≠ 0 ∧ r t + (r t)⁻¹ =
      algebraMap k K ((ρ (M.cuff (M.pants P t))).val.trace ^ 2 - 2) := by
    intro t
    fin_cases t
    · exact (cuff_eigenratio (σ u) hx ha).imp id (·.trans (htrace 0 u hu))
    · exact (cuff_eigenratio (σ v) hx hb).imp id (·.trans (htrace 1 v hv))
    · exact (cuff_eigenratio (σ (u * v)) hx hab).imp id (·.trans (htrace 2 (u * v) hw))
  let e : Fin 3 → ℤ := ![1, 1, -1]
  have he : e ≠ 0 := by
    intro hzero
    have := congrFun hzero 0
    norm_num [e] at this
  apply M.independent P r hratio e he
  rw [Fin.prod_univ_three]
  change IsAlgebraic ℚ ((a ^ 2) ^ (1 : ℤ) * (b ^ 2) ^ (1 : ℤ) * ((a * b) ^ 2) ^ (-1 : ℤ))
  rw [zpow_one, zpow_one, _root_.zpow_neg, zpow_one, ← mul_pow,
    mul_inv_cancel₀ (show (a * b) ^ 2 ≠ 0 from (hratio 2).1)]
  exact isAlgebraic_one

end ExoticS4
