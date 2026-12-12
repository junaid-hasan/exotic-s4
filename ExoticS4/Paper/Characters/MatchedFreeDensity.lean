module

public import ExoticS4.Paper.Characters.ConstituentDensity
public import ExoticS4.Paper.Characters.ThetaTraces

/-! # Free-constituent witnesses from the matched polygon coordinates -/

@[expose] public section

namespace ExoticS4.Characters

open Matrix SL2

variable {K : Type} [Field K] [IsAlgClosed K] {F : Type*} [Field F] [Algebra F K]
variable {B : BarGroups}
local notation "SL₂" => SpecialLinearGroup (Fin 2) K

omit [IsAlgClosed K] in
private theorem comm_trace_ne_two {u v : SL₂} {x y c h t : K}
    (hx : tr u = x) (hy : tr v = y) (hc : tr (u * v) = c)
    (he : t - 2 = h * (x ^ 2 + y ^ 2 + c ^ 2 - c * x * y - 4)) (ht : t ≠ 2) :
    tr (u * v * u⁻¹ * v⁻¹) ≠ 2 := by
  rw [SL2.trace_commutator, hx, hy, hc]
  intro hr
  apply ht
  linear_combination he + h * hr

private theorem freeDense (ρ : ∀ i, B.H i →* SL₂) (i : Fin 3)
    (hu : Transcendental F (tr (ρ i (B.selfA i)) ^ 2))
    (hv : tr (ρ i (B.selfB i)) ≠ 0)
    (hc : tr (ρ i (B.selfA i) * ρ i (B.selfB i) * (ρ i (B.selfA i))⁻¹ *
      (ρ i (B.selfB i))⁻¹) ≠ 2) : ConstituentDense ((ρ i).comp (B.incl i 0)) := by
  obtain ⟨a, ha⟩ := (B.self_mem i).1
  obtain ⟨b, hb⟩ := (B.self_mem i).2
  apply ConstituentDense.of_pair (F := F) _ a b
  · simpa only [MonoidHom.comp_apply, ha, hb] using not_isReduciblePair_of_trace_commutator hc
  · simpa only [MonoidHom.comp_apply, ha] using hu
  · simpa only [MonoidHom.comp_apply, hb] using hv

omit [IsAlgClosed K] in
/-- Matching (3.7) determines the commutator of the represented bar-45 self
curves, even before constructing a pin. The ordinary coordinates use the
orientations of Table 3 (X l.1131–1145, 1623–1626). -/
theorem matchedFree_commutator {a b : SL₂} {x X Y Z : K} (hX : tr a = X) (hx : tr b = x)
    (hZ : Z = 2 * tr (a * b) - X * x)
    (hmatch : Z ^ 2 = (X ^ 2 - 4) * (x ^ 2 - 4) + 4 * (Y - 2))
    (h2 : (2 : K) ≠ 0) : tr (a * b * a⁻¹ * b⁻¹) = Y := by
  have hf := fricke_discriminant_form a b
  rw [hX, hx, ← hZ, hmatch] at hf
  apply sub_eq_zero.mp
  have hz : 2 * (2 * (tr (a * b * a⁻¹ * b⁻¹) - Y)) = 0 := by linear_combination -hf
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h2)).resolve_left h2

omit [IsAlgClosed K] in
/-- The theta word on the represented handlebody inherits its independent
trace triple from the four ordinary matched coordinates (X l.1623–1629). -/
theorem matchedFree_thetaTraces (ρ : ∀ i, B.H i →* SL₂) {x y X Y Z : K}
    (m : PolygonMatched B (fun i g => tr (ρ i g)) ![x, y, X, Y])
    (hZ : Z = 2 * tr (ρ 2 (B.selfA 2 * B.selfB 2)) - X * x)
    (he : Z ^ 2 = (X ^ 2 - 4) * (x ^ 2 - 4) + 4 * (Y - 2))
    (hgen : AlgebraicIndependent F ![x, y, X, Y]) (h2 : (2 : K) ≠ 0) :
    let a := ρ 2 (B.selfA 2)
    let b := ρ 2 (B.selfB 2)
    AlgebraicIndependent F ![tr a, tr b, tr (a * b⁻¹)] := by
  apply thetaTraces_independent
  rw [map_mul] at hZ
  rw [matchedFree_commutator m.p2.2 m.p0.2.1 hZ he h2, m.p2.2, m.p0.2.1]
  let j : Fin 3 → Fin 4 := ![2, 0, 3]
  have h := hgen.comp j (by decide : Function.Injective (![2, 0, 3] : Fin 3 → Fin 4))
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- On the two free pairs in the knot bars and the handlebody constituent of
bar 45 the matching equations themselves supply the commutator exclusions.
The only genericity input is the independent ordinary polygon coordinates
of Proposition 3.2(1). No density field of a pin is used (X l.1156–1159,
1195–1200). -/
theorem matchedFree_constituentDense (ρ : ∀ i, B.H i →* SL₂) {x y X Y Z c h C H' : K}
    (m : PolygonMatched B (fun i g => tr (ρ i g)) ![x, y, X, Y])
    (e : MatchingEquations c h C H' x y X Y Z)
    (hc : tr (ρ 0 (B.selfA 0 * B.selfB 0)) = c)
    (hC : tr (ρ 1 (B.selfA 1 * B.selfB 1)) = C)
    (hZ : Z = 2 * tr (ρ 2 (B.selfA 2 * B.selfB 2)) - X * x)
    (hgen : AlgebraicIndependent F ![x, y, X, Y]) (h2 : (2 : K) ≠ 0) :
    ∀ i : Fin 3, ConstituentDense ((ρ i).comp (B.incl i 0)) := by
  have ht (i : Fin 4) := hgen.transcendental i
  have ht2 (i : Fin 4) : Transcendental F (![x, y, X, Y] i ^ 2) :=
    fun ha => ht i (IsAlgebraic.of_pow (by decide : 0 < 2) ha)
  have hn (i : Fin 4) : ![x, y, X, Y] i ≠ 2 :=
    fun he => ht i (he ▸ isAlgebraic_natCast 2)
  simp only [map_mul] at hc hC hZ
  intro i
  fin_cases i
  · exact freeDense ρ 0 (m.p0.1 ▸ ht2 0) (m.p1.1 ▸ (ht 1).ne_zero)
      (comm_trace_ne_two m.p0.1 m.p1.1 hc e.first (hn 0))
  · exact freeDense ρ 1 (m.p2.1 ▸ ht2 2) (m.p3.1 ▸ (ht 3).ne_zero)
      (comm_trace_ne_two m.p2.1 m.p3.1 hC e.second (hn 1))
  · exact freeDense ρ 2 (m.p2.2 ▸ ht2 2) (m.p0.2.1 ▸ (ht 0).ne_zero)
      ((matchedFree_commutator m.p2.2 m.p0.2.1 hZ e.fricke h2) ▸ hn 3)

end ExoticS4.Characters
