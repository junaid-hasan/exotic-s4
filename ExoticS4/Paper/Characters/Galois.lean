module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The Galois step of Proposition 3.4 (splitting types to multiplicative independence)

The last step of the proof of Proposition 3.4(2) of "Exotic four-spheres detected by Khovanov
homology" (paper lines 1598–1606):

> In the multiquadratic splitting field of the three edge polynomials over `F_geom`, the Galois
> group acts on each eigenvalue ratio by that edge's quadratic character, using inversion for the
> negative sign. The three characters are pairwise distinct by the preceding test. Write `E` for
> the splitting field. The three ratios give nonzero vectors in `(E^× / F̄_ℓ^×) ⊗ ℚ` because the
> edge traces are nonconstant. Vectors belonging to distinct characters are linearly independent.

* `map_eq_or_eq_inv`: a field automorphism fixing `r + r⁻¹` sends `r` to `r` or to `r⁻¹`.
* `eq_zero_of_distinct_characters`: the linear independence, in an additively written abelian
  group `A` (in the application `E^×`) with a saturated subgroup `T` (the elements algebraic over
  the constants), for three elements on which a family of endomorphisms acts by pairwise distinct
  characters with values `±1`.

Not formalised here: that `Δ_e Δ_e'` is not a square in `F_geom` (lines 1589–1597), which gives
the distinctness of the characters, and the reduction from characteristic zero (lines 1606–1611).
-/

@[expose] public section

namespace ExoticS4.Characters

/-- A field automorphism (or any ring homomorphism to the same field) fixing `r + r⁻¹` sends `r`
to `r` or to `r⁻¹` (paper line 1599: "the Galois group acts on each eigenvalue ratio by that
edge's quadratic character, using inversion for the negative sign"). -/
theorem map_eq_or_eq_inv {E : Type*} [Field E] (σ : E →+* E) {r : E} (hr : r ≠ 0)
    (h : σ (r + r⁻¹) = r + r⁻¹) : σ r = r ∨ σ r = r⁻¹ := by
  have hs : σ r ≠ 0 := (map_ne_zero σ).mpr hr
  rw [map_add, map_inv₀] at h
  have key : (σ r - r) * (σ r * r - 1) = 0 := by
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.mp key with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h1))

section Independence

variable {A : Type*} [AddCommGroup A] (T : AddSubgroup A) {G : Type*} (act : G → A →+ A)

/-- Two elements with characters separated by some `τ`. -/
private theorem aux₂ (hsat : ∀ (n : ℤ) (a : A), n ≠ 0 → n • a ∈ T → a ∈ T)
    (hT : ∀ σ, ∀ a ∈ T, act σ a ∈ T) {a c : A} {α γ : G → ℤ}
    (hα : ∀ σ, α σ = 1 ∨ α σ = -1) (hγ : ∀ σ, γ σ = 1 ∨ γ σ = -1)
    (ha : ∀ σ, act σ a = α σ • a) (hc : ∀ σ, act σ c = γ σ • c)
    (hsep : ∃ τ, α τ ≠ γ τ) (haT : a ∉ T) {x z : ℤ} (h : x • a + z • c ∈ T) : x = 0 := by
  by_contra hx
  obtain ⟨τ, hτ⟩ := hsep
  have h1 := hT τ _ h
  rw [map_add, map_zsmul, map_zsmul, ha, hc] at h1
  have h2 : (2 * x) • a ∈ T := by
    rcases hα τ with h3 | h3 <;> rcases hγ τ with h4 | h4 <;> rw [h3, h4] at h1
    · exact absurd (h3.trans h4.symm) hτ
    · convert T.add_mem h h1 using 1; module
    · convert T.sub_mem h h1 using 1; module
    · exact absurd (h3.trans h4.symm) hτ
  exact haT (hsat _ a (by omega) h2)

/-- The coefficient of the first of three elements vanishes. -/
private theorem aux₃ (hsat : ∀ (n : ℤ) (a : A), n ≠ 0 → n • a ∈ T → a ∈ T)
    (hT : ∀ σ, ∀ a ∈ T, act σ a ∈ T) {a b c : A} {α β γ : G → ℤ}
    (hα : ∀ σ, α σ = 1 ∨ α σ = -1) (hβ : ∀ σ, β σ = 1 ∨ β σ = -1)
    (hγ : ∀ σ, γ σ = 1 ∨ γ σ = -1)
    (ha : ∀ σ, act σ a = α σ • a) (hb : ∀ σ, act σ b = β σ • b) (hc : ∀ σ, act σ c = γ σ • c)
    (hαβ : ∃ σ, α σ ≠ β σ) (hαγ : ∃ τ, α τ ≠ γ τ) (haT : a ∉ T) {x y z : ℤ}
    (h : x • a + y • b + z • c ∈ T) : x = 0 := by
  by_contra hx
  obtain ⟨σ, hσ⟩ := hαβ
  have h1 := hT σ _ h
  rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, ha, hb, hc] at h1
  have h2 : (2 * x) • a ∈ T ∨ (2 : ℤ) • (x • a + z • c) ∈ T := by
    rcases hα σ with h3 | h3 <;> rcases hβ σ with h4 | h4 <;> rcases hγ σ with h5 | h5 <;>
      rw [h3, h4, h5] at h1
    · exact absurd (h3.trans h4.symm) hσ
    · exact absurd (h3.trans h4.symm) hσ
    · right; convert T.add_mem h h1 using 1; module
    · left; convert T.add_mem h h1 using 1; module
    · left; convert T.sub_mem h h1 using 1; module
    · right; convert T.sub_mem h h1 using 1; module
    · exact absurd (h3.trans h4.symm) hσ
    · exact absurd (h3.trans h4.symm) hσ
  rcases h2 with h2 | h2
  · exact haT (hsat _ a (by omega) h2)
  · exact hx (aux₂ T act hsat hT hα hγ ha hc hαγ haT (hsat 2 _ (by norm_num) h2))

/-- **Vectors belonging to distinct characters are linearly independent** (paper lines
1598–1606). Let `A` be an abelian group, written additively, and `T` a saturated subgroup
preserved by a family `act` of endomorphisms. If `r 0, r 1, r 2` lie outside `T`, the
endomorphisms act on `r i` by characters `χ i` with values `±1`, and the three characters are
pairwise distinct, then `∑ e i • r i ∈ T` only for `e = 0`.

In the paper `A = E^×`, `T` is the group of nonzero elements algebraic over the constants (so
that membership of `∑ e i • r i` in `T` is a multiplicative relation `∏ r_i ^ e_i` modulo
algebraic constants), and `act` is the Galois group of the multiquadratic splitting field. -/
theorem eq_zero_of_distinct_characters
    (hsat : ∀ (n : ℤ) (a : A), n ≠ 0 → n • a ∈ T → a ∈ T)
    (hT : ∀ σ, ∀ a ∈ T, act σ a ∈ T) {r : Fin 3 → A} {χ : Fin 3 → G → ℤ}
    (hχ : ∀ i σ, χ i σ = 1 ∨ χ i σ = -1) (hr : ∀ i σ, act σ (r i) = χ i σ • r i)
    (hsep : ∀ i j, i ≠ j → ∃ σ, χ i σ ≠ χ j σ) (hrT : ∀ i, r i ∉ T) {e : Fin 3 → ℤ}
    (h : ∑ i, e i • r i ∈ T) : e = 0 := by
  rw [Fin.sum_univ_three] at h
  funext i
  fin_cases i
  · exact aux₃ T act hsat hT (hχ 0) (hχ 1) (hχ 2) (hr 0) (hr 1) (hr 2)
      (hsep 0 1 (by decide)) (hsep 0 2 (by decide)) (hrT 0) h
  · refine aux₃ T act hsat hT (hχ 1) (hχ 0) (hχ 2) (hr 1) (hr 0) (hr 2)
      (hsep 1 0 (by decide)) (hsep 1 2 (by decide)) (hrT 1) (x := e 1) (y := e 0) (z := e 2) ?_
    convert h using 1; abel
  · refine aux₃ T act hsat hT (hχ 2) (hχ 0) (hχ 1) (hr 2) (hr 0) (hr 1)
      (hsep 2 0 (by decide)) (hsep 2 1 (by decide)) (hrT 2) (x := e 2) (y := e 0) (z := e 1) ?_
    convert h using 1; abel

end Independence

end ExoticS4.Characters
