module

public import ExoticS4.Topology.Pi1.Lemma21

/-!
# Theorem 2.2, first half: the image of `π₁ O` is trivial

Once the image `P` of `π₁ O` is abelian (Lemma 2.1), the paper reads the slopes of Table 1 in
`P` and uses three self-transports and the exceptional match of the cable bar to force `P = 1`.
See `ExoticS4.Topology.Pi1` for the summary of what is certified and what is assumed.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace ExoticS4.Pi1

variable {G : Type*} [Group G]

/-- Table 1, last column: the image of the slope `xᵢ` in `H₁(O; ℤ) = ℤ⟨x, y, b⟩`,
as the coefficient triple of `(x, y, b)`. -/
def table1 : Fin 12 → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (-2, -1, 0)
  | 3 => (4, 1, -2)
  | 4 => (0, 0, 1)
  | 5 => (-3, -1, 0)
  | 6 => (2, 0, 2)
  | 7 => (-2, 0, 0)
  | 8 => (2, 1, -1)
  | 9 => (1, 0, -1)
  | 10 => (1, 0, 1)
  | 11 => (-1, 0, 0)

/-- Table 1, second column: the three leg labels of seam `i`. -/
def legs : Fin 8 → Fin 12 × Fin 12 × Fin 12
  | 0 => (3, 6, 5)
  | 1 => (8, 4, 7)
  | 2 => (9, 4, 5)
  | 3 => (0, 8, 9)
  | 4 => (1, 2, 6)
  | 5 => (0, 2, 7)
  | 6 => (0, 4, 10)
  | 7 => (1, 5, 11)

/-- Table 1, third column: the relative Euler numbers. -/
def euler : Fin 8 → ℤ
  | 0 => 3 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 1 | 7 => 2

/-- Consistency of Table 1: in `H₁(O)`, the three leg sections of seam `i` sum to `eᵢ xᵢ`. -/
theorem table1_leg_sum (i : Fin 8) :
    table1 (legs i).1 + table1 (legs i).2.1 + table1 (legs i).2.2
      = euler i • table1 ⟨i, by omega⟩ := by
  revert i; decide

/-- The slope `xᵢ` of Table 1 as an element of a group in which `x, y, b` commute. -/
def slope (x y b : G) (i : Fin 12) : G :=
  x ^ (table1 i).1 * y ^ (table1 i).2.1 * b ^ (table1 i).2.2

theorem slope_zpow (s : G) (i : Fin 12) :
    slope (s ^ (2 : ℤ)) (s ^ (-5 : ℤ)) s i
      = s ^ (2 * (table1 i).1 + -5 * (table1 i).2.1 + (table1 i).2.2) := by
  simp only [slope, ← zpow_mul, ← zpow_add]

private theorem normal_mul {x y : G} (hxy : Commute x y) (a b c d : ℤ) :
    x ^ a * y ^ b * (x ^ c * y ^ d) = x ^ (a + c) * y ^ (b + d) := by
  calc x ^ a * y ^ b * (x ^ c * y ^ d) = x ^ a * (y ^ b * x ^ c) * y ^ d := by
        simp only [mul_assoc]
    _ = x ^ a * (x ^ c * y ^ b) * y ^ d := by rw [(hxy.zpow_zpow c b).eq]
    _ = x ^ (a + c) * y ^ (b + d) := by rw [zpow_add, zpow_add]; simp only [mul_assoc]

private theorem normal_zpow {x y : G} (hxy : Commute x y) (a b n : ℤ) :
    (x ^ a * y ^ b) ^ n = x ^ (a * n) * y ^ (b * n) := by
  rw [(hxy.zpow_zpow a b).mul_zpow, ← zpow_mul, ← zpow_mul]

/-- The cyclic stage of the proof of Theorem 2.2: all slopes are powers of `s = z`. -/
private theorem trivial_core (s b : G)
    (bar12 : ∃ τ : G, Commute τ (slope (s ^ (2 : ℤ)) (s ^ (-5 : ℤ)) b 2) ∧
      τ * slope (s ^ (2 : ℤ)) (s ^ (-5 : ℤ)) b 4 * τ⁻¹ = (slope (s ^ (2 : ℤ)) (s ^ (-5 : ℤ)) b 5)⁻¹)
    (bar03 : ∃ τ : G, Commute τ (slope (s ^ (2 : ℤ)) (s ^ (-5 : ℤ)) b 3) ∧
      τ * slope (s ^ (2 : ℤ)) (s ^ (-5 : ℤ)) b 8 * τ⁻¹
        = slope (s ^ (2 : ℤ)) (s ^ (-5 : ℤ)) b 3 * (slope (s ^ (2 : ℤ)) (s ^ (-5 : ℤ)) b 9)⁻¹)
    (cable : ∃ g : G, g * slope (s ^ (2 : ℤ)) (s ^ (-5 : ℤ)) b 10 * g⁻¹
        = slope (s ^ (2 : ℤ)) (s ^ (-5 : ℤ)) b 11 * (slope (s ^ (2 : ℤ)) (s ^ (-5 : ℤ)) b 7)⁻¹) :
    s = 1 ∧ b = 1 := by
  obtain ⟨τ, hτ, hτb⟩ := bar12
  have e2 : slope (s ^ (2 : ℤ)) (s ^ (-5 : ℤ)) b 2 = s := by
    simp only [slope, table1, zpow_zero, mul_one, ← zpow_mul, ← zpow_add]
    norm_num
  have e4 : slope (s ^ (2 : ℤ)) (s ^ (-5 : ℤ)) b 4 = b := by
    simp only [slope, table1, zpow_zero, mul_one, one_mul, zpow_one]
  have e5 : (slope (s ^ (2 : ℤ)) (s ^ (-5 : ℤ)) b 5)⁻¹ = s := by
    simp only [slope, table1, zpow_zero, mul_one, ← zpow_mul, ← zpow_add]
    norm_num
  rw [e2] at hτ
  rw [e4, e5] at hτb
  have hb : b = s := by
    have : b = τ⁻¹ * (τ * b * τ⁻¹) * τ := by group
    rw [this, hτb]
    exact hτ.inv_mul_cancel
  subst hb
  obtain ⟨σ, hσ, hσ8⟩ := bar03
  obtain ⟨g, hg⟩ := cable
  simp only [slope_zpow, table1] at hσ hσ8 hg
  norm_num at hσ hσ8 hg
  have h4 : b ^ 4 = 1 := by rw [show b ^ 4 = b ^ 2 * b ^ 2 by group, hσ8, one_mul]
  rw [hσ8, h4, inv_one, one_mul, conj_eq_one_iff] at hg
  have hb : b = 1 := by
    have : b = b ^ 3 * (b ^ 2)⁻¹ := by group
    rw [this, hg, hσ8, inv_one, one_mul]
  exact ⟨hb, hb⟩

/-- **Theorem 2.2, triviality of `P` (algebraic core).** Let `x, y, b` commute pairwise in a
group `G` and write `xᵢ = slope x y b i` for the words of Table 1. Suppose

* (bar 45, seam 5) some `τ` commutes with `x₅` and `x₂ = z` and has `τ x₀ τ⁻¹ = x₅² x₇⁻¹`;
* (bar 12, seam 2) some `τ` commutes with `x₂` and has `τ x₄ τ⁻¹ = x₅⁻¹`;
* (bar 03, seam 3) some `τ` commutes with `x₃` and has `τ x₈ τ⁻¹ = x₃ x₉⁻¹`;
* (bar 67, exceptional legs) `x₁₀` is conjugate to `x₁₁ x₇⁻¹`.

Then `x = y = b = 1`. -/
theorem trivial_of_abelian {x y b : G} (hxy : Commute x y)
    (bar45 : ∃ τ : G, Commute τ (slope x y b 5) ∧ Commute τ (slope x y b 2) ∧
      τ * slope x y b 0 * τ⁻¹ = slope x y b 5 ^ 2 * (slope x y b 7)⁻¹)
    (bar12 : ∃ τ : G, Commute τ (slope x y b 2) ∧
      τ * slope x y b 4 * τ⁻¹ = (slope x y b 5)⁻¹)
    (bar03 : ∃ τ : G, Commute τ (slope x y b 3) ∧
      τ * slope x y b 8 * τ⁻¹ = slope x y b 3 * (slope x y b 9)⁻¹)
    (cable : ∃ g : G, g * slope x y b 10 * g⁻¹ = slope x y b 11 * (slope x y b 7)⁻¹) :
    x = 1 ∧ y = 1 ∧ b = 1 := by
  obtain ⟨τ, hτ5, hτ2, hτ0⟩ := bar45
  have e0 : slope x y b 0 = x := by
    simp only [slope, table1, zpow_zero, mul_one, zpow_one]
  have e2 : slope x y b 2 = x ^ (-2 : ℤ) * y ^ (-1 : ℤ) := by
    simp only [slope, table1, zpow_zero, mul_one]
  have e5 : slope x y b 5 = x ^ (-3 : ℤ) * y ^ (-1 : ℤ) := by
    simp only [slope, table1, zpow_zero, mul_one]
  have e7 : slope x y b 7 = x ^ (-2 : ℤ) := by
    simp only [slope, table1, zpow_zero, mul_one]
  have hτx : Commute τ x := by
    have : x = slope x y b 2 * (slope x y b 5)⁻¹ := by rw [e2, e5]; group
    rw [this]; exact hτ2.mul_right hτ5.inv_right
  rw [e0, hτx.mul_inv_cancel, e5, e7, pow_two, normal_mul hxy] at hτ0
  rw [show (-3 : ℤ) + -3 = -6 by norm_num, show (-1 : ℤ) + -1 = -2 by norm_num] at hτ0
  -- the relation `5x + 2y = 0`
  have R : x ^ (5 : ℤ) * y ^ (2 : ℤ) = 1 := by
    have h' : x * x ^ (-2 : ℤ) = x ^ (-6 : ℤ) * y ^ (-2 : ℤ) := eq_mul_inv_iff_mul_eq.mp hτ0
    calc x ^ (5 : ℤ) * y ^ (2 : ℤ) = x ^ (6 : ℤ) * (x * x ^ (-2 : ℤ)) * y ^ (2 : ℤ) := by group
      _ = x ^ (6 : ℤ) * (x ^ (-6 : ℤ) * y ^ (-2 : ℤ)) * y ^ (2 : ℤ) := by rw [h']
      _ = 1 := by group
  -- every slope is a power of `s = z = x₂`
  obtain ⟨s, hs⟩ : ∃ s, s = x ^ (-2 : ℤ) * y ^ (-1 : ℤ) := ⟨_, rfl⟩
  have hx : x = s ^ (2 : ℤ) := by
    rw [hs]
    calc x = x ^ ((-4 : ℤ) + 5) * y ^ ((-2 : ℤ) + 2) := by norm_num
      _ = x ^ (-4 : ℤ) * y ^ (-2 : ℤ) * (x ^ (5 : ℤ) * y ^ (2 : ℤ)) :=
        (normal_mul hxy _ _ _ _).symm
      _ = x ^ (-4 : ℤ) * y ^ (-2 : ℤ) := by rw [R, mul_one]
      _ = (x ^ (-2 : ℤ) * y ^ (-1 : ℤ)) ^ (2 : ℤ) := by rw [normal_zpow hxy]; norm_num
  have hy : y = s ^ (-5 : ℤ) := by
    rw [hs]
    calc y = x ^ ((10 : ℤ) + -10) * y ^ ((5 : ℤ) + -4) := by norm_num
      _ = x ^ (10 : ℤ) * y ^ (5 : ℤ) * (x ^ (-10 : ℤ) * y ^ (-4 : ℤ)) :=
        (normal_mul hxy _ _ _ _).symm
      _ = x ^ (10 : ℤ) * y ^ (5 : ℤ) * (x ^ (5 : ℤ) * y ^ (2 : ℤ)) ^ (-2 : ℤ) := by
        rw [normal_zpow hxy]; norm_num
      _ = x ^ (10 : ℤ) * y ^ (5 : ℤ) := by rw [R, one_zpow, mul_one]
      _ = (x ^ (-2 : ℤ) * y ^ (-1 : ℤ)) ^ (-5 : ℤ) := by rw [normal_zpow hxy]; norm_num
  clear hs
  subst hx
  subst hy
  obtain ⟨hs1, hb1⟩ := trivial_core s b bar12 bar03 cable
  subst hs1
  simp [hb1]

/-- **Lemma 2.1 and the first half of Theorem 2.2 (algebraic core).**
Let `p, q, y, b, x₅` satisfy the bundle relations (2.4)–(2.5) in a group `G`
(think `G = π₁ W̃`), and write `xᵢ = slope p y b i` for the words of Table 1. Suppose the
transport data read off from the four bars:

* `cable` (bar 67): some `g` conjugates `J = ⟨q, y⟩` onto a subgroup containing `p`, and
  `b = g (j (y x₇⁻¹) j⁻¹) g⁻¹` with `j ∈ J` and `x₇⁻¹ = q²`;
* `bar45` (seam 5): some `τ` commutes with `x₅` and `z = (p q y)⁻¹`, and `τ p τ⁻¹ = x₅² x₇⁻¹`;
* `bar12` (seam 2): some `τ` commutes with `x₂` and has `τ x₄ τ⁻¹ = x₅⁻¹`;
* `bar03` (seam 3): some `τ` commutes with `x₃` and has `τ x₈ τ⁻¹ = x₃ x₉⁻¹`;
* `cableExc` (bar 67, exceptional legs): `x₁₀` is conjugate to `x₁₁ x₇⁻¹`.

Then the image of `π₁ O` is trivial: `p = q = y = b = x₅ = 1`. -/
theorem BundleRel.trivial {p q y b x₅ : G} (h : BundleRel p q y b x₅)
    (cable : ∃ g, ∃ p' ∈ seamJ q y, ∃ j ∈ seamJ q y,
      p = g * p' * g⁻¹ ∧ b = g * (j * (y * q ^ 2) * j⁻¹) * g⁻¹)
    (bar45 : ∃ τ, Commute τ x₅ ∧ Commute τ (p * q * y)⁻¹ ∧ τ * p * τ⁻¹ = x₅ ^ 2 * q ^ 2)
    (bar12 : ∃ τ : G, Commute τ (slope p y b 2) ∧
      τ * slope p y b 4 * τ⁻¹ = (slope p y b 5)⁻¹)
    (bar03 : ∃ τ : G, Commute τ (slope p y b 3) ∧
      τ * slope p y b 8 * τ⁻¹ = slope p y b 3 * (slope p y b 9)⁻¹)
    (cableExc : ∃ g : G, g * slope p y b 10 * g⁻¹ = slope p y b 11 * (slope p y b 7)⁻¹) :
    p = 1 ∧ q = 1 ∧ y = 1 ∧ b = 1 ∧ x₅ = 1 := by
  obtain ⟨hpq, hpy, -, -⟩ := h.abelian cable bar45
  obtain ⟨τ, hτ5, hτz, hτp⟩ := bar45
  have hx₅ := h.x₅_eq
  rw [← hpq] at hx₅ hτz hτp
  have e0 : slope p y b 0 = p := by
    simp only [slope, table1, zpow_zero, mul_one, zpow_one]
  have e2 : slope p y b 2 = (p * p * y)⁻¹ := by
    simp only [slope, table1, zpow_zero, mul_one]
    rw [(hpy.zpow_zpow (-2) (-1)).eq]; group
  have e5 : slope p y b 5 = x₅ := by
    simp only [slope, table1, zpow_zero, mul_one]
    rw [hx₅, (hpy.zpow_zpow (-3) (-1)).eq]; group
  have e7 : (slope p y b 7)⁻¹ = p ^ 2 := by
    simp only [slope, table1, zpow_zero, mul_one]
    group
  obtain ⟨hp, hy, hb⟩ := trivial_of_abelian hpy
    ⟨τ, by rwa [e5], by rwa [e2], by rw [e0, e5, e7]; exact hτp⟩ bar12 bar03 cableExc
  refine ⟨hp, hpq ▸ hp, hy, hb, ?_⟩
  rw [hx₅, hp, hy]; simp

end ExoticS4.Pi1
