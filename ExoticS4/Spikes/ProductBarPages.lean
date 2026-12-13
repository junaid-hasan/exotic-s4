import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The handle pages and the seam groups, read with three product bars

Spike for `blueprint/spikes/X-product-bar-sections-7-12.md`. Two independent parts.

## The classical charts of X Theorem 8.5 at a product-bar pin

X l.5505–5522 describes the classical chart of a page by squared traces. For pants with cuff
squared traces `x, y, w` the reducible pairs lie on `(x + y + w - 4)² - x y w = 0`. For a
punctured torus with generator squared traces `x, y` and commutator trace `d`, the product
`z = a b c` of the three traces satisfies `z² - x y z + x y (x + y - 2 - d) = 0`
(`torus_relation`), with discriminant `x y ((x - 4)(y - 4) + 4 (d - 2))` (`torus_discriminant`),
and the norm of the last factor under `d ↦ -d` is `((x - 4)(y - 4) - 8)² - 16 d²`
(`torus_norm`). The paper checks that the pin avoids these divisors using that "the two self
traces and the external trace use three independent polygon coordinates" (X l.5520–5521).

That sentence is true for bar `45` and false for a product bar in position `03`: there the
first self strip and the external strip both lie on polygon `0` (X (2.3)), so the commutator
trace is the trace of the first generator. The conclusion drawn from it still holds.
`pinCharts` checks every chart condition at the matched rational point of
`ExoticS4.Spikes.ProductBar.fuchsianRep`, with polygon traces
`(x, y, X, Y) = (-77/20, -5/2, 5/2, 28/5)`: the three punctured-torus pages (bars `03`, `12`,
`45`, for both signs of the commutator trace), and the six pants pages of the product seams,
whose cuffs carry the polygons `(0,0,0)`, `(1,2,2)`, `(1,3,3)`, `(0,1,1)`, `(2,3,2)`, `(0,3,0)`
(seams `0` to `5`, from X Table 1 and (2.3)).

## The seam groups do not inject into the group of `O`

`seamFive_commute`: in every group satisfying the relations X (2.4)–(2.5) of `π₁ O`, the cube of
the node loop `u = q y` of seam `5` commutes with its leg `p`. In the group of the seam itself
`p` and `u` are free generators of the orbit group, and `u³` does not commute with `p`
(`free_not_commute`). So `π₁` of seam `5` does not inject into `π₁ O`: the commutator
`[u³, p]` is a loop in the pants `F_stat` over `C`, essential there, which bounds a disk in `O`.
The proof passes through `q⁶` being central in `⟨p, q, y⟩` (X l.767–774), which uses the
monodromy around `B`.

This is recorded because X Theorem 11.1 (l.6741–6752) is independent of the bars: applied to
the regular module it asserts that the degree-zero part of the vacuum algebra of `Y'`, which
contains the functions `tr² ρ(γ)` of all loops `γ` in the orbit surface of seam `5`, acts
freely on the empty filling of `O`.
-/

namespace ExoticS4.Spikes.ProductBarPages

section Charts

variable {k : Type*} [CommRing k]

/-- The reducibility polynomial of a pair of pants in squared cuff traces (X l.5514–5515). -/
def pantsRed (x y w : k) : k := (x + y + w - 4) ^ 2 - x * y * w

/-- The discriminant of the punctured-torus chart (X l.5515–5516). -/
def torusDisc (x y d : k) : k := x * y * ((x - 4) * (y - 4) + 4 * (d - 2))

/-- The norm of the nontrivial factor of the discriminant (X l.5517). -/
def torusNorm (x y w : k) : k := ((x - 4) * (y - 4) - 8) ^ 2 - 16 * w

/-- X l.5507–5510: with `x = a²`, `y = b²`, `z = a b c` and `d` the commutator trace. -/
theorem torus_relation (a b c : k) :
    (a * b * c) ^ 2 - a ^ 2 * b ^ 2 * (a * b * c)
      + a ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2 - 2 - (a ^ 2 + b ^ 2 + c ^ 2 - a * b * c - 2)) = 0 := by
  ring

/-- X l.5515–5516: the discriminant of `z² - x y z + x y (x + y - 2 - d)`. -/
theorem torus_discriminant (x y d : k) :
    (x * y) ^ 2 - 4 * (x * y * (x + y - 2 - d)) = torusDisc x y d := by
  unfold torusDisc; ring

/-- X l.5517: the norm under `d ↦ -d`. -/
theorem torus_norm (x y d : k) :
    ((x - 4) * (y - 4) + 4 * (d - 2)) * ((x - 4) * (y - 4) + 4 * (-d - 2))
      = torusNorm x y (d ^ 2) := by
  unfold torusNorm; ring

/-- On the unstabilized Heegaard pants of product bar `03` (cuffs `a, b, a b⁻¹`), the cuff traces
`(x, y, z)` satisfy `x² + y² + z² - x y z - 2 = x`, and the Lemma 4.1 pair-retraction denominator
factors as `(x - 2) (2 x y z + x - 2)`. -/
theorem bar03_pantsRed {x y z : k} (h : x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 2 = x) :
    pantsRed (x ^ 2) (y ^ 2) (z ^ 2) = (x - 2) * (2 * x * y * z + x - 2) := by
  unfold pantsRed
  linear_combination (x ^ 2 + y ^ 2 + z ^ 2 + x * y * z + x - 6) * h

/-- Polynomial identities for the quadratic `P(Z) = Z² - x y Z + (x² + y² - x - 2)` on the
unstabilized Heegaard surface of product bar `03` (used in the Galois proof of Proposition 3.4(2)
in `blueprint/spikes/S4-where-knots-enter.md`). -/
theorem bar03_quad_identities (x y : k) :
    (x * y) ^ 2 - 4 * (x ^ 2 + y ^ 2 - x - 2) = (x - 2) * ((x + 2) * y ^ 2 - 4 * (x + 1)) ∧
    (2 : k) ^ 2 - x * y * 2 + (x ^ 2 + y ^ 2 - x - 2) = (x - y) ^ 2 - (x - 2) ∧
    (-2 : k) ^ 2 - x * y * (-2) + (x ^ 2 + y ^ 2 - x - 2) = (x + y) ^ 2 - (x - 2) := by
  refine ⟨by ring, by ring, by ring⟩

end Charts

/-- The chart conditions of X Theorem 8.5 for squared polygon traces `t` and ordinary external
traces `e` of the three product bars (`e 0 = ± x`, `e 1 = ± y`, `e 2 = ± Y`). -/
structure ChartConditions {k : Type*} [Field k] (t : Fin 4 → k) (e : Fin 3 → k) : Prop where
  /-- Every polygon holonomy is regular semisimple (X l.5490–5491, 5518). -/
  regular : ∀ j, t j ≠ 0 ∧ t j ≠ 4
  /-- Bar `03`: self strips on polygons `0`, `1`, external strip on polygon `0`. -/
  bar03 : torusDisc (t 0) (t 1) (e 0) ≠ 0 ∧ torusNorm (t 0) (t 1) (t 0) ≠ 0
  /-- Bar `12`: self strips on polygons `2`, `3`, external strip on polygon `1`. -/
  bar12 : torusDisc (t 2) (t 3) (e 1) ≠ 0 ∧ torusNorm (t 2) (t 3) (t 1) ≠ 0
  /-- Bar `45`: self strips on polygons `2`, `0`, external strip on polygon `3`. -/
  bar45 : torusDisc (t 2) (t 0) (e 2) ≠ 0 ∧ torusNorm (t 2) (t 0) (t 3) ≠ 0
  /-- The pants of seams `0` to `5`. -/
  seams : pantsRed (t 0) (t 0) (t 0) ≠ 0 ∧ pantsRed (t 1) (t 2) (t 2) ≠ 0 ∧
    pantsRed (t 1) (t 3) (t 3) ≠ 0 ∧ pantsRed (t 0) (t 1) (t 1) ≠ 0 ∧
    pantsRed (t 2) (t 3) (t 2) ≠ 0 ∧ pantsRed (t 0) (t 3) (t 0) ≠ 0

/-- The squared polygon traces of `ProductBar.fuchsianRep`. -/
def pinSq : Fin 4 → ℚ := ![(-77 / 20) ^ 2, (-5 / 2) ^ 2, (5 / 2) ^ 2, (28 / 5) ^ 2]

/-- All chart conditions of X Theorem 8.5 hold at the product-bar pin, for each choice of the
signs of the three external traces. In bar `03` two of the three coordinates coincide. -/
theorem pinCharts (s : Fin 3 → Bool) :
    ChartConditions pinSq
      ![bif s 0 then -77 / 20 else 77 / 20, bif s 1 then -5 / 2 else 5 / 2,
        bif s 2 then 28 / 5 else -28 / 5] := by
  have h : ∀ b : Bool, b = true ∨ b = false := fun b => by cases b <;> simp
  refine ⟨fun j => ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases j <;> simp [pinSq] <;> norm_num
  · rcases h (s 0) with e | e <;> simp [e, pinSq, torusDisc, torusNorm] <;> norm_num
  · rcases h (s 1) with e | e <;> simp [e, pinSq, torusDisc, torusNorm] <;> norm_num
  · rcases h (s 2) with e | e <;> simp [e, pinSq, torusDisc, torusNorm] <;> norm_num
  · simp [pinSq, pantsRed]; norm_num

section SeamFive

variable {G : Type*} [Group G] {p q y b c : G}

private theorem conj_pow_inv (a x : G) (n : ℕ) : (a⁻¹ * x * a) ^ n = a⁻¹ * x ^ n * a := by
  simpa using conj_pow (a := a⁻¹) (b := x) (i := n)

/-- In the group of `O` (relations X (2.4)–(2.5), in the form of
`scripts/torus-triple-complement.g`): `q²` commutes with `y`, the fibre `(q y q²)⁻¹` of seam
`5` commutes with `p`, and `q⁶` commutes with `p` (X l.767–774). -/
theorem relations_O (hbq : b⁻¹ * q * b = p) (hbp : b⁻¹ * p * b = p * q * p⁻¹)
    (hby : Commute b y) (hcp : Commute c p) (hcy : c⁻¹ * y * c = q * y * y * (q * y)⁻¹)
    (hx7 : c * q * y * q ^ 2 = 1) :
    Commute (q ^ 2) y ∧ Commute (q * y * q ^ 2) p ∧ Commute (q ^ 6) p := by
  have hc : c⁻¹ = q * y * q ^ 2 :=
    inv_eq_of_mul_eq_one_right (by simpa [mul_assoc] using hx7)
  have hc' : c = (q * y * q ^ 2)⁻¹ := by rw [← hc, inv_inv]
  have H1 : q ^ 2 * y = y * q ^ 2 := by
    rw [hc, hc'] at hcy
    calc q ^ 2 * y
        = (q * y)⁻¹ * (q * y * q ^ 2 * y * (q * y * q ^ 2)⁻¹) * (q * y * q ^ 2) := by group
      _ = (q * y)⁻¹ * (q * y * y * (q * y)⁻¹) * (q * y * q ^ 2) := by rw [hcy]
      _ = y * q ^ 2 := by group
  have hyb : b⁻¹ * y * b = y := by rw [mul_assoc, ← hby.eq]; group
  have hp2 : b⁻¹ * q ^ 2 * b = p ^ 2 := by rw [← hbq, conj_pow_inv]
  have H3 : p ^ 2 * y = y * p ^ 2 := by
    calc p ^ 2 * y = b⁻¹ * q ^ 2 * b * (b⁻¹ * y * b) := by rw [hyb, hp2]
      _ = b⁻¹ * (q ^ 2 * y) * b := by group
      _ = b⁻¹ * (y * q ^ 2) * b := by rw [H1]
      _ = b⁻¹ * y * b * (b⁻¹ * q ^ 2 * b) := by group
      _ = y * p ^ 2 := by rw [hyb, hp2]
  have hF : Commute (q * y * q ^ 2) p := by rw [← hc]; exact hcp.inv_left
  have e3 : q * y * q ^ 2 = q ^ 3 * y := by rw [mul_assoc, ← H1]; group
  have H4 : y * p * y⁻¹ = (q ^ 3)⁻¹ * p * q ^ 3 := by
    have h := hF.eq
    rw [e3] at h
    calc y * p * y⁻¹ = (q ^ 3)⁻¹ * (q ^ 3 * y * p) * y⁻¹ := by group
      _ = (q ^ 3)⁻¹ * (p * (q ^ 3 * y)) * y⁻¹ := by rw [h]
      _ = (q ^ 3)⁻¹ * p * q ^ 3 := by group
  have H5 : q ^ 3 * p ^ 2 = p ^ 2 * q ^ 3 := by
    have h : p ^ 2 = (q ^ 3)⁻¹ * p ^ 2 * q ^ 3 := by
      calc p ^ 2 = p ^ 2 * y * y⁻¹ := by group
        _ = y * p ^ 2 * y⁻¹ := by rw [H3]
        _ = (y * p * y⁻¹) ^ 2 := by rw [conj_pow]
        _ = ((q ^ 3)⁻¹ * p * q ^ 3) ^ 2 := by rw [H4]
        _ = (q ^ 3)⁻¹ * p ^ 2 * q ^ 3 := by rw [conj_pow_inv]
    calc q ^ 3 * p ^ 2 = q ^ 3 * ((q ^ 3)⁻¹ * p ^ 2 * q ^ 3) := by rw [← h]
      _ = p ^ 2 * q ^ 3 := by group
  have k1 : b⁻¹ * p ^ 2 * b = p * q ^ 2 * p⁻¹ := by
    calc b⁻¹ * p ^ 2 * b = (b⁻¹ * p * b) ^ 2 := by rw [conj_pow_inv]
      _ = (p * q * p⁻¹) ^ 2 := by rw [hbp]
      _ = p * q ^ 2 * p⁻¹ := by rw [conj_pow]
  have k2 : b⁻¹ * q ^ 3 * b = p ^ 3 := by rw [← hbq, conj_pow_inv]
  have k3 : p * q ^ 2 * p⁻¹ * p ^ 3 = p ^ 3 * (p * q ^ 2 * p⁻¹) := by
    rw [← k1, ← k2]
    calc b⁻¹ * p ^ 2 * b * (b⁻¹ * q ^ 3 * b) = b⁻¹ * (p ^ 2 * q ^ 3) * b := by group
      _ = b⁻¹ * (q ^ 3 * p ^ 2) * b := by rw [H5]
      _ = b⁻¹ * q ^ 3 * b * (b⁻¹ * p ^ 2 * b) := by group
  have H6 : Commute (q ^ 2) (p ^ 3) := by
    change q ^ 2 * p ^ 3 = p ^ 3 * q ^ 2
    calc q ^ 2 * p ^ 3 = p⁻¹ * (p * q ^ 2 * p⁻¹ * p ^ 3) * p := by group
      _ = p⁻¹ * (p ^ 3 * (p * q ^ 2 * p⁻¹)) * p := by rw [k3]
      _ = p ^ 3 * q ^ 2 := by group
  have c3 : Commute (q ^ 6) (p ^ 3) := by
    have := H6.pow_left 3; rwa [← pow_mul] at this
  have c2 : Commute (q ^ 6) (p ^ 2) := by
    have : Commute (q ^ 3) (p ^ 2) := H5
    have := this.pow_left 2; rwa [← pow_mul] at this
  refine ⟨H1, hF, ?_⟩
  have := c3.mul_right c2.inv_right
  rwa [show p ^ 3 * (p ^ 2)⁻¹ = p by group] at this

/-- The cube of the node loop `u = q y` of seam `5` commutes with the leg `p` in the group of
`O`. In the orbit group of the seam `p` and `u` are free generators. -/
theorem seamFive_commute (hbq : b⁻¹ * q * b = p) (hbp : b⁻¹ * p * b = p * q * p⁻¹)
    (hby : Commute b y) (hcp : Commute c p) (hcy : c⁻¹ * y * c = q * y * y * (q * y)⁻¹)
    (hx7 : c * q * y * q ^ 2 = 1) : Commute ((q * y) ^ 3) p := by
  obtain ⟨H1, hF, h6⟩ := relations_O hbq hbp hby hcp hcy hx7
  have hu : Commute (q * y) (q ^ 2) :=
    ((Commute.refl q).pow_right 2).mul_left (Commute.symm H1)
  have h : Commute ((q * y) ^ 3 * q ^ 6) p := by
    have := hF.pow_left 3
    rwa [hu.mul_pow, ← pow_mul] at this
  have := h.mul_left h6.inv_left
  rwa [mul_inv_cancel_right] at this

end SeamFive

/-- In the free group on `p` and `u` the cube of `u` does not commute with `p`: the two
generators go to a transposition and a five-cycle. -/
theorem free_not_commute :
    ¬ Commute ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ 3) (FreeGroup.of 0) := by
  intro h
  let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) :=
    FreeGroup.lift ![Equiv.swap 0 1, finRotate 5]
  have e : finRotate 5 ^ 3 * Equiv.swap (0 : Fin 5) 1 = Equiv.swap 0 1 * finRotate 5 ^ 3 := by
    simpa [f] using (h.map f).eq
  revert e
  decide

end ExoticS4.Spikes.ProductBarPages
