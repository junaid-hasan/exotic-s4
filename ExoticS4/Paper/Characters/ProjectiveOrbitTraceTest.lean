module

public import ExoticS4.Paper.Characters.PinProjectiveTests
public import ExoticS4.Paper.Characters.Recovery

/-!
# Excluding short projective orbits by a trace test

On an orbit of size at most two, every square fixes every point. Thus two words
whose squares have commutator trace different from two exclude such an orbit,
also after extending the coefficient field. This gives a test on the opened
six-zone residue model at X 1537–1552.
-/

@[expose] public section

namespace ExoticS4.Characters.ProjectiveLine

open Matrix SL2
open scoped MatrixGroups LinearAlgebra.Projectivization

/-- The trace defect of the commutator of two squared words. -/
def squareWordDefect {R : Type*} [CommRing R] (a b : SL(2, R)) : R :=
  tr (a ^ 2 * b ^ 2 * (a ^ 2)⁻¹ * (b ^ 2)⁻¹) - 2

/-- The squared-word test can be checked using two ordinary traces and their ordinary
commutator defect. This identity holds over any commutative coefficient ring. -/
theorem squareWordDefect_eq {R : Type*} [CommRing R] (a b : SL(2, R)) :
    squareWordDefect a b =
      tr a ^ 2 * tr b ^ 2 * (tr (a * b * a⁻¹ * b⁻¹) - 2) := by
  have hsq (g : SL(2, R)) : (g ^ 2).val = tr g • g.val - 1 := by
    rw [pow_two]
    exact coe_mul_self g
  have H : (a ^ 2).val * (b ^ 2).val - (b ^ 2).val * (a ^ 2).val =
      (tr a * tr b) • (a.val * b.val - b.val * a.val) := by
    simp only [hsq, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, one_mul, smul_sub, smul_smul]
    rw [mul_comm (tr b) (tr a)]
    abel
  simp only [squareWordDefect, trace_commutator_sub_two, H, det_smul, Fintype.card_fin]
  ring

/-- The test is compatible with every change of coefficient ring. -/
theorem map_squareWordDefect {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : SL(2, R)) :
    f (squareWordDefect a b) = squareWordDefect (SpecialLinearGroup.map f a)
      (SpecialLinearGroup.map f b) := by
  simp only [squareWordDefect, map_sub, map_ofNat, ← map_pow, ← map_inv, ← map_mul]
  congr 1
  exact AddMonoidHom.map_trace _ _

private theorem sq_fixes_of_small_orbit {G X : Type*} [Group G] [MulAction G X]
    (x : X) [Finite (MulAction.orbit G x)] (h : Nat.card (MulAction.orbit G x) ≤ 2) (g : G) :
    g ^ 2 • x = x := by
  classical
  let O := MulAction.orbit G x
  let : Fintype O := Fintype.ofFinite O
  let e := MulAction.toPermHom G O g
  have hc : Fintype.card O ≤ 2 := by simpa only [Nat.card_eq_fintype_card] using h
  have hd : Fintype.card (Equiv.Perm O) ∣ 2 := by
    rw [Fintype.card_perm]
    exact Nat.factorial_dvd_factorial (n := 2) hc
  obtain ⟨k, hk⟩ := hd
  have he : e ^ 2 = 1 := by rw [hk, pow_mul, pow_card_eq_one, one_pow]
  let z : O := ⟨x, MulAction.mem_orbit_self x⟩
  have hz := congrArg Subtype.val (Equiv.congr_fun he z)
  rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at hz
  rw [pow_two, mul_smul]
  exact hz

/-- A nonzero squared-word defect rules out projective orbits of size one or two
on the quadratic line used in the large-order projective-image criterion. -/
theorem two_lt_card_orbit_of_squareWordDefect {F Γ : Type*} [Field F] [Finite F] [Group Γ]
    (p : ℕ) [Fact p.Prime] [CharP F p] (σ : Γ →* SL(2, F)) (u v : Γ)
    (hne : squareWordDefect (σ u) (σ v) ≠ 0) (y : QuadraticLine F p) :
    2 < Nat.card (MulAction.orbit ((projectiveQuotient F).comp σ).range y) := by
  let K := FiniteField.Extension F p 2
  let f := algebraMap F K
  let τ := (SpecialLinearGroup.map f).comp σ
  let π := (projectiveQuotient F).comp σ
  by_contra! hsmall
  have hfix (w : Γ) : projectiveQuotient K (τ w ^ 2) • y = y := by
    let g : π.range := ⟨π w, w, rfl⟩
    have H := sq_fixes_of_small_orbit y hsmall g
    change mapProjectiveMatrix f ((π w) ^ 2) • y = y at H
    simpa [π, τ, map_pow] using H
  have heigen (w : Γ) : ∃ c : K, (τ w ^ 2).val *ᵥ y.rep = c • y.rep := by
    apply (smul_mk_eq_iff _ y.rep_ne_zero).mp
    simpa only [Projectivization.mk_rep] using hfix w
  have hred : IsReduciblePair (τ u ^ 2).val (τ v ^ 2).val :=
    ⟨y.rep, y.rep_ne_zero, heigen u, heigen v⟩
  have Hz : squareWordDefect (τ u) (τ v) = 0 :=
    sub_eq_zero.mpr (trace_commutator_eq_two_of_reducible hred)
  apply hne
  apply f.injective
  simpa [map_squareWordDefect, τ] using Hz

/-- Two nonzero traces and an ordinary commutator trace different from two suffice
to exclude short projective orbits. -/
theorem two_lt_card_orbit_of_trace_tests {F Γ : Type*} [Field F] [Finite F] [Group Γ]
    (p : ℕ) [Fact p.Prime] [CharP F p] (σ : Γ →* SL(2, F)) (u v : Γ)
    (hu : tr (σ u) ≠ 0) (hv : tr (σ v) ≠ 0)
    (hc : tr (σ u * σ v * (σ u)⁻¹ * (σ v)⁻¹) ≠ 2) (y : QuadraticLine F p) :
    2 < Nat.card (MulAction.orbit ((projectiveQuotient F).comp σ).range y) := by
  apply two_lt_card_orbit_of_squareWordDefect p σ u v _ y
  rw [squareWordDefect_eq]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)) (sub_ne_zero.mpr hc)

/-- A unit test on a pair of words rules out short orbits at every field evaluation
of the coefficient ring. -/
theorem two_lt_card_orbit_of_isUnit_squareWordDefect
    {R F Γ : Type*} [CommRing R] [Field F] [Finite F] [Group Γ]
    (p : ℕ) [Fact p.Prime] [CharP F p] (ρ : Γ →* SL(2, R)) (u v : Γ)
    (htest : IsUnit (squareWordDefect (ρ u) (ρ v))) (f : R →+* F) (y : QuadraticLine F p) :
    2 < Nat.card (MulAction.orbit (((projectiveQuotient F).comp (SpecialLinearGroup.map f)).comp
      ρ).range y) := by
  apply two_lt_card_orbit_of_squareWordDefect p ((SpecialLinearGroup.map f).comp ρ) u v
  simpa only [MonoidHom.comp_apply, ← map_squareWordDefect] using (htest.map f).ne_zero

end ExoticS4.Characters.ProjectiveLine

namespace ExoticS4.Characters.Marking

open Matrix ProjectiveLine
open scoped MatrixGroups

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

variable {B A : Type} [Field B] [Finite B] [CharP B 41] [CommRing A] [Algebra B A]

/-- At X 1537–1552 the six pairs of words with unit defects on the opened
model supply the point and pair exclusions at every evaluation. The trace charts,
shared split meridians, and curve point-count bound are those of
`card_pin_projective_tests_of_trace_charts`. -/
theorem card_pin_projective_tests_of_unit_word_defects
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] [Nontrivial A] (s : A)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s ((meridian i).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, Localization.Away s))
    (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (hWord : ∀ i, ρ i (word i) =
      Matrix.SpecialLinearGroup.map (algebraMap A (Localization.Away s)) (meridian (shared i)))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i))))
    (g R : ℕ) (hcount : PinSliceHasseWeilLowerBound B (Localization.Away s) g R) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 4 + 1 ≤
        (Nat.card {x : Localization.Away s →ₐ[B] E //
          (∀ i, Subfield.closure {x (algebraMap A (Localization.Away s) (trace i))} = ⊤) ∧
          (∀ j, (Fintype.card E).sqrt + 1 < orderOf
            (Units.map x.toRingHom.toMonoidHom
              (Units.map (algebraMap A (Localization.Away s)).toMonoidHom
                (eigenvalue j)) ^ 2)) ∧
          ∀ i, Function.Surjective
            (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
              (ρ i))} : ℝ) := by
  apply card_pin_projective_tests_of_trace_charts s trace eigenvalue chart meridian meridianChart
    ρ word shared hEigen hWord _ g R hcount
  intro E _ _ _ _ x i y
  exact two_lt_card_orbit_of_isUnit_squareWordDefect 41 (ρ i) (u i) (v i) (htest i) x.toRingHom y

end ExoticS4.Characters.Marking
