module

public import ExoticS4.Paper.Characters.ConcretePinIntegralCycleFace
public import ExoticS4.Paper.Characters.Galois
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Multiquadratic Galois independence, three-test cycle faces, and characteristic-zero reduction

Complete the remaining Galois and characteristic-zero reduction steps of Proposition 3.4(2) of
"Exotic four-spheres detected by Khovanov homology" (paper X, lines 1589–1611; blueprint I.24),
wiring `ExoticS4.Characters.Galois.eq_zero_of_distinct_characters` and
`ConcretePinIntegralCycleFace` directly to the statement shape of `NarrowMarking.independent`
(`ExoticS4.Paper.MatchedPin`):

1. **Multiquadratic Galois sign realizations (characteristic ≠ 2):**
   given `d : Fin 3 → F` with pairwise non-square products `∀ i j, i ≠ j → ¬ IsSquare (d i * d j)`
   (which unifies both the cycle-face case `IsSquare (d 0)` with `d 1, d 2, d 1 * d 2` non-square
   and the general pairwise non-square ratio case) and square roots `s i ^ 2 = algebraMap F E (d i)`
   in an algebraically closed algebraic extension `E / F`, every pair `i ≠ j` is separated by some
   `σ : E ≃ₐ[F] E` acting with opposite signs on `s i` and `s j`. Moreover, for eigenvalue ratios
   `r i` satisfying `r i + (r i)⁻¹ = t i ^ 2 - 2`, `σ (r i) = r i ↔ σ (s i) = s i` and
   `σ (r i) = (r i)⁻¹ ↔ σ (s i) = -s i`.
2. **Multiplicative independence modulo algebraic constants (`X` l.1598–1606):**
   the subgroup of `Additive Eˣ` consisting of units algebraic over a base subfield `k ⊆ F` is
   saturated and `Aut(E / F)`-invariant. Applying `eq_zero_of_distinct_characters` yields
   `∀ e : Fin 3 → ℤ, e ≠ 0 → ¬ IsAlgebraic k (∏ i, r i ^ e i)`.
3. **Three-test non-square cycle-face lemma and mod-41 independence:**
   instantiating
   `exists_unconditional_cycleFace_trace_prescriptions_of_nonzero_defects_functionField`
   with `N = 3` odd-degree test fields `(split, split)`, `(split, nonsplit)`, `(nonsplit, split)`
   shows simultaneously that `d₁`, `d₂`, and `d₁ * d₂` are non-squares in the geometric function
   field `G`, giving pairwise non-square discriminant products on `(μ, w⁻¹, μ * w⁻¹)` and hence
   multiplicative independence of the three edge eigenvalue ratios over `B₀` (and `ZMod 41`) in
   `AlgebraicClosure G`, together with direct specialization to `IntegralMatchedPin A B`.
4. **Characteristic-zero reduction (`X` l.1606–1611, `NarrowMarking.independent` bridge):**
   for a characteristic-zero domain `R ↪ K`, a reduction `φ : R →+* F` to prime characteristic `p`,
   and matrices `M : Fin 3 → SL(2, R)`, the eigenvalue ratios `r i ∈ AlgebraicClosure K` are units
   in `integralClosure R (AlgebraicClosure K)`. Lying-Over extends `φ` to a ring homomorphism
   `ψ : integralClosure R (AlgebraicClosure K) →+* E`, and primitive-part reduction sends any
   `ℚ`-algebraic relation on `∏ i, r i ^ e i` to a nontrivial `ZMod p`-algebraic relation on
   `∏ i, ψ (r i) ^ e i`. Hence mod-`p` multiplicative independence (or pairwise non-square mod-`p`
   discriminants with transcendental squared traces) implies the exact `NarrowMarking.independent`
   condition `∀ e : Fin 3 → ℤ, e ≠ 0 → ¬ IsAlgebraic ℚ (∏ i, r i ^ e i)`.
-/

@[expose] public section

open Matrix Polynomial
open scoped MatrixGroups IntermediateField

namespace ExoticS4.Characters

/-! ### 1. Multiquadratic Galois sign realizations (characteristic ≠ 2) -/

section MultiquadraticGalois

/-- Private type synonym used to attach a twisted `K`-algebra structure on `E` without creating a
typeclass diamond with the canonical `IntermediateField.algebra` instance. -/
private def TwistedTarget (E : Type*) := E

/-- Extend an `F`-algebra homomorphism `φ : K →ₐ[F] E` from an intermediate field `K` of an
algebraically closed algebraic extension `E / F` to an `F`-automorphism `σ : E ≃ₐ[F] E`. -/
theorem extend_intermediateField_algHom_to_algEquiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsAlgClosed E] [Algebra.IsAlgebraic F E] (K : IntermediateField F E) (φ : K →ₐ[F] E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : K, σ x = φ x := by
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.tower_top (K := F) (L := K) (A := E)
  let : Field (TwistedTarget E) := inferInstanceAs (Field E)
  let : IsAlgClosed (TwistedTarget E) := inferInstanceAs (IsAlgClosed E)
  let : Algebra K (TwistedTarget E) := φ.toRingHom.toAlgebra
  let ψ : E →ₐ[K] TwistedTarget E := IsAlgClosed.lift (R := K) (S := E) (M := TwistedTarget E)
  let ψF : E →ₐ[F] E :=
    { toFun := fun x ↦ ψ x
      map_one' := ψ.map_one
      map_mul' := ψ.map_mul
      map_zero' := ψ.map_zero
      map_add' := ψ.map_add
      commutes' := fun a ↦ by
        have hcomm : ψ (algebraMap K E (algebraMap F K a)) =
            algebraMap K (TwistedTarget E) (algebraMap F K a) := ψ.commutes (algebraMap F K a)
        have h1 : algebraMap K E (algebraMap F K a) = algebraMap F E a :=
          (IsScalarTower.algebraMap_apply F K E a).symm
        exact (congrArg ψ h1).symm.trans (hcomm.trans (φ.commutes a)) }
  have hbij : Function.Bijective ψF := Algebra.IsAlgebraic.algHom_bijective ψF
  refine ⟨AlgEquiv.ofBijective ψF hbij, fun x ↦ ?_⟩
  change ψ (algebraMap K E x) = φ x
  exact ψ.commutes x

private theorem mem_adjoin_sqrt_form {F E : Type*} [Field F] [Field E] [Algebra F E]
    {a : F} {sa : E} (hsa : sa ^ 2 = algebraMap F E a) {x : E} (hx : x ∈ F⟮sa⟯) :
    ∃ u v : F, x = algebraMap F E u + algebraMap F E v * sa := by
  by_cases hmem : ∃ c : F, sa = algebraMap F E c
  · obtain ⟨c, rfl⟩ := hmem
    have hle : F⟮algebraMap F E c⟯ ≤ ⊥ :=
      IntermediateField.adjoin_le_iff.mpr (by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact IntermediateField.algebraMap_mem ⊥ c)
    obtain ⟨u, hu⟩ := IntermediateField.mem_bot.mp (hle hx)
    exact ⟨u, 0, by simp [hu]⟩
  · push Not at hmem
    have hnorm : ∀ u v : F, algebraMap F E u + algebraMap F E v * sa ≠ 0 →
        u ^ 2 - v ^ 2 * a ≠ 0 := by
      intro u v hne hzero
      by_cases hv : v = 0
      · rw [hv, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at hzero
        have hu : u = 0 := sq_eq_zero_iff.mp hzero
        exact hne (by simp [hu, hv])
      · have hsq : (u / v) ^ 2 = a := by
          field_simp [hv]
          linear_combination hzero
        have hsa_sq : sa ^ 2 = algebraMap F E (u / v) ^ 2 := by
          rw [hsa, ← map_pow, hsq]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsa_sq with h1 | h1
        · exact hmem (u / v) h1
        · exact hmem (-(u / v)) (by simpa [map_neg] using h1)
    let S : IntermediateField F E :=
      { carrier := {y : E | ∃ u v : F, y = algebraMap F E u + algebraMap F E v * sa}
        zero_mem' := ⟨0, 0, by simp⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
          refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
          simp only [map_add]
          ring
        mul_mem' := by
          rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
          refine ⟨u₁ * u₂ + v₁ * v₂ * a, u₁ * v₂ + v₁ * u₂, ?_⟩
          have h1 : (algebraMap F E u₁ + algebraMap F E v₁ * sa) *
              (algebraMap F E u₂ + algebraMap F E v₂ * sa) =
              algebraMap F E u₁ * algebraMap F E u₂ +
              algebraMap F E v₁ * algebraMap F E v₂ * sa ^ 2 +
              (algebraMap F E u₁ * algebraMap F E v₂ +
                algebraMap F E v₁ * algebraMap F E u₂) * sa := by ring
          rw [h1, hsa]
          simp only [map_add, map_mul]
        inv_mem' := by
          rintro y ⟨u, v, rfl⟩
          by_cases hy : algebraMap F E u + algebraMap F E v * sa = 0
          · rw [hy, _root_.inv_zero]
            exact ⟨0, 0, by simp⟩
          · have hd : u ^ 2 - v ^ 2 * a ≠ 0 := hnorm u v hy
            let Δ : F := u ^ 2 - v ^ 2 * a
            refine ⟨u / Δ, -v / Δ, ?_⟩
            apply inv_eq_of_mul_eq_one_right
            have hmul : (algebraMap F E u + algebraMap F E v * sa) *
                (algebraMap F E (u / Δ) + algebraMap F E (-v / Δ) * sa) =
                algebraMap F E (u * (u / Δ)) + algebraMap F E (v * (-v / Δ)) * sa ^ 2 +
                algebraMap F E (u * (-v / Δ) + v * (u / Δ)) * sa := by
              simp only [map_add, map_mul]
              ring
            rw [hmul, hsa, ← map_mul, ← map_add]
            have h1 : u * (u / Δ) + v * (-v / Δ) * a = 1 := by
              dsimp only [Δ]
              field_simp [hd]
              ring
            have h2 : u * (-v / Δ) + v * (u / Δ) = 0 := by
              dsimp only [Δ]
              field_simp [hd]
              ring
            rw [h1, h2, map_one, map_zero, zero_mul, add_zero]
        algebraMap_mem' := fun c ↦ ⟨c, 0, by simp⟩ }
    have hle : F⟮sa⟯ ≤ S :=
      IntermediateField.adjoin_le_iff.mpr (by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact ⟨0, 1, by simp⟩)
    exact hle hx

/-- If `b` and `a * b` are both non-squares in a field `F` of characteristic `≠ 2`, then `b`
remains a non-square in `F⟮sa⟯` where `sa ^ 2 = a`. -/
theorem not_isSquare_in_adjoin_sqrt {F E : Type*} [Field F] [NeZero (2 : F)] [Field E]
    [Algebra F E] {a b : F} (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {sa : E} (hsa : sa ^ 2 = algebraMap F E a) :
    ∀ x ∈ F⟮sa⟯, x ^ 2 ≠ algebraMap F E b := by
  intro x hx hxsq
  obtain ⟨u, v, rfl⟩ := mem_adjoin_sqrt_form hsa hx
  have htwo : (2 : F) ≠ 0 := NeZero.ne 2
  have hexp : algebraMap F E (u ^ 2 + v ^ 2 * a) + algebraMap F E (2 * u * v) * sa =
      algebraMap F E b := by
    have h1 : (algebraMap F E u + algebraMap F E v * sa) ^ 2 =
        algebraMap F E u ^ 2 + algebraMap F E v ^ 2 * sa ^ 2 +
        2 * algebraMap F E u * algebraMap F E v * sa := by ring
    rw [← hxsq, h1, hsa]
    simp only [map_add, map_mul, map_pow, map_ofNat]
  by_cases huv : 2 * u * v = 0
  · have hmul : u * v = 0 := by
      have : 2 * (u * v) = 0 := by linear_combination huv
      exact (mul_eq_zero.mp this).resolve_left htwo
    rcases mul_eq_zero.mp hmul with rfl | rfl
    · rw [huv, map_zero, zero_mul, add_zero] at hexp
      have heq : v ^ 2 * a = b := (algebraMap F E).injective (by simpa using hexp)
      exact hab ⟨v * a, by linear_combination a * heq.symm⟩
    · rw [huv, map_zero, zero_mul, add_zero] at hexp
      have heq : u ^ 2 = b := (algebraMap F E).injective (by simpa using hexp)
      exact hb ⟨u, by linear_combination heq.symm⟩
  · have hsa_eq : sa = algebraMap F E ((b - (u ^ 2 + v ^ 2 * a)) / (2 * u * v)) := by
      have hsub : algebraMap F E (2 * u * v) * sa =
          algebraMap F E (b - (u ^ 2 + v ^ 2 * a)) := by
        rw [map_sub]
        linear_combination hexp
      have hne : algebraMap F E (2 * u * v) ≠ 0 :=
        (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr huv
      rw [map_div₀]
      exact eq_div_of_mul_eq hne (by rw [mul_comm, hsub])
    set c : F := (b - (u ^ 2 + v ^ 2 * a)) / (2 * u * v)
    have hsq : (u + v * c) ^ 2 = b := (algebraMap F E).injective (by
      rw [map_pow, map_add, map_mul, ← hsa_eq, hxsq])
    exact hb ⟨u + v * c, by linear_combination hsq.symm⟩

/-- If `b` and `a * b` are non-squares in `F` (`char F ≠ 2`), then there is an `F`-automorphism of
any algebraically closed algebraic extension `E / F` fixing `sa` and negating `sb`, where
`sa ^ 2 = a` and `sb ^ 2 = b`. -/
theorem exists_algEquiv_fix_neg_of_not_isSquare {F E : Type*} [Field F] [NeZero (2 : F)]
    [Field E] [Algebra F E] [IsAlgClosed E] [Algebra.IsAlgebraic F E]
    {a b : F} (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {sa sb : E} (hsa : sa ^ 2 = algebraMap F E a) (hsb : sb ^ 2 = algebraMap F E b) :
    ∃ σ : E ≃ₐ[F] E, σ sa = sa ∧ σ sb = -sb := by
  let K₁ : IntermediateField F E := F⟮sa⟯
  have hsb_not_mem : sb ∉ K₁ := fun hmem ↦
    not_isSquare_in_adjoin_sqrt hb hab hsa sb hmem hsb
  have huniq : ∀ x₁ y₁ x₂ y₂ : K₁, (x₁ : E) + (y₁ : E) * sb = (x₂ : E) + (y₂ : E) * sb →
      x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ heq
    by_cases hy : y₁ = y₂
    · subst hy
      exact ⟨Subtype.ext (by linear_combination heq), rfl⟩
    · exfalso
      have hne : (y₁ : E) - (y₂ : E) ≠ 0 := by
        intro h0
        exact hy (Subtype.ext (sub_eq_zero.mp h0))
      have hsb_eq : sb = (((x₂ - x₁) / (y₁ - y₂) : K₁) : E) := by
        push_cast
        symm
        apply div_eq_of_eq_mul hne
        linear_combination -heq
      exact hsb_not_mem (hsb_eq ▸ ((x₂ - x₁) / (y₁ - y₂)).property)
  have hnorm : ∀ x y : K₁, (x : E) + (y : E) * sb ≠ 0 →
      (x : E) ^ 2 - (y : E) ^ 2 * algebraMap F E b ≠ 0 := by
    intro x y hne hzero
    by_cases hy : y = 0
    · have hx0 : (x : E) = 0 := by
        have h1 : (x : E) ^ 2 = 0 := by simpa [hy] using hzero
        exact sq_eq_zero_iff.mp h1
      exact hne (by simp [hx0, hy])
    · have hyE : (y : E) ≠ 0 := fun h0 ↦ hy (Subtype.ext h0)
      have hsq : (((x / y : K₁) : E)) ^ 2 = algebraMap F E b := by
        push_cast
        field_simp [hyE]
        linear_combination hzero
      exact not_isSquare_in_adjoin_sqrt hb hab hsa ((x / y : K₁) : E) (x / y).property hsq
  let bK₁ : K₁ := algebraMap F K₁ b
  have hbK₁ : (bK₁ : E) = algebraMap F E b := rfl
  let K₂ : IntermediateField F E :=
    { carrier := {z : E | ∃ x y : K₁, z = (x : E) + (y : E) * sb}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
        exact ⟨x₁ + x₂, y₁ + y₂, by push_cast; ring⟩
      mul_mem' := by
        rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
        refine ⟨x₁ * x₂ + y₁ * y₂ * bK₁, x₁ * y₂ + y₁ * x₂, ?_⟩
        push_cast
        rw [hbK₁, ← hsb]
        ring
      inv_mem' := by
        rintro z ⟨x, y, rfl⟩
        by_cases hz : (x : E) + (y : E) * sb = 0
        · rw [hz, _root_.inv_zero]
          exact ⟨0, 0, by simp⟩
        · let Δ : K₁ := x ^ 2 - y ^ 2 * bK₁
          have hΔE : (Δ : E) ≠ 0 := by
            simpa [Δ, hbK₁] using hnorm x y hz
          refine ⟨x / Δ, -y / Δ, ?_⟩
          apply inv_eq_of_mul_eq_one_right
          push_cast
          have hΔval : (Δ : E) = (x : E) ^ 2 - (y : E) ^ 2 * sb ^ 2 := by
            simp [Δ, hbK₁, hsb]
          field_simp [hΔE]
          linear_combination -hΔval
      algebraMap_mem' := fun c ↦ ⟨algebraMap F K₁ c, 0, by simp⟩ }
  classical
  let coeffX (z : K₂) : K₁ := z.property.choose
  let coeffY (z : K₂) : K₁ := z.property.choose_spec.choose
  have hdecomp (z : K₂) : (z : E) = (coeffX z : E) + (coeffY z : E) * sb :=
    z.property.choose_spec.choose_spec
  have hcoeff_eq {z : K₂} {x y : K₁} (h : (z : E) = (x : E) + (y : E) * sb) :
      coeffX z = x ∧ coeffY z = y :=
    huniq _ _ _ _ ((hdecomp z).symm.trans h)
  let φ : K₂ →ₐ[F] E :=
    { toFun := fun z ↦ (coeffX z : E) - (coeffY z : E) * sb
      map_one' := by
        have h := hcoeff_eq (z := (1 : K₂)) (x := 1) (y := 0) (by simp)
        simp [h.1, h.2]
      map_zero' := by
        have h := hcoeff_eq (z := (0 : K₂)) (x := 0) (y := 0) (by simp)
        simp [h.1, h.2]
      map_add' := fun z₁ z₂ ↦ by
        have h := hcoeff_eq (z := z₁ + z₂) (x := coeffX z₁ + coeffX z₂)
          (y := coeffY z₁ + coeffY z₂) (by
            change (z₁ : E) + (z₂ : E) = _
            rw [hdecomp z₁, hdecomp z₂]
            push_cast
            ring)
        rw [h.1, h.2]
        push_cast
        ring
      map_mul' := fun z₁ z₂ ↦ by
        have h := hcoeff_eq (z := z₁ * z₂)
          (x := coeffX z₁ * coeffX z₂ + coeffY z₁ * coeffY z₂ * bK₁)
          (y := coeffX z₁ * coeffY z₂ + coeffY z₁ * coeffX z₂) (by
            change (z₁ : E) * (z₂ : E) = _
            rw [hdecomp z₁, hdecomp z₂]
            push_cast
            rw [hbK₁, ← hsb]
            ring)
        rw [h.1, h.2]
        push_cast
        rw [hbK₁, ← hsb]
        ring
      commutes' := fun c ↦ by
        have h := hcoeff_eq (z := algebraMap F K₂ c) (x := algebraMap F K₁ c) (y := 0) (by simp)
        simp [h.1, h.2] }
  obtain ⟨σ, hσ⟩ := extend_intermediateField_algHom_to_algEquiv K₂ φ
  have hsaK₂ : sa ∈ K₂ := ⟨⟨sa, IntermediateField.mem_adjoin_simple_self F sa⟩, 0, by simp⟩
  have hsbK₂ : sb ∈ K₂ := ⟨0, 1, by simp⟩
  refine ⟨σ, ?_, ?_⟩
  · have h1 := hσ ⟨sa, hsaK₂⟩
    have hcoeff := hcoeff_eq (z := ⟨sa, hsaK₂⟩)
      (x := ⟨sa, IntermediateField.mem_adjoin_simple_self F sa⟩) (y := 0) (by simp)
    simpa [φ, hcoeff.1, hcoeff.2] using h1
  · have h2 := hσ ⟨sb, hsbK₂⟩
    have hcoeff := hcoeff_eq (z := ⟨sb, hsbK₂⟩) (x := 0) (y := 1) (by simp)
    simpa [φ, hcoeff.1, hcoeff.2] using h2

/-- If `a * b` is a non-square in `F` (`char F ≠ 2`), then there is an `F`-automorphism of any
algebraically closed algebraic extension `E / F` acting with opposite signs on `sa` and `sb`,
where `sa ^ 2 = a` and `sb ^ 2 = b`. -/
theorem exists_algEquiv_opposite_signs_of_not_isSquare_mul {F E : Type*} [Field F] [NeZero (2 : F)]
    [Field E] [Algebra F E] [IsAlgClosed E] [Algebra.IsAlgebraic F E]
    {a b : F} (hab : ¬ IsSquare (a * b))
    {sa sb : E} (hsa : sa ^ 2 = algebraMap F E a) (hsb : sb ^ 2 = algebraMap F E b) :
    ∃ σ : E ≃ₐ[F] E, (σ sa = sa ∧ σ sb = -sb) ∨ (σ sa = -sa ∧ σ sb = sb) := by
  by_cases hb : IsSquare b
  · have ha : ¬ IsSquare a := fun ha ↦ hab (ha.mul hb)
    have hba : ¬ IsSquare (b * a) := by rwa [mul_comm]
    obtain ⟨σ, hσb, hσa⟩ := exists_algEquiv_fix_neg_of_not_isSquare ha hba hsb hsa
    exact ⟨σ, Or.inr ⟨hσa, hσb⟩⟩
  · obtain ⟨σ, hσa, hσb⟩ := exists_algEquiv_fix_neg_of_not_isSquare hb hab hsa hsb
    exact ⟨σ, Or.inl ⟨hσa, hσb⟩⟩

/-- Unifying the cycle-face pattern: if `d 0` is a nonzero square and `d 1, d 2, d 1 * d 2` are
non-squares in a field `F`, then all pairwise products `d i * d j` (`i ≠ j`) are non-squares. -/
theorem pairwise_not_isSquare_mul_of_isSquare_zero {F : Type*} [Field F] {d : Fin 3 → F}
    (hd0_sq : IsSquare (d 0)) (hd0_ne : d 0 ≠ 0)
    (hd1 : ¬ IsSquare (d 1)) (hd2 : ¬ IsSquare (d 2)) (hd12 : ¬ IsSquare (d 1 * d 2)) :
    ∀ i j : Fin 3, i ≠ j → ¬ IsSquare (d i * d j) := by
  obtain ⟨u, hu⟩ := hd0_sq
  have hu0 : u ≠ 0 := fun h ↦ hd0_ne (by simp [hu, h])
  have mul_d0 : ∀ x : F, IsSquare (d 0 * x) → IsSquare x := by
    rintro x ⟨v, hv⟩
    refine ⟨v / u, ?_⟩
    rw [div_mul_div_comm, ← hv, hu]
    field_simp [hu0]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact fun h ↦ hd1 (mul_d0 (d 1) h)
  · exact fun h ↦ hd2 (mul_d0 (d 2) h)
  · rw [mul_comm]; exact fun h ↦ hd1 (mul_d0 (d 1) h)
  · exact absurd rfl hij
  · exact hd12
  · rw [mul_comm]; exact fun h ↦ hd2 (mul_d0 (d 2) h)
  · rw [mul_comm]; exact hd12
  · exact absurd rfl hij

/-- Given three elements `d : Fin 3 → F` with pairwise non-square products and square roots
`s i ^ 2 = algebraMap F E (d i)` in an algebraically closed algebraic extension `E / F`
(`char F ≠ 2`), every pair `i ≠ j` is separated by an `F`-automorphism `σ : E ≃ₐ[F] E` acting with
opposite signs on `s i` and `s j`. -/
theorem exists_algEquiv_separate_signs_fin3 {F E : Type*} [Field F] [NeZero (2 : F)]
    [Field E] [Algebra F E] [IsAlgClosed E] [Algebra.IsAlgebraic F E]
    {d : Fin 3 → F} (hnsq : ∀ i j : Fin 3, i ≠ j → ¬ IsSquare (d i * d j))
    {s : Fin 3 → E} (hs : ∀ i, s i ^ 2 = algebraMap F E (d i))
    {i j : Fin 3} (hij : i ≠ j) :
    ∃ σ : E ≃ₐ[F] E,
      ((σ (s i) = s i ∧ σ (s j) = -s j) ∨ (σ (s i) = -s i ∧ σ (s j) = s j)) ∧
      σ (s i) / s i ≠ σ (s j) / s j := by
  have hdi : d i ≠ 0 := fun h ↦ hnsq i j hij (by simp [h])
  have hdj : d j ≠ 0 := fun h ↦ hnsq i j hij (by simp [h])
  have hsi : s i ≠ 0 := fun h ↦
    (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hdi
      (by simpa [h] using (hs i).symm)
  have hsj : s j ≠ 0 := fun h ↦
    (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hdj
      (by simpa [h] using (hs j).symm)
  have htwoE : (2 : E) ≠ 0 := by
    have : algebraMap F E 2 ≠ 0 :=
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr (NeZero.ne 2)
    simpa only [map_ofNat] using this
  have hone_ne_neg : (1 : E) ≠ -1 := fun h ↦ htwoE (by linear_combination h)
  obtain ⟨σ, hσ⟩ := exists_algEquiv_opposite_signs_of_not_isSquare_mul (hnsq i j hij) (hs i) (hs j)
  refine ⟨σ, hσ, ?_⟩
  rcases hσ with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · rw [hi, hj, div_self hsi, neg_div, div_self hsj]
    exact hone_ne_neg
  · rw [hi, hj, neg_div, div_self hsi, div_self hsj]
    exact hone_ne_neg.symm

/-- For an eigenvalue ratio `r` with `r + r⁻¹ = t ^ 2 - 2` (`t ≠ 0`, `t ^ 2 - 4 ≠ 0`) and a square
root `s` of `t ^ 2 - 4`, we have `(r - r⁻¹) ^ 2 = (t * s) ^ 2`, and every `F`-automorphism `σ`
satisfies `σ r = r ↔ σ s = s` and `σ r = r⁻¹ ↔ σ s = -s`. -/
theorem algEquiv_eigenvalueRatio_iff_sqrt {F E : Type*} [Field F] [NeZero (2 : F)]
    [Field E] [Algebra F E] {t : F} (ht : t ≠ 0) (hd : t ^ 2 - 4 ≠ 0)
    {s r : E} (hs : s ^ 2 = algebraMap F E (t ^ 2 - 4))
    (hr0 : r ≠ 0) (hr : r + r⁻¹ = algebraMap F E (t ^ 2 - 2)) :
    (r - r⁻¹) ^ 2 = (algebraMap F E t * s) ^ 2 ∧
    ∀ σ : E ≃ₐ[F] E, (σ r = r ↔ σ s = s) ∧ (σ r = r⁻¹ ↔ σ s = -s) := by
  have hsq : (r - r⁻¹) ^ 2 = (algebraMap F E t * s) ^ 2 := by
    have h1 : (r - r⁻¹) ^ 2 = (r + r⁻¹) ^ 2 - 4 := by
      have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0
      linear_combination -4 * hmul
    rw [h1, hr, mul_pow, hs, ← map_pow, ← map_pow, ← map_mul]
    have h4 : (4 : E) = algebraMap F E 4 := (map_ofNat (algebraMap F E) 4).symm
    rw [h4, ← map_sub]
    congr 1
    ring
  have htwoE : (2 : E) ≠ 0 := by
    have : algebraMap F E 2 ≠ 0 :=
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr (NeZero.ne 2)
    simpa only [map_ofNat] using this
  have hts0 : algebraMap F E t * s ≠ 0 := by
    apply mul_ne_zero ((map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr ht)
    intro hs0
    have hd0 : algebraMap F E (t ^ 2 - 4) = 0 := by simpa [hs0] using hs.symm
    exact hd ((algebraMap F E).injective (hd0.trans (map_zero _).symm))
  have ht0E : algebraMap F E t ≠ 0 :=
    (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr ht
  have hs0 : s ≠ 0 := right_ne_zero_of_mul hts0
  have hdiff0 : r - r⁻¹ ≠ 0 := fun h0 ↦ hts0 (sq_eq_zero_iff.mp (by simpa [h0] using hsq.symm))
  have hneq_neg : ∀ x : E, x ≠ 0 → x ≠ -x := fun x hx h ↦
    htwoE (mul_right_cancel₀ hx (by linear_combination h))
  refine ⟨hsq, fun σ ↦ ?_⟩
  have hfix : σ (r + r⁻¹) = r + r⁻¹ := by rw [hr, σ.commutes]
  have hcases : σ r = r ∨ σ r = r⁻¹ := map_eq_or_eq_inv σ.toRingHom hr0 hfix
  have hscases : σ s = s ∨ σ s = -s := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hs, σ.commutes]
  have hpm : r - r⁻¹ = algebraMap F E t * s ∨ r - r⁻¹ = -(algebraMap F E t * s) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hact_diff : σ (r - r⁻¹) = r - r⁻¹ ↔ σ s = s := by
    rcases hpm with h | h
    · rw [h, map_mul, σ.commutes]
      exact ⟨fun heq ↦ mul_left_cancel₀ ht0E heq, fun heq ↦ by rw [heq]⟩
    · rw [h, map_neg, map_mul, σ.commutes, neg_inj]
      exact ⟨fun heq ↦ mul_left_cancel₀ ht0E heq, fun heq ↦ by rw [heq]⟩
  have hact_r : σ r = r ↔ σ (r - r⁻¹) = r - r⁻¹ := by
    constructor
    · intro h
      rw [map_sub, map_inv₀, h]
    · intro h
      rcases hcases with h1 | h1
      · exact h1
      · exfalso
        have hneg : σ (r - r⁻¹) = -(r - r⁻¹) := by
          rw [map_sub, map_inv₀, h1, inv_inv]
          ring
        exact hneq_neg (r - r⁻¹) hdiff0 (h.symm.trans hneg)
  have hiff1 : σ r = r ↔ σ s = s := hact_r.trans hact_diff
  refine ⟨hiff1, ?_⟩
  constructor
  · intro hr_inv
    rcases hscases with hs_eq | hs_neg
    · exfalso
      have hr_eq : σ r = r := hiff1.mpr hs_eq
      exact hdiff0 (sub_eq_zero.mpr (hr_eq.symm.trans hr_inv))
    · exact hs_neg
  · intro hs_neg
    rcases hcases with hr_eq | hr_inv
    · exfalso
      have hs_eq : σ s = s := hiff1.mp hr_eq
      exact hneq_neg s hs0 (hs_eq.symm.trans hs_neg)
    · exact hr_inv

end MultiquadraticGalois

/-! ### 2. Multiplicative independence modulo algebraic constants (X l.1598–1606) -/

section MultiplicativeIndependence

private theorem isAlgebraic_inv_of_isAlgebraic {k E : Type*} [Field k] [Field E] [Algebra k E]
    {x : E} (hx : IsAlgebraic k x) : IsAlgebraic k x⁻¹ := by
  by_cases hx0 : x = 0
  · rw [hx0, _root_.inv_zero]
    exact isAlgebraic_zero
  · have hint : IsIntegral k x := (isAlgebraic_iff_isIntegral (K := k)).mp hx
    have : FiniteDimensional k k⟮x⟯ := IntermediateField.adjoin.finiteDimensional hint
    have halgK : Algebra.IsAlgebraic k k⟮x⟯ := Algebra.IsAlgebraic.of_finite k k⟮x⟯
    let y : k⟮x⟯ := ⟨x⁻¹, inv_mem (IntermediateField.mem_adjoin_simple_self k x)⟩
    exact (IntermediateField.isAlgebraic_iff (x := y)).mp (halgK.isAlgebraic y)

private theorem isAlgebraic_of_isAlgebraic_pow_nat {k E : Type*} [Field k] [Field E] [Algebra k E]
    {x : E} {m : ℕ} (hm : m ≠ 0) (h : IsAlgebraic k (x ^ m)) : IsAlgebraic k x := by
  obtain ⟨p, hp0, hp⟩ := h
  refine ⟨p.comp (X ^ m), ?_, ?_⟩
  · intro hcomp
    have hdeg : (X ^ m : k[X]).natDegree ≠ 0 := by simp [hm]
    have h1 := congrArg Polynomial.natDegree hcomp
    by_cases hpdeg : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hpdeg] at hp0 hcomp
      simp only [Polynomial.C_comp] at hcomp
      exact hp0 hcomp
    · rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at h1
      exact mul_ne_zero hpdeg hdeg h1
  · rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hp]

/-- The additive subgroup of `Additive Eˣ` consisting of units algebraic over `k`. -/
def algebraicUnitsSubgroup (k E : Type*) [Field k] [Field E] [Algebra k E] :
    AddSubgroup (Additive Eˣ) where
  carrier := {u : Additive Eˣ | IsAlgebraic k ((Additive.toMul u : Eˣ) : E)}
  zero_mem' := isAlgebraic_one
  add_mem' := fun {a b} ha hb ↦ by
    change IsAlgebraic k (((Additive.toMul a * Additive.toMul b : Eˣ) : E))
    rw [Units.val_mul]
    exact ha.mul hb
  neg_mem' := fun {a} ha ↦ by
    change IsAlgebraic k ((((Additive.toMul a)⁻¹ : Eˣ) : E))
    rw [Units.val_inv_eq_inv_val]
    exact isAlgebraic_inv_of_isAlgebraic ha

/-- `algebraicUnitsSubgroup k E` is saturated in `Additive Eˣ`: if `u ^ n` is algebraic over `k`
for some `n : ℤ`, `n ≠ 0`, then `u` is algebraic over `k`. -/
theorem algebraicUnitsSubgroup_saturated (k E : Type*) [Field k] [Field E] [Algebra k E]
    (n : ℤ) (a : Additive Eˣ) (hn : n ≠ 0) (h : n • a ∈ algebraicUnitsSubgroup k E) :
    a ∈ algebraicUnitsSubgroup k E := by
  change IsAlgebraic k (((Additive.toMul a ^ n : Eˣ) : E)) at h
  change IsAlgebraic k ((Additive.toMul a : Eˣ) : E)
  rw [Units.val_zpow_eq_zpow_val] at h
  cases n with
  | ofNat m =>
    have hm : m ≠ 0 := fun h0 ↦ hn (by simp [h0])
    exact isAlgebraic_of_isAlgebraic_pow_nat hm (by simpa using h)
  | negSucc m =>
    have hinv : IsAlgebraic k (((Additive.toMul a : Eˣ) : E)⁻¹ ^ (m + 1)) := by
      simpa [zpow_negSucc, inv_pow] using h
    have halg_inv : IsAlgebraic k (((Additive.toMul a : Eˣ) : E)⁻¹) :=
      isAlgebraic_of_isAlgebraic_pow_nat (Nat.succ_ne_zero m) hinv
    simpa only [inv_inv] using isAlgebraic_inv_of_isAlgebraic halg_inv

/-- Every `F`-automorphism of `E` preserves `algebraicUnitsSubgroup k E` whenever `k ⊆ F ⊆ E`. -/
theorem algebraicUnitsSubgroup_map_algEquiv {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    (σ : E ≃ₐ[F] E) (a : Additive Eˣ) (ha : a ∈ algebraicUnitsSubgroup k E) :
    MonoidHom.toAdditive (Units.map σ.toRingHom.toMonoidHom) a ∈
      algebraicUnitsSubgroup k E := by
  obtain ⟨p, hp0, hp⟩ := ha
  refine ⟨p, hp0, ?_⟩
  change Polynomial.aeval (σ ((Additive.toMul a : Eˣ) : E)) p = 0
  have hcomp := Polynomial.aeval_algHom_apply (σ.restrictScalars k).toAlgHom
    ((Additive.toMul a : Eˣ) : E) p
  exact hcomp.trans (by rw [hp, map_zero])

/-- If `r + r⁻¹ = t ^ 2 - 2` and `t ^ 2` is transcendental over `k`, then `r` is not algebraic
over `k`. -/
theorem not_isAlgebraic_of_add_inv_eq_transcendental_sq_sub_two {k F E : Type*} [Field k]
    [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {t : F} (ht : Transcendental k (t ^ 2)) {r : E}
    (hr : r + r⁻¹ = algebraMap F E (t ^ 2 - 2)) :
    ¬ IsAlgebraic k r := by
  intro halg
  have hsum : IsAlgebraic k (r + r⁻¹) := halg.add (isAlgebraic_inv_of_isAlgebraic halg)
  rw [hr, map_sub, map_ofNat] at hsum
  have hsqE : IsAlgebraic k (algebraMap F E (t ^ 2)) := by
    have h2 : IsAlgebraic k (2 : E) := isAlgebraic_natCast 2
    simpa only [sub_add_cancel] using hsum.add h2
  exact ht ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom k F E)
    (algebraMap F E).injective).mp hsqE)

/-- **Multiplicative independence modulo algebraic constants (paper X, lines 1598–1606).**
Given `t : Fin 3 → F` over a field `F` of characteristic `≠ 2` containing a base field `k`, such
that each `t i ^ 2` is transcendental over `k` and the three discriminants `t i ^ 2 - 4` have
pairwise non-square products in `F`, the eigenvalue ratios `r : Fin 3 → E` in any algebraically
closed algebraic extension `E / F` are multiplicatively independent modulo elements algebraic over
`k`: for every `e : Fin 3 → ℤ` with `e ≠ 0`, `∏ i, r i ^ e i` is not algebraic over `k`. -/
theorem not_isAlgebraic_prod_zpow_of_not_isSquare_mul
    {k F E : Type*} [Field k] [Field F] [NeZero (2 : F)] [Algebra k F]
    [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [IsAlgClosed E] [Algebra.IsAlgebraic F E]
    (t : Fin 3 → F)
    (ht : ∀ i, Transcendental k (t i ^ 2))
    (hnsq : ∀ i j : Fin 3, i ≠ j → ¬ IsSquare ((t i ^ 2 - 4) * (t j ^ 2 - 4)))
    (r : Fin 3 → E)
    (hr : ∀ i, r i ≠ 0 ∧ r i + (r i)⁻¹ = algebraMap F E (t i ^ 2 - 2))
    (e : Fin 3 → ℤ) (he : e ≠ 0) :
    ¬ IsAlgebraic k (∏ i, r i ^ e i) := by
  classical
  have ht0 : ∀ i, t i ≠ 0 := fun i h0 ↦ ht i (by simpa [h0] using isAlgebraic_zero (R := k))
  have hd0 : ∀ i, t i ^ 2 - 4 ≠ 0 := fun i h0 ↦
    ht i (by
      have h4 : t i ^ 2 = 4 := sub_eq_zero.mp h0
      simpa [h4] using isAlgebraic_natCast (R := k) (A := F) 4)
  choose s hs using fun i ↦
    IsAlgClosed.exists_pow_nat_eq (algebraMap F E (t i ^ 2 - 4)) (by decide : 0 < 2)
  let act : (E ≃ₐ[F] E) → Additive Eˣ →+ Additive Eˣ :=
    fun σ ↦ MonoidHom.toAdditive (Units.map σ.toRingHom.toMonoidHom)
  let u : Fin 3 → Additive Eˣ := fun i ↦ Additive.ofMul (Units.mk0 (r i) (hr i).1)
  let χ : Fin 3 → (E ≃ₐ[F] E) → ℤ := fun i σ ↦ if σ (s i) = s i then 1 else -1
  have hχ : ∀ i σ, χ i σ = 1 ∨ χ i σ = -1 := fun i σ ↦ by
    dsimp only [χ]; split_ifs <;> simp
  have htwoE : (2 : E) ≠ 0 := by
    have : algebraMap F E 2 ≠ 0 :=
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr (NeZero.ne 2)
    simpa only [map_ofNat] using this
  have hact : ∀ i σ, act σ (u i) = χ i σ • u i := by
    intro i σ
    have hiff := (algEquiv_eigenvalueRatio_iff_sqrt (ht0 i) (hd0 i) (hs i) (hr i).1 (hr i).2).2 σ
    have hscases : σ (s i) = s i ∨ σ (s i) = -s i := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [← map_pow, hs i, σ.commutes]
    dsimp only [χ]
    split_ifs with hfix
    · rw [one_zsmul]
      apply Additive.toMul.injective
      apply Units.ext
      exact hiff.1.mpr hfix
    · rw [neg_one_zsmul]
      have hneg : σ (s i) = -s i := hscases.resolve_left hfix
      apply Additive.toMul.injective
      apply Units.ext
      exact hiff.2.mpr hneg
  have hsep : ∀ i j : Fin 3, i ≠ j → ∃ σ : E ≃ₐ[F] E, χ i σ ≠ χ j σ := by
    intro i j hij
    obtain ⟨σ, hσ, _⟩ := exists_algEquiv_separate_signs_fin3 hnsq hs hij
    have hsi0 : s i ≠ 0 := fun h0 ↦
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr (hd0 i)
        (by simpa [h0] using (hs i).symm)
    have hsj0 : s j ≠ 0 := fun h0 ↦
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr (hd0 j)
        (by simpa [h0] using (hs j).symm)
    have hneg_ne : ∀ x : E, x ≠ 0 → -x ≠ x := fun x hx h ↦
      htwoE (mul_right_cancel₀ hx (by linear_combination -h))
    refine ⟨σ, ?_⟩
    rcases hσ with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · simp only [χ, hi, hj, ↓reduceIte, hneg_ne (s j) hsj0]
      decide
    · simp only [χ, hi, hj, ↓reduceIte, hneg_ne (s i) hsi0]
      decide
  have huT : ∀ i, u i ∉ algebraicUnitsSubgroup k E := fun i ↦
    not_isAlgebraic_of_add_inv_eq_transcendental_sq_sub_two (ht i) (hr i).2
  intro halg
  have hsum_mem : ∑ i : Fin 3, e i • u i ∈ algebraicUnitsSubgroup k E := by
    have hval : ((Additive.toMul (∑ i : Fin 3, e i • u i) : Eˣ) : E) = ∏ i, r i ^ e i := by
      simp only [u, toMul_sum, toMul_zsmul, toMul_ofMul]
      change Units.coeHom E (∏ i : Fin 3, Units.mk0 (r i) (hr i).1 ^ e i) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Units.val_zpow_eq_zpow_val]
    change IsAlgebraic k ((Additive.toMul (∑ i : Fin 3, e i • u i) : Eˣ) : E)
    rwa [hval]
  exact he (eq_zero_of_distinct_characters (algebraicUnitsSubgroup k E) act
    (algebraicUnitsSubgroup_saturated k E) (algebraicUnitsSubgroup_map_algEquiv)
    hχ hact hsep huT hsum_mem)

/-- Cycle-face specialization of `not_isAlgebraic_prod_zpow_of_not_isSquare_mul`: when the meridian
discriminant `d 0` is a square and `d 1, d 2, d 1 * d 2` are non-squares in `F`, the three
eigenvalue ratios are multiplicatively independent over `k` in `E`. -/
theorem not_isAlgebraic_prod_zpow_of_cycleFace_nonsquare
    {k F E : Type*} [Field k] [Field F] [NeZero (2 : F)] [Algebra k F]
    [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [IsAlgClosed E] [Algebra.IsAlgebraic F E]
    (M : Fin 3 → SL(2, F))
    (ht : ∀ i, Transcendental k ((M i).val.trace ^ 2))
    (hd0 : IsSquare (Marking.traceDiscriminant (M 0)))
    (hd1 : ¬ IsSquare (Marking.traceDiscriminant (M 1)))
    (hd2 : ¬ IsSquare (Marking.traceDiscriminant (M 2)))
    (hd12 : ¬ IsSquare (Marking.traceDiscriminant (M 1) * Marking.traceDiscriminant (M 2)))
    (r : Fin 3 → E)
    (hr : ∀ i, r i ≠ 0 ∧ r i + (r i)⁻¹ = algebraMap F E ((M i).val.trace ^ 2 - 2))
    (e : Fin 3 → ℤ) (he : e ≠ 0) :
    ¬ IsAlgebraic k (∏ i, r i ^ e i) := by
  have hd0_ne : Marking.traceDiscriminant (M 0) ≠ 0 := fun h0 ↦ by
    have h4 : (M 0).val.trace ^ 2 = 4 := sub_eq_zero.mp h0
    exact ht 0 (by simpa [h4] using isAlgebraic_natCast (R := k) (A := F) 4)
  have hnsq := pairwise_not_isSquare_mul_of_isSquare_zero
    (d := fun i ↦ Marking.traceDiscriminant (M i)) hd0 hd0_ne hd1 hd2 hd12
  exact not_isAlgebraic_prod_zpow_of_not_isSquare_mul (fun i ↦ (M i).val.trace) ht hnsq r hr e he

end MultiplicativeIndependence

end ExoticS4.Characters

/-! ### 3. Three-test non-square cycle-face lemma and mod-41 multiplicative independence -/

namespace ExoticS4.Characters.Marking

open ProjectiveLine TauCeti

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

section ThreeTestCycleFace

/-- A `PinTraceChart B s f` over an integral domain `A` implies that `f` is transcendental
over `B`. -/
theorem PinTraceChart.transcendental {B A : Type*} [Field B] [CommRing A] [IsDomain A]
    [Algebra B A] {s f : A} (c : PinTraceChart B s f) : Transcendental B f := by
  let : Algebra B[X] c.ring :=
    (Polynomial.aeval c.coordinate : B[X] →ₐ[B] c.ring).toRingHom.toAlgebra
  have : Module.Free B[X] c.ring := c.finite_free.right
  let b := Module.Free.chooseBasis B[X] c.ring
  have h1 : (1 : c.ring) ≠ 0 := one_ne_zero
  have hrepr : b.repr 1 ≠ 0 := fun h0 ↦ h1 (b.repr.injective (by simp [h0]))
  obtain ⟨ι, hι⟩ : ∃ ι, b.repr 1 ι ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr (Finsupp.ext hall)
  rintro ⟨p, hp0, hp⟩
  have hp_ring : Polynomial.aeval c.coordinate p = 0 := by
    apply Subtype.ext
    have hval : Polynomial.aeval (c.coordinate : A) p = (Polynomial.aeval c.coordinate p : A) :=
      Polynomial.aeval_algHom_apply c.ring.val c.coordinate p
    rw [c.coordinate_eq, hp] at hval
    exact hval.symm
  have hsmul : p • (1 : c.ring) = 0 := by
    change Polynomial.aeval c.coordinate p * 1 = 0
    rw [hp_ring, zero_mul]
  have hcoeff : p * b.repr 1 ι = 0 := by
    have h0 := congrArg (fun x ↦ b.repr x ι) hsmul
    simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] using h0
  exact hp0 ((mul_eq_zero.mp hcoeff).resolve_right hι)

/-- In a field `G` containing `AlgebraicClosure B`, any non-square is transcendental over `B`. -/
theorem transcendental_of_not_isSquare_geometric {B G : Type*} [Field B] [Field G]
    [Algebra B G] [Algebra (AlgebraicClosure B) G] [IsScalarTower B (AlgebraicClosure B) G]
    {x : G} (hx : ¬ IsSquare x) : Transcendental B x := by
  rintro ⟨p, hp0, hp⟩
  let q : (AlgebraicClosure B)[X] := p.map (algebraMap B (AlgebraicClosure B))
  have hq0 : q ≠ 0 := by
    intro h0
    apply hp0
    exact Polynomial.map_injective _ (algebraMap B (AlgebraicClosure B)).injective
      (by simpa [q] using h0)
  have hsplit : q.Splits := IsAlgClosed.splits q
  have hqG0 : q.map (algebraMap (AlgebraicClosure B) G) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap (AlgebraicClosure B) G).injective).mpr hq0
  have hroot : (q.map (algebraMap (AlgebraicClosure B) G)).IsRoot x := by
    have hmap : q.map (algebraMap (AlgebraicClosure B) G) = p.map (algebraMap B G) := by
      rw [Polynomial.map_map]
      congr 1
      exact (IsScalarTower.algebraMap_eq B (AlgebraicClosure B) G).symm
    rw [Polynomial.IsRoot.def, hmap, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hp
  have hx_mem : x ∈ (q.map (algebraMap (AlgebraicClosure B) G)).roots :=
    (Polynomial.mem_roots hqG0).mpr hroot
  have hroots : q.roots.map (algebraMap (AlgebraicClosure B) G) =
      (q.map (algebraMap (AlgebraicClosure B) G)).roots :=
    Polynomial.roots_map_of_injective_of_card_eq_natDegree
      (algebraMap (AlgebraicClosure B) G).injective hsplit.natDegree_eq_card_roots.symm
  rw [← hroots] at hx_mem
  obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hx_mem
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y (by decide : 0 < 2)
  exact hx ⟨algebraMap (AlgebraicClosure B) G z, by rw [← hy, ← hz, map_pow, sq]⟩

private theorem odd_finrank_oddExtension_three {B : Type} [Field B] [Finite B] [CharP B 41]
    (d : ℕ) (j : Fin 3) :
    Odd (Module.finrank B (FiniteField.Extension B 41 (2 * (d + j.val) + 1))) := by
  rw [FiniteField.finrank_extension B 41 (2 * (d + j.val) + 1)]
  exact ⟨d + j.val, rfl⟩

private theorem four_le_natCard_oddExtension_three {B : Type} [Field B] [Finite B] [CharP B 41]
    (d : ℕ) (j : Fin 3) :
    4 ≤ Nat.card (FiniteField.Extension B 41 (2 * (d + j.val) + 1)) := by
  let E := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
  let : CharP E 41 := charP_of_injective_algebraMap (algebraMap B E).injective 41
  exact (by decide : 4 ≤ 41).trans (Nat.le_of_dvd Nat.card_pos (dvd_card_field (p := 41)))

private theorem isSquare_mul_sq_iff_field {K : Type*} [Field K] {c a : K} (ha : a ≠ 0) :
    IsSquare (c * a ^ 2) ↔ IsSquare c :=
  ⟨fun h ↦ by
    simpa only [mul_div_cancel_right₀ _ (pow_ne_zero 2 ha)] using h.div (IsSquare.sq a),
   fun h ↦ h.mul (IsSquare.sq a)⟩

private theorem trace_eq_add_inv_of_isRoot_charpoly {A : Type*} [CommRing A] [IsDomain A]
    (M : SL(2, A)) (z : Aˣ) (hz : M.val.charpoly.IsRoot (z : A)) :
    M.val.trace = (z : A) + ((z⁻¹ : Aˣ) : A) := by
  have h : (z : A) ^ 2 - M.val.trace * (z : A) + 1 = 0 := by
    simpa only [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, M.property,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using hz
  apply mul_right_cancel₀ z.ne_zero
  have hmul : ((z⁻¹ : Aˣ) : A) * (z : A) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  linear_combination -h + hmul.symm

private theorem isSquare_traceDiscriminant_of_unit_root {A : Type*} [CommRing A] [IsDomain A]
    (M : SL(2, A)) (z : Aˣ) (hz : M.val.charpoly.IsRoot (z : A)) :
    traceDiscriminant M = ((z : A) - ((z⁻¹ : Aˣ) : A)) ^ 2 := by
  have htr := trace_eq_add_inv_of_isRoot_charpoly M z hz
  have hmul : (z : A) * ((z⁻¹ : Aˣ) : A) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  change M.val.trace ^ 2 - 4 = _
  rw [htr]
  linear_combination 4 * hmul

private theorem map_traceDiscriminant_ring {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : SL(2, R)) :
    traceDiscriminant (SpecialLinearGroup.map φ M) = φ (traceDiscriminant M) := by
  simp only [traceDiscriminant, SL2.tr, map_sub, map_pow, map_ofNat]
  congr 2
  exact (AddMonoidHom.map_trace φ M.val).symm

private theorem cycleFace_independence_of_three_nonsquare
    {B A G : Type} [Field B] [CharP B 41]
    [CommRing A] [Algebra B A] [Field G] [Algebra B G] [Algebra (AlgebraicClosure B) G]
    [IsScalarTower B (AlgebraicClosure B) G] {C : IntermediateField B G}
    [Algebra A C] [IsScalarTower B A C] [IsFractionRing A C]
    {E0 : Type} [Field E0] [Algebra B E0]
    (ev0 : A →ₐ[B] E0) (M : Fin 3 → SL(2, A)) (z : Aˣ)
    (hz : (M 0).val.charpoly.IsRoot (z : A))
    (hreg : ev0 (z : A) ^ 2 ≠ 1)
    (htr0 : Transcendental B ((M 0).val.trace ^ 2))
    (hnsq1 : ¬ IsSquare (((algebraMap A C (traceDiscriminant (M 1)) : C) : G)))
    (hnsq2 : ¬ IsSquare (((algebraMap A C (traceDiscriminant (M 2)) : C) : G)))
    (hnsq12 : ¬ IsSquare (((algebraMap A C (traceDiscriminant (M 1) *
      traceDiscriminant (M 2)) : C) : G))) :
    let ιG : A →+* G := (C.val.toRingHom).comp (algebraMap A C)
    let dA (a : Fin 3) : A := traceDiscriminant (M a)
    (∀ a b : Fin 3, a ≠ b → ¬ IsSquare (ιG (dA a) * ιG (dA b))) ∧
    (∀ (r : Fin 3 → AlgebraicClosure G),
      (∀ a, r a ≠ 0 ∧ r a + (r a)⁻¹ =
        algebraMap G (AlgebraicClosure G) (ιG (M a).val.trace ^ 2 - 2)) →
      ∀ e : Fin 3 → ℤ, e ≠ 0 →
        ¬ IsAlgebraic B (∏ a, r a ^ e a) ∧
        (letI : CharP G 41 :=
          charP_of_injective_algebraMap (algebraMap B G).injective 41
        letI : Algebra (ZMod 41) G := ZMod.algebra G 41
        ¬ IsAlgebraic (ZMod 41) (∏ a, r a ^ e a))) := by
  have : IsDomain A := (IsFractionRing.injective A C).isDomain (algebraMap A C)
  have : CharP G 41 := charP_of_injective_algebraMap (algebraMap B G).injective 41
  have : NeZero (2 : G) := NeZero.of_not_dvd (R := G) (n := 2) (p := 41) (by decide)
  let ιG : A →+* G := (C.val.toRingHom).comp (algebraMap A C)
  let dA (a : Fin 3) : A := traceDiscriminant (M a)
  have hιG_inj : Function.Injective ιG := C.val.injective.comp (IsFractionRing.injective A C)
  have hd0_sq_A : dA 0 = ((z : A) - ((z⁻¹ : Aˣ) : A)) ^ 2 :=
    isSquare_traceDiscriminant_of_unit_root (M 0) z hz
  have hd0_sq_G : IsSquare (ιG (dA 0)) := by
    rw [hd0_sq_A, map_pow]
    exact IsSquare.sq _
  have hd0_ne_G : ιG (dA 0) ≠ 0 := by
    apply (map_ne_zero_iff ιG hιG_inj).mpr
    intro h0
    have hev0 : ev0 (dA 0) = 0 := by rw [h0, map_zero]
    rw [hd0_sq_A, map_pow, map_sub] at hev0
    have hdiff : ev0 (z : A) = ev0 (((z⁻¹ : Aˣ) : A)) := sub_eq_zero.mp (sq_eq_zero_iff.mp hev0)
    have hmul1 : ev0 (z : A) * ev0 (((z⁻¹ : Aˣ) : A)) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hsq1 : ev0 (z : A) ^ 2 = 1 := calc
      ev0 (z : A) ^ 2 = ev0 (z : A) * ev0 (z : A) := sq _
      _ = ev0 (z : A) * ev0 (((z⁻¹ : Aˣ) : A)) := by rw [hdiff]
      _ = 1 := hmul1
    exact hreg hsq1
  have hnsq_pair : ∀ a b : Fin 3, a ≠ b → ¬ IsSquare (ιG (dA a) * ιG (dA b)) :=
    pairwise_not_isSquare_mul_of_isSquare_zero hd0_sq_G hd0_ne_G hnsq1 hnsq2
      (by rwa [← map_mul])
  have htr_trans : ∀ a : Fin 3, Transcendental B (ιG (M a).val.trace ^ 2) := by
    intro a
    fin_cases a
    · let ιAlg : A →ₐ[B] G :=
        { toRingHom := ιG
          commutes' := fun b ↦ by
            change ((algebraMap A C (algebraMap B A b) : C) : G) = algebraMap B G b
            rw [← IsScalarTower.algebraMap_apply B A C b]
            rfl }
      rw [← map_pow]
      rintro ⟨p, hp0, hp⟩
      refine htr0 ⟨p, hp0, hιG_inj ?_⟩
      change ιAlg (Polynomial.aeval ((M 0).val.trace ^ 2) p) = ιAlg 0
      rw [← Polynomial.aeval_algHom_apply ιAlg, map_zero]
      exact hp
    · have htr_d1 : Transcendental B (ιG (dA 1)) :=
        transcendental_of_not_isSquare_geometric hnsq1
      intro halg
      apply htr_d1
      have hd1_eq : ιG (dA 1) = ιG (M 1).val.trace ^ 2 - 4 := by
        change ιG ((M 1).val.trace ^ 2 - 4) = _
        simp only [map_sub, map_pow, map_ofNat]
      rw [hd1_eq]
      exact halg.sub (isAlgebraic_natCast 4)
    · have htr_d2 : Transcendental B (ιG (dA 2)) :=
        transcendental_of_not_isSquare_geometric hnsq2
      intro halg
      apply htr_d2
      have hd2_eq : ιG (dA 2) = ιG (M 2).val.trace ^ 2 - 4 := by
        change ιG ((M 2).val.trace ^ 2 - 4) = _
        simp only [map_sub, map_pow, map_ofNat]
      rw [hd2_eq]
      exact halg.sub (isAlgebraic_natCast 4)
  refine ⟨hnsq_pair, fun r hr e he ↦ ?_⟩
  have hnsq_t : ∀ a b : Fin 3, a ≠ b →
      ¬ IsSquare ((ιG (M a).val.trace ^ 2 - 4) * (ιG (M b).val.trace ^ 2 - 4)) := by
    intro a b hab
    have hda : ιG (dA a) = ιG (M a).val.trace ^ 2 - 4 := by
      change ιG ((M a).val.trace ^ 2 - 4) = _
      simp only [map_sub, map_pow, map_ofNat]
    have hdb : ιG (dA b) = ιG (M b).val.trace ^ 2 - 4 := by
      change ιG ((M b).val.trace ^ 2 - 4) = _
      simp only [map_sub, map_pow, map_ofNat]
    rw [← hda, ← hdb]
    exact hnsq_pair a b hab
  have hB_ind : ¬ IsAlgebraic B (∏ a, r a ^ e a) :=
    not_isAlgebraic_prod_zpow_of_not_isSquare_mul (fun a ↦ ιG (M a).val.trace)
      htr_trans hnsq_t r hr e he
  refine ⟨hB_ind, ?_⟩
  let : CharP G 41 := charP_of_injective_algebraMap (algebraMap B G).injective 41
  let : Algebra (ZMod 41) G := ZMod.algebra G 41
  let : Algebra (ZMod 41) B := ZMod.algebra B 41
  rintro ⟨p, hp0, hp⟩
  apply hB_ind
  refine ⟨p.map (algebraMap (ZMod 41) B),
    (Polynomial.map_ne_zero_iff (algebraMap (ZMod 41) B).injective).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap B (AlgebraicClosure G)).comp (algebraMap (ZMod 41) B) =
      algebraMap (ZMod 41) (AlgebraicClosure G) := Subsingleton.elim _ _
  rw [hcomp, ← Polynomial.aeval_def]
  exact hp

/-- **Three-test cycle-face non-square discriminants and multiplicative independence**
(blueprint I.24; paper X, lines 1552–1606).
Given `hF`, `hex`, `hgeom`, trace charts, `hEigen`, `hWord`, nonzero `squareWordDefect`, and
nonzero `openFactor`, using three distinct odd-degree test fields `E 0, E 1, E 2` with splitting
prescriptions `(split, split)`, `(split, nonsplit)`, `(nonsplit, split)`, every cycle face
`(μ, w⁻¹, μ * w⁻¹)` has `d₁`, `d₂`, and `d₁ * d₂` non-square in the geometric function field `G`,
hence pairwise non-square discriminant products `d a * d b` (`a ≠ b`), and consequently its three
edge eigenvalue ratios are multiplicatively independent over `B` (and over `ZMod 41`) in
`AlgebraicClosure G`. -/
theorem exists_unconditional_cycleFace_threeTest_independence_of_nonzero_defects
    {B A G : Type} [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] [IsIntegrallyClosed A]
    [Field G] [Algebra B G] [Algebra (AlgebraicClosure B) G]
    [IsScalarTower B (AlgebraicClosure B) G] {C : IntermediateField B G}
    [Algebra A C] [IsScalarTower B A C] [IsFractionRing A C]
    (hF : IsFunctionField B C) (hex : IsIntegrallyClosedIn B C)
    (hgeom : TauCeti.constantCompositum C (AlgebraicClosure B) G = ⊤)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : A) (hs : s ≠ 0)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B s ((meridian k).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, squareWordDefect (ρ i (u i)) (ρ i (v i)) ≠ 0)
    (openFactor : A) (hopen : openFactor ≠ 0)
    (minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin 3) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      let U := Localization.Away (openFactor * sixZoneDefectProduct ρ u v)
      ∃ evU : ∀ j, U →ₐ[B] E j,
        let ev (j : Fin 3) := (evU j).comp (IsScalarTower.toAlgHom B A U)
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        (∀ j, ev j openFactor ≠ 0) ∧
        (∀ j i, squareWordDefect (SpecialLinearGroup.map (ev j).toRingHom (ρ i (u i)))
          (SpecialLinearGroup.map (ev j).toRingHom (ρ i (v i))) ≠ 0) ∧
        ∀ (i : Fin 6) (k : Fin 4) (μ : Γ i),
          (ρ i μ).val.charpoly.IsRoot (eigenvalue k : A) →
          ∃ w : Γ i,
            let M : Fin 3 → SL(2, A) := ![ρ i μ, ρ i w⁻¹, ρ i (μ * w⁻¹)]
            let ιG : A →+* G := (C.val.toRingHom).comp (algebraMap A C)
            let dA (a : Fin 3) : A := traceDiscriminant (M a)
            ¬ IsSquare (ιG (dA 1)) ∧
            ¬ IsSquare (ιG (dA 2)) ∧
            ¬ IsSquare (ιG (dA 1 * dA 2)) ∧
            (∀ a b : Fin 3, a ≠ b → ¬ IsSquare (ιG (dA a) * ιG (dA b))) ∧
            (∀ (r : Fin 3 → AlgebraicClosure G),
              (∀ a, r a ≠ 0 ∧ r a + (r a)⁻¹ =
                algebraMap G (AlgebraicClosure G) (ιG (M a).val.trace ^ 2 - 2)) →
              ∀ e : Fin 3 → ℤ, e ≠ 0 →
                ¬ IsAlgebraic B (∏ a, r a ^ e a) ∧
                (letI : CharP G 41 :=
                  charP_of_injective_algebraMap (algebraMap B G).injective 41
                letI : Algebra (ZMod 41) G := ZMod.algebra G 41
                ¬ IsAlgebraic (ZMod 41) (∏ a, r a ^ e a))) := by
  have : IsDomain A := (IsFractionRing.injective A C).isDomain (algebraMap A C)
  have hcharB : ringChar B ≠ 2 := by
    rw [ringChar.eq B 41]
    decide
  obtain ⟨d, hd, evU, hprim, hord, hopenEv, hdefEv, hpresc⟩ :=
    exists_unconditional_cycleFace_trace_prescriptions_of_nonzero_defects_functionField
      (B := B) (A := A) (F := C) hF hex s hs trace eigenvalue chart meridian meridianChart
      ρ word shared hEigen hWord u v htest openFactor hopen 3 minDegree
  let E (j : Fin 3) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
  let ev (j : Fin 3) := (evU j).comp (IsScalarTower.toAlgHom B A
    (Localization.Away (openFactor * sixZoneDefectProduct ρ u v)))
  have hcharE (j : Fin 3) : ringChar (E j) ≠ 2 := (Algebra.ringChar_eq B (E j)) ▸ hcharB
  have htargets (j : Fin 3) :=
    let : Fintype (E j) := Fintype.ofFinite (E j)
    exists_split_nonsplit_traces (hcharE j)
      (by simpa only [Nat.card_eq_fintype_card] using
        Nat.lt_of_succ_le (four_le_natCard_oddExtension_three (B := B) d j))
  let sT (j : Fin 3) : E j := (htargets j).choose
  let nT (j : Fin 3) : E j := (htargets j).choose_spec.choose
  have hsT (j : Fin 3) : sT j ^ 2 ≠ 4 ∧ IsSquare (sT j ^ 2 - 4) :=
    (htargets j).choose_spec.choose_spec.1
  have hnT (j : Fin 3) : nT j ^ 2 ≠ 4 ∧ ¬ IsSquare (nT j ^ 2 - 4) :=
    (htargets j).choose_spec.choose_spec.2
  let s₀ : ∀ j : Fin 3, E j := fun j ↦
    match j with
    | ⟨0, _⟩ => sT 0
    | ⟨1, _⟩ => sT 1
    | ⟨2, _⟩ => nT 2
  let t₀ : ∀ j : Fin 3, E j := fun j ↦
    match j with
    | ⟨0, _⟩ => sT 0
    | ⟨1, _⟩ => nT 1
    | ⟨2, _⟩ => sT 2
  refine ⟨d, hd, evU, hprim, hord, hopenEv, hdefEv, fun i k μ hμ ↦ ?_⟩
  obtain ⟨w, hw⟩ := hpresc i k μ hμ s₀ t₀
  let M : Fin 3 → SL(2, A) := ![ρ i μ, ρ i w⁻¹, ρ i (μ * w⁻¹)]
  let ιG : A →+* G := (C.val.toRingHom).comp (algebraMap A C)
  let dA (a : Fin 3) : A := traceDiscriminant (M a)
  have htr_ev (j : Fin 3) (g : Γ i) (c : E j)
      (hc : SL2.tr (SpecialLinearGroup.map (ev j).toRingHom (ρ i g)) = c ∨
        SL2.tr (SpecialLinearGroup.map (ev j).toRingHom (ρ i g)) = -c) :
      ev j (traceDiscriminant (ρ i g)) = c ^ 2 - 4 := by
    change (ev j).toRingHom (traceDiscriminant (ρ i g)) = c ^ 2 - 4
    rw [← map_traceDiscriminant_ring (ev j).toRingHom (ρ i g)]
    change SL2.tr (SpecialLinearGroup.map (ev j).toRingHom (ρ i g)) ^ 2 - 4 = c ^ 2 - 4
    rcases hc with h | h
    · rw [h]
    · rw [h, neg_sq]
  have hd1_ev (j : Fin 3) : ev j (dA 1) = s₀ j ^ 2 - 4 :=
    htr_ev j w⁻¹ (s₀ j) (Or.imp And.left And.left (hw j))
  have hd2_ev (j : Fin 3) : ev j (dA 2) = t₀ j ^ 2 - 4 :=
    htr_ev j (μ * w⁻¹) (t₀ j) (Or.imp And.right And.right (hw j))
  have hd1_0_unit : IsUnit (ev 0 (dA 1)) :=
    isUnit_iff_ne_zero.mpr (by rw [hd1_ev 0]; exact sub_ne_zero.mpr (hsT 0).1)
  have hd1_1_unit : IsUnit (ev 1 (dA 1)) :=
    isUnit_iff_ne_zero.mpr (by rw [hd1_ev 1]; exact sub_ne_zero.mpr (hsT 1).1)
  have hd1_2_unit : IsUnit (ev 2 (dA 1)) :=
    isUnit_iff_ne_zero.mpr (by rw [hd1_ev 2]; exact sub_ne_zero.mpr (hnT 2).1)
  have hd2_0_unit : IsUnit (ev 0 (dA 2)) :=
    isUnit_iff_ne_zero.mpr (by rw [hd2_ev 0]; exact sub_ne_zero.mpr (hsT 0).1)
  have hd2_1_unit : IsUnit (ev 1 (dA 2)) :=
    isUnit_iff_ne_zero.mpr (by rw [hd2_ev 1]; exact sub_ne_zero.mpr (hnT 1).1)
  have hd1_0_sq : IsSquare (ev 0 (dA 1)) := by rw [hd1_ev 0]; exact (hsT 0).2
  have hd1_1_sq : IsSquare (ev 1 (dA 1)) := by rw [hd1_ev 1]; exact (hsT 1).2
  have hd1_2_nsq : ¬ IsSquare (ev 2 (dA 1)) := by rw [hd1_ev 2]; exact (hnT 2).2
  have hd2_0_sq : IsSquare (ev 0 (dA 2)) := by rw [hd2_ev 0]; exact (hsT 0).2
  have hd2_1_nsq : ¬ IsSquare (ev 1 (dA 2)) := by rw [hd2_ev 1]; exact (hnT 1).2
  have hprod_0_unit : IsUnit (ev 0 (dA 1 * dA 2)) := by
    rw [map_mul]; exact hd1_0_unit.mul hd2_0_unit
  have hprod_1_unit : IsUnit (ev 1 (dA 1 * dA 2)) := by
    rw [map_mul]; exact hd1_1_unit.mul hd2_1_unit
  have hprod_0_sq : IsSquare (ev 0 (dA 1 * dA 2)) := by
    rw [map_mul]; exact hd1_0_sq.mul hd2_0_sq
  have hprod_1_nsq : ¬ IsSquare (ev 1 (dA 1 * dA 2)) := by
    rw [map_mul]
    obtain ⟨q, hq⟩ := hd1_1_sq.exists_sq
    have hq0 : q ≠ 0 := fun h0 ↦ hd1_1_unit.ne_zero (by simp [hq, h0])
    intro hsq
    exact hd2_1_nsq ((isSquare_mul_sq_iff_field hq0).mp (by simpa only [hq, mul_comm] using hsq))
  have hbij := bijective_geometric_scalar_extension hex hgeom
  have hnsq1 : ¬ IsSquare (ιG (dA 1)) :=
    not_geometric_square_of_conflicting_tests hcharB hbij (ev 0) (ev 2)
      (odd_finrank_oddExtension_three d 0) (odd_finrank_oddExtension_three d 2)
      (dA 1) hd1_0_unit hd1_2_unit hd1_0_sq hd1_2_nsq
  have hnsq2 : ¬ IsSquare (ιG (dA 2)) :=
    not_geometric_square_of_conflicting_tests hcharB hbij (ev 0) (ev 1)
      (odd_finrank_oddExtension_three d 0) (odd_finrank_oddExtension_three d 1)
      (dA 2) hd2_0_unit hd2_1_unit hd2_0_sq hd2_1_nsq
  have hnsq12 : ¬ IsSquare (ιG (dA 1 * dA 2)) :=
    not_geometric_square_of_conflicting_tests hcharB hbij (ev 0) (ev 1)
      (odd_finrank_oddExtension_three d 0) (odd_finrank_oddExtension_three d 1)
      (dA 1 * dA 2) hprod_0_unit hprod_1_unit hprod_0_sq hprod_1_nsq
  have hreg : ev 0 (eigenvalue k : A) ^ 2 ≠ 1 :=
    unit_sq_ne_one_of_one_lt_orderOf
      (Units.map (ev 0).toRingHom.toMonoidHom (eigenvalue k))
      (lt_of_le_of_lt (Nat.le_add_left 1 _) (hord 0 k))
  have htr0_eq : (ρ i μ).val.trace = (meridian k).val.trace :=
    (trace_eq_add_inv_of_isRoot_charpoly (ρ i μ) (eigenvalue k) hμ).trans
      (trace_eq_add_inv_of_isRoot_charpoly (meridian k) (eigenvalue k) (hEigen k)).symm
  have htr0 : Transcendental B ((M 0).val.trace ^ 2) := by
    change Transcendental B ((ρ i μ).val.trace ^ 2)
    rw [htr0_eq]
    exact (meridianChart k).transcendental
  obtain ⟨hnsq_pair, hind⟩ := cycleFace_independence_of_three_nonsquare (C := C) (ev 0) M
    (eigenvalue k) hμ hreg htr0 hnsq1 hnsq2 hnsq12
  exact ⟨w, hnsq1, hnsq2, hnsq12, hnsq_pair, hind⟩

end ThreeTestCycleFace

end ExoticS4.Characters.Marking

namespace ExoticS4.Characters

open ProjectiveLine Marking TauCeti

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

section IntegralMatchedPinThreeTest

private theorem exists_pin_zone_shared_words_threeTest (B : BarGroups) :
    ∃ (word : ∀ i : Fin 6, pinZoneGroup B i) (shared : Fin 6 → Fin 4),
      ∀ {R : Type} [CommRing R] (M : IntegralMatchedPin R B) (i : Fin 6),
        M.zoneRep i (word i) = M.sharedMeridian (shared i) := by
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := B.self_mem 0
  obtain ⟨⟨lJ₀, hlJ₀⟩, ⟨μT₀, hμT₀⟩⟩ := B.gluingMeridian_mem 0
  obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ := B.self_mem 1
  obtain ⟨⟨lJ₁, hlJ₁⟩, ⟨μT₁, hμT₁⟩⟩ := B.gluingMeridian_mem 1
  let word : ∀ i : Fin 6, pinZoneGroup B i
    | ⟨0, _⟩ => a₀ * b₀
    | ⟨1, _⟩ => lJ₀
    | ⟨2, _⟩ => μT₀
    | ⟨3, _⟩ => a₁ * b₁
    | ⟨4, _⟩ => lJ₁
    | ⟨_ + 5, _⟩ => μT₁
  refine ⟨word, ![0, 1, 1, 2, 3, 3], fun {R} _ M i ↦ ?_⟩
  fin_cases i
  · change M.ρ 0 (B.incl 0 0 (a₀ * b₀)) = M.ρ 0 (B.selfA 0 * B.selfB 0)
    rw [map_mul, ha₀, hb₀]
  · exact congrArg (M.ρ 0) hlJ₀
  · exact congrArg (M.ρ 0) hμT₀
  · change M.ρ 1 (B.incl 1 0 (a₁ * b₁)) = M.ρ 1 (B.selfA 1 * B.selfB 1)
    rw [map_mul, ha₁, hb₁]
  · exact congrArg (M.ρ 1) hlJ₁
  · exact congrArg (M.ρ 1) hμT₁

/-- **Three-test cycle-face multiplicative independence specialized to `IntegralMatchedPin A B`**
(blueprint I.24; paper X, lines 1552–1606).
Produces three distinct odd-degree test fields and, for every zone `i` and meridian `μ`, a word
`w` whose cycle face `(μ, w⁻¹, μ * w⁻¹)` has pairwise non-square discriminants in `G` and
multiplicatively independent eigenvalue ratios over `B₀` (and `ZMod 41`) in `AlgebraicClosure G`. -/
theorem IntegralMatchedPin.exists_cycleFace_multiplicative_independence
    {B₀ A G : Type} [Field B₀] [Finite B₀] [CharP B₀ 41]
    [CommRing A] [Algebra B₀ A] [Algebra.FiniteType B₀ A] [IsIntegrallyClosed A]
    [Field G] [Algebra B₀ G] [Algebra (AlgebraicClosure B₀) G]
    [IsScalarTower B₀ (AlgebraicClosure B₀) G] {C : IntermediateField B₀ G}
    [Algebra A C] [IsScalarTower B₀ A C] [IsFractionRing A C]
    (hF : IsFunctionField B₀ C) (hex : IsIntegrallyClosedIn B₀ C)
    (hgeom : TauCeti.constantCompositum C (AlgebraicClosure B₀) G = ⊤)
    {B : BarGroups} (M : IntegralMatchedPin A B)
    (s : A) (hs : s ≠ 0) (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B₀ s (trace i))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B₀ s ((M.sharedMeridian k).val.trace ^ 2))
    (hEigen : ∀ k, (M.sharedMeridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (u v : ∀ i, pinZoneGroup B i)
    (htest : ∀ i, squareWordDefect (M.zoneRep i (u i)) (M.zoneRep i (v i)) ≠ 0)
    (openFactor : A) (hopen : openFactor ≠ 0)
    (minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin 3) := FiniteField.Extension B₀ 41 (2 * (d + j.val) + 1)
      let U := Localization.Away (openFactor * sixZoneDefectProduct M.zoneRep u v)
      ∃ evU : ∀ j, U →ₐ[B₀] E j,
        let ev (j : Fin 3) := (evU j).comp (IsScalarTower.toAlgHom B₀ A U)
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        (∀ j, ev j openFactor ≠ 0) ∧
        (∀ j i, squareWordDefect (SpecialLinearGroup.map (ev j).toRingHom (M.zoneRep i (u i)))
          (SpecialLinearGroup.map (ev j).toRingHom (M.zoneRep i (v i))) ≠ 0) ∧
        ∀ (i : Fin 6) (k : Fin 4) (μ : pinZoneGroup B i),
          (M.zoneRep i μ).val.charpoly.IsRoot (eigenvalue k : A) →
          ∃ w : pinZoneGroup B i,
            let face : Fin 3 → SL(2, A) := ![M.zoneRep i μ, M.zoneRep i w⁻¹, M.zoneRep i (μ * w⁻¹)]
            let ιG : A →+* G := (C.val.toRingHom).comp (algebraMap A C)
            let dA (a : Fin 3) : A := traceDiscriminant (face a)
            ¬ IsSquare (ιG (dA 1)) ∧
            ¬ IsSquare (ιG (dA 2)) ∧
            ¬ IsSquare (ιG (dA 1 * dA 2)) ∧
            (∀ a b : Fin 3, a ≠ b → ¬ IsSquare (ιG (dA a) * ιG (dA b))) ∧
            (∀ (r : Fin 3 → AlgebraicClosure G),
              (∀ a, r a ≠ 0 ∧ r a + (r a)⁻¹ =
                algebraMap G (AlgebraicClosure G) (ιG (face a).val.trace ^ 2 - 2)) →
              ∀ e : Fin 3 → ℤ, e ≠ 0 →
                ¬ IsAlgebraic B₀ (∏ a, r a ^ e a) ∧
                (letI : CharP G 41 :=
                  charP_of_injective_algebraMap (algebraMap B₀ G).injective 41
                letI : Algebra (ZMod 41) G := ZMod.algebra G 41
                ¬ IsAlgebraic (ZMod 41) (∏ a, r a ^ e a))) := by
  obtain ⟨word, shared, hWord⟩ := exists_pin_zone_shared_words_threeTest B
  exact exists_unconditional_cycleFace_threeTest_independence_of_nonzero_defects
    hF hex hgeom s hs trace eigenvalue chart M.sharedMeridian meridianChart
    M.zoneRep word shared hEigen (hWord M) u v htest openFactor hopen minDegree

end IntegralMatchedPinThreeTest

/-! ### 4. Characteristic-zero reduction (X l.1606–1611, `NarrowMarking.independent` bridge) -/

section CharacteristicZeroReduction

/-- Extending a ring homomorphism `φ : R →+* F` from a domain `R` into a field `F` to the integral
closure `integralClosure R E` of `R` inside any extension field `E` (with `algebraMap R E`
injective), taking values in any algebraically closed extension `L` of `F`, via Lying-Over. -/
theorem exists_ringHom_integralClosure_lift {R E F L : Type*} [CommRing R]
    [Field E] [Algebra R E] (hinj : Function.Injective (algebraMap R E))
    [Field F] [Field L] [Algebra F L] [IsAlgClosed L] (φ : R →+* F) :
    ∃ ψ : integralClosure R E →+* L,
      ∀ a : R, ψ (algebraMap R (integralClosure R E) a) = algebraMap F L (φ a) := by
  let V := integralClosure R E
  have : IsDomain V := Subalgebra.isDomain V
  have : Algebra.IsIntegral R V := by
    refine ⟨fun v ↦ ?_⟩
    obtain ⟨f, hf_monic, hf_eval⟩ := v.property
    refine ⟨f, hf_monic, Subtype.ext ?_⟩
    have hmap := Polynomial.hom_eval₂ f (algebraMap R V) V.val.toRingHom v
    have hcomp : V.val.toRingHom.comp (algebraMap R V) = algebraMap R E := rfl
    rw [hcomp] at hmap
    exact hmap.trans hf_eval
  have hRV_inj : Function.Injective (algebraMap R V) := fun a b hab ↦
    hinj (congrArg Subtype.val hab)
  let P₀ : Ideal R := RingHom.ker φ
  have : P₀.IsPrime := RingHom.ker_isPrime φ
  have hker : RingHom.ker (algebraMap R V) ≤ P₀ := by
    intro a ha
    have ha0 : a = 0 := hRV_inj (ha.trans (map_zero _).symm)
    rw [ha0]
    exact P₀.zero_mem
  obtain ⟨P, hP_prime, hP_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := V) P₀ hker
  have : P.IsPrime := hP_prime
  let Q₀ := R ⧸ P₀
  let Q := V ⧸ P
  have : IsDomain Q₀ := Ideal.Quotient.isDomain P₀
  have : IsDomain Q := Ideal.Quotient.isDomain P
  let φ₀ : Q₀ →+* F := Ideal.Quotient.lift P₀ φ fun _ ha ↦ ha
  have hφ₀_inj : Function.Injective φ₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let ι : Q₀ →+* Q :=
    Ideal.Quotient.lift P₀ ((Ideal.Quotient.mk P).comp (algebraMap R V)) fun a ha ↦ by
      rw [← hP_under] at ha
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : algebraMap R V a ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hP_under ▸ ha)
  let : Algebra Q₀ Q := ι.toAlgebra
  have : Module.IsTorsionFree Q₀ Q := Module.IsTorsionFree.of_smul_eq_zero fun r m h ↦
    (mul_eq_zero.mp h).imp_left fun h0 ↦ hι_inj (h0.trans (map_zero ι).symm)
  let φL : Q₀ →+* L := (algebraMap F L).comp φ₀
  have hφL_inj : Function.Injective φL := (algebraMap F L).injective.comp hφ₀_inj
  let : Algebra Q₀ L := φL.toAlgebra
  have : Module.IsTorsionFree Q₀ L := Module.IsTorsionFree.of_smul_eq_zero fun r m h ↦
    (mul_eq_zero.mp h).imp_left fun h0 ↦ hφL_inj (h0.trans (map_zero φL).symm)
  have : Algebra.IsIntegral Q₀ Q := by
    refine ⟨fun q ↦ ?_⟩
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨f, hf_monic, hf_eval⟩ := Algebra.IsIntegral.isIntegral (R := R) v
    refine ⟨f.map (Ideal.Quotient.mk P₀), hf_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap Q₀ Q).comp (Ideal.Quotient.mk P₀) =
        (Ideal.Quotient.mk P).comp (algebraMap R V) := by
      ext a
      rfl
    rw [hcomp, ← Polynomial.hom_eval₂ f (algebraMap R V) (Ideal.Quotient.mk P) v,
      hf_eval, map_zero]
  have : Algebra.IsAlgebraic Q₀ Q := Algebra.IsIntegral.isAlgebraic
  let ψ₁ : Q →ₐ[Q₀] L := IsAlgClosed.lift (R := Q₀) (S := Q) (M := L)
  refine ⟨ψ₁.toRingHom.comp (Ideal.Quotient.mk P), fun a ↦ ?_⟩
  change ψ₁ (Ideal.Quotient.mk P (algebraMap R V a)) = algebraMap F L (φ a)
  have hmk : Ideal.Quotient.mk P (algebraMap R V a) = algebraMap Q₀ Q (Ideal.Quotient.mk P₀ a) :=
    rfl
  rw [hmk, ψ₁.commutes]
  rfl

/-- If an element `x` of `integralClosure R E` (over a characteristic-zero domain `R` inside a
characteristic-zero field `E`) is algebraic over `ℚ`, then its image `ψ x` under any ring
homomorphism `ψ : integralClosure R E →+* L` into a field `L` of prime characteristic `p` is
algebraic over `ZMod p` (paper X, lines 1606–1611). -/
theorem isAlgebraic_zmod_of_isAlgebraic_rat_integral
    {R E L : Type*} [CommRing R] [Field E] [CharZero E] [Algebra R E]
    {p : ℕ} [Fact p.Prime] [Field L] [Algebra (ZMod p) L]
    (ψ : integralClosure R E →+* L)
    (x : integralClosure R E) (hx : IsAlgebraic ℚ (x : E)) :
    IsAlgebraic (ZMod p) (ψ x) := by
  have hxZ : IsAlgebraic ℤ (x : E) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr hx
  obtain ⟨f₀, hf₀_ne, hf₀_eval⟩ := hxZ
  let f : ℤ[X] := f₀.primPart
  have hf_prim : f.IsPrimitive := f₀.isPrimitive_primPart
  have hf_eval_E : Polynomial.eval₂ (Int.castRingHom E) (x : E) f = 0 := by
    have hfac := congrArg (Polynomial.aeval (x : E)) f₀.eq_C_content_mul_primPart
    rw [hf₀_eval, map_mul, Polynomial.aeval_C] at hfac
    have hc_ne : (algebraMap ℤ E) f₀.content ≠ 0 := by
      have hc0 : f₀.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp hf₀_ne
      exact Int.cast_ne_zero.mpr hc0
    have h0 : Polynomial.aeval (x : E) f = 0 := (mul_eq_zero.mp hfac.symm).resolve_left hc_ne
    have hint : algebraMap ℤ E = Int.castRingHom E := RingHom.ext_int _ _
    rwa [Polynomial.aeval_def, hint] at h0
  have hf_eval_V : Polynomial.eval₂ (Int.castRingHom (integralClosure R E)) x f = 0 := by
    apply Subtype.ext
    have hmap := Polynomial.hom_eval₂ f (Int.castRingHom (integralClosure R E))
      (integralClosure R E).val.toRingHom x
    have hcomp : (integralClosure R E).val.toRingHom.comp
        (Int.castRingHom (integralClosure R E)) = Int.castRingHom E := RingHom.ext_int _ _
    rw [hcomp] at hmap
    exact hmap.trans hf_eval_E
  let fp : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
  have hfp_ne : fp ≠ 0 := by
    intro h0
    have hdvd : ∀ n : ℕ, (p : ℤ) ∣ f.coeff n := by
      intro n
      have hn : (f.coeff n : ZMod p) = 0 := by
        have := congrArg (fun g ↦ g.coeff n) h0
        simpa only [fp, Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] using this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff n) p).mp hn
    have hCdvd : Polynomial.C (p : ℤ) ∣ f := (Polynomial.C_dvd_iff_dvd_coeff (p : ℤ) f).mpr hdvd
    have hp_dvd_content : (p : ℤ) ∣ f.content :=
      (Polynomial.dvd_content_iff_C_dvd (p := f) (r := (p : ℤ))).mpr hCdvd
    rw [hf_prim.content_eq_one] at hp_dvd_content
    have hp_unit : IsUnit (p : ℤ) := isUnit_of_dvd_one hp_dvd_content
    have hp1 : p = 1 := by
      have hnat : (p : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hp_unit
      simpa using hnat
    exact (Fact.out : Nat.Prime p).ne_one hp1
  refine ⟨fp, hfp_ne, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp₁ : (algebraMap (ZMod p) L).comp (Int.castRingHom (ZMod p)) = Int.castRingHom L :=
    RingHom.ext_int _ _
  have hcomp₂ : ψ.comp (Int.castRingHom (integralClosure R E)) = Int.castRingHom L :=
    RingHom.ext_int _ _
  rw [hcomp₁, ← hcomp₂, ← Polynomial.hom_eval₂ f (Int.castRingHom (integralClosure R E)) ψ x,
    hf_eval_V, map_zero]

private theorem isIntegral_eigenvalueRatio {R E : Type*} [CommRing R] [Field E] [Algebra R E]
    {a : R} {r : E} (hr0 : r ≠ 0) (hr : r + r⁻¹ = algebraMap R E a) :
    IsIntegral R r := by
  have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R E)
  refine ⟨Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1, ?_, ?_⟩
  · have hdeg : (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1 : R[X]).natDegree = 2 := by
      compute_degree!
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    compute_degree!
  · have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one]
    linear_combination r * hr - hmul

/-- **Characteristic-zero reduction of multiplicative independence (paper X, lines 1606–1611).**
If three matrices `M : Fin 3 → SL(2, R)` over a characteristic-zero domain `R ↪ K` reduce via
`φ : R →+* F` to prime characteristic `p` with multiplicatively independent eigenvalue ratios over
`ZMod p` in an algebraically closed extension `L / F`, then their characteristic-zero eigenvalue
ratios `r : Fin 3 → AlgebraicClosure K` satisfy the exact `NarrowMarking.independent` condition
`∀ e : Fin 3 → ℤ, e ≠ 0 → ¬ IsAlgebraic ℚ (∏ i, r i ^ e i)`. -/
theorem not_isAlgebraic_rat_prod_zpow_of_mod_prime_independent
    {R K F L : Type*} [CommRing R]
    [Field K] [CharZero K] [Algebra R K] (hinj : Function.Injective (algebraMap R K))
    {p : ℕ} [Fact p.Prime] [Field F] [Field L] [Algebra F L] [IsAlgClosed L]
    [Algebra (ZMod p) L]
    (φ : R →+* F) (M : Fin 3 → SL(2, R))
    (hind : ∀ rF : Fin 3 → L,
      (∀ i, rF i ≠ 0 ∧ rF i + (rF i)⁻¹ =
        algebraMap F L ((SpecialLinearGroup.map φ (M i)).val.trace ^ 2 - 2)) →
      ∀ e : Fin 3 → ℤ, e ≠ 0 → ¬ IsAlgebraic (ZMod p) (∏ i, rF i ^ e i))
    (r : Fin 3 → AlgebraicClosure K)
    (hr : ∀ i, r i ≠ 0 ∧ r i + (r i)⁻¹ =
      algebraMap K (AlgebraicClosure K) ((algebraMap R K (M i).val.trace) ^ 2 - 2))
    (e : Fin 3 → ℤ) (he : e ≠ 0) :
    ¬ IsAlgebraic ℚ (∏ i, r i ^ e i) := by
  let E := AlgebraicClosure K
  have hinjE : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R K E]
    exact (algebraMap K E).injective.comp hinj
  have hr_eq (i : Fin 3) : r i + (r i)⁻¹ = algebraMap R E ((M i).val.trace ^ 2 - 2) := by
    rw [(hr i).2, IsScalarTower.algebraMap_apply R K E]
    simp only [map_sub, map_pow, map_ofNat]
    rfl
  have hr_int (i : Fin 3) : IsIntegral R (r i) :=
    isIntegral_eigenvalueRatio (hr i).1 (hr_eq i)
  have hrinv_int (i : Fin 3) : IsIntegral R (r i)⁻¹ :=
    isIntegral_eigenvalueRatio (inv_ne_zero (hr i).1)
      (by rw [inv_inv, add_comm]; exact hr_eq i)
  let V := integralClosure R E
  let u (i : Fin 3) : Vˣ :=
    { val := ⟨r i, hr_int i⟩
      inv := ⟨(r i)⁻¹, hrinv_int i⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ (hr i).1)
      inv_val := Subtype.ext (inv_mul_cancel₀ (hr i).1) }
  obtain ⟨ψ, hψ⟩ := exists_ringHom_integralClosure_lift (R := R) (E := E) (L := L) hinjE φ
  let rF (i : Fin 3) : L := ψ (u i : V)
  have hrF_spec : ∀ i, rF i ≠ 0 ∧ rF i + (rF i)⁻¹ =
      algebraMap F L ((SpecialLinearGroup.map φ (M i)).val.trace ^ 2 - 2) := by
    intro i
    have hu_unit : IsUnit (rF i) := (u i).isUnit.map ψ
    have hrF0 : rF i ≠ 0 := hu_unit.ne_zero
    have hinv_eq : (rF i)⁻¹ = ψ (((u i)⁻¹ : Vˣ) : V) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← ψ.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, ψ.map_one]
    refine ⟨hrF0, ?_⟩
    rw [hinv_eq, ← ψ.map_add]
    have hsumV : (u i : V) + (((u i)⁻¹ : Vˣ) : V) = algebraMap R V ((M i).val.trace ^ 2 - 2) :=
      Subtype.ext (hr_eq i)
    rw [hsumV, hψ]
    congr 1
    simp only [map_sub, map_pow, map_ofNat]
    congr 2
    exact AddMonoidHom.map_trace φ (M i).val
  intro halgQ
  let prodV : Vˣ := ∏ i : Fin 3, (u i) ^ (e i)
  have hprod_val : ((prodV : V) : E) = ∏ i, r i ^ e i := by
    change V.val (Units.coeHom V (∏ i : Fin 3, (u i) ^ (e i))) = _
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases e i with
    | ofNat m =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast]
      change (((u i ^ m : Vˣ) : V) : E) = r i ^ m
      rw [Units.val_pow_eq_pow_val, Subalgebra.coe_pow]
    | negSucc m =>
      simp only [zpow_negSucc]
      change (((((u i) ^ (m + 1))⁻¹ : Vˣ) : V) : E) = _
      rw [← inv_pow, Units.val_pow_eq_pow_val, Subalgebra.coe_pow]
      have hinv : (((u i)⁻¹ : Vˣ) : V).val = (r i)⁻¹ := rfl
      rw [hinv, inv_pow]
  have halg_prod : IsAlgebraic (ZMod p) (ψ (prodV : V)) :=
    isAlgebraic_zmod_of_isAlgebraic_rat_integral ψ (prodV : V) (hprod_val ▸ halgQ)
  have hψ_prod : ψ (prodV : V) = ∏ i, rF i ^ e i := by
    have hmap : Units.map ψ.toMonoidHom prodV =
        ∏ i : Fin 3, (Units.map ψ.toMonoidHom (u i)) ^ (e i) := by
      simp only [prodV, map_prod, map_zpow]
    change (Units.coeHom L) (Units.map ψ.toMonoidHom prodV) = _
    rw [hmap, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
    rfl
  rw [hψ_prod] at halg_prod
  exact hind rF hrF_spec e he halg_prod

/-- **Characteristic-zero multiplicative independence from mod-`p` discriminants**
(paper X, lines 1589–1611; comparison for `NarrowMarking.independent`).
Given `M : Fin 3 → SL(2, R)` over a characteristic-zero domain `R ↪ K` and a reduction
`φ : R →+* F` to a field `F` of odd prime characteristic `p` where the three reduced squared
traces are transcendental over `ZMod p` and the three reduced discriminants have pairwise
non-square products in `F`, the characteristic-zero eigenvalue ratios
`r : Fin 3 → AlgebraicClosure K` satisfy
`∀ e : Fin 3 → ℤ, e ≠ 0 → ¬ IsAlgebraic ℚ (∏ i, r i ^ e i)`. -/
theorem not_isAlgebraic_rat_prod_zpow_of_mod_prime_nonsquare
    {R K F : Type*} [CommRing R]
    [Field K] [CharZero K] [Algebra R K] (hinj : Function.Injective (algebraMap R K))
    {p : ℕ} [Fact p.Prime] [Field F] [NeZero (2 : F)] [Algebra (ZMod p) F]
    (φ : R →+* F) (M : Fin 3 → SL(2, R))
    (ht : ∀ i, Transcendental (ZMod p) ((SpecialLinearGroup.map φ (M i)).val.trace ^ 2))
    (hnsq : ∀ i j : Fin 3, i ≠ j → ¬ IsSquare
      (Marking.traceDiscriminant (SpecialLinearGroup.map φ (M i)) *
        Marking.traceDiscriminant (SpecialLinearGroup.map φ (M j))))
    (r : Fin 3 → AlgebraicClosure K)
    (hr : ∀ i, r i ≠ 0 ∧ r i + (r i)⁻¹ =
      algebraMap K (AlgebraicClosure K) ((algebraMap R K (M i).val.trace) ^ 2 - 2))
    (e : Fin 3 → ℤ) (he : e ≠ 0) :
    ¬ IsAlgebraic ℚ (∏ i, r i ^ e i) := by
  refine not_isAlgebraic_rat_prod_zpow_of_mod_prime_independent (p := p) hinj φ M
    (L := AlgebraicClosure F) (fun rF hrF e' he' ↦ ?_) r hr e he
  exact not_isAlgebraic_prod_zpow_of_not_isSquare_mul
    (fun i ↦ (SpecialLinearGroup.map φ (M i)).val.trace) ht hnsq rF hrF e' he'

/-- Direct `NarrowMarking.independent`-shaped bridge for a group representation `ρ : Γ →* SL(2, K)`
descending to `ρR : Γ →* SL(2, R)` and reducing via `φ : R →+* F` to odd prime characteristic `p`:
if the three reduced cuff matrices have transcendental squared traces over `ZMod p` and pairwise
non-square discriminant products in `F`, then the three cuff eigenvalue ratios in
`AlgebraicClosure K` are multiplicatively independent modulo `ℚ`-algebraic numbers. -/
theorem not_isAlgebraic_rat_prod_zpow_of_integral_rep_mod_prime
    {R K F Γ : Type*} [CommRing R]
    [Field K] [CharZero K] [Algebra R K] (hinj : Function.Injective (algebraMap R K))
    {p : ℕ} [Fact p.Prime] [Field F] [NeZero (2 : F)] [Algebra (ZMod p) F]
    [Group Γ] (ρ : Γ →* SL(2, K)) (ρR : Γ →* SL(2, R))
    (hdesc : ∀ g, ρ g = SpecialLinearGroup.map (algebraMap R K) (ρR g))
    (φ : R →+* F) (cuff : Fin 3 → Γ)
    (ht : ∀ i, Transcendental (ZMod p) ((SpecialLinearGroup.map φ (ρR (cuff i))).val.trace ^ 2))
    (hnsq : ∀ i j : Fin 3, i ≠ j → ¬ IsSquare
      (Marking.traceDiscriminant (SpecialLinearGroup.map φ (ρR (cuff i))) *
        Marking.traceDiscriminant (SpecialLinearGroup.map φ (ρR (cuff j)))))
    (r : Fin 3 → AlgebraicClosure K)
    (hr : ∀ i, r i ≠ 0 ∧ r i + (r i)⁻¹ =
      algebraMap K (AlgebraicClosure K) ((ρ (cuff i)).val.trace ^ 2 - 2))
    (e : Fin 3 → ℤ) (he : e ≠ 0) :
    ¬ IsAlgebraic ℚ (∏ i, r i ^ e i) := by
  have hr' : ∀ i, r i ≠ 0 ∧ r i + (r i)⁻¹ =
      algebraMap K (AlgebraicClosure K) ((algebraMap R K (ρR (cuff i)).val.trace) ^ 2 - 2) := by
    intro i
    refine ⟨(hr i).1, ?_⟩
    rw [(hr i).2, hdesc (cuff i)]
    congr 3
    exact (AddMonoidHom.map_trace (algebraMap R K) (ρR (cuff i)).val).symm
  exact not_isAlgebraic_rat_prod_zpow_of_mod_prime_nonsquare hinj φ
    (fun i ↦ ρR (cuff i)) ht hnsq r hr' e he

end CharacteristicZeroReduction

end ExoticS4.Characters
