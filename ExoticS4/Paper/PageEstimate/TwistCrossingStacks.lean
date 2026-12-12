/-
Paper X, Section 11.6 (lines 7469–7586): slope separation and centered writhe for large-twist
crossing stacks, module-level mapping-torus isotopies and peripheral-padding retracts,
test-module-independent surgery-cube and characteristic-zero spanning-strand socle assembly for
`GeometricCrossingData`, and twist-parameterized crossing families feeding `TwistCrossingFamily`.
-/
import ExoticS4.Paper.Heart.Lemma11_4Assembly
import ExoticS4.Paper.PageEstimate.ExceptionalTube
import ExoticS4.Paper.PageEstimate.GeometricSupportInputs
import ExoticS4.Paper.PageEstimate.TwistSpanningSwitch

/-!
# Twist-parameterized crossing stacks and mapping-torus isotopies (Section X:11.6)

This module formalizes the geometric and homological reductions of Paper X Section 11.6
(X 7469–7586), connecting `TwistSpanningSwitch` (PR #1958), `ExceptionalTube` (PR #1950), and
`Lemma11_4Assembly` into `GeometricCrossingData` and `TwistCrossingFamily`
(`PageEstimate/GeometricSupportInputs.lean`):

1. **Slope separation, monodromy shifts, and centered writhe (X 7501–7542)**:
   * `slope_diff_eq`, `slope_diff_monodromy_eq`: exact slope differences
     `σ₁(b₁) - σ₂(b₁) = (m b₁ - m₁ b) / (2 m₁ m₂)` and
     `σ₁'(b₁) - σ₂(b₁) = (m b₁ - m₁ b + m₂ c) / (2 m₁ m₂)`.
   * `twist_numerators_pos_of_ge`, `twist_numerators_neg_of_le`: explicit separation threshold
     `m₁ |b| + m₂ |c| + 1` ensuring uniform crossing signs in both `S` and `S'`.
   * `centered_writhe_zero_of_linking`: checkerboard-bounded zero linking between the two
     families yields equal numbers of positive and negative oriented crossings (writhe `0`),
     giving all-through shifts `(d, -d)` and `(-d', d')`.

2. **Mapping-torus isotopies and peripheral-padding retracts (`ModuleShiftRetract`,
   X 7516–7521, 7544–7546, 7569–7573)**:
   * `ModuleShiftRetract.of_vacuumHom_quasiIso`: closed bidegree-`(0, 0)` quasi-isomorphisms in
     `G.C` (such as the mapping-torus isotopy `S ≃ S'` in `W_i`) induce `ModuleShiftRetract`
     at shift `(0, 0)`.
   * `ModuleShiftRetract.of_vacuumHom_retract`, `ModuleShiftRetract.of_vacuumHom_comp_id`:
     closed bidegree-`(0, 0)` split retracts in `G.C` (such as adding paired peripheral
     corrections and retracting via scaled caps) induce `ModuleShiftRetract` at shift `(0, 0)`.

3. **Test-module-independent surgery-cube bridge and characteristic-zero spanning-strand socle
   extraction (X 7544–7586)**:
   * `SurgeryCubeFiltration.geometricStackFactors`, `NegativeFiberCube.geometricNegFactors`:
     lift positive and negative cube filtrations directly into `GeometricStackFactors` and
     `ModuleSmallerFactor` series without quantifying over any right test module `T`.
   * `SurgeryCubeFiltration.bottomLayer_top_multiplicity_one`,
     `SurgeryCubeFiltration.exists_char0_simple_socle`,
     `SurgeryCubeFiltration.exists_char0_simple_bottomLayer`: combine
     `spanning_switches_of_strand` (cyclic gap coverage in `ZMod (2m)`), bottom-layer
     `throughChar r` Euler character, and characteristic-zero `Ext¹ = 0` (`bottomLayer_Hdeg_ne_bot`,
     `exists_simpleSocle_of_Hdeg_ne_bot`) to extract `BottomLayer` unconditionally.
   * `GeometricCrossingData.ofSurgeryCube`, `GeometricCrossingData.ofChar0SimpleSurgeryCube`:
     construct `GeometricCrossingData` directly from positive and negative cube filtrations.

4. **Twist-parameterized crossing families (`TwistCrossingFamily`, X 7501–7586)**:
   * `TwistCrossingFamily.ofArithmeticProgression`: builds `TwistCrossingFamily` from any
     constant-correction arithmetic progression `b₁(k) = b₀ + P * k` (`P > 0`, e.g. `P = 2 m₁`).
   * `OneSidedTwistCrossingFamily`, `ConstantCorrectionTwistFamily`: directly model one-sided
     large twists `b₁ ≥ B₀` and finite-correction subsequence selection
     (`exists_constant_correction_subsequence`, X 7521) with fixed post-monodromy target label.
   * `TwistStackStepInputs`, `TwistStackFamilyInputs.toTwistCrossingFamily`: feed the `crossing`
     field of `GeometricSupportInputs`.
-/

noncomputable section

namespace ExoticS4

namespace PageCalculation

open GComplex DGCat ExoticS4.ThroughStateCharacter
open scoped Polynomial

/-! ### 1. Slope separation, monodromy shifts, and centered writhe (X 7501–7542) -/

section SlopeSeparation

/-- Any `m ≥ 2` splits as `m = 1 + (m - 1)` into two positive intersection half-counts
(X 7501–7503). -/
theorem crossing_count_split_even {m : ℕ} (hm : 2 ≤ m) :
    ∃ m₁ m₂ : ℕ, m = m₁ + m₂ ∧ 0 < m₁ ∧ 0 < m₂ :=
  ⟨1, m - 1, by omega, by omega, by omega⟩

/-- Exact slope difference `σ₁(b₁) - σ₂(b₁)` in the positive-crossing presentation `S`
(X 7506–7511): for `m = m₁ + m₂` with `m₁, m₂ > 0`, family 1 has slope `b₁ / (2 m₁)` and
family 2 has slope `(b - b₁) / (2 m₂)`. -/
theorem slope_diff_eq {m m₁ m₂ : ℕ} (hm : m = m₁ + m₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (b b₁ : ℤ) :
    (b₁ : ℚ) / (2 * (m₁ : ℚ)) - ((b - b₁ : ℤ) : ℚ) / (2 * (m₂ : ℚ)) =
      (((m : ℤ) * b₁ - (m₁ : ℤ) * b : ℤ) : ℚ) / (2 * (m₁ : ℚ) * (m₂ : ℚ)) := by
  have h1 : (m₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2 : (m₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  subst hm
  push_cast
  field_simp [h1, h2]
  ring

/-- Exact post-monodromy slope difference `σ₁'(b₁) - σ₂(b₁)` in the negative-crossing
presentation `S'` (X 7529–7534): after cycling level 1 past the cut with monodromy shift `c`,
family 1 has slope `(b₁ + c) / (2 m₁)`. -/
theorem slope_diff_monodromy_eq {m m₁ m₂ : ℕ} (hm : m = m₁ + m₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (b b₁ c : ℤ) :
    ((b₁ + c : ℤ) : ℚ) / (2 * (m₁ : ℚ)) - ((b - b₁ : ℤ) : ℚ) / (2 * (m₂ : ℚ)) =
      (((m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c : ℤ) : ℚ) /
        (2 * (m₁ : ℚ) * (m₂ : ℚ)) := by
  have h1 : (m₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2 : (m₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  subst hm
  push_cast
  field_simp [h1, h2]
  ring

/-- **Positive slope-separation threshold** (X 7505–7511, 7529–7534): for `m = m₁ + m₂` with
`m₁, m₂ > 0`, once `b₁ ≥ m₁ |b| + m₂ |c| + 1`, BOTH crossing numerators `m b₁ - m₁ b` and
`m b₁ - m₁ b + m₂ c` are strictly positive (so `S` has purely positive crossings and `S'` has
purely negative crossings). -/
theorem twist_numerators_pos_of_ge {m m₁ m₂ : ℕ} (hm : m = m₁ + m₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (b c b₁ : ℤ) (hb₁ : (m₁ : ℤ) * |b| + (m₂ : ℤ) * |c| + 1 ≤ b₁) :
    0 < (m : ℤ) * b₁ - (m₁ : ℤ) * b ∧
    0 < (m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c ∧
    |(m : ℤ) * b₁ - (m₁ : ℤ) * b| = (m : ℤ) * b₁ - (m₁ : ℤ) * b ∧
    |(m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c| =
      (m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c := by
  have hm_ge : (2 : ℤ) ≤ (m : ℤ) := by omega
  have hb_le : b ≤ |b| := le_abs_self b
  have hc_ge : -|c| ≤ c := neg_abs_le c
  have hnonneg_b : 0 ≤ (m₁ : ℤ) * |b| := mul_nonneg (Nat.cast_nonneg m₁) (abs_nonneg b)
  have hnonneg_c : 0 ≤ (m₂ : ℤ) * |c| := mul_nonneg (Nat.cast_nonneg m₂) (abs_nonneg c)
  have hb₁_pos : 0 < b₁ := by linarith
  have hmb₁ : b₁ ≤ (m : ℤ) * b₁ := by nlinarith
  have hm1b : (m₁ : ℤ) * b ≤ (m₁ : ℤ) * |b| :=
    mul_le_mul_of_nonneg_left hb_le (Nat.cast_nonneg m₁)
  have hm2c : -((m₂ : ℤ) * |c|) ≤ (m₂ : ℤ) * c := by
    nlinarith [Nat.cast_nonneg (α := ℤ) m₂]
  have hpos1 : 0 < (m : ℤ) * b₁ - (m₁ : ℤ) * b := by linarith
  have hpos2 : 0 < (m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c := by linarith
  exact ⟨hpos1, hpos2, abs_of_pos hpos1, abs_of_pos hpos2⟩

/-- **Negative slope-separation threshold** (symmetric to `twist_numerators_pos_of_ge`): once
`b₁ ≤ -(m₁ |b| + m₂ |c| + 1)`, BOTH crossing numerators are strictly negative (so swapping the
two height levels yields purely positive crossings in `S` and purely negative crossings in `S'`). -/
theorem twist_numerators_neg_of_le {m m₁ m₂ : ℕ} (hm : m = m₁ + m₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (b c b₁ : ℤ) (hb₁ : b₁ ≤ -((m₁ : ℤ) * |b| + (m₂ : ℤ) * |c| + 1)) :
    (m : ℤ) * b₁ - (m₁ : ℤ) * b < 0 ∧
    (m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c < 0 ∧
    |(m : ℤ) * b₁ - (m₁ : ℤ) * b| = -((m : ℤ) * b₁ - (m₁ : ℤ) * b) ∧
    |(m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c| =
      -((m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c) := by
  have hm_ge : (2 : ℤ) ≤ (m : ℤ) := by omega
  have hb_ge : -|b| ≤ b := neg_abs_le b
  have hc_le : c ≤ |c| := le_abs_self c
  have hnonneg_b : 0 ≤ (m₁ : ℤ) * |b| := mul_nonneg (Nat.cast_nonneg m₁) (abs_nonneg b)
  have hnonneg_c : 0 ≤ (m₂ : ℤ) * |c| := mul_nonneg (Nat.cast_nonneg m₂) (abs_nonneg c)
  have hb₁_neg : b₁ < 0 := by linarith
  have hmb₁ : (m : ℤ) * b₁ ≤ b₁ := by nlinarith
  have hm1b : -((m₁ : ℤ) * |b|) ≤ (m₁ : ℤ) * b := by
    nlinarith [Nat.cast_nonneg (α := ℤ) m₁]
  have hm2c : (m₂ : ℤ) * c ≤ (m₂ : ℤ) * |c| :=
    mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg m₂)
  have hneg1 : (m : ℤ) * b₁ - (m₁ : ℤ) * b < 0 := by linarith
  have hneg2 : (m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c < 0 := by linarith
  exact ⟨hneg1, hneg2, abs_of_neg hneg1, abs_of_neg hneg2⟩

/-- **Centered writhe = 0 from checkerboard-bounded zero linking** (X 7537–7542):
when two oriented families meet in `2d` crossings with zero total algebraic linking number
(`nPos - nNeg = 0`), there are `d` positive and `d` negative oriented crossings, so the
centered writhe vanishes and the all-through shifts are `(d, -d)` for a positive stack and
`(-d', d')` for a negative stack. -/
theorem centered_writhe_zero_of_linking {nPos nNeg d : ℤ}
    (htotal : nPos + nNeg = 2 * d) (hlink : nPos - nNeg = 0) :
    nPos = d ∧ nNeg = d := by
  omega

end SlopeSeparation

/-! ### 2. Mapping-torus isotopies and peripheral-padding retracts (X 7516–7573) -/

section GeometricRetracts

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}

/-- A closed bidegree-`(0, 0)` morphism in `G.C` inducing an objectwise quasi-isomorphism on
`vacuumHom` (such as the mapping-torus isotopy `S ≃ S'` in `W_i`, X 7544–7546) yields
`ModuleShiftRetract` at shift `(0, 0)`. -/
theorem ModuleShiftRetract.of_vacuumHom_quasiIso {G : PageTestGeometry R pt} {X Y : G.C.Obj}
    (u : (G.C.Hom Y X).V) (hu : (G.C.Hom Y X).d u = 0) (hdeg : u ∈ (G.C.Hom Y X).deg 0 0)
    (hq : ∀ c, ((vacuumHomMap G.vacuum u hu hdeg).app c).QuasiIso) :
    ModuleShiftRetract (vacuumHom G.vacuum X) (vacuumHom G.vacuum Y) 0 0 :=
  ModuleShiftRetract.of_quasiIso (vacuumHomMap G.vacuum u hu hdeg) hq

/-- Closed bidegree-`(0, 0)` morphisms `i : Hom Y X` and `r : Hom X Y` in `G.C` whose induced
composite on `vacuumHom` is an objectwise quasi-isomorphism (such as adding paired peripheral
corrections and retracting via scaled caps, X 7569–7573) yield `ModuleShiftRetract` at shift
`(0, 0)`. -/
theorem ModuleShiftRetract.of_vacuumHom_retract {G : PageTestGeometry R pt} {X Y : G.C.Obj}
    (i : (G.C.Hom Y X).V) (hi : (G.C.Hom Y X).d i = 0) (hideg : i ∈ (G.C.Hom Y X).deg 0 0)
    (r : (G.C.Hom X Y).V) (hr : (G.C.Hom X Y).d r = 0) (hrdeg : r ∈ (G.C.Hom X Y).deg 0 0)
    (hri : ∀ c, (((vacuumHomMap G.vacuum r hr hrdeg).comp
      (vacuumHomMap G.vacuum i hi hideg)).app c).QuasiIso) :
    ModuleShiftRetract (vacuumHom G.vacuum X) (vacuumHom G.vacuum Y) 0 0 :=
  ModuleShiftRetract.of_retract (vacuumHomMap G.vacuum i hi hideg)
    (vacuumHomMap G.vacuum r hr hrdeg) hri

/-- Strict section-retraction in `G.C`: if closed bidegree-`(0, 0)` maps `i : Hom Y X` and
`r : Hom X Y` satisfy `G.C.compL X Y X i r = G.C.id X`, then `vacuumHom G.vacuum X` is a direct
retract of `vacuumHom G.vacuum Y`, yielding `ModuleShiftRetract` at shift `(0, 0)`. -/
theorem ModuleShiftRetract.of_vacuumHom_comp_id {G : PageTestGeometry R pt} {X Y : G.C.Obj}
    (i : (G.C.Hom Y X).V) (hi : (G.C.Hom Y X).d i = 0) (hideg : i ∈ (G.C.Hom Y X).deg 0 0)
    (r : (G.C.Hom X Y).V) (hr : (G.C.Hom X Y).d r = 0) (hrdeg : r ∈ (G.C.Hom X Y).deg 0 0)
    (hcomp : G.C.compL X Y X i r = G.C.id X) :
    ModuleShiftRetract (vacuumHom G.vacuum X) (vacuumHom G.vacuum Y) 0 0 := by
  refine ModuleShiftRetract.of_vacuumHom_retract i hi hideg r hr hrdeg fun c => ?_
  have hid : (((vacuumHomMap G.vacuum r hr hrdeg).comp
      (vacuumHomMap G.vacuum i hi hideg)).app c).f = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    change G.C.compL X Y (G.vacuum.obj c) (G.C.compL Y X (G.vacuum.obj c) x i) r = x
    rw [G.C.compL_assoc X Y X (G.vacuum.obj c) r i x, hcomp]
    exact G.C.compL_id X (G.vacuum.obj c) x
  exact GComplex.Hom.quasiIso_of_bijective _ (by rw [hid]; exact Function.bijective_id)

/-- Compose a retract `i : M → N, r : N → M` with a second retract `i' : N → K, r' : K → N` at
shift `(0, 0)` when `r ∘ r' ∘ i' ∘ i` is an objectwise quasi-isomorphism (for example,
combining peripheral-correction padding with a placement identification). -/
theorem ModuleShiftRetract.of_retract_comp {M N K : R.LeftModule}
    (i : M.Hom N) (r : N.Hom M) (i' : N.Hom K) (r' : K.Hom N)
    (hcomp : ∀ c, (((r.comp r').comp (i'.comp i)).app c).QuasiIso) :
    ModuleShiftRetract M K 0 0 :=
  ModuleShiftRetract.of_retract (i'.comp i) (r.comp r') hcomp

end GeometricRetracts

/-! ### 3. Test-module-independent surgery-cube bridge and char-0 socle extraction (X 7544–7586) -/

section SurgeryCubeBridge

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}

/-- **Test-module-independent positive stack factors** from a `SurgeryCubeFiltration`
(Lemma X:11.4, X 6983–6984, 7061–7063, 7557–7559): discharges `GeometricStackFactors` without
any dependence on a right test module `T`. -/
theorem _root_.ExoticS4.DGCat.SurgeryCubeFiltration.geometricStackFactors
    {G : PageTestGeometry R pt} {P : DGCat k}
    {ι E : Type} [Fintype E] [DecidableEq E] {r W_top : ℕ}
    {cube : ThroughSurgeryCube r E} {L : ι → P.Obj} {X : P.Obj}
    {T : Multiset (ShiftLabel ι)} {b₀ : ℤ}
    (posCube : SurgeryCubeFiltration cube L X T b₀ W_top)
    {place : P.DGFunctor G.C} {l : G.Label}
    (pos_small : ∀ μ, posCube.w μ < W_top →
      Series (ModuleSmallerFactor G l) 0 (vacuumHom G.vacuum (place.obj (L μ)))) :
    GeometricStackFactors G place L l T X :=
  ⟨posCube.otherFactors, 0, posCube.simpleFiltration,
    fun x hx => ⟨posCube.otherFactors_disjoint x hx,
      pos_small x.1 (posCube.otherFactors_width x hx)⟩⟩

/-- **Top-weight multiplicity one directly on `posCube.quantumLayer Q`** (X 7049–7061,
7549–7560): sorts the unconditionally extracted bottom quantum layer `posCube.quantumLayer Q`
by perverse degree, preserving the `throughChar r` Euler character and recovering exact
multiplicity `1` for `(μ₀, -b₀, b₀)` under spanning switches. -/
theorem _root_.ExoticS4.DGCat.SurgeryCubeFiltration.bottomLayer_top_multiplicity_one
    {P : DGCat k} {ι E : Type}
    [DecidableEq ι] [Fintype E] [DecidableEq E] {r W_top : ℕ}
    {cube : ThroughSurgeryCube r E} {L : ι → P.Obj} {X : P.Obj}
    {T : Multiset (ShiftLabel ι)} {b₀ : ℤ}
    (posCube : SurgeryCubeFiltration cube L X T b₀ W_top)
    (S : P.SimpleLabels L) (Q : P.QuantumSemiorthogonal L)
    (hspan : ∀ p : Fin (r - 1), ∃ e : E, cube.annulus e = some p)
    (a₀ : ℤ) (χ : ι → ℤ[X])
    (hchar : ∀ s ∈ cube.bottomLayer,
      eulerChar χ ((posCube.fac s).filter (·.2.2 = b₀)) =
        (a₀.negOnePow : ℤ) • (Polynomial.C ((-1 : ℤ) ^ s.card) * Polynomial.X ^ cube.essentials s))
    (hX : ∀ ν, (P.Hom X (L ν)).CohGE 0) :
    ∃ (lB' : Multiset (ShiftLabel ι)) (eB' : ℤ),
      SimpleFiltration L true lB' eB' (posCube.quantumLayer Q) ∧
      (∀ t ∈ lB', 0 ≤ t.deg ∧ t.2.2 = b₀) ∧
      eulerChar χ lB' = (a₀.negOnePow : ℤ) • PageTrace.ThroughState.throughChar r ∧
      (eulerChar χ lB').coeff r = (a₀.negOnePow : ℤ) ∧
      (∀ (μ₀ : ι), (χ μ₀).Monic → (χ μ₀).natDegree = r →
        (∀ t ∈ lB', t.1 ≠ μ₀ → (χ t.1).natDegree < r) →
        signedMultiplicity μ₀ lB' = (a₀.negOnePow : ℤ) ∧
        (a₀ = -b₀ → (∀ t ∈ lB', t.1 = μ₀ → t.deg = 0) →
          lB'.count (μ₀, -b₀, b₀) = 1)) := by
  have hB : ∀ ν, ((posCube.quantumLayer Q).obj (L ν)).CohGE 0 :=
    posCube.simpleFiltration.quantumLayer_cohGE S Q b₀ hX
  obtain ⟨lB', eB', FB', hmem, heuler⟩ :=
    (posCube.simpleFiltration.quantumLayer_filtration Q b₀).sort_preserving_eulerChar S χ
  obtain ⟨hpoly, -, hcoeff⟩ := posCube.bottomLayer_eulerChar_poly hspan a₀ χ hchar
  have heuler' : eulerChar χ lB' = (a₀.negOnePow : ℤ) • PageTrace.ThroughState.throughChar r :=
    heuler.trans hpoly
  have hcoeff' : (eulerChar χ lB').coeff r = (a₀.negOnePow : ℤ) := by
    rw [heuler]
    exact hcoeff
  have hdegq : ∀ t ∈ lB', 0 ≤ t.deg ∧ t.2.2 = b₀ := by
    intro t ht
    refine ⟨FB'.forall_deg_ge S hB t ht, ?_⟩
    have hflt := Multiset.mem_filter.1 (hmem t ht)
    exact le_antisymm hflt.2 (posCube.qshift_min t hflt.1)
  refine ⟨lB', eB', FB', hdegq, heuler', hcoeff', fun μ₀ hmon hdeg hlow => ⟨?_, ?_⟩⟩
  · have htop := coeff_eulerChar_top_unique χ r μ₀ hmon hdeg hlow
    rw [Int.cast_id, hcoeff'] at htop
    exact htop.symm
  · intro ha₀ hdeg0
    have hdq : ∀ t ∈ lB', t.1 = μ₀ → t.deg = 0 ∧ t.2.2 = b₀ :=
      fun t ht hμ => ⟨hdeg0 t ht hμ, (hdegq t ht).2⟩
    have hcnt := count_eq_one_of_coeff_eulerChar_top χ r μ₀ hmon hdeg hlow hdq
      (by rw [hcoeff', ha₀, zero_sub])
    simpa only [zero_sub] using hcnt

/-- **Characteristic-zero simple socle extraction from a spanning strand** (Paper X Lemma 11.4 +
Section 11.6, X 7022–7060, 7549–7560):
combines:
1. a strand crossing sequence of length `K ≥ 2m` advancing by `±1` in `ZMod (2m)`
   (`spanning_switches_of_strand`), supplying a spanning switch in every annulus `Fin (r - 1)`;
2. `SurgeryCubeFiltration.bottomLayer_top_multiplicity_one`, proving multiplicity `1` of
   `(μ₀, d, -d)` in the perverse-sorted bottom quantum layer `posCube.quantumLayer Q`;
3. characteristic-zero `Ext¹ = 0` (`SimpleFiltration.bottomLayer_Hdeg_ne_bot`, PR #1950) and
   Yoneda socle extraction (`exists_simpleSocle_of_Hdeg_ne_bot`, PR #1950);
4. transport along `gShiftIso : P.yoneda gShift ≃ shiftedSimple L (μ₀, d, -d)`.

Produces a `δ = 0`-injective socle map `(P.yoneda gShift).Hom (posCube.quantumLayer Q)`. -/
theorem _root_.ExoticS4.DGCat.SurgeryCubeFiltration.exists_char0_simple_socle
    {P : DGCat k} {ι E : Type} [Fintype E] [DecidableEq E] {r W_top m K : ℕ}
    {cube : ThroughSurgeryCube r E} {L : ι → P.Obj} {X gShift : P.Obj}
    {T : Multiset (ShiftLabel ι)} {d : ℤ}
    (posCube : SurgeryCubeFiltration cube L X T (-d) W_top)
    (S : P.SimpleLabels L) (Q : P.QuantumSemiorthogonal L)
    (hm : 0 < m) (hK : 2 * m ≤ K)
    (annulusGap : Fin (r - 1) → ZMod (2 * m))
    (crossGap : Fin K → ZMod (2 * m))
    (hstep : (∃ p₀ : ZMod (2 * m), ∀ j : Fin K, crossGap j = p₀ + (j.val : ZMod (2 * m))) ∨
      (∃ p₀ : ZMod (2 * m), ∀ j : Fin K, crossGap j = p₀ - (j.val : ZMod (2 * m))))
    (crossEdge : Fin K → E)
    (hmatch : ∀ (p : Fin (r - 1)) (j : Fin K),
      crossGap j = annulusGap p → cube.annulus (crossEdge j) = some p)
    (χ : ι → ℤ[X])
    (hchar : ∀ s ∈ cube.bottomLayer,
      eulerChar χ ((posCube.fac s).filter (·.2.2 = -d)) =
        (d.negOnePow : ℤ) • (Polynomial.C ((-1 : ℤ) ^ s.card) * Polynomial.X ^ cube.essentials s))
    (hX : ∀ ν, (P.Hom X (L ν)).CohGE 0)
    (μ₀ : ι) (hmon : (χ μ₀).Monic) (hdeg : (χ μ₀).natDegree = r)
    (hlow : ∀ t ∈ (T + posCube.otherFactors).filter (·.2.2 ≤ -d),
      t.1 ≠ μ₀ → (χ t.1).natDegree < r)
    (hdeg0 : ∀ t ∈ (T + posCube.otherFactors).filter (·.2.2 ≤ -d), t.1 = μ₀ → t.deg = 0)
    (hext : ∀ ν : ι, ν ≠ μ₀ → (P.Hom (L ν) (L μ₀)).Hdeg 1 0 = ⊥)
    (gShiftIso : (P.yoneda gShift).Hom (shiftedSimple L (μ₀, d, -d)))
    (hgShiftIso : ∀ c, (gShiftIso.app c).QuasiIso) :
    ∃ socle : (P.yoneda gShift).Hom (posCube.quantumLayer Q),
      ∀ μ, ∀ ξ ∈ (P.Hom gShift (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0 := by
  classical
  have hspan : ∀ p : Fin (r - 1), ∃ e : E, cube.annulus e = some p := fun p => by
    obtain ⟨j, hj⟩ := spanning_switches_of_strand hm hK annulusGap crossGap hstep p
    exact ⟨crossEdge j, hmatch p j hj⟩
  have hB : ∀ ν, ((posCube.quantumLayer Q).obj (L ν)).CohGE 0 :=
    posCube.simpleFiltration.quantumLayer_cohGE S Q (-d) hX
  obtain ⟨lB', eB', FB', hmem, heuler⟩ :=
    (posCube.simpleFiltration.quantumLayer_filtration Q (-d)).sort_preserving_eulerChar S χ
  obtain ⟨hpoly, -, hcoeff⟩ := posCube.bottomLayer_eulerChar_poly hspan d χ hchar
  have hcoeff' : (eulerChar χ lB').coeff r = (d.negOnePow : ℤ) := by
    rw [heuler]
    exact hcoeff
  have hdegq : ∀ t ∈ lB', 0 ≤ t.deg ∧ t.2.2 = -d := by
    intro t ht
    refine ⟨FB'.forall_deg_ge S hB t ht, ?_⟩
    have hflt := Multiset.mem_filter.1 (hmem t ht)
    exact le_antisymm hflt.2 (posCube.qshift_min t hflt.1)
  have hlow' : ∀ t ∈ lB', t.1 ≠ μ₀ → (χ t.1).natDegree < r :=
    fun t ht => hlow t (hmem t ht)
  have hdeg0' : ∀ t ∈ lB', t.1 = μ₀ → t.deg = 0 :=
    fun t ht => hdeg0 t (hmem t ht)
  have huniq : ∀ t ∈ lB', t.1 = μ₀ → t = (μ₀, -(-d), -d) := by
    intro t ht hμ
    have hd0 : t.deg = 0 := hdeg0' t ht hμ
    have hq : t.2.2 = -d := (hdegq t ht).2
    have hdef : t.deg = t.2.1 + t.2.2 := rfl
    rcases t with ⟨ν, a, b⟩
    dsimp at hμ hd0 hq hdef
    subst hμ
    have ha : a = -(-d) := by omega
    rw [ha, hq]
  have hcount : lB'.count (μ₀, -(-d), -d) = 1 := by
    have hdq : ∀ t ∈ lB', t.1 = μ₀ → t.deg = 0 ∧ t.2.2 = -d :=
      fun t ht hμ => ⟨hdeg0' t ht hμ, (hdegq t ht).2⟩
    have hcnt := count_eq_one_of_coeff_eulerChar_top χ r μ₀ hmon hdeg hlow' hdq
      (by rw [hcoeff', zero_sub, neg_neg])
    simpa only [zero_sub] using hcnt
  have hne : ((posCube.quantumLayer Q).obj (L μ₀)).Hdeg (-(-d)) (-d) ≠ ⊥ :=
    FB'.bottomLayer_Hdeg_ne_bot S μ₀ hdegq huniq hcount (fun t _ hne _ => hext t.1 hne)
  have hsoc_ex : ∃ soc₀ : (shiftedSimple L (μ₀, -(-d), -d)).Hom (posCube.quantumLayer Q),
      ∀ μ, ∀ ξ ∈ ((shiftedSimple L (μ₀, -(-d), -d)).obj (L μ)).Hδ 0,
        (soc₀.app (L μ)).mapH ξ = 0 → ξ = 0 := by
    obtain ⟨soc₀, -, hsoc₀⟩ := exists_simpleSocle_of_Hdeg_ne_bot S hne
    exact ⟨soc₀, hsoc₀⟩
  rw [neg_neg] at hsoc_ex
  obtain ⟨soc₀, hsoc₀⟩ := hsoc_ex
  refine ⟨soc₀.comp gShiftIso, fun μ ξ hξ hzero => ?_⟩
  have hmap_mem : (gShiftIso.app (L μ)).mapH ξ ∈
      ((shiftedSimple L (μ₀, d, -d)).obj (L μ)).Hδ 0 := by
    have hsub : Submodule.map (gShiftIso.app (L μ)).mapH ((P.Hom gShift (L μ)).Hδ 0) ≤
        ((shiftedSimple L (μ₀, d, -d)).obj (L μ)).Hδ 0 := by
      rw [GComplex.Hδ, Submodule.map_iSup]
      refine iSup_le fun h => ?_
      refine le_trans ?_ (le_iSup (fun h' =>
        ((shiftedSimple L (μ₀, d, -d)).obj (L μ)).Hdeg h' (0 - h')) h)
      rintro _ ⟨η, hη, rfl⟩
      exact (gShiftIso.app (L μ)).mapH_mem_Hdeg hη
    exact hsub ⟨ξ, hξ, rfl⟩
  have hcomp_zero : (soc₀.app (L μ)).mapH ((gShiftIso.app (L μ)).mapH ξ) = 0 := by
    simpa [LeftModule.Hom.comp, GComplex.Hom.mapH_comp] using hzero
  have hzero' : (gShiftIso.app (L μ)).mapH ξ = 0 := hsoc₀ μ _ hmap_mem hcomp_zero
  exact (hgShiftIso (L μ)).1 (hzero'.trans (map_zero _).symm)

/-- Unconditional `BottomLayer L gShift X (-d)` extracted in characteristic zero from a
spanning strand and Weyl `Ext¹ = 0`. -/
theorem _root_.ExoticS4.DGCat.SurgeryCubeFiltration.exists_char0_simple_bottomLayer
    {P : DGCat k} {ι E : Type} [Fintype E] [DecidableEq E] {r W_top m K : ℕ}
    {cube : ThroughSurgeryCube r E} {L : ι → P.Obj} {X gShift : P.Obj}
    {T : Multiset (ShiftLabel ι)} {d : ℤ}
    (posCube : SurgeryCubeFiltration cube L X T (-d) W_top)
    (S : P.SimpleLabels L) (Q : P.QuantumSemiorthogonal L)
    (hm : 0 < m) (hK : 2 * m ≤ K)
    (annulusGap : Fin (r - 1) → ZMod (2 * m))
    (crossGap : Fin K → ZMod (2 * m))
    (hstep : (∃ p₀ : ZMod (2 * m), ∀ j : Fin K, crossGap j = p₀ + (j.val : ZMod (2 * m))) ∨
      (∃ p₀ : ZMod (2 * m), ∀ j : Fin K, crossGap j = p₀ - (j.val : ZMod (2 * m))))
    (crossEdge : Fin K → E)
    (hmatch : ∀ (p : Fin (r - 1)) (j : Fin K),
      crossGap j = annulusGap p → cube.annulus (crossEdge j) = some p)
    (χ : ι → ℤ[X])
    (hchar : ∀ s ∈ cube.bottomLayer,
      eulerChar χ ((posCube.fac s).filter (·.2.2 = -d)) =
        (d.negOnePow : ℤ) • (Polynomial.C ((-1 : ℤ) ^ s.card) * Polynomial.X ^ cube.essentials s))
    (hX : ∀ ν, (P.Hom X (L ν)).CohGE 0)
    (μ₀ : ι) (hmon : (χ μ₀).Monic) (hdeg : (χ μ₀).natDegree = r)
    (hlow : ∀ t ∈ (T + posCube.otherFactors).filter (·.2.2 ≤ -d),
      t.1 ≠ μ₀ → (χ t.1).natDegree < r)
    (hdeg0 : ∀ t ∈ (T + posCube.otherFactors).filter (·.2.2 ≤ -d), t.1 = μ₀ → t.deg = 0)
    (hext : ∀ ν : ι, ν ≠ μ₀ → (P.Hom (L ν) (L μ₀)).Hdeg 1 0 = ⊥)
    (gShiftIso : (P.yoneda gShift).Hom (shiftedSimple L (μ₀, d, -d)))
    (hgShiftIso : ∀ c, (gShiftIso.app c).QuasiIso) :
    Nonempty (BottomLayer L gShift X (-d)) := by
  obtain ⟨socle, hsocle⟩ :=
    posCube.exists_char0_simple_socle S Q hm hK annulusGap crossGap hstep crossEdge hmatch
      χ hchar hX μ₀ hmon hdeg hlow hdeg0 hext gShiftIso hgShiftIso
  exact ⟨posCube.bottomLayer Q socle hsocle⟩

/-- **Test-module-independent switched-state cube filtration** for the fiber `M` of the negative
crossing stack projection `stack gThr μThr → stack gNeg μNeg` (X 7064–7068, 7565–7567). -/
structure NegativeFiberCube {P : DGCat k} {ι : Type} (σ : Type) (L : ι → P.Obj)
    (M : P.LeftModule) (topWidth : ℕ) where
  /-- Switched states indexing the cube filtration of `M`. -/
  states : List σ
  /-- Shifted-simple factors of each switched state. -/
  fac : σ → Multiset (ShiftLabel ι)
  /-- Width of each simple label (minimal intersection with the node on the page). -/
  w : ι → ℕ
  /-- Width of each switched state after discarding contractible circles. -/
  stateWidth : σ → ℕ
  /-- Staged filtration of the negative-stack fiber `M` by switched states. -/
  filtration : StagedFiltration L (states.map fac) M
  /-- Filtering powers by simples does not increase width (X 7062–7063). -/
  fac_width : ∀ s ∈ states, ∀ x ∈ fac s, w x.1 ≤ stateWidth s
  /-- Every switched state has strictly smaller width than `topWidth` (X 6977–6978). -/
  switched_width_lt : ∀ s ∈ states, stateWidth s < topWidth

/-- Every simple factor of a `NegativeFiberCube` has width strictly below `topWidth`. -/
theorem NegativeFiberCube.factor_width_lt {P : DGCat k} {ι σ : Type} {L : ι → P.Obj}
    {M : P.LeftModule} {topWidth : ℕ} (c : NegativeFiberCube σ L M topWidth)
    {x : ShiftLabel ι} (hx : x ∈ (c.states.map c.fac).sum) : c.w x.1 < topWidth := by
  obtain ⟨m, hm, hxm⟩ := StagedFiltration.exists_mem_of_mem_sum hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
  exact (c.fac_width s hs x hxm).trans_lt (c.switched_width_lt s hs)

/-- Test-module-independent negative-fiber filtration and smaller-intersection series from a
`NegativeFiberCube`. -/
theorem NegativeFiberCube.geometricNegFactors {G : PageTestGeometry R pt} {P : DGCat k}
    {ι σ : Type} {L : ι → P.Obj} {M : P.LeftModule} {topWidth : ℕ}
    (c : NegativeFiberCube σ L M topWidth) {place : P.DGFunctor G.C} {l : G.Label}
    (neg_small : ∀ μ, c.w μ < topWidth →
      Series (ModuleSmallerFactor G l) 0 (vacuumHom G.vacuum (place.obj (L μ)))) :
    ∃ (negFactors : Multiset (ShiftLabel ι)) (e : ℤ), SimpleFiltration L false negFactors e M ∧
      ∀ x ∈ negFactors,
        Series (ModuleSmallerFactor G l) 0 (vacuumHom G.vacuum (place.obj (L x.1))) :=
  ⟨(c.states.map c.fac).sum, 0, c.filtration.simpleFiltration 0,
    fun _ hx => neg_small _ (c.factor_width_lt hx)⟩

/-- **Test-module-independent `GeometricCrossingData` constructor from surgery cubes**
(Section X:11.6, X 7544–7586): builds `GeometricCrossingData` directly from a positive
`SurgeryCubeFiltration`, a `δ = 0`-injective socle map into its bottom quantum layer, a
negative `NegativeFiberCube`, and module-level `ModuleShiftRetract` comparisons (`source`,
`isotopy`, `through`). -/
def GeometricCrossingData.ofSurgeryCube {G : PageTestGeometry R pt} {P : DGCat k}
    {ι γ E σ : Type} [Fintype E] [DecidableEq E] {r W_top W_neg : ℕ}
    {cube : ThroughSurgeryCube r E} {L : ι → P.Obj} (Q : P.QuantumSemiorthogonal L)
    {stack : γ → ι → P.Obj} {l target : G.Label} {a : l.Relift} {d d' : ℤ}
    (place : P.DGFunctor G.C)
    (g gShift : P.Obj)
    (shift : ((P.yoneda g).bishift d (-d)).Hom (P.yoneda gShift))
    (shift_quasiIso : ∀ c, (shift.app c).QuasiIso)
    (gFactors : Multiset ι)
    (g_filtration : ∃ e, SimpleFiltration L false (gFactors.map (internalShift d)) e
      (P.yoneda gShift))
    (gPos : γ) (μPos : ι)
    (posCube : SurgeryCubeFiltration cube L (stack gPos μPos)
      (gFactors.map (internalShift d)) (-d) W_top)
    (socle : (P.yoneda gShift).Hom (posCube.quantumLayer Q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom gShift (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0)
    (pos_small : ∀ μ, posCube.w μ < W_top →
      Series (ModuleSmallerFactor G l) 0 (vacuumHom G.vacuum (place.obj (L μ))))
    (source : ModuleShiftRetract (G.test a.val) (vacuumHom G.vacuum (place.obj g)) 0 0)
    (gNeg : γ) (μNeg : ι)
    (isotopy : ModuleShiftRetract (vacuumHom G.vacuum (place.obj (stack gPos μPos)))
      (vacuumHom G.vacuum (place.obj (stack gNeg μNeg))) 0 0)
    (gThr : γ) (μThr : ι) (g' : P.Obj)
    (shift' : ((P.yoneda g').bishift (-d') d').Hom (P.yoneda (stack gThr μThr)))
    (shift'_quasiIso : ∀ c, (shift'.app c).QuasiIso)
    (incl : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).V)
    (incl_closed : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).d incl = 0)
    (incl_deg : incl ∈ (P.Hom (stack gThr μThr) (stack gNeg μNeg)).deg 0 0)
    (negCube : NegativeFiberCube σ L
      (LeftModule.cone ((P.yoneda (stack gThr μThr)).ofElement (stack gNeg μNeg)
        incl incl_closed incl_deg)) W_neg)
    (neg_small : ∀ μ, negCube.w μ < W_neg →
      Series (ModuleSmallerFactor G l) 0 (vacuumHom G.vacuum (place.obj (L μ))))
    (tgt : target.Relift)
    (through : ModuleShiftRetract (vacuumHom G.vacuum (place.obj g')) (G.test tgt.val) 0 0) :
    GeometricCrossingData G L stack l target a d d' where
  place := place
  g := g
  gShift := gShift
  shift := shift
  shift_quasiIso := shift_quasiIso
  gFactors := gFactors
  g_filtration := g_filtration
  gPos := gPos
  μPos := μPos
  bottom := posCube.bottomLayer Q socle hsocle
  source := source
  pos := posCube.geometricStackFactors pos_small
  gNeg := gNeg
  μNeg := μNeg
  isotopy := isotopy
  gThr := gThr
  μThr := μThr
  g' := g'
  shift' := shift'
  shift'_quasiIso := shift'_quasiIso
  incl := incl
  incl_closed := incl_closed
  incl_deg := incl_deg
  negFactors := (negCube.states.map negCube.fac).sum
  neg_filtration := ⟨0, negCube.filtration.simpleFiltration 0⟩
  neg_small := fun _ hx => neg_small _ (negCube.factor_width_lt hx)
  tgt := tgt
  through := through

/-- **Characteristic-zero simple-source `GeometricCrossingData` constructor**: discharges the
socle map `socle`/`hsocle` automatically from a spanning strand of `K ≥ 2m` crossings,
bottom-layer `throughChar r` Euler character, and Weyl `Ext¹ = 0` vanishing. -/
def GeometricCrossingData.ofChar0SimpleSurgeryCube {G : PageTestGeometry R pt} {P : DGCat k}
    {ι γ E σ : Type} [Fintype E] [DecidableEq E] {r W_top W_neg m K : ℕ}
    {cube : ThroughSurgeryCube r E} {L : ι → P.Obj} (S : P.SimpleLabels L)
    (Q : P.QuantumSemiorthogonal L) {stack : γ → ι → P.Obj} {l target : G.Label}
    {a : l.Relift} {d d' : ℤ}
    (place : P.DGFunctor G.C)
    (g gShift : P.Obj)
    (shift : ((P.yoneda g).bishift d (-d)).Hom (P.yoneda gShift))
    (shift_quasiIso : ∀ c, (shift.app c).QuasiIso)
    (μ₀ : ι)
    (g_filtration : ∃ e, SimpleFiltration L false (({μ₀} : Multiset ι).map (internalShift d)) e
      (P.yoneda gShift))
    (gShiftIso : (P.yoneda gShift).Hom (shiftedSimple L (μ₀, d, -d)))
    (hgShiftIso : ∀ c, (gShiftIso.app c).QuasiIso)
    (gPos : γ) (μPos : ι)
    (posCube : SurgeryCubeFiltration cube L (stack gPos μPos)
      (({μ₀} : Multiset ι).map (internalShift d)) (-d) W_top)
    (hm : 0 < m) (hK : 2 * m ≤ K)
    (annulusGap : Fin (r - 1) → ZMod (2 * m))
    (crossGap : Fin K → ZMod (2 * m))
    (hstep : (∃ p₀ : ZMod (2 * m), ∀ j : Fin K, crossGap j = p₀ + (j.val : ZMod (2 * m))) ∨
      (∃ p₀ : ZMod (2 * m), ∀ j : Fin K, crossGap j = p₀ - (j.val : ZMod (2 * m))))
    (crossEdge : Fin K → E)
    (hmatch : ∀ (p : Fin (r - 1)) (j : Fin K),
      crossGap j = annulusGap p → cube.annulus (crossEdge j) = some p)
    (χ : ι → ℤ[X])
    (hchar : ∀ s ∈ cube.bottomLayer,
      eulerChar χ ((posCube.fac s).filter (·.2.2 = -d)) =
        (d.negOnePow : ℤ) • (Polynomial.C ((-1 : ℤ) ^ s.card) * Polynomial.X ^ cube.essentials s))
    (hX : ∀ ν, (P.Hom (stack gPos μPos) (L ν)).CohGE 0)
    (hmon : (χ μ₀).Monic) (hdeg : (χ μ₀).natDegree = r)
    (hlow : ∀ t ∈ (({μ₀} : Multiset ι).map (internalShift d) + posCube.otherFactors).filter
      (·.2.2 ≤ -d), t.1 ≠ μ₀ → (χ t.1).natDegree < r)
    (hdeg0 : ∀ t ∈ (({μ₀} : Multiset ι).map (internalShift d) + posCube.otherFactors).filter
      (·.2.2 ≤ -d), t.1 = μ₀ → t.deg = 0)
    (hext : ∀ ν : ι, ν ≠ μ₀ → (P.Hom (L ν) (L μ₀)).Hdeg 1 0 = ⊥)
    (pos_small : ∀ μ, posCube.w μ < W_top →
      Series (ModuleSmallerFactor G l) 0 (vacuumHom G.vacuum (place.obj (L μ))))
    (source : ModuleShiftRetract (G.test a.val) (vacuumHom G.vacuum (place.obj g)) 0 0)
    (gNeg : γ) (μNeg : ι)
    (isotopy : ModuleShiftRetract (vacuumHom G.vacuum (place.obj (stack gPos μPos)))
      (vacuumHom G.vacuum (place.obj (stack gNeg μNeg))) 0 0)
    (gThr : γ) (μThr : ι) (g' : P.Obj)
    (shift' : ((P.yoneda g').bishift (-d') d').Hom (P.yoneda (stack gThr μThr)))
    (shift'_quasiIso : ∀ c, (shift'.app c).QuasiIso)
    (incl : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).V)
    (incl_closed : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).d incl = 0)
    (incl_deg : incl ∈ (P.Hom (stack gThr μThr) (stack gNeg μNeg)).deg 0 0)
    (negCube : NegativeFiberCube σ L
      (LeftModule.cone ((P.yoneda (stack gThr μThr)).ofElement (stack gNeg μNeg)
        incl incl_closed incl_deg)) W_neg)
    (neg_small : ∀ μ, negCube.w μ < W_neg →
      Series (ModuleSmallerFactor G l) 0 (vacuumHom G.vacuum (place.obj (L μ))))
    (tgt : target.Relift)
    (through : ModuleShiftRetract (vacuumHom G.vacuum (place.obj g')) (G.test tgt.val) 0 0) :
    GeometricCrossingData G L stack l target a d d' :=
  let hsoc := posCube.exists_char0_simple_socle S Q hm hK annulusGap crossGap hstep crossEdge
    hmatch χ hchar hX μ₀ hmon hdeg hlow hdeg0 hext gShiftIso hgShiftIso
  GeometricCrossingData.ofSurgeryCube Q place g gShift shift shift_quasiIso {μ₀} g_filtration
    gPos μPos posCube (Classical.choose hsoc) (Classical.choose_spec hsoc) pos_small source
    gNeg μNeg isotopy gThr μThr g' shift' shift'_quasiIso incl incl_closed incl_deg negCube
    neg_small tgt through

end SurgeryCubeBridge

/-! ### 4. Twist-parameterized crossing families (Section X:11.6, X 7501–7586) -/

section TwistFamilyAssembly

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}

/-- **Constant-correction arithmetic progression reparameterization** (X 7505–7521):
restricting the twist parameter to an arithmetic progression `b₁(k) = b₀ + P * k` (`P > 0`, e.g.
`P = 2 * m₁` so a full Dehn twist along the node preserves the mod-2 homology class and keeps
the checkerboard peripheral correction constant for all `k : ℤ`) produces a genuine
`TwistCrossingFamily G L stack l target a` with reparameterized multiplicity `m * P`. -/
def TwistCrossingFamily.ofArithmeticProgression {G : PageTestGeometry R pt} {P : DGCat k}
    {ι γ : Type} {L : ι → P.Obj} {stack : γ → ι → P.Obj} {l target : G.Label} {a : l.Relift}
    (m m₁ m₂ step : ℕ) (hm : 0 < m) (hstep : 0 < step) (b₀ b c : ℤ) (K₀ : ℕ)
    (data : ∀ k : ℤ, (K₀ : ℤ) ≤ |k| →
      GeometricCrossingData G L stack l target a
        |(m : ℤ) * (b₀ + (step : ℤ) * k) - (m₁ : ℤ) * b|
        |(m : ℤ) * (b₀ + (step : ℤ) * k) - (m₁ : ℤ) * b + (m₂ : ℤ) * c|) :
    TwistCrossingFamily G L stack l target a where
  m := m * step
  m₁ := 1
  m₂ := m₂
  hm := Nat.mul_pos hm hstep
  b := (m₁ : ℤ) * b - (m : ℤ) * b₀
  c := c
  B₀ := K₀
  data k hk := by
    have h1 : |(((m * step : ℕ) : ℤ) * k - ((1 : ℕ) : ℤ) * ((m₁ : ℤ) * b - (m : ℤ) * b₀))| =
        |(m : ℤ) * (b₀ + (step : ℤ) * k) - (m₁ : ℤ) * b| := by
      congr 1
      push_cast
      ring
    have h2 : |(((m * step : ℕ) : ℤ) * k - ((1 : ℕ) : ℤ) * ((m₁ : ℤ) * b - (m : ℤ) * b₀) +
          (m₂ : ℤ) * c)| =
        |(m : ℤ) * (b₀ + (step : ℤ) * k) - (m₁ : ℤ) * b + (m₂ : ℤ) * c| := by
      congr 1
      push_cast
      ring
    rw [h1, h2]
    exact data k hk

/-- **One-sided positive-twist crossing family** (Paper X Section 11.6, X 7505–7542):
requires crossing data ONLY for sufficiently large positive twists `b₁ ≥ B₀` above the
slope-separation threshold `m₁ |b| + m₂ |c| + 1`, where both `d = m b₁ - m₁ b` and
`d' = m b₁ - m₁ b + m₂ c` are strictly positive. -/
structure OneSidedTwistCrossingFamily (G : PageTestGeometry R pt) {P : DGCat k} {ι γ : Type}
    (L : ι → P.Obj) (stack : γ → ι → P.Obj) (l target : G.Label) (a : l.Relift) where
  /-- Total intersection half-count `m = m₁ + m₂`. -/
  m : ℕ
  /-- Multiplicity of family 1. -/
  m₁ : ℕ
  /-- Multiplicity of family 2. -/
  m₂ : ℕ
  hm : m = m₁ + m₂
  hm₁ : 0 < m₁
  hm₂ : 0 < m₂
  /-- Twist offset `b`. -/
  b : ℤ
  /-- Monodromy shift `c`. -/
  c : ℤ
  /-- Positive twist threshold `B₀` separating slopes and supplying spanning switches. -/
  B₀ : ℕ
  /-- Crossing comparison data for every positive twist `b₁ ≥ B₀` above the slope threshold. -/
  data : ∀ b₁ : ℤ, (B₀ : ℤ) ≤ b₁ → (m₁ : ℤ) * |b| + (m₂ : ℤ) * |c| + 1 ≤ b₁ →
    GeometricCrossingData G L stack l target a
      ((m : ℤ) * b₁ - (m₁ : ℤ) * b)
      ((m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c)

/-- A `OneSidedTwistCrossingFamily` produces a `CrossingStep G T` for every right test module `T`
and every threshold `N : ℤ`. -/
def OneSidedTwistCrossingFamily.toCrossingStep {G : PageTestGeometry R pt} {P : DGCat k}
    {ι γ : Type} {L : ι → P.Obj} {stack : γ → ι → P.Obj} {l target : G.Label} {a : l.Relift}
    (F : OneSidedTwistCrossingFamily G L stack l target a) (T : R.RightModule) (N : ℤ) :
    CrossingStep G T L stack l target a N := by
  let b₁ : ℤ := max (F.B₀ : ℤ) ((F.m₁ : ℤ) * |F.b| + (F.m₂ : ℤ) * |F.c| + |N| + 1)
  have hB₀ : (F.B₀ : ℤ) ≤ b₁ := le_max_left _ _
  have hsep : (F.m₁ : ℤ) * |F.b| + (F.m₂ : ℤ) * |F.c| + 1 ≤ b₁ := by
    have h := le_max_right (F.B₀ : ℤ) ((F.m₁ : ℤ) * |F.b| + (F.m₂ : ℤ) * |F.c| + |N| + 1)
    linarith [abs_nonneg N]
  have hpos := twist_numerators_pos_of_ge F.hm F.hm₁ F.hm₂ F.b F.c b₁ hsep
  have hlarge : N < ((F.m : ℤ) * b₁ - (F.m₁ : ℤ) * F.b) +
      ((F.m : ℤ) * b₁ - (F.m₁ : ℤ) * F.b + (F.m₂ : ℤ) * F.c) := by
    have hm_ge : (2 : ℤ) ≤ (F.m : ℤ) := by have := F.hm; have := F.hm₁; have := F.hm₂; omega
    have hb_le : F.b ≤ |F.b| := le_abs_self F.b
    have hN_le : N ≤ |N| := le_abs_self N
    have hbig : (F.m₁ : ℤ) * |F.b| + (F.m₂ : ℤ) * |F.c| + |N| + 1 ≤ b₁ := le_max_right _ _
    have hnonneg_b : 0 ≤ (F.m₁ : ℤ) * |F.b| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    have hnonneg_c : 0 ≤ (F.m₂ : ℤ) * |F.c| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    have hb₁_pos : 0 < b₁ := by linarith [abs_nonneg N]
    have hmb₁ : b₁ ≤ (F.m : ℤ) * b₁ := by nlinarith
    have hm1b : (F.m₁ : ℤ) * F.b ≤ (F.m₁ : ℤ) * |F.b| :=
      mul_le_mul_of_nonneg_left hb_le (Nat.cast_nonneg _)
    linarith [hpos.2.1]
  exact (F.data b₁ hB₀ hsep).toCrossingStep hlarge T

/-- Restrict a `OneSidedTwistCrossingFamily` to `G.toNonpositive`. -/
def OneSidedTwistCrossingFamily.toNonpositive {G : PageTestGeometry R pt} {P : DGCat k}
    {ι γ : Type} {L : ι → P.Obj} {stack : γ → ι → P.Obj} {l target : G.Label} {a : l.Relift}
    (F : OneSidedTwistCrossingFamily G L stack l target a) :
    OneSidedTwistCrossingFamily G.toNonpositive L stack (G.toNonpositiveLabel l)
      (G.toNonpositiveLabel target) (G.toNonpositiveRelift l a) where
  m := F.m
  m₁ := F.m₁
  m₂ := F.m₂
  hm := F.hm
  hm₁ := F.hm₁
  hm₂ := F.hm₂
  b := F.b
  c := F.c
  B₀ := F.B₀
  data b₁ hB₀ hsep := (F.data b₁ hB₀ hsep).toNonpositive

/-- **Finite-correction twist family** (Paper X Section 11.6, X 7516–7525, 7581–7586):
each twist parameter `b₁` chooses a checkerboard peripheral correction `corr b₁ : α` in a finite
set `α` (such as `Fin 4 → Bool` at the three non-omitted cuffs), determining a target label
`target (corr b₁)` that depends ONLY on `corr b₁` (since the post-monodromy all-through twist
`(b₁ + c) + (b - b₁) = b + c` is independent of `b₁`). Passing to a constant-correction
subsequence via `exists_constant_correction_subsequence` fixes a single target label independent
of `N` and `T`. -/
structure ConstantCorrectionTwistFamily (G : PageTestGeometry R pt) {P : DGCat k} {ι γ : Type}
    (L : ι → P.Obj) (stack : γ → ι → P.Obj) (l : G.Label) (a : l.Relift) where
  /-- Finite type of peripheral correction patterns (e.g., `Fin 4 → Bool`). -/
  corrType : Type
  instFinite : Finite corrType
  /-- Peripheral correction chosen at twist parameter `b₁`. -/
  corr : ℤ → corrType
  /-- Fixed post-monodromy target label determined solely by the peripheral correction. -/
  target : corrType → G.Label
  /-- Total intersection half-count `m = m₁ + m₂`. -/
  m : ℕ
  /-- Multiplicity of family 1. -/
  m₁ : ℕ
  /-- Multiplicity of family 2. -/
  m₂ : ℕ
  hm : m = m₁ + m₂
  hm₁ : 0 < m₁
  /-- Twist offset `b`. -/
  b : ℤ
  /-- Monodromy shift `c`. -/
  c : ℤ
  /-- Slope-separation threshold `B₀`. -/
  B₀ : ℕ
  /-- Crossing comparison data whenever `|b₁| ≥ B₀` and total crossings exceed `(2 m₁)(2 m)`. -/
  data : ∀ b₁ : ℤ, (B₀ : ℤ) ≤ |b₁| →
    (2 * (m₁ : ℤ)) * (2 * (m : ℤ)) ≤ 2 * |(m : ℤ) * b₁ - (m₁ : ℤ) * b| →
    GeometricCrossingData G L stack l (target (corr b₁)) a
      |(m : ℤ) * b₁ - (m₁ : ℤ) * b|
      |(m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c|

/-- **Subsequence stabilization of the fixed target label** (X 7521, 7581–7586):
selects a single peripheral correction `a₀ : F.corrType` via
`exists_constant_correction_subsequence` and produces a `CrossingStep G T` to the fixed target
`F.target a₀` for every right test module `T` and every threshold `N : ℤ`. -/
theorem ConstantCorrectionTwistFamily.exists_fixed_target {G : PageTestGeometry R pt}
    {P : DGCat k} {ι γ : Type} {L : ι → P.Obj} {stack : γ → ι → P.Obj} {l : G.Label}
    {a : l.Relift} (F : ConstantCorrectionTwistFamily G L stack l a) :
    ∃ a₀ : F.corrType, ∀ (T : R.RightModule) (N : ℤ),
      Nonempty (CrossingStep G T L stack l (F.target a₀) a N) := by
  let _ := F.instFinite
  obtain ⟨a₀, ha₀⟩ := exists_constant_correction_subsequence F.corr F.hm F.hm₁ F.b F.c F.B₀
  refine ⟨a₀, fun T N => ?_⟩
  obtain ⟨b₁, hcorr, hB₀, hlarge, hspan⟩ := ha₀ N
  have hdata := F.data b₁ hB₀ hspan
  rw [hcorr] at hdata
  exact ⟨hdata.toCrossingStep hlarge T⟩

/-- **Single-twist geometric stack inputs** (Section X:11.6, X 7544–7586): bundles the positive
`SurgeryCubeFiltration`, `δ = 0`-injective bottom-layer socle, negative `NegativeFiberCube`,
closed bidegree-`(0, 0)` mapping-torus isotopy `S ≃ S'` in `G.C`, peripheral-padding retracts,
and smaller-width reductions for one twist parameter with crossing half-counts `d, d'`. -/
structure TwistStackStepInputs (G : PageTestGeometry R pt) {P : DGCat k} {ι γ : Type}
    (L : ι → P.Obj) (Q : P.QuantumSemiorthogonal L) (stack : γ → ι → P.Obj)
    (l target : G.Label) (a : l.Relift) (d d' : ℤ) where
  /-- Placement functor from the four-holed page category `P` into `G.C`. -/
  place : P.DGFunctor G.C
  /-- Source tangle object `g` in `P`. -/
  g : P.Obj
  /-- Shifted tangle object representing `g⟨d, -d⟩`. -/
  gShift : P.Obj
  /-- Quasi-isomorphism `P.yoneda g⟨d, -d⟩ → P.yoneda gShift`. -/
  shift : ((P.yoneda g).bishift d (-d)).Hom (P.yoneda gShift)
  shift_quasiIso : ∀ c, (shift.app c).QuasiIso
  /-- Simple factors of `g` before internal shift by `d`. -/
  gFactors : Multiset ι
  g_filtration : ∃ e, SimpleFiltration L false (gFactors.map (internalShift d)) e
    (P.yoneda gShift)
  /-- Positive crossing stack generator index. -/
  gPos : γ
  /-- Positive crossing stack simple index. -/
  μPos : ι
  /-- Parallel through circle count `r` of the positive surgery cube. -/
  r : ℕ
  /-- Crossing index type of the positive surgery cube. -/
  crossType : Type
  /-- Finiteness instance on `crossType`. -/
  instFintype : Fintype crossType
  /-- Decidable equality instance on `crossType`. -/
  instDecidableEq : DecidableEq crossType
  /-- Underlying `ThroughSurgeryCube` for the positive crossing stack. -/
  cube : @ThroughSurgeryCube r crossType instFintype instDecidableEq
  /-- Top width of the positive surgery cube. -/
  topWidth : ℕ
  /-- Positive-stack cube-of-resolutions filtration. -/
  posCube : @SurgeryCubeFiltration k _ P ι crossType instFintype instDecidableEq r cube L
    (stack gPos μPos) (gFactors.map (internalShift d)) (-d) topWidth
  /-- Socle inclusion into the unconditionally extracted bottom quantum layer. -/
  socle : (P.yoneda gShift).Hom (@SurgeryCubeFiltration.quantumLayer k _ P ι L crossType
    instFintype instDecidableEq r cube (stack gPos μPos) (gFactors.map (internalShift d)) (-d)
    topWidth posCube Q)
  hsocle : ∀ μ, ∀ ξ ∈ (P.Hom gShift (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0
  pos_small : ∀ μ, posCube.w μ < topWidth →
    Series (ModuleSmallerFactor G l) 0 (vacuumHom G.vacuum (place.obj (L μ)))
  /-- Peripheral-padding retraction `G.test a.val ↪ vacuumHom G.vacuum (place.obj g)`. -/
  source : ModuleShiftRetract (G.test a.val) (vacuumHom G.vacuum (place.obj g)) 0 0
  /-- Negative crossing stack generator index. -/
  gNeg : γ
  /-- Negative crossing stack simple index. -/
  μNeg : ι
  /-- Closed bidegree-`(0, 0)` mapping-torus isotopy `S ≃ S'` in `G.C` (X 7544–7546). -/
  isotopyMap : (G.C.Hom (place.obj (stack gNeg μNeg)) (place.obj (stack gPos μPos))).V
  isotopy_closed : (G.C.Hom (place.obj (stack gNeg μNeg)) (place.obj (stack gPos μPos))).d
    isotopyMap = 0
  isotopy_deg : isotopyMap ∈ (G.C.Hom (place.obj (stack gNeg μNeg))
    (place.obj (stack gPos μPos))).deg 0 0
  isotopy_quasiIso : ∀ c, ((vacuumHomMap G.vacuum isotopyMap isotopy_closed
    isotopy_deg).app c).QuasiIso
  /-- All-through target stack generator index. -/
  gThr : γ
  /-- All-through target stack simple index. -/
  μThr : ι
  /-- Unshifted target tangle object `g'` in `P`. -/
  g' : P.Obj
  /-- Quasi-isomorphism `P.yoneda g'⟨-d', d'⟩ → P.yoneda (stack gThr μThr)`. -/
  shift' : ((P.yoneda g').bishift (-d') d').Hom (P.yoneda (stack gThr μThr))
  shift'_quasiIso : ∀ c, (shift'.app c).QuasiIso
  /-- Closed bidegree-`(0, 0)` inclusion `stack gThr μThr → stack gNeg μNeg`. -/
  incl : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).V
  incl_closed : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).d incl = 0
  incl_deg : incl ∈ (P.Hom (stack gThr μThr) (stack gNeg μNeg)).deg 0 0
  /-- Switched-state index type of the negative-stack fiber. -/
  negStateType : Type
  /-- Top width bound for the negative-stack fiber cube. -/
  negWidth : ℕ
  /-- Switched-state cube filtration of the negative-stack fiber. -/
  negCube : NegativeFiberCube negStateType L
    (LeftModule.cone ((P.yoneda (stack gThr μThr)).ofElement (stack gNeg μNeg)
      incl incl_closed incl_deg)) negWidth
  neg_small : ∀ μ, negCube.w μ < negWidth →
    Series (ModuleSmallerFactor G l) 0 (vacuumHom G.vacuum (place.obj (L μ)))
  /-- Target relift and comparison `vacuumHom G.vacuum (place.obj g') → G.test tgt.val`. -/
  tgt : target.Relift
  through : ModuleShiftRetract (vacuumHom G.vacuum (place.obj g')) (G.test tgt.val) 0 0

/-- Assemble `GeometricCrossingData` from `TwistStackStepInputs`. -/
def TwistStackStepInputs.toGeometricCrossingData {G : PageTestGeometry R pt} {P : DGCat k}
    {ι γ : Type} {L : ι → P.Obj} {Q : P.QuantumSemiorthogonal L} {stack : γ → ι → P.Obj}
    {l target : G.Label} {a : l.Relift} {d d' : ℤ}
    (I : TwistStackStepInputs G L Q stack l target a d d') :
    GeometricCrossingData G L stack l target a d d' := by
  letI := I.instFintype
  letI := I.instDecidableEq
  exact GeometricCrossingData.ofSurgeryCube Q I.place I.g I.gShift I.shift I.shift_quasiIso
    I.gFactors I.g_filtration I.gPos I.μPos I.posCube I.socle I.hsocle I.pos_small I.source
    I.gNeg I.μNeg
    (ModuleShiftRetract.of_vacuumHom_quasiIso I.isotopyMap I.isotopy_closed I.isotopy_deg
      I.isotopy_quasiIso)
    I.gThr I.μThr I.g' I.shift' I.shift'_quasiIso I.incl I.incl_closed I.incl_deg I.negCube
    I.neg_small I.tgt I.through

/-- **Twist-parameterized family of geometric crossing stacks** (Section X:11.6, X 7501–7586):
supplies `TwistStackStepInputs` along a constant-correction arithmetic progression
`b₁(k) = b₀ + step * k` (`step > 0`, e.g. `step = 2 * m₁`) for `|k| ≥ K₀`, directly feeding
`TwistCrossingFamily` and the `crossing` field of `GeometricSupportInputs`. -/
structure TwistStackFamilyInputs (G : PageTestGeometry R pt) {P : DGCat k} {ι γ : Type}
    (L : ι → P.Obj) (Q : P.QuantumSemiorthogonal L) (stack : γ → ι → P.Obj)
    (l target : G.Label) (a : l.Relift) where
  /-- Total intersection half-count `m = m₁ + m₂ > 0`. -/
  m : ℕ
  /-- Multiplicity of family 1. -/
  m₁ : ℕ
  /-- Multiplicity of family 2. -/
  m₂ : ℕ
  /-- Constant-correction progression step (e.g. `2 * m₁` for a full Dehn twist). -/
  step : ℕ
  hm : 0 < m
  hstep : 0 < step
  /-- Base twist offset `b₀` of the progression. -/
  b₀ : ℤ
  /-- Source tangle twist offset `b`. -/
  b : ℤ
  /-- Monodromy shift `c`. -/
  c : ℤ
  /-- Progression threshold `K₀` above which slopes separate and spanning switches exist. -/
  K₀ : ℕ
  /-- Geometric crossing-stack inputs for each `k : ℤ` with `|k| ≥ K₀`. -/
  steps : ∀ k : ℤ, (K₀ : ℤ) ≤ |k| →
    TwistStackStepInputs G L Q stack l target a
      |(m : ℤ) * (b₀ + (step : ℤ) * k) - (m₁ : ℤ) * b|
      |(m : ℤ) * (b₀ + (step : ℤ) * k) - (m₁ : ℤ) * b + (m₂ : ℤ) * c|

/-- **Feed `TwistCrossingFamily` (and `GeometricSupportInputs.crossing`)** from
`TwistStackFamilyInputs`. -/
def TwistStackFamilyInputs.toTwistCrossingFamily {G : PageTestGeometry R pt} {P : DGCat k}
    {ι γ : Type} {L : ι → P.Obj} {Q : P.QuantumSemiorthogonal L} {stack : γ → ι → P.Obj}
    {l target : G.Label} {a : l.Relift}
    (F : TwistStackFamilyInputs G L Q stack l target a) :
    TwistCrossingFamily G L stack l target a :=
  TwistCrossingFamily.ofArithmeticProgression F.m F.m₁ F.m₂ F.step F.hm F.hstep F.b₀ F.b F.c F.K₀
    fun k hk => (F.steps k hk).toGeometricCrossingData

end TwistFamilyAssembly

end PageCalculation

end ExoticS4
