module

public import ExoticS4.Paper.Characters.Companion
public import ExoticS4.Paper.Characters.DoubleTwist
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Irreducibility, the longitude, sign recovery and density (Section 3 of the paper)

Elementary steps of Sections 3.2 and 3.3 of "Exotic four-spheres detected by Khovanov homology"
which are used in the proof of Proposition 3.2 and around it.

* `trace_commutator_eq_two_of_reducible`: a reducible pair in `SL₂` has commutator trace 2. Hence
  a pair with commutator trace `≠ 2` is irreducible ("the commutator trace is generically
  different from 2 […] Each image is irreducible", lines 1190–1192; "Since `s ≠ 2` at the pin,
  the generic filled-knot pair is irreducible", lines 1281–1282).
* `trace_eq_zero_of_normalizes_torus`: "an element of the normalizer outside the torus has trace
  zero" (line 1193).
* `isIntegral_tr_of_pow_eq_one`: an element of finite order has trace algebraic over the prime
  field (lines 1198–1199).
* `DoubleTwist.relator_symm`, `DoubleTwist.longitude_commute`: for a matrix solution of the
  relator `wⁿ u w⁻ⁿ = v` of `D(n)` the swapped relator `w̃ⁿ v w̃⁻ⁿ = u` holds as well, where
  `w̃ = w(v, u)`, so that `w̃ⁿ wⁿ` commutes with the meridian `u`. This is an explicit
  peripheral element commuting with the meridian ("the longitude trace is polynomial in the
  meridian and product traces", lines 1100–1101, where no formula is displayed).
* `tr_mul_eq_div`: equation (3.8) solved for the product trace (lines 1277–1278, 1295–1298).
* `two_mul_trace_commutator_longitude`: the external trace of a knot bar is a polynomial in
  `h` and squared traces of the free pair (lines 1288–1291).
* `exists_polynomial_of_sq`: a rational function whose square is a polynomial is a polynomial
  ("it is regular since its square is regular. Here we use normality of the parameter curve",
  lines 1297–1298), for the affine line.
* `eq_zero_of_vanish_on_curves`: the density argument of "Varying the prime" (lines 1108–1111):
  a polynomial in `(c, h)` vanishing on infinitely many irreducible curves, on none of which `h`
  vanishes identically and which pass through points `(c_n, 0)` with distinct `c_n`, is zero.
-/

@[expose] public section

open Matrix Polynomial
open scoped Polynomial.Bivariate

namespace ExoticS4.Characters

open SL2

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

variable {K : Type*} [Field K]

local notation:1024 "↑ₘ" g:1024 => ((g : SL₂ K) : Matrix (Fin 2) (Fin 2) K)

/-! ### Irreducibility -/

/-- An eigenvalue `z` of `g ∈ SL₂(K)` satisfies `z² - (tr g) z + 1 = 0`. -/
theorem eigenvalue_sq (g : SL₂ K) {z : K} {v : Fin 2 → K} (hv : v ≠ 0) (hz : ↑ₘg *ᵥ v = z • v) :
    z ^ 2 - tr g * z + 1 = 0 := by
  have h := congrArg (· *ᵥ v) (coe_mul_self g)
  simp only [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul, Matrix.sub_mulVec,
    Matrix.smul_mulVec, one_mulVec] at h
  have h' : (z ^ 2 - tr g * z + 1) • v = 0 := by
    have : z • z • v = tr g • z • v - v := h
    rw [add_smul, sub_smul, one_smul, mul_smul, pow_two, mul_smul, this]
    abel
  exact (smul_eq_zero.mp h').resolve_right hv

/-- An eigenvector of `g ∈ SL₂(K)` is an eigenvector of `g⁻¹` with the inverse eigenvalue. -/
theorem inv_mulVec_eigenvector (g : SL₂ K) {z : K} {v : Fin 2 → K} (hv : v ≠ 0)
    (hz : ↑ₘg *ᵥ v = z • v) : ↑ₘg⁻¹ *ᵥ v = z⁻¹ • v := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    have := eigenvalue_sq g hv hz
    simp at this
  have h1 : ↑ₘg⁻¹ *ᵥ (↑ₘg *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel]; simp
  rw [hz, Matrix.mulVec_smul] at h1
  have h2 := congrArg (z⁻¹ • ·) h1
  simpa [smul_smul, inv_mul_cancel₀ hz0] using h2

/-- A reducible pair in `SL₂` has commutator trace 2. -/
theorem trace_commutator_eq_two_of_reducible {g h : SL₂ K} (hred : IsReduciblePair ↑ₘg ↑ₘh) :
    tr (g * h * g⁻¹ * h⁻¹) = 2 := by
  obtain ⟨v, hv, ⟨a, ha⟩, c, hc⟩ := hred
  have hgi := inv_mulVec_eigenvector g hv ha
  have hhi := inv_mulVec_eigenvector h hv hc
  have ha0 : a ≠ 0 := by
    rintro rfl; have := eigenvalue_sq g hv ha; simp at this
  have hc0 : c ≠ 0 := by
    rintro rfl; have := eigenvalue_sq h hv hc; simp at this
  have hfix : ↑ₘ(g * h * g⁻¹ * h⁻¹) *ᵥ v = (1 : K) • v := by
    simp only [SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hhi, hgi, hc, ha,
      Matrix.mulVec_smul, smul_smul]
    congr 1
    field_simp
  have := eigenvalue_sq _ hv hfix
  linear_combination -this

/-- A pair in `SL₂` with commutator trace different from 2 is irreducible (paper lines
1190–1192, 1281–1282). -/
theorem not_isReduciblePair_of_trace_commutator {g h : SL₂ K}
    (hne : tr (g * h * g⁻¹ * h⁻¹) ≠ 2) : ¬ IsReduciblePair ↑ₘg ↑ₘh :=
  fun hred => hne (trace_commutator_eq_two_of_reducible hred)

/-- "An element of the normalizer outside the torus has trace zero" (paper line 1193): if `N`
conjugates the regular diagonal matrix `diag(z, z⁻¹)`, `z² ≠ 1`, to its inverse, then
`tr N = 0`. -/
theorem trace_eq_zero_of_normalizes_torus {z : K} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
    {N : Matrix (Fin 2) (Fin 2) K} (h : N * !![z, 0; 0, z⁻¹] = !![z⁻¹, 0; 0, z] * N) :
    N.trace = 0 := by
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
  have hd : z - z⁻¹ ≠ 0 := by
    intro h0
    apply hz1
    field_simp at h0
    linear_combination h0
  have e0 : N 0 0 = 0 := by
    have : N 0 0 * (z - z⁻¹) = 0 := by linear_combination h00
    simpa [hd] using this
  have e1 : N 1 1 = 0 := by
    have : N 1 1 * (z - z⁻¹) = 0 := by linear_combination -h11
    simpa [hd] using this
  rw [trace_fin_two, e0, e1, add_zero]

/-- "In each case there is a trace transcendental over the prime field, excluding finite image"
(paper lines 1198–1199): an element of finite order in `SL₂(K)` has trace integral over `ℤ`,
hence algebraic over the prime field. -/
theorem isIntegral_tr_of_pow_eq_one [IsAlgClosed K] {g : SL₂ K} {n : ℕ} (hn : 0 < n)
    (hg : g ^ n = 1) : IsIntegral ℤ (tr g) := by
  obtain ⟨z, v, hv, hz⟩ := exists_eigenvector ↑ₘg
  have hpow : ∀ m : ℕ, ↑ₘ(g ^ m) *ᵥ v = z ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul, ih,
        smul_smul, pow_succ, mul_comm]
  have hzn : z ^ n = 1 := by
    have h := hpow n
    rw [hg, SpecialLinearGroup.coe_one, one_mulVec] at h
    have h' : (z ^ n - 1) • v = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    have := (smul_eq_zero.mp h').resolve_right hv
    linear_combination this
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hzn
    exact zero_ne_one hzn
  have hzi : IsIntegral ℤ z := by
    refine ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn.ne', ?_⟩
    simp [hzn]
  have htr : tr g = z + z ^ (n - 1) := by
    have h := eigenvalue_sq g hv hz
    have hinv : z ^ (n - 1) = z⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, Nat.sub_add_cancel hn, hzn]
    rw [hinv]
    field_simp
    linear_combination -h
  rw [htr]
  exact hzi.add (hzi.pow _)

/-! ### The longitude of the double-twist knot -/

namespace DoubleTwist

variable {u v : SL₂ K} {c : K}

/-- The relator of `D(n)` is symmetric in the two meridians on matrix solutions: if
`w(u,v)ⁿ u w(u,v)⁻ⁿ = v` then `w(v,u)ⁿ v w(v,u)⁻ⁿ = u`. Indeed (3.3) is symmetric. -/
theorem relator_symm (hu : tr u = c) (hv : tr v = c) (n : ℤ)
    (hrel : w u v ^ n * u * (w u v ^ n)⁻¹ = v) : w v u ^ n * v * (w v u ^ n)⁻¹ = u := by
  by_cases huv : u = v
  · subst huv
    exact hrel
  · have ht : tr (v * u⁻¹) = tr (u * v⁻¹) := by rw [tr_mul_inv, tr_mul_inv, tr_mul_comm]; ring
    have hs : tr (w v u) = tr (w u v) := by rw [tr_w hv hu, tr_w hu hv, ht]
    rw [relator_iff hv hu (Ne.symm huv), hs, ht]
    exact (relator_iff hu hv huv n).mp hrel

/-- On a matrix solution of the relator of `D(n)`, the element `w(v,u)ⁿ w(u,v)ⁿ` commutes with
the meridian `u`: it is a peripheral element. -/
theorem longitude_commute (hu : tr u = c) (hv : tr v = c) (n : ℤ)
    (hrel : w u v ^ n * u * (w u v ^ n)⁻¹ = v) : Commute (w v u ^ n * w u v ^ n) u := by
  have h2 := relator_symm hu hv n hrel
  have e1 : w u v ^ n * u = v * w u v ^ n := mul_inv_eq_iff_eq_mul.mp hrel
  have e2 : w v u ^ n * v = u * w v u ^ n := mul_inv_eq_iff_eq_mul.mp h2
  change w v u ^ n * w u v ^ n * u = u * (w v u ^ n * w u v ^ n)
  rw [mul_assoc, e1, ← mul_assoc, e2, mul_assoc]

end DoubleTwist

/-! ### Recovering signs -/

/-- Equation (3.8) solved for the product trace (paper lines 1277–1278): the trace of `gh` is a
rational function of the squared traces of `g, h, gh, gh⁻¹` and of `tr g · tr h`. -/
theorem tr_mul_eq_div (g h : SL₂ K) (h0 : 2 * tr g * tr h ≠ 0) :
    tr (g * h) = (tr g ^ 2 * tr h ^ 2 + tr (g * h) ^ 2 - tr (g * h⁻¹) ^ 2) / (2 * tr g * tr h) := by
  rw [eq_div_iff h0, ← sq_trace_identity]; ring

/-- The external trace of a knot bar in terms of squared traces (paper lines 1288–1291): "This
recovers `c x y` there as a polynomial in the free-pair squared traces. The external trace
`2 + h (x² + y² + c² - c x y - 4)` is therefore regular and determined". -/
theorem two_mul_trace_commutator_longitude (a b lam : SL₂ K) (α β : K)
    (hlam : ↑ₘlam = α • 1 + β • (↑ₘa * ↑ₘb)) :
    2 * tr (a * lam * a⁻¹ * lam⁻¹) =
      4 + β ^ 2 * (2 * tr a ^ 2 + 2 * tr b ^ 2 + tr (a * b) ^ 2 + tr (a * b⁻¹) ^ 2
        - tr a ^ 2 * tr b ^ 2 - 8) := by
  rw [trace_commutator_longitude a b lam α β hlam]
  have h := sq_trace_identity a b
  linear_combination (-β ^ 2) * h

/-- A rational function whose square is a polynomial is a polynomial (paper lines 1297–1298:
"it is regular since its square is regular. Here we use normality of the parameter curve"), in
the case of the affine line. -/
theorem exists_polynomial_of_sq {f : RatFunc K} {p : K[X]}
    (h : f ^ 2 = algebraMap K[X] (RatFunc K) p) :
    ∃ g : K[X], f = algebraMap K[X] (RatFunc K) g := by
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := K[X])
    (K := RatFunc K) (x := f) (n := 2) (by norm_num) (h ▸ isIntegral_algebraMap)
  exact ⟨g, hg.symm⟩

/-! ### The density argument -/

/-- **Varying the prime** (paper lines 1108–1111): "If a nonzero polynomial in `(c, h)` vanished
identically on infinitely many of the curves, divide out its largest power of `h` and evaluate
at these points. The resulting nonzero polynomial in `c` would have infinitely many roots."

Here `Z n` are subsets of the `(c, h)`-plane which are irreducible in the sense that a product of
polynomials vanishing on `Z n` has a factor vanishing on `Z n`; `h` does not vanish identically
on `Z n`; and `Z n` contains a point `(c n, 0)`, the `c n` being distinct. Then a polynomial
vanishing on `Z n` for infinitely many `n` is zero. The inner variable of `K[X][Y]` is `c` and the
outer one is `h`. -/
theorem eq_zero_of_vanish_on_curves (Z : ℕ → Set (K × K))
    (hprime : ∀ n (A B : K[X][Y]), (∀ z ∈ Z n, (A * B).evalEval z.1 z.2 = 0) →
      (∀ z ∈ Z n, A.evalEval z.1 z.2 = 0) ∨ (∀ z ∈ Z n, B.evalEval z.1 z.2 = 0))
    (hh : ∀ n, ∃ z ∈ Z n, z.2 ≠ 0) (c : ℕ → K) (hc : Function.Injective c)
    (hpt : ∀ n, (c n, 0) ∈ Z n) (P : K[X][Y]) (S : Set ℕ) (hS : S.Infinite)
    (hP : ∀ n ∈ S, ∀ z ∈ Z n, P.evalEval z.1 z.2 = 0) : P = 0 := by
  by_contra hP0
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  rw [C_0, sub_zero] at hq hnd
  set m := rootMultiplicity 0 P
  have hq0 : q.coeff 0 ≠ 0 := fun h0 => hnd (X_dvd_iff.mpr h0)
  -- `Y ^ m` does not vanish on any `Z n`
  have hY : ∀ n, ∀ j : ℕ, ¬ ∀ z ∈ Z n, ((X : K[X][Y]) ^ j).evalEval z.1 z.2 = 0 := by
    intro n j
    induction j with
    | zero =>
      obtain ⟨z, hz, -⟩ := hh n
      exact fun h => one_ne_zero (α := K) (by simpa using h z hz)
    | succ j ih =>
      intro h
      rw [pow_succ] at h
      rcases hprime n _ _ h with h1 | h1
      · exact ih h1
      · obtain ⟨z, hz, hz2⟩ := hh n
        exact hz2 (by simpa using h1 z hz)
  -- hence `q` vanishes on `Z n` for `n ∈ S`, in particular at `(c n, 0)`
  have hroot : ∀ n ∈ S, (q.coeff 0).IsRoot (c n) := by
    intro n hn
    have h := hP n hn
    rw [hq] at h
    have hqv := (hprime n _ _ h).resolve_left (hY n m)
    have := hqv _ (hpt n)
    simpa [evalEval, coeff_zero_eq_eval_zero] using this
  refine hq0 (eq_zero_of_infinite_isRoot _ ?_)
  refine Set.Infinite.mono ?_ (hS.image hc.injOn)
  rintro _ ⟨n, hn, rfl⟩
  exact hroot n hn

end ExoticS4.Characters
