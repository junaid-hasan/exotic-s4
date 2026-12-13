module

public import ExoticS4.Lib.Algebra.PeripheralTrace
public import ExoticS4.Paper.Characters.FiniteProjectiveImage
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-! # The two side faces of a preassigned bar-03 vertex

For X 1559–1594 a fixed difference in a neighboring triangle may be regular
nonsplit at the chosen finite point. A nonsingular binary quadratic still
allows both remaining traces to be prescribed over the same odd finite field.
-/

@[expose] public section

open Matrix Polynomial

namespace ExoticS4.Characters.Marking

variable {K : Type*} [Field K] [Fintype K]

private theorem exists_trace_coordinates (hodd : Fintype.card K % 2 = 1)
    {d : K} (hd : d ^ 2 ≠ 4) (t s : K) :
    ∃ x y : K, x ^ 2 - t * x + ((4 - d ^ 2) * y ^ 2 + (2 * s - d * t) * y) + 1 = 0 :=
  let f : K[X] := C 1 * X ^ 2 + C (-t) * X + C 1
  let g : K[X] := C (4 - d ^ 2) * X ^ 2 + C (2 * s - d * t) * X + C 0
  let ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic (f := f) (g := g)
    (degree_quadratic one_ne_zero) (degree_quadratic (sub_ne_zero.mpr hd.symm)) hodd
  ⟨x, y, by simpa [f, g, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h⟩

local notation "SL₂" => SpecialLinearGroup (Fin 2) K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

private def companionMatrix (d : K) : SL₂ := ⟨!![0, -1; 1, d], by simp [det_fin_two]⟩

private theorem exists_companion_trace_pair (hodd : Fintype.card K % 2 = 1)
    {d : K} (hd : d ^ 2 ≠ 4) (t s : K) :
    ∃ N : SL₂, SL2.tr N = t ∧ SL2.tr (companionMatrix d * N) = s :=
  let ⟨x, y, hxy⟩ := exists_trace_coordinates hodd hd t s
  let a := x - d * y
  let c := 2 * y
  let M : Mat := !![a, s + c - d * (t - a); c, t - a]
  have detM : M.det = 1 := by
    simpa [M, det_fin_two] using
      (show a * (t - a) - (s + c - d * (t - a)) * c = 1 from by
        dsimp only [a, c]; linear_combination -hxy)
  ⟨⟨M, detM⟩, by simp [SL2.tr, M, trace_fin_two],
    by change ((!![0, -1; 1, d] : Mat) * M).trace = s; simp [M, trace_fin_two]⟩

/-- Over an odd finite field, any regular determinant-one fixed edge permits arbitrary
traces on the two free edges, including at nonsplit specializations (X 1567–1575). -/
theorem exists_regular_trace_pair (hodd : Fintype.card K % 2 = 1)
    (D : SL₂) (hreg : SL2.tr D ^ 2 ≠ 4) (t s : K) :
    ∃ M : SL₂, SL2.tr M = t ∧ SL2.tr (D * M) = s :=
  let d := SL2.tr D
  let J := companionMatrix d
  have hJ : D.val.trace = J.val.trace := by simp [J, companionMatrix, trace_fin_two, d]
  let ⟨P, hP⟩ := PeripheralTrace.exists_meridian_intertwiner D J hJ hreg
  let ⟨N, ht, hs⟩ := exists_companion_trace_pair hodd hreg t s
  let M : SL₂ := ⟨(P : Mat) * N.val * (P⁻¹ : Matˣ).val, (det_units_conj P _).trans N.det_coe⟩
  have he : D.val * M.val = P.val * (J.val * N.val) * (P⁻¹ : Matˣ).val := by
    change D.val * (P.val * N.val * _) = _
    rw [← mul_assoc, ← mul_assoc, hP, mul_assoc P.val J.val N.val]
  ⟨M, (trace_units_conj P N.val).trans ht,
    (congrArg Matrix.trace he).trans ((trace_units_conj P _).trans hs)⟩

/-- For prescribed vertex matrices `U,V`, the actual differences to one common
third vertex have independently specifiable traces (X 1567–1577). -/
theorem exists_third_vertex_traces (hodd : Fintype.card K % 2 = 1)
    (U V : SL₂) (hreg : SL2.tr (V * U⁻¹) ^ 2 ≠ 4) (t s : K) :
    ∃ W : SL₂, SL2.tr (U * W⁻¹) = t ∧ SL2.tr (V * W⁻¹) = s :=
  let ⟨M, ht, hs⟩ := exists_regular_trace_pair hodd (V * U⁻¹) hreg t s
  ⟨M⁻¹ * U, by simpa [mul_assoc] using ht, by simpa [mul_assoc] using hs⟩

/-- The two side triangles of `(1, μ, a)` have independent apex variables.
Their fixed differences have the traces of `a` and `b` when `μ = a b`.
All four other signed traces can be prescribed at the same finite point
(X 1567–1577) once the two fixed matrices are regular. -/
theorem bar03_side_traces (hodd : Fintype.card K % 2 = 1)
    (a b : SL₂) (ha : SL2.tr a ^ 2 ≠ 4) (hb : SL2.tr b ^ 2 ≠ 4)
    (s₀ t₀ s₁ t₁ : K) :
    ∃ L R : SL₂,
      (SL2.tr L⁻¹ = s₀ ∧ SL2.tr (a * L⁻¹) = t₀) ∧
      (SL2.tr (a * R⁻¹) = s₁ ∧ SL2.tr ((a * b) * R⁻¹) = t₁) :=
  let ⟨L, hL⟩ := exists_third_vertex_traces hodd 1 a (by simpa using ha) s₀ t₀
  let ⟨R, hR⟩ := exists_third_vertex_traces hodd a (a * b) (by simpa using hb) s₁ t₁
  ⟨L, R, by simpa using hL, hR⟩

omit [Fintype K] in
private theorem discriminant_square_class (h₂ : (2 : K) ≠ 0) {r : K} (hr : r ≠ 0) (h₁ : r ≠ 1) :
    ∃ t : K, t ^ 2 ≠ 4 ∧ (IsSquare (t ^ 2 - 4) ↔ IsSquare r) :=
  let u : K := 4 / (1 - r)
  have hd := sub_ne_zero.mpr h₁.symm
  have h₄ : (4 : K) ≠ 0 := (by norm_num : (2 : K) * 2 = 4) ▸ mul_ne_zero h₂ h₂
  have hu : u ≠ 0 := div_ne_zero h₄ hd
  let t := 2 * (1 + r) / (1 - r)
  have he : t ^ 2 - 4 = r * u ^ 2 := by dsimp [t, u]; field_simp; ring
  ⟨t, sub_ne_zero.mp (he.trans_ne (mul_ne_zero hr (pow_ne_zero _ hu))), he ▸
    ⟨fun ⟨y, hy⟩ ↦ ⟨y / u, by field_simp [hu]; linear_combination hy⟩,
     fun h ↦ h.mul ((isSquare_iff_exists_sq _).2 ⟨u, rfl⟩)⟩⟩

/-- Both regular splitting types in X 1559–1578 occur as discriminants
of determinant-one traces over the original finite test field. -/
theorem exists_split_nonsplit_traces (hchar : ringChar K ≠ 2) (hq : 3 < Fintype.card K) :
    ∃ s n : K, (s ^ 2 ≠ 4 ∧ IsSquare (s ^ 2 - 4)) ∧
      (n ^ 2 ≠ 4 ∧ ¬ IsSquare (n ^ 2 - 4)) :=
  open Classical in
  have hcard : ({0, 1, -1} : Finset K).card < Finset.univ.card :=
    Finset.card_le_three.trans_lt hq
  let ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hu' : u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 := by simpa using hu
  let ⟨s, hs, es⟩ := discriminant_square_class (Ring.two_ne_zero hchar)
    (pow_ne_zero 2 hu'.1) (sq_ne_one_iff.mpr hu'.2)
  let ⟨r, hr⟩ := FiniteField.exists_nonsquare hchar
  let ⟨n, hn, en⟩ := discriminant_square_class (Ring.two_ne_zero hchar)
    (r := r) (fun e ↦ hr (e.symm ▸ IsSquare.zero)) (fun e ↦ hr (e.symm ▸ IsSquare.one))
  ⟨s, n, ⟨hs, es.mpr (IsSquare.sq _)⟩, ⟨hn, fun hh ↦ hr (en.mp hh)⟩⟩

private theorem exists_square_eval (P : K[X]) (hn : P ≠ 0)
    (hd : P.natDegree * 2 < Fintype.card K) : ∃ t : K, P.eval (t ^ 2) ≠ 0 :=
  let ⟨t, ht⟩ := (expand K 2 P).exists_eval_ne_zero_of_natDegree_lt_card
    ((expand_ne_zero (by decide : 0 < 2)).mpr hn)
    (by simpa only [Cardinal.mk_fintype, natDegree_expand, Nat.cast_lt] using hd)
  ⟨t, (expand_eval 2 P t) ▸ ht⟩

/-- The fixed edge trace has already been substituted in the face polynomial.
A degree bound suffices for a genuine word-matrix target over the test field,
even when the fixed edge is nonsplit (X 1579–1590). The inner variable of `P`
is the square of the trace from `U`, the outer variable that from `V`. -/
theorem exists_third_vertex_open (hodd : Fintype.card K % 2 = 1)
    (U V : SL₂) (hreg : SL2.tr (V * U⁻¹) ^ 2 ≠ 4) (P : Polynomial K[X]) (hP : P ≠ 0)
    (hinner : P.leadingCoeff.natDegree * 2 < Fintype.card K)
    (houter : P.natDegree * 2 < Fintype.card K) :
    ∃ W : SL₂, (P.map (evalRingHom (SL2.tr (U * W⁻¹) ^ 2))).eval (SL2.tr (V * W⁻¹) ^ 2) ≠ 0 :=
  let ⟨t, ht⟩ := exists_square_eval P.leadingCoeff (leadingCoeff_ne_zero.mpr hP) hinner
  let Q := P.map (evalRingHom (t ^ 2))
  have hn : Q ≠ 0 := fun hz ↦ ht <| by
    simpa [Q, coeff_map] using congrArg (fun f : K[X] ↦ f.coeff P.natDegree) hz
  let ⟨s, hs⟩ := exists_square_eval Q hn
    ((Nat.mul_le_mul_right 2 (natDegree_map_le (p := P))).trans_lt houter)
  let ⟨W, hW₀, hW₁⟩ := exists_third_vertex_traces hodd U V hreg t s
  ⟨W, by simpa only [hW₀, hW₁] using hs⟩

omit [Fintype K] in
/-- Two determinant-one lifts of the same projective value differ by a sign
(X 1562, 1571). -/
theorem eq_or_eq_neg_of_projective_eq {A B : SL₂}
    (h : projectiveQuotient K A = projectiveQuotient K B) : A = B ∨ A = -B :=
  let ⟨z, hz, he⟩ := (QuotientGroup.mk'_eq_mk' (Subgroup.center SL₂)).mp h
  (SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hz).elim
    (fun e ↦ Or.inl (by simpa [e] using he))
    (fun e ↦
      have hneg : -A = B := by simpa [e, mul_neg_one] using he
      Or.inr (by simp [← hneg]))

omit [Fintype K] in
private theorem sq_trace_eq_of_projective_eq {A B : SL₂}
    (h : projectiveQuotient K A = projectiveQuotient K B) : SL2.tr A ^ 2 = SL2.tr B ^ 2 :=
  (eq_or_eq_neg_of_projective_eq h).elim
    (fun e ↦ by rw [e])
    (fun e ↦ by simp [e, SL2.tr, SpecialLinearGroup.coe_neg])

open scoped MatrixGroups in
/-- One word realizes all third-vertex tests for a neighbor with a fixed regular
edge. The joint projective surjection of X 1537–1558 suffices over the original
finite field, and both squared traces survive the same sign at each test point
(X 1591–1594). Apply this once to each of the two independent neighboring vertices. -/
theorem exists_word_fixed_edge_tests {Γ ι : Type*} [Group Γ]
    (hodd : Fintype.card K % 2 = 1) (ρ : ι → Γ →* SL₂)
    (hsurj : Function.Surjective fun w i ↦ projectiveQuotient K (ρ i w))
    (u v : Γ) (hreg : ∀ i, SL2.tr (ρ i (v * u⁻¹)) ^ 2 ≠ 4) (s t : ι → K) :
    ∃ w : Γ, ∀ i, SL2.tr (ρ i (u * w⁻¹)) ^ 2 = s i ^ 2 ∧
      SL2.tr (ρ i (v * w⁻¹)) ^ 2 = t i ^ 2 :=
  have localTest (i : ι) := exists_third_vertex_traces hodd (ρ i u) (ρ i v)
    (by simpa only [map_mul, map_inv] using hreg i) (s i) (t i)
  let W (i : ι) := (localTest i).choose
  let ⟨w, hw⟩ := hsurj (fun i ↦ projectiveQuotient K (W i))
  have edge (a : Γ) (i : ι) :
      SL2.tr (ρ i (a * w⁻¹)) ^ 2 = SL2.tr (ρ i a * (W i)⁻¹) ^ 2 :=
    sq_trace_eq_of_projective_eq (by simp only [map_mul, map_inv, congrFun hw i])
  ⟨w, fun i ↦ ⟨(edge u i).trans (congrArg (· ^ 2) (localTest i).choose_spec.1),
    (edge v i).trans (congrArg (· ^ 2) (localTest i).choose_spec.2)⟩⟩

end ExoticS4.Characters.Marking
