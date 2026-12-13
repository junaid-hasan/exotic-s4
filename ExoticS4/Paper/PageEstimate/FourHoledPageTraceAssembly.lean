import ExoticS4.Paper.PageEstimate.FourHoledSkeinFarey
import ExoticS4.Paper.PageEstimate.PantsQuiver
import ExoticS4.Paper.PageEstimate.FirstPage
import ExoticS4.Paper.PageEstimate.UnitClassCube
import ExoticS4.Paper.PageEstimate.ResidueEdgeCohomology

/-!
# Four-holed sphere page-trace assembly (Paper X, Sections 7 & 11)

Unified assembly of the four-holed sphere skein Farey calculus, Frobenius/pants quiver algebra,
mapping-torus trace support, first-page splitting, 16-state unlink unit-class cube, and
cohomology residue-edge `Tor₁` obstruction.

1. **All-`n` Farey-pass positivity & slot-class recursion (`Section 1`)**:
   identifies `pass D n = γ_{(n,1)}` with `triple D false (List.replicate n false)` for every `n`,
   proves by induction on `n` that `pass D n`, `cheb (pass D n) m`,
   `x₁ D * pass D n`, `pass D n * x₁ D`, `x₁ D ^ 2 * pass D n`, `pass D n * x₁ D ^ 2`,
   `pass D n * pass D (n + 1)`, `pass D n * pass D (n + 2)`, and `cheb (x₁ D) 2 * pass D (n + 2)`
   all lie in `Skein.cone D`, and derives the explicit slot-class shift formulas for
   `x₁ D ^ 2 * pass D (n + 2)`, `pass D (n + 2) * x₁ D ^ 2`, and
   `cheb (x₁ D) 2 * pass D (n + 2)`.
2. **Mapping-torus trace support & node vanishing (`Section 2`)**:
   unifies `TraceHeart` across both pillowcase monodromies (half-twist `σ` about `c_B` and
   full-twist `τ` about `c_C`), proves uniqueness of the supporting curve and node-weight
   divisibility (`4 ∣ w` on `c_C` for `σ`, killing weights `w ∈ {1, 2, 3}`, and `2 ∣ w` on `c_B`
   for `τ`, killing weight `w = 1`), and bridges `TraceClasses.act_sq_eq_zero`,
   `FirstPage.cocycles_zero_eq_sup`, `LengthComplex.lengthZero_eq_cocycles_iff`,
   `localizedModule_atPrime_subsingleton`, and `DGCat.residueTorOneAt_of_slot_class`:
   when positive-length cocycles vanish, the entire `H⁰_δ` vanishes at every prime not containing
   `t = c_B²`, and `Tor₁` vanishes along the entire `δ = -1` line `(n - 1, -n)`.
3. **Frobenius / PantsQuiver / FirstPage / UnitClassCube structural synthesis (`Section 3`)**:
   packages the exact four-way contrast between (i) slope-separation of degree-`(0, 1)` pants
   arrows (including multi-step positive-weight paths), (ii) nontrivial single-slope pants arrows
   and harmonic-label ranks `dim Harm_n = n + 1` in `char ≠ 2`, (iii) strict persistence of
   positive-length cocycles on `jetPage` whenever a `δ = 1` jet exists, and (iv) exact cohomology
   survival of the 16-state unlink unit class in `unitCube` alongside the `c_B ⊗ c_C` pants
   cocycle characterization.
-/

open DirectSum

namespace ExoticS4.PageTrace.Assembly

/-! ## Section 1: All-`n` Farey-pass positivity & slot-class recursion in `Skein D` -/

section FareyPasses

variable {R : Type} [CommRing R] (D : SkeinData R)

/-- Scaling an element of `Skein.cone D` by any Laurent power `a^k` stays in `Skein.cone D`. -/
theorem zpow_smul_mem_cone {k : ℤ} {x : Skein D} (hx : x ∈ Skein.cone D) :
    ((D.a ^ k : Rˣ) : R) • x ∈ Skein.cone D := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨m, B, hB, rfl⟩ := hy
    rw [← mul_smul, ← Units.val_mul, ← zpow_add]
    exact AddSubmonoid.subset_closure ⟨k + m, B, hB, rfl⟩
  | zero =>
    rw [smul_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [smul_add]
    exact add_mem hy hz

/-- Scaling an element of `Skein.cone D` by `a` stays in `Skein.cone D`. -/
theorem a_smul_mem_cone {x : Skein D} (hx : x ∈ Skein.cone D) :
    (D.a : R) • x ∈ Skein.cone D := by
  simpa using zpow_smul_mem_cone D (k := 1) hx

/-- Scaling an element of `Skein.cone D` by `b = a⁻¹` stays in `Skein.cone D`. -/
theorem b_smul_mem_cone {x : Skein D} (hx : x ∈ Skein.cone D) :
    D.b • x ∈ Skein.cone D := by
  simpa [SkeinData.b] using zpow_smul_mem_cone D (k := -1) hx

/-- The `n`-th repeated left-step Farey triple `triple D false (List.replicate n false)`
carries the node `x₁ = c_B`, the pass `pass D n = γ_{(n, 1)}`, and the next pass
`pass D (n + 1) = γ_{(n + 1, 1)}`, together with their slopes and peripheral terms. -/
theorem triple_replicate_false (n : ℕ) :
    (Skein.triple D false (List.replicate n false)).su = (1, 0) ∧
    (Skein.triple D false (List.replicate n false)).sv = ((n : ℤ), 1) ∧
    (Skein.triple D false (List.replicate n false)).cu = Skein.x₁ D ∧
    (Skein.triple D false (List.replicate n false)).cv = Skein.pass D n ∧
    (Skein.triple D false (List.replicate n false)).cw = Skein.pass D (n + 1) ∧
    (Skein.triple D false (List.replicate n false)).pu = D.P₁ ∧
    (Skein.triple D false (List.replicate n false)).pv = Skein.passPeriph D n ∧
    (Skein.triple D false (List.replicate n false)).pw = Skein.passPeriph D (n + 1) := by
  induction n with
  | zero =>
    simp [Skein.triple, Skein.start, Skein.pass, Skein.passPeriph]
  | succ n ih =>
    obtain ⟨hsu, hsv, hcu, hcv, hcw, hpu, hpv, hpw⟩ := ih
    rw [List.replicate_succ', Skein.triple_snoc]
    dsimp only [Skein.Triple.step]
    refine ⟨hsu, ?_, hcu, hcw, ?_, hpu, hpw, ?_⟩
    · rw [hsu, hsv]; ext <;> simp [add_comm]
    · rw [hcu, hcw, hcv, hpv]; rfl
    · rw [hpv]; rfl

/-- Every pass `pass D n = γ_{(n, 1)}` is an essential nonperipheral simple closed curve. -/
theorem isCurve_pass (n : ℕ) : Skein.IsCurve D (Skein.pass D n) := by
  have hcv := (triple_replicate_false D n).2.2.2.1
  rw [← hcv]
  exact Skein.isCurve_cv false (List.replicate n false)

/-- Every pass peripheral term `passPeriph D n` is one of `P₁, P₂, P₃`. -/
theorem passPeriph_isPeriph (n : ℕ) : Skein.IsPeriph D (Skein.passPeriph D n) := by
  have hpv := (triple_replicate_false D n).2.2.2.2.2.2.1
  rw [← hpv]
  exact (Skein.triple_isPeriph D false (List.replicate n false)).2.1

/-- The pass peripheral terms alternate with period two between `P₂` (even `n`) and `P₃`
(odd `n`). -/
theorem passPeriph_eq_ite (n : ℕ) :
    Skein.passPeriph D n = if Even n then D.P₂ else D.P₃ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Skein.passPeriph]
    | 1 => simp [Skein.passPeriph]
    | n + 2 =>
      rw [Skein.passPeriph, ih n (by omega)]
      have hev : Even (n + 2) ↔ Even n := by
        constructor
        · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      simp [hev]

/-- Every Chebyshev band `S_m(γ_{(n,1)})` on any pass lies in `Skein.cone D`. -/
theorem cheb_pass_mem_cone (n m : ℕ) : Skein.cheb (Skein.pass D n) m ∈ Skein.cone D := by
  simpa using Skein.term_mem_cone (isCurve_pass D n) 0 m 0 0 0 0 (r := 1) (by simp [Skein.cheb])

/-- Every pass `pass D n = γ_{(n, 1)}` lies in `Skein.cone D`. -/
theorem pass_mem_cone (n : ℕ) : Skein.pass D n ∈ Skein.cone D := by
  simpa [Skein.cheb] using cheb_pass_mem_cone D n 1

/-- Left multiplication by the node class `x₁ = c_B` on any pass `pass D n` lies in
`Skein.cone D`. -/
theorem x₁_mul_pass_mem_cone (n : ℕ) : Skein.x₁ D * Skein.pass D n ∈ Skein.cone D := by
  cases n with
  | zero => exact Skein.x₁_mul_x₂_mem_cone D
  | succ n =>
    have htr := triple_replicate_false D n
    rw [← htr.2.2.1, ← htr.2.2.2.2.1]
    exact (Skein.adjacent_mem_cone (D := D) false (List.replicate n false)).1

/-- Right multiplication by the node class `x₁ = c_B` on any pass `pass D n` lies in
`Skein.cone D`. -/
theorem pass_mul_x₁_mem_cone (n : ℕ) : Skein.pass D n * Skein.x₁ D ∈ Skein.cone D := by
  cases n with
  | zero => exact Skein.x₂_mul_x₁_mem_cone D
  | succ n =>
    have htr := triple_replicate_false D n
    rw [← htr.2.2.1, ← htr.2.2.2.2.1]
    exact (Skein.adjacent_mem_cone (D := D) false (List.replicate n false)).2.1

/-- Adjacent passes multiply positively in both orders: `γ_{(n,1)} γ_{(n+1,1)} ∈ cone D`. -/
theorem pass_mul_pass_add_one_mem_cone (n : ℕ) :
    Skein.pass D n * Skein.pass D (n + 1) ∈ Skein.cone D := by
  have htr := triple_replicate_false D n
  rw [← htr.2.2.2.1, ← htr.2.2.2.2.1]
  exact (Skein.adjacent_mem_cone (D := D) false (List.replicate n false)).2.2.2

/-- Adjacent passes multiply positively in the opposite order: `γ_{(n+1,1)} γ_{(n,1)} ∈ cone D`. -/
theorem pass_add_one_mul_pass_mem_cone (n : ℕ) :
    Skein.pass D (n + 1) * Skein.pass D n ∈ Skein.cone D := by
  have htr := triple_replicate_false D n
  rw [← htr.2.2.2.1, ← htr.2.2.2.2.1]
  exact (Skein.adjacent_mem_cone (D := D) false (List.replicate n false)).2.2.1

/-- All-`n` generalization of `Skein.x₂_mul_pass_two`: the product of two passes at distance
two `γ_{(n,1)} γ_{(n+2,1)}` expands into the five cubic-relation layers. -/
theorem pass_mul_pass_add_two (n : ℕ) :
    Skein.pass D n * Skein.pass D (n + 2) =
      ((D.a : R) ^ 2) • (Skein.x₁ D * Skein.x₁ D) +
      (D.b ^ 2) • (Skein.pass D (n + 1) * Skein.pass D (n + 1)) +
      ((D.a : R) * D.P₁) • Skein.x₁ D +
      (D.b * Skein.passPeriph D (n + 1)) • Skein.pass D (n + 1) +
      D.K • (1 : Skein D) :=
  (Skein.pass_fareyRel D n).mul_distTwo_left

/-- Distance-two passes multiply positively: `γ_{(n,1)} γ_{(n+2,1)} ∈ cone D`. -/
theorem pass_mul_pass_add_two_mem_cone (n : ℕ) :
    Skein.pass D n * Skein.pass D (n + 2) ∈ Skein.cone D := by
  rw [pass_mul_pass_add_two]
  exact Skein.distTwo_form_mem_cone (Skein.isCurve_x₁ D) (isCurve_pass D (n + 1))
    (Or.inl rfl) (passPeriph_isPeriph D (n + 1))

/-- Distance-two passes multiply positively in the opposite order:
`γ_{(n+2,1)} γ_{(n,1)} ∈ cone D`. -/
theorem pass_add_two_mul_pass_mem_cone (n : ℕ) :
    Skein.pass D (n + 2) * Skein.pass D n ∈ Skein.cone D := by
  have htr := triple_replicate_false D n
  have hstep : ((Skein.triple D false (List.replicate n false)).step D false).cw =
      Skein.pass D (n + 2) := by
    rw [← Skein.triple_snoc, ← List.replicate_succ']
    exact (triple_replicate_false D (n + 1)).2.2.2.2.1
  rw [← hstep, ← htr.2.2.2.1]
  exact (Skein.distTwo_mem_cone' (D := D) false (List.replicate n false)).1

/-- The node class `x₁ = c_B` multiplied on the weight-two band `S₂(γ_{(n+1,1)})` of any
pass lies in `Skein.cone D`. -/
theorem x₁_mul_cheb_pass_two_mem_cone (n : ℕ) :
    Skein.x₁ D * Skein.cheb (Skein.pass D (n + 1)) 2 ∈ Skein.cone D := by
  have htr := triple_replicate_false D n
  rw [← htr.2.2.1, ← htr.2.2.2.2.1]
  exact Skein.mul_band_two_mem_cone (D := D) false (List.replicate n false)

/-- **Explicit slot-class shift formula (left action)**:
`c_B² γ_{(n+2,1)} = a² γ_{(n+4,1)} + 2 γ_{(n+2,1)} + a⁻² γ_{(n,1)} + (a + a⁻¹) P_n + P_{n+1} c_B`.
Every coefficient is manifestly positive in `ℕ[a, a⁻¹]`. -/
theorem x₁_sq_mul_pass_add_two (n : ℕ) :
    Skein.x₁ D ^ 2 * Skein.pass D (n + 2) =
      ((D.a : R) ^ 2) • Skein.pass D (n + 4) +
      (2 : R) • Skein.pass D (n + 2) +
      (D.b ^ 2) • Skein.pass D n +
      ((D.a : R) * Skein.passPeriph D n) • (1 : Skein D) +
      (D.b * Skein.passPeriph D n) • (1 : Skein D) +
      Skein.passPeriph D (n + 1) • Skein.x₁ D := by
  have hab := D.a_mul_b
  rw [sq, mul_assoc, Skein.x₁_mul_pass D (n + 1)]
  simp only [mul_add, mul_smul_comm, mul_one]
  rw [Skein.x₁_mul_pass D (n + 2), Skein.x₁_mul_pass D n]
  change (D.a : R) • ((D.a : R) • Skein.pass D (n + 4) + D.b • Skein.pass D (n + 2) +
      Skein.passPeriph D n • (1 : Skein D)) +
    D.b • ((D.a : R) • Skein.pass D (n + 2) + D.b • Skein.pass D n +
      Skein.passPeriph D n • (1 : Skein D)) +
    Skein.passPeriph D (n + 1) • Skein.x₁ D = _
  match_scalars <;> grind

/-- **Explicit slot-class shift formula (right action)**:
`γ_{(n+2,1)} c_B² = a⁻² γ_{(n+4,1)} + 2 γ_{(n+2,1)} + a² γ_{(n,1)} + (a⁻¹ + a) P_n + P_{n+1} c_B`.
-/
theorem pass_add_two_mul_x₁_sq (n : ℕ) :
    Skein.pass D (n + 2) * Skein.x₁ D ^ 2 =
      (D.b ^ 2) • Skein.pass D (n + 4) +
      (2 : R) • Skein.pass D (n + 2) +
      ((D.a : R) ^ 2) • Skein.pass D n +
      (D.b * Skein.passPeriph D n) • (1 : Skein D) +
      ((D.a : R) * Skein.passPeriph D n) • (1 : Skein D) +
      Skein.passPeriph D (n + 1) • Skein.x₁ D := by
  have hab := D.a_mul_b
  rw [sq, ← mul_assoc, Skein.pass_mul_x₁ D (n + 1)]
  simp only [add_mul, smul_mul_assoc, one_mul]
  rw [Skein.pass_mul_x₁ D (n + 2), Skein.pass_mul_x₁ D n]
  change D.b • (D.b • Skein.pass D (n + 4) + (D.a : R) • Skein.pass D (n + 2) +
      Skein.passPeriph D n • (1 : Skein D)) +
    (D.a : R) • (D.b • Skein.pass D (n + 2) + (D.a : R) • Skein.pass D n +
      Skein.passPeriph D n • (1 : Skein D)) +
    Skein.passPeriph D (n + 1) • Skein.x₁ D = _
  match_scalars <;> grind

/-- **Weight-two Chebyshev band shift formula**:
`S₂(c_B) γ_{(n+2,1)} = a² γ_{(n+4,1)} + γ_{(n+2,1)} + a⁻² γ_{(n,1)} + (a + a⁻¹) P_n + P_{n+1} c_B`.
Subtracting `1 · γ_{(n+2,1)}` from `c_B² γ_{(n+2,1)}` leaves positive multiplicity `1` at
`γ_{(n+2,1)}`. -/
theorem cheb_two_x₁_mul_pass_add_two (n : ℕ) :
    Skein.cheb (Skein.x₁ D) 2 * Skein.pass D (n + 2) =
      ((D.a : R) ^ 2) • Skein.pass D (n + 4) +
      (1 : R) • Skein.pass D (n + 2) +
      (D.b ^ 2) • Skein.pass D n +
      ((D.a : R) * Skein.passPeriph D n) • (1 : Skein D) +
      (D.b * Skein.passPeriph D n) • (1 : Skein D) +
      Skein.passPeriph D (n + 1) • Skein.x₁ D := by
  have hsq : Skein.cheb (Skein.x₁ D) 2 = Skein.x₁ D ^ 2 - 1 := by
    simp [Skein.cheb, sq]
  rw [hsq, sub_mul, one_mul, x₁_sq_mul_pass_add_two]
  match_scalars <;> grind

/-- Positivity of `S₂(c_B) γ_{(n+2,1)}` in `Skein.cone D` for every `n : ℕ`. -/
theorem cheb_two_x₁_mul_pass_add_two_mem_cone (n : ℕ) :
    Skein.cheb (Skein.x₁ D) 2 * Skein.pass D (n + 2) ∈ Skein.cone D := by
  rw [cheb_two_x₁_mul_pass_add_two]
  refine add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
  · exact Skein.term_mem_cone (isCurve_pass D (n + 4)) 2 1 0 0 0 0
      (by simp [Skein.cheb, zpow_ofNat])
  · exact Skein.term_mem_cone (isCurve_pass D (n + 2)) 0 1 0 0 0 0 (by simp [Skein.cheb])
  · exact Skein.term_mem_cone (isCurve_pass D n) (-2) 1 0 0 0 0
      (by simp [Skein.cheb, Skein.b_sq_eq_zpow])
  · exact Skein.periph_term_mem_cone (passPeriph_isPeriph D n) (Skein.isCurve_x₁ D) 1 0 (by simp)
  · exact Skein.periph_term_mem_cone (passPeriph_isPeriph D n) (Skein.isCurve_x₁ D) (-1) 0
      (by simp [SkeinData.b])
  · exact Skein.periph_term_mem_cone (passPeriph_isPeriph D (n + 1)) (Skein.isCurve_x₁ D) 0 1
      (by simp)

/-- Positivity of `c_B² γ_{(n+2,1)}` in `Skein.cone D` directly from the slot-class shift
formula. -/
theorem x₁_sq_mul_pass_add_two_mem_cone (n : ℕ) :
    Skein.x₁ D ^ 2 * Skein.pass D (n + 2) ∈ Skein.cone D := by
  have h : Skein.x₁ D ^ 2 * Skein.pass D (n + 2) =
      Skein.cheb (Skein.x₁ D) 2 * Skein.pass D (n + 2) + Skein.pass D (n + 2) := by
    simp [Skein.cheb, sq, sub_mul]
  rw [h]
  exact add_mem (cheb_two_x₁_mul_pass_add_two_mem_cone D n) (pass_mem_cone D (n + 2))

/-- Positivity of `γ_{(n+2,1)} c_B²` in `Skein.cone D` directly from the right slot-class shift
formula. -/
theorem pass_add_two_mul_x₁_sq_mem_cone (n : ℕ) :
    Skein.pass D (n + 2) * Skein.x₁ D ^ 2 ∈ Skein.cone D := by
  rw [pass_add_two_mul_x₁_sq]
  have h2 : (2 : R) • Skein.pass D (n + 2) =
      (1 : R) • Skein.pass D (n + 2) + (1 : R) • Skein.pass D (n + 2) := by
    rw [← add_smul]; norm_num
  rw [h2]
  refine add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
  · exact Skein.term_mem_cone (isCurve_pass D (n + 4)) (-2) 1 0 0 0 0
      (by simp [Skein.cheb, Skein.b_sq_eq_zpow])
  · exact add_mem
      (Skein.term_mem_cone (isCurve_pass D (n + 2)) 0 1 0 0 0 0 (by simp [Skein.cheb]))
      (Skein.term_mem_cone (isCurve_pass D (n + 2)) 0 1 0 0 0 0 (by simp [Skein.cheb]))
  · exact Skein.term_mem_cone (isCurve_pass D n) 2 1 0 0 0 0 (by simp [Skein.cheb, zpow_ofNat])
  · exact Skein.periph_term_mem_cone (passPeriph_isPeriph D n) (Skein.isCurve_x₁ D) (-1) 0
      (by simp [SkeinData.b])
  · exact Skein.periph_term_mem_cone (passPeriph_isPeriph D n) (Skein.isCurve_x₁ D) 1 0 (by simp)
  · exact Skein.periph_term_mem_cone (passPeriph_isPeriph D (n + 1)) (Skein.isCurve_x₁ D) 0 1
      (by simp)

/-- Positivity of `c_B² γ_{(n,1)}` in `Skein.cone D` for **every** `n : ℕ`, including the low
cases `n = 0` (`c_C`) and `n = 1` (`γ_{(1,1)}`). -/
theorem x₁_sq_mul_pass_mem_cone (n : ℕ) : Skein.x₁ D ^ 2 * Skein.pass D n ∈ Skein.cone D := by
  match n with
  | 0 =>
    rw [Skein.pass, sq, mul_assoc, Skein.x₁_mul_x₂]
    simp only [mul_add, mul_smul_comm, mul_one]
    have hx3' : Skein.x₁ D * Skein.x₃' D ∈ Skein.cone D :=
      (Skein.adjacent_mem_cone (D := D) true []).2.2.2
    refine add_mem (add_mem ?_ ?_) ?_
    · exact a_smul_mem_cone D (x₁_mul_pass_mem_cone D 1)
    · exact b_smul_mem_cone D hx3'
    · exact Skein.periph_term_mem_cone (Or.inr (Or.inr rfl)) (Skein.isCurve_x₁ D) 0 1 (by simp)
  | 1 =>
    rw [sq, mul_assoc, Skein.x₁_mul_pass D 0]
    simp only [mul_add, mul_smul_comm, mul_one]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact a_smul_mem_cone D (x₁_mul_pass_mem_cone D 2)
    · exact b_smul_mem_cone D (x₁_mul_pass_mem_cone D 0)
    · exact Skein.periph_term_mem_cone (passPeriph_isPeriph D 0) (Skein.isCurve_x₁ D) 0 1 (by simp)
  | n + 2 =>
    exact x₁_sq_mul_pass_add_two_mem_cone D n

/-- Positivity of `γ_{(n,1)} c_B²` in `Skein.cone D` for **every** `n : ℕ`. -/
theorem pass_mul_x₁_sq_mem_cone (n : ℕ) : Skein.pass D n * Skein.x₁ D ^ 2 ∈ Skein.cone D := by
  match n with
  | 0 =>
    rw [Skein.pass, sq, ← mul_assoc, Skein.x₂_mul_x₁]
    simp only [add_mul, smul_mul_assoc, one_mul]
    have hx3' : Skein.x₃' D * Skein.x₁ D ∈ Skein.cone D :=
      (Skein.adjacent_mem_cone (D := D) true []).2.2.1
    refine add_mem (add_mem ?_ ?_) ?_
    · exact a_smul_mem_cone D hx3'
    · exact b_smul_mem_cone D (pass_mul_x₁_mem_cone D 1)
    · exact Skein.periph_term_mem_cone (Or.inr (Or.inr rfl)) (Skein.isCurve_x₁ D) 0 1 (by simp)
  | 1 =>
    rw [sq, ← mul_assoc, Skein.pass_mul_x₁ D 0]
    simp only [add_mul, smul_mul_assoc, one_mul]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact b_smul_mem_cone D (pass_mul_x₁_mem_cone D 2)
    · exact a_smul_mem_cone D (pass_mul_x₁_mem_cone D 0)
    · exact Skein.periph_term_mem_cone (passPeriph_isPeriph D 0) (Skein.isCurve_x₁ D) 0 1 (by simp)
  | n + 2 =>
    exact pass_add_two_mul_x₁_sq_mem_cone D n

/-- Bundled all-`n` Farey-pass positivity and slot-class shift package in `Skein D`. -/
structure FareyPassPackage {R : Type} [CommRing R] (D : SkeinData R) : Prop where
  /-- Every pass `pass D n` is an essential simple closed curve. -/
  passIsCurve : ∀ n : ℕ, Skein.IsCurve D (Skein.pass D n)
  /-- Every pass `pass D n` lies in `Skein.cone D`. -/
  passMemCone : ∀ n : ℕ, Skein.pass D n ∈ Skein.cone D
  /-- Every left product `x₁ D * pass D n` lies in `Skein.cone D`. -/
  xOneMulPassMemCone : ∀ n : ℕ, Skein.x₁ D * Skein.pass D n ∈ Skein.cone D
  /-- Every right product `pass D n * x₁ D` lies in `Skein.cone D`. -/
  passMulXOneMemCone : ∀ n : ℕ, Skein.pass D n * Skein.x₁ D ∈ Skein.cone D
  /-- Every slot-class left product `x₁ D ^ 2 * pass D n` lies in `Skein.cone D`. -/
  xOneSqMulPassMemCone : ∀ n : ℕ, Skein.x₁ D ^ 2 * Skein.pass D n ∈ Skein.cone D
  /-- Every slot-class right product `pass D n * x₁ D ^ 2` lies in `Skein.cone D`. -/
  passMulXOneSqMemCone : ∀ n : ℕ, Skein.pass D n * Skein.x₁ D ^ 2 ∈ Skein.cone D
  /-- Explicit slot-class shift formula for `x₁ D ^ 2 * pass D (n + 2)`. -/
  slotShiftLeft : ∀ n : ℕ,
    Skein.x₁ D ^ 2 * Skein.pass D (n + 2) =
      ((D.a : R) ^ 2) • Skein.pass D (n + 4) +
      (2 : R) • Skein.pass D (n + 2) +
      (D.b ^ 2) • Skein.pass D n +
      ((D.a : R) * Skein.passPeriph D n) • (1 : Skein D) +
      (D.b * Skein.passPeriph D n) • (1 : Skein D) +
      Skein.passPeriph D (n + 1) • Skein.x₁ D
  /-- Positivity of the weight-two band product `S₂(c_B) * pass D (n + 2)`. -/
  chebTwoShiftMemCone : ∀ n : ℕ,
    Skein.cheb (Skein.x₁ D) 2 * Skein.pass D (n + 2) ∈ Skein.cone D
  /-- Positivity of distance-two pass products `pass D n * pass D (n + 2)`. -/
  distTwoPassMemCone : ∀ n : ℕ, Skein.pass D n * Skein.pass D (n + 2) ∈ Skein.cone D

/-- Canonical construction of `FareyPassPackage D` given any `D : SkeinData R`. -/
theorem fareyPassPackage : FareyPassPackage D where
  passIsCurve := isCurve_pass D
  passMemCone := pass_mem_cone D
  xOneMulPassMemCone := x₁_mul_pass_mem_cone D
  passMulXOneMemCone := pass_mul_x₁_mem_cone D
  xOneSqMulPassMemCone := x₁_sq_mul_pass_mem_cone D
  passMulXOneSqMemCone := pass_mul_x₁_sq_mem_cone D
  slotShiftLeft := x₁_sq_mul_pass_add_two D
  chebTwoShiftMemCone := cheb_two_x₁_mul_pass_add_two_mem_cone D
  distTwoPassMemCone := pass_mul_pass_add_two_mem_cone D

end FareyPasses

/-! ## Section 2: Mapping-torus trace support, localization & residue-edge `Tor₁` vanishing -/

section MonodromySupport

/-- The two mapping-torus monodromies on the four-holed sphere pillowcase:
the half-twist `σ` about `c_B = γ_{(1,0)}` and the full-twist `τ` about `c_C = γ_{(0,1)}`. -/
inductive MappingTorusMonodromy
  /-- The half-twist `σ(a, b) = (a + b, b)` about `c_B = γ_{(1,0)}`. -/
  | halfTwist
  /-- The full-twist `τ(a, b) = (a, b + 2a)` about `c_C = γ_{(0,1)}`. -/
  | fullTwist
  deriving DecidableEq

namespace MappingTorusMonodromy

/-- The action on slopes `ℤ × ℤ`. -/
def slopeMap : MappingTorusMonodromy → ℤ × ℤ → ℤ × ℤ
  | .halfTwist => PageTrace.halfTwist
  | .fullTwist => PageTrace.fullTwist

/-- The opposite node slope crossed by the monodromy: `c_C = (0, 1)` for the half-twist `σ`,
and `c_B = (1, 0)` for the full-twist `τ`. -/
def oppositeNode : MappingTorusMonodromy → ℤ × ℤ
  | .halfTwist => (0, 1)
  | .fullTwist => (1, 0)

/-- The forced divisor on the weight of a `δ = 0` bar-length-0 class supported on
`oppositeNode`: `4` on `c_C` for `σ` and `2` on `c_B` for `τ`. -/
def nodeDivisor : MappingTorusMonodromy → ℕ
  | .halfTwist => 4
  | .fullTwist => 2

/-- Condition that a slope `v` crosses the twist axis of the monodromy. -/
def crossesAxis : MappingTorusMonodromy → ℤ × ℤ → Prop
  | .halfTwist, v => v.2 ≠ 0
  | .fullTwist, v => v.1 ≠ 0

/-- The active coordinate of a supporting slope `u` (`u.2` for `σ`, `u.1` for `τ`). -/
def activeCoord : MappingTorusMonodromy → ℤ × ℤ → ℤ
  | .halfTwist, u => u.2
  | .fullTwist, u => u.1

/-- The proportionality equation `u + T u ∝ v` of the support theorem for each monodromy. -/
def propEq : MappingTorusMonodromy → ℤ × ℤ → ℤ × ℤ → Prop
  | .halfTwist, v, u => v.1 * (2 * u.2) = v.2 * (2 * u.1 + u.2)
  | .fullTwist, v, u => v.1 * (u.1 + u.2) = v.2 * u.1

/-- The intersection-determinant balance equation `w |det(v, u)| = n |det(u, T u)|`. -/
def detBalance : MappingTorusMonodromy → ℤ × ℤ → ℤ × ℤ → ℤ → ℤ → Prop
  | .halfTwist, v, u, w, n => w * |det v u| = n * u.2 ^ 2
  | .fullTwist, v, u, w, n => w * |det v u| = n * (2 * u.1 ^ 2)

end MappingTorusMonodromy

variable {P : Type} (H : TraceHeart P)

/-- **Node `c_C` weight-1,2,3 vanishing under half-twist `σ`**: for every `w ∈ {1, 2, 3}`,
there is no `δ = 0` bar-length-0 class at `g = S_w(c_C)` in the half-twist trace. -/
theorem not_homInto_cC_weight_one_two_three {μ σμ g : Label P}
    (hw : σμ.weight = μ.weight) (hs : σμ.slope = halfTwist μ.slope)
    (hwt : g.weight = 1 ∨ g.weight = 2 ∨ g.weight = 3)
    (hv : g.slope = (0, 1)) (hu : μ.slope ≠ 0) :
    ¬ H.HomInto μ σμ g :=
  H.not_homInto_node_of_lt_four hw hs (by omega) (by omega) hv hu

/-- Finset-membership form of weight `{1, 2, 3}` vanishing on `c_C`. -/
theorem not_homInto_cC_mem_finset {μ σμ g : Label P}
    (hw : σμ.weight = μ.weight) (hs : σμ.slope = halfTwist μ.slope)
    (hwt : g.weight ∈ ({1, 2, 3} : Finset ℕ))
    (hv : g.slope = (0, 1)) (hu : μ.slope ≠ 0) :
    ¬ H.HomInto μ σμ g := by
  have hdisj : g.weight = 1 ∨ g.weight = 2 ∨ g.weight = 3 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hwt
  exact not_homInto_cC_weight_one_two_three H hw hs hdisj hv hu

/-- **The node of `B` under the full twist `τ` about `c_C`**: a `δ = 0` bar-length-0 class at
`g = S_w(c_B)` forces `2 ∣ w`. -/
theorem two_dvd_of_cB_fullTwist {μ τμ g : Label P}
    (hw : τμ.weight = μ.weight) (hs : τμ.slope = fullTwist μ.slope)
    (h : H.HomInto μ τμ g) (hg : 0 < g.weight) (hv : g.slope = (1, 0)) (hu : μ.slope ≠ 0) :
    2 ∣ g.weight := by
  obtain ⟨-, ha, hprop, hdet⟩ :=
    H.support_fullTwist hw hs h hg (by rw [hv]; exact one_ne_zero) hu
  rw [hv] at hprop hdet
  simp only [det, one_mul, zero_mul, sub_zero] at hprop hdet
  have hb : μ.slope.2 = -μ.slope.1 := by linarith
  rw [hb, abs_neg] at hdet
  have h2 : (g.weight : ℤ) * |μ.slope.1| = (2 * (μ.weight : ℤ) * |μ.slope.1|) * |μ.slope.1| := by
    rw [hdet, mul_assoc, mul_assoc, abs_mul_abs_self]
    ring
  have hcancel := mul_right_cancel₀ (abs_ne_zero.mpr ha) h2
  have hdvd : (2 : ℤ) ∣ (g.weight : ℤ) :=
    ⟨(μ.weight : ℤ) * |μ.slope.1|, by rw [hcancel]; ring⟩
  exact_mod_cast hdvd

/-- Under the full twist `τ` about `c_C`, there is no `δ = 0` bar-length-0 class at the
weight-one node `c_B`. -/
theorem not_homInto_cB_weight_one_fullTwist {μ τμ g : Label P}
    (hw : τμ.weight = μ.weight) (hs : τμ.slope = fullTwist μ.slope)
    (hwt : g.weight = 1) (hv : g.slope = (1, 0)) (hu : μ.slope ≠ 0) :
    ¬ H.HomInto μ τμ g := fun h => by
  have hdvd := two_dvd_of_cB_fullTwist H hw hs h (by omega) hv hu
  rw [hwt] at hdvd
  omega

/-- **Unified support theorem for both pillowcase monodromies (`σ` and `τ`)**. -/
theorem monodromy_support (m : MappingTorusMonodromy) {μ Tμ g : Label P}
    (hw : Tμ.weight = μ.weight) (hs : Tμ.slope = m.slopeMap μ.slope)
    (h : H.HomInto μ Tμ g) (hg : 0 < g.weight) (hcross : m.crossesAxis g.slope)
    (hu : μ.slope ≠ 0) :
    0 < μ.weight ∧ m.activeCoord μ.slope ≠ 0 ∧
      m.propEq g.slope μ.slope ∧
      m.detBalance g.slope μ.slope (g.weight : ℤ) (μ.weight : ℤ) := by
  cases m with
  | halfTwist => exact H.support_halfTwist hw hs h hg hcross hu
  | fullTwist => exact H.support_fullTwist hw hs h hg hcross hu

/-- **Unified opposite-node weight divisibility**: for `m = halfTwist` on `c_C` this gives
`4 ∣ g.weight`; for `m = fullTwist` on `c_B` this gives `2 ∣ g.weight`. -/
theorem monodromy_node_dvd (m : MappingTorusMonodromy) {μ Tμ g : Label P}
    (hw : Tμ.weight = μ.weight) (hs : Tμ.slope = m.slopeMap μ.slope)
    (h : H.HomInto μ Tμ g) (hg : 0 < g.weight) (hv : g.slope = m.oppositeNode)
    (hu : μ.slope ≠ 0) :
    m.nodeDivisor ∣ g.weight := by
  cases m with
  | halfTwist => exact H.four_dvd_of_node hw hs h hg hv hu
  | fullTwist => exact two_dvd_of_cB_fullTwist H hw hs h hg hv hu

/-- **Unified opposite-node vanishing below the divisor threshold**: no `δ = 0` bar-length-0
class exists on `m.oppositeNode` for `0 < g.weight < m.nodeDivisor`. -/
theorem not_homInto_oppositeNode_of_lt (m : MappingTorusMonodromy) {μ Tμ g : Label P}
    (hw : Tμ.weight = μ.weight) (hs : Tμ.slope = m.slopeMap μ.slope)
    (hg : 0 < g.weight) (hglt : g.weight < m.nodeDivisor)
    (hv : g.slope = m.oppositeNode) (hu : μ.slope ≠ 0) :
    ¬ H.HomInto μ Tμ g := fun h =>
  absurd (Nat.le_of_dvd hg (monodromy_node_dvd H m hw hs h hg hv hu)) (by omega)

/-- **Uniqueness of the supporting curve for the full twist `τ`**: companion to
`TraceHeart.support_unique` for `σ`. Two primitive solutions normalized by `a, a' > 0`
agree in both slope and weight. -/
theorem support_fullTwist_unique {v u u' : ℤ × ℤ} {w n n' : ℤ} (hx : v.1 ≠ 0)
    (ha : 0 < u.1) (ha' : 0 < u'.1) (hc : IsCoprime u.1 u.2) (hc' : IsCoprime u'.1 u'.2)
    (hp : v.1 * (u.1 + u.2) = v.2 * u.1) (hp' : v.1 * (u'.1 + u'.2) = v.2 * u'.1)
    (hd : w * |det v u| = n * (2 * u.1 ^ 2)) (hd' : w * |det v u'| = n' * (2 * u'.1 ^ 2)) :
    u = u' ∧ n = n' := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := u'
  obtain ⟨x, y⟩ := v
  simp only at hx ha ha' hc hc' hp hp' hd hd'
  have hcross : a' * b = a * b' := by
    have h1 : x * (a' * b - a * b') = 0 := by linear_combination a' * hp - a * hp'
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hx
    · linarith
  have haa' : a ∣ a' := hc.dvd_of_dvd_mul_right ⟨b', by rw [hcross]⟩
  have ha'a : a' ∣ a := hc'.dvd_of_dvd_mul_right ⟨b, by rw [← hcross]⟩
  have hae : a = a' := Int.dvd_antisymm ha.le ha'.le haa' ha'a
  subst hae
  have hbe : b = b' := mul_left_cancel₀ ha.ne' hcross
  subst hbe
  refine ⟨rfl, ?_⟩
  have h2 : n * (2 * a ^ 2) = n' * (2 * a ^ 2) := hd.symm.trans hd'
  have hne : (2 : ℤ) * a ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ha.ne')
  exact mul_right_cancel₀ hne h2

/-- **Unified uniqueness of supporting curve and weight** across both monodromies `σ` and `τ`. -/
theorem monodromy_support_unique (m : MappingTorusMonodromy) {v u u' : ℤ × ℤ} {w n n' : ℤ}
    (hcross : m.crossesAxis v)
    (hpos : 0 < m.activeCoord u) (hpos' : 0 < m.activeCoord u')
    (hc : IsCoprime u.1 u.2) (hc' : IsCoprime u'.1 u'.2)
    (hp : m.propEq v u) (hp' : m.propEq v u')
    (hd : m.detBalance v u w n) (hd' : m.detBalance v u' w n') :
    u = u' ∧ n = n' := by
  cases m with
  | halfTwist => exact TraceHeart.support_unique hcross hpos hpos' hc hc' hp hp' hd hd'
  | fullTwist => exact support_fullTwist_unique hcross hpos hpos' hc hc' hp hp' hd hd'

/-- Unified mapping-torus monodromy support & opposite-node vanishing package for `H`. -/
structure MappingTorusMonodromyPackage {P : Type} (H : TraceHeart P) : Prop where
  /-- Unified support equation for both monodromies `σ` and `τ`. -/
  monodromySupport : ∀ (m : MappingTorusMonodromy) {μ Tμ g : Label P},
    Tμ.weight = μ.weight → Tμ.slope = m.slopeMap μ.slope → H.HomInto μ Tμ g →
    0 < g.weight → m.crossesAxis g.slope → μ.slope ≠ 0 →
    0 < μ.weight ∧ m.activeCoord μ.slope ≠ 0 ∧
      m.propEq g.slope μ.slope ∧
      m.detBalance g.slope μ.slope (g.weight : ℤ) (μ.weight : ℤ)
  /-- Unified opposite-node divisibility (`4 ∣ w` for `σ`, `2 ∣ w` for `τ`). -/
  monodromyNodeDvd : ∀ (m : MappingTorusMonodromy) {μ Tμ g : Label P},
    Tμ.weight = μ.weight → Tμ.slope = m.slopeMap μ.slope → H.HomInto μ Tμ g →
    0 < g.weight → g.slope = m.oppositeNode → μ.slope ≠ 0 → m.nodeDivisor ∣ g.weight
  /-- Vanishing at weights `w ∈ {1, 2, 3}` on `c_C` under the half-twist `σ`. -/
  noNodeClassWeightOneTwoThree : ∀ {μ σμ g : Label P},
    σμ.weight = μ.weight → σμ.slope = halfTwist μ.slope →
    g.weight ∈ ({1, 2, 3} : Finset ℕ) → g.slope = (0, 1) → μ.slope ≠ 0 →
    ¬ H.HomInto μ σμ g
  /-- Vanishing at weight `1` on `c_B` under the full-twist `τ`. -/
  noCBWeightOneFullTwist : ∀ {μ τμ g : Label P},
    τμ.weight = μ.weight → τμ.slope = fullTwist μ.slope →
    g.weight = 1 → g.slope = (1, 0) → μ.slope ≠ 0 → ¬ H.HomInto μ τμ g
  /-- Unified uniqueness of the supporting primitive slope and weight for both monodromies. -/
  monodromySupportUnique : ∀ (m : MappingTorusMonodromy) {v u u' : ℤ × ℤ} {w n n' : ℤ},
    m.crossesAxis v → 0 < m.activeCoord u → 0 < m.activeCoord u' →
    IsCoprime u.1 u.2 → IsCoprime u'.1 u'.2 →
    m.propEq v u → m.propEq v u' →
    m.detBalance v u w n → m.detBalance v u' w n' → u = u' ∧ n = n'

/-- Canonical construction of `MappingTorusMonodromyPackage H` given `H : TraceHeart P`. -/
theorem mappingTorusMonodromyPackage : MappingTorusMonodromyPackage H where
  monodromySupport m := monodromy_support H m
  monodromyNodeDvd m := monodromy_node_dvd H m
  noNodeClassWeightOneTwoThree := not_homInto_cC_mem_finset H
  noCBWeightOneFullTwist := not_homInto_cB_weight_one_fullTwist H
  monodromySupportUnique m := monodromy_support_unique m

end MonodromySupport

section FirstPageLocalization

variable {A : Type} [CommRing A] {ι : Type}

/-- Linear equivalence reindexing a direct sum along `ι ≃ (Fin 1 → ι)`. -/
noncomputable def directSumFinOneEquiv [DecidableEq ι] (M : ι → Type)
    [∀ μ, AddCommGroup (M μ)] [∀ μ, Module A (M μ)] :
    (⨁ μ : ι, M μ) ≃ₗ[A] (⨁ f : Fin 1 → ι, M (f 0)) :=
  LinearEquiv.ofLinearMap
    (DirectSum.toModule A ι (⨁ f : Fin 1 → ι, M (f 0)) fun μ =>
      DirectSum.lof A (Fin 1 → ι) (fun f => M (f 0)) (fun _ => μ))
    (DirectSum.toModule A (Fin 1 → ι) (⨁ μ : ι, M μ) fun f =>
      DirectSum.lof A ι M (f 0))
    (by
      refine DirectSum.linearMap_ext A fun f => LinearMap.ext fun x => ?_
      have hf : (fun _ : Fin 1 => f 0) = f := funext fun i => by rw [Fin.eq_zero i]
      have hcong : ∀ (a b : Fin 1 → ι) (h : a = b) (y : M (a 0)),
          DirectSum.lof A (Fin 1 → ι) (fun g => M (g 0)) a y =
            DirectSum.lof A (Fin 1 → ι) (fun g => M (g 0)) b
              (Eq.mpr (congrArg (fun g => M (g 0)) h.symm) y) := by
        rintro a _ rfl y
        rfl
      simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof]
      exact hcong (fun _ => f 0) f hf x)
    (by
      refine DirectSum.linearMap_ext A fun μ => LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof])

open scoped Classical in
/-- Identification of the bar-length-0 summand `P.complex.lengthZero 0` of any first page
`P : FirstPage D` with the direct sum `⨁ μ, D.B μ μ 0` of `TraceClasses`. -/
noncomputable def lengthZeroEquivDirectSum (D : FirstPageData A ι) (P : FirstPage D) :
    (⨁ μ : ι, D.B μ μ 0) ≃ₗ[A] P.complex.lengthZero 0 :=
  directSumFinOneEquiv (A := A) (fun μ => D.B μ μ 0) ≪≫ₗ
    D.chainsZeroZeroEquiv ≪≫ₗ
    LinearEquiv.ofInjective (DirectSum.lof A ℕ (fun n => D.Chains n 0) 0)
      (DirectSum.of_injective 0)

open scoped Classical in
/-- When positive-length cocycles vanish (`cocycles 0 ⊓ positiveLength 0 = ⊥`), the entire
`H⁰_δ` cohomology `P.complex.H 0` of the first page is linearly equivalent to the
bar-length-0 direct sum `⨁ μ, D.B μ μ 0`. -/
noncomputable def hZeroEquivDirectSumOfNoPositive (D : FirstPageData A ι) (P : FirstPage D)
    (hpos : P.complex.cocycles 0 ⊓ P.complex.positiveLength 0 = ⊥) :
    P.complex.H 0 ≃ₗ[A] (⨁ μ : ι, D.B μ μ 0) :=
  P.HZeroEquivCocycles ≪≫ₗ
    LinearEquiv.ofEq (P.complex.cocycles 0) (P.complex.lengthZero 0)
      ((P.complex.lengthZero_eq_cocycles_iff 0).mpr hpos).symm ≪≫ₗ
    (lengthZeroEquivDirectSum D P).symm

/-- If the node element `cB : A` acts on a `TraceClasses A ι` via `T.act` under the
support/state disjointness hypotheses of `TraceClasses.act_sq_eq_zero`, then the slot class
`t = cB ^ 2` annihilates `T.M`, and `LocalizedModule 𝔭.primeCompl T.M` is subsingleton at
every prime ideal `𝔭` not containing `cB ^ 2`. -/
theorem localizedModule_atPrime_subsingleton_of_traceClasses (T : TraceClasses A ι)
    {N : Type} (nonper : ι → N)
    (hsupp : ∀ μ ν, T.at μ ≠ ⊥ → T.at ν ≠ ⊥ → nonper μ = nonper ν)
    (hstates : ∀ μ, ∀ L ∈ T.states μ, nonper L ≠ nonper μ)
    (cB : A) (hact : ∀ x : T.M, cB • x = T.act x)
    (𝔭 : Ideal A) [𝔭.IsPrime] (ht : cB ^ 2 ∉ 𝔭) :
    (∀ x : T.M, (cB ^ 2) • x = 0) ∧ Subsingleton (LocalizedModule 𝔭.primeCompl T.M) := by
  have hsq : T.act ∘ₗ T.act = 0 := T.act_sq_eq_zero nonper hsupp hstates
  have hkill : ∀ x : T.M, (cB ^ 2) • x = 0 := fun x => by
    rw [sq, mul_smul, hact, hact]
    exact LinearMap.congr_fun hsq x
  exact ⟨hkill, localizedModule_atPrime_subsingleton 𝔭 ht hkill⟩

open scoped Classical in
/-- Bar-length-0 localization vanishing: given `FirstPage D`, `act`, and `hsupp`, without
assuming that positive-length cocycles vanish, `P.complex.lengthZero 0` is killed by `t = cB ^ 2`
and vanishes after localization at every prime `𝔭` with `cB ^ 2 ∉ 𝔭`. -/
theorem localizedModule_lengthZero_atPrime_subsingleton (D : FirstPageData A ι) (P : FirstPage D)
    (act : (⨁ μ, D.B μ μ 0) →ₗ[A] (⨁ μ, D.B μ μ 0)) (states : ι → Set ι)
    (actMem : ∀ μ, ∀ f ∈ LinearMap.range (DirectSum.lof A ι (fun μ => D.B μ μ 0) μ),
      act f ∈ ⨆ L ∈ states μ, LinearMap.range (DirectSum.lof A ι (fun μ => D.B μ μ 0) L))
    {N : Type} (nonper : ι → N)
    (hsupp : ∀ μ ν,
      (D.lengthZeroClasses act states actMem).at μ ≠ ⊥ →
      (D.lengthZeroClasses act states actMem).at ν ≠ ⊥ → nonper μ = nonper ν)
    (hstates : ∀ μ, ∀ L ∈ states μ, nonper L ≠ nonper μ)
    (cB : A) (hact : ∀ x : ⨁ μ, D.B μ μ 0, cB • x = act x)
    (𝔭 : Ideal A) [𝔭.IsPrime] (ht : cB ^ 2 ∉ 𝔭) :
    (∀ x : P.complex.lengthZero 0, (cB ^ 2) • x = 0) ∧
      Subsingleton (LocalizedModule 𝔭.primeCompl (P.complex.lengthZero 0)) := by
  let T := D.lengthZeroClasses act states actMem
  have hT : ∀ y : ⨁ μ, D.B μ μ 0, (cB ^ 2) • y = 0 :=
    (localizedModule_atPrime_subsingleton_of_traceClasses T nonper hsupp hstates cB hact 𝔭 ht).1
  have hkill : ∀ x : P.complex.lengthZero 0, (cB ^ 2) • x = 0 := fun x => by
    let e := lengthZeroEquivDirectSum D P
    have hx : e (e.symm x) = x := e.apply_symm_apply x
    rw [← hx, ← e.map_smul, hT (e.symm x), e.map_zero]
  exact ⟨hkill, localizedModule_atPrime_subsingleton 𝔭 ht hkill⟩

open scoped Classical in
/-- **Complete `H⁰_δ` localization vanishing on a first page**: combining
`TraceClasses.act_sq_eq_zero`, `FirstPage.cocycles_zero_eq_sup`,
`LengthComplex.lengthZero_eq_cocycles_iff`, and `localizedModule_atPrime_subsingleton`,
when positive-length cocycles vanish (`cocycles 0 ⊓ positiveLength 0 = ⊥`), the slot class
`t = cB²` annihilates the entire `H⁰_δ`, and `LocalizedModule 𝔭.primeCompl (P.complex.H 0)`
vanishes at every prime `𝔭` not containing `t = cB²`. -/
theorem localizedModule_HZero_atPrime_subsingleton (D : FirstPageData A ι) (P : FirstPage D)
    (hpos : P.complex.cocycles 0 ⊓ P.complex.positiveLength 0 = ⊥)
    (act : (⨁ μ, D.B μ μ 0) →ₗ[A] (⨁ μ, D.B μ μ 0)) (states : ι → Set ι)
    (actMem : ∀ μ, ∀ f ∈ LinearMap.range (DirectSum.lof A ι (fun μ => D.B μ μ 0) μ),
      act f ∈ ⨆ L ∈ states μ, LinearMap.range (DirectSum.lof A ι (fun μ => D.B μ μ 0) L))
    {N : Type} (nonper : ι → N)
    (hsupp : ∀ μ ν,
      (D.lengthZeroClasses act states actMem).at μ ≠ ⊥ →
      (D.lengthZeroClasses act states actMem).at ν ≠ ⊥ → nonper μ = nonper ν)
    (hstates : ∀ μ, ∀ L ∈ states μ, nonper L ≠ nonper μ)
    (cB : A) (hact : ∀ x : ⨁ μ, D.B μ μ 0, cB • x = act x)
    (𝔭 : Ideal A) [𝔭.IsPrime] (ht : cB ^ 2 ∉ 𝔭) :
    P.complex.lengthZero 0 = P.complex.cocycles 0 ∧
      (∀ ξ : P.complex.H 0, (cB ^ 2) • ξ = 0) ∧
      Subsingleton (LocalizedModule 𝔭.primeCompl (P.complex.H 0)) := by
  have hsplit : P.complex.cocycles 0 =
      P.complex.lengthZero 0 ⊔ (P.complex.cocycles 0 ⊓ P.complex.positiveLength 0) :=
    P.cocycles_zero_eq_sup
  have heq : P.complex.lengthZero 0 = P.complex.cocycles 0 := by
    rw [hpos, sup_bot_eq] at hsplit
    exact hsplit.symm
  let T := D.lengthZeroClasses act states actMem
  have hT : ∀ y : ⨁ μ, D.B μ μ 0, (cB ^ 2) • y = 0 :=
    (localizedModule_atPrime_subsingleton_of_traceClasses T nonper hsupp hstates cB hact 𝔭 ht).1
  let e := hZeroEquivDirectSumOfNoPositive D P hpos
  have hkill : ∀ ξ : P.complex.H 0, (cB ^ 2) • ξ = 0 := fun ξ => by
    apply e.injective
    rw [e.map_smul, e.map_zero]
    exact hT (e ξ)
  exact ⟨heq, hkill, localizedModule_atPrime_subsingleton 𝔭 ht hkill⟩

open scoped Classical in
/-- When positive-length cocycles vanish and a slot endomorphism `τ` on `P.complex.C 0` is
injective on `P.complex.cocycles 0` and vanishes on bar length zero (e.g. via
`TraceClasses.act_sq_eq_zero`), all cocycles vanish and `P.complex.H 0` is subsingleton. -/
theorem cocycles_zero_eq_bot_and_HZero_subsingleton (D : FirstPageData A ι) (P : FirstPage D)
    (hpos : P.complex.cocycles 0 ⊓ P.complex.positiveLength 0 = ⊥)
    (τ : P.complex.C 0 →ₗ[A] P.complex.C 0)
    (hinj : ∀ x ∈ P.complex.cocycles 0, τ x = 0 → x = 0)
    (hzero : ∀ x ∈ P.complex.lengthZero 0, τ x = 0) :
    P.complex.cocycles 0 = ⊥ ∧ Subsingleton (P.complex.H 0) := by
  have hbot : P.complex.cocycles 0 = ⊥ :=
    P.complex.cocycles_eq_bot_of_slot 0 τ hinj hzero hpos
  refine ⟨hbot, ⟨fun x y => ?_⟩⟩
  apply P.HZeroEquivCocycles.injective
  apply Subtype.ext
  have hx : (P.HZeroEquivCocycles x).val = 0 :=
    (Submodule.mem_bot A).mp (hbot ▸ (P.HZeroEquivCocycles x).property)
  have hy : (P.HZeroEquivCocycles y).val = 0 :=
    (Submodule.mem_bot A).mp (hbot ▸ (P.HZeroEquivCocycles y).property)
  exact hx.trans hy.symm

end FirstPageLocalization

section ResidueEdgeBridge

variable {k : Type} [Field k] {C : DGCat k} {κ : Type} [Ring κ] [Algebra k κ]

open scoped Classical in
/-- A first-page trace model for a left `C`-module `L` at every object `c : C.Obj`:
connects `H⁰_δ(L(c))` via an injective linear map into the first page `P c` of a
`FirstPageData`, carries the bar-length-0 `TraceClasses` action whose square vanishes by
`TraceClasses.act_sq_eq_zero`, assumes vanishing of positive-length cocycles on `P c`, and
intertwines an endomorphism `τ c` of `H(L(c))` (the localized slot class `t = c_B²`) with
`act²` on bar length zero. -/
structure FirstPageTraceModel (L : C.LeftModule) where
  /-- Index type of simples at each object. -/
  simpleIndex : C.Obj → Type
  /-- First-page graded Hom/coefficient data at each object. -/
  pageData : ∀ c, FirstPageData k (simpleIndex c)
  /-- First-page complex at each object. -/
  firstPage : ∀ c, FirstPage (pageData c)
  /-- Vanishing of positive-length cocycles in total degree `δ = 0` at each object. -/
  noPositiveLength : ∀ c,
    (firstPage c).complex.cocycles 0 ⊓ (firstPage c).complex.positiveLength 0 = ⊥
  /-- Action of the node class on the bar-length-0 direct sum at each object. -/
  nodeAct : ∀ c,
    (⨁ μ : simpleIndex c, (pageData c).B μ μ 0) →ₗ[k]
      (⨁ μ : simpleIndex c, (pageData c).B μ μ 0)
  /-- Simple constituents of states of the node stack at each object. -/
  nodeStates : ∀ c, simpleIndex c → Set (simpleIndex c)
  /-- Support preservation of `nodeAct` into `nodeStates`. -/
  nodeActMem : ∀ c μ,
    ∀ f ∈ LinearMap.range (DirectSum.lof k (simpleIndex c) (fun μ => (pageData c).B μ μ 0) μ),
      nodeAct c f ∈ ⨆ L ∈ nodeStates c μ,
        LinearMap.range (DirectSum.lof k (simpleIndex c) (fun μ => (pageData c).B μ μ 0) L)
  /-- Nonperipheral-label invariant type at each object. -/
  nonperType : C.Obj → Type
  /-- Nonperipheral-label invariant map at each object. -/
  nonper : ∀ c, simpleIndex c → nonperType c
  /-- Support uniqueness on nonperipheral labels (Theorem B). -/
  supportUnique : ∀ c μ ν,
    ((pageData c).lengthZeroClasses (nodeAct c) (nodeStates c) (nodeActMem c)).at μ ≠ ⊥ →
    ((pageData c).lengthZeroClasses (nodeAct c) (nodeStates c) (nodeActMem c)).at ν ≠ ⊥ →
    nonper c μ = nonper c ν
  /-- State disjointness on nonperipheral labels (row-count shift of `c_B`). -/
  statesDisjoint : ∀ c μ, ∀ S ∈ nodeStates c μ, nonper c S ≠ nonper c μ
  /-- The localized slot endomorphism `τ c` (acting by `t = c_B²`) on cohomology `H(L(c))`. -/
  slotEnd : ∀ c, (L.obj c).H →ₗ[k] (L.obj c).H
  /-- Injectivity of the localized slot endomorphism on `H⁰_δ(L(c))` (`t(pin) ≠ 0`). -/
  slotInj : ∀ c, ∀ ξ ∈ (L.obj c).Hδ 0, slotEnd c ξ = 0 → ξ = 0
  /-- Stability of `H⁰_δ(L(c))` under `slotEnd c`. -/
  slotMapsHZero : ∀ c, ∀ ξ ∈ (L.obj c).Hδ 0, slotEnd c ξ ∈ (L.obj c).Hδ 0
  /-- Embedding of `H⁰_δ(L(c))` into `H⁰_δ` of the first page `firstPage c`. -/
  modelMap : ∀ c, (L.obj c).Hδ 0 →ₗ[k] (firstPage c).complex.H 0
  /-- Injectivity of the first-page comparison map on `H⁰_δ(L(c))`. -/
  modelMapInj : ∀ c, Function.Injective (modelMap c)
  /-- Compatibility of `slotEnd c` with `nodeAct c ∘ₗ nodeAct c` under the
  `H⁰_δ ≃ₗ lengthZero` equivalence. -/
  slotCompat : ∀ c (ξ : (L.obj c).Hδ 0),
    hZeroEquivDirectSumOfNoPositive (pageData c) (firstPage c) (noPositiveLength c)
        (modelMap c ⟨slotEnd c ξ.val, slotMapsHZero c ξ.val ξ.property⟩) =
      (nodeAct c ∘ₗ nodeAct c)
        (hZeroEquivDirectSumOfNoPositive (pageData c) (firstPage c) (noPositiveLength c)
          (modelMap c ξ))

namespace FirstPageTraceModel

/-- By `TraceClasses.act_sq_eq_zero` and vanishing of positive-length cocycles, the slot
endomorphism `τ c` vanishes on all of `H⁰_δ(L(c))`. -/
theorem slot_eq_zero_on_Hδ {L : C.LeftModule} (M : FirstPageTraceModel L)
    (c : C.Obj) (ξ : (L.obj c).H) (hξ : ξ ∈ (L.obj c).Hδ 0) :
    M.slotEnd c ξ = 0 := by
  let T := (M.pageData c).lengthZeroClasses (M.nodeAct c) (M.nodeStates c) (M.nodeActMem c)
  have hsq : M.nodeAct c ∘ₗ M.nodeAct c = 0 :=
    T.act_sq_eq_zero (M.nonper c) (M.supportUnique c) (M.statesDisjoint c)
  let e := hZeroEquivDirectSumOfNoPositive (M.pageData c) (M.firstPage c) (M.noPositiveLength c)
  have hzero : M.modelMap c ⟨M.slotEnd c ξ, M.slotMapsHZero c ξ hξ⟩ = 0 := by
    apply e.injective
    rw [M.slotCompat c ⟨ξ, hξ⟩, hsq, LinearMap.zero_apply, e.map_zero]
  have hsub : (⟨M.slotEnd c ξ, M.slotMapsHZero c ξ hξ⟩ : (L.obj c).Hδ 0) = 0 :=
    M.modelMapInj c (hzero.trans (map_zero (M.modelMap c)).symm)
  exact congrArg Subtype.val hsub

/-- Upgrading `L.CohGE 0` to `L.CohGE 1` (killing `H⁰_δ(L(c)) = ⊥` for every `c`) via
`GComplex.cohGE_one_of_slot`. -/
theorem cohGE_one {L : C.LeftModule} (M : FirstPageTraceModel L) (hL : L.CohGE 0) :
    L.CohGE 1 := fun c =>
  GComplex.cohGE_one_of_slot (hL c) (M.slotEnd c) (M.slotInj c) (M.slot_eq_zero_on_Hδ c)

/-- **`H⁰_δ` vanishes at every object `c : C.Obj`.** -/
theorem Hδ_zero_eq_bot {L : C.LeftModule} (M : FirstPageTraceModel L) (hL : L.CohGE 0)
    (c : C.Obj) : (L.obj c).Hδ 0 = ⊥ :=
  M.cohGE_one hL c 0 (by norm_num)

/-- **Killing `Tor₁` along the entire `δ = -1` line `(n - 1, -n)`**:
bridges `TraceClasses.act_sq_eq_zero` + `FirstPage` vanishing of positive-length cocycles
directly into `DGCat.residueTorOneAt_of_slot_class`. -/
theorem residueTorOneAt_line {L : C.LeftModule} (M : FirstPageTraceModel L)
    (ε : DGCat.DGFunctor C (DGCat.ofAlgebra κ))
    (hC : ∀ c d, (C.Hom c d).CohGE 0) (hL : L.CohGE 0) (n : ℤ) :
    DGCat.ResidueTorOneAt ε L (n - 1) (-n) :=
  DGCat.residueTorOneAt_of_slot_class ε L hC hL M.slotEnd M.slotInj M.slot_eq_zero_on_Hδ n

/-- Killing `Tor₁` in every bidegree `(h, q)` on the `δ = -1` line `h + q = -1`. -/
theorem residueTorOneAt_delta_neg_one {L : C.LeftModule} (M : FirstPageTraceModel L)
    (ε : DGCat.DGFunctor C (DGCat.ofAlgebra κ))
    (hC : ∀ c d, (C.Hom c d).CohGE 0) (hL : L.CohGE 0) {h q : ℤ} (hq : h + q = -1) :
    DGCat.ResidueTorOneAt ε L h q :=
  DGCat.residueTorOneAt_of_cohGE_one ε L hC (M.cohGE_one hL) hq

end FirstPageTraceModel

end ResidueEdgeBridge

/-! ## Section 3: Frobenius / PantsQuiver / FirstPage / UnitClassCube structural synthesis -/

section StructuralSynthesis

/-- A commutative ring in which `2 ≠ 0` is automatically nontrivial. -/
theorem nontrivial_of_two_ne_zero {K : Type} [CommRing K] (h2 : (2 : K) ≠ 0) : Nontrivial K :=
  ⟨⟨2, 0, h2⟩⟩

/-! ### Pillar (i): Slope-separation of degree-`(0, 1)` pants extensions -/

/-- A degree-`(0, 1)` pants arrow between two positive-weight labels. -/
def PosPantsArrow (L L' : Label (Puncture → ℕ)) : Prop :=
  L.weight ≠ 0 ∧ L'.weight ≠ 0 ∧ PantsArrow L L'

/-- Every positive-weight pants arrow preserves the essential slope, and hence so does every
finite chain of positive-weight pants arrows. -/
theorem posPantsArrow_reflTransGen_slope_eq {L L' : Label (Puncture → ℕ)}
    (h : Relation.ReflTransGen PosPantsArrow L L') : L.slope = L'.slope := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hstep.2.2.slope_eq hstep.1 hstep.2.1)

/-- Positive-weight labels on two different essential curves cannot be linked by any finite
path of positive-weight degree-`(0, 1)` pants arrows. -/
theorem not_posPantsArrow_path_of_slope_ne {L L' : Label (Puncture → ℕ)}
    (hs : L.slope ≠ L'.slope) : ¬ Relation.ReflTransGen PosPantsArrow L L' :=
  fun h => hs (posPantsArrow_reflTransGen_slope_eq h)

/-- There is no degree-`(0, 1)` pants arrow between positive-weight labels on the two nodes
`c_B = γ_{(1,0)}` and `c_C = γ_{(0,1)}`. -/
theorem not_pantsArrow_cB_cC {L L' : Label (Puncture → ℕ)}
    (hL : L.weight ≠ 0) (hL' : L'.weight ≠ 0)
    (hB : L.slope = (1, 0)) (hC : L'.slope = (0, 1)) :
    ¬ PantsArrow L L' :=
  not_pantsArrow_of_slope_ne hL hL' (by rw [hB, hC]; decide)

/-- There is no degree-`(0, 1)` pants arrow between positive-weight labels on distinct passes
`γ_{(m, 1)}` and `γ_{(n, 1)}` (`m ≠ n`). -/
theorem not_pantsArrow_distinct_passes {L L' : Label (Puncture → ℕ)} {m n : ℤ}
    (hL : L.weight ≠ 0) (hL' : L'.weight ≠ 0)
    (hm : L.slope = (m, 1)) (hn : L'.slope = (n, 1)) (hne : m ≠ n) :
    ¬ PantsArrow L L' :=
  not_pantsArrow_of_slope_ne hL hL' (by rw [hm, hn]; intro h; exact hne (congrArg Prod.fst h))

/-! ### Pillar (ii): Nontrivial single-slope pants arrows & harmonic ranks in `char ≠ 2` -/

/-- Bundled single-slope Frobenius & pants-quiver nontriviality package over `K` with `2 ≠ 0`. -/
structure PantsFrobPackage (K : Type) [CommRing K] : Prop where
  /-- Both split arrows `γ → a b`, `γ → c d` are nonzero in `PantsAlgebra K`. -/
  splitNeZero : ∀ s : Bool, PantsAlgebra.gen K (.split s) ≠ 0
  /-- Both merge arrows `a b → γ`, `c d → γ` are nonzero in `PantsAlgebra K`. -/
  mergeNeZero : ∀ s : Bool, PantsAlgebra.gen K (.merge s) ≠ 0
  /-- Both loops `γ → side → γ` are nonzero in `PantsAlgebra K`. -/
  loopNeZero : ∀ s : Bool,
    PantsAlgebra.gen K (.merge s) * PantsAlgebra.gen K (.split s) ≠ 0
  /-- The two loops through opposite sides of `γ` coincide. -/
  loopEq : PantsAlgebra.gen K (.merge false) * PantsAlgebra.gen K (.split false) =
    PantsAlgebra.gen K (.merge true) * PantsAlgebra.gen K (.split true)
  /-- In the Frobenius algebra `W = K[X]/(X²)`, `mul ∘ comul = 2 • dot`. -/
  frobMulComul : Frob.mul K ∘ₗ Frob.comul K = (2 : K) • Frob.dot K
  /-- In `W = K[X]/(X²)`, `comul ∘ mul = dotL + dotR`. -/
  frobComulMul : Frob.comul K ∘ₗ Frob.mul K = Frob.dotL K + Frob.dotR K
  /-- Two dots on a circle vanish: `dot ∘ dot = 0`. -/
  frobDotSq : Frob.dot K ∘ₗ Frob.dot K = 0
  /-- A single dot is nonzero. -/
  frobDotNeZero : Frob.dot K ≠ 0
  /-- Comultiplication is injective. -/
  frobComulInj : Function.Injective (Frob.comul K)
  /-- Every simple harmonic label of highest weight `n` has rank `n + 1`. -/
  finrankHarm : ∀ n : ℕ, Module.finrank K (Frob.Harm K n) = n + 1

/-- Construction of `PantsFrobPackage K` given `h2 : (2 : K) ≠ 0`. -/
theorem pantsFrobPackage (K : Type) [CommRing K] (h2 : (2 : K) ≠ 0) :
    PantsFrobPackage K := by
  have : Nontrivial K := nontrivial_of_two_ne_zero h2
  exact
    { splitNeZero := PantsAlgebra.split_ne_zero h2
      mergeNeZero := PantsAlgebra.merge_ne_zero h2
      loopNeZero := PantsAlgebra.merge_mul_split_ne_zero h2
      loopEq := PantsAlgebra.loop_eq
      frobMulComul := Frob.mul_comul
      frobComulMul := Frob.comul_mul
      frobDotSq := Frob.dot_dot
      frobDotNeZero := Frob.dot_ne_zero
      frobComulInj := Frob.comul_injective
      finrankHarm := fun _ => Frob.finrank_harm }

/-! ### Pillar (iii): Persistence of positive-length cocycles with a `δ = 1` jet -/

/-- On `jetPage K`, bar length zero is strictly smaller than `H⁰_δ` cocycles. -/
theorem jetPage_lengthZero_ne_cocycles (K : Type) [CommRing K] [Nontrivial K] :
    (jetPage K).complex.lengthZero 0 ≠ (jetPage K).complex.cocycles 0 := by
  intro heq
  exact jetPage_positive_cocycle K
    (((jetPage K).complex.lengthZero_eq_cocycles_iff 0).mp heq)

/-- On `jetPage K`, the cohomology `H⁰_δ` is nontrivial. -/
theorem jetPage_HZero_nontrivial (K : Type) [CommRing K] [Nontrivial K] :
    Nontrivial ((jetPage K).complex.H 0) := by
  have hne : (jetPage K).complex.cocycles 0 ≠ ⊥ := fun hbot => by
    have h := jetPage_positive_cocycle K
    rw [hbot, bot_inf_eq] at h
    exact h rfl
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨⟨(jetPage K).HZeroEquivCocycles.symm ⟨x, hx⟩, 0, ?_⟩⟩
  intro heq
  have h1 := congrArg (jetPage K).HZeroEquivCocycles heq
  rw [LinearEquiv.apply_symm_apply, (jetPage K).HZeroEquivCocycles.map_zero] at h1
  exact hx0 (congrArg Subtype.val h1)

/-- Bundled persistence of positive-length cocycles on `jetPage K`. -/
structure JetPersistencePackage (K : Type) [CommRing K] : Prop where
  /-- `cocycles 0` splits as the direct sum of bar length zero and positive-length cocycles. -/
  cocyclesSplit : (jetPage K).complex.cocycles 0 =
    (jetPage K).complex.lengthZero 0 ⊔
      ((jetPage K).complex.cocycles 0 ⊓ (jetPage K).complex.positiveLength 0)
  /-- Bar length zero and positive length are disjoint. -/
  disjointSummands : Disjoint ((jetPage K).complex.lengthZero 0)
    ((jetPage K).complex.positiveLength 0)
  /-- The positive-length cocycle summand is strictly nonzero on `jetPage K`. -/
  positiveCocycleNeBot :
    (jetPage K).complex.cocycles 0 ⊓ (jetPage K).complex.positiveLength 0 ≠ ⊥
  /-- Consequently bar length zero is a proper submodule of `cocycles 0`. -/
  lengthZeroNeCocycles : (jetPage K).complex.lengthZero 0 ≠ (jetPage K).complex.cocycles 0
  /-- And `H⁰_δ` of `jetPage K` is nontrivial. -/
  hZeroNontrivial : Nontrivial ((jetPage K).complex.H 0)

/-- Construction of `JetPersistencePackage K` given `[Nontrivial K]`. -/
theorem jetPersistencePackage (K : Type) [CommRing K] [Nontrivial K] :
    JetPersistencePackage K where
  cocyclesSplit := (jetPage K).cocycles_zero_eq_sup
  disjointSummands := (jetPage K).disjoint_lengthZero_positiveLength
  positiveCocycleNeBot := jetPage_positive_cocycle K
  lengthZeroNeCocycles := jetPage_lengthZero_ne_cocycles K
  hZeroNontrivial := jetPage_HZero_nontrivial K

/-! ### Pillar (iv): Survival of the 16-state unlink unit class & `c_B ⊗ c_C` pants cocycles -/

/-- The cohomology of the 16-state cube `Cube.unitCube` over `K`. -/
abbrev UnitCubeCohomology (K : Type) [CommRing K] : Type :=
  LinearMap.ker (Cube.unitCube.d K) ⧸
    (LinearMap.range (Cube.unitCube.d K)).comap (LinearMap.ker (Cube.unitCube.d K)).subtype

/-- The cohomology class of the 16-state unlink unit class `1 ⊗ X - X ⊗ 1` on state `12`. -/
noncomputable def unitClassCohomologyClass (K : Type) [CommRing K] : UnitCubeCohomology K :=
  Submodule.Quotient.mk ⟨Cube.unitClass K, Cube.unitClass_cocycle⟩

/-- The unit class is nonzero in `Cube.unitCube` whenever `K` is nontrivial. -/
theorem unitClass_ne_zero (K : Type) [CommRing K] [Nontrivial K] :
    Cube.unitClass K ≠ 0 := by
  intro h
  have h14 := congrArg (fun f : Cube.Gen →₀ K => f (12, 2 ^ 14)) h
  simp [Cube.unitClass] at h14

/-- **Exact cohomology survival of the 16-state unlink unit class**: when `2 ≠ 0`,
`unitClassCohomologyClass K ≠ 0` in `UnitCubeCohomology K`. -/
theorem unitClassCohomologyClass_ne_zero (K : Type) [CommRing K] (h2 : (2 : K) ≠ 0) :
    unitClassCohomologyClass K ≠ 0 := by
  intro h
  rw [unitClassCohomologyClass, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
  exact Cube.unitClass_notMem_range h2 h

/-- Bundled cube-complex survival package for `c_B ⊗ c_C` (4 states) and `γ_{(2,1)} ⊗ c_C`
(16 states). -/
structure UnitClassCubePackage (K : Type) [CommRing K] : Prop where
  /-- The 4-state cube `c_B ⊗ c_C` has `d ∘ d = 0`. -/
  cBcCSqZero : Cube.cBcC.d K ∘ₗ Cube.cBcC.d K = 0
  /-- The unit of the bottom state maps to the sum `pantsZQ + pantsYP`. -/
  cBcCDUnit : Cube.cBcC.d K (Finsupp.single (0, 0) 1) = Cube.pantsZQ K + Cube.pantsYP K
  /-- On pants classes, `d (a • pantsZQ + b • pantsYP) = (2 * (b - a)) • dotTop`. -/
  cBcCDPants : ∀ a b : K,
    Cube.cBcC.d K (a • Cube.pantsZQ K + b • Cube.pantsYP K) =
      (2 * (b - a)) • Cube.dotTop K
  /-- Exact characterization of pants cocycles in `c_B ⊗ c_C`: `a • pantsZQ + b • pantsYP` is
  a cocycle iff `a = b`. -/
  cBcCPantsCocycleIff : ∀ a b : K,
    Cube.cBcC.d K (a • Cube.pantsZQ K + b • Cube.pantsYP K) = 0 ↔ a = b
  /-- The 16-state cube `γ_{(2,1)} ⊗ c_C` has `d ∘ d = 0`. -/
  unitCubeSqZero : Cube.unitCube.d K ∘ₗ Cube.unitCube.d K = 0
  /-- The unlink unit class `1 ⊗ X - X ⊗ 1` on state `12` is a cocycle. -/
  unitClassCocycle : Cube.unitCube.d K (Cube.unitClass K) = 0
  /-- The unlink unit class is not a coboundary. -/
  unitClassNotBoundary : Cube.unitClass K ∉ LinearMap.range (Cube.unitCube.d K)
  /-- Its cohomology class in `UnitCubeCohomology K` is nonzero. -/
  unitClassSurvives : unitClassCohomologyClass K ≠ 0

/-- Construction of `UnitClassCubePackage K` given `[IsDomain K]` and `h2 : (2 : K) ≠ 0`. -/
theorem unitClassCubePackage (K : Type) [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0) :
    UnitClassCubePackage K where
  cBcCSqZero := Cube.cBcC.d_comp_d Cube.cBcC_isComplex
  cBcCDUnit := Cube.cBcC_d_unit
  cBcCDPants := Cube.cBcC_d_pants
  cBcCPantsCocycleIff := Cube.cBcC_pants_cocycle_iff h2
  unitCubeSqZero := Cube.unitCube.d_comp_d Cube.unitCube_isComplex
  unitClassCocycle := Cube.unitClass_cocycle
  unitClassNotBoundary := Cube.unitClass_notMem_range h2
  unitClassSurvives := unitClassCohomologyClass_ne_zero K h2

/-! ### Unified four-way structural contrast & master assembly -/

/-- **Unified four-way structural contrast** for the four-holed sphere page category over
an integral domain `K` of characteristic not `2`:
1. Slope-separation of degree-`(0, 1)` pants arrows across distinct essential curves (and
   all finite positive-weight paths),
2. Nontrivial single-slope pants arrows and `dim Harm_n = n + 1` in `char ≠ 2`,
3. Strict persistence of positive-length cocycles on `jetPage K` when a `δ = 1` jet exists,
4. Exact cohomology survival of the 16-state unlink unit class in `unitCube` and exact
   `a = b` pants-cocycle characterization in `cBcC`. -/
structure FourHoledStructuralContrast (K : Type) [CommRing K] : Prop where
  /-- (i) No degree-`(0, 1)` pants arrow joins positive-weight labels on distinct slopes. -/
  slopeSeparation : ∀ {L L' : Label (Puncture → ℕ)},
    L.weight ≠ 0 → L'.weight ≠ 0 → L.slope ≠ L'.slope → ¬ PantsArrow L L'
  /-- (i') No finite chain of positive-weight pants arrows changes the essential slope. -/
  slopePathSeparation : ∀ {L L' : Label (Puncture → ℕ)},
    L.slope ≠ L'.slope → ¬ Relation.ReflTransGen PosPantsArrow L L'
  /-- (ii) Single-slope pants algebra & Frobenius harmonic-rank package. -/
  pantsFrob : PantsFrobPackage K
  /-- (iii) Persistence of positive-length cocycles with a `δ = 1` jet. -/
  jetPersistence : JetPersistencePackage K
  /-- (iv) Exact cohomology survival of the 16-state unlink unit class & `c_B ⊗ c_C` pants. -/
  unitClassCube : UnitClassCubePackage K

/-- Construction of `FourHoledStructuralContrast K` given `[IsDomain K]` and `h2 : (2 : K) ≠ 0`. -/
theorem fourHoledStructuralContrast (K : Type) [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0) :
    FourHoledStructuralContrast K where
  slopeSeparation := not_pantsArrow_of_slope_ne
  slopePathSeparation := not_posPantsArrow_path_of_slope_ne
  pantsFrob := pantsFrobPackage K h2
  jetPersistence := jetPersistencePackage K
  unitClassCube := unitClassCubePackage K h2

/-- **Master four-holed sphere page-trace assembly**: simultaneously bundles
1. all-`n` Farey-pass positivity & slot-class recursion in `Skein D`,
2. unified half-twist and full-twist `TraceHeart` support and opposite-node vanishing,
3. the four-way Frobenius / PantsQuiver / FirstPage / UnitClassCube structural contrast over
   an integral domain `K` with `2 ≠ 0`. -/
structure FourHoledPageTraceMasterPackage {R : Type} [CommRing R] (D : SkeinData R)
    {P : Type} (H : TraceHeart P) (K : Type) [CommRing K] : Prop where
  /-- Deliverable 1: all-`n` Farey-pass positivity and slot-class shift formulas. -/
  fareyPasses : FareyPassPackage D
  /-- Deliverable 2 (monodromy side): unified `σ`/`τ` trace support & node vanishing. -/
  monodromySupport : MappingTorusMonodromyPackage H
  /-- Deliverable 3: four-way structural contrast across PantsQuiver, Frob, FirstPage, Cube. -/
  structuralContrast : FourHoledStructuralContrast K

/-- Construction of `FourHoledPageTraceMasterPackage D H K` given `D : SkeinData R`,
`H : TraceHeart P`, `[IsDomain K]`, and `h2 : (2 : K) ≠ 0`. -/
theorem fourHoledPageTraceMasterPackage {R : Type} [CommRing R] (D : SkeinData R)
    {P : Type} (H : TraceHeart P) (K : Type) [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0) :
    FourHoledPageTraceMasterPackage D H K where
  fareyPasses := fareyPassPackage D
  monodromySupport := mappingTorusMonodromyPackage H
  structuralContrast := fourHoledStructuralContrast K h2

end StructuralSynthesis

end ExoticS4.PageTrace.Assembly
