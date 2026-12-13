module

public import ExoticS4.Paper.PageEstimate.Interfaces
public import ExoticS4.Paper.PageEstimate.Braid
public import ExoticS4.Paper.PageEstimate.Framing
public import ExoticS4.Paper.PageEstimate.ElementaryBound
public import ExoticS4.Paper.PageEstimate.UpperSeries
public import ExoticS4.Paper.PageEstimate.UpperTruncation
public import ExoticS4.Paper.PageEstimate.Support
public import ExoticS4.Paper.PageEstimate.SupportDerivation
public import ExoticS4.Paper.PageEstimate.TestModel
public import ExoticS4.Paper.PageEstimate.TestSupport
public import ExoticS4.Paper.PageEstimate.TestedShift
public import ExoticS4.Paper.PageEstimate.RegularModule
public import ExoticS4.Paper.PageEstimate.ResidueModule
public import ExoticS4.Paper.PageEstimate.Results

/-!
# Page-Estimate Support, Truncation, and Theorem 11.1 Assembly (Paper X, Thm 11.1 & §§11.2–11.6)

This assembly combines 14 core support, truncation, framing, shift, and test-module files of
`ExoticS4/Paper/PageEstimate/` (`Interfaces`, `Braid`, `Framing`, `ElementaryBound`,
`UpperSeries`, `UpperTruncation`, `Support`, `SupportDerivation`, `TestModel`, `TestSupport`,
`TestedShift`, `RegularModule`, `ResidueModule`, `Results`) into five packages:

1. **Section 1 — Page-Estimate Interfaces, Braid & Framing Certificates & Elementary Bounds:**
   Bridges the combinatorial pillowcase braid and marking certificates (`Braid`) with signed
   normal-rotation framing calculus, angular slopes, longitudinal parity, and the `ReductionBound`
   monoid (`Framing`), establishes an explicit bijection `SwitchCase ≃ Closures` proving exact
   numerical agreement between `Framing.switchBound` and `SupportDerivation.Closures`, and
   unifies cleaved polygon bar bounds, first-jet transfer (`Interfaces`), and width-zero
   `FreeRetract` / `UpperFreeRetract` certificates (`ElementaryBound`) into
   `BraidFramingElementaryPackage`.
2. **Section 2 — Upper-Series Homological Truncation Package:**
   Develops sharp bidegree exactness and transition-map injectivity for good upper truncations
   (`UpperTruncation`), proves monadic `bind`, `translate`, and `UpperTruncation`-compatibility
   for `UpperSeries`, bridges local nilpotence (`TestSupport` & `SupportDerivation.Sweep`) with
   cone upper bounds, and packages the nonpositive-model truncation tower into
   `UpperTruncationSeriesPackage`.
3. **Section 3 — Support, Support Derivation, Test Model, Test Support & Tested Shift Package:**
   Develops the full `TestedShift` calculus (reflexivity, `CohGE`/`CohHLE` transport, retract
   embeddings from `ElementaryBound`, filtration bidegree detection from `TestSupport`, and
   shifted-simple/series closure), generalizes lift-uniform raising and comparison arguments
   (`Support`, `Interfaces`) to arbitrary thresholds and crossing-sum growth, proves equivalence
   and invariance of `PageTestGeometry.Label.Relift` (`TestModel`), and assembles the full
   `SupportInputs → PageTestModel → HasRelativeBound 0` pipeline (`SupportDerivation`,
   `TestModel`) into `SupportDerivationTestPackage`.
4. **Section 4 — Regular & Residue Test Modules and Page-Estimate Results Package:**
   Constructs character augmentations and residue test modules directly on nonpositive models
   (`ResidueModule`, `UpperTruncation`), proves their `CohGE 0`, `CohHLE 0`, and truncation
   invariance, connects `Results.page_estimate` and `Results.localized_page_estimate` with
   regular freeness, unit-action nonvanishing, and cell-resolution bounds (`RegularModule`),
   and establishes both ordinary and final-localization residue-fiber nonvanishing for the
   empty filling `k_O` in `RegularResidueResultsPackage`.
5. **Section 5 — Combined Page-Estimate Support & Truncation Assembly:**
   Combines the 14 `Paper.PageEstimate` modules into `PageEstimateMasterCertificate`, a
   conditional `PageEstimateFromSupportInputs` construction taking `SupportInputs` and
   `CellResolution`, and combined theorems for Theorem X:11.1, Theorem X:11.1_f, §§11.2–11.6,
   and Theorem X:13.1 given those inputs.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.PageEstimate.PageEstimateSupportTruncationAssembly

open DGCat Strict PageCalculation
open scoped TensorProduct

/-! ## Section 1: Page-Estimate Interfaces, Braid & Framing Certificates & Elementary Bounds -/

section BraidFramingElementary

/-! ### 1.1 Pillowcase Braid Word, Marking Winding, and Group-Transport Algebra -/

/-- The winding of the empty edge word is zero. -/
theorem wordWinding_nil : wordWinding [] = 0 := rfl

/-- Marking winding is additive under word concatenation. -/
theorem wordWinding_append (w₁ w₂ : List (Edge × Bool)) :
    wordWinding (w₁ ++ w₂) = wordWinding w₁ + wordWinding w₂ := by
  simp only [wordWinding, List.map_append, List.sum_append]

/-- Every edge word has zero marking winding under the constant marking. -/
theorem wordWinding_eq_zero (w : List (Edge × Bool)) : wordWinding w = 0 := by
  induction w with
  | nil => rfl
  | cons e t ih =>
    cases e with
    | mk edge dir =>
      cases dir <;> simp [wordWinding, markingWinding] at ih ⊢

/-- Each of the four individual pillowcase meridians has zero marking winding. -/
theorem meridian_marking_zero (c : Chord) : wordWinding (meridian c) = 0 :=
  wordWinding_eq_zero (meridian c)

/-- In any group target realizing the six oriented edges, the fourth meridian `I` is the
inverse of the product of the first three meridians `A * B0 * H`. -/
theorem four_meridians_eq_inv_I {G : Type*} [Group G] (f : FreeGroup Edge →* G) :
    f (FreeGroup.mk (meridian .I)) =
      (f (FreeGroup.mk (meridian .A)) * f (FreeGroup.mk (meridian .B0)) *
        f (FreeGroup.mk (meridian .H)))⁻¹ :=
  eq_inv_of_mul_eq_one_right (four_meridians f)

/-- Cyclic permutation of the four-meridian relation starting at `B0`. -/
theorem four_meridians_cyclic_B0 {G : Type*} [Group G] (f : FreeGroup Edge →* G) :
    f (FreeGroup.mk (meridian .B0)) * f (FreeGroup.mk (meridian .H)) *
      f (FreeGroup.mk (meridian .I)) * f (FreeGroup.mk (meridian .A)) = 1 := by
  have h := four_meridians f
  calc
    f (FreeGroup.mk (meridian .B0)) * f (FreeGroup.mk (meridian .H)) *
        f (FreeGroup.mk (meridian .I)) * f (FreeGroup.mk (meridian .A))
      = (f (FreeGroup.mk (meridian .A)))⁻¹ *
          (f (FreeGroup.mk (meridian .A)) * f (FreeGroup.mk (meridian .B0)) *
            f (FreeGroup.mk (meridian .H)) * f (FreeGroup.mk (meridian .I))) *
          f (FreeGroup.mk (meridian .A)) := by group
    _ = (f (FreeGroup.mk (meridian .A)))⁻¹ * 1 * f (FreeGroup.mk (meridian .A)) := by rw [h]
    _ = 1 := by group

/-- Cyclic permutation of the four-meridian relation starting at `H`. -/
theorem four_meridians_cyclic_H {G : Type*} [Group G] (f : FreeGroup Edge →* G) :
    f (FreeGroup.mk (meridian .H)) * f (FreeGroup.mk (meridian .I)) *
      f (FreeGroup.mk (meridian .A)) * f (FreeGroup.mk (meridian .B0)) = 1 := by
  have h := four_meridians_cyclic_B0 f
  calc
    f (FreeGroup.mk (meridian .H)) * f (FreeGroup.mk (meridian .I)) *
        f (FreeGroup.mk (meridian .A)) * f (FreeGroup.mk (meridian .B0))
      = (f (FreeGroup.mk (meridian .B0)))⁻¹ *
          (f (FreeGroup.mk (meridian .B0)) * f (FreeGroup.mk (meridian .H)) *
            f (FreeGroup.mk (meridian .I)) * f (FreeGroup.mk (meridian .A))) *
          f (FreeGroup.mk (meridian .B0)) := by group
    _ = (f (FreeGroup.mk (meridian .B0)))⁻¹ * 1 * f (FreeGroup.mk (meridian .B0)) := by rw [h]
    _ = 1 := by group

/-- Cyclic permutation of the four-meridian relation starting at `I`. -/
theorem four_meridians_cyclic_I {G : Type*} [Group G] (f : FreeGroup Edge →* G) :
    f (FreeGroup.mk (meridian .I)) * f (FreeGroup.mk (meridian .A)) *
      f (FreeGroup.mk (meridian .B0)) * f (FreeGroup.mk (meridian .H)) = 1 := by
  have h := four_meridians_cyclic_H f
  calc
    f (FreeGroup.mk (meridian .I)) * f (FreeGroup.mk (meridian .A)) *
        f (FreeGroup.mk (meridian .B0)) * f (FreeGroup.mk (meridian .H))
      = (f (FreeGroup.mk (meridian .H)))⁻¹ *
          (f (FreeGroup.mk (meridian .H)) * f (FreeGroup.mk (meridian .I)) *
            f (FreeGroup.mk (meridian .A)) * f (FreeGroup.mk (meridian .B0))) *
          f (FreeGroup.mk (meridian .H)) := by group
    _ = (f (FreeGroup.mk (meridian .H)))⁻¹ * 1 * f (FreeGroup.mk (meridian .H)) := by rw [h]
    _ = 1 := by group

/-- Conjugating a realization of the six oriented edges by any group element preserves the
four-meridian identity. -/
theorem four_meridians_conj {G : Type*} [Group G] (f : FreeGroup Edge →* G) (g : G) :
    (g * f (FreeGroup.mk (meridian .A)) * g⁻¹) *
      (g * f (FreeGroup.mk (meridian .B0)) * g⁻¹) *
      (g * f (FreeGroup.mk (meridian .H)) * g⁻¹) *
      (g * f (FreeGroup.mk (meridian .I)) * g⁻¹) = 1 := by
  have h := four_meridians f
  calc
    (g * f (FreeGroup.mk (meridian .A)) * g⁻¹) *
        (g * f (FreeGroup.mk (meridian .B0)) * g⁻¹) *
        (g * f (FreeGroup.mk (meridian .H)) * g⁻¹) *
        (g * f (FreeGroup.mk (meridian .I)) * g⁻¹)
      = g * (f (FreeGroup.mk (meridian .A)) * f (FreeGroup.mk (meridian .B0)) *
          f (FreeGroup.mk (meridian .H)) * f (FreeGroup.mk (meridian .I))) * g⁻¹ := by group
    _ = g * 1 * g⁻¹ := by rw [h]
    _ = 1 := by group

/-- The two vertical chords `A` and `B0` have opposite displacements in the node rectangle. -/
theorem displacement_A_add_B0 :
    (displacement .A).1 + (displacement .B0).1 = 0 ∧
      (displacement .A).2 + (displacement .B0).2 = 0 := by
  decide

/-- The two slanted chords `H` and `I` share horizontal displacement `2` and have opposite
vertical displacements. -/
theorem displacement_H_I_symm :
    (displacement .H).1 = (displacement .I).1 ∧
      (displacement .H).2 + (displacement .I).2 = 0 := by
  decide

/-- The four pillowcase branch midpoints have exact odd vertical quarter-period coordinates
and even horizontal quarter-period coordinates. -/
theorem midpointQuarter_parity (c : Chord) :
    (midpointQuarter c).1 % 2 = 0 ∧ (midpointQuarter c).2 % 2 = 1 := by
  cases c <;> decide

/-- Explicit quarter-period residues of the four branch midpoints modulo `4`, witnessing
pairwise distinctness on the pillowcase torus `(ℤ / 4ℤ)²`. -/
theorem midpointQuarter_mod4_table :
    [(midpointQuarter .A).1 % 4, (midpointQuarter .A).2 % 4,
     (midpointQuarter .B0).1 % 4, (midpointQuarter .B0).2 % 4,
     (midpointQuarter .H).1 % 4, (midpointQuarter .H).2 % 4,
     (midpointQuarter .I).1 % 4, (midpointQuarter .I).2 % 4] =
      [0, 1, 0, 3, 2, 3, 2, 1] := by
  decide

/-! ### 1.2 Angular Slopes, Filling-Slope Parity, and Normal-Rotation Framing Ledger -/

/-- In both the full-turn and half-turn pieces, the projected angular displacement of chord `H`
strictly exceeds that of chord `I`. -/
theorem angularTwice_I_lt_H (p : Piece) : angularTwice p .I < angularTwice p .H := by
  cases p <;> decide

/-- Exact parity of `angularTwice`: odd on the full-turn piece, even on the half-turn piece. -/
theorem angularTwice_parity (p : Piece) (c : Chord) :
    angularTwice p c % 2 = match p with | .fullTurn => 1 | .halfTurn => 0 := by
  cases p <;> cases c <;> decide

/-- Additivity of the full-turn filling-slope coordinate transformation. -/
theorem fillingSlope_add (f₁ q₁ f₂ q₂ : ℤ) :
    fillingSlope (f₁ + f₂) (q₁ + q₂) =
      ((fillingSlope f₁ q₁).1 + (fillingSlope f₂ q₂).1,
       (fillingSlope f₁ q₁).2 + (fillingSlope f₂ q₂).2) := by
  simp only [fillingSlope, Prod.mk.injEq, and_true]
  ring

/-- The longitudinal parity of `fillingSlope fiber q` depends solely on the parity of `q`. -/
theorem fillingSlope_longitude_mod2 (fiber q : ℤ) :
    (fillingSlope fiber q).1 % 2 = (-q) % 2 := by
  change (2 * fiber - q) % 2 = (-q) % 2
  omega

/-- Longitudinal parity of `fillingSlope fiber q` is odd if and only if `q` is odd. -/
theorem fillingSlope_longitude_odd_iff (fiber q : ℤ) :
    (fillingSlope fiber q).1 % 2 = 1 ↔ q % 2 = 1 := by
  change (2 * fiber - q) % 2 = 1 ↔ q % 2 = 1
  omega

/-- Combining `Framing.useQ` (`chosen_core_odd`) with `Framing.fillingSlope`: choosing the
`q`-peripheral precisely when `qCount` is even guarantees odd longitudinal parity for every
regular-fiber winding `fiber`. -/
theorem chosen_core_fillingSlope_odd (fiber : ℤ) (qCount : ℕ) :
    (fillingSlope fiber (qCount + if useQ qCount then 1 else 0 : ℕ)).1 % 2 = 1 := by
  rw [fillingSlope_longitude_odd_iff]
  have h := chosen_core_odd qCount
  omega

/-- Half-turn normal rotation count on the empty trace is zero. -/
theorem normalHalfTurns_nil : normalHalfTurns [] = 0 := rfl

/-- Half-turn normal rotation count is additive under trace concatenation. -/
theorem normalHalfTurns_append (t₁ t₂ : List NormalRotation) :
    normalHalfTurns (t₁ ++ t₂) = normalHalfTurns t₁ + normalHalfTurns t₂ := by
  simp only [normalHalfTurns, List.map_append, List.sum_append]

/-- Reversing the normal-plane orientation on every joint negates `normalHalfTurns`. -/
theorem normalHalfTurns_neg_orientation (t : List NormalRotation) :
    normalHalfTurns (t.map fun r => ⟨r.angle, -r.orientation⟩) = -normalHalfTurns t := by
  induction t with
  | nil => rfl
  | cons r tl ih =>
    simp only [normalHalfTurns, List.map_cons, List.sum_cons] at ih ⊢
    linarith

/-- For integral (even half-turn) traces, `framingDelta` is additive under concatenation. -/
theorem framingDelta_append_of_even {t₁ t₂ : List NormalRotation}
    (h₁ : normalHalfTurns t₁ % 2 = 0) (h₂ : normalHalfTurns t₂ % 2 = 0) :
    framingDelta (t₁ ++ t₂) = framingDelta t₁ + framingDelta t₂ := by
  unfold framingDelta
  rw [normalHalfTurns_append]
  omega

/-- Exact framing cancellation between `lowerI` (`δ = -1`) and `middleHoop` (`δ = +1`)
in the surviving hoop row `atHWithHoop`. -/
theorem framingDelta_lowerI_middleHoop_cancel :
    framingDelta (closureTrace .lowerI ++ closureTrace .middleHoop) = 0 := by
  rw [framingDelta_append_of_even (traces_integral .lowerI) (traces_integral .middleHoop)]
  decide

/-! ### 1.3 `ReductionBound` Commutative Monoid and Exact Bridge `SwitchCase ≃ Closures` -/

/-- Associativity of `ReductionBound.add`. -/
theorem ReductionBound.add_assoc (a b c : ReductionBound) :
    (a.add b).add c = a.add (b.add c) := by
  cases a <;> cases b <;> cases c <;> simp [ReductionBound.add, _root_.add_assoc]

/-- Commutativity of `ReductionBound.add`. -/
theorem ReductionBound.add_comm (a b : ReductionBound) :
    a.add b = b.add a := by
  cases a <;> cases b <;> simp [ReductionBound.add, _root_.add_comm]

/-- Left identity `.finite 0` for `ReductionBound.add`. -/
theorem ReductionBound.zero_add (a : ReductionBound) :
    (ReductionBound.finite 0).add a = a := by
  cases a <;> simp [ReductionBound.add]

/-- Right identity `.finite 0` for `ReductionBound.add`. -/
theorem ReductionBound.add_zero (a : ReductionBound) :
    a.add (.finite 0) = a := by
  cases a <;> simp [ReductionBound.add]

/-- Left absorption of `.killed` under `ReductionBound.add`. -/
theorem ReductionBound.killed_add (a : ReductionBound) :
    ReductionBound.killed.add a = .killed := by
  cases a <;> rfl

/-- Right absorption of `.killed` under `ReductionBound.add`. -/
theorem ReductionBound.add_killed (a : ReductionBound) :
    a.add .killed = .killed := by
  cases a <;> rfl

/-- Nonnegativity of `ReductionBound` is closed under `ReductionBound.add`. -/
theorem ReductionBound.nonnegative_add {a b : ReductionBound}
    (ha : a.nonnegative) (hb : b.nonnegative) : (a.add b).nonnegative := by
  cases a with
  | killed => simp [ReductionBound.add, ReductionBound.nonnegative]
  | finite x =>
    cases b with
    | killed => simp [ReductionBound.add, ReductionBound.nonnegative]
    | finite y =>
      simp only [ReductionBound.add, ReductionBound.nonnegative] at ha hb ⊢
      omega

/-- Explicit map from `Framing.SwitchCase` to `SupportDerivation.Closures`. -/
def switchCaseToClosures : SwitchCase → Closures
  | .atI => .lowerI_upperI
  | .atH => .lowerH_upperH
  | .atHWithHoop => .lowerI_hoop_upperH

/-- Inverse map from `SupportDerivation.Closures` to `Framing.SwitchCase`. -/
def closuresToSwitchCase : Closures → SwitchCase
  | .lowerI_upperI => .atI
  | .lowerH_upperH => .atH
  | .lowerI_hoop_upperH => .atHWithHoop

/-- Left inverse witnessing `SwitchCase ≃ Closures`. -/
theorem closuresToSwitchCase_left_inv (sc : SwitchCase) :
    closuresToSwitchCase (switchCaseToClosures sc) = sc := by
  cases sc <;> rfl

/-- Right inverse witnessing `SwitchCase ≃ Closures`. -/
theorem closuresToSwitchCase_right_inv (r : Closures) :
    switchCaseToClosures (closuresToSwitchCase r) = r := by
  cases r <;> rfl

/-- **Exact bridge between `Framing.switchBound` and `SupportDerivation.Closures`**:
for every piece `p : Piece` and every switch case `sc : SwitchCase`, the framing ledger's
`switchBound p sc` is `.killed` if and only if the corresponding row `r = switchCaseToClosures sc`
is `cored`, and otherwise equals `.finite (1 + r.outside)`. -/
theorem switchBound_eq_closures (p : Piece) (sc : SwitchCase) :
    switchBound p sc =
      if (switchCaseToClosures sc).cored then .killed
      else .finite (1 + (switchCaseToClosures sc).outside) := by
  cases p <;> cases sc <;> decide

/-- `switchBound` is independent of the choice of piece (`fullTurn` vs `halfTurn`). -/
theorem switchBound_piece_indep (p₁ p₂ : Piece) (sc : SwitchCase) :
    switchBound p₁ sc = switchBound p₂ sc := by
  cases p₁ <;> cases p₂ <;> cases sc <;> decide

/-- The finite-row total `1 + r.outside` in `SupportDerivation.Closures` agrees with the
`ReductionBound.nonnegative` certificate of `Framing.switches_nonnegative`. -/
theorem closures_total_and_switchBound_nonnegative (p : Piece) (r : Closures) :
    (switchBound p (closuresToSwitchCase r)).nonnegative ∧
      (r.cored = true ∨ 1 + r.outside = 0) :=
  ⟨switches_nonnegative p (closuresToSwitchCase r), by
    rcases r.total with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)⟩

/-- Sensitivity theorem on actual normal-rotation traces (X l.7192–7198): appending one extra
positive twist `[⟨1, 1⟩, ⟨-1, -1⟩]` to `closureTrace .lowerI` makes the combined framing shift
of the hoop row strictly negative, directly realizing `Framing.one_extra_twist_fails`. -/
theorem extra_positive_twist_lowerI_negative :
    1 + (-1) + framingDelta (closureTrace .lowerI ++ [⟨1, 1⟩, ⟨-1, -1⟩]) +
      framingDelta (closureTrace .middleHoop) + framingDelta (closureTrace .upperH) < 0 := by
  have _ := one_extra_twist_fails
  decide

/-! ### 1.4 Cleaved Polygon Bounds, First-Jet Transfer, and Elementary `FreeRetract` Algebra -/

variable {k : Type} [Field k]

/-- Descent of any lower diagonal bound `d` along a `CleavedPolygonModel` comparison span. -/
theorem CleavedPolygonModel.cohGE_of_bar {R J : DGCat k} {N : R.RightModule}
    {cable : J.LeftModule} {legVac : J.Obj} (C : CleavedPolygonModel N cable legVac) {d : ℤ}
    (hbar : ∀ r, ((Handles.cleavedCable C.polygon C.handle cable).obj r legVac).CohGE d) :
    N.CohGE d :=
  fun r => GComplex.CohGE.of_quasiIsomorphic
    ⟨C.comparison.obj r, C.toBar.app r, C.toN.app r, C.toBar_quasiIso r, C.toN_quasiIso r⟩
    (hbar r)

/-- Monotonicity of the cleaved bar bound to any `d ≤ 0`. -/
theorem CleavedBarBound.cohGE_of_nonpos {R J : DGCat k} {N : R.RightModule}
    {cable : J.LeftModule} {legVac : J.Obj} {C : CleavedPolygonModel N cable legVac}
    (B : CleavedBarBound C) {d : ℤ} (hd : d ≤ 0) : N.CohGE d :=
  fun r => (B.cohGE r).mono hd

/-- Monotonicity of `transfer_relative_bound` to any lower threshold `d' ≤ d`. -/
theorem transfer_relative_bound_mono {C D : DGCat k} (F : DGFunctor C D)
    (V : C.LeftModule) (W : D.LeftModule) {d d' : ℤ} (hd : d' ≤ d)
    (comparison : ∀ T : D.RightModule, GComplex.QuasiIsomorphic
      (barTensor (F.restrictRight T) V) (barTensor T W))
    (bound : V.HasRelativeBound d) : W.HasRelativeBound d' :=
  fun T hT => (transfer_relative_bound F V W d comparison bound T hT).mono hd

/-- Composition of two first-jet relative-bound transfers along dg functors `F : C → D` and
`G : D → E`. -/
theorem transfer_relative_bound_comp {C D E : DGCat k}
    (F : DGFunctor C D) (G : DGFunctor D E)
    (U : C.LeftModule) (V : D.LeftModule) (W : E.LeftModule) (d : ℤ)
    (compF : ∀ T : D.RightModule, GComplex.QuasiIsomorphic
      (barTensor (F.restrictRight T) U) (barTensor T V))
    (compG : ∀ T : E.RightModule, GComplex.QuasiIsomorphic
      (barTensor (G.restrictRight T) V) (barTensor T W))
    (bound : U.HasRelativeBound d) : W.HasRelativeBound d :=
  transfer_relative_bound G V W d compG (transfer_relative_bound F U V d compF bound)

/-- Monotonicity of `ShiftedFree` in the lower shift threshold. -/
theorem ShiftedFree.mono {R : DGCat k} {pt : R.Obj} {m n : ℤ} (hmn : m ≤ n)
    {M : R.LeftModule} (h : ShiftedFree pt n M) : ShiftedFree pt m M := by
  obtain ⟨a, b, hab, rfl⟩ := h
  exact ⟨a, b, le_trans hmn hab, rfl⟩

/-- Monotonicity of `ShiftedFreeUpper` in the upper homological shift bound. -/
theorem ShiftedFreeUpper.mono {R : DGCat k} {pt : R.Obj} {i j : ℤ} (hij : i ≤ j)
    {M : R.LeftModule} (h : ShiftedFreeUpper pt i M) : ShiftedFreeUpper pt j M := by
  obtain ⟨a, b, ha, rfl⟩ := h
  exact ⟨a, b, le_trans ha hij, rfl⟩

/-- Any left module built directly as a `Series (ShiftedFree pt) n` is a `FreeRetract pt n`. -/
theorem FreeRetract.of_series {R : DGCat k} {pt : R.Obj} {n : ℤ} {M : R.LeftModule}
    (h : Series (ShiftedFree pt) n M) : FreeRetract pt n M :=
  ⟨M, LeftModule.Hom.id M, LeftModule.Hom.id M,
    fun _ => GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id, h⟩

/-- Every shifted Yoneda module `(R.yoneda pt).bishift a b` with `n ≤ a + b` is a
`FreeRetract pt n`. -/
theorem FreeRetract.of_yoneda {R : DGCat k} (pt : R.Obj) {n a b : ℤ} (h : n ≤ a + b) :
    FreeRetract pt n ((R.yoneda pt).bishift a b) :=
  FreeRetract.of_series (.base ⟨a, b, h, rfl⟩)

/-- Monotonicity of `FreeRetract` in the lower shift bound `m ≤ n`. -/
theorem FreeRetract.mono {R : DGCat k} {pt : R.Obj} {m n : ℤ} (hmn : m ≤ n)
    {M : R.LeftModule} (h : FreeRetract pt n M) : FreeRetract pt m M := by
  obtain ⟨F, i, r, hri, hF⟩ := h
  exact ⟨F, i, r, hri, hF.mono hmn⟩

/-- Mutual objectwise quasi-isomorphisms preserve `FreeRetract`. -/
theorem FreeRetract.of_mutual_quasiIso {R : DGCat k} {pt : R.Obj} {n : ℤ} {M N : R.LeftModule}
    (φ : M.Hom N) (ψ : N.Hom M) (hφ : ∀ c, (φ.app c).QuasiIso) (hψ : ∀ c, (ψ.app c).QuasiIso)
    (hN : FreeRetract pt n N) : FreeRetract pt n M := by
  obtain ⟨F, i, r, hri, hF⟩ := hN
  refine ⟨F, i.comp φ, ψ.comp r, fun c => ?_, hF⟩
  have hcomp : (((ψ.comp r).comp (i.comp φ)).app c).mapH =
      (ψ.app c).mapH ∘ₗ ((r.comp i).app c).mapH ∘ₗ (φ.app c).mapH := by
    refine LinearMap.ext fun ξ => ?_
    change ((ψ.app c).comp ((r.comp i).app c |>.comp (φ.app c))).mapH ξ = _
    rw [GComplex.Hom.mapH_comp, GComplex.Hom.mapH_comp]
    rfl
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rw [hcomp, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply] at hxy
    exact (hφ c).1 ((hri c).1 ((hψ c).1 hxy))
  · intro z
    obtain ⟨w, hw⟩ := (hψ c).2 z
    obtain ⟨u, hu⟩ := (hri c).2 w
    obtain ⟨x, hx⟩ := (hφ c).2 u
    refine ⟨x, ?_⟩
    rw [hcomp, LinearMap.comp_apply, LinearMap.comp_apply, hx, hu, hw]

/-- **Bridge `ElementaryBound` ↔ `HasRelativeBound`**: every `FreeRetract pt n M` has relative
bound `n` against all connective right test modules. -/
theorem FreeRetract.hasRelativeBound {R : DGCat k} {pt : R.Obj} {n : ℤ} {M : R.LeftModule}
    (h : FreeRetract pt n M) : M.HasRelativeBound n :=
  fun _ hT => h.cohGE hT

/-- Any retract (up to objectwise quasi-isomorphism) of a module with relative bound `n` also
has relative bound `n`. -/
theorem hasRelativeBound_of_retract {R : DGCat k} {n : ℤ} {M N : R.LeftModule}
    (i : M.Hom N) (r : N.Hom M) (hri : ∀ c, ((r.comp i).app c).QuasiIso)
    (hN : N.HasRelativeBound n) : M.HasRelativeBound n :=
  fun T hT => GComplex.CohGE.of_injective _ (barMap_mapH_injective_of_retract T i r hri) (hN T hT)

/-- Any module built as an `UpperSeries (ShiftedFreeUpper pt) i` is an `UpperFreeRetract pt i`. -/
theorem UpperFreeRetract.of_series {R : DGCat k} {pt : R.Obj} {i : ℤ} {M : R.LeftModule}
    (h : UpperSeries (ShiftedFreeUpper pt) i M) : UpperFreeRetract pt i M :=
  ⟨M, LeftModule.Hom.id M, LeftModule.Hom.id M,
    fun _ => GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id, h⟩

/-- Every shifted Yoneda module `(R.yoneda pt).bishift a b` with `a ≤ i` is an
`UpperFreeRetract pt i`. -/
theorem UpperFreeRetract.of_yoneda {R : DGCat k} (pt : R.Obj) {i a b : ℤ} (h : a ≤ i) :
    UpperFreeRetract pt i ((R.yoneda pt).bishift a b) :=
  UpperFreeRetract.of_series (.base ⟨a, b, h, rfl⟩)

/-- An acyclic module is an `UpperFreeRetract pt i` for every upper shift `i`. -/
theorem UpperFreeRetract.of_acyclic {R : DGCat k} (pt : R.Obj) (i : ℤ) {M : R.LeftModule}
    (h : ∀ c, (M.obj c).Acyclic) : UpperFreeRetract pt i M :=
  UpperFreeRetract.of_series (.zero h)

/-- Monotonicity of `UpperFreeRetract` in the upper shift bound `i ≤ j`. -/
theorem UpperFreeRetract.mono {R : DGCat k} {pt : R.Obj} {i j : ℤ} (hij : i ≤ j)
    {M : R.LeftModule} (h : UpperFreeRetract pt i M) : UpperFreeRetract pt j M := by
  obtain ⟨F, ι, r, hri, hF⟩ := h
  exact ⟨F, ι, r, hri, hF.mono hij⟩

/-- Mutual objectwise quasi-isomorphisms preserve `UpperFreeRetract`. -/
theorem UpperFreeRetract.of_mutual_quasiIso {R : DGCat k} {pt : R.Obj} {i : ℤ}
    {M N : R.LeftModule} (φ : M.Hom N) (ψ : N.Hom M)
    (hφ : ∀ c, (φ.app c).QuasiIso) (hψ : ∀ c, (ψ.app c).QuasiIso)
    (hN : UpperFreeRetract pt i N) : UpperFreeRetract pt i M := by
  obtain ⟨F, ι, r, hri, hF⟩ := hN
  refine ⟨F, ι.comp φ, ψ.comp r, fun c => ?_, hF⟩
  have hcomp : (((ψ.comp r).comp (ι.comp φ)).app c).mapH =
      (ψ.app c).mapH ∘ₗ ((r.comp ι).app c).mapH ∘ₗ (φ.app c).mapH := by
    refine LinearMap.ext fun ξ => ?_
    change ((ψ.app c).comp ((r.comp ι).app c |>.comp (φ.app c))).mapH ξ = _
    rw [GComplex.Hom.mapH_comp, GComplex.Hom.mapH_comp]
    rfl
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rw [hcomp, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply] at hxy
    exact (hφ c).1 ((hri c).1 ((hψ c).1 hxy))
  · intro z
    obtain ⟨w, hw⟩ := (hψ c).2 z
    obtain ⟨u, hu⟩ := (hri c).2 w
    obtain ⟨x, hx⟩ := (hφ c).2 u
    refine ⟨x, ?_⟩
    rw [hcomp, LinearMap.comp_apply, LinearMap.comp_apply, hx, hu, hw]

/-- Joint elementary width-zero certificate (Lemma X:11.3(1) + Lemma X:11.3(2) base case):
bundles both lower diagonal control `FreeRetract pt n M` and upper homological control
`UpperFreeRetract pt i M`. -/
structure ElementaryWidthZeroCert {R : DGCat k} (pt : R.Obj) (n i : ℤ) (M : R.LeftModule) :
    Prop where
  /-- Lower diagonal retract decomposition (`δ ≥ n`). -/
  lower : FreeRetract pt n M
  /-- Upper homological retract decomposition (`h ≤ u + i`). -/
  upper : UpperFreeRetract pt i M

/-- Every shifted Yoneda module satisfies the joint elementary width-zero certificate at
`(a + b, a)`. -/
theorem ElementaryWidthZeroCert.of_yoneda {R : DGCat k} (pt : R.Obj) (a b : ℤ) :
    ElementaryWidthZeroCert pt (a + b) a ((R.yoneda pt).bishift a b) :=
  ⟨FreeRetract.of_yoneda pt le_rfl, UpperFreeRetract.of_yoneda pt le_rfl⟩

/-- Every acyclic module (the bare exceptional-core case) satisfies the joint width-zero
certificate at every `(n, i)`. -/
theorem ElementaryWidthZeroCert.of_acyclic {R : DGCat k} (pt : R.Obj) (n i : ℤ)
    {M : R.LeftModule} (h : ∀ c, (M.obj c).Acyclic) :
    ElementaryWidthZeroCert pt n i M :=
  ⟨FreeRetract.of_acyclic pt n h, UpperFreeRetract.of_acyclic pt i h⟩

/-- Simultaneous bidegree strip theorem for an `ElementaryWidthZeroCert`: tested against any
connective right module `T` with `(T.obj pt).CohHLE u`, the cohomology of `barTensor T M`
vanishes whenever `h + q < n` OR `u + i < h` (and consequently whenever `q < n - (u + i)`). -/
theorem ElementaryWidthZeroCert.coh_bidegree_strip {R : DGCat k} {pt : R.Obj} {n i u : ℤ}
    {M : R.LeftModule} (cert : ElementaryWidthZeroCert pt n i M)
    {T : R.RightModule} (hT : T.CohGE 0) (hTu : (T.obj pt).CohHLE u) :
    (barTensor T M).CohGE n ∧ (barTensor T M).CohHLE (u + i) ∧
      ∀ h q, q < n - (u + i) → (barTensor T M).Hdeg h q = ⊥ := by
  have hge := cert.lower.cohGE hT
  have hle := cert.upper.cohHLE hTu
  refine ⟨hge, hle, fun h q hq => ?_⟩
  by_cases hh : u + i < h
  · exact hle h q hh
  · exact hge.Hdeg_eq_bot (by omega)

/-- **Section 1 Bundled Package (`BraidFramingElementaryPackage`)**:
unifies the pillowcase braid & marking certificates (`Braid`), the signed normal-rotation
framing ledger and `SwitchCase ↔ Closures` bridge (`Framing` + `SupportDerivation`), a cleaved
polygon bar bound (`Interfaces`), and an elementary width-zero certificate (`ElementaryBound`). -/
structure BraidFramingElementaryPackage {R J : DGCat k} {N : R.RightModule}
    {cable : J.LeftModule} {legVac : J.Obj} (C : CleavedPolygonModel N cable legVac)
    (pt : R.Obj) (n i : ℤ) (M : R.LeftModule) where
  /-- Exhaustive filtration on the cleaved double bar (`Interfaces`). -/
  barBound : CleavedBarBound C
  /-- Joint lower + upper width-zero elementary certificate (`ElementaryBound`). -/
  elementary : ElementaryWidthZeroCert pt n i M

/-- Combined consequences of Section 1: given `P : BraidFramingElementaryPackage C pt n i M`,
yields the pillowcase four-meridian identity, zero marking winding, distinct branch midpoints,
odd chosen-core filling-slope parity, the `SwitchCase ↔ Closures` framing bound agreement, the
polygon module bound `N.CohGE 0`, and the relative/upper strip bounds on `M`. -/
theorem BraidFramingElementaryPackage.consequences {R J : DGCat k} {N : R.RightModule}
    {cable : J.LeftModule} {legVac : J.Obj} {C : CleavedPolygonModel N cable legVac}
    {pt : R.Obj} {n i : ℤ} {M : R.LeftModule}
    (P : BraidFramingElementaryPackage C pt n i M) :
    (FreeGroup.mk boundaryWord = (1 : FreeGroup Edge)) ∧
      (wordWinding boundaryWord = 0) ∧
      (∀ p sc, (switchBound p sc).nonnegative ∧
        switchBound p sc =
          if (switchCaseToClosures sc).cored then .killed
          else .finite (1 + (switchCaseToClosures sc).outside)) ∧
      (∀ fiber qCount,
        (fillingSlope fiber (qCount + if useQ qCount then 1 else 0 : ℕ)).1 % 2 = 1) ∧
      N.CohGE 0 ∧
      M.HasRelativeBound n ∧
      (∀ (T : R.RightModule) (u : ℤ), (T.obj pt).CohHLE u →
        (barTensor T M).CohHLE (u + i)) :=
  ⟨boundaryWord_identity, boundaryWord_marking,
    fun p sc => ⟨switches_nonnegative p sc, switchBound_eq_closures p sc⟩,
    chosen_core_fillingSlope_odd,
    P.barBound.cohGE,
    FreeRetract.hasRelativeBound P.elementary.lower,
    fun _ _ hTu => P.elementary.upper.cohHLE hTu⟩

end BraidFramingElementary

/-! ## Section 2: Upper-Series Homological Truncation Package -/

section UpperTruncationSeries

/-! ### 2.1 Sharp Bidegree Exactness and Transition Maps for Good Upper Truncations -/

section CommRingTruncation

variable {k : Type} [CommRing k] (A : GComplex k)

/-- If a bidegree `(h, q)` already vanishes in `A`, it vanishes in every good upper truncation
`A.upperTruncation n`. -/
theorem upperTruncation_Hdeg_eq_bot_of_eq_bot (n h q : ℤ) (hA : A.Hdeg h q = ⊥) :
    (A.upperTruncation n).complex.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  rw [Submodule.mem_bot]
  apply A.upperTruncation_incl_mapH_injective n
  rw [map_zero]
  have hm := (A.upperTruncation n).incl.mapH_mem_Hdeg hξ
  rwa [hA, Submodule.mem_bot] at hm

/-- Below or at the cutoff (`h ≤ n`), a bidegree vanishes in `A.upperTruncation n` if and only
if it vanishes in `A`. -/
theorem upperTruncation_Hdeg_eq_bot_iff_of_le (n : ℤ) {h q : ℤ} (hh : h ≤ n) :
    (A.upperTruncation n).complex.Hdeg h q = ⊥ ↔ A.Hdeg h q = ⊥ := by
  refine ⟨fun hS => ?_, upperTruncation_Hdeg_eq_bot_of_eq_bot A n h q⟩
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨x, hx, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  let x' : (A.upperTruncation n).complex.V :=
    ⟨x, A.mem_upperTruncation_of_closed n hdeg hh hx⟩
  have hx' : (A.upperTruncation n).complex.d x' = 0 := Subtype.ext hx
  have hcls : (A.upperTruncation n).complex.cls x' hx' = 0 := by
    have hm := (A.upperTruncation n).complex.cls_mem_Hdeg hx' hdeg
    rwa [hS, Submodule.mem_bot] at hm
  have hmap := congrArg (A.upperTruncation n).incl.mapH hcls
  rw [GComplex.Hom.mapH_cls, map_zero] at hmap
  exact (Submodule.mem_bot k).2 hmap

/-- Below or at the cutoff, a bidegree is nonzero in `A.upperTruncation n` if and only if it is
nonzero in `A`. -/
theorem upperTruncation_Hdeg_ne_bot_iff_of_le (n : ℤ) {h q : ℤ} (hh : h ≤ n) :
    (A.upperTruncation n).complex.Hdeg h q ≠ ⊥ ↔ A.Hdeg h q ≠ ⊥ :=
  not_congr (upperTruncation_Hdeg_eq_bot_iff_of_le A n hh)

/-- The transition map between nested good upper truncations (`n ≤ m`) is injective on
cohomology. -/
theorem upperTruncation_mapTo_mapH_injective {n m : ℤ} (hnm : n ≤ m) :
    Function.Injective
      ((A.upperTruncation n).mapTo (A.upperTruncation m) (A.upperTruncation_mono hnm)).mapH := by
  intro ξ η hxy
  apply A.upperTruncation_incl_mapH_injective n
  have hcomp :
      (A.upperTruncation m).incl.mapH
        (((A.upperTruncation n).mapTo (A.upperTruncation m)
          (A.upperTruncation_mono hnm)).mapH ξ) =
      (A.upperTruncation m).incl.mapH
        (((A.upperTruncation n).mapTo (A.upperTruncation m)
          (A.upperTruncation_mono hnm)).mapH η) :=
    congrArg (A.upperTruncation m).incl.mapH hxy
  have heq : ∀ ζ, (A.upperTruncation m).incl.mapH
        (((A.upperTruncation n).mapTo (A.upperTruncation m)
          (A.upperTruncation_mono hnm)).mapH ζ) =
      (A.upperTruncation n).incl.mapH ζ := fun ζ => by
    rw [← GComplex.Hom.mapH_comp]
    exact GComplex.Hom.mapH_congr (fun _ => rfl) ζ
  rwa [heq ξ, heq η] at hcomp

/-- If `A` already satisfies `CohHLE n`, then for every `m ≥ n`, the transition map
`A.upperTruncation n → A.upperTruncation m` is a quasi-isomorphism. -/
theorem upperTruncation_mapTo_quasiIso_of_cohHLE {n m : ℤ} (hnm : n ≤ m) (hA : A.CohHLE n) :
    ((A.upperTruncation n).mapTo (A.upperTruncation m)
      (A.upperTruncation_mono hnm)).QuasiIso := by
  refine ⟨upperTruncation_mapTo_mapH_injective A hnm, ?_⟩
  intro η
  have hqn := A.upperTruncation_incl_quasiIso n hA
  obtain ⟨ξ, hξ⟩ := hqn.2 ((A.upperTruncation m).incl.mapH η)
  refine ⟨ξ, A.upperTruncation_incl_mapH_injective m ?_⟩
  have hcomp :
      (A.upperTruncation m).incl.mapH
        (((A.upperTruncation n).mapTo (A.upperTruncation m)
          (A.upperTruncation_mono hnm)).mapH ξ) =
      (A.upperTruncation n).incl.mapH ξ := by
    rw [← GComplex.Hom.mapH_comp]
    exact GComplex.Hom.mapH_congr (fun _ => rfl) ξ
  exact hcomp.trans hξ

/-- Good upper truncation preserves any upper homological bound `CohHLE m`. -/
theorem upperTruncation_cohHLE_of_cohHLE (n m : ℤ) (hA : A.CohHLE m) :
    (A.upperTruncation n).complex.CohHLE m :=
  fun h q hh => upperTruncation_Hdeg_eq_bot_of_eq_bot A n h q (hA h q hh)

/-- The good upper truncation at `n` satisfies `CohHLE (min n m)` whenever `A` satisfies
`CohHLE m`. -/
theorem upperTruncation_cohHLE_min (n m : ℤ) (hA : A.CohHLE m) :
    (A.upperTruncation n).complex.CohHLE (min n m) := by
  intro h q hh
  rcases lt_or_ge n h with hnh | hhn
  · exact A.upperTruncation_cohHLE n h q hnh
  · exact upperTruncation_Hdeg_eq_bot_of_eq_bot A n h q (hA h q (by omega))

/-- Right-module good upper truncations are bounded above in homological degree by `n`
at every object. -/
theorem RightModule.upperTruncation_cohHLE {C : DGCat k} (M : C.RightModule)
    (hC : C.NonpositiveHomological) (n : ℤ) (a : C.Obj) :
    ((M.upperTruncation hC n).obj a).CohHLE n :=
  (M.obj a).upperTruncation_cohHLE n

/-- Objectwise injectivity of `RightModule.upperTruncationIncl` on cohomology. -/
theorem RightModule.upperTruncationIncl_mapH_injective {C : DGCat k} (M : C.RightModule)
    (hC : C.NonpositiveHomological) (n : ℤ) (a : C.Obj) :
    Function.Injective ((M.upperTruncationIncl hC n).app a).mapH :=
  (M.obj a).upperTruncation_incl_mapH_injective n

/-- Objectwise injectivity of `RightModule.upperTruncationMap` on cohomology. -/
theorem RightModule.upperTruncationMap_mapH_injective {C : DGCat k} (M : C.RightModule)
    (hC : C.NonpositiveHomological) {n m : ℤ} (hnm : n ≤ m) (a : C.Obj) :
    Function.Injective ((M.upperTruncationMap hC hnm).app a).mapH :=
  upperTruncation_mapTo_mapH_injective (M.obj a) hnm

/-- If every object of `M` satisfies `CohHLE n`, then `RightModule.upperTruncationIncl` is an
objectwise quasi-isomorphism. -/
theorem RightModule.upperTruncationIncl_quasiIso_of_cohHLE {C : DGCat k} (M : C.RightModule)
    (hC : C.NonpositiveHomological) (n : ℤ) (hM : ∀ a, (M.obj a).CohHLE n) (a : C.Obj) :
    ((M.upperTruncationIncl hC n).app a).QuasiIso :=
  (M.obj a).upperTruncation_incl_quasiIso n (hM a)

/-- Cone upper-bound theorem in homological degree from `UpperSeries.Hom.cone_Hdeg_eq_bot`:
if `A` has `CohHLE (n + 1)` and `B` has `CohHLE n`, then `cone f` has `CohHLE n`. -/
theorem GComplex.Hom.cone_cohHLE {A B : GComplex k} (f : GComplex.Hom A B) {n : ℤ}
    (hA : A.CohHLE (n + 1)) (hB : B.CohHLE n) : (GComplex.cone f).CohHLE n :=
  fun h q hh => f.cone_Hdeg_eq_bot (hA (h + 1) q (by omega)) (hB h q hh)

/-- Extension upper-bound theorem in homological degree: if `A` and `cone f` both satisfy
`CohHLE n`, then `B` satisfies `CohHLE n`. -/
theorem GComplex.Hom.cohHLE_of_cone {A B : GComplex k} (f : GComplex.Hom A B) {n : ℤ}
    (hA : A.CohHLE n) (hc : (GComplex.cone f).CohHLE n) : B.CohHLE n :=
  fun h q hh => f.Hdeg_eq_bot_of_cone (hA h q hh) (hc h q hh)

end CommRingTruncation

/-! ### 2.2 `UpperSeries` Monadic Closure, Truncation Detection, and Local Nilpotence -/

section FieldUpperSeries

variable {k : Type} [Field k] {C : DGCat k}

/-- Covariant monotonicity of `UpperSeries` in the base predicate. -/
theorem UpperSeries.of_base_mono {b₁ b₂ : ℤ → C.LeftModule → Prop}
    (hb : ∀ i M, b₁ i M → b₂ i M) {i : ℤ} {M : C.LeftModule}
    (h : UpperSeries b₁ i M) : UpperSeries b₂ i M := by
  induction h with
  | base h => exact .base (hb _ _ h)
  | zero h => exact .zero h
  | mono hij _ ih => exact .mono hij ih
  | cone φ _ _ ihL ihL' => exact .cone φ ihL ihL'
  | ext φ _ _ ihL ihc => exact .ext φ ihL ihc
  | quasiIso φ hφ _ ih => exact .quasiIso φ hφ ih
  | quasiIso' φ hφ _ ih => exact .quasiIso' φ hφ ih

/-- Monadic `bind` for `UpperSeries`: replacing every base module of shift at most `j` by an
`UpperSeries b₂ j` construction yields an `UpperSeries b₂ i` construction. -/
theorem UpperSeries.bind {b₁ b₂ : ℤ → C.LeftModule → Prop}
    (hb : ∀ j N, b₁ j N → UpperSeries b₂ j N) {i : ℤ} {M : C.LeftModule}
    (h : UpperSeries b₁ i M) : UpperSeries b₂ i M := by
  induction h with
  | base h => exact hb _ _ h
  | zero h => exact .zero h
  | mono hij _ ih => exact .mono hij ih
  | cone φ _ _ ihL ihL' => exact .cone φ ihL ihL'
  | ext φ _ _ ihL ihc => exact .ext φ ihL ihc
  | quasiIso φ hφ _ ih => exact .quasiIso φ hφ ih
  | quasiIso' φ hφ _ ih => exact .quasiIso' φ hφ ih

/-- Translating all homological shift bounds of an `UpperSeries` by a fixed integer `t : ℤ`. -/
theorem UpperSeries.translate {b₁ b₂ : ℤ → C.LeftModule → Prop} (t : ℤ)
    (hb : ∀ j N, b₁ j N → UpperSeries b₂ (j + t) N) {i : ℤ} {M : C.LeftModule}
    (h : UpperSeries b₁ i M) : UpperSeries b₂ (i + t) M := by
  induction h with
  | base h => exact hb _ _ h
  | zero h => exact .zero h
  | mono hij _ ih => exact .mono (by omega) ih
  | @cone j L L' φ _ _ ihL ihL' =>
    refine .cone φ ?_ ihL'
    rwa [add_right_comm] at ihL
  | ext φ _ _ ihL ihc => exact .ext φ ihL ihc
  | quasiIso φ hφ _ ih => exact .quasiIso φ hφ ih
  | quasiIso' φ hφ _ ih => exact .quasiIso' φ hφ ih

/-- **Bridge `UpperSeries` ↔ `UpperTruncation`**: over a homologically nonpositive dg category,
if every base module of shift at most `j` is tested against `T.upperTruncation hC n` in
`h ≤ n + j`, then every `UpperSeries base i M` is tested in `h ≤ n + i`. -/
theorem UpperSeries.cohHLE_upperTruncation {base : ℤ → C.LeftModule → Prop}
    (T : C.RightModule) (hC : C.NonpositiveHomological) (n : ℤ)
    (hb : ∀ j N, base j N → (barTensor (T.upperTruncation hC n) N).CohHLE (n + j))
    {i : ℤ} {M : C.LeftModule} (h : UpperSeries base i M) :
    (barTensor (T.upperTruncation hC n) M).CohHLE (n + i) :=
  h.cohHLE (T.upperTruncation hC n) n hb

/-- **Bridge `UpperSeries` ↔ `SupportDerivation.Sweep` ↔ `TestSupport`**:
a positive-`h` sweep operator `s : Sweep L a b` (`0 < a`) that is locally nilpotent on tested
cohomology and whose cone belongs to `UpperSeries base i₀` forces `(barTensor T L)` to satisfy
`CohHLE (V + i₀ - a + 1)`. -/
theorem UpperSeries.sweep_cohHLE {base : ℤ → C.LeftModule → Prop}
    (T : C.RightModule) (V : ℤ)
    (hb : ∀ j N, base j N → (barTensor T N).CohHLE (V + j))
    {L : C.LeftModule} {a b i₀ : ℤ} (ha : 0 < a) (s : Sweep L a b)
    (nil : ∀ ξ, ∃ N : ℕ, (s.onH T)^[N] ξ = 0)
    (hcone : UpperSeries base i₀ (LeftModule.cone s)) :
    (barTensor T L).CohHLE (V + i₀ - a + 1) := by
  have hc := hcone.cohHLE T V hb
  have hc' : (barTensor T (LeftModule.cone s)).CohHLE (V + i₀ - a + 1 + a - 1) :=
    fun h q hh => hc h q (by omega)
  exact fun h q hh => s.Hdeg_eq_bot ha nil hc' hh

/-- Specialization of `UpperSeries.sweep_cohHLE` for an even sweep `s : Sweep L (2 * m) b`
(`0 < m`) whose local nilpotence is given objectwise on `L`, using
`Sweep.onH_locallyNilpotent`. -/
theorem UpperSeries.even_sweep_cohHLE {base : ℤ → C.LeftModule → Prop}
    (T : C.RightModule) (V : ℤ)
    (hb : ∀ j N, base j N → (barTensor T N).CohHLE (V + j))
    {L : C.LeftModule} {m b i₀ : ℤ} (hm : 0 < m) (s : Sweep L (2 * m) b)
    (nil : ∀ (c : C.Obj) (ξ : (L.obj c).H),
      ∃ N : ℕ, (GComplex.Hom.bishiftMapH (A := L.obj c) (s.app c))^[N] ξ = 0)
    (hcone : UpperSeries base i₀ (LeftModule.cone s)) :
    (barTensor T L).CohHLE (V + i₀ - 2 * m + 1) :=
  UpperSeries.sweep_cohHLE T V hb (by omega) s (s.onH_locallyNilpotent nil) hcone

/-- **Bridge `TestSupport.cohHLE_of_locallyNilpotent` ↔ `UpperSeries` / `Sweep`**:
for an even-diagonal sweep `s : Sweep L a (-a)` (`0 < a`), `s.onH T` directly satisfies the
hypotheses of `GComplex.cohHLE_of_locallyNilpotent` on `barTensor T L`. -/
theorem Sweep.cohHLE_via_locallyNilpotent (T : C.RightModule) {L : C.LeftModule} {a upper : ℤ}
    (ha : 0 < a) (s : Sweep L a (-a))
    (hcone : (barTensor T (LeftModule.cone s)).CohHLE (upper + a - 1))
    (nil : ∀ ξ, ∃ N : ℕ, (s.onH T ^ N) ξ = 0) :
    (barTensor T L).CohHLE upper :=
  GComplex.cohHLE_of_locallyNilpotent (s.onH T) upper a ha
    (fun _ _ _ hx => s.onH_mem hx)
    (fun h q x hh hx h0 => s.eq_zero_of_onH (hcone (h + a - 1) (q - a) (by omega)) hx h0)
    nil

/-- **Bridge `UpperTruncation` ↔ `TestModel` ↔ `TestSupport`**:
every nonzero bidegree `(h, q)` in `barTensor T L` over a nonpositive dg category is detected
at a finite good upper truncation `T.upperTruncation hC n`. -/
theorem barTensor_detect_upperTruncation (hC : C.NonpositiveHomological)
    (T : C.RightModule) (L : C.LeftModule) {h q : ℤ}
    (hne : (barTensor T L).Hdeg h q ≠ ⊥) :
    ∃ n : ℕ, (barTensor (T.upperTruncation hC n) L).Hdeg h q ≠ ⊥ :=
  ((T.upperTruncationFiltration hC).test L).detect_bidegree h q hne

/-- Contrapositive of `barTensor_detect_upperTruncation` at any diagonal bound `d : ℤ`:
if every good upper truncation `T.upperTruncation hC n` tests `L` in `δ ≥ d`, then `T` itself
tests `L` in `δ ≥ d`. -/
theorem barTensor_cohGE_of_upperTruncations (hC : C.NonpositiveHomological)
    (T : C.RightModule) (L : C.LeftModule) (d : ℤ)
    (h : ∀ n : ℕ, (barTensor (T.upperTruncation hC n) L).CohGE d) :
    (barTensor T L).CohGE d := by
  intro m hm
  refine iSup_eq_bot.mpr fun hdeg => ?_
  by_contra hne
  obtain ⟨n, hn⟩ := barTensor_detect_upperTruncation hC T L hne
  exact hn ((h n).Hdeg_eq_bot (by omega))

/-- **Nonpositive-model truncation descent for arbitrary `d : ℤ`**:
assuming only cohomological nonpositivity `∀ a b, (C.Hom a b).CohHLE 0`, if every good upper
truncation of `C.nonpositiveModelIncl.restrictRight T` tests `C.nonpositiveModelIncl.restrictLeft L`
in `δ ≥ d`, then `(barTensor T L).CohGE d` holds over the original category `C`. -/
theorem barTensor_cohGE_of_nonpositiveModel_truncations
    (hC : ∀ a b, (C.Hom a b).CohHLE 0) (T : C.RightModule) (L : C.LeftModule) (d : ℤ)
    (h : ∀ n : ℕ,
      (barTensor ((C.nonpositiveModelIncl.restrictRight T).upperTruncation
        C.nonpositiveModel_nonpositive n)
        (C.nonpositiveModelIncl.restrictLeft L)).CohGE d) :
    (barTensor T L).CohGE d :=
  (nonpositiveModel_test_cohGE_iff hC T L d).mp
    (barTensor_cohGE_of_upperTruncations C.nonpositiveModel_nonpositive
      (C.nonpositiveModelIncl.restrictRight T) (C.nonpositiveModelIncl.restrictLeft L) d h)

/-- Relative-bound descent along the canonical nonpositive model inclusion: if
`C.nonpositiveModelIncl.restrictLeft L` has relative bound `d`, then `L` has relative bound `d`
over `C` (assuming `∀ a b, (C.Hom a b).CohHLE 0`). -/
theorem hasRelativeBound_of_nonpositiveModel (hC : ∀ a b, (C.Hom a b).CohHLE 0)
    (L : C.LeftModule) (d : ℤ)
    (hL : (C.nonpositiveModelIncl.restrictLeft L).HasRelativeBound d) :
    L.HasRelativeBound d :=
  fun T hT => (nonpositiveModel_test_cohGE_iff hC T L d).mp
    (hL (C.nonpositiveModelIncl.restrictRight T) (fun a => hT a))

/-- **Section 2 Bundled Package (`UpperTruncationSeriesPackage`)**:
unifies the nonpositive dg model (`UpperTruncation`), its exhaustive truncation filtration and
bidegree detection (`TestModel`, `TestSupport`), lower diagonal bound preservation across
truncations, and `UpperSeries` / `UpperFreeRetract` upper-bound propagation (`UpperSeries`,
`ElementaryBound`). -/
structure UpperTruncationSeriesPackage (C : DGCat k) where
  /-- Cohomological nonpositivity of all Hom complexes of `C`. -/
  hom_cohHLE : ∀ a b, (C.Hom a b).CohHLE 0
  /-- The canonical chain-level nonpositive model `C.nonpositiveModel` is nonpositive. -/
  model_nonpositive : C.nonpositiveModel.NonpositiveHomological
  /-- The inclusion `C.nonpositiveModel → C` is quasi-fully-faithful. -/
  incl_qff : C.nonpositiveModelIncl.IsQuasiFullyFaithful
  /-- Good upper truncations preserve connective `CohGE 0` and enforce `CohHLE n`. -/
  truncate_bounds : ∀ (T : C.RightModule), T.CohGE 0 → ∀ (n : ℕ),
    ((C.nonpositiveModelIncl.restrictRight T).upperTruncation model_nonpositive n).CohGE 0 ∧
      ∀ a, (((C.nonpositiveModelIncl.restrictRight T).upperTruncation
        model_nonpositive n).obj a).CohHLE n
  /-- Bidegree detection through the good upper truncation tower on any left module `L`. -/
  detect_bidegree : ∀ (T : C.RightModule) (L : C.LeftModule) (h q : ℤ),
    (barTensor (C.nonpositiveModelIncl.restrictRight T)
      (C.nonpositiveModelIncl.restrictLeft L)).Hdeg h q ≠ ⊥ →
    ∃ n : ℕ, (barTensor ((C.nonpositiveModelIncl.restrictRight T).upperTruncation
      model_nonpositive n) (C.nonpositiveModelIncl.restrictLeft L)).Hdeg h q ≠ ⊥
  /-- Exact `CohGE d` equivalence between `C` and `C.nonpositiveModel`. -/
  test_cohGE_iff : ∀ (T : C.RightModule) (L : C.LeftModule) (d : ℤ),
    (barTensor (C.nonpositiveModelIncl.restrictRight T)
      (C.nonpositiveModelIncl.restrictLeft L)).CohGE d ↔ (barTensor T L).CohGE d

/-- Canonical constructor for `UpperTruncationSeriesPackage` from cohomological nonpositivity
`∀ a b, (C.Hom a b).CohHLE 0`. -/
theorem UpperTruncationSeriesPackage.ofHomUpper (C : DGCat k)
    (hC : ∀ a b, (C.Hom a b).CohHLE 0) : UpperTruncationSeriesPackage C where
  hom_cohHLE := hC
  model_nonpositive := C.nonpositiveModel_nonpositive
  incl_qff := C.nonpositiveModelIncl_quasiFullyFaithful hC
  truncate_bounds T hT n :=
    ⟨(C.nonpositiveModelIncl.restrictRight T).upperTruncation_cohGE
        C.nonpositiveModel_nonpositive n 0 (fun a => hT a),
      fun a => (T.obj a).upperTruncation_cohHLE n⟩
  detect_bidegree T L _ _ hne :=
    barTensor_detect_upperTruncation C.nonpositiveModel_nonpositive
      (C.nonpositiveModelIncl.restrictRight T) (C.nonpositiveModelIncl.restrictLeft L) hne
  test_cohGE_iff T L d := nonpositiveModel_test_cohGE_iff hC T L d

/-- Applying `UpperTruncationSeriesPackage` to any `UpperFreeRetract` over `C.nonpositiveModel`:
every stage `n` of the truncation tower bounds the tested cohomology in `h ≤ n + i`. -/
theorem UpperTruncationSeriesPackage.upperFreeRetract_cohHLE {C : DGCat k}
    (U : UpperTruncationSeriesPackage C) (T : C.RightModule) (n : ℕ)
    {pt : C.nonpositiveModel.Obj} {i : ℤ} {M : C.nonpositiveModel.LeftModule}
    (hM : UpperFreeRetract pt i M) :
    (barTensor ((C.nonpositiveModelIncl.restrictRight T).upperTruncation
      U.model_nonpositive n) M).CohHLE (n + i) :=
  hM.cohHLE ((T.obj pt).upperTruncation_cohHLE n)

end FieldUpperSeries

end UpperTruncationSeries

/-! ## Section 3: Support, Support Derivation, Test Model, Test Support & Tested Shift Package -/

section SupportDerivationTest

variable {k : Type} [Field k]

/-! ### 3.1 `TestedShift` Calculus, Retract Embeddings, and Shifted-Series Bridges -/

section TestedShiftCalculus

variable {R : DGCat k} {T : R.RightModule}

/-- Reflexivity of `TestedShift` at shift `(0, 0)`. -/
theorem TestedShift.refl (M : R.LeftModule) : TestedShift T M M 0 0 :=
  fun _ _ hne => by simpa using hne

/-- `TestedShift` transports lower diagonal bounds backward by `a + b`. -/
theorem TestedShift.cohGE_of_shift {M M' : R.LeftModule} {a b d : ℤ}
    (ht : TestedShift T M M' a b) (hM' : (barTensor T M').CohGE d) :
    (barTensor T M).CohGE (d - a - b) := by
  intro m hm
  refine iSup_eq_bot.mpr fun h => ?_
  by_contra hne
  exact ht h (m - h) hne (hM'.Hdeg_eq_bot (by omega))

/-- `TestedShift` transports upper homological bounds backward by `a`. -/
theorem TestedShift.cohHLE_of_shift {M M' : R.LeftModule} {a b u : ℤ}
    (ht : TestedShift T M M' a b) (hM' : (barTensor T M').CohHLE u) :
    (barTensor T M).CohHLE (u - a) := by
  intro h q hh
  by_contra hne
  exact ht h q hne (hM' (h + a) (q + b) (by omega))

/-- **Bridge `ElementaryBound` ↔ `TestedShift`**: a retract `M → F → M` up to objectwise
quasi-isomorphism yields `TestedShift T M F 0 0` for every right module `T`. -/
theorem TestedShift.of_retract {M F : R.LeftModule}
    (i : M.Hom F) (r : F.Hom M) (hri : ∀ c, ((r.comp i).app c).QuasiIso) :
    TestedShift T M F 0 0 := by
  intro h q hne hbot
  apply hne
  rw [eq_bot_iff]
  intro ξ hξ
  rw [Submodule.mem_bot]
  apply barMap_mapH_injective_of_retract T i r hri
  rw [map_zero]
  have hm := (barMap T i).mapH_mem_Hdeg hξ
  rw [add_zero, add_zero] at hbot
  rwa [hbot, Submodule.mem_bot] at hm

/-- **Bridge `TestSupport` ↔ `TestedShift`**: if `TestedShift T M M' a b` and
`(barTensor T M).Hdeg h q ≠ ⊥`, then any exhaustive filtration `F` of `barTensor T M'` detects
`(h + a, q + b)` at a finite stage. -/
theorem TestedShift.detect_filtration {M M' : R.LeftModule} {a b : ℤ}
    (ht : TestedShift T M M' a b) (F : GComplex.Filtration (barTensor T M'))
    {h q : ℤ} (hne : (barTensor T M).Hdeg h q ≠ ⊥) :
    ∃ n, (F.stage n).Hdeg (h + a) (q + b) ≠ ⊥ :=
  F.detect_bidegree (h + a) (q + b) (ht h q hne)

/-- Composition of two shifted-object comparisons `X₀ → X₁ → X₂` along a placement functor. -/
theorem TestedShift.of_shift_comp {C P : DGCat k} {vacuum : R.DGFunctor C}
    {place : P.DGFunctor C} {X₀ X₁ X₂ : P.Obj} {a₁ b₁ a₂ b₂ : ℤ}
    (φ₁ : ((P.yoneda X₀).bishift a₁ b₁).Hom (P.yoneda X₁))
    (hφ₁ : ∀ c, (φ₁.app c).QuasiIso)
    (φ₂ : ((P.yoneda X₁).bishift a₂ b₂).Hom (P.yoneda X₂))
    (hφ₂ : ∀ c, (φ₂.app c).QuasiIso) :
    TestedShift T (vacuumHom vacuum (place.obj X₀)) (vacuumHom vacuum (place.obj X₂))
      (a₁ + a₂) (b₁ + b₂) :=
  (TestedShift.of_shift φ₁ hφ₁).trans (TestedShift.of_shift φ₂ hφ₂)

/-- Monotonicity of `ShiftedBase` in the lower shift threshold. -/
theorem ShiftedBase.mono {base : ℤ → R.LeftModule → Prop} {m n : ℤ} (hmn : m ≤ n)
    {M : R.LeftModule} (h : ShiftedBase T base n M) : ShiftedBase T base m M := by
  obtain ⟨M₀, k₀, a, b, hk, hle, ht⟩ := h
  exact ⟨M₀, k₀, a, b, hk, le_trans hmn hle, ht⟩

/-- Transitivity of `ShiftedBase` under an additional `TestedShift`. -/
theorem ShiftedBase.of_testedShift {base : ℤ → R.LeftModule → Prop} {n a b : ℤ}
    {M M' : R.LeftModule} (ht : TestedShift T M M' (-a) (-b))
    (hM' : ShiftedBase T base n M') : ShiftedBase T base (n + a + b) M := by
  obtain ⟨M₀, m, a₀, b₀, hm, hle, ht₀⟩ := hM'
  refine ⟨M₀, m, a + a₀, b + b₀, hm, by omega, (ht.trans ht₀).congr (by ring) (by ring)⟩

/-- Direct `CohGE` consequence of `Series.bishift` combined with `ShiftedBase.cohGE`. -/
theorem Series.bishift_cohGE {base : ℤ → R.LeftModule → Prop}
    (hb : ∀ n M, base n M → (barTensor T M).CohGE n) {n : ℤ} {M : R.LeftModule} (a b : ℤ)
    (h : Series (ShiftedBase T base) n M) :
    (barTensor T (M.bishift a b)).CohGE (n + (a + b)) :=
  (Series.bishift a b h).cohGE T (ShiftedBase.cohGE hb)

/-- Direct `CohGE` consequence of `Series.transfer_shiftedSimple` combined with
`ShiftOfSeries.cohGE`. -/
theorem Series.transfer_shiftedSimple_cohGE {C P : DGCat k} (vacuum : R.DGFunctor C)
    (place : P.DGFunctor C) {ι : Type} (L : ι → P.Obj) {base : ℤ → R.LeftModule → Prop}
    (hb : ∀ n M, base n M → (barTensor T M).CohGE n) (x : ShiftLabel ι)
    (h : Series base 0 (vacuumHom vacuum (place.obj (L x.1)))) :
    (barTensor T (vacuum.transfer place (shiftedSimple L x))).CohGE x.deg :=
  (Series.transfer_shiftedSimple T vacuum place L x h).cohGE T (ShiftOfSeries.cohGE hb)

end TestedShiftCalculus

/-! ### 3.2 Generalized Lift-Uniform Support Arguments and Crossing Growth -/

/-- **Generalized kernel raising argument** at arbitrary diagonal threshold `s : ℤ` and
positive homological step `step > 0` (extending `Support.nonnegative_of_raise`). -/
theorem bound_of_raise_general (support : ℤ → ℤ → Prop) (upper s step : ℤ) (hstep : 0 < step)
    (bounded : ∀ h q, support h q → h ≤ upper)
    (raise : ∀ h q, support h q → h + q < s → support (h + step) (q - step))
    (h q : ℤ) (hs : support h q) : s ≤ h + q := by
  by_contra hn
  have iterate : ∀ n : ℕ, support (h + step * n) (q - step * n) := by
    intro n
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      have hsum : (h + step * n) + (q - step * n) < s := by omega
      have hnext := raise _ _ ih hsum
      have e1 : h + step * n + step = h + step * ↑(n + 1) := by push_cast; ring
      have e2 : q - step * n - step = q - step * ↑(n + 1) := by push_cast; ring
      rwa [e1, e2] at hnext
  have hb := bounded _ _ (iterate ((upper - h).toNat + 1))
  have hmul : step * ↑((upper - h).toNat + 1) ≥ ↑((upper - h).toNat + 1) := by
    nlinarith
  omega

/-- **Generalized comparison contradiction** at arbitrary diagonal threshold `s : ℤ`
(extending `Support.nonnegative_of_comparisons`). -/
theorem bound_of_comparisons_general (source target : ℤ → ℤ → Prop) (upper s : ℤ)
    (bounded : ∀ h q, target h q → h ≤ upper)
    (compare : ∀ h q, source h q → h + q < s →
      ∀ n : ℤ, ∃ h' q', n < h' ∧ target h' q')
    (h q : ℤ) (hs : source h q) : s ≤ h + q := by
  by_contra hn
  obtain ⟨h', q', hhigh, hs'⟩ := compare h q hs (by omega) upper
  exact (not_lt_of_ge (bounded h' q' hs')) hhigh

/-- **Generalized lifted-raise `CohGE` criterion** (extending `Interfaces.cohGE_of_lifted_raise`
to arbitrary threshold `s : ℤ` and positive step `step > 0`). -/
theorem cohGE_of_lifted_raise_general {Lift : Type} (D : Lift → GComplex k)
    (upper s step : ℤ) (hstep : 0 < step)
    (bounded : ∀ a, (D a).CohHLE upper)
    (raise : ∀ a h q, (D a).Hdeg h q ≠ ⊥ → h + q < s →
      ∃ b, (D b).Hdeg (h + step) (q - step) ≠ ⊥) :
    ∀ a, (D a).CohGE s := by
  intro a m hm
  refine iSup_eq_bot.mpr fun h => ?_
  by_contra hne
  have hge := bound_of_raise_general (fun h q => ∃ a, (D a).Hdeg h q ≠ ⊥) upper s step hstep
    (fun h q ⟨a, ha⟩ => le_of_not_gt fun hu => ha (bounded a h q hu))
    (fun h q ⟨a, ha⟩ hn => raise a h q ha hn) h (m - h) ⟨a, hne⟩
  omega

/-- Combined crossing-count growth for Section 11.6 (`Support.crossing_counts_grow` ↔
`CrossingStep.large`): for any fixed affine difference `offset` and any target threshold `N`,
there exists `t : ℤ` with `N < |t| + |t + offset|` and both counts positive. -/
theorem crossing_counts_sum_grow (offset N : ℤ) :
    ∃ t : ℤ, 0 < |t| ∧ 0 < |t + offset| ∧ N < |t| + |t + offset| := by
  obtain ⟨t, ht1, ht2⟩ := crossing_counts_grow offset (max 0 N)
  refine ⟨t, lt_of_le_of_lt (le_max_left 0 N) ht1,
    lt_of_le_of_lt (le_max_left 0 N) ht2, ?_⟩
  have h1 : N < |t| := lt_of_le_of_lt (le_max_right 0 N) ht1
  have h2 : 0 < |t + offset| := lt_of_le_of_lt (le_max_left 0 N) ht2
  omega

/-- Monotonicity of `IntersectionSupport.nonnegative` along pointwise support inclusion. -/
theorem IntersectionSupport.nonnegative_of_le {Label : Type}
    {nodeInt : Label → ℕ × ℕ} {s₁ s₂ : Label → ℤ → ℤ → Prop}
    (hle : ∀ l h q, s₁ l h q → s₂ l h q) (S : IntersectionSupport nodeInt s₂) (l : Label) :
    ∀ h q, s₁ l h q → 0 ≤ h + q :=
  fun h q hs => S.nonnegative l h q (hle l h q hs)

/-- **Bridge `Support.IntersectionSupport` ↔ `TestModel.cohGE_of_bidegrees`**:
an `IntersectionSupport` on a lift-indexed family of complexes immediately yields `CohGE 0`
for every label and every lift. -/
theorem IntersectionSupport.cohGE_family {Label : Type} {Lift : Label → Type}
    {nodeInt : Label → ℕ × ℕ} (D : ∀ l, Lift l → GComplex k)
    (S : IntersectionSupport nodeInt (fun l h q => ∃ a : Lift l, (D l a).Hdeg h q ≠ ⊥)) :
    ∀ l (a : Lift l), (D l a).CohGE 0 := by
  intro l a
  refine cohGE_of_bidegrees (D l a) fun h q hn => ?_
  by_contra hne
  exact (not_le.mpr hn) (S.nonnegative l h q ⟨a, hne⟩)

/-! ### 3.3 Relift Equivalence, PassTable/CrossingStep Bridges, and `SupportInputs` Pipeline -/

section ReliftAndSupportDerivation

variable {R : DGCat k} {pt : R.Obj} {G : PageTestGeometry R pt}

/-- Reflexive relift of a label `l`. -/
def PageTestGeometry.Label.Relift.refl (l : G.Label) : l.Relift :=
  ⟨l, rfl, rfl⟩

/-- Symmetry of relifting: if `a : l.Relift`, then `l` is a relift of `a.val`. -/
def PageTestGeometry.Label.Relift.symm {l : G.Label} (a : l.Relift) : a.val.Relift :=
  ⟨l, a.property.1.symm, a.property.2.symm⟩

/-- Transitivity of relifting: a relift of a relift of `l` is a relift of `l`. -/
def PageTestGeometry.Label.Relift.trans {l : G.Label} (a : l.Relift) (b : a.val.Relift) :
    l.Relift :=
  ⟨b.val, b.property.1.trans a.property.1, b.property.2.trans a.property.2⟩

/-- Relifting preserves total width `(G.nodeInt l).1 + (G.nodeInt l).2`. -/
theorem PageTestGeometry.Label.Relift.totalWidth_eq {l : G.Label} (a : l.Relift) :
    G.totalWidth a.val = G.totalWidth l := by
  simp only [PageTestGeometry.totalWidth, a.nodeInt_eq]

/-- Relifting a label leaves its lift-uniform `testedSupport` completely unchanged. -/
theorem PageTestGeometry.Label.Relift.testedSupport_iff (T : R.RightModule)
    {l : G.Label} (a : l.Relift) (h q : ℤ) :
    G.testedSupport T a.val h q ↔ G.testedSupport T l h q :=
  ⟨fun ⟨b, hb⟩ => ⟨PageTestGeometry.Label.Relift.trans a b, hb⟩,
    fun ⟨c, hc⟩ => ⟨PageTestGeometry.Label.Relift.trans
      (PageTestGeometry.Label.Relift.symm a) c, hc⟩⟩

/-- Explicit table of `Closures.outside` across the three switch rows of Section 11.5. -/
theorem Closures.outside_table :
    [Closures.lowerI_upperI.outside, Closures.lowerH_upperH.outside,
      Closures.lowerI_hoop_upperH.outside] = [-2, -1, -1] := by
  decide

/-- A row of `Closures` is cored if and only if its cone-shifted outside total `1 + r.outside`
is strictly negative (`-1` vs `0`). -/
theorem Closures.cored_iff_outside_neg (r : Closures) :
    r.cored = true ↔ 1 + r.outside < 0 := by
  cases r <;> decide

/-- One-shot raising lemma from `PassTable` over `twoPassBase G T (FreeRetract pt)`:
combining `PassTable.passStep`, `PassStep.raise`, `ShiftedBase.cohGE`, `twoPassBase.cohGE`,
and `FreeRetract.cohGE` directly raises `(h, q) ↦ (h + 2, q - 2)` on tested cohomology. -/
theorem PassTable.raise_of_freeRetract {T : R.RightModule} (hT : T.CohGE 0)
    {s : ℤ} {M M' : R.LeftModule}
    (P : PassTable G T (twoPassBase G T (FreeRetract pt)) s M M') {h q : ℤ}
    (hne : (barTensor T M).Hdeg h q ≠ ⊥) (hn : h + q < s) :
    (barTensor T M').Hdeg (h + 2) (q - 2) ≠ ⊥ :=
  P.passStep.raise (ShiftedBase.cohGE (twoPassBase.cohGE fun n N => FreeRetract.cohGE hT n N))
    hne hn

/-- Direct `CohGE s` bound from a `PassFamily` over elementary `FreeRetract` modules. -/
theorem PassFamily.cohGE_of_freeRetract {T : R.RightModule} (hT : T.CohGE 0)
    {s : ℤ} {M : R.LeftModule} (F : PassFamily G T (FreeRetract pt) s M) :
    (barTensor T M).CohGE s :=
  F.cohGE fun n N => FreeRetract.cohGE hT n N

/-- Lifting `CrossingStep.transfer` directly to `PageTestGeometry.testedSupport`. -/
theorem CrossingStep.transfer_testedSupport {T : R.RightModule}
    {P : DGCat k} {ι γ : Type} {L : ι → P.Obj} {stack : γ → ι → P.Obj}
    (E : P.ExactStacking L stack) {l target : G.Label} {a : l.Relift} {N : ℤ}
    (c : CrossingStep G T L stack l target a N)
    (ih : ∀ l' : G.Label,
      (G.nodeInt l').1 + (G.nodeInt l').2 < (G.nodeInt l).1 + (G.nodeInt l).2 →
      ∀ h q, G.testedSupport T l' h q → 0 ≤ h + q)
    {h q : ℤ} (hn : h + q < 0) (hne : (barTensor T (G.test a.val)).Hdeg h q ≠ ⊥) :
    G.testedSupport T target (h + c.d + c.d') (q - c.d - c.d') :=
  ⟨c.tgt, c.transfer E (SmallerFactor.cohGE ih) hn hne⟩

/-- **Single-test bound from `SupportInputs`**: for a single connective bounded-above right
test `T`, `SupportInputs G T` yields `(barTensor T (G.test a.val)).CohGE 0` uniformly for every
label `l` and every relift `a : l.Relift`. -/
theorem SupportInputs.cohGE_all_relifts {T : R.RightModule}
    (I : SupportInputs G T) (hT : T.CohGE 0) {n₀ : ℤ} (hup : (T.obj pt).CohHLE n₀) :
    ∀ (l : G.Label) (a : l.Relift), (barTensor T (G.test a.val)).CohGE 0 := by
  have hIS := I.intersectionSupport hT hup
  intro l a
  refine cohGE_of_bidegrees (barTensor T (G.test a.val)) fun h q hn => ?_
  by_contra hne
  exact (not_le.mpr hn) (hIS.nonnegative l h q ⟨a, hne⟩)

/-- **Uniform upper bound from `SupportInputs`**: extracts the lift-uniform `CohHLE` bound for
every label directly from `I.upper.exists_upper`. -/
theorem SupportInputs.exists_uniform_upper {T : R.RightModule}
    (I : SupportInputs G T) {n₀ : ℤ} (hup : (T.obj pt).CohHLE n₀) (l : G.Label) :
    ∃ B : ℤ, ∀ a : l.Relift, (barTensor T (G.test a.val)).CohHLE B :=
  I.upper.exists_upper hup l

/-- **`SupportInputs → HasRelativeBound 0`**: given a homologically nonpositive dg category `R`
(`hR`) and `SupportInputs` on every upper truncation of every `CohGE 0` right module (`inputs`),
combines `PageTestModel.ofSupportInputs` (`SupportDerivation`) with
`PageTestModel.relative_bound` (`TestModel`). -/
theorem relative_bound_of_supportInputs (hR : R.NonpositiveHomological)
    (inputs : ∀ T : R.RightModule, T.CohGE 0 → ∀ n : ℕ,
      SupportInputs G (T.upperTruncation hR n)) :
    ∀ l : G.Label, (G.test l).HasRelativeBound 0 :=
  (PageTestModel.ofSupportInputs hR inputs).relative_bound

/-- Relative bound `0` holds uniformly across every relift `a : l.Relift` once a
`PageTestModel G` is given. -/
theorem PageTestModel.relative_bound_relift (C : PageTestModel G) (l : G.Label) (a : l.Relift) :
    (G.test a.val).HasRelativeBound 0 :=
  C.relative_bound a.val

/-- **Section 3 Bundled Package (`SupportDerivationTestPackage`)**:
unifies `Support`, `SupportDerivation`, `TestModel`, `TestSupport`, and `TestedShift` for a
`PageTestGeometry R pt` over a homologically nonpositive dg category `R`. -/
structure SupportDerivationTestPackage (G : PageTestGeometry R pt) where
  /-- Chain-level homological nonpositivity of `R`. -/
  nonpositive : R.NonpositiveHomological
  /-- The full Section 11.2–11.6 `SupportInputs` for every connective right test truncation. -/
  inputs : ∀ T : R.RightModule, T.CohGE 0 → ∀ n : ℕ,
    SupportInputs G (T.upperTruncation nonpositive n)

/-- Canonical `PageTestModel G` induced by a `SupportDerivationTestPackage`. -/
def SupportDerivationTestPackage.testModel (S : SupportDerivationTestPackage G) :
    PageTestModel G :=
  PageTestModel.ofSupportInputs S.nonpositive S.inputs

/-- Every geometric page test `G.test l` (and every relift) has relative bound zero from a
`SupportDerivationTestPackage`. -/
theorem SupportDerivationTestPackage.relative_bound (S : SupportDerivationTestPackage G) :
    ∀ l : G.Label, (G.test l).HasRelativeBound 0 :=
  S.testModel.relative_bound

/-- Simultaneous truncation upper-bound, lower-bound, and bidegree-detection summary for a
`SupportDerivationTestPackage`. -/
theorem SupportDerivationTestPackage.summary (S : SupportDerivationTestPackage G) :
    (∀ l : G.Label, (G.test l).HasRelativeBound 0) ∧
      (∀ (T : R.RightModule), T.CohGE 0 → ∀ (n : ℕ) (l : G.Label),
        ∃ B : ℤ, ∀ a : l.Relift,
          (barTensor (T.upperTruncation S.nonpositive n) (G.test a.val)).CohHLE B) ∧
      (∀ (T : R.RightModule), T.CohGE 0 → ∀ (n : ℕ) (l : G.Label) (a : l.Relift),
        (barTensor (T.upperTruncation S.nonpositive n) (G.test a.val)).CohGE 0) ∧
      (∀ (T : R.RightModule) (l : G.Label) (h q : ℤ),
        (barTensor T (G.test l)).Hdeg h q ≠ ⊥ →
        ∃ n : ℕ, (barTensor (T.upperTruncation S.nonpositive n) (G.test l)).Hdeg h q ≠ ⊥) :=
  ⟨S.relative_bound,
    fun T hT n l => SupportInputs.exists_uniform_upper (S.inputs T hT n)
      ((T.obj pt).upperTruncation_cohHLE n) l,
    fun T hT n => SupportInputs.cohGE_all_relifts (S.inputs T hT n)
      (T.upperTruncation_cohGE S.nonpositive n 0 hT) ((T.obj pt).upperTruncation_cohHLE n),
    fun T l _ _ hne => barTensor_detect_upperTruncation S.nonpositive T (G.test l) hne⟩

end ReliftAndSupportDerivation

end SupportDerivationTest

/-! ## Section 4: Regular & Residue Test Modules and Page-Estimate Results Package -/

section RegularResidueResults

/-! ### 4.1 Residue Modules, Character Augmentations, and Truncation Compatibility -/

section ResidueTruncationBridge

variable {k : Type} [CommRing k]

/-- A module placed in bidegree `(0, 0)` satisfies `CohHLE 0`. -/
theorem ofModule_cohHLE (W : Type) [AddCommGroup W] [Module k W] :
    (GComplex.ofModule (k := k) W).CohHLE 0 :=
  fun _ _ hh => GComplex.ofModule_Hdeg_eq_bot W (by omega)

/-- Every object of an augmentation's residue module satisfies `CohHLE 0`. -/
theorem augmentation_residueModule_cohHLE {C : DGCat k} {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor C (ofAlgebra κ)) (a : C.Obj) :
    (ε.residueModule.obj a).CohHLE 0 :=
  ofModule_cohHLE (k := k) κ

/-- Over a homologically nonpositive dg category `C`, every nonnegative good upper truncation
of a residue module includes into the residue module by an objectwise quasi-isomorphism
(bridging `ResidueModule` and `UpperTruncation`). -/
theorem residueModule_upperTruncationIncl_quasiIso {C : DGCat k} {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor C (ofAlgebra κ)) (hC : C.NonpositiveHomological) {n : ℤ} (hn : 0 ≤ n)
    (a : C.Obj) :
    ((ε.residueModule.upperTruncationIncl hC n).app a).QuasiIso :=
  (ε.residueModule.obj a).upperTruncation_incl_quasiIso n
    (fun h q hh => augmentation_residueModule_cohHLE ε a h q (by omega))

/-- A left module with relative bound `d` tested against any augmentation's residue module
has cohomology in `δ ≥ d`. -/
theorem residueModule_barTensor_cohGE {C : DGCat k} {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor C (ofAlgebra κ)) {L : C.LeftModule} {d : ℤ} (hL : L.HasRelativeBound d) :
    (barTensor ε.residueModule L).CohGE d :=
  hL ε.residueModule ε.residueModule_cohGE

/-- **Character-to-augmentation constructor on the canonical nonpositive model**
(bridging `UpperTruncation.nonpositiveModel` and `ResidueModule.HCharacter`):
when `∀ a b, (D.Hom a b).CohGE 0`, every `HCharacter D.nonpositiveModel κ` yields an
augmentation `D.nonpositiveModel → ofAlgebra κ` automatically. -/
def HCharacter.toNonpositiveModelFunctor {K : Type} [Field K] {D : DGCat K} {κ : Type}
    [Ring κ] [Algebra K κ] (hD : ∀ a b, (D.Hom a b).CohGE 0)
    (X : HCharacter D.nonpositiveModel κ) :
    DGFunctor D.nonpositiveModel (ofAlgebra κ) :=
  X.toFunctor D.nonpositiveModel_nonpositive (nonpositiveModel_Hdeg_eq_bot D hD)

/-- The right `C`-module associated to an `HCharacter C κ` over a nonpositive dg category with
`H^{0,q} = 0` for `q < 0`. -/
def HCharacter.residueModule {C : DGCat k} {κ : Type} [Ring κ] [Algebra k κ]
    (X : HCharacter C κ) (hC : C.NonpositiveHomological)
    (hq : ∀ a b q, q < 0 → (C.Hom a b).Hdeg 0 q = ⊥) : C.RightModule :=
  (X.toFunctor hC hq).residueModule

/-- The residue module of an `HCharacter` is connective (`CohGE 0`). -/
theorem HCharacter.residueModule_cohGE {C : DGCat k} {κ : Type} [Ring κ] [Algebra k κ]
    (X : HCharacter C κ) (hC : C.NonpositiveHomological)
    (hq : ∀ a b q, q < 0 → (C.Hom a b).Hdeg 0 q = ⊥) :
    (HCharacter.residueModule X hC hq).CohGE 0 :=
  (X.toFunctor hC hq).residueModule_cohGE

/-- Every object of an `HCharacter`'s residue module satisfies `CohHLE 0`. -/
theorem HCharacter.residueModule_cohHLE {C : DGCat k} {κ : Type} [Ring κ] [Algebra k κ]
    (X : HCharacter C κ) (hC : C.NonpositiveHomological)
    (hq : ∀ a b q, q < 0 → (C.Hom a b).Hdeg 0 q = ⊥) (a : C.Obj) :
    ((HCharacter.residueModule X hC hq).obj a).CohHLE 0 :=
  augmentation_residueModule_cohHLE (X.toFunctor hC hq) a

/-- If the cofiber of `ofElement a x` has relative bound `0`, then for any nontrivial
`HCharacter`, both the derived fiber class `1 ⊗ x` is nonzero and `x` is not a coboundary. -/
theorem HCharacter.residue_pair_and_not_primitive {C : DGCat k} {κ : Type} [Ring κ] [Algebra k κ]
    (X : HCharacter C κ) (hC : C.NonpositiveHomological)
    (hq : ∀ a b q, q < 0 → (C.Hom a b).Hdeg 0 q = ⊥) (h1 : (1 : κ) ≠ 0)
    (L : C.LeftModule) (a : C.Obj) (x : (L.obj a).V) (hx : (L.obj a).d x = 0)
    (hdeg : x ∈ (L.obj a).deg 0 0)
    (hcof : (LeftModule.cone (L.ofElement a x hx hdeg)).HasRelativeBound 0) :
    barClass (HCharacter.residueModule X hC hq) L a ((X.toFunctor hC hq).residueOne a) x
      ((X.toFunctor hC hq).residueOne_closed a) hx hdeg ≠ 0 ∧
      ¬ ∃ w, (L.obj a).d w = x :=
  ⟨L.residue_pair_ne_zero_of_bound a x hx hdeg (X.toFunctor hC hq) h1 hcof,
    L.not_primitive_of_cofiber_bound a x hx hdeg hcof (HCharacter.residueModule X hC hq)
      (HCharacter.residueModule_cohGE X hC hq) _ ((X.toFunctor hC hq).residueOne_mem a)
      ((X.toFunctor hC hq).residueOne_ne_zero a h1)⟩

/-- **Bridge `Interfaces.transfer_relative_bound` ↔ `ResidueModule`**:
if a cofiber relative bound transfers along `F : C → D` via base-change comparison, then
every nontrivial augmentation `ε : D → ofAlgebra κ` detects `1 ⊗ x ≠ 0` in the derived fiber
and witnesses that `x` is not a coboundary. -/
theorem residue_transfer_pair_ne_zero {K : Type} [Field K] {C D : DGCat K}
    (F : DGFunctor C D) (V : C.LeftModule) (W : D.LeftModule) (a : D.Obj)
    (x : (W.obj a).V) (hx : (W.obj a).d x = 0) (hdeg : x ∈ (W.obj a).deg 0 0)
    (comparison : ∀ T : D.RightModule, GComplex.QuasiIsomorphic
      (barTensor (F.restrictRight T) V)
      (barTensor T (LeftModule.cone (W.ofElement a x hx hdeg))))
    (hV : V.HasRelativeBound 0)
    {κ : Type} [Ring κ] [Algebra K κ] (ε : DGFunctor D (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0) :
    barClass ε.residueModule W a (ε.residueOne a) x (ε.residueOne_closed a) hx hdeg ≠ 0 ∧
      ¬ ∃ w, (W.obj a).d w = x := by
  have hcof : (LeftModule.cone (W.ofElement a x hx hdeg)).HasRelativeBound 0 :=
    transfer_relative_bound F V _ 0 comparison hV
  exact ⟨W.residue_pair_ne_zero_of_bound a x hx hdeg ε h1 hcof,
    W.not_primitive_of_cofiber_bound a x hx hdeg hcof ε.residueModule ε.residueModule_cohGE _
      (ε.residueOne_mem a) (ε.residueOne_ne_zero a h1)⟩

end ResidueTruncationBridge

/-! ### 4.2 Cell-Resolution Absolute & Residue Bounds and Theorem 11.1 / 11.1_f Consequences -/

section CellAndPageResults

variable {k : Type} [Field k]

/-- Testing a `CellResolution` against an augmentation's residue module (`ResidueModule` ↔
`RegularModule` / `Page.CellResolution`). -/
theorem CellResolution.cohGE_residue {C : DGCat k} {ι : Type} {test : ι → C.LeftModule}
    {V : C.LeftModule} (R : CellResolution test V)
    {κ : Type} [Ring κ] [Algebra k κ] (ε : DGFunctor C (ofAlgebra κ))
    (h : ∀ l, (barTensor ε.residueModule (test l)).CohGE 0) :
    (barTensor ε.residueModule V).CohGE 0 :=
  R.cohGE_tensor ε.residueModule h

/-- Unifying the relative and absolute forms of Lemma X:11.2: if every test module in a
`CellResolution` has relative bound `0` and the regular right module `C.coyoneda a` is
connective, then `V.obj a` has cohomology in `δ ≥ 0`. -/
theorem CellResolution.cohGE_obj_of_relative {C : DGCat k} {ι : Type} {test : ι → C.LeftModule}
    {V : C.LeftModule} (R : CellResolution test V) (a : C.Obj)
    (h : ∀ l, (test l).HasRelativeBound 0) (hreg : (C.coyoneda a).CohGE 0) :
    (V.obj a).CohGE 0 :=
  GComplex.CohGE.of_surjective (coyonedaAug V a) (coyonedaAug_quasiIso V a).2
    (R.hasRelativeBound h (C.coyoneda a) hreg)

variable [CharZero k]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}
  (P : PageEstimate M)

/-- The localized empty filling element of `P.omit3f.restrictLeft M.Kf` at `P.lower.obj P.ptF`. -/
abbrev localizedKO : ((P.omit3f.restrictLeft M.Kf).obj (P.lower.obj P.ptF)).V :=
  M.Kf.elemAt P.lower_pt M.kOf

/-- The localized empty filling element is closed. -/
theorem localizedKO_closed :
    ((P.omit3f.restrictLeft M.Kf).obj (P.lower.obj P.ptF)).d (localizedKO P) = 0 :=
  M.Kf.elemAt_closed P.lower_pt M.kOf_closed

/-- The localized empty filling element has bidegree `(0, 0)`. -/
theorem localizedKO_deg :
    localizedKO P ∈ ((P.omit3f.restrictLeft M.Kf).obj (P.lower.obj P.ptF)).deg 0 0 :=
  M.Kf.elemAt_deg P.lower_pt M.kOf_deg

/-- The action of `R'_f` on the localized empty filling of `O`, `r ↦ r • k_O^f`
(final-localization counterpart of `PageEstimate.emptyAction`). -/
abbrev localizedEmptyAction :
    GComplex.Hom (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF))
      ((P.omit3f.restrictLeft M.Kf).obj (P.lower.obj P.ptF)) :=
  (P.omit3f.restrictLeft M.Kf).ofElementApp (P.lower.obj P.ptF) (localizedKO P)
    (localizedKO_closed P) (localizedKO_deg P) (P.lower.obj P.ptF)

/-- **Regular freeness at the final localization `R'_f`**: the degree-zero cohomology
`H_δ^0(R'_f)` acts freely on the class of the localized empty filling of `O`. -/
def LocalizedRegularFreeness : Prop :=
  ∀ ξ ∈ (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF)).Hδ 0,
    (localizedEmptyAction P).mapH ξ = 0 → ξ = 0

/-- Theorem X:11.1_f (`Results.localized_page_estimate`) implies `LocalizedRegularFreeness`
whenever the regular right module of `R'_f` is supported in `δ ≥ 0`. -/
theorem localized_regularFreeness
    (hreg : (P.R3f.coyoneda (P.lower.obj P.ptF)).CohGE 0) :
    LocalizedRegularFreeness P :=
  fun ξ hξ h0 => (P.omit3f.restrictLeft M.Kf).regular_injective_of_cofiber_bound
    (P.lower.obj P.ptF) (localizedKO P) (localizedKO_closed P) (localizedKO_deg P)
    (localized_page_estimate P).2 hreg ξ hξ h0

/-- Any `(0, 0)`-cocycle `τ` of `R'_f` that kills the localized empty filling on cohomology is
a coboundary under `LocalizedRegularFreeness`. -/
theorem localized_kills_empty (hfree : LocalizedRegularFreeness P)
    (τ : (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF)).V)
    (hτ : (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF)).d τ = 0)
    (hdeg : τ ∈ (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF)).deg 0 0)
    (hkill : ∃ v, ((P.omit3f.restrictLeft M.Kf).obj (P.lower.obj P.ptF)).d v =
      (P.omit3f.restrictLeft M.Kf).actL (P.lower.obj P.ptF) (P.lower.obj P.ptF)
        τ (localizedKO P)) :
    ∃ w, (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF)).d w = τ := by
  rw [← GComplex.cls_eq_zero_iff_exists _ _ hτ]
  refine hfree _ (GComplex.Hdeg_le_Hδ _ (add_zero 0) (GComplex.cls_mem_Hdeg _ hτ hdeg)) ?_
  rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists]
  exact hkill

/-- A cohomological unit of `R'_f` cannot kill the localized empty filling unless the localized
empty filling is itself a coboundary. -/
theorem localized_emptyFilling_primitive_of_unit
    (τ σ : (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF)).V)
    (hσ : (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF)).d σ = 0)
    (hσdeg : σ ∈ (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF)).deg 0 0)
    (hinv : ∃ z, (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF)).d z =
      P.R3f.compL (P.lower.obj P.ptF) (P.lower.obj P.ptF) (P.lower.obj P.ptF) σ τ -
        P.R3f.id (P.lower.obj P.ptF))
    (hkill : ∃ v, ((P.omit3f.restrictLeft M.Kf).obj (P.lower.obj P.ptF)).d v =
      (P.omit3f.restrictLeft M.Kf).actL (P.lower.obj P.ptF) (P.lower.obj P.ptF)
        τ (localizedKO P)) :
    ∃ w, ((P.omit3f.restrictLeft M.Kf).obj (P.lower.obj P.ptF)).d w = localizedKO P :=
  (P.omit3f.restrictLeft M.Kf).exists_primitive_of_unit_act (P.lower.obj P.ptF)
    (localizedKO P) (localizedKO_closed P) τ σ hσ hσdeg hinv hkill

/-- Under `LocalizedRegularFreeness`, if the unit of `R'_f` is not a coboundary, then no
cohomological unit of `R'_f` kills the localized empty filling. -/
theorem localized_unit_act_emptyFilling_ne_zero (hfree : LocalizedRegularFreeness P)
    (hne : ¬ ∃ w, (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF)).d w =
      P.R3f.id (P.lower.obj P.ptF))
    (τ σ : (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF)).V)
    (hσ : (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF)).d σ = 0)
    (hσdeg : σ ∈ (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF)).deg 0 0)
    (hinv : ∃ z, (P.R3f.Hom (P.lower.obj P.ptF) (P.lower.obj P.ptF)).d z =
      P.R3f.compL (P.lower.obj P.ptF) (P.lower.obj P.ptF) (P.lower.obj P.ptF) σ τ -
        P.R3f.id (P.lower.obj P.ptF)) :
    ¬ ∃ v, ((P.omit3f.restrictLeft M.Kf).obj (P.lower.obj P.ptF)).d v =
      (P.omit3f.restrictLeft M.Kf).actL (P.lower.obj P.ptF) (P.lower.obj P.ptF)
        τ (localizedKO P) := by
  intro hkill
  have hk := localized_emptyFilling_primitive_of_unit P τ σ hσ hσdeg hinv hkill
  refine hne (localized_kills_empty P hfree (P.R3f.id (P.lower.obj P.ptF))
    (P.R3f.id_closed (P.lower.obj P.ptF)) (P.R3f.id_deg (P.lower.obj P.ptF)) ?_)
  rwa [(P.omit3f.restrictLeft M.Kf).id_actL]

/-- **Localized empty-filling nonvanishing from a single connective test module**
(final-localization counterpart of `RegularModule.emptyFilling_ne_zero_of_test`, proved via
`Results.localized_page_estimate`). -/
theorem localized_emptyFilling_ne_zero_of_test (N : P.R3f.RightModule) (hN : N.CohGE 0)
    (ξ : (N.obj (P.lower.obj P.ptF)).H) (hξ : ξ ∈ (N.obj (P.lower.obj P.ptF)).Hδ 0)
    (hne : ξ ≠ 0) :
    ¬ ∃ w, ((P.omit3f.restrictLeft M.Kf).obj (P.lower.obj P.ptF)).d w = localizedKO P :=
  (P.omit3f.restrictLeft M.Kf).not_primitive_of_cofiber_bound (P.lower.obj P.ptF)
    (localizedKO P) (localizedKO_closed P) (localizedKO_deg P)
    (localized_page_estimate P).2 N hN ξ hξ hne

/-- **Bridge `Results.page_estimate` ↔ `ResidueModule`**:
for EVERY nontrivial augmentation `ε : P.R3o → ofAlgebra κ`, the ordinary empty filling yields
a nonzero class `1 ⊗ k_O ≠ 0` in the derived residue fiber `κ ⊗^L_{R'_o} K_O(e)_o`. -/
theorem residue_emptyFilling_barClass_ne_zero {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor P.R3o (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0) :
    barClass ε.residueModule (P.omit3o.restrictLeft S.Kmod) P.pt3o (ε.residueOne P.pt3o)
      P.kO3 (ε.residueOne_closed P.pt3o) P.kO3_closed P.kO3_deg ≠ 0 :=
  (P.omit3o.restrictLeft S.Kmod).residue_pair_ne_zero_of_bound P.pt3o P.kO3 P.kO3_closed
    P.kO3_deg ε h1 (page_estimate P).2

/-- **Bridge `RegularModule` ↔ `ResidueModule` ↔ `Results`**:
from any nontrivial augmentation `ε : P.R3o → ofAlgebra κ`, the ordinary empty filling `k_O`
is not a coboundary in `K_O(e)_o` (no hypothesis on the regular module of `R'_o` needed). -/
theorem emptyFilling_ne_zero_of_augmentation {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor P.R3o (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0) :
    ¬ ∃ w, ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).d w = P.kO3 :=
  P.emptyFilling_ne_zero_of_test ε.residueModule ε.residueModule_cohGE _
    (ε.residueOne_mem P.pt3o) (ε.residueOne_ne_zero P.pt3o h1)

/-- **Bridge `Results.localized_page_estimate` ↔ `ResidueModule`**:
for EVERY nontrivial augmentation `ε : P.R3f → ofAlgebra κ`, the localized empty filling yields
a nonzero class `1 ⊗ k_O^f ≠ 0` in the derived residue fiber `κ ⊗^L_{R'_f} K_f`. -/
theorem localized_residue_emptyFilling_barClass_ne_zero {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor P.R3f (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0) :
    barClass ε.residueModule (P.omit3f.restrictLeft M.Kf) (P.lower.obj P.ptF)
      (ε.residueOne (P.lower.obj P.ptF)) (localizedKO P)
      (ε.residueOne_closed (P.lower.obj P.ptF)) (localizedKO_closed P)
      (localizedKO_deg P) ≠ 0 :=
  (P.omit3f.restrictLeft M.Kf).residue_pair_ne_zero_of_bound (P.lower.obj P.ptF)
    (localizedKO P) (localizedKO_closed P) (localizedKO_deg P) ε h1
    (localized_page_estimate P).2

/-- From any nontrivial augmentation `ε : P.R3f → ofAlgebra κ`, the localized empty filling
`k_O^f` is not a coboundary in `K_f`. -/
theorem localized_emptyFilling_ne_zero_of_augmentation {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor P.R3f (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0) :
    ¬ ∃ w, ((P.omit3f.restrictLeft M.Kf).obj (P.lower.obj P.ptF)).d w = localizedKO P :=
  localized_emptyFilling_ne_zero_of_test P ε.residueModule ε.residueModule_cohGE _
    (ε.residueOne_mem (P.lower.obj P.ptF)) (ε.residueOne_ne_zero (P.lower.obj P.ptF) h1)

/-- Character-level nonvanishing at `R'_o`: if `P.R3o` is homologically nonpositive with
`H^{0,q} = 0` for `q < 0`, any nontrivial `HCharacter P.R3o κ` witnesses both derived-fiber
and chain-level nonvanishing of `k_O`. -/
theorem emptyFilling_ne_zero_of_character {κ : Type} [Ring κ] [Algebra k κ]
    (hC : P.R3o.NonpositiveHomological)
    (hq : ∀ a b q, q < 0 → (P.R3o.Hom a b).Hdeg 0 q = ⊥)
    (X : HCharacter P.R3o κ) (h1 : (1 : κ) ≠ 0) :
    barClass (HCharacter.residueModule X hC hq) (P.omit3o.restrictLeft S.Kmod) P.pt3o
      ((X.toFunctor hC hq).residueOne P.pt3o) P.kO3
      ((X.toFunctor hC hq).residueOne_closed P.pt3o) P.kO3_closed P.kO3_deg ≠ 0 ∧
      ¬ ∃ w, ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).d w = P.kO3 :=
  ⟨residue_emptyFilling_barClass_ne_zero P (X.toFunctor hC hq) h1,
    emptyFilling_ne_zero_of_augmentation P (X.toFunctor hC hq) h1⟩

/-- Character-level nonvanishing at `R'_f`: if `P.R3f` is homologically nonpositive with
`H^{0,q} = 0` for `q < 0`, any nontrivial `HCharacter P.R3f κ` witnesses both derived-fiber
and chain-level nonvanishing of the localized empty filling `k_O^f`. -/
theorem localized_emptyFilling_ne_zero_of_character {κ : Type} [Ring κ] [Algebra k κ]
    (hC : P.R3f.NonpositiveHomological)
    (hq : ∀ a b q, q < 0 → (P.R3f.Hom a b).Hdeg 0 q = ⊥)
    (X : HCharacter P.R3f κ) (h1 : (1 : κ) ≠ 0) :
    barClass (HCharacter.residueModule X hC hq) (P.omit3f.restrictLeft M.Kf) (P.lower.obj P.ptF)
      ((X.toFunctor hC hq).residueOne (P.lower.obj P.ptF)) (localizedKO P)
      ((X.toFunctor hC hq).residueOne_closed (P.lower.obj P.ptF)) (localizedKO_closed P)
      (localizedKO_deg P) ≠ 0 ∧
      ¬ ∃ w, ((P.omit3f.restrictLeft M.Kf).obj (P.lower.obj P.ptF)).d w = localizedKO P :=
  ⟨localized_residue_emptyFilling_barClass_ne_zero P (X.toFunctor hC hq) h1,
    localized_emptyFilling_ne_zero_of_augmentation P (X.toFunctor hC hq) h1⟩

/-- **Section 4 Bundled Package (`RegularResidueResultsPackage`)**:
unifies `RegularModule`, `ResidueModule`, and `Results` for any `P : PageEstimate M` into one
cohesive Theorem 11.1 / 11.1_f / 13.1 test-module package. -/
structure RegularResidueResultsPackage (P : PageEstimate M) : Prop where
  /-- Theorem 11.1 at the ordinary localization `R'_o` (`Results.page_estimate`). -/
  ordinary_estimate :
    (P.omit3o.restrictLeft S.Kmod).HasRelativeBound 0 ∧
      (LeftModule.cone ((P.omit3o.restrictLeft S.Kmod).ofElement P.pt3o P.kO3
        P.kO3_closed P.kO3_deg)).HasRelativeBound 0
  /-- Theorem 11.1_f at the final localization `R'_f` (`Results.localized_page_estimate`). -/
  localized_estimate :
    (P.omit3f.restrictLeft M.Kf).HasRelativeBound 0 ∧
      (LeftModule.cone ((P.omit3f.restrictLeft M.Kf).ofElement (P.lower.obj P.ptF)
        (localizedKO P) (localizedKO_closed P) (localizedKO_deg P))).HasRelativeBound 0
  /-- Theorem 13.1 survival under sewing and injectivity of `M.scalFin`. -/
  survival : M.Wfin.CohGE 0 ∧ Function.Injective M.scalFin
  /-- Regular-module freeness at `R'_o` when `R3o.coyoneda P.pt3o` is connective. -/
  regular_free_ordinary : (P.R3o.coyoneda P.pt3o).CohGE 0 → P.RegularFreeness
  /-- Regular-module freeness at `R'_f` when `R3f.coyoneda (P.lower.obj P.ptF)` is connective. -/
  regular_free_localized :
    (P.R3f.coyoneda (P.lower.obj P.ptF)).CohGE 0 → LocalizedRegularFreeness P
  /-- Absolute cell-resolution bounds at the base object (`RegularModule`). -/
  cells_absolute : (∀ l, ((P.test l).obj P.pt3o).CohGE 0) →
    P.RegularFreeness ∧ ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).CohGE 0
  /-- Derived residue-fiber and chain-level nonvanishing at `R'_o` for every augmentation. -/
  ordinary_residue_ne_zero : ∀ {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor P.R3o (ofAlgebra κ)), (1 : κ) ≠ 0 →
      barClass ε.residueModule (P.omit3o.restrictLeft S.Kmod) P.pt3o (ε.residueOne P.pt3o)
        P.kO3 (ε.residueOne_closed P.pt3o) P.kO3_closed P.kO3_deg ≠ 0 ∧
        ¬ ∃ w, ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).d w = P.kO3
  /-- Derived residue-fiber and chain-level nonvanishing at `R'_f` for every augmentation. -/
  localized_residue_ne_zero : ∀ {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor P.R3f (ofAlgebra κ)), (1 : κ) ≠ 0 →
      barClass ε.residueModule (P.omit3f.restrictLeft M.Kf) (P.lower.obj P.ptF)
        (ε.residueOne (P.lower.obj P.ptF)) (localizedKO P)
        (ε.residueOne_closed (P.lower.obj P.ptF)) (localizedKO_closed P)
        (localizedKO_deg P) ≠ 0 ∧
        ¬ ∃ w, ((P.omit3f.restrictLeft M.Kf).obj (P.lower.obj P.ptF)).d w = localizedKO P

/-- Canonical construction of `RegularResidueResultsPackage` from `P : PageEstimate M`. -/
theorem RegularResidueResultsPackage.ofPageEstimate (P : PageEstimate M) :
    RegularResidueResultsPackage P where
  ordinary_estimate := page_estimate P
  localized_estimate := localized_page_estimate P
  survival := ⟨P.thm_13_1.1, P.scalFin_injective⟩
  regular_free_ordinary := P.regularFreeness
  regular_free_localized := localized_regularFreeness P
  cells_absolute h := ⟨P.regularFreeness_of_cells h, P.cohGE_of_cells h⟩
  ordinary_residue_ne_zero ε h1 :=
    ⟨residue_emptyFilling_barClass_ne_zero P ε h1,
      emptyFilling_ne_zero_of_augmentation P ε h1⟩
  localized_residue_ne_zero ε h1 :=
    ⟨localized_residue_emptyFilling_barClass_ne_zero P ε h1,
      localized_emptyFilling_ne_zero_of_augmentation P ε h1⟩

end CellAndPageResults

end RegularResidueResults

/-! ## Section 5: Master Page-Estimate Support & Truncation Unifying Assembly -/

section MasterAssembly

/-! ### 5.1 Conditional Assembly from `SupportInputs` & `CellResolution` -/

section EndToEndSupportPipeline

variable {k : Type} [Field k]

/-- **Conditional Page-Estimate Support & Truncation Input Structure
(`PageEstimateFromSupportInputs`)**: bundles a `PageTestGeometry R pt` over a homologically
nonpositive dg category `R`, its `SupportDerivationTestPackage` (`SupportInputs` on upper
truncations), counit `CellResolution`s for a cap module `Kmod` and its vacuum cofiber, and
first-jet base-change comparisons along a localization functor `loc : R → R'` (without assuming a
pre-assembled `PageEstimate M`). -/
structure PageEstimateFromSupportInputs (R R' : DGCat k) (pt : R.Obj) (pt' : R'.Obj) where
  /-- The placed four-holed page geometry over `R`. -/
  geom : PageTestGeometry R pt
  /-- Full Section 11.2–11.6 `SupportInputs` on every good upper truncation. -/
  supportPkg : SupportDerivationTestPackage geom
  /-- The cap left module over `R`. -/
  Kmod : R.LeftModule
  /-- The empty-filling cocycle at `pt`. -/
  kO : (Kmod.obj pt).V
  kO_closed : (Kmod.obj pt).d kO = 0
  kO_deg : kO ∈ (Kmod.obj pt).deg 0 0
  /-- Counit cell resolution of `Kmod` by `geom.test`. -/
  resK : CellResolution geom.test Kmod
  /-- Counit cell resolution of the vacuum cofiber by `geom.test`. -/
  resCone : CellResolution geom.test (LeftModule.cone (Kmod.ofElement pt kO kO_closed kO_deg))
  /-- First-jet localization functor `R → R'`. -/
  loc : DGFunctor R R'
  /-- Localized cap left module over `R'`. -/
  Kf : R'.LeftModule
  /-- Localized empty-filling cocycle at `pt'`. -/
  kOf : (Kf.obj pt').V
  kOf_closed : (Kf.obj pt').d kOf = 0
  kOf_deg : kOf ∈ (Kf.obj pt').deg 0 0
  /-- Base-change comparison for the cap module along `loc`. -/
  compK : ∀ T : R'.RightModule,
    GComplex.QuasiIsomorphic (barTensor (loc.restrictRight T) Kmod) (barTensor T Kf)
  /-- Base-change comparison for the vacuum cofiber along `loc`. -/
  compCone : ∀ T : R'.RightModule,
    GComplex.QuasiIsomorphic
      (barTensor (loc.restrictRight T)
        (LeftModule.cone (Kmod.ofElement pt kO kO_closed kO_deg)))
      (barTensor T (LeftModule.cone (Kf.ofElement pt' kOf kOf_closed kOf_deg)))

/-- **Conditional Support & Truncation Summary Theorem from `PageEstimateFromSupportInputs`**:
given `PageEstimateFromSupportInputs`, derives:
1. `PageTestModel` and `∀ l, (geom.test l).HasRelativeBound 0` (`UpperTruncation`, `UpperSeries`,
   `ElementaryBound`, `TestedShift`, `TestSupport`, `Support`, `SupportDerivation`, `TestModel`);
2. Ordinary relative bounds for both `Kmod` and its vacuum cofiber (`CellResolution`);
3. First-jet localized relative bounds for both `Kf` and its vacuum cofiber (`Interfaces`);
4. Regular-module freeness at `R` and `R'` (`RegularModule`);
5. Derived residue-fiber and chain-level nonvanishing at every nontrivial augmentation and
   `HCharacter` of `R` and `R'` (`ResidueModule`). -/
theorem PageEstimateFromSupportInputs.master {R R' : DGCat k} {pt : R.Obj} {pt' : R'.Obj}
    (E : PageEstimateFromSupportInputs R R' pt pt') :
    (∀ l : E.geom.Label, (E.geom.test l).HasRelativeBound 0) ∧
      (E.Kmod.HasRelativeBound 0 ∧
        (LeftModule.cone (E.Kmod.ofElement pt E.kO E.kO_closed E.kO_deg)).HasRelativeBound 0) ∧
      (E.Kf.HasRelativeBound 0 ∧
        (LeftModule.cone
          (E.Kf.ofElement pt' E.kOf E.kOf_closed E.kOf_deg)).HasRelativeBound 0) ∧
      ((R.coyoneda pt).CohGE 0 →
        ∀ ξ ∈ (R.Hom pt pt).Hδ 0,
          (E.Kmod.ofElementApp pt E.kO E.kO_closed E.kO_deg pt).mapH ξ = 0 → ξ = 0) ∧
      ((R'.coyoneda pt').CohGE 0 →
        ∀ ξ ∈ (R'.Hom pt' pt').Hδ 0,
          (E.Kf.ofElementApp pt' E.kOf E.kOf_closed E.kOf_deg pt').mapH ξ = 0 → ξ = 0) ∧
      (∀ {κ : Type} [Ring κ] [Algebra k κ] (ε : DGFunctor R (ofAlgebra κ)), (1 : κ) ≠ 0 →
        barClass ε.residueModule E.Kmod pt (ε.residueOne pt) E.kO
          (ε.residueOne_closed pt) E.kO_closed E.kO_deg ≠ 0 ∧
          ¬ ∃ w, (E.Kmod.obj pt).d w = E.kO) ∧
      (∀ {κ : Type} [Ring κ] [Algebra k κ] (ε' : DGFunctor R' (ofAlgebra κ)), (1 : κ) ≠ 0 →
        barClass ε'.residueModule E.Kf pt' (ε'.residueOne pt') E.kOf
          (ε'.residueOne_closed pt') E.kOf_closed E.kOf_deg ≠ 0 ∧
          ¬ ∃ w, (E.Kf.obj pt').d w = E.kOf) := by
  have htests : ∀ l : E.geom.Label, (E.geom.test l).HasRelativeBound 0 :=
    E.supportPkg.relative_bound
  have hK : E.Kmod.HasRelativeBound 0 := E.resK.hasRelativeBound htests
  have hCone :
      (LeftModule.cone (E.Kmod.ofElement pt E.kO E.kO_closed E.kO_deg)).HasRelativeBound 0 :=
    E.resCone.hasRelativeBound htests
  have hKf : E.Kf.HasRelativeBound 0 :=
    transfer_relative_bound E.loc E.Kmod E.Kf 0 E.compK hK
  have hConef :
      (LeftModule.cone (E.Kf.ofElement pt' E.kOf E.kOf_closed E.kOf_deg)).HasRelativeBound 0 :=
    transfer_relative_bound E.loc _ _ 0 E.compCone hCone
  refine ⟨htests, ⟨hK, hCone⟩, ⟨hKf, hConef⟩, ?_, ?_, ?_, ?_⟩
  · intro hreg ξ hξ h0
    exact E.Kmod.regular_injective_of_cofiber_bound pt E.kO E.kO_closed E.kO_deg hCone hreg ξ hξ h0
  · intro hreg' ξ hξ h0
    exact E.Kf.regular_injective_of_cofiber_bound pt' E.kOf E.kOf_closed E.kOf_deg
      hConef hreg' ξ hξ h0
  · intro κ _ _ ε h1
    exact ⟨E.Kmod.residue_pair_ne_zero_of_bound pt E.kO E.kO_closed E.kO_deg ε h1 hCone,
      E.Kmod.not_primitive_of_cofiber_bound pt E.kO E.kO_closed E.kO_deg hCone ε.residueModule
        ε.residueModule_cohGE _ (ε.residueOne_mem pt) (ε.residueOne_ne_zero pt h1)⟩
  · intro κ _ _ ε' h1
    exact ⟨E.Kf.residue_pair_ne_zero_of_bound pt' E.kOf E.kOf_closed E.kOf_deg ε' h1 hConef,
      E.Kf.not_primitive_of_cofiber_bound pt' E.kOf E.kOf_closed E.kOf_deg hConef
        ε'.residueModule ε'.residueModule_cohGE _ (ε'.residueOne_mem pt')
        (ε'.residueOne_ne_zero pt' h1)⟩

end EndToEndSupportPipeline

/-! ### 5.2 Master Combinatorial, Truncation, and `PageEstimate` Certificates -/

/-- **Master Combinatorial Braid, Framing & Switch-Table Certificate**:
unifies `Braid`, `Framing`, and `SupportDerivation.Closures` in a single top-level theorem. -/
theorem master_braid_framing_closures_certificate :
    (FreeGroup.reduce boundaryWord = []) ∧
      (FreeGroup.mk boundaryWord = (1 : FreeGroup Edge)) ∧
      (wordWinding boundaryWord = 0) ∧
      (∀ c : Chord, (2 * (midpointQuarter c).1) % 4 = 0 ∧
        (2 - 2 * (midpointQuarter c).2) % 4 = 0) ∧
      (∀ c d : Chord,
        (midpointQuarter c).1 % 4 = (midpointQuarter d).1 % 4 →
        (midpointQuarter c).2 % 4 = (midpointQuarter d).2 % 4 → c = d) ∧
      (∀ c : Closure, normalHalfTurns (closureTrace c) % 2 = 0) ∧
      (∀ p : Piece, angularTwice p .I < angularTwice p .H) ∧
      (∀ fiber qCount,
        (fillingSlope fiber (qCount + if useQ qCount then 1 else 0 : ℕ)).1 % 2 = 1) ∧
      (∀ p sc, (switchBound p sc).nonnegative ∧
        switchBound p sc =
          if (switchCaseToClosures sc).cored then .killed
          else .finite (1 + (switchCaseToClosures sc).outside)) ∧
      (∀ r : Closures, r.cored = true ∨ 1 + r.outside = 0) ∧
      (1 + (-1) + framingDelta (closureTrace .lowerI ++ [⟨1, 1⟩, ⟨-1, -1⟩]) +
        framingDelta (closureTrace .middleHoop) + framingDelta (closureTrace .upperH) < 0) :=
  ⟨boundaryWord_reduces, boundaryWord_identity, boundaryWord_marking,
    branch_midpoints_fixed, branch_midpoints_distinct,
    traces_integral, angularTwice_I_lt_H, chosen_core_fillingSlope_odd,
    fun p sc => ⟨switches_nonnegative p sc, switchBound_eq_closures p sc⟩,
    fun r => by
      rcases r.total with h | h
      · exact Or.inl h
      · exact Or.inr (by omega),
    extra_positive_twist_lowerI_negative⟩

/-- **Master Truncation, UpperSeries, Elementary & Support-Derivation Theorem**:
unifies `UpperTruncation`, `UpperSeries`, `ElementaryBound`, `TestedShift`, `TestSupport`,
`Support`, `SupportDerivation`, and `TestModel` over any dg category `C` with
`∀ a b, (C.Hom a b).CohHLE 0`. -/
theorem master_truncation_series_support_theorem {k : Type} [Field k] (C : DGCat k)
    (hC : ∀ a b, (C.Hom a b).CohHLE 0) :
    UpperTruncationSeriesPackage C ∧
      (∀ (T : C.RightModule) (L : C.LeftModule) (d : ℤ),
        (∀ n : ℕ,
          (barTensor ((C.nonpositiveModelIncl.restrictRight T).upperTruncation
            C.nonpositiveModel_nonpositive n)
            (C.nonpositiveModelIncl.restrictLeft L)).CohGE d) →
        (barTensor T L).CohGE d) ∧
      (∀ (pt : C.Obj) (a b : ℤ),
        ElementaryWidthZeroCert pt (a + b) a ((C.yoneda pt).bishift a b)) ∧
      (∀ (offset N : ℤ),
        ∃ t : ℤ, 0 < |t| ∧ 0 < |t + offset| ∧ N < |t| + |t + offset|) :=
  ⟨UpperTruncationSeriesPackage.ofHomUpper C hC,
    fun T L d h => barTensor_cohGE_of_nonpositiveModel_truncations hC T L d h,
    fun pt a b => ElementaryWidthZeroCert.of_yoneda pt a b,
    crossing_counts_sum_grow⟩

section MasterPageEstimateCertificate

variable {k : Type} [Field k] [CharZero k]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}

/-- **Master Page-Estimate Support & Truncation Certificate (`PageEstimateMasterCertificate`)**:
top-level structure unifying all 14 `Paper.PageEstimate` leaves for any `P : PageEstimate M`. -/
structure PageEstimateMasterCertificate (P : PageEstimate M) : Prop where
  /-- Pillowcase braid, marking, framing, angular-slope, and `Closures` certificates
  (`Braid`, `Framing`, `SupportDerivation.Closures`). -/
  braid_framing_closures :
    (FreeGroup.mk boundaryWord = (1 : FreeGroup Edge)) ∧
      (wordWinding boundaryWord = 0) ∧
      (∀ p sc, (switchBound p sc).nonnegative ∧
        switchBound p sc =
          if (switchCaseToClosures sc).cored then .killed
          else .finite (1 + (switchCaseToClosures sc).outside))
  /-- All geometric page tests `P.test l` (and every relift) have relative bound zero
  (`Support`, `TestModel`, `TestSupport`, `TestedShift`, `SupportDerivation`). -/
  page_tests_bound : ∀ (l : P.PageLabel) (a : l.Relift), (P.test a.val).HasRelativeBound 0
  /-- Complete Theorem 11.1, Theorem 11.1_f, Theorem 13.1, regular-freeness, cell-resolution,
  and residue-fiber nonvanishing package (`Interfaces`, `RegularModule`, `ResidueModule`,
  `Results`). -/
  results_pkg : RegularResidueResultsPackage P

/-- Canonical construction of `PageEstimateMasterCertificate` from `P : PageEstimate M`. -/
theorem PageEstimateMasterCertificate.ofPageEstimate (P : PageEstimate M) :
    PageEstimateMasterCertificate P where
  braid_framing_closures :=
    ⟨boundaryWord_identity, boundaryWord_marking,
      fun p sc => ⟨switches_nonnegative p sc, switchBound_eq_closures p sc⟩⟩
  page_tests_bound _ a := P.pageTests.relative_bound a.val
  results_pkg := RegularResidueResultsPackage.ofPageEstimate P

/-- **Combined Page-Estimate Summary Theorem (`master_page_estimate_support_truncation_assembly`)**:
given `P : PageEstimate M`, a cleaved polygon bar bound `B : CleavedBarBound C`, and an
elementary width-zero certificate `hE : ElementaryWidthZeroCert P.pt3o n i E` over `P.R3o`,
combines the Theorem 11.1, Theorem 11.1_f, §§11.2–11.6, and Theorem 13.1 consequences across the
14 `Paper.PageEstimate` modules. -/
theorem master_page_estimate_support_truncation_assembly (P : PageEstimate M)
    {J : DGCat k} {N : P.R3o.RightModule} {cable : J.LeftModule} {legVac : J.Obj}
    {C : CleavedPolygonModel N cable legVac} (B : CleavedBarBound C)
    {n i : ℤ} {E : P.R3o.LeftModule} (hE : ElementaryWidthZeroCert P.pt3o n i E) :
    PageEstimateMasterCertificate P ∧
      N.CohGE 0 ∧
      (barTensor N E).CohGE n ∧
      (∀ u : ℤ, (N.obj P.pt3o).CohHLE u →
        (barTensor N E).CohHLE (u + i) ∧
          ∀ h q, q < n - (u + i) → (barTensor N E).Hdeg h q = ⊥) ∧
      ((P.omit3o.restrictLeft S.Kmod).HasRelativeBound 0 ∧
        (P.omit3f.restrictLeft M.Kf).HasRelativeBound 0) ∧
      (M.Wfin.CohGE 0 ∧ Function.Injective M.scalFin) := by
  have hN : N.CohGE 0 := B.cohGE
  have hcert := PageEstimateMasterCertificate.ofPageEstimate P
  refine ⟨hcert, hN, hE.lower.cohGE hN, ?_,
    ⟨(page_estimate P).1, (localized_page_estimate P).1⟩,
    ⟨P.thm_13_1.1, P.scalFin_injective⟩⟩
  intro u hu
  have hstrip := hE.coh_bidegree_strip hN hu
  exact ⟨hstrip.2.1, hstrip.2.2⟩

end MasterPageEstimateCertificate

end MasterAssembly

end ExoticS4.PageEstimate.PageEstimateSupportTruncationAssembly
