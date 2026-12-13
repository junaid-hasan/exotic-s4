module

public import ExoticS4.Lib.Gluing.SweepAlgebra.Character
public import ExoticS4.Lib.Lasagna.Scalar
public import ExoticS4.Paper.Detection
public import ExoticS4.Paper.Characters.DetectionPrimes
public import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# The coefficient test at a marked cuff

The bent one-arc Hom tests the ordinary marking of F l.1294–1302. X l.1998–2024
retains the rational denominators when extending the pin field. We test invertibility
at a specified cuff, then assemble the remaining constructors on a common chain
model for X l.8156–8173.
-/

@[expose] public section

open scoped TensorProduct Polynomial

namespace ExoticS4.Spikes.U17

open SweepAlgebra

/-- The two graded pieces of the bent one-arc Hom exclude a scalar label
(F l.1205–1212, 1294–1302). -/
theorem scalar_fails_bend (T : Gl2DiskTheory ℂ) :
    let oneArc := Matching.oneArc
    let C := (T.disk 1).Hom (T.web oneArc) (T.web oneArc)
    IsEmpty (ℂ ≃ₗ[ℂ] (C.Hdeg 0 0 × C.Hdeg 0 2)) := by
  intro oneArc C
  have ranks (q : ℤ) : Module.finrank ℂ (C.Hdeg 0 q) = arcRank 1 1 q :=
    (T.hom_rank 1 oneArc oneArc q).trans (congrArg (arcRank 1 · q) oneArc.circleCount_self)
  have (q : ℤ) : Module.Finite ℂ (C.Hdeg 0 q) := T.hom_finite 1 oneArc oneArc q
  refine ⟨fun e => ?_⟩
  have dim : Module.finrank ℂ ℂ = Module.finrank ℂ (C.Hdeg 0 0 × C.Hdeg 0 2) := e.finrank_eq
  rw [Module.finrank_self, Module.finrank_prod, ranks, ranks] at dim
  exact (by decide : 1 ≠ arcRank 1 1 0 + arcRank 1 1 2) dim

/-- The production C3 marking cannot be instantiated with the scalar lasagna algebra
(F l.1205–1212, 1294–1302). -/
theorem no_scalar_marking (T : Gl2DiskTheory ℂ) (U : CoherentDiskAlgebra ℂ T) :
    IsEmpty (SignedBallMarking U (LasagnaTheory.scalar ℂ)) :=
  ⟨fun M => (scalar_fails_bend T).false (((M.label _).trans
    (M.evaluator.bend Matching.oneArc Matching.oneArc).symm).trans M.evaluator.oneArcParts.symm)⟩

/-- Over the two evaluations of a common rational variable, balancing identifies the
letters. Both evaluations are injective, so the balanced algebra is nonzero.
This tests the scalar extension in X l.2017–2024. -/
theorem not_isUnit_tensor_sub {K E : Type*} [Field K] [CharZero K] [Field E] [CharZero E]
    {c : K} {p : E} (hc : Transcendental ℚ c) (hp : Transcendental ℚ p) :
    ¬ IsUnit ((1 : K) ⊗ₜ[ℚ] p - c ⊗ₜ[ℚ] (1 : E)) := by
  let : Algebra ℚ[X] K := (Polynomial.aeval (R := ℚ) c).toRingHom.toAlgebra
  let : Algebra ℚ[X] E := (Polynomial.aeval (R := ℚ) p).toRingHom.toAlgebra
  have : Nontrivial (K ⊗[ℚ[X]] E) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain ℚ[X] K E
      (transcendental_iff_injective.mp hc) (transcendental_iff_injective.mp hp)
  let φ := Algebra.TensorProduct.mapOfCompatibleSMul ℚ[X] ℚ ℚ K E
  have balanced := Algebra.TensorProduct.algebraMap_apply' (A := K) (B := E) (Polynomial.X : ℚ[X])
  change Polynomial.aeval c Polynomial.X ⊗ₜ[ℚ[X]] (1 : E) =
    (1 : K) ⊗ₜ[ℚ[X]] Polynomial.aeval p Polynomial.X at balanced
  have hz : φ ((1 : K) ⊗ₜ[ℚ] p - c ⊗ₜ[ℚ] (1 : E)) = 0 := by
    simpa only [map_sub, Algebra.TensorProduct.mapOfCompatibleSMul_tmul, sub_eq_zero,
      Polynomial.aeval_X, φ] using balanced.symm
  exact fun hu => (hu.map φ).ne_zero hz

/-- Even after inverting every rational denominator that passes the joint test, a
transcendental scalar shift need not be a unit after extension (X l.2017–2024). -/
theorem not_isUnit_after_localization {A K E : Type*} [CommRing A] [Algebra ℚ A]
    [Field K] [CharZero K] [Field E] [CharZero E] (v : A →ₐ[ℚ] E) (a : A) {c : K}
    (hc : Transcendental ℚ c) (hp : Transcendental ℚ (v a)) :
    ¬ IsUnit ((1 : K) ⊗ₜ[ℚ] algebraMap A (Localization (pinDenominators v.toRingHom)) a -
      c ⊗ₜ[ℚ] (1 : Localization (pinDenominators v.toRingHom))) := by
  let ev : Localization (pinDenominators v.toRingHom) →ₐ[ℚ] E :=
    IsLocalization.liftAlgHom (f := v)
      (fun s : pinDenominators v.toRingHom => isUnit_iff_ne_zero.mpr s.property)
  let φ := Algebra.TensorProduct.map (AlgHom.id ℚ K) ev
  have hev : ev (algebraMap A _ a) = v a := IsLocalization.lift_eq _ _
  exact fun hu => not_isUnit_tensor_sub hc hp (by
    simpa only [φ, map_sub, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, hev]
      using hu.map φ)

/-- The bar-word domain of the one-color denominator test (X l.1998–2005). On bar 45 it
contains the whole group because the handle constituent surjects. -/
abbrev Word (B : BarGroups) :=
  Σ i : Fin 3, {g : B.H i // (∃ j, g ∈ (B.incl i j).range) ∨
    g = B.ext i ∨ g = (B.ext i)⁻¹}

/-- Joint rational squared-trace test at the supplied pin (X l.2002–2024). -/
noncomputable def tracePin {B : BarGroups} (pin : MatchedPin ℂ B) :
    MvPolynomial (Word B) ℚ →ₐ[ℚ] ℂ :=
  MvPolynomial.aeval fun w => (pin.ρ w.1 w.2.val).val.trace ^ 2

/-- The first cuff of the first pair of pants on bar 45 at this very pin
(X l.1464–1475, 1998–2003). -/
noncomputable def cuff45 {B : BarGroups} (pin : MatchedPin ℂ B) : Word B :=
  let M := pin.marking 2
  let g := M.cuff (M.pants ⟨0, M.pos.1⟩ 0)
  ⟨2, g, Or.inl ⟨0, B.handle_surjective g⟩⟩

/-- For the bar-45 cuff, the previous complex-linear test in C8 asked for a unit even for
`c = -p`. It fails in the base change of the full joint rational localization
(X l.2017–2024). The comparison from geometric sweeps to symbols is a separate input. -/
theorem cuff45_counterexample {B : BarGroups} (pin : MatchedPin ℂ B) :
    let a := MvPolynomial.X (R := ℚ) (cuff45 pin)
    let v := tracePin pin
    let p := v a
    (-p ≠ p) ∧ ¬ IsUnit ((1 : ℂ) ⊗ₜ[ℚ] algebraMap _ (Localization (pinDenominators v.toRingHom)) a -
      (-p) ⊗ₜ[ℚ] (1 : Localization (pinDenominators v.toRingHom))) := by
  intro a v p
  have hp : Transcendental ℚ p := by
    simpa [p, v, a, tracePin, cuff45] using
      (pin.marking 2).transcendental_sq_trace ⟨0, (pin.marking 2).pos.1⟩ 0
  have hneg : Transcendental ℚ (-p) := fun h => hp (by simpa using h.isIntegral.neg.isAlgebraic)
  exact ⟨fun h => hp.ne_zero (CharZero.neg_eq_self_iff.mp h),
    not_isUnit_after_localization v a hneg hp⟩

/-- Remaining constructors for a fixed ordered pair once the cut evaluation and disk-to-annulus
comparison have been chosen (F l.275–280, X l.1752–1760, 8156–8173). Equalities here specify a
common chain model. Using different models requires transporting their markings first. -/
structure FixedConstructors {p q : ℕ} (G : DerivedGluingTheory ℂ) (K : KnotBarSphere p q)
    (pin : MatchedPin ℂ K.bars) (E : ClosedEvaluation ℂ G.lasagna K.X K.o K.cutY)
    (A : AnnularTheory ℂ) (tie : AnnularComparison G.gl2 A) where
  /-- Each pin marking belongs to the same factor placed in the cut sphere (X l.1456–1461). -/
  pin_bar : ∀ i, (pin.marking i).bar = (K.placedBar i).marked
  /-- The sewing for this pin on the marked sphere (X l.1991–2024). -/
  sewing : VacuumSewing G K pin
  /-- Its ordinary map comes from the fixed cut evaluation (X l.8164–8170). -/
  eval_eq : sewing.eval = E
  /-- The polygon coefficient for this sewing (X l.6357–6384). -/
  polygon : PolygonModule sewing
  /-- Its annular category is the supplied cut model (X l.1752–1760). -/
  annular_eq : polygon.annular = A
  /-- Transport along that equality also preserves the closure comparison (X l.1752–1760). -/
  tie_eq : (annular_eq ▸ polygon.annularTie) = tie
  /-- The page, including its pointed comparisons on this coefficient (X l.8132–8155). -/
  page : PageEstimate polygon
  /-- The based representatives in the chosen Heegaard pages. -/
  loops : BasedPageLoops pin
  /-- The localized bar on the three marked page cuts of this same sphere. -/
  pageSewing : DetectionPageSewing sewing loops (CapLift.ofPolygonPairs sewing.eval)
  /-- The peripheral and based group markings of the same sphere. -/
  groups : SphereGroupMarking K
  /-- The ordinary rational theory and its maps after extending to the pin field. -/
  ordinary : RationalFillingComparison G.lasagna K
  /-- The pointed module comparisons used by the final page estimate. -/
  finalComparison : FinalSewingComparison page

variable {p q : ℕ} {G : DerivedGluingTheory ℂ} {K : KnotBarSphere p q} {pin : MatchedPin ℂ K.bars}
    {E : ClosedEvaluation ℂ G.lasagna K.X K.o K.cutY} {A : AnnularTheory ℂ}
    {tie : AnnularComparison G.gl2 A}

/-- Assemble the original existential's inner record over this fixed theory (X l.8156–8180).
The construction keeps the supplied polygon and page, including their pointed comparisons. -/
def FixedConstructors.setupAt (C : FixedConstructors G K pin E A tie)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) :
    DetectionSetup G where
  p₁ := p
  p₂ := q
  prime₁ := hp
  prime₂ := hq
  distinct := hne
  five_le₁ := hp5
  five_le₂ := hq5
  ordinary := C.ordinary
  loops := C.loops
  pageSewing := C.pageSewing
  groups := C.groups
  sphere := K
  pin := pin
  cutEvaluation := E
  eval_eq := C.eval_eq
  annular := A
  annularComparison := tie
  annular_eq := C.annular_eq
  annularComparison_eq := C.tie_eq
  finalComparison := C.finalComparison
  pin_bar := C.pin_bar
  sewing := C.sewing
  polygon := C.polygon
  page := C.page

/-- Historical (7,13) assembly regression, X l.8156–8173. -/
def FixedConstructors.setup {K : KnotBarSphere 7 13} {pin : MatchedPin ℂ K.bars}
    {E : ClosedEvaluation ℂ G.lasagna K.X K.o K.cutY} (C : FixedConstructors G K pin E A tie) :
    DetectionSetup G :=
  C.setupAt (by decide) (by decide) (by decide) (by decide) (by decide)

open Characters.DetectionPrimes in
/-- The ordered periodic characteristic-zero candidate of U04, with local residue prime 41.
All geometric and representation constructors remain explicit inputs (X l.442–446,
1330–1331, 1359–1363). -/
def FixedConstructors.periodicSetup {K : KnotBarSphere bar03 bar12} {pin : MatchedPin ℂ K.bars}
    {E : ClosedEvaluation ℂ G.lasagna K.X K.o K.cutY} (C : FixedConstructors G K pin E A tie) :
    DetectionSetup G :=
  C.setupAt admissible.1 admissible.2.1 admissible.2.2.2.2 admissible.2.2.1 admissible.2.2.2.1

/-- On the independently specified cut evaluation the same map works for the empty
filling and every nonempty insertion, for any ordered pair admitting the constructors
(X l.8156–8173). -/
theorem FixedConstructors.marked_square {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {pin : MatchedPin ℂ K.bars} {E : ClosedEvaluation ℂ G.lasagna K.X K.o K.cutY}
    (C : FixedConstructors G K pin E A tie) :
    ∃ Φ : E.V.H →ₗ[ℂ] C.polygon.Wfin.H, ∀ j : ℕ,
      Φ (E.fromLasagna (G.lasagna.torusPairs K.X K.o (K.cap 0) j)) =
        C.polygon.scalFin (C.polygon.t 0 ^ j) := by
  exact Eq.rec (motive := fun E' _ => ∃ Φ : E'.V.H →ₗ[ℂ] C.polygon.Wfin.H, ∀ j : ℕ,
    Φ (E'.fromLasagna (G.lasagna.torusPairs K.X K.o (K.cap 0) j)) =
      C.polygon.scalFin (C.polygon.t 0 ^ j)) ⟨C.polygon.fin.mapH ∘ₗ C.sewing.toClv, fun j => by
      change C.polygon.fin.mapH (C.sewing.toClv (C.sewing.eval.torusClass (K.cap 0) j)) = _
      rw [C.sewing.toClv_torusClass j]
      exact C.polygon.fin_torus j⟩ C.eval_eq

end ExoticS4.Spikes.U17
