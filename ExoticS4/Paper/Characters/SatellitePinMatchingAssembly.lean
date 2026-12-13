import ExoticS4.Paper.Characters.DoubleTwistAffineLine
import ExoticS4.Paper.Characters.FixedKnotsAtPin
import ExoticS4.Paper.Characters.KnotBarSign
import ExoticS4.Paper.Characters.MatchingInvariantOrders
import ExoticS4.Paper.Characters.MatchingPullback
import ExoticS4.Paper.Characters.ProjectiveAutomorphisms
import ExoticS4.Paper.Characters.RetainedThetaTraces
import ExoticS4.Paper.Characters.SatellitePinActivity
import ExoticS4.Paper.CollisionRootLift
import ExoticS4.Paper.PageCuffCone

/-!
# Satellite Pin Activity, Sign Realization, Matching Pullback & Collision Root-Lift Assembly

This file unifies the ten remaining character-variety, matching-curve, page-cuff, and
collision-root-lift components of paper X §§3 & 5 (C7 → `Detection.lean:212`):

1. **Satellite pin activity, fixed knot-piece characters, retained theta traces, and
   the localized page cuff cone (`SatellitePinCertificate`):** combines
   `SatellitePinActivity` (`satellite_companionFiber_of_pin`), `FixedKnotsAtPin`
   (`SquaredCharacterAtPin`, `satellite_knot_piece_characters_eq_pin`,
   `satellite_fixed_pieces_of_knot_pins`), `RetainedThetaTraces` (`retained_theta_traces`),
   and `PageCuffCone` (`cuffWord`, `cuffSquareWord`, `read_cuff_isConj`, `cuffWords_pin`,
   `cuffCone_acyclic`).
2. **Independent knot-bar self-sign realization and `PSL₂` automorphism trace invariance
   (`KnotBarSignRealization`, `PSL2AutomorphismData`):** bridges `KnotBarSign`
   (`knotBarSign`, `knotBarSignOfExponent`, `exists_signTwist_with_traces`, `signTwist_toPGL`,
   `exists_satelliteBarGroups_self_signs`, `MatchedPoint.KnotBarPresentation.exists_self_signs`)
   with `ProjectiveAutomorphisms` (`exists_projective_semilinear`, `aut_PSL2_sq_trace`),
   proving `PSL₂`-invariance of sign twists and Frobenius squared-trace invariance across
   arbitrary self-circle sign prescriptions.
3. **Double-twist affine regularity, degree-36 Weierstrass matching orders across both charts
   of `ℙ¹`, and unique regular top-form pullback (`MatchingPullbackPackage`):** unifies
   `DoubleTwistAffineLine` (`natDegree_filled_chebyshev`, `eq_num_of_regular_affine`,
   `eq_C_of_affine_chebyshev`, `rational_constant_of_regular_affine`),
   `MatchingInvariantOrders` (`matching_finite_chart_orders`, `matching_inverse_chart_orders`,
   `matching_normalized_finite_orders`, `matching_normalized_inverse_orders`), and
   `MatchingPullback` (`mem_domain_of_valuation_stalk`, `topForms_restrict_domain_bijective`,
   `existsUnique_regular_topForm_pullback`).
4. **Nilpotent collision root-lift and Catalan binomial square-root package (Paper X Prop. 5.3,
   `CollisionRootLiftPackage`):** packages `CollisionRootLift` (`rootLift`, `rootLift_spec`,
   `existsUnique_sq_eq_and_isNilpotent_sub`, `rootLift_eq_binomialSqrt`, `rootLift_neg`,
   `rootLift_rootLift`, `map_rootLift`), adding chain coherence, round-trip reversibility,
   truncation-order independence of `binomialSqrt`, and functorial transport of packages.
-/

noncomputable section

namespace ExoticS4.Characters.SatellitePinMatchingAssembly

open Matrix Polynomial CategoryTheory AlgebraicGeometry
open scoped MatrixGroups

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-! ### 1. Satellite Pin Activity, Fixed Knot-Piece Characters & Retained Theta Traces -/

section SatellitePinCertificateSection

open SL2 KnotBar KnotBar.Satellite LinkGroup KnotBar.ProductBar KnotBar.ProductBar.ThetaBand

/-- Pinned squared-character data for a single concrete satellite knot `p`, bundling generic and
pinned `SL₂` representations, rational squared characters on the crossing-circle link and torus
companion pieces, and the three pin nondegeneracy tests (X 1276–1292). -/
structure SatelliteKnotPinData (L E : Type*) [Field L] [Field E] [Algebra (RatFunc L) E]
    (p : ℕ) where
  /-- Parity of the torus-knot companion parameter `p`. -/
  oddParam : Odd p
  /-- Size lower bound `5 ≤ 2 * p`. -/
  sizeLower : 5 ≤ 2 * p
  /-- Generic `SL₂(E)` representation of the satellite knot group. -/
  rep : SatelliteKnotGroup p →* SL₂ E
  /-- Marked specialization `SL₂(L)` representation at the pin. -/
  pin : SatelliteKnotGroup p →* SL₂ L
  /-- Base parameter of the specialization on the residue affine line. -/
  param : L
  /-- Rational squared character on the crossing-circle link piece. -/
  linkChar : LinkGroup → RatFunc L
  /-- Rational squared character on the torus-knot companion piece. -/
  companionChar : TorusKnotGroup p → RatFunc L
  /-- Regularity and pin specialization of the link squared character. -/
  linkPinned : SquaredCharacterAtPin (rep.comp (satelliteLinkHom p))
    (pin.comp (satelliteLinkHom p)) param linkChar
  /-- Regularity and pin specialization of the companion squared character. -/
  companionPinned : SquaredCharacterAtPin (rep.comp (satelliteCompanionHom p))
    (pin.comp (satelliteCompanionHom p)) param companionChar
  /-- Nonvanishing of the squared link meridian trace at the pin. -/
  meridianSqNeZero : tr (pin (satelliteLinkHom p u)) ^ 2 ≠ 0
  /-- Irreducibility test on the link generator pair at the pin. -/
  linkCommNeTwo : tr (pin (satelliteLinkHom p (u * v * u⁻¹ * v⁻¹))) ≠ 2
  /-- Irreducibility test on the companion generator pair at the pin. -/
  companionCommNeTwo :
    tr (pin (satelliteCompanionHom p
      (companionAxis p * companionB p * (companionAxis p)⁻¹ * (companionB p)⁻¹))) ≠ 2

namespace SatelliteKnotPinData

variable {L E : Type*} [Field L] [Field E] [Algebra (RatFunc L) E] {p : ℕ}

/-- In a pinned satellite knot bar, the generic image of the companion Seifert fiber is `-I`
(`SatellitePinActivity.satellite_companionFiber_of_pin`). -/
theorem companionFiber_eq_neg_one [CharZero L] [IsAlgClosed E]
    (D : SatelliteKnotPinData L E p) :
    D.rep (satelliteCompanionHom p (companionFiber p)) = -1 := by
  have h2 : (2 : L) ≠ 0 := by norm_num
  have hpair := D.companionPinned.freePair (companionAxis p) (companionB p)
  have hpin :
      tr ((D.pin.comp (satelliteCompanionHom p)) (companionAxis p) *
        (D.pin.comp (satelliteCompanionHom p)) (companionB p) *
        ((D.pin.comp (satelliteCompanionHom p)) (companionAxis p))⁻¹ *
        ((D.pin.comp (satelliteCompanionHom p)) (companionB p))⁻¹) ≠ 2 := by
    simpa only [MonoidHom.comp_apply, map_mul, map_inv] using D.companionCommNeTwo
  exact satellite_companionFiber_of_pin D.rep hpair h2 hpin

/-- Both rational squared piece characters (link and companion) are constant and equal to
their marked pin values (`FixedKnotsAtPin.satellite_knot_piece_characters_eq_pin`). -/
theorem piece_characters_eq_pin [IsAlgClosed L] [CharZero L] [IsAlgClosed E] [CharZero E]
    (D : SatelliteKnotPinData L E p) :
    (∀ w, D.linkChar w = RatFunc.C (tr (D.pin (satelliteLinkHom p w)) ^ 2)) ∧
    (∀ w, D.companionChar w = RatFunc.C (tr (D.pin (satelliteCompanionHom p w)) ^ 2)) :=
  satellite_knot_piece_characters_eq_pin D.oddParam D.sizeLower D.rep D.pin D.param
    D.linkChar D.companionChar D.linkPinned D.companionPinned
    D.meridianSqNeZero D.linkCommNeTwo D.companionCommNeTwo

/-- The rational squared trace of the shared gluing meridian is constant and equal to its
pin value on both the link side (`lJ`) and the companion side (`companionMeridian p`). -/
theorem gluingMeridian_eq_pin [IsAlgClosed L] [CharZero L] [IsAlgClosed E] [CharZero E]
    (D : SatelliteKnotPinData L E p) :
    D.linkChar lJ = RatFunc.C (tr (D.pin (satelliteGluingMeridian p)) ^ 2) ∧
    D.companionChar (companionMeridian p) =
      RatFunc.C (tr (D.pin (satelliteGluingMeridian p)) ^ 2) := by
  have hpc := D.piece_characters_eq_pin
  refine ⟨hpc.1 lJ, ?_⟩
  rw [satelliteGluingMeridian_eq_companion]
  exact hpc.2 (companionMeridian p)

/-- Combined single-knot activity and piece-rigidity theorem: the companion Seifert fiber
maps to `-I`, the generic link meridian has nonzero trace, and both piece squared characters
are fixed at their pin values. -/
theorem active_and_fixed [IsAlgClosed L] [CharZero L] [IsAlgClosed E] [CharZero E]
    (D : SatelliteKnotPinData L E p) :
    D.rep (satelliteCompanionHom p (companionFiber p)) = -1 ∧
    tr (D.rep (satelliteLinkHom p u)) ≠ 0 ∧
    (∀ w, D.linkChar w = RatFunc.C (tr (D.pin (satelliteLinkHom p w)) ^ 2)) ∧
    (∀ w, D.companionChar w = RatFunc.C (tr (D.pin (satelliteCompanionHom p w)) ^ 2)) :=
  ⟨D.companionFiber_eq_neg_one, D.linkPinned.trace_ne_zero D.meridianSqNeZero,
    D.piece_characters_eq_pin⟩

end SatelliteKnotPinData

/-- Joint pinned squared-character data for both satellite knot bars `p₁, p₂` together with an
external-word rational squared-trace family matching the four non-free piece characters. -/
structure TwoKnotBarPinData (L E : Type) [Field L] [Field E] [Algebra (RatFunc L) E]
    (p₁ p₂ : ℕ) where
  /-- Pinned squared-character data on the first satellite knot bar `p₁`. -/
  first : SatelliteKnotPinData L E p₁
  /-- Pinned squared-character data on the second satellite knot bar `p₂`. -/
  second : SatelliteKnotPinData L E p₂
  /-- External-word rational squared-trace family on `satelliteBarGroups p₁ p₂`. -/
  extTraces :
    ∀ i, ExternalWord (satelliteBarGroups p₁ p₂ first.oddParam second.oddParam) i → RatFunc L
  /-- Agreement on the link piece (piece `1`) of knot bar `0`. -/
  firstLinkEq : ∀ w, extTraces 0 (.piece 1 w) = first.linkChar w
  /-- Agreement on the companion piece (piece `2`) of knot bar `0`. -/
  firstCompEq : ∀ w, extTraces 0 (.piece 2 w) = first.companionChar w
  /-- Agreement on the link piece (piece `1`) of knot bar `1`. -/
  secondLinkEq : ∀ w, extTraces 1 (.piece 1 w) = second.linkChar w
  /-- Agreement on the companion piece (piece `2`) of knot bar `1`. -/
  secondCompEq : ∀ w, extTraces 1 (.piece 2 w) = second.companionChar w

namespace TwoKnotBarPinData

variable {L E : Type} [Field L] [Field E] [Algebra (RatFunc L) E] {p₁ p₂ : ℕ}

/-- Both knot bars have active generic companion Seifert fibers equal to `-I`. -/
theorem companionFibers_eq_neg_one [CharZero L] [IsAlgClosed E]
    (D : TwoKnotBarPinData L E p₁ p₂) :
    D.first.rep (satelliteCompanionHom p₁ (companionFiber p₁)) = -1 ∧
    D.second.rep (satelliteCompanionHom p₂ (companionFiber p₂)) = -1 :=
  ⟨D.first.companionFiber_eq_neg_one, D.second.companionFiber_eq_neg_one⟩

/-- Every non-free piece (`j ≠ 0`) on either satellite knot bar has constant rational squared
character in the external-word indexing (`FixedKnotsAtPin.satellite_fixed_pieces_of_knot_pins`). -/
theorem fixed_nonfree_pieces [IsAlgClosed L] [CharZero L] [IsAlgClosed E] [CharZero E]
    (D : TwoKnotBarPinData L E p₁ p₂) :
    let B := satelliteBarGroups p₁ p₂ D.first.oddParam D.second.oddParam
    ∀ (i : Fin 2) (j : Fin 3) (w : B.piece i.castSucc j), j ≠ 0 →
      ∃ c : L, D.extTraces i.castSucc (.piece j w) = RatFunc.C c := by
  have h₁ := D.first.piece_characters_eq_pin
  have h₂ := D.second.piece_characters_eq_pin
  exact satellite_fixed_pieces_of_knot_pins p₁ p₂ D.first.oddParam D.second.oddParam
    D.first.pin D.second.pin D.extTraces
    ⟨fun w => (D.firstLinkEq w).trans (h₁.1 w), fun w => (D.firstCompEq w).trans (h₁.2 w)⟩
    ⟨fun w => (D.secondLinkEq w).trans (h₂.1 w), fun w => (D.secondCompEq w).trans (h₂.2 w)⟩

end TwoKnotBarPinData

/-- Retained theta-trace hypotheses on a marked knot-bar sphere `S` over a field extension
`F → K` (`RetainedThetaTraces.retained_theta_traces`, X l.1624–1629). -/
structure RetainedThetaHypothesis {p₁ p₂ : ℕ} (S : KnotBarSphere p₁ p₂) (F K : Type)
    [Field F] [Field K] [Algebra F K] where
  /-- Marked group comparison for the knot-bar sphere `S`. -/
  marking : SphereGroupMarking S
  /-- Bar-group representations into `SL₂(K)`. -/
  rep : ∀ i, S.bars.H i →* SL₂ K
  /-- First ordinary matched coordinate `x`. -/
  x : K
  /-- Second ordinary matched coordinate `y`. -/
  y : K
  /-- Third ordinary matched coordinate `X`. -/
  X : K
  /-- Fourth ordinary matched coordinate `Y`. -/
  Y : K
  /-- Auxiliary Fricke coordinate `Z`. -/
  Z : K
  /-- Polygon-matching trace identities across the three bars. -/
  matched : PolygonMatched S.bars (fun i g => SL2.tr (rep i g)) ![x, y, X, Y]
  /-- Definition of `Z` from the product-bar self-circle product trace. -/
  ZEq : Z = 2 * SL2.tr (rep 2 (S.bars.selfA 2 * S.bars.selfB 2)) - X * x
  /-- Fricke discriminant relation tying `Z`, `X`, `x`, and `Y`. -/
  fricke : Z ^ 2 = (X ^ 2 - 4) * (x ^ 2 - 4) + 4 * (Y - 2)
  /-- Algebraic independence of the four ordinary matched coordinates over `F`. -/
  algIndep : AlgebraicIndependent F ![x, y, X, Y]
  /-- Characteristic of `K` is not two. -/
  twoNeZero : (2 : K) ≠ 0

namespace RetainedThetaHypothesis

variable {p₁ p₂ : ℕ} {S : KnotBarSphere p₁ p₂} {F K : Type} [Field F] [Field K] [Algebra F K]

/-- For any boundary loop `d` homotopic to `outerCuff` and any negative collar height `h < 0`,
there exist basing paths making the three rounded cuff traces algebraically independent over `F`. -/
theorem exists_independent_rounded_cuff_traces (H : RetainedThetaHypothesis S F K)
    {d : C(Circle, RoundedBoundary)} (hHom : outerCuff.Homotopy d) {h : ℝ} (hh : h < 0) :
    let E := roundedCollaredGenusTwoEnd
    let j := (E.boundaryParallelSurface hh).incl
    ∃ (tail : Path E.basepoint (j (selfCuff true 1))) (a : Path (selfCuff true 1) (d 1)),
      let traceLoop (l : Path (selfCuff true 1) (selfCuff true 1)) :=
        SL2.tr (H.rep 2 (H.marking.bars.group 2 (roundedEndGroupEquiv
          (pathClass ((tail.trans (l.map j.continuous)).trans tail.symm)))))
      AlgebraicIndependent F ![traceLoop (basedSelf true), traceLoop (basedSelf false),
        traceLoop ((a.trans (Circle.expLoop.map d.continuous)).trans a.symm)] :=
  retained_theta_traces H.marking H.rep H.matched H.ZEq H.fricke H.algIndep H.twoNeZero hHom hh

/-- Specializing `exists_independent_rounded_cuff_traces` to `d = outerCuff` via the reflexive
homotopy yields algebraic independence of the three canonical rounded cuff traces at every
negative collar height `h < 0`. -/
theorem exists_independent_outerCuff_traces (H : RetainedThetaHypothesis S F K)
    {h : ℝ} (hh : h < 0) :
    let E := roundedCollaredGenusTwoEnd
    let j := (E.boundaryParallelSurface hh).incl
    ∃ (tail : Path E.basepoint (j (selfCuff true 1)))
      (a : Path (selfCuff true 1) (outerCuff 1)),
      let traceLoop (l : Path (selfCuff true 1) (selfCuff true 1)) :=
        SL2.tr (H.rep 2 (H.marking.bars.group 2 (roundedEndGroupEquiv
          (pathClass ((tail.trans (l.map j.continuous)).trans tail.symm)))))
      AlgebraicIndependent F ![traceLoop (basedSelf true), traceLoop (basedSelf false),
        traceLoop ((a.trans (Circle.expLoop.map outerCuff.continuous)).trans a.symm)] :=
  H.exists_independent_rounded_cuff_traces (ContinuousMap.Homotopy.refl outerCuff) hh

end RetainedThetaHypothesis

/-- Package wrapping the localized page-cuff Yoneda cone for a `DetectionPageSewing`
(`PageCuffCone`: `read_cuff_isConj`, `cuffWords_pin`, `cuffCone_acyclic`). -/
structure PageCuffConePackage {k : Type} [Field k] [CharZero k]
    {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
    {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j} where
  /-- The three-page refinement with supported cap lifts. -/
  sewing : DetectionPageSewing S loops lifts

namespace PageCuffConePackage

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}

/-- Combined page-cuff conjugacy, exact pin-value evaluation, and localized Yoneda cone
acyclicity for the based first cuff and its double traversal (F 3151–3164, X 1998–2024). -/
theorem cuff_pin_and_cone_acyclic (P : PageCuffConePackage (S := S) (loops := loops)
    (lifts := lifts)) :
    IsConj (loops.read 2 P.sewing.cuffPath) pin.jointCuff.2.val ∧
    loops.atPin P.sewing.cuffWord = (pin.ρ 2 pin.jointCuff.2.val).val.trace ^ 2 ∧
    loops.atPin P.sewing.cuffSquareWord = (pin.ρ 2 pin.jointCuffSquare.2.val).val.trace ^ 2 ∧
    let a := S.initialSewing.presentation S.initialSewing.empty
    let u := P.sewing.jointPageCycle a P.sewing.cuffWord P.sewing.cuffSquareWord
    let b := P.sewing.loc.obj (P.sewing.tuple a)
    ((DGCat.RightModule.cone (S.initialSewing.localized.yonedaArrow
      u.val.val u.val.property u.property)).obj b).Acyclic :=
  ⟨P.sewing.read_cuff_isConj, P.sewing.cuffWords_pin.1, P.sewing.cuffWords_pin.2,
    P.sewing.cuffCone_acyclic⟩

end PageCuffConePackage

/-- **Unified satellite pin certificate (`SatellitePinCertificate`)**: brings together
satellite pin activity (`SatellitePinActivity`), fixed knot-piece characters (`FixedKnotsAtPin`),
retained rounded theta cuff traces (`RetainedThetaTraces`), and localized page-cuff cone
acyclicity (`PageCuffCone`) for a common knot-bar sphere `S : KnotBarSphere p₁ p₂`. -/
structure SatellitePinCertificate (L E F K k : Type)
    [Field L] [Field E] [Algebra (RatFunc L) E]
    [Field F] [Field K] [Algebra F K]
    [Field k] [CharZero k]
    (G : DerivedGluingTheory k) (p₁ p₂ : ℕ) where
  /-- The underlying knot-bar sphere for the prime pair `(p₁, p₂)`. -/
  sphere : KnotBarSphere p₁ p₂
  /-- Active and fixed pinned squared-character data for both concrete satellite knot bars. -/
  knotBars : TwoKnotBarPinData L E p₁ p₂
  /-- Retained theta-trace hypotheses on the knot-bar sphere `sphere`. -/
  theta : RetainedThetaHypothesis sphere F K
  /-- The matched pin on `sphere.bars` over `k`. -/
  pin : MatchedPin k sphere.bars
  /-- The vacuum sewing on `sphere` and `pin`. -/
  vacuum : VacuumSewing G sphere pin
  /-- Based page loops attached to `pin`. -/
  loops : BasedPageLoops pin
  /-- Supported cap lifts for `vacuum.eval`. -/
  lifts : ∀ j, CapLift vacuum.eval j
  /-- Localized page-cuff cone package on `vacuum`, `loops`, and `lifts`. -/
  cuffCone : PageCuffConePackage (S := vacuum) (loops := loops) (lifts := lifts)

namespace SatellitePinCertificate

/-- Master certification theorem for `SatellitePinCertificate`: simultaneously establishes
(1) generic companion Seifert fiber activity `-I` on both satellite knot bars,
(2) constancy of all non-free knot-bar piece characters at their pin values,
(3) algebraic independence of the three retained rounded cuff traces at every negative height,
and (4) exact pin evaluation and localized Yoneda cone acyclicity for the page cuff words. -/
theorem certify {L E F K k : Type}
    [Field L] [IsAlgClosed L] [CharZero L]
    [Field E] [IsAlgClosed E] [CharZero E] [Algebra (RatFunc L) E]
    [Field F] [Field K] [Algebra F K]
    [Field k] [CharZero k]
    {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
    (C : SatellitePinCertificate L E F K k G p₁ p₂)
    {h : ℝ} (hh : h < 0) :
    (C.knotBars.first.rep (satelliteCompanionHom p₁ (companionFiber p₁)) = -1 ∧
     C.knotBars.second.rep (satelliteCompanionHom p₂ (companionFiber p₂)) = -1) ∧
    (let B := satelliteBarGroups p₁ p₂ C.knotBars.first.oddParam C.knotBars.second.oddParam
     ∀ (i : Fin 2) (j : Fin 3) (w : B.piece i.castSucc j), j ≠ 0 →
       ∃ c : L, C.knotBars.extTraces i.castSucc (.piece j w) = RatFunc.C c) ∧
    (let Eend := roundedCollaredGenusTwoEnd
     let j := (Eend.boundaryParallelSurface hh).incl
     ∃ (tail : Path Eend.basepoint (j (selfCuff true 1)))
       (a : Path (selfCuff true 1) (outerCuff 1)),
       let traceLoop (l : Path (selfCuff true 1) (selfCuff true 1)) :=
         SL2.tr (C.theta.rep 2 (C.theta.marking.bars.group 2 (roundedEndGroupEquiv
           (pathClass ((tail.trans (l.map j.continuous)).trans tail.symm)))))
       AlgebraicIndependent F ![traceLoop (basedSelf true), traceLoop (basedSelf false),
         traceLoop ((a.trans (Circle.expLoop.map outerCuff.continuous)).trans a.symm)]) ∧
    (IsConj (C.loops.read 2 C.cuffCone.sewing.cuffPath) C.pin.jointCuff.2.val ∧
     C.loops.atPin C.cuffCone.sewing.cuffWord =
       (C.pin.ρ 2 C.pin.jointCuff.2.val).val.trace ^ 2 ∧
     C.loops.atPin C.cuffCone.sewing.cuffSquareWord =
       (C.pin.ρ 2 C.pin.jointCuffSquare.2.val).val.trace ^ 2 ∧
     let a := C.vacuum.initialSewing.presentation C.vacuum.initialSewing.empty
     let u := C.cuffCone.sewing.jointPageCycle a
       C.cuffCone.sewing.cuffWord C.cuffCone.sewing.cuffSquareWord
     let b := C.cuffCone.sewing.loc.obj (C.cuffCone.sewing.tuple a)
     ((DGCat.RightModule.cone (C.vacuum.initialSewing.localized.yonedaArrow
       u.val.val u.val.property u.property)).obj b).Acyclic) :=
  ⟨C.knotBars.companionFibers_eq_neg_one,
   C.knotBars.fixed_nonfree_pieces,
   C.theta.exists_independent_outerCuff_traces hh,
   C.cuffCone.cuff_pin_and_cone_acyclic⟩

end SatellitePinCertificate

end SatellitePinCertificateSection

/-! ### 2. Independent Knot-Bar Self-Sign Realization & `PSL₂` Automorphism Trace Invariance -/

section KnotBarSignAndPSL2Automorphisms

open SL2 KnotBar.Satellite SatelliteRealization.KnotBar

/-- A sign twist preserves the quotient `PSL₂(F)` representation, since `-I` lies in the center
of `SL₂(F)`. -/
theorem signTwist_toPSL {G F : Type*} [Group G] [Field F]
    (χ : G →* ℤˣ) (ρ : G →* SL(2, F)) :
    (projectiveQuotient F).comp (signTwist χ ρ) = (projectiveQuotient F).comp ρ := by
  ext1 w
  change (signTwist χ ρ w : PSL(2, F)) = (ρ w : PSL(2, F))
  rcases Int.units_eq_one_or (χ w) with h | h
  · rw [signTwist_positive χ ρ h]
  · rw [signTwist_negative χ ρ h]
    rw [QuotientGroup.eq]
    apply Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr
    right
    rw [inv_mul_eq_iff_eq_mul]
    apply Subtype.ext
    simp

/-- Projective semilinear and Frobenius squared-trace data for an automorphism of finite
`PSL₂(F)` (`ProjectiveAutomorphisms.exists_projective_semilinear` and `aut_PSL2_sq_trace`,
X l.1553–1555). -/
structure PSL2AutomorphismData (F : Type*) [Field F] [Finite F] (p : ℕ)
    [Fact p.Prime] [CharP F p] where
  /-- The abstract group automorphism of `PSL₂(F)`. -/
  aut : PSL(2, F) ≃* PSL(2, F)
  /-- Conjugating element in `PGL₂(F)`. -/
  conj : PGL(2, F)
  /-- Field automorphism of `F`. -/
  fieldEquiv : F ≃+* F
  /-- Projective semilinear conjugacy formula in `PGL₂(F)`. -/
  semilinear : ∀ g : PSL(2, F),
    ProjectiveSpecialLinearGroup.toPGL (aut g) =
      conj * ProjGenLinGroup.map fieldEquiv.toRingHom
        (ProjectiveSpecialLinearGroup.toPGL g) * conj⁻¹
  /-- Uniform Frobenius exponent `e` governing squared traces of determinant-one lifts. -/
  frobExp : ℕ
  /-- Squared-trace Frobenius power identity on all determinant-one lifts. -/
  sqTraceFrob : ∀ g g' : SL(2, F),
    aut (QuotientGroup.mk g) = QuotientGroup.mk g' →
      g'.val.trace ^ 2 = (g.val.trace ^ 2) ^ p ^ frobExp

/-- Construction of `PSL2AutomorphismData F p` given any automorphism `φ : PSL(2, F) ≃* PSL(2, F)`
over a finite field `F` of prime characteristic `p`. -/
theorem exists_psl2AutomorphismData {F : Type*} [Field F] [Finite F] (p : ℕ)
    [Fact p.Prime] [CharP F p] (φ : PSL(2, F) ≃* PSL(2, F)) :
    ∃ D : PSL2AutomorphismData F p, D.aut = φ := by
  let := Fintype.ofFinite F
  obtain ⟨c, σ, hsemi⟩ := exists_projective_semilinear p φ
  obtain ⟨e, he⟩ := aut_PSL2_sq_trace p φ
  exact ⟨{
    aut := φ
    conj := c
    fieldEquiv := σ
    semilinear := hsemi
    frobExp := e
    sqTraceFrob := he
  }, rfl⟩

namespace PSL2AutomorphismData

variable {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Sign-twisting either or both `SL₂(F)` lifts preserves the `PSL₂(F)` intertwining relation
and the uniform Frobenius squared-trace formula. -/
theorem signTwist_sq_trace {G : Type*} [Group G] (D : PSL2AutomorphismData F p)
    (ρ ρ' : G →* SL(2, F))
    (hinter : ∀ w, D.aut (projectiveQuotient F (ρ w)) = projectiveQuotient F (ρ' w))
    (χ₁ χ₂ : G →* ℤˣ) (w : G) :
    D.aut (projectiveQuotient F (signTwist χ₁ ρ w)) =
      projectiveQuotient F (signTwist χ₂ ρ' w) ∧
    (signTwist χ₂ ρ' w).val.trace ^ 2 = ((signTwist χ₁ ρ w).val.trace ^ 2) ^ p ^ D.frobExp := by
  have h1 : projectiveQuotient F (signTwist χ₁ ρ w) = projectiveQuotient F (ρ w) :=
    congrFun (congrArg DFunLike.coe (signTwist_toPSL χ₁ ρ)) w
  have h2 : projectiveQuotient F (signTwist χ₂ ρ' w) = projectiveQuotient F (ρ' w) :=
    congrFun (congrArg DFunLike.coe (signTwist_toPSL χ₂ ρ')) w
  have hpsl : D.aut (projectiveQuotient F (signTwist χ₁ ρ w)) =
      projectiveQuotient F (signTwist χ₂ ρ' w) := by
    rw [h1, h2, hinter w]
  exact ⟨hpsl, D.sqTraceFrob (signTwist χ₁ ρ w) (signTwist χ₂ ρ' w) hpsl⟩

end PSL2AutomorphismData

/-- Independent sign-prescribing witness for a group `G` at two distinguished words `a, b`,
packaging `KnotBarSign` (`knotBarSign`, `exists_satelliteBarGroups_self_signs`,
`MatchedPoint.KnotBarPresentation.exists_self_signs`) for arbitrary `SL₂` sign twists. -/
structure KnotBarSignRealization {G : Type*} [Group G] (a b : G) where
  /-- Existence of a sign character taking any prescribed values `(s, t)` on `(a, b)`. -/
  existsSigns : ∀ s t : ℤˣ, ∃ χ : G →* ℤˣ, χ a = s ∧ χ b = t

namespace KnotBarSignRealization

/-- Realization of independent self-circle signs on an abstract `Pi1.KnotBarGroup π μ`
given a meridian exponent `e : π →* Multiplicative ℤ` (`knotBarSign`, `knotBarSignOfExponent`). -/
theorem of_knotBarExponent {π : Type*} [Group π] (μ : π) (e : π →* Multiplicative ℤ)
    (he : e μ = Multiplicative.ofAdd 1) :
    KnotBarSignRealization (free μ (FreeGroup.of 0)) (free μ (FreeGroup.of 1)) :=
  ⟨fun s t =>
    ⟨knotBarSignOfExponent μ e he s t,
     knotBarSign_first μ _ s t _,
     knotBarSign_second μ _ s t _⟩⟩

/-- On each of the three bars `i : Fin 3` of `satelliteBarGroups p₁ p₂`, the two self-circle
signs can be prescribed independently (`exists_satelliteBarGroups_self_signs`). -/
theorem of_satelliteBarGroups (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) (i : Fin 3) :
    let B := satelliteBarGroups p₁ p₂ hp₁ hp₂
    KnotBarSignRealization (B.selfA i) (B.selfB i) :=
  ⟨fun s t => exists_satelliteBarGroups_self_signs p₁ p₂ hp₁ hp₂ i s t⟩

/-- On a marked `KnotBarPresentation` equipped with a meridian exponent, the two self-circle
signs can be prescribed independently (`MatchedPoint.KnotBarPresentation.exists_self_signs`). -/
theorem of_presentation {B : BarGroups} {i : Fin 2} (P : MatchedPoint.KnotBarPresentation B i)
    (e : GroupOf P.mJ P.lJ P.mT P.lT →* Multiplicative ℤ)
    (he : e (link P.mJ P.lJ P.mT P.lT P.mD) = Multiplicative.ofAdd 1) :
    KnotBarSignRealization (B.selfA i.castSucc) (B.selfB i.castSucc) :=
  ⟨fun s t => P.exists_self_signs e he s t⟩

/-- On a marked `KnotBarPresentation` equipped with a crossing-circle link homomorphism, the
two self-circle signs can be prescribed independently (`exists_self_signs_of_link`). -/
theorem of_presentationLink {B : BarGroups} {i : Fin 2} (P : MatchedPoint.KnotBarPresentation B i)
    (f : B.piece i.castSucc 1 →* LinkGroup)
    (hmD : f P.mD = LinkGroup.mD) (hmJ : f P.mJ = LinkGroup.mJ)
    (hlJ : f P.lJ = LinkGroup.lJ) :
    KnotBarSignRealization (B.selfA i.castSucc) (B.selfB i.castSucc) :=
  ⟨fun s t => P.exists_self_signs_of_link f hmD hmJ hlJ s t⟩

/-- Passing from `(a, b)` to `(b, a * b)` preserves independent sign realization
(`exists_signs_second_product`). -/
theorem to_secondProduct {G : Type*} [Group G] {a b : G} (R : KnotBarSignRealization a b) :
    KnotBarSignRealization b (a * b) :=
  ⟨fun s t => exists_signs_second_product a b R.existsSigns s t⟩

/-- **Combined self-sign realization and `PSL₂` automorphism trace invariance**:
given any representation `ρ : G →* SL₂(F)` over a finite field `F` of prime characteristic `p`,
any automorphism `φ : PSL(2, F) ≃* PSL(2, F)` intertwined with a lift `ρ' : G →* SL₂(F)`,
and target self-circle traces `x, y : F` matching `ρ`'s squared traces at `(a, b)`, there exists
a sign character `χ : G →* ℤˣ` and a uniform Frobenius exponent `e : ℕ` such that:
1. `tr (signTwist χ ρ a) = x` and `tr (signTwist χ ρ b) = y`,
2. `signTwist χ ρ` preserves both `toPGL` and `PSL₂(F)` representations,
3. `φ` still intertwines `signTwist χ ρ` with `ρ'` in `PSL₂(F)`, and
4. every word `w : G` satisfies `tr (ρ' w) ^ 2 = (tr (signTwist χ ρ w) ^ 2) ^ p ^ e`,
   in particular `(tr (ρ' a) ^ 2, tr (ρ' b) ^ 2) = ((x ^ 2) ^ p ^ e, (y ^ 2) ^ p ^ e)`. -/
theorem exists_signTwist_and_aut_frob_traces {G F : Type*} [Group G] [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p]
    {a b : G} (R : KnotBarSignRealization a b)
    (ρ ρ' : G →* SL(2, F)) (φ : PSL(2, F) ≃* PSL(2, F))
    (hinter : ∀ w, φ (projectiveQuotient F (ρ w)) = projectiveQuotient F (ρ' w))
    {x y : F} (hx : x ^ 2 = tr (ρ a) ^ 2) (hy : y ^ 2 = tr (ρ b) ^ 2) :
    ∃ (χ : G →* ℤˣ) (e : ℕ),
      tr (signTwist χ ρ a) = x ∧
      tr (signTwist χ ρ b) = y ∧
      Matrix.SpecialLinearGroup.toPGL.comp (signTwist χ ρ) =
        Matrix.SpecialLinearGroup.toPGL.comp ρ ∧
      (projectiveQuotient F).comp (signTwist χ ρ) = (projectiveQuotient F).comp ρ ∧
      (∀ w, φ (projectiveQuotient F (signTwist χ ρ w)) = projectiveQuotient F (ρ' w)) ∧
      (∀ w, (ρ' w).val.trace ^ 2 = ((signTwist χ ρ w).val.trace ^ 2) ^ p ^ e) ∧
      (ρ' a).val.trace ^ 2 = (x ^ 2) ^ p ^ e ∧
      (ρ' b).val.trace ^ 2 = (y ^ 2) ^ p ^ e := by
  obtain ⟨χ, ha, hb, hsq⟩ := exists_signTwist_with_traces ρ a b x y R.existsSigns hx hy
  obtain ⟨D, rfl⟩ := exists_psl2AutomorphismData p φ
  have h1 := fun w => D.signTwist_sq_trace ρ ρ' hinter χ 1 w
  have htr1 (w : G) : signTwist 1 ρ' w = ρ' w := signTwist_positive 1 ρ' rfl
  refine ⟨χ, D.frobExp, ha, hb, signTwist_toPGL χ ρ, signTwist_toPSL χ ρ,
    fun w => by simpa only [htr1 w] using (h1 w).1,
    fun w => by simpa only [htr1 w] using (h1 w).2, ?_, ?_⟩
  · have hfa := (h1 a).2
    rw [htr1 a] at hfa
    change (ρ' a).val.trace ^ 2 = (tr (signTwist χ ρ a) ^ 2) ^ p ^ D.frobExp at hfa
    rwa [ha] at hfa
  · have hfb := (h1 b).2
    rw [htr1 b] at hfb
    change (ρ' b).val.trace ^ 2 = (tr (signTwist χ ρ b) ^ 2) ^ p ^ D.frobExp at hfb
    rwa [hb] at hfb

end KnotBarSignRealization

end KnotBarSignAndPSL2Automorphisms

/-! ### 3. Double-Twist Affine Regularity & Weierstrass Matching Top-Form Pullback -/

section MatchingPullbackPackageSection

open ExoticS4.Certificate _root_.ExoticS4.Characters.External

/-- Affine-line regularity hypotheses for a generically irreducible rational filled-knot
double-twist triple `(s, t, c2)` (`DoubleTwistAffineLine`, X 1285–1292). -/
structure DoubleTwistAffineRegularityData (k : Type*) [Field k] where
  /-- Characteristic of `k` is not two. -/
  twoNeZero : (2 : k) ≠ 0
  /-- Signed twist parameter `n`. -/
  twist : ℤ
  /-- Twist magnitude bound `2 ≤ |n|`. -/
  twistBound : 2 ≤ twist.natAbs
  /-- Commutator coordinate `s`. -/
  sCoord : RatFunc k
  /-- Meridian-ratio coordinate `t`. -/
  tCoord : RatFunc k
  /-- Companion squared-trace coordinate `c²`. -/
  c2Coord : RatFunc k
  /-- Regularity of `t²` at every point of the affine line. -/
  tSqRegular : ∀ a : k, (tCoord ^ 2).denom.eval a ≠ 0
  /-- Regularity of `c²` at every point of the affine line. -/
  c2Regular : ∀ a : k, c2Coord.denom.eval a ≠ 0
  /-- Double-twist equation (3.2). -/
  eq32 : sCoord = 2 + tCoord ^ 2 * ((tCoord - 2) * (tCoord + 2 - c2Coord))
  /-- Chebyshev filling equation (3.3). -/
  eq33 : (Chebyshev.S (RatFunc k) (twist - 2)).eval sCoord =
    (Chebyshev.S (RatFunc k) (twist - 1)).eval sCoord *
      (1 - tCoord * (tCoord - 1) * (tCoord + 2 - c2Coord))
  /-- Generic nondegeneracy condition `(t - 2) * (t + 2 - c²) ≠ 0`. -/
  nondegenerate : (tCoord - 2) * (tCoord + 2 - c2Coord) ≠ 0

namespace DoubleTwistAffineRegularityData

variable {k : Type*} [Field k]

/-- The Chebyshev denominator `S_{n-1}` has exact degree `|n| - 1` (at least `1`). -/
theorem chebyshev_natDegree (D : DoubleTwistAffineRegularityData k) :
    (Chebyshev.S k (D.twist - 1)).natDegree = D.twist.natAbs - 1 ∧
    1 ≤ (Chebyshev.S k (D.twist - 1)).natDegree := by
  have hd := DoubleTwist.natDegree_filled_chebyshev D.twoNeZero D.twist
  exact ⟨hd, by have := D.twistBound; omega⟩

/-- On an algebraically closed field, affine regularity forces `t²` and `c²` to be polynomials,
and forces all three double-twist coordinates `(s, t, c²)` to be constants
(`DoubleTwist.eq_num_of_regular_affine` and `DoubleTwist.rational_constant_of_regular_affine`). -/
theorem coordinates_constant [IsAlgClosed k] (D : DoubleTwistAffineRegularityData k) :
    D.tCoord ^ 2 = algebraMap k[X] (RatFunc k) (D.tCoord ^ 2).num ∧
    D.c2Coord = algebraMap k[X] (RatFunc k) D.c2Coord.num ∧
    ∃ s₀ t₀ c₀ : k,
      D.sCoord = RatFunc.C s₀ ∧ D.tCoord = RatFunc.C t₀ ∧ D.c2Coord = RatFunc.C c₀ :=
  ⟨DoubleTwist.eq_num_of_regular_affine D.tSqRegular,
   DoubleTwist.eq_num_of_regular_affine D.c2Regular,
   DoubleTwist.rational_constant_of_regular_affine D.twoNeZero D.twistBound
     D.tSqRegular D.c2Regular D.eq32 D.eq33 D.nondegenerate⟩

/-- Any polynomial solution of the affine Chebyshev equation (3.3) with `2 ≤ |n|` is constant
(`DoubleTwist.eq_C_of_affine_chebyshev`). -/
theorem poly_chebyshev_constant [IsAlgClosed k] (D : DoubleTwistAffineRegularityData k)
    (s m : k[X])
    (h : (Chebyshev.S k (D.twist - 2)).comp s = (Chebyshev.S k (D.twist - 1)).comp s * m) :
    s = C (s.coeff 0) :=
  DoubleTwist.eq_C_of_affine_chebyshev D.twoNeZero D.twistBound s m h

end DoubleTwistAffineRegularityData

/-- **Unified two-chart normalized Weierstrass coefficient orders for a degree-36 matching
quartic (`MatchingInvariantOrders`):** at EVERY finite valuation `v t = (e : ℤ)` of a base
coordinate `t : F`, either `0 ≤ e` (finite chart) or `e < 0` (inverse chart at `t⁻¹`), and in
both charts the normalized Weierstrass coefficients `(A, B)` have orders at least `(2|e|, 3|e|)`
with at least one bound attained. -/
theorem matching_both_charts_orders {k F : Type*} [Field k] [CharZero k] [Field F]
    (v : AddValuation F (WithTop ℤ)) (φ : k →+* F) (hφ : ∀ a ≠ 0, v (φ a) = 0)
    (q Q h H' : k)
    (hdeg : max (jInvariant q Q h H').num.natDegree (jInvariant q Q h H').denom.natDegree = 36)
    {t : F} {e : ℤ} (he : v t = (e : WithTop ℤ)) :
    (0 ≤ e ∧
      let A := -27 * t ^ 8 * invI (φ q) (φ Q) (φ h) (φ H') t
      let B := -27 * t ^ 12 * invJ (φ q) (φ Q) (φ h) (φ H') t
      (↑(2 * e) : WithTop ℤ) ≤ v A ∧ (↑(3 * e) : WithTop ℤ) ≤ v B ∧
        (v A = ↑(2 * e) ∨ v B = ↑(3 * e))) ∨
    (e < 0 ∧
      let A := -27 * t⁻¹ ^ 8 * invI (φ q) (φ Q) (φ h) (φ H') t
      let B := -27 * t⁻¹ ^ 12 * invJ (φ q) (φ Q) (φ h) (φ H') t
      (↑(2 * (-e)) : WithTop ℤ) ≤ v A ∧ (↑(3 * (-e)) : WithTop ℤ) ≤ v B ∧
        (v A = ↑(2 * (-e)) ∨ v B = ↑(3 * (-e)))) := by
  by_cases hnonneg : 0 ≤ e
  · left
    have ht : 0 ≤ v t := by
      rw [he]
      exact WithTop.coe_le_coe.mpr hnonneg
    exact ⟨hnonneg, matching_normalized_finite_orders q Q h H' v φ hφ he ht hdeg⟩
  · right
    have hneg : e < 0 := lt_of_not_ge hnonneg
    have ht0 : t ≠ 0 := by
      intro hz
      simp [hz] at he
    have hvinv : v t⁻¹ = ((-e : ℤ) : WithTop ℤ) := by
      have hmul : v t + v t⁻¹ = (0 : WithTop ℤ) := by
        rw [← v.map_mul, mul_inv_cancel₀ ht0, v.map_one]
      cases hv : v t⁻¹ with
      | top =>
        rw [hv, he] at hmul
        simp at hmul
      | coe m =>
        rw [hv, he, ← WithTop.coe_add] at hmul
        have hsum : e + m = 0 := WithTop.coe_injective hmul
        exact WithTop.coe_eq_coe.mpr (by omega)
    have htinv : 0 < v t⁻¹ := by
      rw [hvinv]
      exact WithTop.coe_lt_coe.mpr (by omega)
    exact ⟨hneg, matching_normalized_inverse_orders q Q h H' v φ hφ hvinv htinv hdeg⟩

/-- Abstract two-chart order summary on coprime / degree-attaining invariants `(I, J)`
(`matching_finite_chart_orders` and `matching_inverse_chart_orders`). -/
theorem matching_abstract_chart_orders {k F : Type*} [Field k] [CharZero k] [Field F]
    (v : AddValuation F (WithTop ℤ)) (φ : k →+* F) (hφ : ∀ a ≠ 0, v (φ a) = 0)
    {I J : k[X]} (hIJ : IsCoprime I J) (hdeg : I.natDegree = 12 ∨ J.natDegree = 18) :
    (∀ {t : F} {e : ℤ}, v t = e → 0 ≤ v t →
      let A := φ (-27) * t ^ 2 * I.eval₂ φ t
      let B := φ (-27) * t ^ 3 * J.eval₂ φ t
      (↑(2 * e) : WithTop ℤ) ≤ v A ∧ (↑(3 * e) : WithTop ℤ) ≤ v B ∧
        (v A = ↑(2 * e) ∨ v B = ↑(3 * e))) ∧
    (∀ {s : F} {e : ℤ}, v s = e → 0 < v s →
      let A := φ (-27) * s ^ 2 * (I.reflect 12).eval₂ φ s
      let B := φ (-27) * s ^ 3 * (J.reflect 18).eval₂ φ s
      (↑(2 * e) : WithTop ℤ) ≤ v A ∧ (↑(3 * e) : WithTop ℤ) ≤ v B ∧
        (v A = ↑(2 * e) ∨ v B = ↑(3 * e))) :=
  ⟨fun he ht => matching_finite_chart_orders v φ hφ he ht hIJ,
   fun he hs => matching_inverse_chart_orders v φ hφ he hs hdeg⟩

universe u

/-- Global regular top-form restriction bijection on the domain of a rational map from a
smooth integral locally Noetherian scheme to a proper target (`topForms_restrict_domain_bijective`,
X 1258–1262). -/
def topFormRestrictEquiv {k : Type u} [Field k]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsIntegral X] [IsLocallyNoetherian X] [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] (f : X ⤏ Y)
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))] :
    Γ(TauCeti.AlgebraicGeometry.differentialForms k (X ↘ Spec (.of k)) n, ⊤) ≃
      Γ(TauCeti.AlgebraicGeometry.differentialForms k (X ↘ Spec (.of k)) n, f.domain) :=
  Equiv.ofBijective _ (topForms_restrict_domain_bijective f)

/-- Every global regular top form on a proper target `Y` pulls back uniquely to a global regular
top form on a smooth integral locally Noetherian source `X` along any rational map `f : X ⤏ Y`
(`MatchingPullback.existsUnique_regular_topForm_pullback`). -/
def regularTopFormPullback {k : Type u} [Field k]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Y.IsSeparated]
    [IsIntegral X] [IsLocallyNoetherian X] [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] (f : X ⤏ Y)
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))]
    (ω : Γ(TauCeti.AlgebraicGeometry.differentialForms k (Y ↘ Spec (.of k)) n, ⊤)) :
    Γ(TauCeti.AlgebraicGeometry.differentialForms k (X ↘ Spec (.of k)) n, ⊤) :=
  (existsUnique_regular_topForm_pullback f ω).choose

/-- Two global regular top forms on `X` that agree on the domain of `f : X ⤏ Y` are equal
everywhere on `X`. -/
theorem eq_of_topForm_restrict_domain_eq {k : Type u} [Field k]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsIntegral X] [IsLocallyNoetherian X] [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] (f : X ⤏ Y)
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))]
    {η₁ η₂ : Γ(TauCeti.AlgebraicGeometry.differentialForms k (X ↘ Spec (.of k)) n, ⊤)}
    (h : (TauCeti.AlgebraicGeometry.differentialForms k (X ↘ Spec (.of k)) n).presheaf.map
        f.domain.leTop.op η₁ =
      (TauCeti.AlgebraicGeometry.differentialForms k (X ↘ Spec (.of k)) n).presheaf.map
        f.domain.leTop.op η₂) :
    η₁ = η₂ :=
  (topForms_restrict_domain_bijective f).1 h

/-- **Unified double-twist affine regularity, degree-36 matching orders, and Weierstrass
top-form pullback package (`MatchingPullbackPackage`):** combines `DoubleTwistAffineLine`,
`MatchingInvariantOrders`, and `MatchingPullback` over a common base field `k`. -/
structure MatchingPullbackPackage (k : Type u) [Field k] [CharZero k]
    (X Y : Scheme.{u}) [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Y.IsSeparated]
    [IsIntegral X] [IsLocallyNoetherian X] [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] where
  /-- Affine-line double-twist regularity data over `k`. -/
  doubleTwist : DoubleTwistAffineRegularityData k
  /-- First matching quartic parameter `q`. -/
  qParam : k
  /-- Second matching quartic parameter `Q`. -/
  QParam : k
  /-- Third matching quartic parameter `h`. -/
  hParam : k
  /-- Fourth matching quartic parameter `H'`. -/
  HParam : k
  /-- Degree-36 hypothesis on the matching `j`-invariant. -/
  degree36 :
    max (jInvariant qParam QParam hParam HParam).num.natDegree
      (jInvariant qParam QParam hParam HParam).denom.natDegree = 36
  /-- Rational map from the smooth integral source `X` to the proper target `Y` over `Spec k`. -/
  ratMap : X ⤏ Y
  /-- Compatibility of `ratMap` with the base `Spec k`. -/
  ratMapOver : ratMap.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))

namespace MatchingPullbackPackage

attribute [instance] ratMapOver

/-- Master unification theorem for `MatchingPullbackPackage`: simultaneously yields
(1) constancy of the double-twist coordinates on the affine line (`DoubleTwistAffineLine`),
(2) exact `(2|e|, 3|e|)` Weierstrass coefficient order bounds and attainment on both charts of
    `ℙ¹` for every field valuation (`MatchingInvariantOrders`),
(3) membership of every valuation-stalk point of `X` in `ratMap.domain`, and
(4) bijective domain restriction and unique global extension of the pullback of every regular
    top form `ω` on `Y` (`MatchingPullback`). -/
theorem certify {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Y.IsSeparated]
    [IsIntegral X] [IsLocallyNoetherian X] [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))]
    (P : MatchingPullbackPackage k X Y n) :
    (∃ s₀ t₀ c₀ : k,
      P.doubleTwist.sCoord = RatFunc.C s₀ ∧
      P.doubleTwist.tCoord = RatFunc.C t₀ ∧
      P.doubleTwist.c2Coord = RatFunc.C c₀) ∧
    (∀ {F : Type u} [Field F] (v : AddValuation F (WithTop ℤ)) (φ : k →+* F)
      (_hφ : ∀ a ≠ 0, v (φ a) = 0) {t : F} {e : ℤ}, v t = (e : WithTop ℤ) →
      (0 ≤ e ∧
        let A := -27 * t ^ 8 * invI (φ P.qParam) (φ P.QParam) (φ P.hParam) (φ P.HParam) t
        let B := -27 * t ^ 12 * invJ (φ P.qParam) (φ P.QParam) (φ P.hParam) (φ P.HParam) t
        (↑(2 * e) : WithTop ℤ) ≤ v A ∧ (↑(3 * e) : WithTop ℤ) ≤ v B ∧
          (v A = ↑(2 * e) ∨ v B = ↑(3 * e))) ∨
      (e < 0 ∧
        let A := -27 * t⁻¹ ^ 8 * invI (φ P.qParam) (φ P.QParam) (φ P.hParam) (φ P.HParam) t
        let B := -27 * t⁻¹ ^ 12 * invJ (φ P.qParam) (φ P.QParam) (φ P.hParam) (φ P.HParam) t
        (↑(2 * (-e)) : WithTop ℤ) ≤ v A ∧ (↑(3 * (-e)) : WithTop ℤ) ≤ v B ∧
          (v A = ↑(2 * (-e)) ∨ v B = ↑(3 * (-e))))) ∧
    (∀ x : X, ValuationRing (X.presheaf.stalk x) → x ∈ P.ratMap.domain) ∧
    Function.Bijective
      ((TauCeti.AlgebraicGeometry.differentialForms k (X ↘ Spec (.of k)) n).presheaf.map
        P.ratMap.domain.leTop.op) ∧
    (∀ ω : Γ(TauCeti.AlgebraicGeometry.differentialForms k (Y ↘ Spec (.of k)) n, ⊤),
      ∃! η : Γ(TauCeti.AlgebraicGeometry.differentialForms k (X ↘ Spec (.of k)) n, ⊤),
        (TauCeti.AlgebraicGeometry.differentialForms k (X ↘ Spec (.of k)) n).presheaf.map
            P.ratMap.domain.leTop.op η =
          (TauCeti.AlgebraicGeometry.differentialForms k (X ↘ Spec (.of k)) n).presheaf.map
            P.ratMap.domain.leTop.op (regularTopFormPullback P.ratMap ω)) := by
  have := P.ratMapOver
  refine ⟨P.doubleTwist.coordinates_constant.2.2,
    fun {_F} _ v φ hφ {_t} {_e} he =>
      matching_both_charts_orders v φ hφ P.qParam P.QParam P.hParam P.HParam P.degree36 he,
    fun x hx => mem_domain_of_valuation_stalk (S := Spec (.of k)) P.ratMap x hx,
    topForms_restrict_domain_bijective P.ratMap,
    fun ω => ⟨regularTopFormPullback P.ratMap ω, rfl, fun η hη =>
      eq_of_topForm_restrict_domain_eq P.ratMap hη⟩⟩

end MatchingPullbackPackage

end MatchingPullbackPackageSection

/-! ### 4. Nilpotent Collision Root-Lift & Catalan Binomial Square-Root Package (Prop. 5.3) -/

section CollisionRootLiftPackageSection

open CollisionRootLift

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **Truncation-order independence of the Catalan binomial square root**: if `2 * half = 1`
and `x` is killed by both `M` and `N`, then `binomialSqrt half x M = binomialSqrt half x N`. -/
theorem binomialSqrt_eq_of_pow_eq_zero {half x : R} {M N : ℕ}
    (hhalf : 2 * half = 1) (hM : x ^ M = 0) (hN : x ^ N = 0) :
    binomialSqrt half x M = binomialSqrt half x N := by
  have htwo : IsUnit (2 : R) := IsUnit.of_mul_eq_one _ hhalf
  have hsq : binomialSqrt half x M ^ 2 = binomialSqrt half x N ^ 2 := by
    rw [binomialSqrt_sq hhalf hM, binomialSqrt_sq hhalf hN]
  exact eq_of_sq_eq_of_isNilpotent_sub htwo isUnit_one hsq
    (isNilpotent_binomialSqrt_sub_one ⟨M, hM⟩ M)
    (isNilpotent_binomialSqrt_sub_one ⟨N, hN⟩ N)

/-- **Round-trip collision reversibility**: lifting a unit root `d` to a nilpotently close
discriminant `D'` and then lifting back to `d²` recovers `d`. -/
theorem rootLift_inv_collision {d D' : R} (htwo : IsUnit (2 : R)) (hd : IsUnit d)
    (hD : IsNilpotent (D' - d ^ 2)) :
    rootLift (rootLift d D') (d ^ 2) = d := by
  have hback : IsNilpotent (d ^ 2 - D') := by
    rw [show d ^ 2 - D' = -(D' - d ^ 2) by ring]
    exact hD.neg
  rw [rootLift_rootLift htwo hd hD hback, rootLift_sq_self]

/-- Iterated `rootLift` along a finite chain of discriminants `D : Fin (m + 1) → R`. -/
def rootLiftChain (d : R) : ∀ {m : ℕ}, (Fin (m + 1) → R) → R
  | 0, _ => d
  | m + 1, D => rootLift (rootLiftChain d (fun i => D i.castSucc)) (D (Fin.last (m + 1)))

/-- **Coherence of multi-step collision chains (Paper X Prop. 5.3, X l.3001–3006):**
iterating `rootLift` across any finite sequence of pairwise nilpotently close discriminants
starting at `D 0 = d²` equals the direct lift `rootLift d (D (Fin.last m))`. -/
theorem rootLiftChain_eq_rootLift {d : R} (htwo : IsUnit (2 : R)) (hd : IsUnit d) :
    ∀ {m : ℕ} (D : Fin (m + 1) → R),
      D 0 = d ^ 2 →
      (∀ i : Fin m, IsNilpotent (D i.succ - D i.castSucc)) →
      rootLiftChain d D = rootLift d (D (Fin.last m))
  | 0, D, h0, _ => by
    change d = rootLift d (D 0)
    rw [h0, rootLift_sq_self]
  | m + 1, D, h0, hstep => by
    have hprev := rootLiftChain_eq_rootLift htwo hd (fun i : Fin (m + 1) => D i.castSucc) h0
      (fun i => hstep i.castSucc)
    change rootLift (rootLiftChain d (fun i : Fin (m + 1) => D i.castSucc))
      (D (Fin.last (m + 1))) = rootLift d (D (Fin.last (m + 1)))
    rw [hprev]
    have hDlast : IsNilpotent (D (Fin.last m).castSucc - d ^ 2) := by
      have htele : ∀ k : Fin (m + 1), IsNilpotent (D k.castSucc - d ^ 2) := by
        intro k
        induction k using Fin.induction with
        | zero =>
          change IsNilpotent (D 0 - d ^ 2)
          rw [h0, sub_self]
          exact IsNilpotent.zero
        | succ j ih =>
          have hj := hstep j.castSucc
          rw [show D j.succ.castSucc - d ^ 2 =
            (D j.succ.castSucc - D j.castSucc.castSucc) + (D j.castSucc.castSucc - d ^ 2) by ring]
          exact (Commute.all _ _).isNilpotent_add hj ih
      exact htele (Fin.last m)
    have hlastStep : IsNilpotent (D (Fin.last (m + 1)) - D (Fin.last m).castSucc) := by
      simpa only [Fin.succ_last] using hstep (Fin.last m)
    exact rootLift_rootLift htwo hd hDlast hlastStep

/-- **Paper X Proposition 5.3 nilpotent collision root-lift and Catalan binomial square-root
package (`CollisionRootLiftPackage`)**: bundles explicit inverses `half` of `2` and `dinv` of
`d`, the nilpotency order `nilpOrder` of `(D' - d²) * dinv²`, the Newton-iterated lift
`rootLift d D'`, its uniqueness among square roots congruent to `d` modulo nilpotents, and its
exact identification with the finite Catalan binomial series `d * binomialSqrt`. -/
structure CollisionRootLiftPackage (R : Type*) [CommRing R] where
  /-- Source discriminant root `d`. -/
  root : R
  /-- Inverse `d⁻¹` of the source root. -/
  rootInv : R
  /-- Unit witness `d * d⁻¹ = 1`. -/
  rootMulInv : root * rootInv = 1
  /-- Inverse `1/2` of `2` in `R`. -/
  half : R
  /-- Unit witness `2 * half = 1`. -/
  twoMulHalf : 2 * half = 1
  /-- Target discriminant `D'` after collision. -/
  targetDisc : R
  /-- Nilpotency exponent `N` killing `(D' - d²) * d⁻²`. -/
  nilpOrder : ℕ
  /-- Explicit nilpotency witness `((D' - d²) * d⁻²) ^ N = 0`. -/
  ratioPowZero : ((targetDisc - root ^ 2) * rootInv ^ 2) ^ nilpOrder = 0

namespace CollisionRootLiftPackage

/-- `2` is a unit in `R`. -/
theorem isUnit_two (P : CollisionRootLiftPackage R) : IsUnit (2 : R) :=
  IsUnit.of_mul_eq_one _ P.twoMulHalf

/-- The source discriminant root `d` is a unit in `R`. -/
theorem isUnit_root (P : CollisionRootLiftPackage R) : IsUnit P.root :=
  IsUnit.of_mul_eq_one _ P.rootMulInv

/-- The discriminant difference `D' - d²` is nilpotent. -/
theorem isNilpotent_diff (P : CollisionRootLiftPackage R) :
    IsNilpotent (P.targetDisc - P.root ^ 2) := by
  rw [show P.targetDisc - P.root ^ 2 =
      P.root ^ 2 * ((P.targetDisc - P.root ^ 2) * P.rootInv ^ 2) by
    linear_combination (-(P.targetDisc - P.root ^ 2) * (P.root * P.rootInv + 1)) * P.rootMulInv]
  exact (Commute.all _ _).isNilpotent_mul_left ⟨P.nilpOrder, P.ratioPowZero⟩

/-- The canonical Newton-iterated root lift `rootLift d D'`. -/
def lift (P : CollisionRootLiftPackage R) : R :=
  rootLift P.root P.targetDisc

/-- The relative collision increment `(D' - d²) / d²`. -/
def relIncrement (P : CollisionRootLiftPackage R) : R :=
  (P.targetDisc - P.root ^ 2) * P.rootInv ^ 2

/-- Master Proposition 5.3 certification for `CollisionRootLiftPackage`: establishes
(1) `lift² = D'`, (2) `lift - d` is nilpotent, (3) `lift` is a unit,
(4) `∃! e, e² = D' ∧ IsNilpotent (e - d)`,
(5) `lift = d * binomialSqrt half ((D' - d²) * d⁻²) N`,
(6) sign-equivariance `rootLift (-d) D' = -lift`, and
(7) round-trip reversibility `rootLift lift (d²) = d`. -/
theorem spec (P : CollisionRootLiftPackage R) :
    P.lift ^ 2 = P.targetDisc ∧
    IsNilpotent (P.lift - P.root) ∧
    IsUnit P.lift ∧
    (∃! e : R, e ^ 2 = P.targetDisc ∧ IsNilpotent (e - P.root)) ∧
    P.lift = P.root * binomialSqrt P.half P.relIncrement P.nilpOrder ∧
    rootLift (-P.root) P.targetDisc = -P.lift ∧
    rootLift P.lift (P.root ^ 2) = P.root := by
  have h2 := P.isUnit_two
  have hd := P.isUnit_root
  have hD := P.isNilpotent_diff
  have hl := rootLift_spec h2 hd hD
  exact ⟨hl.1, hl.2, isUnit_rootLift h2 hd hD,
    existsUnique_sq_eq_and_isNilpotent_sub h2 hd hD,
    rootLift_eq_binomialSqrt P.rootMulInv P.twoMulHalf P.ratioPowZero,
    rootLift_neg h2 hd hD,
    rootLift_inv_collision h2 hd hD⟩

/-- Functorial pushforward of a `CollisionRootLiftPackage` along any ring homomorphism
`f : R →+* S` (`CollisionRootLift.map_rootLift`). -/
def map (P : CollisionRootLiftPackage R) (f : R →+* S) : CollisionRootLiftPackage S where
  root := f P.root
  rootInv := f P.rootInv
  rootMulInv := by rw [← map_mul, P.rootMulInv, map_one]
  half := f P.half
  twoMulHalf := by
    have h := congrArg f P.twoMulHalf
    simpa only [map_mul, map_ofNat, map_one] using h
  targetDisc := f P.targetDisc
  nilpOrder := P.nilpOrder
  ratioPowZero := by
    have h := congrArg f P.ratioPowZero
    simpa only [map_pow, map_mul, map_sub, map_zero] using h

/-- Pushing a `CollisionRootLiftPackage` forward along `f : R →+* S` maps `P.lift` to
`f P.lift`. -/
theorem map_lift (P : CollisionRootLiftPackage R) (f : R →+* S) :
    (P.map f).lift = f P.lift :=
  (map_rootLift f P.isUnit_two P.isUnit_root P.isNilpotent_diff).symm

/-- Negating the source discriminant root `d ↦ -d` produces a valid package with negated lift. -/
def neg (P : CollisionRootLiftPackage R) : CollisionRootLiftPackage R where
  root := -P.root
  rootInv := -P.rootInv
  rootMulInv := by rw [neg_mul_neg]; exact P.rootMulInv
  half := P.half
  twoMulHalf := P.twoMulHalf
  targetDisc := P.targetDisc
  nilpOrder := P.nilpOrder
  ratioPowZero := by simpa only [neg_sq] using P.ratioPowZero

/-- Negating the source root negates the lift (`CollisionRootLift.rootLift_neg`). -/
theorem neg_lift (P : CollisionRootLiftPackage R) :
    P.neg.lift = -P.lift :=
  rootLift_neg P.isUnit_two P.isUnit_root P.isNilpotent_diff

/-- Composing a collision lift package `P` (from `d` to `D'`) with a subsequent collision
discriminant `D''` whose difference `D'' - D'` is killed by exponent `M` yields a direct package
from `d` to `D''` whose lift equals the iterated lift `rootLift P.lift D''`
(`CollisionRootLift.rootLift_rootLift`). -/
def compose (P : CollisionRootLiftPackage R) (D'' : R) (M : ℕ)
    (hM : (D'' - P.targetDisc) ^ M = 0) : CollisionRootLiftPackage R where
  root := P.root
  rootInv := P.rootInv
  rootMulInv := P.rootMulInv
  half := P.half
  twoMulHalf := P.twoMulHalf
  targetDisc := D''
  nilpOrder := M + P.nilpOrder
  ratioPowZero := by
    have h1 : ((D'' - P.targetDisc) * P.rootInv ^ 2) ^ M = 0 := by
      rw [mul_pow, hM, zero_mul]
    have hadd : (D'' - P.root ^ 2) * P.rootInv ^ 2 =
        (D'' - P.targetDisc) * P.rootInv ^ 2 + (P.targetDisc - P.root ^ 2) * P.rootInv ^ 2 := by
      ring
    rw [hadd, (Commute.all _ _).add_pow]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkm : M ≤ k
    · rw [pow_eq_zero_of_le hkm h1, zero_mul, zero_mul]
    · have hnk : P.nilpOrder ≤ M + P.nilpOrder - k := by omega
      rw [pow_eq_zero_of_le hnk P.ratioPowZero, mul_zero, zero_mul]

/-- The composed package lift coincides with the two-step iterated lift `rootLift P.lift D''`. -/
theorem compose_lift (P : CollisionRootLiftPackage R) (D'' : R) (M : ℕ)
    (hM : (D'' - P.targetDisc) ^ M = 0) :
    (P.compose D'' M hM).lift = rootLift P.lift D'' :=
  (rootLift_rootLift P.isUnit_two P.isUnit_root P.isNilpotent_diff ⟨M, hM⟩).symm

end CollisionRootLiftPackage

end CollisionRootLiftPackageSection

end ExoticS4.Characters.SatellitePinMatchingAssembly
