/-
Conditional seam-module and arbitrary-ball compression assembly connecting `BankSheetReading`,
`SeamIntegralTransport`, `SeamVolumeFoam`, `DetectionRationalFillings`, and
`TorusBallCompression` into `SeamVolume.GeometricModules`, `DetectionInputs`, and a
conditional non-diffeomorphism theorem via ball compression.
-/
import ExoticS4.Lib.Topology.TorusBallCompression
import ExoticS4.Paper.Detection
import ExoticS4.Paper.DetectionRationalFillings
import ExoticS4.Paper.DetectionSheetReading
import ExoticS4.Paper.SeamIntegralTransport
import ExoticS4.Paper.SeamVolumeFoam

/-!
# Conditional seam-module and arbitrary-ball compression assembly

This module connects five existing paper and topology components into the detection
constructors (`SeamVolume.GeometricModules`, `DetectionVacuum`, `DetectionInputs`,
`DetectionSetup`) and the arbitrary-ball non-diffeomorphism criterion
(`TorusBallCompression`). Every detection conclusion here is **conditional** on an inhabitant
of `DetectionSetup G` or `SeamEndgameInputs G`:

1. **`BankSheetReading` → `SeamVolume.CylinderMarking` & `GeometricModules`**: packages
   collar-side evaluations (`DetectionSheetReading.lean`), framed sheet-exchange chain homotopies
   (`SeamVolumeFoam.lean`), and integral scalar-extension clearing
   (`SeamIntegralTransport.lean`) into `SeamVolume.GeometricModules.ofBankReading`, deriving
   both positive-sector signs (`CylinderMarking.sign`, `CylinderMarking.negative`), the page
   vacuum boundary (`CylinderMarking.page_boundary`), and good-reduction equality
   (`ClearedPair.reduce`) for every prime outside the exhibited denominator.
2. **Ball-comparison → `DetectionVacuum.ordinary` (`RationalFillingComparison`)**: connects
   `RationalFillingComparison.ofBallComparison` (`DetectionRationalFillings.lean`) with
   `DetectionVacuum`, proves base-change functoriality of `fillings_torusPairs` across `ℚ → k`
   and arbitrary field extensions `k → k'` for all `j : ℕ`, and links to
   `DetectionSetup.rational_torusPairs_linearIndependent`.
3. **Constructing `TorusBallCompression` from `DetectionSetup G`**: constructs
   `DetectionSetup.toTorusBallCompression` (over `k` in `H V(X)`) and
   `DetectionSetup.toRationalTorusBallCompression` (over `ℚ` in the rational skein module) using
   compact radius shrinking inside any oriented smooth ball chart `β` and
   `Skein.exists_mk_eq_smul_mk_empty`.
4. **Arbitrary-ball non-diffeomorphism and `DetectionInputs` assembly**: derives
   `DetectionSetup.isEmpty_diffeo_of_ballCompression : IsEmpty (D.sphere.X.Diffeo standardS4)`
   via `TorusBallCompression.isEmpty_diffeo` and passes `GeometricModules.ofBankReading` plus
   `DetectionVacuum.ofBallComparison` into `DetectionInputs` and the conditional exotic `S⁴`
   existence statement given `SeamEndgameInputs G`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: `BankSheetReading`, `signed_page_exchange`, & `IntegralPage` -/

namespace ExoticS4.SeamVolume

open DGCat GComplex CategoryTheory
open scoped TensorProduct

section BankReadingBridge

/-- Additive structure on the rationalization of integral page cohomology. -/
local instance rationalPageGroupAdd (A : Type) [AddCommGroup A] :
    AddCommGroup (RationalPageGroup A) :=
  inferInstanceAs (AddCommGroup (LocalizedModule (nonZeroDivisors ℤ) A))

/-- Rational scalar action on integral page cohomology localized at nonzero integers. -/
local instance rationalPageGroupModule (A : Type) [AddCommGroup A] :
    Module ℚ (RationalPageGroup A) :=
  LocalizedModule.moduleOfIsLocalization (S := nonZeroDivisors ℤ) (M := A) (T := ℚ)

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
  {S : VacuumSewing G K pin} {M : PolygonData S}

/-- Bundled collar-side presentation page data for horizontal sheet cuts `c : SheetCuts M`,
supplying all inputs to `BankSheetReading.horizontalPage` (X 8096–8125, F 561–574). -/
structure BankPageData (c : SheetCuts M) where
  /-- Seam splitting the face along the collared band. -/
  seam : K.cutY.Seam
  /-- Product collar around the chosen seam. -/
  collar : seam.ProductCollar
  /-- Marked negative and positive sides on the collar. -/
  markedBanks : MarkedBanks k S.eval.thom collar
  /-- Relative collar-side evaluation of the eight core and eleven slot sheets. -/
  reading : BankSheetReading c markedBanks
  /-- Page attachment map for framed lifted cylinder stacks before localization. -/
  attach : (Fin 11 → ℤ × ℤ) → ZerothHomotopy (Circle × Displacement K.cutY) →
    (S.eval.capNeg.obj S.eval.face.vacObj).H
  /-- Attachment identity for the core stack evaluated from the collar presentation. -/
  coreAttachment :
    reading.onPage true = attach (banks cores) (.mk (1, liftReading K.cutY cores))
  /-- Attachment identity for the slot stack evaluated from the collar presentation. -/
  slotAttachment :
    reading.onPage false = attach (banks negCollars) (.mk (-1, liftReading K.cutY negCollars))
  /-- Pointed dg base-change functor from the original face to the final localized face. -/
  base : DGFunctor S.eval.face.C M.Rf
  /-- Identification of the vacuum object under `base`. -/
  point : base.obj S.eval.face.vacObj = M.ptf
  /-- Left-module map from the original page to the localized page module. -/
  pageMap : S.eval.capNeg.Hom (base.restrictLeft M.Kf)
  /-- Transport of the original empty filling to the localized page vacuum. -/
  empty : atPoint (fun b => (M.Kf.obj b).H) point ((pageMap.app _).mapH
    ((S.eval.capNeg.obj _).cls S.eval.emptyNeg S.eval.emptyNeg_closed)) = vacuum M
  /-- Ordinary core endomorphisms under the pointed dg base change. -/
  core : ∀ i, endMap base point (((c.cores i).map DiskCut.ordinary).sum.2) =
    (c.sheets false).core i
  /-- Ordinary slot endomorphisms under the pointed dg base change. -/
  slot : ∀ e, endMap base point (((c.slots e).map DiskCut.ordinary).sum.2) =
    (c.sheets false).slot e

namespace BankPageData

variable {c : SheetCuts M} (d : BankPageData c)

/-- Assemble `HorizontalPage c` from `BankPageData c` via `BankSheetReading.horizontalPage`. -/
def toHorizontalPage : HorizontalPage c :=
  d.reading.horizontalPage d.attach d.coreAttachment d.slotAttachment d.base d.point
    d.pageMap d.empty d.core d.slot

/-- Evaluating the collar-side word recovers the signed face stack `c.faceStack b`
(X 8097–8123). -/
theorem read_word (b : Bool) :
    endMap d.reading.reading.functor (d.reading.reading.atEnds _ _ _ _ d.reading.ends)
      (d.reading.word b) = c.faceStack b :=
  d.reading.read_word b

/-- The two collar-presented page attachments agree already before localization (X 8121–8125). -/
theorem onPage_eq : d.reading.onPage true = d.reading.onPage false := by
  have h1 : d.reading.onPage true = onEmpty (c.faceStack true) :=
    congrArg (onEmpty (S := S)) (d.read_word true)
  have h2 : d.reading.onPage false = onEmpty (c.faceStack false) :=
    congrArg (onEmpty (S := S)) (d.read_word false)
  exact h1.trans (d.toHorizontalPage.cut.raw_eq.trans h2.symm)

/-- Signed framed sheet exchange along `K.cutY` specialized to the negative and positive collar
side categories of `d.markedBanks` at the vacuum profile `d.reading.profile`
(X 8106–8120, F 354–355). -/
theorem signed_page_exchange {Z : GComplex k}
    (bend : ChainIso
      (((d.markedBanks.negative.Cat d.reading.profile).tensor
        (d.markedBanks.positive.Cat d.reading.profile)).Hom
        (d.markedBanks.negObj d.reading.profile d.reading.neg,
          d.markedBanks.posObj d.reading.profile d.reading.pos)
        (d.markedBanks.negObj d.reading.profile d.reading.neg,
          d.markedBanks.posObj d.reading.profile d.reading.pos)) Z)
    {f : ((d.markedBanks.negative.Cat d.reading.profile).Hom
      (d.markedBanks.negObj d.reading.profile d.reading.neg)
      (d.markedBanks.negObj d.reading.profile d.reading.neg)).V}
    {g : ((d.markedBanks.positive.Cat d.reading.profile).Hom
      (d.markedBanks.posObj d.reading.profile d.reading.pos)
      (d.markedBanks.posObj d.reading.profile d.reading.pos)).V}
    {q v : ℤ}
    (hf : f ∈ ((d.markedBanks.negative.Cat d.reading.profile).Hom _ _).deg 0 q)
    (hg : g ∈ ((d.markedBanks.positive.Cat d.reading.profile).Hom _ _).deg 0 v)
    {D : Type*} [Category D] [Preadditive D] [Limits.HasCoproducts.{0} D]
    {A B : D} (coefficient : Z.V → (A ⟶ B)) :
    let C := d.markedBanks.negative.Cat d.reading.profile
    let E := d.markedBanks.positive.Cat d.reading.profile
    let a := d.markedBanks.negObj d.reading.profile d.reading.neg
    let b := d.markedBanks.posObj d.reading.profile d.reading.pos
    let J := C.tensor E
    let pair := barPair (J.coyoneda (a, b)) (J.yoneda (a, b))
    let read := (Annular.MeridionalCut.readCollar bend).f
    let n := read ((pair (a, b)).f ((C.id a ⊗ₜ g) ⊗ₜ[k] (f ⊗ₜ E.id b)))
    let t := read ((pair (a, b)).f ((f ⊗ₜ E.id b) ⊗ₜ[k] (C.id a ⊗ₜ g)))
    Nonempty (Homotopy
      (Annular.LiftedBandCorner.placed
        (TopCat.ofHom (ContinuousMap.const (TopCat.of Unit)
          ((1 : Circle), liftReading K.cutY cores)))
        (coefficient n))
      (Annular.LiftedBandCorner.placed
        (TopCat.ofHom (ContinuousMap.const (TopCat.of Unit)
          ((-1 : Circle), liftReading K.cutY negCollars)))
        (coefficient t))) :=
  SeamVolume.signed_page_exchange K.cutY
    (d.markedBanks.negative.Cat d.reading.profile)
    (d.markedBanks.positive.Cat d.reading.profile)
    bend hf hg coefficient

end BankPageData

/-- Integral horizontal-sheet comparison data supplying `IntegralPage.ofSheetScalarExtension`
for `c : SheetCuts M` (X 8121–8125). -/
structure IntegralSheetExtension (c : SheetCuts M) where
  /-- Integral horizontal sheet generators and page module before slot localization. -/
  data : IntegralSheetData
  /-- Comparison map from integral face endomorphisms to the characteristic-zero face. -/
  read : (data.face.Hom data.pt data.pt).H → FaceEnd S
  /-- `read` preserves the vacuum identity endomorphism. -/
  readId : read (data.face.cohomologyCategory.id data.pt) =
    S.eval.face.C.cohomologyCategory.id S.eval.face.vacObj
  /-- `read` preserves composition of vacuum endomorphisms. -/
  readComp : ∀ x y, read (data.face.cohomologyCategory.compL data.pt data.pt data.pt x y) =
    S.eval.face.C.cohomologyCategory.compL _ _ _ (read x) (read y)
  /-- Integral core generators map to the signed face core classes. -/
  coreRead : ∀ i, read (data.core i) = c.faceCore i
  /-- Integral slot generators map to the signed face slot classes. -/
  slotRead : ∀ e, read (data.slot e) = c.faceSlot e
  /-- Rational-to-`k` scalar-extension equivalence on the original page cohomology. -/
  scalarEquiv : (k ⊗[ℚ] RationalPageGroup (data.page.obj data.pt).H) ≃ₗ[k]
    (S.eval.capNeg.obj S.eval.face.vacObj).H
  /-- Compatibility of `scalarEquiv` with the integral page action on the empty filling. -/
  action : ∀ a, scalarEquiv (1 ⊗ₜ[ℚ] toRationalPage
    ((data.page.act data.pt data.pt).mapH₂ a data.empty)) = onEmpty (read a)

namespace IntegralSheetExtension

variable {c : SheetCuts M} (z : IntegralSheetExtension c)

/-- Assemble `IntegralPage p.cut` via `IntegralPage.ofSheetScalarExtension` (X 8121–8125). -/
def toIntegralPage (p : HorizontalPage c) : IntegralPage p.cut :=
  IntegralPage.ofSheetScalarExtension p z.data z.read z.readId z.readComp z.coreRead z.slotRead
    z.scalarEquiv z.action

/-- Rational equality of the two horizontal stacks clears a common positive integer denominator
on the integral page (X 8121–8125). -/
theorem good_reduction (p : HorizontalPage c) :
    Nonempty (ClearedPair (z.data.pageData.value true) (z.data.pageData.value false)) :=
  (z.toIntegralPage p).good_reduction

/-- An exhibited `ClearedPair` clearing the difference of the two integral horizontal stacks. -/
def clearedPair (p : HorizontalPage c) :
    ClearedPair (z.data.pageData.value true) (z.data.pageData.value false) :=
  (z.good_reduction p).some

/-- The two integral horizontal stacks agree after inverting the exhibited denominator. -/
theorem cleared_away (p : HorizontalPage c) :
    let loc := LocalizedModule.mkLinearMap
      (Submonoid.powers ((z.clearedPair p).denominator : ℤ)) (z.data.page.obj z.data.pt).H
    loc (z.data.pageData.value true) = loc (z.data.pageData.value false) :=
  (z.clearedPair p).away

/-- Specialization of the cleared integral horizontal stacks to any coefficient module in which
the exhibited denominator is invertible (X 8123–8125). -/
theorem cleared_specialize (p : HorizontalPage c) {R W : Type} [CommRing R] [AddCommGroup W]
    [Module R W] (hunit : IsUnit ((z.clearedPair p).denominator : R))
    (f : (z.data.page.obj z.data.pt).H →+ W) :
    f (z.data.pageData.value true) = f (z.data.pageData.value false) :=
  (z.clearedPair p).specialize hunit f

/-- Good reduction modulo every prime outside the prime factors of the exhibited denominator
(X 8123–8125). -/
theorem cleared_reduce (p : HorizontalPage c) (q : ℕ) [Fact q.Prime]
    (hgood : q ∉ (z.clearedPair p).denominator.primeFactors)
    {W : Type} [AddCommGroup W] [Module (ZMod q) W]
    (f : (z.data.page.obj z.data.pt).H →+ W) :
    f (z.data.pageData.value true) = f (z.data.pageData.value false) :=
  (z.clearedPair p).reduce q hgood f

end IntegralSheetExtension

variable {D : PolygonSectorData S}

/-- Construct `CylinderMarking D` from a `BankPageData` collar-side evaluation
(X 6498–6523, 8096–8127). -/
def CylinderMarking.ofBankReading (cuts : SheetCuts D.toPolygonData)
    (ordinary : PolygonPlacement (cuts.sheets false))
    (bankPage : BankPageData cuts)
    (volumeEq : D.volumeClass D.ptf =
      mulAt (M := D.toPolygonData) ordinary.inverse (cuts.sheets false).num) :
    CylinderMarking D where
  cuts := cuts
  ordinary := ordinary
  page := bankPage.toHorizontalPage
  volume_eq := volumeEq

/-- Bundled collar-side evaluation, cap-slide, and integral-clearing data for constructing
`SeamVolume.GeometricModules D` via `GeometricModules.ofBankReading`
(X 6498–6523, 8096–8127, 8162–8173). -/
structure BankReadingModulesData (D : PolygonSectorData S) where
  /-- Horizontal disk cuts of the eight cores and eleven slots. -/
  cuts : SheetCuts D.toPolygonData
  /-- Ordinary squared-trace values on the handle faces, cable ends, and slots. -/
  ordinary : PolygonPlacement (cuts.sheets false)
  /-- Collar-side presentation and unlocalized page attachment of the same cuts. -/
  bankPage : BankPageData cuts
  /-- Volume identification on the assembled sector algebra. -/
  volumeEq : D.volumeClass D.ptf =
    mulAt (M := D.toPolygonData) ordinary.inverse (cuts.sheets false).num
  /-- Framed collar sliding cap zero to the exchanged A-end slot. -/
  collar : CapSlide.Collar03 K
  /-- Exterior coefficient evaluation at both ends of the cap slide. -/
  pasting : CapPasting (s := cuts.sheets true) collar
  /-- Pointed left and right module maps for the final bar comparison. -/
  caps : FinalCapMaps D.toPolygonData
  /-- Normalization of the empty cap image to the scalar unit. -/
  empty : capImage (cuts.sheets true) caps.right (S.polygonCap.cls 0) = D.toPolygonData.scal 1
  /-- Integral horizontal-sheet scalar extension certifying good reduction away from finitely
  many primes. -/
  integral : IntegralSheetExtension cuts

/-- Construct `SeamVolume.GeometricModules D` directly from `BankReadingModulesData D`,
deriving both positive-sector signs, the page vacuum boundary, and good reduction for all
primes outside the exhibited denominator (X 6498–6523, 8096–8127, 8162–8173). -/
def GeometricModules.ofBankReading (d : BankReadingModulesData D) : GeometricModules D where
  cylinders := CylinderMarking.ofBankReading d.cuts d.ordinary d.bankPage d.volumeEq
  collar := d.collar
  pasting := d.pasting
  caps := d.caps
  empty := d.empty

namespace BankReadingModulesData

variable (d : BankReadingModulesData D)

/-- The assembled `SeamVolume.GeometricModules D` from `d`. -/
abbrev toGeometricModules : GeometricModules D :=
  GeometricModules.ofBankReading d

include d

/-- Positive-sector action of the designated seam volume on both the polygon scalar copy and
the page vacuum (X 6522–6523, 8126–8127). -/
theorem sign (a : D.toPolygonData.Af) :
    rightAct (M := D.toPolygonData) (D.toPolygonData.scal a) (D.volumeClass D.ptf) =
      D.toPolygonData.scal a ∧
    leftAct (M := D.toPolygonData) (D.volumeClass D.ptf) (vacuum D.toPolygonData) =
      vacuum D.toPolygonData :=
  d.toGeometricModules.cylinders.sign a

/-- Vanishing of the negative-sector projections in C10 and C11 (X 8126–8127). -/
theorem negative (a : D.toPolygonData.Af) :
    ((D.sectors.toRight false).app D.ptf).mapH (D.toPolygonData.scal a) = 0 ∧
      ((D.sectors.toLeft false).app D.ptf).mapH (vacuum D.toPolygonData) = 0 :=
  d.toGeometricModules.cylinders.negative a

/-- Cycle primitive for the page vacuum boundary (X 8126–8127). -/
theorem page_boundary : ∃ v, (D.Kf.obj D.ptf).d v =
    D.Kf.actL D.ptf D.ptf (D.volume D.ptf) D.kOf - D.kOf :=
  d.toGeometricModules.cylinders.page_boundary

/-- The integral page marking induced by `d.bankPage` and `d.integral` (X 8121–8125). -/
def toIntegralPage : IntegralPage d.bankPage.toHorizontalPage.cut :=
  d.integral.toIntegralPage d.bankPage.toHorizontalPage

/-- The exhibited `ClearedPair` annihilating the difference of the two integral horizontal
stacks (X 8121–8125). -/
def clearedPair :
    ClearedPair (d.integral.data.pageData.value true) (d.integral.data.pageData.value false) :=
  d.integral.clearedPair d.bankPage.toHorizontalPage

/-- Good reduction of the two integral horizontal stacks modulo every prime outside the prime
factors of `d.clearedPair.denominator` (X 8123–8125). -/
theorem good_reduction_reduce (q : ℕ) [Fact q.Prime]
    (hgood : q ∉ d.clearedPair.denominator.primeFactors)
    {W : Type} [AddCommGroup W] [Module (ZMod q) W]
    (f : (d.integral.data.page.obj d.integral.data.pt).H →+ W) :
    f (d.integral.data.pageData.value true) = f (d.integral.data.pageData.value false) :=
  d.integral.cleared_reduce d.bankPage.toHorizontalPage q hgood f

/-- Sewn cap powers on `GeometricModules.ofBankReading d` (X 8162–8173). -/
theorem cap_powers (j : ℕ) :
    D.fin.mapH (S.toClv (S.eval.torusClass (K.cap 0) j)) =
      (barPair D.Nf D.Kf D.ptf).mapH₂ (D.toPolygonData.scal (D.toPolygonData.t 0 ^ j))
        (vacuum D.toPolygonData) :=
  d.toGeometricModules.cap_powers j

end BankReadingModulesData

end BankReadingBridge

end ExoticS4.SeamVolume

/-! ### Section 2: Ball-comparison → `DetectionVacuum.ordinary` & base-change functoriality -/

namespace ExoticS4

open scoped TensorProduct

section BallComparisonBridge

variable {k : Type} [Field k] [CharZero k]

/-- Ordinary rational-to-`k` ball-label comparison on a `LasagnaTheory k`, supplying
`RationalFillingComparison.ofBallComparison` uniformly for every knot-bar sphere
(X l.273–280, 8156–8159). -/
structure BallComparisonData (L : LasagnaTheory k) where
  /-- The ordinary lasagna theory over `ℚ`. -/
  rational : LasagnaTheory ℚ
  /-- Scalar-extension equivalence on link homology of every framed link. -/
  label : ∀ ℓ, (k ⊗[ℚ] rational.algebra.H ℓ) ≃ₗ[k] L.algebra.H ℓ
  /-- Homogeneous grading summands over `k` are spanned by rational summands under `label`. -/
  labelGrade : ∀ ℓ h, Submodule.span k
    {x | ∃ v ∈ rational.algebra.grade ℓ h, label ℓ ((1 : k) ⊗ₜ[ℚ] v) = x} =
      L.algebra.grade ℓ h
  /-- Compatibility of ball evaluation with label scalar extension. -/
  ballEq : ∀ {ℓ} (B : BallFilling rational.algebra.H ℓ),
    label ℓ ((1 : k) ⊗ₜ[ℚ] rational.algebra.ev B) =
      L.algebra.ev (B.mapLabels fun j v => label j ((1 : k) ⊗ₜ[ℚ] v))

namespace BallComparisonData

variable {L : LasagnaTheory k} (c : BallComparisonData L) {p₁ p₂ : ℕ}

/-- Assemble `RationalFillingComparison L K` directly via
`RationalFillingComparison.ofBallComparison` (X l.273–280, 8156–8159). -/
def toRationalFillingComparison (K : KnotBarSphere p₁ p₂) : RationalFillingComparison L K :=
  RationalFillingComparison.ofBallComparison c.rational c.label c.labelGrade c.ballEq

/-- For any scalar `a : k` and multiplicity `j : ℕ`, the induced comparison sends
`a ⊗ₜ torusPairs_ℚ j` to `a • torusPairs_k j`. -/
theorem fillings_smul_torusPairs (K : KnotBarSphere p₁ p₂) (a : k) (j : ℕ) :
    (c.toRationalFillingComparison K).fillings
        (a ⊗ₜ[ℚ] c.rational.torusPairs K.X K.o (K.cap 0) j) =
      a • L.torusPairs K.X K.o (K.cap 0) j := by
  have h : a ⊗ₜ[ℚ] c.rational.torusPairs K.X K.o (K.cap 0) j =
      a • ((1 : k) ⊗ₜ[ℚ] c.rational.torusPairs K.X K.o (K.cap 0) j) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul]
  exact congrArg (a • ·) (RationalFillingComparison.fillings_torusPairs
    (c.toRationalFillingComparison K) j)

/-- At `j = 0`, `fillings_torusPairs` agrees with `fillings_empty` via `torusPairs_zero`. -/
theorem fillings_torusPairs_zero (K : KnotBarSphere p₁ p₂) :
    (c.toRationalFillingComparison K).fillings
        ((1 : k) ⊗ₜ[ℚ] c.rational.torusPairs K.X K.o (K.cap 0) 0) =
      L.cls (Filling.empty L.algebra.H K.o (SurfaceData.empty K.X) (by simp)) :=
  (RationalFillingComparison.fillings_torusPairs (c.toRationalFillingComparison K) 0).trans
    (L.torusPairs_zero K.X K.o (K.cap 0))

/-- Rational linear independence of parallel torus pairs descends directly from
`BallComparisonData` whenever the `k`-valued classes are linearly independent (X l.269–280). -/
theorem rational_torusPairs_linearIndependent (K : KnotBarSphere p₁ p₂)
    (h : LinearIndependent k (L.torusPairs K.X K.o (K.cap 0))) :
    LinearIndependent ℚ (c.rational.torusPairs K.X K.o (K.cap 0)) := by
  let _ : Module ℚ (L.S K.X K.o) := Module.compHom _ (algebraMap ℚ k)
  let _ : IsScalarTower ℚ k (L.S K.X K.o) :=
    ⟨fun r a x => by rw [Algebra.smul_def r a]; exact mul_smul _ _ _⟩
  let f := ((c.toRationalFillingComparison K).fillings.restrictScalars ℚ).comp
    (TensorProduct.mk ℚ k (c.rational.S K.X K.o) 1)
  refine LinearIndependent.of_comp f ?_
  have hj (j : ℕ) :
      f (c.rational.torusPairs K.X K.o (K.cap 0) j) = L.torusPairs K.X K.o (K.cap 0) j :=
    RationalFillingComparison.fillings_torusPairs (c.toRationalFillingComparison K) j
  simpa only [Function.comp_def, hj] using h.restrict_scalars' ℚ

end BallComparisonData

/-- Functoriality of `fillings_torusPairs` across any field extension `φ : k →+* k'` and any
`φ`-semilinear skein comparison preserving the parallel torus pairs (X l.273–280, 8156–8169). -/
theorem RationalFillingComparison.fillings_torusPairs_functorial
    {k' : Type} [Field k'] [CharZero k'] (φ : k →+* k')
    {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {L : LasagnaTheory k} {L' : LasagnaTheory k'}
    (D : RationalFillingComparison L K) (D' : RationalFillingComparison L' K)
    (Φ : L.S K.X K.o →ₛₗ[φ] L'.S K.X K.o)
    (hΦ : ∀ j : ℕ, Φ (L.torusPairs K.X K.o (K.cap 0) j) = L'.torusPairs K.X K.o (K.cap 0) j)
    (a : k) (j : ℕ) :
    Φ (D.fillings (a ⊗ₜ[ℚ] D.rational.torusPairs K.X K.o (K.cap 0) j)) =
      D'.fillings (φ a ⊗ₜ[ℚ] D'.rational.torusPairs K.X K.o (K.cap 0) j) := by
  have ha : a ⊗ₜ[ℚ] D.rational.torusPairs K.X K.o (K.cap 0) j =
      a • ((1 : k) ⊗ₜ[ℚ] D.rational.torusPairs K.X K.o (K.cap 0) j) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hφa : φ a ⊗ₜ[ℚ] D'.rational.torusPairs K.X K.o (K.cap 0) j =
      φ a • ((1 : k') ⊗ₜ[ℚ] D'.rational.torusPairs K.X K.o (K.cap 0) j) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ha, map_smul, D.fillings_torusPairs, map_smulₛₗ, hΦ j, hφa, map_smul,
    D'.fillings_torusPairs]

/-- Functoriality of `RationalFillingComparison.ofBallComparison` across a compatible base change
`k → k'` of lasagna ball labels: composing the `k → k'` skein lift with `ofBallComparison` over
`k` agrees on every torus-pair class `j : ℕ` with `ofBallComparison` over `k'`
(X l.273–280, 8156–8169). -/
theorem BallComparisonData.fillings_torusPairs_baseChange
    {k' : Type} [Field k'] [CharZero k'] [Algebra k k']
    {p₁ p₂ : ℕ} (K : KnotBarSphere p₁ p₂)
    {L : LasagnaTheory k} {L' : LasagnaTheory k'}
    (c : BallComparisonData L) (c' : BallComparisonData L')
    (e : ∀ ℓ, (k' ⊗[k] L.algebra.H ℓ) ≃ₗ[k'] L'.algebra.H ℓ)
    (eGrade : ∀ ℓ h, Submodule.span k'
      {x | ∃ v ∈ L.algebra.grade ℓ h, e ℓ ((1 : k') ⊗ₜ[k] v) = x} = L'.algebra.grade ℓ h)
    (eBall : ∀ {ℓ} (B : BallFilling L.algebra.H ℓ),
      e ℓ ((1 : k') ⊗ₜ[k] L.algebra.ev B) =
        L'.algebra.ev (B.mapLabels fun j v => e j ((1 : k') ⊗ₜ[k] v))) :
    ∃ Φ : (k' ⊗[k] L.S K.X K.o) →ₗ[k'] L'.S K.X K.o,
      ∀ (a' : k') (a : k) (j : ℕ),
        Φ (a' ⊗ₜ[k] (c.toRationalFillingComparison K).fillings
            (a ⊗ₜ[ℚ] c.rational.torusPairs K.X K.o (K.cap 0) j)) =
          (c'.toRationalFillingComparison K).fillings
            ((a' * algebraMap k k' a) ⊗ₜ[ℚ] c'.rational.torusPairs K.X K.o (K.cap 0) j) := by
  let _ : Module k (L'.S K.X K.o) := Module.restrictScalars k k' _
  let _ : IsScalarTower k k' (L'.S K.X K.o) := IsScalarTower.restrictScalars k k' _
  let ext := fun ℓ (v : L.algebra.H ℓ) => e ℓ ((1 : k') ⊗ₜ[k] v)
  have ext_grade (ℓ : FramedLink) (h : ℤ) (v : L.algebra.H ℓ)
      (hv : v ∈ L.algebra.grade ℓ h) : ext ℓ v ∈ L'.algebra.grade ℓ h :=
    eGrade ℓ h ▸ Submodule.subset_span ⟨v, hv, rfl⟩
  have ext_add (ℓ : FramedLink) (v w : L.algebra.H ℓ) :
      ext ℓ (v + w) = ext ℓ v + ext ℓ w := by
    simp only [ext, TensorProduct.tmul_add, map_add]
  have ext_smul (ℓ : FramedLink) (a : k) (v : L.algebra.H ℓ) :
      ext ℓ (a • v) = (algebraMap k k' a) • ext ℓ v := by
    change e ℓ ((1 : k') ⊗ₜ[k] (a • v)) = (algebraMap k k' a) • e ℓ (1 ⊗ₜ[k] v)
    rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul k' a ((1 : k') ⊗ₜ[k] v),
      map_smul]
  have smul_sign (z : ℤ) (x : L'.S K.X K.o) : (z : k) • x = (z : k') • x := by
    change (algebraMap k k' (z : k)) • x = (z : k') • x
    rw [map_intCast]
  let descend : L.S K.X K.o →ₗ[k] L'.S K.X K.o :=
    Skein.lift (A := L.algebra) (fun F => L'.cls (F.mapLabels ext))
      (fun F F' ε hi => by
        rw [smul_sign]
        exact Skein.mk_eq_of_signedIsotopy (A := L'.algebra) (hi.mapLabels ext ext_grade))
      (fun F i B F' ε hB hs hv => by
        have hb : L'.algebra.ev (B.mapLabels ext) = (F.mapLabels ext).label i :=
          (eBall B).symm.trans (congrArg (ext (F.link i)) hv)
        rw [smul_sign]
        exact Skein.mk_eq_of_signedSubst (A := L'.algebra) (hB.mapLabels ext)
          (hs.mapLabels ext ext_grade) hb)
      (fun F i v w => by
        simp only [Filling.mapLabels_updateLabel, ext_add, LasagnaTheory.cls]
        exact Skein.mk_updateLabel_add (A := L'.algebra) _ _ _ _)
      (fun F i a v => by
        simp only [Filling.mapLabels_updateLabel, ext_smul, LasagnaTheory.cls]
        exact Skein.mk_updateLabel_smul (A := L'.algebra) _ _ _ _)
  refine ⟨descend.liftBaseChange k', fun a' a j => ?_⟩
  rw [c.fillings_smul_torusPairs K a j, c'.fillings_smul_torusPairs K (a' * algebraMap k k' a) j]
  have htmul : a' ⊗ₜ[k] (a • L.torusPairs K.X K.o (K.cap 0) j) =
      (a' * algebraMap k k' a) • ((1 : k') ⊗ₜ[k] L.torusPairs K.X K.o (K.cap 0) j) := by
    rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul k' a,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_one, mul_comm (algebraMap k k' a) a']
  rw [htmul, map_smul, LinearMap.liftBaseChange_one_tmul]
  congr 1
  refine (Skein.lift_mk _ _ _ _ _ (K.polygonPairs L j)).trans ?_
  apply congrArg L'.cls
  dsimp only [Filling.mapLabels]
  congr 1
  exact funext fun i => Fin.elim0 i

/-- Construct `DetectionVacuum G m p` using `RationalFillingComparison.ofBallComparison`
for `DetectionVacuum.ordinary` (X l.273–280, 1991–2028, 8164–8169). -/
def DetectionVacuum.ofBallComparison (G : DerivedGluingTheory k) (m : DetectionManifold)
    (p : DetectionPin (k := k) m) (c : BallComparisonData G.lasagna)
    (sewing : VacuumSewing G m.sphere p.pin)
    (pageSewing : DetectionPageSewing sewing p.loops (CapLift.ofPolygonPairs sewing.eval)) :
    DetectionVacuum G m p where
  ordinary := c.toRationalFillingComparison m.sphere
  sewing := sewing
  pageSewing := pageSewing

/-- For any `DetectionSetup G` whose `ordinary` comparison comes from `BallComparisonData`,
`DetectionSetup.rational_torusPairs_linearIndependent` directly certifies rational linear
independence in `c.rational.S` (X l.269–280). -/
theorem DetectionSetup.rational_torusPairs_linearIndependent_of_ballComparison
    [IsAlgClosed k] {G : DerivedGluingTheory k} (D : DetectionSetup G)
    (c : BallComparisonData G.lasagna)
    (hord : D.ordinary = c.toRationalFillingComparison D.sphere) :
    LinearIndependent ℚ (c.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0)) := by
  have h := D.rational_torusPairs_linearIndependent
  rw [hord] at h
  exact h

end BallComparisonBridge

/-! ### Section 3: Actual `TorusBallCompression` instance from any `DetectionSetup G` -/

section BallCompressionEndgame

open scoped Manifold ContDiff Topology
open Metric Set TauCeti.Manifold.Orientation

/-- Compact radius shrinking inside any oriented smooth ball chart: any compact subset of
`β '' ball (0 : E4) 1` lies inside `β '' ball (0 : E4) ρ` for some radius `ρ < 1`. -/
theorem IsBallChart.exists_radius_lt_one_of_isCompact
    {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {β : E4 → W} (hβ : IsBallChart o β) {K : Set W} (hK : IsCompact K)
    (hsub : K ⊆ β '' ball (0 : E4) 1) :
    ∃ ρ : ℝ, ρ < 1 ∧ K ⊆ β '' ball (0 : E4) ρ := by
  obtain ⟨U, -, hBU, hinj, hloc⟩ := hβ
  have h1U : ball (0 : E4) 1 ⊆ U := ball_subset_closedBall.trans hBU
  have hβloc : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ β (ball (0 : E4) 1) :=
    fun y => (hloc y (h1U y.property)).1
  let Φ := hβloc.partialDiffeomorphOfInjOn isOpen_ball (hinj.mono h1U)
  have hopen : ∀ r : {r : ℝ // r < 1}, IsOpen (β '' ball (0 : E4) r.val) := by
    intro r
    have hsubSrc : ball (0 : E4) r.val ⊆ Φ.toOpenPartialHomeomorph.source := by
      change ball (0 : E4) r.val ⊆ Φ.source
      rw [IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]
      exact ball_subset_ball r.property.le
    have himg : Φ.toOpenPartialHomeomorph '' ball (0 : E4) r.val = β '' ball (0 : E4) r.val := by
      ext x
      simp only [mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
    rw [← himg]
    exact Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball hsubSrc
  have hcover : K ⊆ ⋃ r : {r : ℝ // r < 1}, β '' ball (0 : E4) r.val := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hsub hx
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    refine mem_iUnion.mpr ⟨⟨(‖z‖ + 1) / 2, by linarith⟩, z, ?_, rfl⟩
    rw [mem_ball_zero_iff]
    linarith
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun r : {r : ℝ // r < 1} => β '' ball (0 : E4) r.val)
    hopen hcover
  by_cases hne : t.Nonempty
  · let ρ : ℝ := (t.image Subtype.val).max' (hne.image Subtype.val)
    refine ⟨ρ, ?_, ?_⟩
    · rw [Finset.max'_lt_iff]
      intro y hy
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
      exact r.property
    · intro x hx
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp (ht hx)
      have hle : r.val ≤ ρ := Finset.le_max' _ r.val (Finset.mem_image_of_mem _ hr)
      exact image_mono (ball_subset_ball hle) hxr
  · refine ⟨0, zero_lt_one, ?_⟩
    intro x hx
    obtain ⟨r, hr, -⟩ := mem_iUnion₂.mp (ht hx)
    exact (hne ⟨r, hr⟩).elim

/-- Any parallel torus-pair filling lying inside an oriented smooth ball chart `β` compresses
to a scalar multiple of the empty filling in `L.S X o` (X l.62–64). -/
theorem LasagnaTheory.exists_torusPairs_eq_smul_empty_of_subset_ball
    {k : Type} [Field k] (L : LasagnaTheory k) {X : ClosedSmooth4} {o : X.Orientation}
    (cap : TorusCap X) (j : ℕ) {β : E4 → X} (hβ : IsBallChart o β)
    (hsub : (torusSurface cap.pairsChart.ι j).carrier ⊆ β '' ball (0 : E4) 1) :
    ∃ a : k, L.torusPairs X o cap j =
      a • L.cls (Filling.empty L.algebra.H o (SurfaceData.empty X) (by simp)) := by
  let F := Filling.torusPairs L.algebra.H o (SurfaceData.empty X) cap.injective
    cap.isLocalDiffeomorph j
  have hK : IsCompact F.surface.carrier := F.isFramedSurface.isClosed.isCompact
  obtain ⟨ρ, hρ, hρsub⟩ := hβ.exists_radius_lt_one_of_isCompact hK hsub
  exact Skein.exists_mk_eq_smul_mk_empty L.span_empty (by simp) F hβ hρ hρsub (fun i => i.elim0)

namespace DetectionSetup

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}

/-- **Actual `TorusBallCompression` instance from any `DetectionSetup G`** (X l.62–64, 269–272):
the detector evaluates the empty filling and arbitrary embedded torus pairs via
`D.sewing.eval.fromLasagna`, separates `c₀` and `c₁` via `D.torus_detection` restricted to
`Fin 2`, and compresses the distinguished pair in every oriented smooth ball chart via compact
radius shrinking and `Skein.exists_mk_eq_smul_mk_empty`. -/
def toTorusBallCompression [IsAlgClosed k] (D : DetectionSetup G) :
    TorusBallCompression (k := k) D.sphere.X D.sewing.eval.V.H
      (D.torusClass 0) (D.torusClass 1) where
  o := D.sphere.o
  cap := D.sphere.cap 0
  detect
    | none => D.sewing.eval.fromLasagna
        (G.lasagna.cls (Filling.empty G.lasagna.algebra.H D.sphere.o
          (SurfaceData.empty D.sphere.X) (by simp)))
    | some c => D.sewing.eval.fromLasagna (G.lasagna.torusPairs D.sphere.X D.sphere.o c 1)
  empty_class := (congrArg D.sewing.eval.fromLasagna
    (G.lasagna.torusPairs_zero D.sphere.X D.sphere.o (D.sphere.cap 0))).symm
  pair_class := rfl
  independent := by
    have heq : ![D.torusClass 0, D.torusClass 1] = fun i : Fin 2 => D.torusClass i := by
      ext i
      fin_cases i <;> rfl
    rw [heq]
    exact D.torus_detection.comp (fun i : Fin 2 => (i : ℕ)) Fin.val_injective
  compress β hβ hsub := by
    obtain ⟨a, ha⟩ := G.lasagna.exists_torusPairs_eq_smul_empty_of_subset_ball
      (D.sphere.cap 0) 1 hβ hsub
    refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
    change a • D.sewing.eval.fromLasagna
        (G.lasagna.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) 0) =
      D.sewing.eval.fromLasagna (G.lasagna.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) 1)
    rw [ha, map_smul, G.lasagna.torusPairs_zero]

/-- **Rational `TorusBallCompression` instance from any `DetectionSetup G`** (over `ℚ`, directly
in `D.ordinary.rational.S D.sphere.X D.sphere.o`). -/
def toRationalTorusBallCompression [IsAlgClosed k] (D : DetectionSetup G) :
    TorusBallCompression (k := ℚ) D.sphere.X (D.ordinary.rational.S D.sphere.X D.sphere.o)
      (D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) 0)
      (D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) 1) where
  o := D.sphere.o
  cap := D.sphere.cap 0
  detect
    | none => D.ordinary.rational.cls (Filling.empty D.ordinary.rational.algebra.H D.sphere.o
        (SurfaceData.empty D.sphere.X) (by simp))
    | some c => D.ordinary.rational.torusPairs D.sphere.X D.sphere.o c 1
  empty_class :=
    (D.ordinary.rational.torusPairs_zero D.sphere.X D.sphere.o (D.sphere.cap 0)).symm
  pair_class := rfl
  independent := by
    have heq :
        ![D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) 0,
          D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) 1] =
        fun i : Fin 2 =>
          D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) i := by
      ext i
      fin_cases i <;> rfl
    rw [heq]
    exact D.rational_torusPairs_linearIndependent.comp (fun i : Fin 2 => (i : ℕ))
      Fin.val_injective
  compress β hβ hsub := by
    obtain ⟨a, ha⟩ := D.ordinary.rational.exists_torusPairs_eq_smul_empty_of_subset_ball
      (D.sphere.cap 0) 1 hβ hsub
    refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
    change a • D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) 0 =
      D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) 1
    rw [ha, D.ordinary.rational.torusPairs_zero]

/-- **Independent arbitrary-ball non-diffeomorphism theorem** (Astra Section 3 C; X l.62–64):
any `DetectionSetup G` rules out a diffeomorphism `D.sphere.X ≃_∞ S⁴` via
`TorusBallCompression.isEmpty_diffeo`, bypassing `LasagnaTheory.invariance` and
`LasagnaTheory.sphere_rank`. -/
theorem isEmpty_diffeo_of_ballCompression [IsAlgClosed k] (D : DetectionSetup G) :
    IsEmpty (D.sphere.X.Diffeo standardS4) :=
  D.toTorusBallCompression.isEmpty_diffeo

/-- Rational-skein variant of the arbitrary-ball non-diffeomorphism theorem via
`DetectionSetup.toRationalTorusBallCompression`. -/
theorem isEmpty_diffeo_of_rationalBallCompression [IsAlgClosed k] (D : DetectionSetup G) :
    IsEmpty (D.sphere.X.Diffeo standardS4) :=
  D.toRationalTorusBallCompression.isEmpty_diffeo

end DetectionSetup

end BallCompressionEndgame

/-! ### Section 4: Connecting `ofBankReading` and `ofBallComparison` to `DetectionInputs` -/

section DetectionInputsWiring

/-- Construct `DetectionInputs G` from `BallComparisonData G.lasagna` (for C8
`DetectionVacuum.ordinary`) and `SeamVolume.BankReadingModulesData` (for C10
`SeamVolume.GeometricModules`), deriving both positive-sector signs, the page vacuum
boundary, and good-reduction clearing alongside the conditional detection assembly
(X 273–280, 6498–6523, 8096–8127, 8156–8180). -/
def DetectionInputs.ofBankReadingAndBallComparison (G : DerivedGluingTheory ℂ)
    (c6 : DetectionManifold) (c7 : DetectionPin (k := ℂ) c6)
    (ballComparison : BallComparisonData G.lasagna)
    (sewing : VacuumSewing G c6.sphere c7.pin)
    (pageSewing : DetectionPageSewing sewing c7.loops (CapLift.ofPolygonPairs sewing.eval))
    (c9 : AnnularTheory ℂ) (c9Comparison : AnnularComparison G.gl2 c9)
    (c10Sector : PolygonSectorData sewing)
    (c10Annular : c10Sector.annular = c9)
    (c10Comparison : (c10Annular ▸ c10Sector.annularTie) = c9Comparison)
    (bankReading : SeamVolume.BankReadingModulesData c10Sector)
    (c11Estimates : PageEstimateData
      (SeamVolume.GeometricModules.ofBankReading bankReading).polygon) :
    DetectionInputs G where
  c6 := c6
  c7 := c7
  c8 := DetectionVacuum.ofBallComparison G c6 c7 ballComparison sewing pageSewing
  c9 := c9
  c9Comparison := c9Comparison
  c10Sector := c10Sector
  c10Annular := c10Annular
  c10Comparison := c10Comparison
  c10Markings := SeamVolume.GeometricModules.ofBankReading bankReading
  c11Estimates := c11Estimates

/-- Bundled detection inputs replacing opaque `DetectionVacuum.ordinary` and
`SeamVolume.GeometricModules` fields by explicit `BallComparisonData` and
`SeamVolume.BankReadingModulesData` (X 273–280, 6498–6523, 8096–8127, 8156–8180). -/
structure SeamEndgameInputs (G : DerivedGluingTheory ℂ) where
  /-- C6: the knot-bar sphere and its based exterior marking. -/
  c6 : DetectionManifold
  /-- C7: the matched pin and based page loops on these bars. -/
  c7 : DetectionPin (k := ℂ) c6
  /-- C8: rational-to-`ℂ` ordinary ball-label comparison. -/
  ballComparison : BallComparisonData G.lasagna
  /-- C8: chosen vacuum sewing on `c6` and `c7`. -/
  sewing : VacuumSewing G c6.sphere c7.pin
  /-- C8: three-page refinement with supported cap lifts. -/
  pageSewing : DetectionPageSewing sewing c7.loops (CapLift.ofPolygonPairs sewing.eval)
  /-- C9: meridional annular theory. -/
  c9 : AnnularTheory ℂ
  /-- C9: comparison with `G.gl2`. -/
  c9Comparison : AnnularComparison G.gl2 c9
  /-- C10: polygon sector data on `sewing`. -/
  c10Sector : PolygonSectorData sewing
  /-- C10 uses the chosen C9 theory. -/
  c10Annular : c10Sector.annular = c9
  /-- C10 uses the same C9 comparison. -/
  c10Comparison : (c10Annular ▸ c10Sector.annularTie) = c9Comparison
  /-- C10: collar-side evaluations, cap slide, and integral scalar extension. -/
  bankReading : SeamVolume.BankReadingModulesData c10Sector
  /-- C11: page estimates before the vacuum-sign boundary. -/
  c11Estimates : PageEstimateData
    (SeamVolume.GeometricModules.ofBankReading bankReading).polygon

namespace SeamEndgameInputs

variable {G : DerivedGluingTheory ℂ} (I : SeamEndgameInputs G)

/-- Assemble `DetectionInputs G` from `SeamEndgameInputs G`. -/
def toDetectionInputs : DetectionInputs G :=
  DetectionInputs.ofBankReadingAndBallComparison G I.c6 I.c7 I.ballComparison I.sewing
    I.pageSewing I.c9 I.c9Comparison I.c10Sector I.c10Annular I.c10Comparison I.bankReading
    I.c11Estimates

/-- Assemble `DetectionSetup G` directly from `SeamEndgameInputs G`. -/
def toSetup : DetectionSetup G :=
  I.toDetectionInputs.toSetup

/-- Positive-sector action of the designated seam volume on both polygon scalars and the page
vacuum (X 6522–6523, 8126–8127). -/
theorem positive_signs (a : I.c10Sector.toPolygonData.Af) :
    SeamVolume.rightAct (M := I.c10Sector.toPolygonData) (I.c10Sector.toPolygonData.scal a)
        (I.c10Sector.volumeClass I.c10Sector.ptf) =
      I.c10Sector.toPolygonData.scal a ∧
    SeamVolume.leftAct (M := I.c10Sector.toPolygonData)
        (I.c10Sector.volumeClass I.c10Sector.ptf)
        (SeamVolume.vacuum I.c10Sector.toPolygonData) =
      SeamVolume.vacuum I.c10Sector.toPolygonData :=
  I.bankReading.sign a

/-- Vanishing of the negative-sector projections in C10 and C11 (X 8126–8127). -/
theorem negative_vanishing (a : I.c10Sector.toPolygonData.Af) :
    ((I.c10Sector.sectors.toRight false).app I.c10Sector.ptf).mapH
        (I.c10Sector.toPolygonData.scal a) = 0 ∧
      ((I.c10Sector.sectors.toLeft false).app I.c10Sector.ptf).mapH
        (SeamVolume.vacuum I.c10Sector.toPolygonData) = 0 :=
  I.bankReading.negative a

/-- Cycle primitive for the page vacuum boundary (X 8126–8127). -/
theorem page_boundary : ∃ v, (I.c10Sector.Kf.obj I.c10Sector.ptf).d v =
    I.c10Sector.Kf.actL I.c10Sector.ptf I.c10Sector.ptf
      (I.c10Sector.volume I.c10Sector.ptf) I.c10Sector.kOf - I.c10Sector.kOf :=
  I.bankReading.page_boundary

/-- Good reduction of the two integral horizontal stacks modulo every prime outside the prime
factors of `I.bankReading.clearedPair.denominator` (X 8121–8125). -/
theorem good_reduction (q : ℕ) [Fact q.Prime]
    (hgood : q ∉ I.bankReading.clearedPair.denominator.primeFactors)
    {W : Type} [AddCommGroup W] [Module (ZMod q) W]
    (f : (I.bankReading.integral.data.page.obj I.bankReading.integral.data.pt).H →+ W) :
    f (I.bankReading.integral.data.pageData.value true) =
      f (I.bankReading.integral.data.pageData.value false) :=
  I.bankReading.good_reduction_reduce q hgood f

/-- **Theorem X:1.2 (Torus detection)** directly from `SeamEndgameInputs G`. -/
theorem torus_detection : LinearIndependent ℂ I.toSetup.torusClass :=
  I.toSetup.torus_detection

/-- Rational linear independence of parallel torus pairs in `I.ballComparison.rational`
directly from `SeamEndgameInputs G` (X l.269–280). -/
theorem rational_torusPairs_linearIndependent :
    LinearIndependent ℚ
      (I.ballComparison.rational.torusPairs I.c6.sphere.X I.c6.sphere.o (I.c6.sphere.cap 0)) :=
  I.toSetup.rational_torusPairs_linearIndependent_of_ballComparison I.ballComparison rfl

/-- Actual `TorusBallCompression` instance constructed directly from `SeamEndgameInputs G`. -/
def toTorusBallCompression :
    TorusBallCompression (k := ℂ) I.c6.sphere.X I.sewing.eval.V.H
      (I.toSetup.torusClass 0) (I.toSetup.torusClass 1) :=
  I.toSetup.toTorusBallCompression

/-- **Independent arbitrary-ball non-diffeomorphism theorem** directly from
`SeamEndgameInputs G` via `TorusBallCompression.isEmpty_diffeo`. -/
theorem isEmpty_diffeo_of_ballCompression : IsEmpty (I.c6.sphere.X.Diffeo standardS4) :=
  I.toSetup.isEmpty_diffeo_of_ballCompression

end SeamEndgameInputs

/-- Conditional existence of an exotic `S⁴` given a derived gluing theory `G` and
`I : SeamEndgameInputs G`, via arbitrary-ball compression. Does not construct an inhabitant
of `SeamEndgameInputs G`. -/
theorem exists_exotic_sphere_of_seamEndgameInputs (G : DerivedGluingTheory ℂ)
    (I : SeamEndgameInputs G) :
    ∃ X : ClosedSmooth4, Nonempty (ContinuousMap.HomotopyEquiv X S4) ∧
      IsEmpty (X.Diffeo standardS4) :=
  ⟨I.c6.sphere.X, I.c6.sphere.homotopyEquiv_sphere, I.isEmpty_diffeo_of_ballCompression⟩

/-- Conditional negation of Mathlib's 4-dimensional smooth Poincaré statement given a derived
gluing theory `G` and `I : SeamEndgameInputs G`, via arbitrary-ball compression. Does not
construct an inhabitant of `SeamEndgameInputs G`. -/
theorem smooth_poincare_dimension_four_false_of_seamEndgameInputs (G : DerivedGluingTheory ℂ)
    (I : SeamEndgameInputs G) :
    ¬ ∀ (M : Type) [TopologicalSpace M] [T2Space M],
      ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4 := by
  intro H
  obtain ⟨X, ⟨e⟩, hne⟩ := exists_exotic_sphere_of_seamEndgameInputs G I
  exact hne.false (H X.carrier X.charted X.smooth e).some

end DetectionInputsWiring

end ExoticS4
