/-
Paper X, Sections 5–6 (Theorem 5.A & Lemma 6.6): positive-width elimination at a common signed
string prime, middle-diagonal localization assembly, retained exterior crossing-word and
cuff-fraction naturality, and combined C8 sewing-support assembly into `VacuumSewing`.
-/
import ExoticS4.Paper.Sewing
import ExoticS4.Paper.Sewing.TotalStringSupport
import ExoticS4.Paper.Sewing.LocalizedSignedSupport
import ExoticS4.Paper.Sewing.MiddleLocalization
import ExoticS4.Paper.Sewing.MiddleSupport
import ExoticS4.Paper.Sewing.CuffFractions
import ExoticS4.Paper.SewingWidthSupport
import ExoticS4.Paper.SewingWidthValuation
import ExoticS4.Paper.SewingWidthClasses
import ExoticS4.Paper.Survival.PairedComparison

/-!
# Positive-Width Elimination & Middle-Diagonal Localization Assembly (C8)

This module unites the C8 positive-width elimination, common string-prime support, and
middle-diagonal localization components of Paper X §§5–6 (Theorem 5.A and Lemma 6.6; advancing
`VacuumSewing` toward `Detection.lean:212`):

1. **Common-prime `HasSignedWidthTests` builder (`PositiveWidthTestPackage`)**:
   Combines `MarkedInitialSewing.exists_commonPrime_of_Wini`,
   `MarkedInitialSewing.exists_localized_string_of_signed_model`,
   `MarkedInitialSewing.SignedFaceSymbols.locallyNilpotent_of_factors`,
   `MarkedInitialSewing.SignedStringAt.regular`, and
   `MarkedInitialSewing.SignedFourFaces.subsingleton_of_integral_support` to build
   `SignedStringAt`, `SignedWidthStrings`, and `HasSignedWidthTests`, discharging
   `VacuumSewing.thm_5A` (`S.initialSewing.zeroIncl.QuasiIso`).
2. **Conditional Lemma 6.6 middle-localization assembly (`MiddleLocalizationPackage`)**:
   Combines `Sewing.middleLocalization_quasiIso_of_strings` with `Sewing.rename_middle_test` and
   `DGCat.DGFunctor.pairedRightMap`, discharging `VacuumSewing.lemma_6_6` (`locMid.QuasiIso`)
   from exterior-representative renaming and diagonal-cofiber string detection.
3. **Retained exterior crossing-word & cuff-fraction naturality (`ExteriorSpanModel`)**:
   Proves chain- and cohomology-level transport of length-one `DGCat.crossingWord` witnesses
   (`pushBarTensor_crossingWord`, `barMapRight_crossingWord`, `barMap_crossingWord`,
   `middleLocalizationMap_crossingWord`, `pairedRightMap_crossingWord`) and finite first-jet
   denominator words (`Handles.placedLeftJetWord_natural`) across the middle-diagonal localization
   span `Wvert → WvertA ← Wmid → Wclv`.
4. **Combined C8 sewing-support assembly (`C8SewingBaseData`, `C8SewingSupportPackage`)**:
   Packages Theorem 5.A and Lemma 6.6 together into a reusable constructor feeding `VacuumSewing`
   fields (`signedWidthTests`, `lemma_6_6`, and `toClv` compatibility).
-/

noncomputable section

namespace ExoticS4.Sewing

open CategoryTheory TensorProduct DGCat GComplex Strict Handles MarkedInitialSewing Spikes.R19

/-! ## Section 1: Common-prime `HasSignedWidthTests` builder and Theorem 5.A discharge -/

section PositiveWidthAssembly

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {T : ThomModel}
  {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
  {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T}

/-- Common-prime factor-support realization data for the four signed face evaluations at a marked
vertex `x` and width site `site` (Paper F l.3001–3008, X l.2205–2243). Each face equation is
realized as a locally nilpotent scalar on one incident factor whose support captures every
supporting prime of the string coefficient module `H`. -/
structure CommonPrimeFactorReading {S : MarkedInitialSewing Y P}
    (x : S.localized.Obj) (site : S.WidthSite)
    (A : Type) [CommRing A] (H : ModuleCat.{0} A)
    (E : SweepTheory k F Y) (B : ∀ j, SweepTheory k (P.face j) (P.geometry j)) where
  /-- The four signed face evaluations valued in the string ring `A`. -/
  faces : SignedFourFaces E B x A
  /-- Indexing type of incident cap and Hom string factors. -/
  factorIdx : Type
  /-- Symbol ring acting on each incident factor. -/
  factorRing : factorIdx → CommRingCat.{0}
  /-- Cohomology module of each incident factor. -/
  factorMod : ∀ j, ModuleCat.{0} (factorRing j)
  /-- Ring homomorphism from each factor symbol ring into the string ring `A`. -/
  factorMap : ∀ j, factorRing j →+* A
  /-- Every prime supporting `H` contracts into the support of every incident factor. -/
  supports : ∀ q ∈ Module.support A H, ∀ j,
    q.comap (factorMap j) ∈ Module.support (factorRing j) (factorMod j)
  /-- Each exterior face equation is realized by a locally nilpotent scalar on some factor. -/
  exteriorFactor : ∀ f ∈ faces.exterior.equations, ∃ j r,
    MvPolynomial.eval (fun u => faces.exterior.symbol u.1 u.2.1 u.2.2) f = factorMap j r ∧
      ∀ z : factorMod j, ∃ d : ℕ, r ^ d • z = 0
  /-- Each Heegaard page equation is realized by a locally nilpotent scalar on some factor. -/
  pageFactor : ∀ c, ∀ f ∈ (faces.page c).equations, ∃ j r,
    MvPolynomial.eval (fun u => (faces.page c).symbol u.1 u.2.1 u.2.2) f = factorMap j r ∧
      ∀ z : factorMod j, ∃ d : ℕ, r ^ d • z = 0
  /-- Symbol of the inverse to the shifted leading arrow at `site`. -/
  inverse : A
  /-- The leading collar symbol and `inverse` multiply to `1` on `H`. -/
  inverseAction : ∀ z : H, (faces.collar site (-(S.widthTuple x site : ℤ)) * inverse - 1) • z = 0
  /-- Pin series evaluation of the selected collar at each common point on the support of `H`. -/
  pinned : ∀ q ∈ Module.support A H, faces.exterior.ideal ≤ q.asIdeal →
    (∀ c, (faces.page c).ideal ≤ q.asIdeal) →
    Nonempty (Characters.MatchedCoordinateRing.PinSeriesReading pin.toMatchedPinData
      (faces.collar site) q.asIdeal)

/-- Construct `SignedStringAt` directly from common-prime factor support using
`SignedFaceSymbols.locallyNilpotent_of_factors` (F l.3001–3008, X l.2238–2243). -/
def CommonPrimeFactorReading.toSignedStringAt {S : MarkedInitialSewing Y P}
    {x : S.localized.Obj} {site : S.WidthSite}
    {A : Type} [CommRing A] {H : ModuleCat.{0} A}
    {E : SweepTheory k F Y} {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)}
    (R : CommonPrimeFactorReading x site A H E B) :
    SignedStringAt x site A H E B where
  faces := R.faces
  exterior := R.faces.exterior.locallyNilpotent_of_factors H R.factorRing R.factorMod
    R.factorMap R.supports R.exteriorFactor
  pages c := (R.faces.page c).locallyNilpotent_of_factors H R.factorRing R.factorMod
    R.factorMap R.supports (R.pageFactor c)
  inverse := R.inverse
  inverseAction := R.inverseAction
  pinned := R.pinned

/-- At any supporting prime of `H`, a `CommonPrimeFactorReading` yields negative-order collar
vanishing modulo `q` via `SignedStringAt.regular` and `MatchedPin.affineRigid`
(X l.2205–2219). -/
theorem CommonPrimeFactorReading.collar_mem_of_neg {S : MarkedInitialSewing Y P}
    {x : S.localized.Obj} {site : S.WidthSite}
    {A : Type} [CommRing A] {H : ModuleCat.{0} A}
    {E : SweepTheory k F Y} {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)}
    (R : CommonPrimeFactorReading x site A H E B)
    (q : PrimeSpectrum A) (hq : q ∈ Module.support A H) (e : ℤ) (he : e < 0) :
    R.faces.collar site e ∈ q.asIdeal := by
  let Z := R.toSignedStringAt
  have hext : Z.faces.exterior.ideal ≤ q.asIdeal := fun r hr =>
    mem_of_mem_support_of_locallyNilpotent (Z.exterior r hr) hq
  have hpg : ∀ c, (Z.faces.page c).ideal ≤ q.asIdeal := fun c r hr =>
    mem_of_mem_support_of_locallyNilpotent (Z.pages c r hr) hq
  exact Z.regular q hq hext hpg e he

/-- A `CommonPrimeFactorReading` at a strictly positive width site forces `H` to have empty
support and hence be `Subsingleton` (X l.2205–2243). -/
theorem CommonPrimeFactorReading.subsingleton_of_pos {S : MarkedInitialSewing Y P}
    {x : S.localized.Obj} {site : S.WidthSite}
    {A : Type} [CommRing A] {H : ModuleCat.{0} A}
    {E : SweepTheory k F Y} {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)}
    (R : CommonPrimeFactorReading x site A H E B) (hpos : 0 < S.widthTuple x site) :
    Module.support A H = ∅ ∧ Subsingleton H := by
  have hsup : Module.support A H = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    let Z := R.toSignedStringAt
    have hext : Z.faces.exterior.ideal ≤ q.asIdeal := fun r hr =>
      mem_of_mem_support_of_locallyNilpotent (Z.exterior r hr) hq
    have hpg : ∀ c, (Z.faces.page c).ideal ≤ q.asIdeal := fun c r hr =>
      mem_of_mem_support_of_locallyNilpotent (Z.pages c r hr) hq
    have hinv : Z.faces.collar site (-(S.widthTuple x site : ℤ)) * Z.inverse - 1 ∈ q.asIdeal :=
      mem_of_mem_support_of_locallyNilpotent
        (fun z => ⟨1, by simpa only [pow_one] using Z.inverseAction z⟩) hq
    exact DGCat.DGFunctor.no_prime_of_signed_leading hpos (Z.faces.collar site) Z.inverse q
      Z.faces.exterior.ideal (fun c => (Z.faces.page c).ideal) hext hpg (Z.regular q hq) hinv
  exact ⟨hsup, (Module.support_eq_empty_iff (R := A)).mp hsup⟩

/-- Product-open valuation variant: combine `SignedFaceSymbols.locallyNilpotent_of_factors` with
`SignedFourFaces.subsingleton_of_integral_support` (`SewingWidthValuation`) when the four face
equations are realized on incident factors and every surviving product-open prime yields an
integral external series evaluation (X l.2216–2243). -/
theorem subsingleton_productOpen_of_factor_equations {S : MarkedInitialSewing Y P}
    {x : S.localized.Obj} {E : SweepTheory k F Y}
    {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)}
    {A U M N : Type} [CommRing A] [CommRing U] [Algebra A U]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module U N] [IsScalarTower A U N]
    (Z : SignedFourFaces E B x A) [IsLocalization.Away (∏ t, Z.leadingFactor t) U]
    (f : M →ₗ[A] N) [IsLocalizedModule (Submonoid.powers (∏ t, Z.leadingFactor t)) f]
    {ι : Type} (R : ι → CommRingCat.{0}) (Fac : ∀ j, ModuleCat.{0} (R j))
    (φ : ∀ j, R j →+* A)
    (supports : ∀ q ∈ Module.support A (ModuleCat.of A M), ∀ j,
      q.comap (φ j) ∈ Module.support (R j) (Fac j))
    (extEq : ∀ g ∈ Z.exterior.equations, ∃ j r,
      MvPolynomial.eval (fun u => Z.exterior.symbol u.1 u.2.1 u.2.2) g = φ j r ∧
        ∀ z : Fac j, ∃ d : ℕ, r ^ d • z = 0)
    (pageEq : ∀ c, ∀ g ∈ (Z.page c).equations, ∃ j r,
      MvPolynomial.eval (fun u => (Z.page c).symbol u.1 u.2.1 u.2.2) g = φ j r ∧
        ∀ z : Fac j, ∃ d : ℕ, r ^ d • z = 0)
    (s : S.WidthSite) (pos : 0 < S.widthTuple x s)
    (Ω : PrimeSpectrum U → Type) [∀ q, Field (Ω q)]
    (ιField : ∀ q : PrimeSpectrum U, q.asIdeal.ResidueField →+* Ω q)
    (point : ∀ q ∈ Module.support U N,
      Z.exterior.ideal ≤ (q.comap (algebraMap A U)).asIdeal →
      (∀ j, (Z.page j).ideal ≤ (q.comap (algebraMap A U)).asIdeal) →
      ∃ (O : ValuationSubring (Ω q)) (v : PowerSeries O),
        ∀ e, ιField q (algebraMap U q.asIdeal.ResidueField
          (algebraMap A U (Z.collar s e))) =
          (Characters.MatchedCoordinateRing.integralSeries O v).coeff e) :
    Subsingleton N :=
  Z.subsingleton_of_integral_support f s pos
    (Z.exterior.locallyNilpotent_of_factors (ModuleCat.of A M) R Fac φ supports extEq)
    (fun c => (Z.page c).locallyNilpotent_of_factors (ModuleCat.of A M) R Fac φ supports (pageEq c))
    Ω ιField point

/-- **Initial-sewing acyclicity from `exists_commonPrime_of_Wini` and signed pin tests**
(F l.3001–3021, X l.2023–2028, 2205–2243): if every supporting exterior prime of `S.Wini.H`
lifted to a common string prime `q` via `exists_commonPrime_of_Wini` carries a positive-width
vertex with factor-realized face equations, an inverse to the leading collar symbol mod `q`, and
a pin series evaluation at `q`, then `S.Wini` is acyclic. -/
theorem wini_acyclic_of_commonPrime_tests (S : MarkedInitialSewing Y P)
    (E : SweepTheory k F Y) (B : ∀ j, SweepTheory k (P.face j) (P.geometry j))
    {A : Type} [CommRing A] [Module A S.Wini.H]
    [∀ m, Module A (barLayer S.pos S.neg m).H]
    [∀ m (a : Fin (m + 1) → S.localized.Obj), Module A (S.stringTerm a)]
    (lift : A → S.Wini.V →ₗ[k] S.Wini.V)
    (hLength : ∀ s, PreservesLengthLinear S.pos S.neg (lift s))
    (hComm : ∀ s x, lift s (S.Wini.d x) = S.Wini.d (lift s x))
    (hTotal : ∀ s ξ, GComplex.mapTotalH (lift s) (hComm s) ξ = s • ξ)
    (hPage : ∀ s m ξ, barPageOneMap S.pos S.neg (lift s) (hLength s) (hComm s) m ξ = s • ξ)
    (inclSmul : ∀ m (a : Fin (m + 1) → S.localized.Obj) (r : A) (z : S.stringTerm a),
      (r • z).val = r • z.val)
    (V : ∀ m : ℕ, (Fin (m + 1) → S.localized.Obj) → Type)
    [∀ m a, CommRing (V m a)] [∀ m a, Algebra A (V m a)]
    [∀ m a, Module (V m a) (S.stringTerm a)] [∀ m a, IsScalarTower A (V m a) (S.stringTerm a)]
    (rings : ∀ m : ℕ, (Fin (m + 1) → S.localized.Obj) → StringFactor m → Type)
    [∀ m a i, CommRing (rings m a i)] [∀ m a i, Algebra (rings m a i) (V m a)]
    [∀ m a i, Module (rings m a i) (S.stringFactorComplex a i).H]
    [∀ m a i, Module (rings m a i) (S.stringTerm a)]
    [∀ m a i, IsScalarTower (rings m a i) (V m a) (S.stringTerm a)]
    (actions : ∀ m a i, S.SlotAction a i (rings m a i))
    (killPrime : ∀ (m : ℕ) (a : Fin (m + 1) → S.localized.Obj) (q : PrimeSpectrum (V m a)),
      q ∈ Module.support (V m a) (S.stringTerm a) →
      (∀ i, q.comap (algebraMap (rings m a i) (V m a)) ∈
        Module.support (rings m a i) (S.stringFactorComplex a i).H) →
      ∃ (v : Fin (m + 1)) (site : S.WidthSite)
        (faces : SignedFourFaces E B (a v) (V m a)) (inv : V m a),
        0 < S.widthTuple (a v) site ∧
        (∀ f ∈ faces.exterior.equations, ∃ i r,
          MvPolynomial.eval (fun u => faces.exterior.symbol u.1 u.2.1 u.2.2) f =
            algebraMap (rings m a i) (V m a) r ∧
          ∀ z : (S.stringFactorComplex a i).H, ∃ d : ℕ, r ^ d • z = 0) ∧
        (∀ c, ∀ f ∈ (faces.page c).equations, ∃ i r,
          MvPolynomial.eval (fun u => (faces.page c).symbol u.1 u.2.1 u.2.2) f =
            algebraMap (rings m a i) (V m a) r ∧
          ∀ z : (S.stringFactorComplex a i).H, ∃ d : ℕ, r ^ d • z = 0) ∧
        faces.collar site (-(S.widthTuple (a v) site : ℤ)) * inv - 1 ∈ q.asIdeal ∧
        (faces.exterior.ideal ≤ q.asIdeal → (∀ c, (faces.page c).ideal ≤ q.asIdeal) →
          Nonempty (Characters.MatchedCoordinateRing.PinSeriesReading pin.toMatchedPinData
            (faces.collar site) q.asIdeal))) :
    S.Wini.Acyclic := by
  have hsup : Module.support A S.Wini.H = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨m, a, q, hq, _, hfac⟩ := S.exists_commonPrime_of_Wini lift hLength hComm hTotal hPage
      inclSmul p hp V rings actions
    obtain ⟨v, site, faces, inv, hpos, hextEq, hpageEq, hinv, hpin⟩ := killPrime m a q hq hfac
    have hext : faces.exterior.ideal ≤ q.asIdeal := by
      apply Ideal.span_le.mpr
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨i, r, hr, hnil⟩ := hextEq f hf
      rw [hr]
      exact mem_of_mem_support_of_locallyNilpotent hnil (hfac i)
    have hpg : ∀ c, (faces.page c).ideal ≤ q.asIdeal := by
      intro c
      apply Ideal.span_le.mpr
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨i, r, hr, hnil⟩ := hpageEq c f hf
      rw [hr]
      exact mem_of_mem_support_of_locallyNilpotent hnil (hfac i)
    exact DGCat.DGFunctor.no_prime_of_signed_leading hpos (faces.collar site) inv q
      faces.exterior.ideal (fun c => (faces.page c).ideal) hext hpg
      (fun he hp' e he0 => let ⟨D⟩ := hpin he hp'; D.mem_of_neg pin.affineRigid he0) hinv
  have hsub : Subsingleton S.Wini.H := (Module.support_eq_empty_iff (R := A)).mp hsup
  exact fun ξ => hsub.elim ξ 0

attribute [local instance] LocalizedModule.moduleOfIsLocalization in
/-- **Localized initial-sewing vanishing via `exists_localized_string_of_signed_model`**
(F l.3039–3048, 3164–3176, X l.2062–2072): at any localization `B` of the exterior algebra `R`
at a submonoid `D`, if every localized string term `LocalizedModule D (S.stringTerm d)` (when
paired with the localized strict graded model) has no surviving prime in `B`, then
`LocalizedModule D S.Wini.H` is `Subsingleton`. -/
theorem localizedWini_subsingleton_of_signed_model (S : MarkedInitialSewing Y P)
    {Ecat Ccat Fcat : DGCat k} (Pbm : Bimodule Ecat Ccat) (Qbm : Bimodule Ccat Fcat)
    (a : Ecat.Obj) (b : Fcat.Obj) {R : Type} [CommRing R] [Algebra k R]
    [Module R (barTensor (Qbm.right b) (Pbm.left a)).H]
    [IsScalarTower k R (barTensor (Qbm.right b) (Pbm.left a)).H]
    [∀ n, Module R (barLayer (Qbm.right b) (Pbm.left a) n).H]
    [∀ n, IsScalarTower k R (barLayer (Qbm.right b) (Pbm.left a) n).H]
    [Module R (barTensor (Qbm.right b).cohomology (Pbm.left a).cohomology).H]
    [IsScalarTower k R (barTensor (Qbm.right b).cohomology (Pbm.left a).cohomology).H]
    [Module R S.Wini.H] [∀ n, Module R (barLayer S.pos S.neg n).H]
    [∀ n (d : Fin (n + 1) → S.localized.Obj), Module R (S.stringTerm d)]
    (s : Set R) (generate : Algebra.adjoin k s = ⊤)
    (read : ∀ r ∈ s, SignedSweepReading.IsSignedScalar Pbm Qbm a b r)
    (graded : ∀ r ∈ s, GradedCycleScalar (Qbm.right b) (Pbm.left a) r)
    (total : (barTensor (Qbm.right b) (Pbm.left a)).H →ₗ[R] S.Wini.H)
    (htotal : Function.Surjective total)
    (layer : ∀ n, (barLayer (Qbm.right b) (Pbm.left a) n).H →ₗ[R] (barLayer S.pos S.neg n).H)
    (hlayer : ∀ n, Function.Injective (layer n))
    (inclSmul : ∀ n (d : Fin (n + 1) → S.localized.Obj) (r : R) (z : S.stringTerm d),
      (r • z).val = r • z.val)
    (D : Submonoid R) {B : Type} [CommRing B] [Algebra R B] [IsLocalization D B]
    (killLoc : ∀ (q : PrimeSpectrum B) (n : ℕ) (d : Fin (n + 1) → S.localized.Obj),
      q ∈ Module.support B (LocalizedModule D (S.stringTerm d)) →
      q ∈ Module.support B
        (LocalizedModule D (barTensor (Qbm.right b).cohomology (Pbm.left a).cohomology).H) →
      False) :
    Subsingleton (LocalizedModule D S.Wini.H) := by
  apply (Module.support_eq_empty_iff (R := B)).mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨⟨n, d, hd⟩, hg⟩ := S.exists_localized_string_of_signed_model Pbm Qbm a b s generate
    read graded total htotal layer hlayer inclSmul D q hq
  exact killLoc q n d hd hg

/-- Per-stage data for eliminating an occupied positive even width tuple `n + 1` using a
`GeometricWidthQuotient`, disjoint-vertex symbol category, and `CommonPrimeFactorReading` on every
surviving fixed-string summand (F l.3001–3041, X l.2223–2245). -/
structure PositiveWidthStepData (S : MarkedInitialSewing Y P)
    (E : SweepTheory k F Y) (B : ∀ j, SweepTheory k (P.face j) (P.geometry j))
    (n : ℕ) (a : S.localized.Obj) where
  /-- Selected positive even width site on the occupied tuple `a`. -/
  site : S.WidthSite
  /-- Strict positivity of the width at `site`. -/
  sitePos : 0 < S.widthTuple a site
  /-- Enhanced width quotient separating stage `n` from stage `n + 1`. -/
  quotient : S.GeometricWidthQuotient n
  /-- Disjoint-vertex symbol category of the relative bar on quotient generators. -/
  symbols : DGCat k
  /-- Symbol functor into the cohomology category of the quotient. -/
  realization : DGFunctor symbols quotient.target.cohomologyCategory
  /-- Disjointness of vertices in the symbol category. -/
  disjoint : RelativeString.DisjointVertices symbols
  /-- Surjectivity of the realization functor on objects. -/
  coversObjects : Function.Surjective realization.obj
  /-- Commutative string ring attached to each fixed object string. -/
  ring : ∀ i : ℕ, (Fin (i + 1) → symbols.Obj) → CommRingCat.{0}
  /-- Action of `ring i s` on the fixed-string cohomology subgroup. -/
  stringMod : ∀ i s, Module (ring i s) (fixedStringClasses quotient realization disjoint s)
  /-- Common-prime factor realization at every nontrivial fixed-string summand and new vertex lift.
  -/
  reading : ∀ i s, Nontrivial (fixedStringClasses quotient realization disjoint s) →
    ∀ x : (S.tupleStage (n + 1)).Obj, S.widthIndex x.val = n + 1 →
      realization.obj (s (Fin.last i)) = quotient.projection.obj x →
      letI := stringMod i s
      CommonPrimeFactorReading (S := S) x.val site (ring i s)
        (ModuleCat.of (ring i s) (fixedStringClasses quotient realization disjoint s)) E B

attribute [instance] PositiveWidthStepData.stringMod

/-- Build `SignedWidthStrings` on the `GeometricWidthQuotient` of a `PositiveWidthStepData` via
`SignedWidthStrings.ofVertexActions` and `CommonPrimeFactorReading.toSignedStringAt`
(F l.3001–3041, X l.2223–2244). -/
def PositiveWidthStepData.toSignedWidthStrings {S : MarkedInitialSewing Y P}
    {E : SweepTheory k F Y} {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)}
    {n : ℕ} {a : S.localized.Obj} (D : PositiveWidthStepData S E B n a) :
    SignedWidthStrings D.quotient D.site E B :=
  SignedWidthStrings.ofVertexActions D.quotient D.realization D.disjoint D.coversObjects D.ring
    (fun i s hs x hwx hlift => ⟨(D.reading i s hs x hwx hlift).toSignedStringAt⟩)

/-- The quotient bar complex at an occupied positive width tuple is acyclic. -/
theorem PositiveWidthStepData.quotient_acyclic {S : MarkedInitialSewing Y P}
    {E : SweepTheory k F Y} {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)}
    {n : ℕ} {a : S.localized.Obj} (ha : S.widthIndex a = n + 1)
    (D : PositiveWidthStepData S E B n a) :
    (barTensor D.quotient.pos D.quotient.neg).Acyclic :=
  D.toSignedWidthStrings.acyclic fun _ hx =>
    (congrFun (S.widthTuple_eq_of_widthIndex_eq (hx.trans ha.symm)) D.site).symm ▸ D.sitePos

/-- The width-step inclusion `≤ n ↪ ≤ n + 1` is a quasi-isomorphism at an occupied tuple. -/
theorem PositiveWidthStepData.step_quasiIso {S : MarkedInitialSewing Y P}
    {E : SweepTheory k F Y} {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)}
    {n : ℕ} {a : S.localized.Obj} (ha : S.widthIndex a = n + 1)
    (D : PositiveWidthStepData S E B n a) :
    (fullBarMap S.pos S.neg (P := fun b => S.widthIndex b ≤ n)
      (Q := fun b => S.widthIndex b ≤ n + 1) (fun _ h => h.trans (Nat.le_succ n))).QuasiIso :=
  D.quotient.step_quasiIso (D.quotient_acyclic ha)

/-- **Common-prime `HasSignedWidthTests` builder (`PositiveWidthTestPackage`)**
(Paper X §5, Theorem 5.A; F l.3001–3048, X l.2034–2035, 2205–2245):
bundles the Heegaard page sweep theories `pages` together with a `PositiveWidthStepData` at every
occupied successor width tuple. -/
structure PositiveWidthTestPackage (S : MarkedInitialSewing Y P) (E : SweepTheory k F Y) where
  /-- Sweep theories on the three marked Heegaard pages. -/
  pages : ∀ j, SweepTheory k (P.face j) (P.geometry j)
  /-- Common-prime positive-width elimination step at every occupied successor tuple. -/
  step : ∀ (n : ℕ) (a : S.localized.Obj), S.widthIndex a = n + 1 →
    PositiveWidthStepData S E pages n a

/-- Construct `S.HasSignedWidthTests E` directly from a `PositiveWidthTestPackage`. -/
theorem PositiveWidthTestPackage.toHasSignedWidthTests {S : MarkedInitialSewing Y P}
    {E : SweepTheory k F Y} (pkg : PositiveWidthTestPackage S E) :
    S.HasSignedWidthTests E :=
  ⟨pkg.pages, fun n a ha =>
    let D := pkg.step n a ha
    ⟨D.site, D.sitePos, fun _ => ⟨D.quotient, ⟨D.toSignedWidthStrings⟩⟩⟩⟩

/-- **Theorem 5.A discharge from `PositiveWidthTestPackage`**: the inclusion of the width-zero
sewing `S.zeroIncl : S.Wzero → S.Wini` is a quasi-isomorphism (X l.2034–2035, 2244–2245). -/
theorem PositiveWidthTestPackage.zeroIncl_quasiIso {S : MarkedInitialSewing Y P}
    {E : SweepTheory k F Y} (pkg : PositiveWidthTestPackage S E) :
    S.zeroIncl.QuasiIso :=
  zeroIncl_quasiIso_of_signedWidthTests pkg.toHasSignedWidthTests

/-- Independent discharge of `VacuumSewing.thm_5A` (`S.initialSewing.zeroIncl.QuasiIso`) from a
`PositiveWidthTestPackage` on `S.initialSewing`. -/
theorem vacuumSewing_thm_5A_of_package {G : DerivedGluingTheory k}
    (S : VacuumSewing G K pin)
    (pkg : PositiveWidthTestPackage S.initialSewing S.sweeps) :
    S.initialSewing.zeroIncl.QuasiIso :=
  pkg.zeroIncl_quasiIso

end PositiveWidthAssembly

/-! ## Section 2: Lemma 6.6 middle-localization assembly (`MiddleLocalizationPackage`) -/

section MiddleLocalizationAssembly

variable {k : Type} [Field k]

/-- Ring-homomorphism identification for polynomial variables: any ring hom out of
`MvPolynomial I B` agrees with `MvPolynomial.eval₂Hom` on its restriction to constants and
variables. -/
private theorem ringHom_eq_eval₂Hom {B T I : Type*} [CommRing B] [CommRing T]
    (φ : MvPolynomial I B →+* T) :
    φ = MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C) (fun i => φ (MvPolynomial.X i)) :=
  MvPolynomial.ringHom_ext (fun b => by simp) (fun i => by simp)

/-- **Exterior-representative renamed middle-localization quasi-isomorphism**
(Paper X Lemma 6.6, l.3431–3524; F l.3001–3009, 3027–3034):
combines `middleLocalization_quasiIso_of_strings` with `rename_middle_test` so that polynomial
denominator transport across the middle diagonal needs only generator-level exterior-representative
identifications modulo each supporting string prime. -/
theorem middleLocalization_quasiIso_of_rename {A Aa D : DGCat k} (j : DGFunctor A Aa)
    (M : D.RightModule) (P : Bimodule A D) (L : A.LeftModule)
    {R B Kpin : Type*} [CommRing R] [CommRing B] [Algebra k B] [CommRing Kpin] [IsDomain Kpin]
    {Iv Jv : Type*}
    [Module R (barTensor M (P.tensorLeft (j.relativeCofiber.tensorLeft L))).H]
    (sym : EvenSymbolData k (MvPolynomial Iv B) A)
    (groundPin : B →+* Kpin) (pinMiddle : Iv → Kpin) (pinOutside : Jv → Kpin)
    {Idx : Type*} (T N : Idx → Type*)
    [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, Module (T i) (N i)] [∀ i, IsScalarTower R (T i) (N i)]
    (x y : Idx → A.Obj)
    (middle : ∀ i, MvPolynomial Iv B ⊗[k] MvPolynomial Iv B →+* T i)
    (outside : ∀ i, MvPolynomial Jv B →+* T i)
    (representative : Idx → Iv → Jv)
    (groundCompat : ∀ i (b : B),
      middle i (sourceSlotMap k (MvPolynomial Iv B) (MvPolynomial.C b)) =
        outside i (MvPolynomial.C b))
    (atPin : ∀ i v, pinMiddle v = pinOutside (representative i v))
    (units : ∀ i g, g ∈ pinSubmonoid (MvPolynomial.eval₂Hom groundPin pinOutside) →
      IsUnit (outside i g))
    (invertible : ∀ i, letI := dgModuleMa sym j (x i) (y i)
      ∀ w : targetSubmonoid k (pinSubmonoid (MvPolynomial.eval₂Hom groundPin pinMiddle)),
        Function.Bijective (fun z : (Aa.Hom (j.obj (x i)) (j.obj (y i))).H =>
          (w : MvPolynomial Iv B ⊗[k] MvPolynomial Iv B) • z))
    (fractions : ∀ i,
      letI := dgModuleM0 sym (x i) (y i)
      letI := dgModuleMa sym j (x i) (y i)
      Function.Bijective (universalFractionMap
        (targetSubmonoid k (pinSubmonoid (MvPolynomial.eval₂Hom groundPin pinMiddle)))
        (dgMapPhi sym j (x i) (y i)) (invertible i)))
    (endDifference : ∀ i, letI := dgModuleM0 sym (x i) (y i)
      ∀ s : MvPolynomial Iv B, ∀ z : (A.Hom (x i) (y i)).H,
        ∃ n : ℕ, (targetSlotMap k (MvPolynomial Iv B) s -
          sourceSlotMap k (MvPolynomial Iv B) s) ^ n • z = 0)
    (detect : ∀ p ∈ Module.support R
      (barTensor M (P.tensorLeft (j.relativeCofiber.tensorLeft L))).H,
      ∃ i, p ∈ Module.support R (N i))
    (factor : ∀ i (q : PrimeSpectrum (T i)), q ∈ Module.support (T i) (N i) →
      letI := dgModuleCone sym j (x i) (y i)
      q.comap (middle i) ∈ Module.support (MvPolynomial Iv B ⊗[k] MvPolynomial Iv B)
        (GComplex.cone (j.map (x i) (y i))).H)
    (atPrime : ∀ i (q : PrimeSpectrum (T i)), q ∈ Module.support (T i) (N i) →
      ∀ v : Iv,
        middle i (sourceSlotMap k (MvPolynomial Iv B) (MvPolynomial.X v)) -
          outside i (MvPolynomial.X (representative i v)) ∈ q.asIdeal) :
    (middleLocalizationMap j M P L).QuasiIso := by
  refine middleLocalization_quasiIso_of_strings j M P L sym
    (pinSubmonoid (MvPolynomial.eval₂Hom groundPin pinMiddle))
    (pinSubmonoid (MvPolynomial.eval₂Hom groundPin pinOutside))
    T N x y middle outside units invertible fractions endDifference detect factor ?_
  intro i q hq f hf
  let midSrc : MvPolynomial Iv B →+* T i :=
    (middle i).comp (sourceSlotMap k (MvPolynomial Iv B)).toRingHom
  let gStr : B →+* T i := (outside i).comp MvPolynomial.C
  have hgEq : midSrc.comp MvPolynomial.C = gStr :=
    RingHom.ext fun b => groundCompat i b
  have hmidEval : midSrc = MvPolynomial.eval₂Hom gStr (fun v => midSrc (MvPolynomial.X v)) := by
    rw [← hgEq]
    exact ringHom_eq_eval₂Hom midSrc
  have houtEval : outside i =
      MvPolynomial.eval₂Hom gStr (fun w => outside i (MvPolynomial.X w)) :=
    ringHom_eq_eval₂Hom (outside i)
  obtain ⟨hmem, hdiff⟩ := rename_middle_test (representative i) groundPin gStr pinMiddle pinOutside
    (fun v => midSrc (MvPolynomial.X v)) (fun w => outside i (MvPolynomial.X w)) q
    (atPin i) (atPrime i q hq) f hf
  refine ⟨MvPolynomial.rename (representative i) f, hmem, ?_⟩
  have h1 : middle i (sourceSlotMap k (MvPolynomial Iv B) f) =
      MvPolynomial.eval₂Hom gStr (fun v => midSrc (MvPolynomial.X v)) f :=
    DFunLike.congr_fun hmidEval f
  have h2 : outside i (MvPolynomial.rename (representative i) f) =
      MvPolynomial.eval₂Hom gStr (fun w => outside i (MvPolynomial.X w))
        (MvPolynomial.rename (representative i) f) :=
    DFunLike.congr_fun houtEval (MvPolynomial.rename (representative i) f)
  rwa [h1, h2]

/-- Conditional Lemma 6.6 middle-localization package (`MiddleLocalizationPackage`)
(Paper X l.3431–3530): bundles the middle localization functor `j : A → Aa`, the paired modules
`(M, P, L)`, polynomial pin tests, exterior-representative renaming, and diagonal-cofiber string
detection. -/
structure MiddleLocalizationPackage {A Aa D : DGCat k} (j : DGFunctor A Aa)
    (M : D.RightModule) (P : Bimodule A D) (L : A.LeftModule) where
  /-- Exterior scalar ring detecting the support of the paired relative cofiber. -/
  extRing : Type
  /-- Commutative ring structure on `extRing`. -/
  extRingComm : CommRing extRing
  /-- Action of `extRing` on the cohomology of the paired relative cofiber. -/
  cofiberMod : Module extRing (barTensor M (P.tensorLeft (j.relativeCofiber.tensorLeft L))).H
  /-- Ground coefficient ring of the polynomial symbol algebras. -/
  baseRing : Type
  /-- Commutative ring structure on `baseRing`. -/
  baseRingComm : CommRing baseRing
  /-- `k`-algebra structure on `baseRing`. -/
  baseRingAlg : Algebra k baseRing
  /-- Domain-valued pin target ring. -/
  pinDomain : Type
  /-- Commutative ring structure on `pinDomain`. -/
  pinDomainComm : CommRing pinDomain
  /-- Integral domain structure on `pinDomain`. -/
  pinDomainIsDomain : IsDomain pinDomain
  /-- Index type of middle symbol variables. -/
  midVar : Type
  /-- Index type of exterior symbol variables. -/
  outVar : Type
  /-- Even symbol data on `A` valued in `MvPolynomial midVar baseRing`. -/
  sym : EvenSymbolData k (MvPolynomial midVar baseRing) A
  /-- Ground ring homomorphism into the pin domain. -/
  groundPin : baseRing →+* pinDomain
  /-- Pin values on the middle variables. -/
  pinMiddle : midVar → pinDomain
  /-- Pin values on the exterior variables. -/
  pinOutside : outVar → pinDomain
  /-- Index type of detecting string summands. -/
  stringIdx : Type
  /-- Commutative string ring at each string index. -/
  stringRing : stringIdx → Type
  /-- Commutative ring structure on each `stringRing i`. -/
  stringRingComm : ∀ i, CommRing (stringRing i)
  /-- Algebra structure from `extRing` to each `stringRing i`. -/
  stringRingAlg : ∀ i, Algebra extRing (stringRing i)
  /-- Detecting string cohomology module at each string index. -/
  stringMod : stringIdx → Type
  /-- Additive group structure on each `stringMod i`. -/
  stringModGroup : ∀ i, AddCommGroup (stringMod i)
  /-- `extRing`-module structure on each `stringMod i`. -/
  stringModExt : ∀ i, Module extRing (stringMod i)
  /-- `stringRing i`-module structure on each `stringMod i`. -/
  stringModRing : ∀ i, Module (stringRing i) (stringMod i)
  /-- Scalar tower `extRing → stringRing i → stringMod i`. -/
  stringTower : ∀ i, IsScalarTower extRing (stringRing i) (stringMod i)
  /-- Source middle object of each detecting string. -/
  srcObj : stringIdx → A.Obj
  /-- Target middle object of each detecting string. -/
  tgtObj : stringIdx → A.Obj
  /-- Bimodule symbol map from the middle tensor square into `stringRing i`. -/
  middleMap : ∀ i, MvPolynomial midVar baseRing ⊗[k] MvPolynomial midVar baseRing →+* stringRing i
  /-- Exterior symbol map into `stringRing i`. -/
  outsideMap : ∀ i, MvPolynomial outVar baseRing →+* stringRing i
  /-- Exterior representative assigned to each middle variable on string `i`. -/
  representative : stringIdx → midVar → outVar
  /-- Ground constants agree between the source middle map and the exterior map. -/
  groundCompat : ∀ i (b : baseRing),
    middleMap i (sourceSlotMap k (MvPolynomial midVar baseRing) (MvPolynomial.C b)) =
      outsideMap i (MvPolynomial.C b)
  /-- Exterior representatives preserve pin evaluations. -/
  atPin : ∀ i v, pinMiddle v = pinOutside (representative i v)
  /-- Exterior pin denominators act by units in every string ring. -/
  units : ∀ i g, g ∈ pinSubmonoid (MvPolynomial.eval₂Hom groundPin pinOutside) →
    IsUnit (outsideMap i g)
  /-- Target middle denominators act bijectively on localized Hom cohomology. -/
  invertible : ∀ i, letI := dgModuleMa sym j (srcObj i) (tgtObj i)
    ∀ w : targetSubmonoid k (pinSubmonoid (MvPolynomial.eval₂Hom groundPin pinMiddle)),
      Function.Bijective (fun z : (Aa.Hom (j.obj (srcObj i)) (j.obj (tgtObj i))).H =>
        (w : MvPolynomial midVar baseRing ⊗[k] MvPolynomial midVar baseRing) • z)
  /-- Universal fraction isomorphism on every middle Hom factor (Lemma F:5.3). -/
  fractions : ∀ i,
    letI := dgModuleM0 sym (srcObj i) (tgtObj i)
    letI := dgModuleMa sym j (srcObj i) (tgtObj i)
    Function.Bijective (universalFractionMap
      (targetSubmonoid k (pinSubmonoid (MvPolynomial.eval₂Hom groundPin pinMiddle)))
      (dgMapPhi sym j (srcObj i) (tgtObj i)) (invertible i))
  /-- Target-minus-source differences act locally nilpotently on middle Hom cohomology. -/
  endDifference : ∀ i, letI := dgModuleM0 sym (srcObj i) (tgtObj i)
    ∀ s : MvPolynomial midVar baseRing, ∀ z : (A.Hom (srcObj i) (tgtObj i)).H,
      ∃ n : ℕ, (targetSlotMap k (MvPolynomial midVar baseRing) s -
        sourceSlotMap k (MvPolynomial midVar baseRing) s) ^ n • z = 0
  /-- Every exterior prime supporting the paired relative cofiber survives on some string. -/
  detect : ∀ p ∈ Module.support extRing
    (barTensor M (P.tensorLeft (j.relativeCofiber.tensorLeft L))).H,
    ∃ i, p ∈ Module.support extRing (stringMod i)
  /-- Supporting string primes contract to the support of the inserted Hom cone. -/
  factor : ∀ i (q : PrimeSpectrum (stringRing i)), q ∈ Module.support (stringRing i) (stringMod i) →
    letI := dgModuleCone sym j (srcObj i) (tgtObj i)
    q.comap (middleMap i) ∈ Module.support
      (MvPolynomial midVar baseRing ⊗[k] MvPolynomial midVar baseRing)
      (GComplex.cone (j.map (srcObj i) (tgtObj i))).H
  /-- Each middle variable agrees with its exterior representative modulo every supporting string
  prime. -/
  atPrime : ∀ i (q : PrimeSpectrum (stringRing i)),
    q ∈ Module.support (stringRing i) (stringMod i) →
    ∀ v : midVar,
      middleMap i (sourceSlotMap k (MvPolynomial midVar baseRing) (MvPolynomial.X v)) -
        outsideMap i (MvPolynomial.X (representative i v)) ∈ q.asIdeal

attribute [instance] MiddleLocalizationPackage.extRingComm
  MiddleLocalizationPackage.cofiberMod MiddleLocalizationPackage.baseRingComm
  MiddleLocalizationPackage.baseRingAlg MiddleLocalizationPackage.pinDomainComm
  MiddleLocalizationPackage.pinDomainIsDomain MiddleLocalizationPackage.stringRingComm
  MiddleLocalizationPackage.stringRingAlg MiddleLocalizationPackage.stringModGroup
  MiddleLocalizationPackage.stringModExt MiddleLocalizationPackage.stringModRing
  MiddleLocalizationPackage.stringTower

/-- Any `MiddleLocalizationPackage` discharges `(middleLocalizationMap j M P L).QuasiIso`. -/
theorem MiddleLocalizationPackage.quasiIso {A Aa D : DGCat k} {j : DGFunctor A Aa}
    {M : D.RightModule} {P : Bimodule A D} {L : A.LeftModule}
    (pkg : MiddleLocalizationPackage j M P L) :
    (middleLocalizationMap j M P L).QuasiIso :=
  middleLocalization_quasiIso_of_rename j M P L pkg.sym pkg.groundPin pkg.pinMiddle pkg.pinOutside
    pkg.stringRing pkg.stringMod pkg.srcObj pkg.tgtObj pkg.middleMap pkg.outsideMap
    pkg.representative pkg.groundCompat pkg.atPin pkg.units pkg.invertible pkg.fractions
    pkg.endDifference pkg.detect pkg.factor pkg.atPrime

/-- Equivalently, the paired relative diagonal cofiber of a `MiddleLocalizationPackage` is
acyclic (X l.3468–3472). -/
theorem MiddleLocalizationPackage.cofiber_acyclic {A Aa D : DGCat k} {j : DGFunctor A Aa}
    {M : D.RightModule} {P : Bimodule A D} {L : A.LeftModule}
    (pkg : MiddleLocalizationPackage j M P L) :
    (barTensor M (P.tensorLeft (j.relativeCofiber.tensorLeft L))).Acyclic :=
  (middleLocalization_quasiIso_iff j M P L).mp pkg.quasiIso

/-- `DGFunctor.pairedRightMap` preserves componentwise quasi-isomorphisms of right modules over a
field (X l.3447–3472). -/
theorem pairedRightMap_quasiIso {C D : DGCat k} (i : DGFunctor C D)
    {M M' : C.RightModule} (δ : M.Hom M') (T : C.LeftModule)
    (hδ : ∀ c, (δ.app c).QuasiIso) :
    (i.pairedRightMap δ T).QuasiIso :=
  barMapRight_quasiIso (((Bimodule.diagonal D).restrictTarget i).tensorRightMap δ)
    (i.induceLeft T) fun d =>
      barMapRight_quasiIso δ (((Bimodule.diagonal D).restrictTarget i).left d) hδ

/-- Transport `QuasiIso` across a cohomology-commuting square with quasi-isomorphic verticals. -/
theorem quasiIso_of_cohomology_square {X₁ Y₁ X₂ Y₂ : GComplex k}
    {f : GComplex.Hom X₁ Y₁} {g : GComplex.Hom X₂ Y₂}
    (α : GComplex.Hom X₁ X₂) (β : GComplex.Hom Y₁ Y₂)
    (hα : α.QuasiIso) (hβ : β.QuasiIso) (hf : f.QuasiIso)
    (hsq : β.mapH ∘ₗ f.mapH = g.mapH ∘ₗ α.mapH) :
    g.QuasiIso := by
  refine ⟨fun x₁ x₂ hx => ?_, fun y => ?_⟩
  · obtain ⟨u₁, rfl⟩ := hα.2 x₁
    obtain ⟨u₂, rfl⟩ := hα.2 x₂
    have h1 : β.mapH (f.mapH u₁) = β.mapH (f.mapH u₂) :=
      (LinearMap.congr_fun hsq u₁).trans (hx.trans (LinearMap.congr_fun hsq u₂).symm)
    exact congrArg α.mapH (hf.1 (hβ.1 h1))
  · obtain ⟨v, hv⟩ := hβ.2 y
    obtain ⟨u, rfl⟩ := hf.2 v
    exact ⟨α.mapH u, (LinearMap.congr_fun hsq u).symm.trans hv⟩

/-- **Paired exterior middle-localization package (`PairedMiddleLocalizationPackage`)**:
applies `DGFunctor.pairedRightMap i δ T` directly to a family of `MiddleLocalizationPackage`
witnesses at every exterior object `c : C.Obj` (X l.3447–3530). -/
structure PairedMiddleLocalizationPackage {C D : DGCat k} (i : DGFunctor C D)
    {M M' : C.RightModule} (δ : M.Hom M') (T : C.LeftModule) where
  /-- Source middle dg category at each exterior object `c`. -/
  midCat : C.Obj → DGCat k
  /-- Localized middle dg category at each exterior object `c`. -/
  locMidCat : C.Obj → DGCat k
  /-- Outer dg category of the paired middle bar at each exterior object `c`. -/
  outerCat : C.Obj → DGCat k
  /-- Middle localization functor at `c`. -/
  locFun : ∀ c, DGFunctor (midCat c) (locMidCat c)
  /-- Right module in `middleLocalizationMap` at `c`. -/
  midRight : ∀ c, (outerCat c).RightModule
  /-- Compression bimodule in `middleLocalizationMap` at `c`. -/
  midBimod : ∀ c, Bimodule (midCat c) (outerCat c)
  /-- Left module in `middleLocalizationMap` at `c`. -/
  midLeft : ∀ c, (midCat c).LeftModule
  /-- Renamed string-detection package discharging `middleLocalizationMap` at `c`. -/
  pkg : ∀ c, MiddleLocalizationPackage (locFun c) (midRight c) (midBimod c) (midLeft c)
  /-- Source comparison from the middle-localization domain into `M.obj c`. -/
  compDom : ∀ c, GComplex.Hom
    (barTensor (midRight c)
      ((midBimod c).tensorLeft ((Bimodule.diagonal (midCat c)).tensorLeft (midLeft c))))
    (M.obj c)
  /-- Target comparison from the middle-localization codomain into `M'.obj c`. -/
  compCod : ∀ c, GComplex.Hom
    (barTensor (midRight c)
      ((midBimod c).tensorLeft
        (((Bimodule.ofFunctor (locFun c)).restrictTarget (locFun c)).tensorLeft (midLeft c))))
    (M'.obj c)
  /-- `compDom c` is a quasi-isomorphism. -/
  compDomQi : ∀ c, (compDom c).QuasiIso
  /-- `compCod c` is a quasi-isomorphism. -/
  compCodQi : ∀ c, (compCod c).QuasiIso
  /-- Cohomology commutativity identifying `δ.app c` with `middleLocalizationMap`. -/
  compSq : ∀ c, (compCod c).mapH ∘ₗ
      (middleLocalizationMap (locFun c) (midRight c) (midBimod c) (midLeft c)).mapH =
    (δ.app c).mapH ∘ₗ (compDom c).mapH

/-- Every `PairedMiddleLocalizationPackage` discharges `(i.pairedRightMap δ T).QuasiIso`
(Paper X Lemma 6.6, l.3447–3530). -/
theorem PairedMiddleLocalizationPackage.paired_quasiIso {C D : DGCat k} {i : DGFunctor C D}
    {M M' : C.RightModule} {δ : M.Hom M'} {T : C.LeftModule}
    (P : PairedMiddleLocalizationPackage i δ T) :
    (i.pairedRightMap δ T).QuasiIso :=
  pairedRightMap_quasiIso i δ T fun c =>
    quasiIso_of_cohomology_square (P.compDom c) (P.compCod c)
      (P.compDomQi c) (P.compCodQi c) (P.pkg c).quasiIso (P.compSq c)

/-- **Lemma 6.6 discharge witness (`MiddleLocalizationDischarge`)** for an arbitrary map
`locMid : GComplex.Hom Wmid WvertA`: compares `locMid` via quasi-isomorphisms with an induced
exterior `DGFunctor.pairedRightMap` whose components are discharged by
`MiddleLocalizationPackage` (X l.3447–3530). -/
structure MiddleLocalizationDischarge (Wmid WvertA : GComplex k)
    (locMid : GComplex.Hom Wmid WvertA) where
  /-- Source exterior category before induction to `D`. -/
  extCat : DGCat k
  /-- Target exterior category `D`. -/
  targetCat : DGCat k
  /-- Exterior induction functor `i : extCat → targetCat`. -/
  induceFun : DGFunctor extCat targetCat
  /-- Full-middle right coefficient over `extCat`. -/
  rightMid : extCat.RightModule
  /-- Localized-middle right coefficient over `extCat`. -/
  rightLoc : extCat.RightModule
  /-- Right-module map induced by the middle diagonal. -/
  diagMap : rightMid.Hom rightLoc
  /-- Left test module over `extCat` (exterior representable times remaining cap). -/
  leftTest : extCat.LeftModule
  /-- Componentwise renamed-string packages discharging `diagMap`. -/
  pairedPkg : PairedMiddleLocalizationPackage induceFun diagMap leftTest
  /-- Comparison from `barTensor (induceFun.induceRight rightMid) (induceFun.induceLeft leftTest)`
  into `Wmid`. -/
  toMid : GComplex.Hom
    (barTensor (induceFun.induceRight rightMid) (induceFun.induceLeft leftTest)) Wmid
  /-- Comparison from `barTensor (induceFun.induceRight rightLoc) (induceFun.induceLeft leftTest)`
  into `WvertA`. -/
  toVertA : GComplex.Hom
    (barTensor (induceFun.induceRight rightLoc) (induceFun.induceLeft leftTest)) WvertA
  /-- `toMid` is a quasi-isomorphism. -/
  toMidQi : toMid.QuasiIso
  /-- `toVertA` is a quasi-isomorphism. -/
  toVertAQi : toVertA.QuasiIso
  /-- Cohomology square identifying `locMid` with `induceFun.pairedRightMap diagMap leftTest`. -/
  square : toVertA.mapH ∘ₗ (induceFun.pairedRightMap diagMap leftTest).mapH =
    locMid.mapH ∘ₗ toMid.mapH

/-- **Lemma 6.6 discharge**: any `MiddleLocalizationDischarge Wmid WvertA locMid` proves
`locMid.QuasiIso` (X l.3464–3530). -/
theorem MiddleLocalizationDischarge.locMid_quasiIso {Wmid WvertA : GComplex k}
    {locMid : GComplex.Hom Wmid WvertA}
    (D : MiddleLocalizationDischarge Wmid WvertA locMid) :
    locMid.QuasiIso :=
  quasiIso_of_cohomology_square D.toMid D.toVertA D.toMidQi D.toVertAQi
    D.pairedPkg.paired_quasiIso D.square

/-- Direct constructor of `MiddleLocalizationDischarge` when `locMid` is already directly
compared to a single `middleLocalizationMap j M P L` over `D` (taking `extCat = D` and
`induceFun = DGFunctor.id D` via `MiddleLocalizationPackage`). -/
theorem locMid_quasiIso_of_direct_package {Wmid WvertA : GComplex k}
    {locMid : GComplex.Hom Wmid WvertA} {A Aa D : DGCat k} {j : DGFunctor A Aa}
    {M : D.RightModule} {P : Bimodule A D} {L : A.LeftModule}
    (pkg : MiddleLocalizationPackage j M P L)
    (α : GComplex.Hom
      (barTensor M (P.tensorLeft ((Bimodule.diagonal A).tensorLeft L))) Wmid)
    (β : GComplex.Hom
      (barTensor M (P.tensorLeft (((Bimodule.ofFunctor j).restrictTarget j).tensorLeft L))) WvertA)
    (hα : α.QuasiIso) (hβ : β.QuasiIso)
    (hsq : β.mapH ∘ₗ (middleLocalizationMap j M P L).mapH = locMid.mapH ∘ₗ α.mapH) :
    locMid.QuasiIso :=
  quasiIso_of_cohomology_square α β hα hβ pkg.quasiIso hsq

/-- Independent discharge of `VacuumSewing.lemma_6_6` (`S.locMid.QuasiIso`) from a
`MiddleLocalizationDischarge`. -/
theorem vacuumSewing_lemma_6_6_of_discharge [CharZero k] {G : DerivedGluingTheory k}
    {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
    (S : VacuumSewing G K pin)
    (D : MiddleLocalizationDischarge S.Wmid S.WvertA S.locMid) :
    S.locMid.QuasiIso :=
  D.locMid_quasiIso

end MiddleLocalizationAssembly

/-! ## Section 3: Retained exterior crossing-word & cuff-fraction naturality -/

section CrossingWordAndCuffFractions

variable {k : Type} [Field k]

/-- Changing the left coefficient via `barMap` leaves the right cap vector and the retained
exterior bar letter fixed while applying `φ.app a` to the left coefficient (X l.3464–3472). -/
theorem barMap_crossingWord {C : DGCat k} (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V) (x : (L.obj a).V) :
    (barMap M φ).f (crossingWord M L m f x) =
      crossingWord M L' m f ((φ.app a).f x) :=
  (barMapV_incl false M (fun c => (φ.app c).f) 1 _).trans
    (congrArg (barLayerIncl M L' 1)
      ((mapLayerW_gen false M (mapT false (fun c => (φ.app c).f) 1) b _ _).trans
        (congrArg₂ (fun u v => layerGen M (barStep C L'.obj) b u v)
          rfl
          (mapStep_gen false (fun c => (φ.app c).f) b a f x))))

/-- The paired middle localization map `middleLocalizationMap j M P L` preserves the signed
length-one crossing word, leaving the exterior letter `f` and right coefficient `m` fixed
(X l.3464–3472). -/
theorem middleLocalizationMap_crossingWord {A Aa D : DGCat k} (j : DGFunctor A Aa)
    (M : D.RightModule) (P : Bimodule A D) (L : A.LeftModule)
    {a b : D.Obj} (m : (M.obj b).V) (f : (D.Hom a b).V)
    (x : ((P.tensorLeft ((Bimodule.diagonal A).tensorLeft L)).obj a).V) :
    (middleLocalizationMap j M P L).f
        (crossingWord M (P.tensorLeft ((Bimodule.diagonal A).tensorLeft L)) m f x) =
      crossingWord M (P.tensorLeft (((Bimodule.ofFunctor j).restrictTarget j).tensorLeft L)) m f
        (((P.mapTensorLeft (j.relativeDiagonalMap.tensorLeft L)).app a).f x) :=
  barMap_crossingWord M (P.mapTensorLeft (j.relativeDiagonalMap.tensorLeft L)) m f x

/-- `DGFunctor.pairedRightMap` leaves the signed exterior letter and induced left test coefficient
fixed while transporting the induced right handle coefficient along `δ` (X l.3447–3472). -/
theorem pairedRightMap_crossingWord {C D : DGCat k} (i : DGFunctor C D)
    {M M' : C.RightModule} (δ : M.Hom M') (T : C.LeftModule)
    {a b : D.Obj} (m : ((i.induceRight M).obj b).V) (f : (D.Hom a b).V)
    (x : ((i.induceLeft T).obj a).V) :
    (i.pairedRightMap δ T).f (crossingWord (i.induceRight M) (i.induceLeft T) m f x) =
      crossingWord (i.induceRight M') (i.induceLeft T)
        ((barMapRight δ (((Bimodule.diagonal D).restrictTarget i).left b)).f m) f x :=
  barMapRight_crossingWord (((Bimodule.diagonal D).restrictTarget i).tensorRightMap δ)
    (i.induceLeft T) m f x

/-- Pushing forward a length-zero pairing along `F.pushBarTensor φ ψ` sends `barPair` to `barPair`
on the transported cap vectors. -/
theorem pushBarTensor_barPair {C D : DGCat k} (F : DGFunctor C D)
    {M : C.RightModule} {M' : D.RightModule} (φ : M.Hom (F.restrictRight M'))
    {L : C.LeftModule} {L' : D.LeftModule} (ψ : L.Hom (F.restrictLeft L'))
    (c : C.Obj) (m : (M.obj c).V) (x : (L.obj c).V) :
    (F.pushBarTensor φ ψ).f ((barPair M L c).f (m ⊗ₜ[k] x)) =
      (barPair M' L' (F.obj c)).f (((φ.app c).f m) ⊗ₜ[k] ((ψ.app c).f x)) :=
  (F.pushBarTensor_incl φ ψ 0 _).trans
    (congrArg (barLayerIncl M' L' 0) (F.pushBarLayer_gen φ ψ 0 c m x))

/-- `barMapRight` sends a length-zero pairing `barPair` to `barPair` on the mapped right vector. -/
theorem barMapRight_barPair {C : DGCat k} {M M' : C.RightModule} (φ : M.Hom M')
    (L : C.LeftModule) (c : C.Obj) (m : (M.obj c).V) (x : (L.obj c).V) :
    (barMapRight φ L).f ((barPair M L c).f (m ⊗ₜ[k] x)) =
      (barPair M' L c).f (((φ.app c).f m) ⊗ₜ[k] x) :=
  (barMapRV_incl φ L 0 _).trans
    (congrArg (barLayerIncl M' L 0) (mapRLayerW_gen φ L.obj c m x))

/-- Cohomology-level transport of `barPair` under `F.pushBarTensor φ ψ`. -/
theorem pushBarTensor_barPair_mapH {C D : DGCat k} (F : DGFunctor C D)
    {M : C.RightModule} {M' : D.RightModule} (φ : M.Hom (F.restrictRight M'))
    {L : C.LeftModule} {L' : D.LeftModule} (ψ : L.Hom (F.restrictLeft L'))
    (c : C.Obj) (m : (M.obj c).H) (x : (L.obj c).H) :
    (F.pushBarTensor φ ψ).mapH ((barPair M L c).mapH₂ m x) =
      (barPair M' L' (F.obj c)).mapH₂ ((φ.app c).mapH m) ((ψ.app c).mapH x) := by
  obtain ⟨m, hm, rfl⟩ := GComplex.exists_cls m
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls x
  rw [GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact (GComplex.cls_congr _ _ _ (pushBarTensor_barPair F φ ψ c m x)).trans
    ((barPair M' L' (F.obj c)).mapH₂_cls ((φ.app c).map_closed hm) ((ψ.app c).map_closed hx)).symm

/-- Cohomology-level transport of `barPair` under `barMapRight φ L`. -/
theorem barMapRight_barPair_mapH {C : DGCat k} {M M' : C.RightModule} (φ : M.Hom M')
    (L : C.LeftModule) (c : C.Obj) (m : (M.obj c).H) (x : (L.obj c).H) :
    (barMapRight φ L).mapH ((barPair M L c).mapH₂ m x) =
      (barPair M' L c).mapH₂ ((φ.app c).mapH m) x := by
  obtain ⟨m, hm, rfl⟩ := GComplex.exists_cls m
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls x
  rw [GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact (GComplex.cls_congr _ _ _ (barMapRight_barPair φ L c m x)).trans
    ((barPair M' L c).mapH₂_cls ((φ.app c).map_closed hm) hx).symm

private theorem restrictRight_natural_mapH {C D : DGCat k} (F : DGFunctor C D)
    {M : C.RightModule} {M' : D.RightModule} (φ : M.Hom (F.restrictRight M'))
    {a b : C.Obj} (m : (M.obj b).H) (f : (C.Hom a b).H) :
    (φ.app a).mapH ((M.act a b).mapH₂ m f) =
      (M'.act (F.obj a) (F.obj b)).mapH₂ ((φ.app b).mapH m) ((F.map a b).mapH f) := by
  obtain ⟨m, hm, rfl⟩ := GComplex.exists_cls m
  obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls f
  rw [GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact (GComplex.cls_congr _ _ _ (φ.natural a b f m)).trans
    ((M'.act (F.obj a) (F.obj b)).mapH₂_cls
      ((φ.app b).map_closed hm) ((F.map a b).map_closed hf)).symm

private theorem restrictLeft_natural_mapH {C D : DGCat k} (F : DGFunctor C D)
    {L : C.LeftModule} {L' : D.LeftModule} (ψ : L.Hom (F.restrictLeft L'))
    {a b : C.Obj} (f : (C.Hom a b).H) (x : (L.obj a).H) :
    (ψ.app b).mapH ((L.act a b).mapH₂ f x) =
      (L'.act (F.obj a) (F.obj b)).mapH₂ ((F.map a b).mapH f) ((ψ.app a).mapH x) := by
  obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls f
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls x
  rw [GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact (GComplex.cls_congr _ _ _ (ψ.natural a b f x)).trans
    ((L'.act (F.obj a) (F.obj b)).mapH₂_cls
      ((F.map a b).map_closed hf) ((ψ.app a).map_closed hx)).symm

/-- On cohomology, `F.pushBarTensor φ ψ` transports the `barPair_balance` identity for a retained
exterior arrow `f` to the target bar complex. -/
theorem pushBarTensor_barPair_balance {C D : DGCat k} (F : DGFunctor C D)
    {M : C.RightModule} {M' : D.RightModule} (φ : M.Hom (F.restrictRight M'))
    {L : C.LeftModule} {L' : D.LeftModule} (ψ : L.Hom (F.restrictLeft L'))
    {a b : C.Obj} (m : (M.obj b).H) (f : (C.Hom a b).H) (x : (L.obj a).H) :
    (F.pushBarTensor φ ψ).mapH ((barPair M L b).mapH₂ m ((L.act a b).mapH₂ f x)) =
      (barPair M' L' (F.obj a)).mapH₂
        ((M'.act (F.obj a) (F.obj b)).mapH₂ ((φ.app b).mapH m) ((F.map a b).mapH f))
        ((ψ.app a).mapH x) := by
  rw [barPair_balance M L m f x, pushBarTensor_barPair_mapH, restrictRight_natural_mapH]

/-- Cohomology-level naturality of finite first-jet denominator words (`placedLeftJetWord_natural`,
X l.6042–6063, 7624–7632; F l.3175–3179). -/
theorem placedLeftJetWord_natural_mapH {C D E : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F : DGFunctor C D) (G : DGFunctor D E)
    {L : D.LeftModule} {L' : E.LeftModule} (φ : L.Hom (G.restrictLeft L'))
    (b : C.Obj) (r : ℕ) (word : List ι)
    (ξ : (jetStage (L.obj (F.obj b)) r).H) :
    (jetStageMap (φ.app (F.obj b)) (r + word.length)).mapH
        ((placedLeftJetWord jets F L b r word).mapH ξ) =
      (placedLeftJetWord jets (F.comp G) L' b r word).mapH
        ((jetStageMap (φ.app (F.obj b)) r).mapH ξ) := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact (GComplex.cls_congr _ _ _ (placedLeftJetWord_natural jets F G φ b r word x)).trans
    ((placedLeftJetWord jets (F.comp G) L' b r word).mapH_cls _
      ((jetStageMap (φ.app (F.obj b)) r).map_closed hx)).symm

/-- Evaluating `placedLeftJetWord` along `F.comp (DGFunctor.id D)` coincides on chains with
evaluating along `F`. -/
theorem placedLeftJetWord_comp_id {C D : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F : DGFunctor C D) (L : D.LeftModule)
    (b : C.Obj) (r : ℕ) (word : List ι) (x : (jetStage (L.obj (F.obj b)) r).V) :
    (placedLeftJetWord jets (F.comp (DGFunctor.id D)) L b r word).f x =
      (placedLeftJetWord jets F L b r word).f x := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    exact congrArg ((jets i).placedLeftNext F L b (r + word.length)).f ih

/-- Same-category left-module maps `φ : L.Hom L'` commute on chains with every finite first-jet
denominator word `placedLeftJetWord`. -/
theorem placedLeftJetWord_natural_sameCat {C D : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F : DGFunctor C D) {L L' : D.LeftModule}
    (φ : L.Hom L') (b : C.Obj) (r : ℕ) (word : List ι)
    (x : (jetStage (L.obj (F.obj b)) r).V) :
    (jetStageMap (φ.app (F.obj b)) (r + word.length)).f
        ((placedLeftJetWord jets F L b r word).f x) =
      (placedLeftJetWord jets F L' b r word).f
        ((jetStageMap (φ.app (F.obj b)) r).f x) := by
  let φId : L.Hom ((DGFunctor.id D).restrictLeft L') :=
    { app := φ.app
      natural := fun a c g y => φ.natural a c g y }
  exact (placedLeftJetWord_natural jets F (DGFunctor.id D) φId b r word x).trans
    (placedLeftJetWord_comp_id jets F L' b r word _)

/-- Same-category left-module maps commute on cohomology with every finite first-jet denominator
word, and if `φ.app (F.obj b)` is a quasi-isomorphism then inverting `jetStageMap` also commutes
with every finite denominator word. -/
theorem placedLeftJetWord_natural_sameCat_mapH {C D : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F : DGFunctor C D) {L L' : D.LeftModule}
    (φ : L.Hom L') (b : C.Obj) (r : ℕ) (word : List ι)
    (ξ : (jetStage (L.obj (F.obj b)) r).H) :
    (jetStageMap (φ.app (F.obj b)) (r + word.length)).mapH
        ((placedLeftJetWord jets F L b r word).mapH ξ) =
      (placedLeftJetWord jets F L' b r word).mapH
        ((jetStageMap (φ.app (F.obj b)) r).mapH ξ) := by
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp]
  exact GComplex.Hom.mapH_congr
    (fun x => placedLeftJetWord_natural_sameCat jets F φ b r word x) ξ

/-- `jetStageMap f r` is a quasi-isomorphism whenever `f` is a quasi-isomorphism (the stage shift
leaves the underlying vector space and differential unchanged). -/
theorem jetStageMap_quasiIso {V W : GComplex k} {f : GComplex.Hom V W}
    (hf : f.QuasiIso) (r : ℕ) : (jetStageMap f r).QuasiIso :=
  hf

/-- **Middle-diagonal localization span model (`ExteriorSpanModel`)**:
records the chain-level functorial bar model of the Paper X span
`Wvert → WvertA ← Wmid → Wclv` (X l.3447–3472, 3751–3774, 6042–6063):
- `extendD : Wvert → WvertA` is a functorial bar pushforward `Fext.pushBarTensor φext ψext`;
- `locMid : Wmid → WvertA` is a right-coefficient bar map `barMapRight φmid LvertA` (in particular
  `DGFunctor.pairedRightMap i δ T`), keeping the exterior category and left test module fixed;
- `vertFromMid : Wmid → Wclv` is a functorial bar pushforward `Fclv.pushBarTensor φclv ψclv`. -/
structure ExteriorSpanModel where
  /-- Exterior dg category before extension to `D`. -/
  catVert : DGCat k
  /-- Extended exterior dg category `D` shared by `WvertA` and `Wmid`. -/
  catVertA : DGCat k
  /-- Vacuum algebra dg category `R` of `Wclv`. -/
  catClv : DGCat k
  /-- Right cap module for `Wvert`. -/
  rightVert : catVert.RightModule
  /-- Left cap module for `Wvert`. -/
  leftVert : catVert.LeftModule
  /-- Right cap module for `WvertA` (after localized middle diagonal). -/
  rightVertA : catVertA.RightModule
  /-- Left test module shared by `WvertA` and `Wmid`. -/
  leftVertA : catVertA.LeftModule
  /-- Right cap module for `Wmid` (with full middle diagonal). -/
  rightMid : catVertA.RightModule
  /-- Cleaved right module `N` over `R`. -/
  rightClv : catClv.RightModule
  /-- Cleaved left module `K` over `R`. -/
  leftClv : catClv.LeftModule
  /-- Forward change-of-index functor `Wvert → WvertA`. -/
  funExt : DGFunctor catVert catVertA
  /-- Right-coefficient comparison for `extendD`. -/
  mapExtR : rightVert.Hom (funExt.restrictRight rightVertA)
  /-- Left-coefficient comparison for `extendD`. -/
  mapExtL : leftVert.Hom (funExt.restrictLeft leftVertA)
  /-- Middle-diagonal right-module comparison `Wmid → WvertA`. -/
  mapMidR : rightMid.Hom rightVertA
  /-- Forward change-of-index functor `Wmid → Wclv`. -/
  funClv : DGFunctor catVertA catClv
  /-- Right-coefficient comparison for `vertFromMid`. -/
  mapClvR : rightMid.Hom (funClv.restrictRight rightClv)
  /-- Left-coefficient comparison for `vertFromMid`. -/
  mapClvL : leftVertA.Hom (funClv.restrictLeft leftClv)

namespace ExteriorSpanModel

variable (E : ExteriorSpanModel (k := k))

/-- The vertical compression bar complex `Wvert`. -/
abbrev Wvert : GComplex k := barTensor E.rightVert E.leftVert

/-- The extended localized-middle bar complex `WvertA`. -/
abbrev WvertA : GComplex k := barTensor E.rightVertA E.leftVertA

/-- The full-middle bar complex `Wmid`. -/
abbrev Wmid : GComplex k := barTensor E.rightMid E.leftVertA

/-- The cleaved bar complex `Wclv`. -/
abbrev Wclv : GComplex k := barTensor E.rightClv E.leftClv

/-- The forward change-of-index map `extendD : Wvert → WvertA`. -/
def extendD : GComplex.Hom E.Wvert E.WvertA :=
  E.funExt.pushBarTensor E.mapExtR E.mapExtL

/-- The middle-diagonal localization map `locMid : Wmid → WvertA`. -/
def locMid : GComplex.Hom E.Wmid E.WvertA :=
  barMapRight E.mapMidR E.leftVertA

/-- The handle-interchange and index-change map `vertFromMid : Wmid → Wclv`. -/
def vertFromMid : GComplex.Hom E.Wmid E.Wclv :=
  E.funClv.pushBarTensor E.mapClvR E.mapClvL

/-- **Crossing-word transport along `extendD : Wvert → WvertA`** (X l.3451–3455). -/
theorem extendD_crossingWord {a b : E.catVert.Obj}
    (m : (E.rightVert.obj b).V) (f : (E.catVert.Hom a b).V) (x : (E.leftVert.obj a).V) :
    E.extendD.f (crossingWord E.rightVert E.leftVert m f x) =
      crossingWord E.rightVertA E.leftVertA
        ((E.mapExtR.app b).f m) ((E.funExt.map a b).f f) ((E.mapExtL.app a).f x) :=
  E.funExt.pushBarTensor_crossingWord E.mapExtR E.mapExtL m f x

/-- **Crossing-word transport along `locMid : Wmid → WvertA`** (X l.3464–3472):
the retained exterior letter `f` and left test coefficient `x` are strictly preserved. -/
theorem locMid_crossingWord {a b : E.catVertA.Obj}
    (m : (E.rightMid.obj b).V) (f : (E.catVertA.Hom a b).V) (x : (E.leftVertA.obj a).V) :
    E.locMid.f (crossingWord E.rightMid E.leftVertA m f x) =
      crossingWord E.rightVertA E.leftVertA ((E.mapMidR.app b).f m) f x :=
  barMapRight_crossingWord E.mapMidR E.leftVertA m f x

/-- **Crossing-word transport along `vertFromMid : Wmid → Wclv`** (X l.3764–3774). -/
theorem vertFromMid_crossingWord {a b : E.catVertA.Obj}
    (m : (E.rightMid.obj b).V) (f : (E.catVertA.Hom a b).V) (x : (E.leftVertA.obj a).V) :
    E.vertFromMid.f (crossingWord E.rightMid E.leftVertA m f x) =
      crossingWord E.rightClv E.leftClv
        ((E.mapClvR.app b).f m) ((E.funClv.map a b).f f) ((E.mapClvL.app a).f x) :=
  E.funClv.pushBarTensor_crossingWord E.mapClvR E.mapClvL m f x

/-- Crossing-word agreement across the middle span `Wvert → WvertA ← Wmid → Wclv`:
when a full-middle right coefficient `mMid` maps via `mapMidR` to the extended right coefficient
`(mapExtR.app b).f mVert`, the length-one crossing words on `Wvert` and `Wmid` map to the exact
same crossing word in `WvertA`, and `vertFromMid` transports it to the composite exterior arrow
`((funExt.comp funClv).map a b).f f` in `Wclv`. -/
theorem span_crossingWord_transport {a b : E.catVert.Obj}
    (mVert : (E.rightVert.obj b).V) (mMid : (E.rightMid.obj (E.funExt.obj b)).V)
    (f : (E.catVert.Hom a b).V) (x : (E.leftVert.obj a).V)
    (hmatch : (E.mapMidR.app (E.funExt.obj b)).f mMid = (E.mapExtR.app b).f mVert) :
    E.extendD.f (crossingWord E.rightVert E.leftVert mVert f x) =
      E.locMid.f (crossingWord E.rightMid E.leftVertA mMid
        ((E.funExt.map a b).f f) ((E.mapExtL.app a).f x)) ∧
    E.vertFromMid.f (crossingWord E.rightMid E.leftVertA mMid
        ((E.funExt.map a b).f f) ((E.mapExtL.app a).f x)) =
      crossingWord E.rightClv E.leftClv
        ((E.mapClvR.app (E.funExt.obj b)).f mMid)
        (((E.funExt.comp E.funClv).map a b).f f)
        ((E.mapClvL.app (E.funExt.obj a)).f ((E.mapExtL.app a).f x)) := by
  refine ⟨?_, ?_⟩
  · exact (E.extendD_crossingWord mVert f x).trans
      ((congrArg (fun u => crossingWord E.rightVertA E.leftVertA u
        ((E.funExt.map a b).f f) ((E.mapExtL.app a).f x)) hmatch.symm).trans
        (E.locMid_crossingWord mMid ((E.funExt.map a b).f f) ((E.mapExtL.app a).f x)).symm)
  · exact E.vertFromMid_crossingWord mMid ((E.funExt.map a b).f f) ((E.mapExtL.app a).f x)

/-- **Cohomology transport of retained-arrow pairings across the inverted middle span**
(X l.3464–3472, 3751–3774): assuming `hLoc : E.locMid.QuasiIso`, inverting `E.locMid` transports
both `barPair_balance` evaluations of a closed exterior arrow `f` from `Wvert.H` through `WvertA.H`
and `Wmid.H` into `Wclv.H`. -/
theorem span_barPair_transport_mapH (hLoc : E.locMid.QuasiIso) {a b : E.catVert.Obj}
    (mVert : (E.rightVert.obj b).H) (mMid : (E.rightMid.obj (E.funExt.obj b)).H)
    (f : (E.catVert.Hom a b).H) (x : (E.leftVert.obj a).H)
    (hmatch : (E.mapMidR.app (E.funExt.obj b)).mapH mMid = (E.mapExtR.app b).mapH mVert) :
    E.vertFromMid.mapH
        ((LinearEquiv.ofBijective E.locMid.mapH hLoc).symm
          (E.extendD.mapH
            ((barPair E.rightVert E.leftVert b).mapH₂ mVert ((E.leftVert.act a b).mapH₂ f x)))) =
      (barPair E.rightClv E.leftClv (E.funClv.obj (E.funExt.obj a))).mapH₂
        ((E.rightClv.act (E.funClv.obj (E.funExt.obj a)) (E.funClv.obj (E.funExt.obj b))).mapH₂
          ((E.mapClvR.app (E.funExt.obj b)).mapH mMid)
          (((E.funExt.comp E.funClv).map a b).mapH f))
        ((E.mapClvL.app (E.funExt.obj a)).mapH ((E.mapExtL.app a).mapH x)) := by
  have hstep :
      E.locMid.mapH
        ((barPair E.rightMid E.leftVertA (E.funExt.obj b)).mapH₂ mMid
          ((E.leftVertA.act (E.funExt.obj a) (E.funExt.obj b)).mapH₂
            ((E.funExt.map a b).mapH f) ((E.mapExtL.app a).mapH x))) =
      E.extendD.mapH
        ((barPair E.rightVert E.leftVert b).mapH₂ mVert ((E.leftVert.act a b).mapH₂ f x)) := by
    rw [locMid, barMapRight_barPair_mapH, hmatch, extendD, pushBarTensor_barPair_mapH,
      restrictLeft_natural_mapH]
  have hinv :
      (LinearEquiv.ofBijective E.locMid.mapH hLoc).symm
        (E.extendD.mapH
          ((barPair E.rightVert E.leftVert b).mapH₂ mVert ((E.leftVert.act a b).mapH₂ f x))) =
      (barPair E.rightMid E.leftVertA (E.funExt.obj b)).mapH₂ mMid
        ((E.leftVertA.act (E.funExt.obj a) (E.funExt.obj b)).mapH₂
          ((E.funExt.map a b).mapH f) ((E.mapExtL.app a).mapH x)) := by
    rw [LinearEquiv.symm_apply_eq]
    exact hstep.symm
  rw [hinv, vertFromMid]
  have hcomp : ((E.funExt.comp E.funClv).map a b).mapH f =
      (E.funClv.map (E.funExt.obj a) (E.funExt.obj b)).mapH ((E.funExt.map a b).mapH f) := by
    change ((E.funClv.map (E.funExt.obj a) (E.funExt.obj b)).comp (E.funExt.map a b)).mapH f = _
    rw [GComplex.Hom.mapH_comp]
  rw [hcomp]
  exact pushBarTensor_barPair_balance E.funClv E.mapClvR E.mapClvL
    mMid ((E.funExt.map a b).mapH f) ((E.mapExtL.app a).mapH x)

/-- **Finite first-jet denominator word naturality across `Wvert → WvertA ← Wmid → Wclv`**
(X l.6042–6063, 7624–7632; F l.3155–3179): for any retained cuff placement
`F₀ : DGFunctor C E.catVert` and finite family of first jets `jets : ι → FirstJet C`, every
finite denominator word `word : List ι` commutes strictly on chains and cohomology with both
`mapExtL : leftVert → leftVertA` and `mapClvL : leftVertA → leftClv`, and hence with their
composite across the full middle-diagonal span. -/
theorem span_placedLeftJetWord_natural {C : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F₀ : DGFunctor C E.catVert)
    (b : C.Obj) (r : ℕ) (word : List ι)
    (x : (jetStage (E.leftVert.obj (F₀.obj b)) r).V) :
    (jetStageMap (E.mapExtL.app (F₀.obj b)) (r + word.length)).f
        ((placedLeftJetWord jets F₀ E.leftVert b r word).f x) =
      (placedLeftJetWord jets (F₀.comp E.funExt) E.leftVertA b r word).f
        ((jetStageMap (E.mapExtL.app (F₀.obj b)) r).f x) ∧
    (jetStageMap (E.mapClvL.app ((F₀.comp E.funExt).obj b)) (r + word.length)).f
        ((jetStageMap (E.mapExtL.app (F₀.obj b)) (r + word.length)).f
          ((placedLeftJetWord jets F₀ E.leftVert b r word).f x)) =
      (placedLeftJetWord jets ((F₀.comp E.funExt).comp E.funClv) E.leftClv b r word).f
        ((jetStageMap (E.mapClvL.app ((F₀.comp E.funExt).obj b)) r).f
          ((jetStageMap (E.mapExtL.app (F₀.obj b)) r).f x)) := by
  have h1 := placedLeftJetWord_natural jets F₀ E.funExt E.mapExtL b r word x
  have h2 := placedLeftJetWord_natural jets (F₀.comp E.funExt) E.funClv E.mapClvL b r word
    ((jetStageMap (E.mapExtL.app (F₀.obj b)) r).f x)
  exact ⟨h1, (congrArg (jetStageMap (E.mapClvL.app ((F₀.comp E.funExt).obj b))
    (r + word.length)).f h1).trans h2⟩

/-- Combining `span_crossingWord_transport` with `span_placedLeftJetWord_natural`: a length-one
crossing word whose left cap input is multiplied by a finite first-jet denominator word `word`
transports functorially across `extendD`, `locMid`, and `vertFromMid` to the crossing word with
the same denominator word applied in `Wclv`. -/
theorem span_crossingWord_placedLeftJetWord {C : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F₀ : DGFunctor C E.catVert)
    (b₀ : C.Obj) (b : E.catVert.Obj) (r : ℕ) (word : List ι)
    (mVert : (E.rightVert.obj b).V) (mMid : (E.rightMid.obj (E.funExt.obj b)).V)
    (f : (E.catVert.Hom (F₀.obj b₀) b).V)
    (x : (jetStage (E.leftVert.obj (F₀.obj b₀)) r).V)
    (hmatch : (E.mapMidR.app (E.funExt.obj b)).f mMid = (E.mapExtR.app b).f mVert) :
    E.extendD.f (crossingWord E.rightVert E.leftVert mVert f
        ((placedLeftJetWord jets F₀ E.leftVert b₀ r word).f x)) =
      E.locMid.f (crossingWord E.rightMid E.leftVertA mMid ((E.funExt.map (F₀.obj b₀) b).f f)
        ((placedLeftJetWord jets (F₀.comp E.funExt) E.leftVertA b₀ r word).f
          ((jetStageMap (E.mapExtL.app (F₀.obj b₀)) r).f x))) ∧
    E.vertFromMid.f (crossingWord E.rightMid E.leftVertA mMid ((E.funExt.map (F₀.obj b₀) b).f f)
        ((placedLeftJetWord jets (F₀.comp E.funExt) E.leftVertA b₀ r word).f
          ((jetStageMap (E.mapExtL.app (F₀.obj b₀)) r).f x))) =
      crossingWord E.rightClv E.leftClv
        ((E.mapClvR.app (E.funExt.obj b)).f mMid)
        (((E.funExt.comp E.funClv).map (F₀.obj b₀) b).f f)
        ((placedLeftJetWord jets ((F₀.comp E.funExt).comp E.funClv) E.leftClv b₀ r word).f
          ((jetStageMap (E.mapClvL.app ((F₀.comp E.funExt).obj b₀)) r).f
            ((jetStageMap (E.mapExtL.app (F₀.obj b₀)) r).f x))) := by
  have hspan := E.span_crossingWord_transport mVert mMid f
    ((placedLeftJetWord jets F₀ E.leftVert b₀ r word).f x) hmatch
  have hjet := E.span_placedLeftJetWord_natural jets F₀ b₀ r word x
  refine ⟨?_, ?_⟩
  · simpa only [jetStageMap] using hspan.1.trans (congrArg (fun y =>
      E.locMid.f (crossingWord E.rightMid E.leftVertA mMid ((E.funExt.map (F₀.obj b₀) b).f f) y))
      hjet.1)
  · have h2 := hspan.2
    rw [show (E.mapExtL.app (F₀.obj b₀)).f ((placedLeftJetWord jets F₀ E.leftVert b₀ r word).f x) =
        (placedLeftJetWord jets (F₀.comp E.funExt) E.leftVertA b₀ r word).f
          ((jetStageMap (E.mapExtL.app (F₀.obj b₀)) r).f x) from hjet.1] at h2
    exact h2.trans (congrArg (fun y => crossingWord E.rightClv E.leftClv
      ((E.mapClvR.app (E.funExt.obj b)).f mMid)
      (((E.funExt.comp E.funClv).map (F₀.obj b₀) b).f f) y)
      ((congrArg (E.mapClvL.app ((F₀.comp E.funExt).obj b₀)).f hjet.1.symm).trans hjet.2))

end ExteriorSpanModel

end CrossingWordAndCuffFractions

/-! ## Section 4: Combined C8 sewing-support theorem & `VacuumSewing` constructor -/

section CombinedC8Assembly

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ}

/-- **C8 sewing base data (`C8SewingBaseData`)**:
holds all geometric, sweep, neutral-sewing, and cleaved-comparison inputs of `VacuumSewing G K pin`
*except* the two main C8 homological theorems `signedWidthTests` (Theorem 5.A) and `lemma_6_6`
(Lemma 6.6), which are discharged separately from `PositiveWidthTestPackage` and
`MiddleLocalizationDischarge`. -/
structure C8SewingBaseData (G : DerivedGluingTheory k) (K : KnotBarSphere p₁ p₂)
    (pin : MatchedPin k K.bars) where
  /-- Marked caps and fixed-decomposition filling map for `K` at `K.cutY`. -/
  eval : ClosedEvaluation k G.lasagna K.X K.o K.cutY
  /-- Marked collared cuts and geometric tangle presentations in `eval.face`. -/
  sweepGeometry : SweepFaceGeometry eval.face
  /-- Sweep operators on `C(Y)`. -/
  sweeps : SweepTheory k eval.face sweepGeometry
  /-- Placed Heegaard pages at `pin` on `eval.thom`. -/
  pageMarking : InitialPageMarking K pin eval.thom
  /-- Localized inputs of the initial and width-zero sewings. -/
  initialSewing : MarkedInitialSewing sweepGeometry pageMarking
  /-- Single-color case on `Y`. -/
  colorY : sweepGeometry.geometry.numColors = 1
  /-- Single-color case on each Heegaard page. -/
  colorPage : ∀ i, (pageMarking.geometry i).geometry.numColors = 1
  /-- Comparison `V(X) → W^ini`. -/
  toIni : GComplex.Hom eval.V initialSewing.Wini
  /-- Balanced rooted sewing model `W` and neutral subcomplex `W^e`. -/
  rootedSewing : NeutralSewing.RootedModel k
  /-- Comparison from width zero to `W`. -/
  zeroToW : GComplex.Hom initialSewing.Wzero rootedSewing.unrooted
  /-- Torus band category at a cutting torus. -/
  torusBand : DGCat k
  /-- Charge lines indexed by `2Λ ≅ ℤ²`. -/
  line : ℤ × ℤ → torusBand.Obj
  /-- Theorem 5.B generation. -/
  thm5BGenerate : torusBand.Generates (Set.range line)
  /-- Theorem 5.B orthogonality. -/
  thm5BOrthogonal : ∀ a b : ℤ × ℤ, a ≠ b → (torusBand.Hom (line a) (line b)).Acyclic
  /-- Vacuum algebra `R` on `Y`. -/
  vacAlg : DGCat k
  /-- Distinguished object `pt` of `vacAlg`. -/
  pt : vacAlg.Obj
  /-- Localization map from vacuum endomorphisms on `Y` to `vacAlg`. -/
  locEnd : GComplex.Hom (eval.face.C.Hom eval.face.vacObj eval.face.vacObj) (vacAlg.Hom pt pt)
  /-- External bar words as sweep words. -/
  extWord : ∀ i, K.bars.H i → sweeps.Word
  /-- Joint action of external pin words on vacuum cohomology. -/
  vacuumAction :
    MvPolynomial (ExternalPinWord K.bars × ℤ) k →ₐ[k] Module.End k (vacAlg.Hom pt pt).H
  /-- Variable action formula for `vacuumAction`. -/
  vacuumActionX : ∀ (w : ExternalPinWord K.bars) (n : ℤ),
    vacuumAction (MvPolynomial.X (w, n)) = (vacAlg.comp pt pt pt).mapH₂
      (locEnd.mapH (sweeps.vacuumCoeff (extWord w.1 w.2.val) n))
  /-- Circuit of polygon `0` as a sweep word. -/
  capWord : sweeps.Word
  /-- Vacuum value of `capWord` adds one parallel torus pair. -/
  torusSweep : ∀ j : ℕ, ∃ z,
    (eval.capPos.act eval.face.vacObj eval.face.vacObj).f
      (eval.torusPos (K.cap 0) (K.cap_pos 0) j ⊗ₜ sweeps.vacValue capWord) =
    eval.torusPos (K.cap 0) (K.cap_pos 0) (j + 1) + (eval.capPos.obj eval.face.vacObj).d z
  /-- Vacuum algebras of the eight seams. -/
  seamAlg : Fin 8 → DGCat k
  /-- Vacuum algebras of the eleven slots. -/
  slotAlg : Fin 11 → DGCat k
  /-- Proposition 5.1 functors from seam algebras to `vacAlg`. -/
  seamToR : ∀ i, DGCat.DGFunctor (seamAlg i) vacAlg
  /-- Proposition 5.1 functors from slot algebras to `vacAlg`. -/
  slotToR : ∀ e, DGCat.DGFunctor (slotAlg e) vacAlg
  /-- Cap of `O` restricted to `vacAlg`. -/
  kmod : vacAlg.LeftModule
  /-- Module `N` of `Z` over `vacAlg`. -/
  nmod : vacAlg.RightModule
  /-- Vertical compression complex `W^vert`. -/
  Wvert : GComplex k
  /-- Common vacuum pairing `W^common`. -/
  Wcommon : GComplex k
  /-- Placement `W^common → W^e`. -/
  commonToNeutral : GComplex.Hom Wcommon rootedSewing.neutral
  /-- Quasi-isomorphism `commonToNeutral`. -/
  commonToNeutralQi : commonToNeutral.QuasiIso
  /-- Placement `W^common → W^vert`. -/
  commonToVert : GComplex.Hom Wcommon Wvert
  /-- Quasi-isomorphism `commonToVert`. -/
  commonToVertQi : commonToVert.QuasiIso
  /-- Extended localized-middle complex `W^vert_A`. -/
  WvertA : GComplex k
  /-- Forward exterior index-change map `W^vert → W^vert_A`. -/
  extendD : GComplex.Hom Wvert WvertA
  /-- Full-middle complex `W^mid`. -/
  Wmid : GComplex k
  /-- Middle-diagonal map `W^mid → W^vert_A`. -/
  locMid : GComplex.Hom Wmid WvertA
  /-- Full-middle to cleaved comparison `W^mid → N ⊗^L_R K`. -/
  vertFromMid : GComplex.Hom Wmid (DGCat.barTensor nmod kmod)
  /-- Empty filling `k_O` of `O`. -/
  kO : (kmod.obj pt).V
  /-- `k_O` is a cycle. -/
  kOClosed : (kmod.obj pt).d kO = 0
  /-- `k_O` has bidegree `(0, 0)`. -/
  kODeg : kO ∈ (kmod.obj pt).deg 0 0
  /-- Marked polygon-0 product cap. -/
  polygonCap : Survival.ProductCap k
  /-- Local pasting into the positive piece. -/
  capToPos : GComplex.Hom polygonCap.C (eval.capPos.obj eval.face.vacObj)
  /-- Ordinary filling marking on the local iterated pair. -/
  capToPosMarked : ∀ j,
    capToPos.mapH (polygonCap.cls j) =
      (eval.capPos.obj eval.face.vacObj).cls
        (eval.torusPos (K.cap 0) (K.cap_pos 0) j)
        (eval.torusPos_closed (K.cap 0) (K.cap_pos 0) j)
  /-- Local pasting into `N`. -/
  capToN : GComplex.Hom polygonCap.C (nmod.obj pt)
  /-- Positive cap placement to the empty tuple. -/
  initialPos : GComplex.Hom (eval.capPos.obj eval.face.vacObj)
    (initialSewing.pos.obj initialSewing.empty)
  /-- Negative cap placement to the empty tuple. -/
  initialNeg : GComplex.Hom (eval.capNeg.obj eval.face.vacObj)
    (initialSewing.neg.obj initialSewing.empty)
  /-- Pasting into the neutral sewing. -/
  capToNeutral : polygonCap.C.H →ₗ[k] rootedSewing.neutral.H
  /-- Marked excision before width-zero inclusion. -/
  capInitial : initialSewing.zeroIncl.mapH ∘ₗ
    initialSewing.pasteEmpty (initialNeg.mapH
      ((eval.capNeg.obj eval.face.vacObj).cls eval.emptyNeg eval.emptyNeg_closed)) ∘ₗ
    initialPos.mapH ∘ₗ capToPos.mapH =
    toIni.mapH ∘ₗ
      (DGCat.barPairWith eval.capPos eval.capNeg eval.face.vacObj
        eval.emptyNeg eval.emptyNeg_closed eval.emptyNeg_deg).mapH ∘ₗ capToPos.mapH
  /-- Neutral factorization on local cap coefficients. -/
  capNeutral : zeroToW.mapH ∘ₗ
    initialSewing.pasteEmpty (initialNeg.mapH
      ((eval.capNeg.obj eval.face.vacObj).cls eval.emptyNeg eval.emptyNeg_closed)) ∘ₗ
    initialPos.mapH ∘ₗ capToPos.mapH = rootedSewing.inclNeutral.mapH ∘ₗ capToNeutral
  /-- Cap pasting into `W^mid`. -/
  capToMid : polygonCap.C.H →ₗ[k] Wmid.H
  /-- Cap pasting into `W^common`. -/
  capToCommon : polygonCap.C.H →ₗ[k] Wcommon.H
  /-- Compatibility of `capToCommon` with `capToNeutral`. -/
  capCommonNeutral : commonToNeutral.mapH ∘ₗ capToCommon = capToNeutral
  /-- Forward diagonal square on the marked cap. -/
  capCommonForward : locMid.mapH ∘ₗ capToMid =
    extendD.mapH ∘ₗ commonToVert.mapH ∘ₗ capToCommon
  /-- Exterior locality of the cleaved comparison on the marked cap. -/
  capCleave : vertFromMid.mapH ∘ₗ capToMid =
    (DGCat.barPairWith nmod kmod pt kO kOClosed kODeg).mapH ∘ₗ capToN.mapH

/-- **Combined C8 sewing-support package (`C8SewingSupportPackage`)**:
bundles `C8SewingBaseData` with a `PositiveWidthTestPackage` (Theorem 5.A) and a
`MiddleLocalizationDischarge` (Lemma 6.6) to construct a complete `VacuumSewing G K pin`. -/
structure C8SewingSupportPackage (G : DerivedGluingTheory k) (K : KnotBarSphere p₁ p₂)
    (pin : MatchedPin k K.bars) where
  /-- Base geometric and homological sewing data. -/
  base : C8SewingBaseData G K pin
  /-- Common-prime positive-width tests discharging Theorem 5.A (`signedWidthTests`). -/
  widthTests : PositiveWidthTestPackage base.initialSewing base.sweeps
  /-- Renamed middle-diagonal localization witness discharging Lemma 6.6 (`lemma_6_6`). -/
  middleLoc : MiddleLocalizationDischarge base.Wmid base.WvertA base.locMid

/-- Construct a complete `VacuumSewing G K pin` from a `C8SewingSupportPackage`, feeding
`signedWidthTests` from `widthTests.toHasSignedWidthTests` and `lemma_6_6` from
`middleLoc.locMid_quasiIso`. The old common and middle cap maps are identified
with the unique inverse-comparison maps (X l.3390–3420, 3447–3472, 3751–3774). -/
def C8SewingSupportPackage.toVacuumSewing {G : DerivedGluingTheory k}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
    (P : C8SewingSupportPackage G K pin) : VacuumSewing G K pin where
  eval := P.base.eval
  sweepGeometry := P.base.sweepGeometry
  sweeps := P.base.sweeps
  pageMarking := P.base.pageMarking
  initialSewing := P.base.initialSewing
  colorY := P.base.colorY
  colorPage := P.base.colorPage
  toIni := P.base.toIni
  signedWidthTests := P.widthTests.toHasSignedWidthTests
  rootedSewing := P.base.rootedSewing
  zeroToW := P.base.zeroToW
  torusBand := P.base.torusBand
  line := P.base.line
  thm_5B_generate := P.base.thm5BGenerate
  thm_5B_orthogonal := P.base.thm5BOrthogonal
  R := P.base.vacAlg
  pt := P.base.pt
  locEnd := P.base.locEnd
  extWord := P.base.extWord
  vacuumAction := P.base.vacuumAction
  vacuumAction_X := P.base.vacuumActionX
  capWord := P.base.capWord
  torus_sweep := P.base.torusSweep
  seamAlg := P.base.seamAlg
  slotAlg := P.base.slotAlg
  seamToR := P.base.seamToR
  slotToR := P.base.slotToR
  Kmod := P.base.kmod
  N := P.base.nmod
  Wvert := P.base.Wvert
  Wcommon := P.base.Wcommon
  commonToNeutral := P.base.commonToNeutral
  commonToNeutral_qi := P.base.commonToNeutralQi
  commonToVert := P.base.commonToVert
  commonToVert_qi := P.base.commonToVertQi
  WvertA := P.base.WvertA
  extendD := P.base.extendD
  Wmid := P.base.Wmid
  locMid := P.base.locMid
  lemma_6_6 := P.middleLoc.locMid_quasiIso
  vertFromMid := P.base.vertFromMid
  kO := P.base.kO
  kO_closed := P.base.kOClosed
  kO_deg := P.base.kODeg
  polygonCap := P.base.polygonCap
  capToPos := P.base.capToPos
  capToPos_marked := P.base.capToPosMarked
  capToN := P.base.capToN
  initialPos := P.base.initialPos
  initialNeg := P.base.initialNeg
  capToNeutral := P.base.capToNeutral
  cap_initial := P.base.capInitial
  cap_neutral := P.base.capNeutral
  cap_cleave := by
    have common :
        (LinearEquiv.ofBijective P.base.commonToNeutral.mapH
          P.base.commonToNeutralQi).symm.toLinearMap ∘ₗ P.base.capToNeutral =
            P.base.capToCommon :=
      LinearMap.ext fun z => (LinearEquiv.symm_apply_eq _).2
        (LinearMap.congr_fun P.base.capCommonNeutral z).symm
    have middle :
        (LinearEquiv.ofBijective P.base.locMid.mapH
          P.middleLoc.locMid_quasiIso).symm.toLinearMap ∘ₗ
            P.base.extendD.mapH ∘ₗ P.base.commonToVert.mapH ∘ₗ P.base.capToCommon =
              P.base.capToMid :=
      LinearMap.ext fun z => (LinearEquiv.symm_apply_eq _).2
        (LinearMap.congr_fun P.base.capCommonForward z).symm
    simpa only [common, middle] using P.base.capCleave

/-- **Combined C8 sewing-support theorem**:
for any `P : C8SewingSupportPackage G K pin`, the constructed `S := P.toVacuumSewing`
simultaneously satisfies:
1. Theorem 5.A (`S.initialSewing.zeroIncl.QuasiIso`), discharged from `P.widthTests`;
2. Lemma 6.6 (`S.locMid.QuasiIso`), discharged from `P.middleLoc`;
3. `toClv` torus-class compatibility (`S.toClv (S.eval.torusClass (K.cap 0) j) = barClass ...`);
4. Universal vertical-reduction cap compatibility (`S.vert ∘ capToNeutral = barPairWith ∘ capToN`);
5. Width-zero and neutral-vacuum factorization of every torus class. -/
theorem c8_sewing_support_assembly {G : DerivedGluingTheory k}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
    (P : C8SewingSupportPackage G K pin) :
    let S := P.toVacuumSewing
    S.initialSewing.zeroIncl.QuasiIso ∧
    S.locMid.QuasiIso ∧
    (∀ j : ℕ, S.toClv (S.eval.torusClass (K.cap 0) j) =
      DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j)
        S.kO_closed S.kO_deg) ∧
    (∀ z : S.polygonCap.C.H, S.vert (S.capToNeutral z) =
      (DGCat.barPairWith S.N S.Kmod S.pt S.kO S.kO_closed S.kO_deg).mapH (S.capToN.mapH z)) ∧
    (∀ j : ℕ, S.zeroIncl.mapH (S.torusZero j) = S.toIni.mapH (S.eval.torusClass (K.cap 0) j)) := by
  let S := P.toVacuumSewing
  exact ⟨S.thm_5A, S.lemma_6_6, S.toClv_torusClass,
    fun z => LinearMap.congr_fun S.cap_vertical z, S.torus_width_zero⟩

/-- Extract `C8SewingBaseData` from an existing `VacuumSewing`, allowing its `signedWidthTests`
and `lemma_6_6` fields to be replaced independently by a `PositiveWidthTestPackage` and
`MiddleLocalizationDischarge` while preserving `toClv` identically on every cohomology class. -/
def baseDataOfVacuumSewing {G : DerivedGluingTheory k}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
    (S : VacuumSewing G K pin) : C8SewingBaseData G K pin where
  eval := S.eval
  sweepGeometry := S.sweepGeometry
  sweeps := S.sweeps
  pageMarking := S.pageMarking
  initialSewing := S.initialSewing
  colorY := S.colorY
  colorPage := S.colorPage
  toIni := S.toIni
  rootedSewing := S.rootedSewing
  zeroToW := S.zeroToW
  torusBand := S.torusBand
  line := S.line
  thm5BGenerate := S.thm_5B_generate
  thm5BOrthogonal := S.thm_5B_orthogonal
  vacAlg := S.R
  pt := S.pt
  locEnd := S.locEnd
  extWord := S.extWord
  vacuumAction := S.vacuumAction
  vacuumActionX := S.vacuumAction_X
  capWord := S.capWord
  torusSweep := S.torus_sweep
  seamAlg := S.seamAlg
  slotAlg := S.slotAlg
  seamToR := S.seamToR
  slotToR := S.slotToR
  kmod := S.Kmod
  nmod := S.N
  Wvert := S.Wvert
  Wcommon := S.Wcommon
  commonToNeutral := S.commonToNeutral
  commonToNeutralQi := S.commonToNeutral_qi
  commonToVert := S.commonToVert
  commonToVertQi := S.commonToVert_qi
  WvertA := S.WvertA
  extendD := S.extendD
  Wmid := S.Wmid
  locMid := S.locMid
  vertFromMid := S.vertFromMid
  kO := S.kO
  kOClosed := S.kO_closed
  kODeg := S.kO_deg
  polygonCap := S.polygonCap
  capToPos := S.capToPos
  capToPosMarked := S.capToPos_marked
  capToN := S.capToN
  initialPos := S.initialPos
  initialNeg := S.initialNeg
  capToNeutral := S.capToNeutral
  capInitial := S.cap_initial
  capNeutral := S.cap_neutral
  capToMid := S.capToMid
  capToCommon := S.capToCommon
  capCommonNeutral := S.cap_common_neutral
  capCommonForward := S.cap_common_forward
  capCleave := S.cap_cleave

/-- Replacing `signedWidthTests` and `lemma_6_6` of a `VacuumSewing` with witnesses built from
`PositiveWidthTestPackage` and `MiddleLocalizationDischarge` produces the exact same linear map
`toClv : H V(X) →ₗ[k] H W^clv` (proof irrelevance of `QuasiIso` witnesses in `LinearEquiv`). -/
theorem toClv_eq_of_replaced_c8_witnesses {G : DerivedGluingTheory k}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
    (S : VacuumSewing G K pin)
    (widthTests : PositiveWidthTestPackage S.initialSewing S.sweeps)
    (middleLoc : MiddleLocalizationDischarge S.Wmid S.WvertA S.locMid) :
    let P : C8SewingSupportPackage G K pin :=
      ⟨baseDataOfVacuumSewing S, widthTests, middleLoc⟩
    P.toVacuumSewing.toClv = S.toClv := rfl

end CombinedC8Assembly

end ExoticS4.Sewing
