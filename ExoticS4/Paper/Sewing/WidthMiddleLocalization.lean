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
# Signed width tests and middle localization

Theorem 5.A follows from the specified signed quotient-string models. Lemma 6.6
follows from ordinary Hom fractions and exterior support comparisons. The geometric
realizations of those models remain inputs (X l.2223–2245, 3447–3530;
F l.3001–3041, 3151–3179).
-/

noncomputable section

namespace ExoticS4.Sewing

open CategoryTheory TensorProduct DGCat GComplex Strict Handles MarkedInitialSewing Spikes.R19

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

end ExoticS4.Sewing
