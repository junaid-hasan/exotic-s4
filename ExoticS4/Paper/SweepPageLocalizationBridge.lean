/-
Connection between `SweepAlgebra` / `VacuumSewingWiring`, `DetectionPageSewing.PageEndComparison` /
`PageLocalizationAssembly`, `DetectionPinAssembly`, and `DetectionAssemblyWiring`
(C4 / C8 / F.13–F.25 / II.5–II.21; F l.2748–2933, 3061–3179, X l.1991–2038, 2166–2245, 8160–8173).
-/

import ExoticS4.Paper.Characters.DetectionPinAssembly
import ExoticS4.Paper.DetectionAssemblyWiring
import ExoticS4.Paper.PageLocalizationAssembly
import ExoticS4.Paper.VacuumSewingWiring

/-!
# Sweep-Algebra and Vacuum-Sewing Comparison for Page Localization

Connects the `SweepAlgebra` filtration / width-regularization suite (`LengthFiltration`,
`FilteredBarEnd`, `WidthRegLeadingWitness`, `VacuumSewingWiring`) directly to
`DetectionPageSewing.PageEndComparison`, `DetectionPageSewing.PageLocalizationPackage`,
`DetectionPin.basedPageLoops_finite_pole_exclusion`, and `AssembledDetectionInputs`:

1. **Filtration-lowering & `FilteredBarEnd` local nilpotence (`SweepAlgebra`)**:
   extends `LengthFiltration.locallyNilpotent` to stage-dependent power lowering, bounded-below
   `ℤ`-indexed finite-stage filtrations, and surjective intertwiners of `FilteredBarEnd`
   associated-graded agreements.
2. **Bar-length filtration discharge of `PageEndComparison`, `PageLocalizationPackage`, and
   `AssembledDetectionInputs` (Deliverable 1; C8 / F.13–F.25)**:
   proves that if `ordinaryEndDifference a b (X (w, n))` (or `faceEndDifference a b w n` under
   face tensor presentations, including `FilteredBarEnd` and marked-excision cut-primitive models)
   strictly lowers a bounded-below finite-stage `LengthFiltration` on
   `(ordinary.Hom (tuple a) (tuple b)).H` (respectively face Hom) for every non-contractible loop
   `KnotBar.pathClass w.2.val ≠ 1`, then `PageEndComparison b r` holds for all `b, r`, yielding
   `DetectionPageSewing.PageLocalizationPackage` and supplying `c8PageEnd` in
   `AssembledDetectionInputs`.
3. **Unified `VacuumPageSweepPackage` on `DetectionGeometry`
   (Deliverable 2; C4 / C8 / II.5–II.21)**:
   combines `VacuumSewing.sweepPackage`, `DetectionPageSewing.PageLocalizationPackage`, and
   `DetectionPin.basedPageLoops_finite_pole_exclusion` on any `D : DetectionGeometry G`, proving
   simultaneous compatibility of:
   - (a) Theorem 5.A, `toClv_torusClass`, and `DetectionPageSewing.marked_pair` cap-pair transport,
   - (b) full faithfulness and isomorphism reflection on the triangulated subcategory generated
     by tuple objects, universal target localization,
     and universal noncommutative endomorphism ring localization of `D.pageSewing`, and
   - (c) finite-word pole exclusion on all `BasedPageLoops.Words` at the supplied pin.
4. **Sweep-width to `VacuumSewing.thm_5A` + `PageLocalizationPackage` combined constructor
   (Deliverable 3; F l.2805–2933, 3061–3179, X l.2023–2038, 2221–2245)**:
   upgrades `VacuumSewing.thm_5A_and_toClv_of_widthRegularization` into
   `WidthRegPageSweepPackage` and `thm_5A_pageLocalization_and_toClv_of_widthRegularization`,
   jointly delivering `h5A : S.zeroIncl.QuasiIso`, `PageLocalizationPackage C`, and cleaved
   torus-class + marked-pair transport without relying on `S.signedWidthTests`.
-/

noncomputable section

namespace ExoticS4

open CategoryTheory MvPolynomial
open scoped TensorProduct PowerSeries LaurentSeries

/-! ## Section 1: Filtration-lowering & `FilteredBarEnd` local nilpotence lemmas -/

namespace SweepAlgebra

section FiltrationExtensions

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Stage-dependent power lowering on an exhaustive `LengthFiltration` implies elementwise local
nilpotence (generalizing `LengthFiltration.locallyNilpotent`, F l.2748–2786, 3069–3079). -/
theorem LengthFiltration.locallyNilpotent_of_powerLowering
    (F : LengthFiltration (R := R) M) (f : Module.End R M)
    (hzero : ∀ x ∈ F.piece 0, ∃ j : ℕ, (f ^ j) x = 0)
    (hlower : ∀ n x, x ∈ F.piece (n + 1) → ∃ j : ℕ, (f ^ j) x ∈ F.piece n) :
    ∀ x : M, ∃ m : ℕ, (f ^ m) x = 0 := by
  have hstage : ∀ n : ℕ, ∀ x ∈ F.piece n, ∃ m : ℕ, (f ^ m) x = 0 := by
    intro n
    induction n with
    | zero => exact hzero
    | succ n ih =>
      intro x hx
      obtain ⟨j, hj⟩ := hlower n x hx
      obtain ⟨m, hm⟩ := ih ((f ^ j) x) hj
      refine ⟨m + j, ?_⟩
      simpa only [pow_add, mul_apply_eq_comp] using hm
  intro x
  obtain ⟨n, hn⟩ := F.exhaustive x
  exact hstage n x hn

/-- Reindex a bounded-below `ℤ`-indexed exhaustive filtration `piece : ℤ → Submodule R M` with
lower bound `b₀ : ℤ` as a nonnegative `LengthFiltration` shifted by `b₀`. -/
def LengthFiltration.ofBoundedBelow (piece : ℤ → Submodule R M) (b₀ : ℤ)
    (exhaustive : ∀ x : M, ∃ m : ℤ, b₀ ≤ m ∧ x ∈ piece m) :
    LengthFiltration (R := R) M where
  piece n := piece (b₀ + (n : ℤ))
  exhaustive x := by
    obtain ⟨m, hle, hm⟩ := exhaustive x
    refine ⟨(m - b₀).toNat, ?_⟩
    have hcast : b₀ + ((m - b₀).toNat : ℤ) = m := by omega
    rwa [hcast]

/-- An endomorphism that kills the bottom stage `b₀` and strictly lowers every higher stage
`piece (m + 1) → piece m` (`b₀ ≤ m`) of a bounded-below exhaustive `ℤ`-filtration is elementwise
locally nilpotent. -/
theorem LengthFiltration.locallyNilpotent_of_boundedBelow (piece : ℤ → Submodule R M) (b₀ : ℤ)
    (exhaustive : ∀ x : M, ∃ m : ℤ, b₀ ≤ m ∧ x ∈ piece m)
    (f : Module.End R M)
    (hzero : ∀ x ∈ piece b₀, f x = 0)
    (hlower : ∀ m : ℤ, b₀ ≤ m → ∀ x ∈ piece (m + 1), f x ∈ piece m) :
    ∀ x : M, ∃ n : ℕ, (f ^ n) x = 0 := by
  let F := LengthFiltration.ofBoundedBelow piece b₀ exhaustive
  refine F.locallyNilpotent f (fun x hx => ?_) (fun n x hx => ?_)
  · exact hzero x (by simpa [F, LengthFiltration.ofBoundedBelow] using hx)
  · have hstep : b₀ + ((n + 1 : ℕ) : ℤ) = (b₀ + (n : ℤ)) + 1 := by omega
    have hx' : x ∈ piece ((b₀ + (n : ℤ)) + 1) := by
      change x ∈ piece (b₀ + ((n + 1 : ℕ) : ℤ)) at hx
      rwa [hstep] at hx
    exact hlower (b₀ + (n : ℤ)) (by omega) x hx'

end FiltrationExtensions

section FilteredBarQuotient

variable {k : Type} [CommRing k] {C : DGCat k}
  {M : C.RightModule} {L : C.LeftModule}

/-- Surjective transfer of `FilteredBarEnd` associated-graded agreement (F l.3065–3079, 3161–3176):
if `π : H*(barTensor M L) →ₗ[k] N` is a surjective `k`-linear map intertwining `Φ₁.mapH - Φ₂.mapH`
with `g : Module.End k N`, and `Φ₁, Φ₂` agree on every associated graded cohomology piece
`H*(F_n / F_{n-1})`, then `g` is elementwise locally nilpotent on `N`. -/
theorem FilteredBarEnd.mapH_sub_locallyNilpotent_of_surjective
    {N : Type} [AddCommGroup N] [Module k N]
    (Φ₁ Φ₂ : FilteredBarEnd M L)
    (hgr : ∀ n, Φ₁.associatedGradedMapH n = Φ₂.associatedGradedMapH n)
    (π : (DGCat.barTensor M L).H →ₗ[k] N) (hπ : Function.Surjective π)
    (g : Module.End k N)
    (hinter : ∀ ξ, π ((Φ₁.mapH - Φ₂.mapH) ξ) = g (π ξ)) :
    ∀ y : N, ∃ m : ℕ, (g ^ m) y = 0 :=
  locallyNilpotent_of_semiconj π hπ hinter (FilteredBarEnd.mapH_sub_locallyNilpotent Φ₁ Φ₂ hgr)

end FilteredBarQuotient

end SweepAlgebra

/-! ## Section 2: Bar-length filtration discharge of `PageEndComparison`, `PageLocalizationPackage`,
and `AssembledDetectionInputs` -/

namespace DetectionPageSewing

open SweepAlgebra

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (C : DetectionPageSewing S loops lifts)

/-- Face-slot tensor presentation hypothesis for ordinary tuple Homs on non-contractible based
page loops (F l.3155–3177, X l.1998–2024). -/
abbrev FaceTensorPresentationAt (a b : S.Tuple) (w : loops.Words) (n : ℤ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V)
    (placeHom : ((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H ⊗[k] V
      →ₗ[k] (C.ordinary.Hom (C.tuple a) (C.tuple b)).H),
    Function.Surjective placeHom ∧
    (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
      ((C.reading b w).coeff n) y ⊗ₜ[k] z) =
        (C.ordinary.comp _ _ _).mapH₂ (C.ordinaryCoeff b (w, n)) (placeHom (y ⊗ₜ[k] z))) ∧
    (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
      y ((C.reading a w).coeff n) ⊗ₜ[k] z) =
        (C.ordinary.comp _ _ _).mapH₂ (placeHom (y ⊗ₜ[k] z)) (C.ordinaryCoeff a (w, n)))

/-- **Bar-length filtration discharge of `PageEndComparison` on ordinary tuple Homs**
(C8 / F.13–F.25; F l.3069–3079, 3155–3179, X l.1998–2024):
if for every source tuple `a` and every non-contractible loop `w` (`KnotBar.pathClass w.2.val ≠ 1`)
and Laurent order `n`, `C.ordinaryEndDifference a b (X (w, n))` strictly lowers an exhaustive
nonnegative `LengthFiltration` on `(C.ordinary.Hom (C.tuple a) (C.tuple b)).H` (killing stage `0`
and mapping stage `m + 1` into stage `m`), then `C.PageEndComparison b r` holds at every shift `r`.
-/
theorem pageEndComparison_of_lengthFiltration (b : S.Tuple) (r : ℤ)
    (filt : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : LengthFiltration (R := k) (C.ordinary.Hom (C.tuple a) (C.tuple b)).H,
        (∀ x ∈ F.piece 0, C.ordinaryEndDifference a b (X (w, n)) x = 0) ∧
        (∀ m x, x ∈ F.piece (m + 1) →
          C.ordinaryEndDifference a b (X (w, n)) x ∈ F.piece m)) :
    C.PageEndComparison b r :=
  C.pageEndComparison_of_nonIdentity_variables b r fun a w n hw => by
    obtain ⟨F, hzero, hlower⟩ := filt a w n hw
    exact F.locallyNilpotent (C.ordinaryEndDifference a b (X (w, n))) hzero hlower

/-- **Bounded-below `ℤ`-indexed filtration discharge of `PageEndComparison` on ordinary tuple Homs**
(F l.3069–3079, 3155–3179). -/
theorem pageEndComparison_of_boundedBelowFiltration (b : S.Tuple) (r : ℤ)
    (filt : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (piece : ℤ → Submodule k (C.ordinary.Hom (C.tuple a) (C.tuple b)).H) (b₀ : ℤ),
        (∀ x, ∃ m : ℤ, b₀ ≤ m ∧ x ∈ piece m) ∧
        (∀ x ∈ piece b₀, C.ordinaryEndDifference a b (X (w, n)) x = 0) ∧
        (∀ m : ℤ, b₀ ≤ m → ∀ x ∈ piece (m + 1),
          C.ordinaryEndDifference a b (X (w, n)) x ∈ piece m)) :
    C.PageEndComparison b r :=
  C.pageEndComparison_of_nonIdentity_variables b r fun a w n hw => by
    obtain ⟨piece, b₀, hexh, hzero, hlower⟩ := filt a w n hw
    exact LengthFiltration.locallyNilpotent_of_boundedBelow piece b₀ hexh
      (C.ordinaryEndDifference a b (X (w, n))) hzero hlower

/-- **Stage-dependent power-lowering `LengthFiltration` discharge of `PageEndComparison`**
(F l.2748–2786, 3069–3079, 3155–3179). -/
theorem pageEndComparison_of_powerLoweringLengthFiltration (b : S.Tuple) (r : ℤ)
    (filt : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : LengthFiltration (R := k) (C.ordinary.Hom (C.tuple a) (C.tuple b)).H,
        (∀ x ∈ F.piece 0, ∃ j : ℕ, (C.ordinaryEndDifference a b (X (w, n)) ^ j) x = 0) ∧
        (∀ m x, x ∈ F.piece (m + 1) →
          ∃ j : ℕ, (C.ordinaryEndDifference a b (X (w, n)) ^ j) x ∈ F.piece m)) :
    C.PageEndComparison b r :=
  C.pageEndComparison_of_nonIdentity_variables b r fun a w n hw => by
    obtain ⟨F, hzero, hlower⟩ := filt a w n hw
    exact F.locallyNilpotent_of_powerLowering (C.ordinaryEndDifference a b (X (w, n))) hzero hlower

/-- **`FilteredBarEnd` discharge of `PageEndComparison` on ordinary tuple Homs**
(F l.3061–3079, 3155–3179):
if `C.ordinaryEndDifference a b (X (w, n))` is realized as a surjective quotient of
`Φ₁.mapH - Φ₂.mapH` on a two-sided bar complex `barTensor M L` where `Φ₁, Φ₂ : FilteredBarEnd M L`
agree on every associated graded cohomology layer `H*(F_m / F_{m-1})`, then
`C.PageEndComparison b r` holds. -/
theorem pageEndComparison_of_filteredBarEnd (b : S.Tuple) (r : ℤ)
    (barModel : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (D : DGCat k) (M : D.RightModule) (L : D.LeftModule)
        (Φ₁ Φ₂ : FilteredBarEnd M L)
        (π : (DGCat.barTensor M L).H →ₗ[k] (C.ordinary.Hom (C.tuple a) (C.tuple b)).H),
        Function.Surjective π ∧
        (∀ m, Φ₁.associatedGradedMapH m = Φ₂.associatedGradedMapH m) ∧
        (∀ ξ, π ((Φ₁.mapH - Φ₂.mapH) ξ) = C.ordinaryEndDifference a b (X (w, n)) (π ξ))) :
    C.PageEndComparison b r :=
  C.pageEndComparison_of_nonIdentity_variables b r fun a w n hw => by
    obtain ⟨_, _, _, Φ₁, Φ₂, π, hπ, hgr, hinter⟩ := barModel a w n hw
    exact FilteredBarEnd.mapH_sub_locallyNilpotent_of_surjective Φ₁ Φ₂ hgr π hπ _ hinter

/-- **Face-slot bar-length filtration discharge of `PageEndComparison`**
(C8 / F.13–F.25; F l.3069–3079, 3155–3179, X l.1998–2024):
under face tensor presentations of ordinary tuple Homs, if `C.faceEndDifference a b w n` strictly
lowers a finite-stage `LengthFiltration` on the active page face Hom
`((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H` for every
non-contractible loop `KnotBar.pathClass w.2.val ≠ 1`, then `C.PageEndComparison b r` holds. -/
theorem pageEndComparison_of_face_lengthFiltration (b : S.Tuple) (r : ℤ)
    (presentation : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      C.FaceTensorPresentationAt a b w n)
    (faceFilt : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : LengthFiltration (R := k)
          ((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H,
        (∀ y ∈ F.piece 0, C.faceEndDifference a b w n y = 0) ∧
        (∀ m y, y ∈ F.piece (m + 1) → C.faceEndDifference a b w n y ∈ F.piece m)) :
    C.PageEndComparison b r :=
  C.pageEndComparison_of_face b r presentation fun a w n hw => by
    obtain ⟨F, hzero, hlower⟩ := faceFilt a w n hw
    exact F.locallyNilpotent (C.faceEndDifference a b w n) hzero hlower

/-- **Face-slot bounded-below `ℤ`-filtration discharge of `PageEndComparison`**
(F l.3069–3079, 3155–3179). -/
theorem pageEndComparison_of_face_boundedBelowFiltration (b : S.Tuple) (r : ℤ)
    (presentation : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      C.FaceTensorPresentationAt a b w n)
    (faceFilt : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (piece : ℤ → Submodule k
          ((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H) (b₀ : ℤ),
        (∀ y, ∃ m : ℤ, b₀ ≤ m ∧ y ∈ piece m) ∧
        (∀ y ∈ piece b₀, C.faceEndDifference a b w n y = 0) ∧
        (∀ m : ℤ, b₀ ≤ m → ∀ y ∈ piece (m + 1), C.faceEndDifference a b w n y ∈ piece m)) :
    C.PageEndComparison b r :=
  C.pageEndComparison_of_face b r presentation fun a w n hw => by
    obtain ⟨piece, b₀, hexh, hzero, hlower⟩ := faceFilt a w n hw
    exact LengthFiltration.locallyNilpotent_of_boundedBelow piece b₀ hexh
      (C.faceEndDifference a b w n) hzero hlower

/-- **Face-slot `FilteredBarEnd` discharge of `PageEndComparison`**
(F l.3061–3079, 3155–3179):
under face tensor presentations, if `C.faceEndDifference a b w n` is realized via a surjective map
from `H*(barTensor M L)` intertwining `Φ₁.mapH - Φ₂.mapH` for `FilteredBarEnd M L` operators
agreeing on every associated graded layer `H*(F_m / F_{m-1})`, then `C.PageEndComparison b r`
holds. -/
theorem pageEndComparison_of_face_filteredBarEnd (b : S.Tuple) (r : ℤ)
    (presentation : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      C.FaceTensorPresentationAt a b w n)
    (faceBar : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (D : DGCat k) (M : D.RightModule) (L : D.LeftModule)
        (Φ₁ Φ₂ : FilteredBarEnd M L)
        (π : (DGCat.barTensor M L).H →ₗ[k]
          ((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H),
        Function.Surjective π ∧
        (∀ m, Φ₁.associatedGradedMapH m = Φ₂.associatedGradedMapH m) ∧
        (∀ ξ, π ((Φ₁.mapH - Φ₂.mapH) ξ) = C.faceEndDifference a b w n (π ξ))) :
    C.PageEndComparison b r :=
  C.pageEndComparison_of_face b r presentation fun a w n hw => by
    obtain ⟨_, _, _, Φ₁, Φ₂, π, hπ, hgr, hinter⟩ := faceBar a w n hw
    exact FilteredBarEnd.mapH_sub_locallyNilpotent_of_surjective Φ₁ Φ₂ hgr π hπ _ hinter

/-- **Face-slot marked-excision cut-primitive discharge of `PageEndComparison`**
(F l.2712–2717, 2748–2786, 3155–3179):
combines face tensor presentations with `faceEndDifference_of_cut` directly. -/
theorem pageEndComparison_of_face_cutPrimitives (b : S.Tuple) (r : ℤ)
    (presentation : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      C.FaceTensorPresentationAt a b w n)
    (cutPrim : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (seam : (S.pageMarking.cut w.1).Seam) (collar : seam.ProductCollar)
        (E : MarkedExcision (S.pageMarking.face w.1) collar)
        (A : E.PageReading ((S.pageMarking.geometry w.1).link (a.2 w.1)))
        (B : E.PageReading ((S.pageMarking.geometry w.1).link (b.2 w.1)))
        (u : (A.hom A).cocycles) (v : (B.hom B).cocycles),
        (B.hom B).sgn v.val = v.val ∧
        A.toFaceH A ((A.hom A).cls u.val u.property) = (C.reading a w).coeff n ∧
        B.toFaceH B ((B.hom B).cls v.val v.property) = (C.reading b w).coeff n ∧
        DGCat.PreservesLengthLinear
          (E.negative.homModule A.obj.2.1 B.obj.2.1)
          (E.positive.homModule A.obj.2.2 B.obj.2.2)
          (A.cutEndDifference B u v) ∧
        (∀ m z,
          (DGCat.barLayer (E.negative.homModule A.obj.2.1 B.obj.2.1)
            (E.positive.homModule A.obj.2.2 B.obj.2.2) m).d z = 0 →
          ∃ (j : ℕ) (p : (DGCat.barLayer (E.negative.homModule A.obj.2.1 B.obj.2.1)
            (E.positive.homModule A.obj.2.2 B.obj.2.2) m).V),
            (DGCat.barLayer (E.negative.homModule A.obj.2.1 B.obj.2.1)
              (E.positive.homModule A.obj.2.2 B.obj.2.2) m).d p =
              (DGCat.barTopLinear (E.negative.homModule A.obj.2.1 B.obj.2.1)
                (E.positive.homModule A.obj.2.2 B.obj.2.2)
                (A.cutEndDifference B u v) m ^ j) z)) :
    C.PageEndComparison b r :=
  C.pageEndComparison_of_face b r presentation fun a w n hw => by
    obtain ⟨_, _, _, A, B, u, v, heven, hu, hv, hlen, hprim⟩ := cutPrim a w n hw
    exact C.faceEndDifference_of_cut a b w n A B u v heven hu hv hlen hprim

/-! ### Direct `PageLocalizationPackage` constructors from bar-length filtrations -/

/-- Assemble `PageLocalizationPackage C` directly from strict `LengthFiltration` lowering of
`ordinaryEndDifference` on non-contractible loops (C8 / F.13–F.25; F l.3069–3079, 3155–3179). -/
def PageLocalizationPackage.ofLengthFiltration
    (filt : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : LengthFiltration (R := k) (C.ordinary.Hom (C.tuple a) (C.tuple b)).H,
        (∀ x ∈ F.piece 0, C.ordinaryEndDifference a b (X (w, n)) x = 0) ∧
        (∀ m x, x ∈ F.piece (m + 1) →
          C.ordinaryEndDifference a b (X (w, n)) x ∈ F.piece m)) :
    PageLocalizationPackage C :=
  PageLocalizationPackage.ofPageEndComparison C fun b r =>
    C.pageEndComparison_of_lengthFiltration b r (fun a => filt a b)

/-- Assemble `PageLocalizationPackage C` from bounded-below `ℤ`-indexed filtration lowering of
`ordinaryEndDifference` on non-contractible loops. -/
def PageLocalizationPackage.ofBoundedBelowFiltration
    (filt : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (piece : ℤ → Submodule k (C.ordinary.Hom (C.tuple a) (C.tuple b)).H) (b₀ : ℤ),
        (∀ x, ∃ m : ℤ, b₀ ≤ m ∧ x ∈ piece m) ∧
        (∀ x ∈ piece b₀, C.ordinaryEndDifference a b (X (w, n)) x = 0) ∧
        (∀ m : ℤ, b₀ ≤ m → ∀ x ∈ piece (m + 1),
          C.ordinaryEndDifference a b (X (w, n)) x ∈ piece m)) :
    PageLocalizationPackage C :=
  PageLocalizationPackage.ofPageEndComparison C fun b r =>
    C.pageEndComparison_of_boundedBelowFiltration b r (fun a => filt a b)

/-- Assemble `PageLocalizationPackage C` from `FilteredBarEnd` associated-graded agreement on
ordinary tuple Homs. -/
def PageLocalizationPackage.ofFilteredBarEnd
    (barModel : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (D : DGCat k) (M : D.RightModule) (L : D.LeftModule)
        (Φ₁ Φ₂ : FilteredBarEnd M L)
        (π : (DGCat.barTensor M L).H →ₗ[k] (C.ordinary.Hom (C.tuple a) (C.tuple b)).H),
        Function.Surjective π ∧
        (∀ m, Φ₁.associatedGradedMapH m = Φ₂.associatedGradedMapH m) ∧
        (∀ ξ, π ((Φ₁.mapH - Φ₂.mapH) ξ) = C.ordinaryEndDifference a b (X (w, n)) (π ξ))) :
    PageLocalizationPackage C :=
  PageLocalizationPackage.ofPageEndComparison C fun b r =>
    C.pageEndComparison_of_filteredBarEnd b r (fun a => barModel a b)

/-- Assemble `PageLocalizationPackage C` directly from face tensor presentations and strict
`LengthFiltration` lowering of `faceEndDifference` on non-contractible loops
(C8 / F.13–F.25; F l.3069–3079, 3155–3179). -/
def PageLocalizationPackage.ofFaceLengthFiltration
    (presentation : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      C.FaceTensorPresentationAt a b w n)
    (faceFilt : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : LengthFiltration (R := k)
          ((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H,
        (∀ y ∈ F.piece 0, C.faceEndDifference a b w n y = 0) ∧
        (∀ m y, y ∈ F.piece (m + 1) → C.faceEndDifference a b w n y ∈ F.piece m)) :
    PageLocalizationPackage C :=
  PageLocalizationPackage.ofPageEndComparison C fun b r =>
    C.pageEndComparison_of_face_lengthFiltration b r (fun a => presentation a b)
      (fun a => faceFilt a b)

/-- Assemble `PageLocalizationPackage C` from face tensor presentations and bounded-below
`ℤ`-indexed filtration lowering of `faceEndDifference` on non-contractible loops. -/
def PageLocalizationPackage.ofFaceBoundedBelowFiltration
    (presentation : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      C.FaceTensorPresentationAt a b w n)
    (faceFilt : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (piece : ℤ → Submodule k
          ((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H) (b₀ : ℤ),
        (∀ y, ∃ m : ℤ, b₀ ≤ m ∧ y ∈ piece m) ∧
        (∀ y ∈ piece b₀, C.faceEndDifference a b w n y = 0) ∧
        (∀ m : ℤ, b₀ ≤ m → ∀ y ∈ piece (m + 1), C.faceEndDifference a b w n y ∈ piece m)) :
    PageLocalizationPackage C :=
  PageLocalizationPackage.ofPageEndComparison C fun b r =>
    C.pageEndComparison_of_face_boundedBelowFiltration b r (fun a => presentation a b)
      (fun a => faceFilt a b)

/-- Assemble `PageLocalizationPackage C` from face tensor presentations and `FilteredBarEnd`
associated-graded agreement on the active page face Hom. -/
def PageLocalizationPackage.ofFaceFilteredBarEnd
    (presentation : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      C.FaceTensorPresentationAt a b w n)
    (faceBar : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (D : DGCat k) (M : D.RightModule) (L : D.LeftModule)
        (Φ₁ Φ₂ : FilteredBarEnd M L)
        (π : (DGCat.barTensor M L).H →ₗ[k]
          ((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H),
        Function.Surjective π ∧
        (∀ m, Φ₁.associatedGradedMapH m = Φ₂.associatedGradedMapH m) ∧
        (∀ ξ, π ((Φ₁.mapH - Φ₂.mapH) ξ) = C.faceEndDifference a b w n (π ξ))) :
    PageLocalizationPackage C :=
  PageLocalizationPackage.ofPageEndComparison C fun b r =>
    C.pageEndComparison_of_face_filteredBarEnd b r (fun a => presentation a b)
      (fun a => faceBar a b)

/-- Assemble `PageLocalizationPackage C` from face tensor presentations and marked-excision cut
primitives (`faceEndDifference_of_cut`). -/
def PageLocalizationPackage.ofFaceCutPrimitives
    (presentation : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      C.FaceTensorPresentationAt a b w n)
    (cutPrim : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (seam : (S.pageMarking.cut w.1).Seam) (collar : seam.ProductCollar)
        (E : MarkedExcision (S.pageMarking.face w.1) collar)
        (A : E.PageReading ((S.pageMarking.geometry w.1).link (a.2 w.1)))
        (B : E.PageReading ((S.pageMarking.geometry w.1).link (b.2 w.1)))
        (u : (A.hom A).cocycles) (v : (B.hom B).cocycles),
        (B.hom B).sgn v.val = v.val ∧
        A.toFaceH A ((A.hom A).cls u.val u.property) = (C.reading a w).coeff n ∧
        B.toFaceH B ((B.hom B).cls v.val v.property) = (C.reading b w).coeff n ∧
        DGCat.PreservesLengthLinear
          (E.negative.homModule A.obj.2.1 B.obj.2.1)
          (E.positive.homModule A.obj.2.2 B.obj.2.2)
          (A.cutEndDifference B u v) ∧
        (∀ m z,
          (DGCat.barLayer (E.negative.homModule A.obj.2.1 B.obj.2.1)
            (E.positive.homModule A.obj.2.2 B.obj.2.2) m).d z = 0 →
          ∃ (j : ℕ) (p : (DGCat.barLayer (E.negative.homModule A.obj.2.1 B.obj.2.1)
            (E.positive.homModule A.obj.2.2 B.obj.2.2) m).V),
            (DGCat.barLayer (E.negative.homModule A.obj.2.1 B.obj.2.1)
              (E.positive.homModule A.obj.2.2 B.obj.2.2) m).d p =
              (DGCat.barTopLinear (E.negative.homModule A.obj.2.1 B.obj.2.1)
                (E.positive.homModule A.obj.2.2 B.obj.2.2)
                (A.cutEndDifference B u v) m ^ j) z)) :
    PageLocalizationPackage C :=
  PageLocalizationPackage.ofPageEndComparison C fun b r =>
    C.pageEndComparison_of_face_cutPrimitives b r (fun a => presentation a b)
      (fun a => cutPrim a b)

end DetectionPageSewing

/-! ### Connecting filtration-based `c8PageEnd` to `DetectionGeometry` and
`AssembledDetectionInputs` -/

namespace DetectionGeometry

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} (D : DetectionGeometry G)

/-- Construct `PageLocalizationPackage D.pageSewing` from strict `LengthFiltration` lowering of
`ordinaryEndDifference` on non-contractible loops. -/
def pageLocalizationPackageOfLengthFiltration
    (filt : ∀ (a b : D.sewing.Tuple) (w : D.loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : SweepAlgebra.LengthFiltration (R := k)
          (D.pageSewing.ordinary.Hom (D.pageSewing.tuple a) (D.pageSewing.tuple b)).H,
        (∀ x ∈ F.piece 0, D.pageSewing.ordinaryEndDifference a b (X (w, n)) x = 0) ∧
        (∀ m x, x ∈ F.piece (m + 1) →
          D.pageSewing.ordinaryEndDifference a b (X (w, n)) x ∈ F.piece m)) :
    DetectionPageSewing.PageLocalizationPackage D.pageSewing :=
  DetectionPageSewing.PageLocalizationPackage.ofLengthFiltration D.pageSewing filt

/-- Construct `PageLocalizationPackage D.pageSewing` from face tensor presentations and strict
`LengthFiltration` lowering of `faceEndDifference` on non-contractible loops. -/
def pageLocalizationPackageOfFaceLengthFiltration
    (presentation : ∀ (a b : D.sewing.Tuple) (w : D.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 → D.pageSewing.FaceTensorPresentationAt a b w n)
    (faceFilt : ∀ (a b : D.sewing.Tuple) (w : D.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : SweepAlgebra.LengthFiltration (R := k)
          ((D.sewing.pageMarking.face w.1).C.Hom
            (DetectionPageSewing.pageEntry a w.1) (DetectionPageSewing.pageEntry b w.1)).H,
        (∀ y ∈ F.piece 0, D.pageSewing.faceEndDifference a b w n y = 0) ∧
        (∀ m y, y ∈ F.piece (m + 1) → D.pageSewing.faceEndDifference a b w n y ∈ F.piece m)) :
    DetectionPageSewing.PageLocalizationPackage D.pageSewing :=
  DetectionPageSewing.PageLocalizationPackage.ofFaceLengthFiltration D.pageSewing presentation
    faceFilt

/-- Construct `PageLocalizationPackage D.pageSewing` from face tensor presentations and
`FilteredBarEnd` associated-graded agreement on the active page face Hom. -/
def pageLocalizationPackageOfFaceFilteredBarEnd
    (presentation : ∀ (a b : D.sewing.Tuple) (w : D.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 → D.pageSewing.FaceTensorPresentationAt a b w n)
    (faceBar : ∀ (a b : D.sewing.Tuple) (w : D.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (DC : DGCat k) (M : DC.RightModule) (L : DC.LeftModule)
        (Φ₁ Φ₂ : SweepAlgebra.FilteredBarEnd M L)
        (π : (DGCat.barTensor M L).H →ₗ[k]
          ((D.sewing.pageMarking.face w.1).C.Hom
            (DetectionPageSewing.pageEntry a w.1) (DetectionPageSewing.pageEntry b w.1)).H),
        Function.Surjective π ∧
        (∀ m, Φ₁.associatedGradedMapH m = Φ₂.associatedGradedMapH m) ∧
        (∀ ξ, π ((Φ₁.mapH - Φ₂.mapH) ξ) = D.pageSewing.faceEndDifference a b w n (π ξ))) :
    DetectionPageSewing.PageLocalizationPackage D.pageSewing :=
  DetectionPageSewing.PageLocalizationPackage.ofFaceFilteredBarEnd D.pageSewing presentation
    faceBar

end DetectionGeometry

namespace AssembledDetectionInputs

/-- Construct `AssembledDetectionInputs` by supplying `c8PageEnd` directly from strict
`LengthFiltration` lowering of `ordinaryEndDifference` on non-contractible loops (C8 / F.13–F.25).
-/
def ofLengthFiltration.{u, v, w, w', w''}
    (c3 : SplitPresentationGluingInputs ℂ)
    (c6 : DetectionManifold)
    (c7 : DetectionPin (k := ℂ) c6)
    (c8 : DetectionVacuum c3.toDerivedGluingTheory c6 c7)
    (filt : ∀ (a b : c8.sewing.Tuple) (w : c7.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : SweepAlgebra.LengthFiltration (R := ℂ)
          (c8.pageSewing.ordinary.Hom (c8.pageSewing.tuple a) (c8.pageSewing.tuple b)).H,
        (∀ x ∈ F.piece 0, c8.pageSewing.ordinaryEndDifference a b (X (w, n)) x = 0) ∧
        (∀ m x, x ∈ F.piece (m + 1) →
          c8.pageSewing.ordinaryEndDifference a b (X (w, n)) x ∈ F.piece m))
    (c9 : AnnularAssemblyInputs.{u, v, w, w', w''} c3.toDerivedGluingTheory)
    (c10Sector : PolygonSectorData c8.sewing)
    (c10Annular : c10Sector.annular = c9.toAnnularTheory)
    (c10Comparison : (c10Annular ▸ c10Sector.annularTie) = c9.toAnnularComparison)
    (c10Markings : SeamVolume.GeometricModules c10Sector)
    (c11CubeEstimates : CubePageEstimateData c10Markings.polygon) :
    AssembledDetectionInputs.{u, v, w, w', w''} where
  c3 := c3
  c6 := c6
  c7 := c7
  c8 := c8
  c8PageEnd := fun b r =>
    c8.pageSewing.pageEndComparison_of_lengthFiltration b r (fun a => filt a b)
  c9 := c9
  c10Sector := c10Sector
  c10Annular := c10Annular
  c10Comparison := c10Comparison
  c10Markings := c10Markings
  c11CubeEstimates := c11CubeEstimates

/-- Construct `AssembledDetectionInputs` by supplying `c8PageEnd` directly from face tensor
presentations and strict `LengthFiltration` lowering of `faceEndDifference` on non-contractible
loops (C8 / F.13–F.25). -/
def ofFaceLengthFiltration.{u, v, w, w', w''}
    (c3 : SplitPresentationGluingInputs ℂ)
    (c6 : DetectionManifold)
    (c7 : DetectionPin (k := ℂ) c6)
    (c8 : DetectionVacuum c3.toDerivedGluingTheory c6 c7)
    (presentation : ∀ (a b : c8.sewing.Tuple) (w : c7.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 → c8.pageSewing.FaceTensorPresentationAt a b w n)
    (faceFilt : ∀ (a b : c8.sewing.Tuple) (w : c7.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : SweepAlgebra.LengthFiltration (R := ℂ)
          ((c8.sewing.pageMarking.face w.1).C.Hom
            (DetectionPageSewing.pageEntry a w.1) (DetectionPageSewing.pageEntry b w.1)).H,
        (∀ y ∈ F.piece 0, c8.pageSewing.faceEndDifference a b w n y = 0) ∧
        (∀ m y, y ∈ F.piece (m + 1) → c8.pageSewing.faceEndDifference a b w n y ∈ F.piece m))
    (c9 : AnnularAssemblyInputs.{u, v, w, w', w''} c3.toDerivedGluingTheory)
    (c10Sector : PolygonSectorData c8.sewing)
    (c10Annular : c10Sector.annular = c9.toAnnularTheory)
    (c10Comparison : (c10Annular ▸ c10Sector.annularTie) = c9.toAnnularComparison)
    (c10Markings : SeamVolume.GeometricModules c10Sector)
    (c11CubeEstimates : CubePageEstimateData c10Markings.polygon) :
    AssembledDetectionInputs.{u, v, w, w', w''} where
  c3 := c3
  c6 := c6
  c7 := c7
  c8 := c8
  c8PageEnd := fun b r =>
    c8.pageSewing.pageEndComparison_of_face_lengthFiltration b r
      (fun a => presentation a b) (fun a => faceFilt a b)
  c9 := c9
  c10Sector := c10Sector
  c10Annular := c10Annular
  c10Comparison := c10Comparison
  c10Markings := c10Markings
  c11CubeEstimates := c11CubeEstimates

/-- Construct `AssembledDetectionInputs` by supplying `c8PageEnd` directly from face tensor
presentations and `FilteredBarEnd` associated-graded agreement on the active page face Hom
(C8 / F.13–F.25). -/
def ofFaceFilteredBarEnd.{u, v, w, w', w''}
    (c3 : SplitPresentationGluingInputs ℂ)
    (c6 : DetectionManifold)
    (c7 : DetectionPin (k := ℂ) c6)
    (c8 : DetectionVacuum c3.toDerivedGluingTheory c6 c7)
    (presentation : ∀ (a b : c8.sewing.Tuple) (w : c7.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 → c8.pageSewing.FaceTensorPresentationAt a b w n)
    (faceBar : ∀ (a b : c8.sewing.Tuple) (w : c7.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (DC : DGCat ℂ) (M : DC.RightModule) (L : DC.LeftModule)
        (Φ₁ Φ₂ : SweepAlgebra.FilteredBarEnd M L)
        (π : (DGCat.barTensor M L).H →ₗ[ℂ]
          ((c8.sewing.pageMarking.face w.1).C.Hom
            (DetectionPageSewing.pageEntry a w.1) (DetectionPageSewing.pageEntry b w.1)).H),
        Function.Surjective π ∧
        (∀ m, Φ₁.associatedGradedMapH m = Φ₂.associatedGradedMapH m) ∧
        (∀ ξ, π ((Φ₁.mapH - Φ₂.mapH) ξ) = c8.pageSewing.faceEndDifference a b w n (π ξ)))
    (c9 : AnnularAssemblyInputs.{u, v, w, w', w''} c3.toDerivedGluingTheory)
    (c10Sector : PolygonSectorData c8.sewing)
    (c10Annular : c10Sector.annular = c9.toAnnularTheory)
    (c10Comparison : (c10Annular ▸ c10Sector.annularTie) = c9.toAnnularComparison)
    (c10Markings : SeamVolume.GeometricModules c10Sector)
    (c11CubeEstimates : CubePageEstimateData c10Markings.polygon) :
    AssembledDetectionInputs.{u, v, w, w', w''} where
  c3 := c3
  c6 := c6
  c7 := c7
  c8 := c8
  c8PageEnd := fun b r =>
    c8.pageSewing.pageEndComparison_of_face_filteredBarEnd b r
      (fun a => presentation a b) (fun a => faceBar a b)
  c9 := c9
  c10Sector := c10Sector
  c10Annular := c10Annular
  c10Comparison := c10Comparison
  c10Markings := c10Markings
  c11CubeEstimates := c11CubeEstimates

end AssembledDetectionInputs

/-! ## Section 3: Unified `VacuumPageSweepPackage` on `DetectionGeometry` -/

section VacuumPageSweepPackageSection

variable {k : Type} [Field k] [CharZero k]

namespace DetectionGeometry

variable {G : DerivedGluingTheory k} (D : DetectionGeometry G)

/-- Extract the underlying `DetectionPin` on `D.toDetectionManifold` from a `DetectionGeometry G`.
-/
def toDetectionPin : DetectionPin (k := k) D.toDetectionManifold where
  pin := D.pin
  pin_bar := D.pin_bar
  loops := D.loops

/-- Given `DetectionGeometry G`, its matched pin is realizable on
`D.sphere.bars` (X l.2130–2138). -/
theorem pin_realizable : D.pin.toMatchedPinData.Realizable :=
  D.toDetectionPin.realizable

/-- Finite-word pole exclusion on all `BasedPageLoops.Words` given a
`DetectionGeometry G` over any Noetherian ring `R` (X l.1998–2024, 2166–2219). -/
theorem basedPageLoops_finite_pole_exclusion
    (R : Type) [CommRing R] [IsNoetherianRing R] (W : Finset D.loops.Words) :
    ∃ s : Finset (Σ i, ExternalWord D.sphere.bars i),
      (∀ w ∈ W, (⟨w.1, D.loops.toExternalWord w⟩ : Σ i, ExternalWord D.sphere.bars i) ∈ s) ∧
      Algebra.adjoin R
        (Set.range fun j : s =>
          Characters.MatchedPoint.squareSymbol
            (Characters.MatchedCoordinateRing.universal D.sphere.bars R) R j.val.1 j.val.2) = ⊤ ∧
      ∀ (K' L : Type) [Field K'] [IsAlgClosed K'] [Field L] [IsAlgClosed L] [Algebra k L]
        (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
        (d : ℕ) (A : s → O⟦X⟧)
        (φ : Characters.MatchedCoordinateRing.ExternalAlgebra D.sphere.bars R →+* K'⸨X⸩),
        (∀ a, φ (algebraMap R _ a) =
          Characters.MatchedCoordinateRing.integralSeries O (PowerSeries.C (base a))) →
        (∀ j : s, φ (Characters.MatchedPoint.squareSymbol
            (Characters.MatchedCoordinateRing.universal D.sphere.bars R) R j.val.1 j.val.2) =
          Characters.MatchedCoordinateRing.integralSeries O (A j) /
            Characters.MatchedCoordinateRing.integralSeries O (PowerSeries.X ^ d)) →
        (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
        (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
          algebraMap k L (Characters.SL2.tr (D.pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
        (∀ j n, n < d → (A j).coeff n = 0) ∧
        (∀ w : D.loops.Words,
          φ (Characters.MatchedPoint.squareSymbol
            (Characters.MatchedCoordinateRing.universal D.sphere.bars R) R w.1
            (D.loops.toExternalWord w)) ∈
            (Characters.MatchedCoordinateRing.integralSeries O).range) ∧
        (∀ z : Characters.MatchedCoordinateRing.ExternalAlgebra D.sphere.bars R,
          φ z ∈ (Characters.MatchedCoordinateRing.integralSeries O).range) :=
  D.toDetectionPin.basedPageLoops_finite_pole_exclusion R W

end DetectionGeometry

/-- **Unified `VacuumPageSweepPackage` on `DetectionGeometry G`**
(C4 / C8 / F.13–F.25 / II.5–II.21; F l.2805–3179, X l.1991–2038, 2166–2245, 8160–8173):
bundles the canonical `SweepAlgebra` package on `D.sewing`, the complete triangulated
`PageLocalizationPackage` on `D.pageSewing`, and pin realizability on `D.sphere.bars`,
recording simultaneous compatibility of Theorem 5.A / `toClv_torusClass`, full faithfulness on the
triangulated subcategory generated by tuple objects,
faithfulness and universal noncommutative endomorphism localization, and finite-word pole
exclusion on `BasedPageLoops.Words`. -/
structure VacuumPageSweepPackage {G : DerivedGluingTheory k} (D : DetectionGeometry G) where
  /-- Canonical `SweepAlgebra` package on `D.sewing` (rank-two trace, bar filtrations,
  Theorem 5.A, and cleaved torus-class transport). -/
  sweep : VacuumSewing.VacuumSewingSweepPackage D.sewing
  /-- Complete triangulated page localization and quotient comparison package on `D.pageSewing`. -/
  pageLoc : DetectionPageSewing.PageLocalizationPackage D.pageSewing
  /-- Generic-point realizability of the matched pin on `D.sphere.bars`. -/
  pinRealizable : D.pin.toMatchedPinData.Realizable

namespace VacuumPageSweepPackage

variable {G : DerivedGluingTheory k} {D : DetectionGeometry G}

/-- Construct `VacuumPageSweepPackage D` from any `PageLocalizationPackage D.pageSewing`. -/
def ofPageLocalization (D : DetectionGeometry G)
    (P : DetectionPageSewing.PageLocalizationPackage D.pageSewing) :
    VacuumPageSweepPackage D where
  sweep := D.sewing.sweepPackage
  pageLoc := P
  pinRealizable := D.pin_realizable

/-- Construct `VacuumPageSweepPackage D` from `PageEndComparison` on all translated tuples. -/
def ofPageEndComparison (D : DetectionGeometry G)
    (hEnd : ∀ (b : D.sewing.Tuple) (r : ℤ), D.pageSewing.PageEndComparison b r) :
    VacuumPageSweepPackage D :=
  ofPageLocalization D (D.pageLocalizationPackageOfPageEndComparison hEnd)

/-- Construct `VacuumPageSweepPackage D` directly from strict `LengthFiltration` lowering of
`ordinaryEndDifference` on non-contractible loops. -/
def ofLengthFiltration (D : DetectionGeometry G)
    (filt : ∀ (a b : D.sewing.Tuple) (w : D.loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : SweepAlgebra.LengthFiltration (R := k)
          (D.pageSewing.ordinary.Hom (D.pageSewing.tuple a) (D.pageSewing.tuple b)).H,
        (∀ x ∈ F.piece 0, D.pageSewing.ordinaryEndDifference a b (X (w, n)) x = 0) ∧
        (∀ m x, x ∈ F.piece (m + 1) →
          D.pageSewing.ordinaryEndDifference a b (X (w, n)) x ∈ F.piece m)) :
    VacuumPageSweepPackage D :=
  ofPageLocalization D (D.pageLocalizationPackageOfLengthFiltration filt)

/-- Construct `VacuumPageSweepPackage D` directly from face tensor presentations and strict
`LengthFiltration` lowering of `faceEndDifference` on non-contractible loops. -/
def ofFaceLengthFiltration (D : DetectionGeometry G)
    (presentation : ∀ (a b : D.sewing.Tuple) (w : D.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 → D.pageSewing.FaceTensorPresentationAt a b w n)
    (faceFilt : ∀ (a b : D.sewing.Tuple) (w : D.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : SweepAlgebra.LengthFiltration (R := k)
          ((D.sewing.pageMarking.face w.1).C.Hom
            (DetectionPageSewing.pageEntry a w.1) (DetectionPageSewing.pageEntry b w.1)).H,
        (∀ y ∈ F.piece 0, D.pageSewing.faceEndDifference a b w n y = 0) ∧
        (∀ m y, y ∈ F.piece (m + 1) → D.pageSewing.faceEndDifference a b w n y ∈ F.piece m)) :
    VacuumPageSweepPackage D :=
  ofPageLocalization D (D.pageLocalizationPackageOfFaceLengthFiltration presentation faceFilt)

/-- Construct `VacuumPageSweepPackage D` directly from face tensor presentations and
`FilteredBarEnd` associated-graded agreement on the active page face Hom. -/
def ofFaceFilteredBarEnd (D : DetectionGeometry G)
    (presentation : ∀ (a b : D.sewing.Tuple) (w : D.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 → D.pageSewing.FaceTensorPresentationAt a b w n)
    (faceBar : ∀ (a b : D.sewing.Tuple) (w : D.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (DC : DGCat k) (M : DC.RightModule) (L : DC.LeftModule)
        (Φ₁ Φ₂ : SweepAlgebra.FilteredBarEnd M L)
        (π : (DGCat.barTensor M L).H →ₗ[k]
          ((D.sewing.pageMarking.face w.1).C.Hom
            (DetectionPageSewing.pageEntry a w.1) (DetectionPageSewing.pageEntry b w.1)).H),
        Function.Surjective π ∧
        (∀ m, Φ₁.associatedGradedMapH m = Φ₂.associatedGradedMapH m) ∧
        (∀ ξ, π ((Φ₁.mapH - Φ₂.mapH) ξ) = D.pageSewing.faceEndDifference a b w n (π ξ))) :
    VacuumPageSweepPackage D :=
  ofPageLocalization D (D.pageLocalizationPackageOfFaceFilteredBarEnd presentation faceBar)

/-- **(a.1)** Width-zero comparison (Theorem 5.A) on `D.sewing`. -/
theorem widthZero_qi (V : VacuumPageSweepPackage D) : D.sewing.zeroIncl.QuasiIso :=
  V.sweep.widthZero_qi

/-- **(a.2)** Cleaved torus-pair comparison `H V(X) → H W^clv` (Node G.1 / Theorem 6.8). -/
theorem torus_to_clv (V : VacuumPageSweepPackage D) (j : ℕ) :
    D.sewing.toClv (D.sewing.eval.torusClass (D.sphere.cap 0) j) =
      DGCat.barClass D.sewing.N D.sewing.Kmod D.sewing.pt (D.sewing.torusN j)
        D.sewing.kO (D.sewing.torusN_closed j) D.sewing.kO_closed D.sewing.kO_deg :=
  V.sweep.torus_to_clv j

/-- **(a.3)** Page-bar compatibility of `DetectionPageSewing.marked_pair` with Theorem 5.A and
cleaved torus-class transport (X l.8164–8171): transporting the supported cap pair through
`D.pageSewing.refineCut` and `D.pageSewing.loc.pushBarTensor`, inverting `D.sewing.zeroIncl.mapH`
via `V.sweep.widthZero_qi`, and applying `vert ∘ proj0 ∘ zeroToW` produces the exact cleaved torus
class `DGCat.barClass D.sewing.N D.sewing.Kmod D.sewing.pt (D.sewing.torusN j) D.sewing.kO ...`. -/
theorem marked_pair_toClv (V : VacuumPageSweepPackage D) (j : ℕ) :
    (D.sewing.vert ∘ₗ D.sewing.proj0.mapH ∘ₗ D.sewing.zeroToW.mapH ∘ₗ
      (LinearEquiv.ofBijective D.sewing.zeroIncl.mapH V.sweep.widthZero_qi).symm.toLinearMap)
      (((D.pageSewing.loc.pushBarTensor D.pageSewing.posMap D.pageSewing.negMap).comp
        D.pageSewing.refineCut).mapH
        (D.sewing.eval.caps.pair _
          (CapLift.ofPolygonPairs D.sewing.eval j).transverse
          (CapLift.ofPolygonPairs D.sewing.eval j).lift)) =
      DGCat.barClass D.sewing.N D.sewing.Kmod D.sewing.pt (D.sewing.torusN j)
        D.sewing.kO (D.sewing.torusN_closed j) D.sewing.kO_closed D.sewing.kO_deg := by
  rw [D.pageSewing.marked_pair j]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hinv : (LinearEquiv.ofBijective D.sewing.zeroIncl.mapH V.sweep.widthZero_qi).symm
      (D.sewing.zeroIncl.mapH (D.sewing.torusZero j)) = D.sewing.torusZero j :=
    (LinearEquiv.ofBijective D.sewing.zeroIncl.mapH V.sweep.widthZero_qi).symm_apply_apply
      (D.sewing.torusZero j)
  rw [hinv]
  exact D.sewing.vert_torus j

/-- **(b.1)** Full faithfulness of `D.pageSewing.geometricQuotientComparison` on the triangulated
subcategory generated by tuple objects. -/
theorem comparisonBijective (V : VacuumPageSweepPackage D)
    {X Y : Strict.LowerWidth.completedQuotient D.pageSewing.denominatorCones}
    (hX : D.pageSewing.hullTupleQuotientObjects.triangEnvelope X)
    (hY : D.pageSewing.hullTupleQuotientObjects.triangEnvelope Y) :
    Function.Bijective (D.pageSewing.geometricQuotientComparison.map : (X ⟶ Y) →
      (D.pageSewing.geometricQuotientComparison.obj X ⟶
        D.pageSewing.geometricQuotientComparison.obj Y)) :=
  V.pageLoc.comparisonBijective hX hY

/-- **(b.2)** Isomorphism reflection of `D.pageSewing.geometricQuotientComparison` on the
triangulated subcategory generated by tuple objects. -/
theorem comparisonReflectsIso (V : VacuumPageSweepPackage D)
    {X Y : Strict.LowerWidth.completedQuotient D.pageSewing.denominatorCones}
    (hX : D.pageSewing.hullTupleQuotientObjects.triangEnvelope X)
    (hY : D.pageSewing.hullTupleQuotientObjects.triangEnvelope Y) (f : X ⟶ Y) :
    IsIso (D.pageSewing.geometricQuotientComparison.map f) ↔ IsIso f :=
  V.pageLoc.comparisonReflectsIso hX hY f

/-- **(b.3)** Universal noncommutative ring localization for the completed page quotient
endomorphism ring on every translated tuple `(b, r)`. -/
theorem pageEnd_universal_ring_localization (V : VacuumPageSweepPackage D)
    (b : D.sewing.Tuple) (r : ℤ)
    {T : Type*} [Ring T] (ψ : End (D.pageSewing.hullTuple b r) →+* T)
    (hUnit : ∀ d : SweepAlgebra.oneColorDenominators D.loops.atPin,
      IsUnit (ψ (D.pageSewing.denominatorArrow b r d))) :
    ∃! Ψ : End (D.pageSewing.pageQuotientFunctor.obj (D.pageSewing.hullTuple b r)) →+* T,
      ∀ x : End (D.pageSewing.hullTuple b r),
        Ψ (End.of (D.pageSewing.pageQuotientFunctor.map x.asHom)) = ψ x :=
  D.pageEnd_universal_ring_localization V.pageLoc b r ψ hUnit

/-- **(b.4)** Universal noncommutative ring localization for the geometric endomorphism ring on
every translated tuple `(b, r)`. -/
theorem pageGeometricEnd_universal_ring_localization (V : VacuumPageSweepPackage D)
    (b : D.sewing.Tuple) (r : ℤ)
    {T : Type*} [Ring T] (ψ : End (D.pageSewing.hullTuple b r) →+* T)
    (hUnit : ∀ d : SweepAlgebra.oneColorDenominators D.loops.atPin,
      IsUnit (ψ (D.pageSewing.denominatorArrow b r d))) :
    ∃! Ψ : End (D.pageSewing.loc.perverseFiniteFunctor.obj (D.pageSewing.hullTuple b r)) →+* T,
      ∀ x : End (D.pageSewing.hullTuple b r),
        Ψ (End.of (D.pageSewing.loc.perverseFiniteFunctor.map x.asHom)) = ψ x :=
  D.pageGeometricEnd_universal_ring_localization V.pageLoc b r ψ hUnit

/-- **(b.5)** Every admitted rational pin denominator acts invertibly on every page tuple. -/
theorem pinned_isUnit (V : VacuumPageSweepPackage D) (a : D.sewing.Tuple)
    (d : SweepAlgebra.oneColorDenominators D.loops.atPin) :
    IsUnit (D.pageSewing.coefficients a (algebraMap _ _ d.val)) := by
  have _ := V.pageLoc
  exact D.pageSewing.pinned a d

/-- **(c)** Finite-word pole exclusion on every finite set `W : Finset D.loops.Words`
over any Noetherian ring `R`, together with exact pin squared-trace matching
`D.loops.atPin w = (D.pin.ρ w.1 (D.loops.toExternalWord w).eval).val.trace ^ 2`
(X l.1998–2024, 2166–2219). -/
theorem basedPageLoops_finite_pole_exclusion (V : VacuumPageSweepPackage D)
    (R : Type) [CommRing R] [IsNoetherianRing R] (W : Finset D.loops.Words) :
    (∀ w : D.loops.Words,
      D.loops.atPin w = (D.pin.ρ w.1 (D.loops.toExternalWord w).eval).val.trace ^ 2) ∧
    ∃ s : Finset (Σ i, ExternalWord D.sphere.bars i),
      (∀ w ∈ W, (⟨w.1, D.loops.toExternalWord w⟩ : Σ i, ExternalWord D.sphere.bars i) ∈ s) ∧
      Algebra.adjoin R
        (Set.range fun j : s =>
          Characters.MatchedPoint.squareSymbol
            (Characters.MatchedCoordinateRing.universal D.sphere.bars R) R j.val.1 j.val.2) = ⊤ ∧
      ∀ (K' L : Type) [Field K'] [IsAlgClosed K'] [Field L] [IsAlgClosed L] [Algebra k L]
        (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
        (d : ℕ) (A : s → O⟦X⟧)
        (φ : Characters.MatchedCoordinateRing.ExternalAlgebra D.sphere.bars R →+* K'⸨X⸩),
        (∀ a, φ (algebraMap R _ a) =
          Characters.MatchedCoordinateRing.integralSeries O (PowerSeries.C (base a))) →
        (∀ j : s, φ (Characters.MatchedPoint.squareSymbol
            (Characters.MatchedCoordinateRing.universal D.sphere.bars R) R j.val.1 j.val.2) =
          Characters.MatchedCoordinateRing.integralSeries O (A j) /
            Characters.MatchedCoordinateRing.integralSeries O (PowerSeries.X ^ d)) →
        (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
        (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
          algebraMap k L (Characters.SL2.tr (D.pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
        (∀ j n, n < d → (A j).coeff n = 0) ∧
        (∀ w : D.loops.Words,
          φ (Characters.MatchedPoint.squareSymbol
            (Characters.MatchedCoordinateRing.universal D.sphere.bars R) R w.1
            (D.loops.toExternalWord w)) ∈
            (Characters.MatchedCoordinateRing.integralSeries O).range) ∧
        (∀ z : Characters.MatchedCoordinateRing.ExternalAlgebra D.sphere.bars R,
          φ z ∈ (Characters.MatchedCoordinateRing.integralSeries O).range) := by
  have _ := V.pinRealizable
  exact ⟨D.loops.atPin_eq_toExternalWord, D.basedPageLoops_finite_pole_exclusion R W⟩

/-- **Simultaneous compatibility theorem for `VacuumPageSweepPackage D`** (Deliverable 2):
certifies together:
- **(a)** Theorem 5.A (`D.sewing.zeroIncl.QuasiIso`), `toClv_torusClass`, and `marked_pair_toClv`,
- **(b)** full faithfulness and isomorphism reflection of
  `D.pageSewing.geometricQuotientComparison`, plus universal noncommutative ring localization of
  both completed-quotient and geometric endomorphism rings of `D.pageSewing`, and
- **(c)** finite-word pole exclusion on all `D.loops.Words` over any Noetherian ring
  `R` with pin squared-trace matching. -/
theorem simultaneous_compatibility (V : VacuumPageSweepPackage D) :
    (D.sewing.zeroIncl.QuasiIso ∧
      (∀ j : ℕ, D.sewing.toClv (D.sewing.eval.torusClass (D.sphere.cap 0) j) =
        DGCat.barClass D.sewing.N D.sewing.Kmod D.sewing.pt (D.sewing.torusN j)
          D.sewing.kO (D.sewing.torusN_closed j) D.sewing.kO_closed D.sewing.kO_deg) ∧
      (∀ j : ℕ,
        (D.sewing.vert ∘ₗ D.sewing.proj0.mapH ∘ₗ D.sewing.zeroToW.mapH ∘ₗ
          (LinearEquiv.ofBijective D.sewing.zeroIncl.mapH V.sweep.widthZero_qi).symm.toLinearMap)
          (((D.pageSewing.loc.pushBarTensor D.pageSewing.posMap D.pageSewing.negMap).comp
            D.pageSewing.refineCut).mapH
            (D.sewing.eval.caps.pair _
              (CapLift.ofPolygonPairs D.sewing.eval j).transverse
              (CapLift.ofPolygonPairs D.sewing.eval j).lift)) =
          DGCat.barClass D.sewing.N D.sewing.Kmod D.sewing.pt (D.sewing.torusN j)
            D.sewing.kO (D.sewing.torusN_closed j) D.sewing.kO_closed D.sewing.kO_deg)) ∧
    ((∀ {X Y : Strict.LowerWidth.completedQuotient D.pageSewing.denominatorCones},
        D.pageSewing.hullTupleQuotientObjects.triangEnvelope X →
        D.pageSewing.hullTupleQuotientObjects.triangEnvelope Y →
          Function.Bijective (D.pageSewing.geometricQuotientComparison.map : (X ⟶ Y) →
            (D.pageSewing.geometricQuotientComparison.obj X ⟶
              D.pageSewing.geometricQuotientComparison.obj Y))) ∧
      (∀ (b : D.sewing.Tuple) (r : ℤ) (T : Type) [Ring T]
        (ψ : End (D.pageSewing.hullTuple b r) →+* T),
        (∀ d : SweepAlgebra.oneColorDenominators D.loops.atPin,
          IsUnit (ψ (D.pageSewing.denominatorArrow b r d))) →
        (∃! Ψ : End (D.pageSewing.pageQuotientFunctor.obj (D.pageSewing.hullTuple b r)) →+* T,
          ∀ x : End (D.pageSewing.hullTuple b r),
            Ψ (End.of (D.pageSewing.pageQuotientFunctor.map x.asHom)) = ψ x) ∧
        (∃! Ψ : End (D.pageSewing.loc.perverseFiniteFunctor.obj
            (D.pageSewing.hullTuple b r)) →+* T,
          ∀ x : End (D.pageSewing.hullTuple b r),
            Ψ (End.of (D.pageSewing.loc.perverseFiniteFunctor.map x.asHom)) = ψ x))) ∧
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R] (W : Finset D.loops.Words),
      (∀ w : D.loops.Words,
        D.loops.atPin w = (D.pin.ρ w.1 (D.loops.toExternalWord w).eval).val.trace ^ 2) ∧
      ∃ s : Finset (Σ i, ExternalWord D.sphere.bars i),
        (∀ w ∈ W, (⟨w.1, D.loops.toExternalWord w⟩ : Σ i, ExternalWord D.sphere.bars i) ∈ s) ∧
        Algebra.adjoin R
          (Set.range fun j : s =>
            Characters.MatchedPoint.squareSymbol
              (Characters.MatchedCoordinateRing.universal D.sphere.bars R) R j.val.1 j.val.2) =
            ⊤ ∧
        ∀ (K' L : Type) [Field K'] [IsAlgClosed K'] [Field L] [IsAlgClosed L] [Algebra k L]
          (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
          (d : ℕ) (A : s → O⟦X⟧)
          (φ : Characters.MatchedCoordinateRing.ExternalAlgebra D.sphere.bars R →+* K'⸨X⸩),
          (∀ a, φ (algebraMap R _ a) =
            Characters.MatchedCoordinateRing.integralSeries O (PowerSeries.C (base a))) →
          (∀ j : s, φ (Characters.MatchedPoint.squareSymbol
              (Characters.MatchedCoordinateRing.universal D.sphere.bars R) R j.val.1 j.val.2) =
            Characters.MatchedCoordinateRing.integralSeries O (A j) /
              Characters.MatchedCoordinateRing.integralSeries O (PowerSeries.X ^ d)) →
          (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
          (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
            algebraMap k L (Characters.SL2.tr (D.pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
          (∀ j n, n < d → (A j).coeff n = 0) ∧
          (∀ w : D.loops.Words,
            φ (Characters.MatchedPoint.squareSymbol
              (Characters.MatchedCoordinateRing.universal D.sphere.bars R) R w.1
              (D.loops.toExternalWord w)) ∈
              (Characters.MatchedCoordinateRing.integralSeries O).range) ∧
          (∀ z : Characters.MatchedCoordinateRing.ExternalAlgebra D.sphere.bars R,
            φ z ∈ (Characters.MatchedCoordinateRing.integralSeries O).range)) :=
  ⟨⟨V.widthZero_qi, V.torus_to_clv, V.marked_pair_toClv⟩,
    ⟨fun hX hY => V.comparisonBijective hX hY,
      fun b r _ _ ψ hUnit =>
        ⟨V.pageEnd_universal_ring_localization b r ψ hUnit,
         V.pageGeometricEnd_universal_ring_localization b r ψ hUnit⟩⟩,
    fun R _ _ W => V.basedPageLoops_finite_pole_exclusion R W⟩

end VacuumPageSweepPackage

/-- Assemble `VacuumPageSweepPackage` directly on the `DetectionGeometry` underlying any
`AssembledDetectionInputs`. -/
def AssembledDetectionInputs.toVacuumPageSweepPackage.{u, v, w, w', w''}
    (A : AssembledDetectionInputs.{u, v, w, w', w''}) :
    VacuumPageSweepPackage A.toSetup.toDetectionGeometry :=
  VacuumPageSweepPackage.ofPageLocalization A.toSetup.toDetectionGeometry
    A.toPageLocalizationPackage

end VacuumPageSweepPackageSection

/-! ## Section 4: Sweep-width to `VacuumSewing.thm_5A` + `PageLocalizationPackage` combined
constructor (without `S.signedWidthTests`) -/

section WidthRegularizationPageBridge

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}

namespace VacuumSewing

/-- Width-regularization leading-unit witnesses at all occupied positive width tuples of
`S.initialSewing`, parameterized by page sweep theories `B` (avoiding `S.signedWidthTests`,
F l.2805–2933, X l.2034–2035, 2221–2245). -/
abbrev WidthRegularizationTests (S : VacuumSewing G K pin)
    (B : ∀ j, SweepTheory k (S.pageMarking.face j) (S.pageMarking.geometry j)) : Prop :=
  ∀ n (a : S.initialSewing.localized.Obj), S.initialSewing.widthIndex a = n + 1 →
    ∃ (site : S.initialSewing.WidthSite)
      (V : S.initialSewing.GeometricWidthQuotient n)
      (symbols : DGCat k)
      (ρ : DGCat.DGFunctor symbols V.target.cohomologyCategory)
      (hρ : DGCat.RelativeString.DisjointVertices symbols),
      0 < S.initialSewing.widthTuple a site ∧
      Function.Surjective ρ.obj ∧
      ∃ (A : ∀ i : ℕ, (Fin (i + 1) → symbols.Obj) → CommRingCat.{0})
        (_ : ∀ i s, Module (A i s) (MarkedInitialSewing.fixedStringClasses V ρ hρ s)),
        ∀ i (s : Fin (i + 1) → symbols.Obj) (x : (S.initialSewing.tupleStage (n + 1)).Obj),
          ρ.obj (s (Fin.last i)) = V.projection.obj x →
          S.initialSewing.widthIndex x.val = n + 1 →
          ∃ (faces : MarkedInitialSewing.SignedFourFaces S.sweeps B x.val (A i s))
            (W : MarkedInitialSewing.WidthRegLeadingWitness (S := S.initialSewing)
              x.val site (A i s) S.sweeps B faces),
            W.lowerIdeal (S.initialSewing.widthTuple x.val site - 2) ≤
              SweepAlgebra.nilScalarIdeal (A i s)
                (ModuleCat.of (A i s) (MarkedInitialSewing.fixedStringClasses V ρ hρ s)) ∧
            (∀ r ∈ faces.exterior.ideal,
              ∀ z : MarkedInitialSewing.fixedStringClasses V ρ hρ s,
                ∃ d : ℕ, r ^ d • z = 0) ∧
            (∀ j, ∀ r ∈ (faces.page j).ideal,
              ∀ z : MarkedInitialSewing.fixedStringClasses V ρ hρ s,
                ∃ d : ℕ, r ^ d • z = 0) ∧
            (∀ q ∈ Module.support (A i s)
                (ModuleCat.of (A i s) (MarkedInitialSewing.fixedStringClasses V ρ hρ s)),
              faces.exterior.ideal ≤ q.asIdeal →
              (∀ j, (faces.page j).ideal ≤ q.asIdeal) →
              Nonempty (Characters.MatchedCoordinateRing.PinSeriesReading pin.toMatchedPinData
                (faces.collar site) q.asIdeal))

/-- The cleaved torus-transport map `H V(X) → H W^clv` constructed directly from any proof
`h5A : S.zeroIncl.QuasiIso` without touching `S.signedWidthTests` (X l.8162–8165). -/
def toClvOfQuasiIso (S : VacuumSewing G K pin) (h5A : S.zeroIncl.QuasiIso) :
    S.eval.V.H →ₗ[k] S.Wclv.H :=
  S.vert ∘ₗ S.proj0.mapH ∘ₗ S.zeroToW.mapH ∘ₗ
    (LinearEquiv.ofBijective S.zeroIncl.mapH h5A).symm.toLinearMap ∘ₗ S.toIni.mapH

/-- Torus-class transport along `S.toClvOfQuasiIso h5A`, proved directly from `S.torus_width_zero`
and `S.vert_torus` without using `S.signedWidthTests` (X l.8162–8171). -/
theorem toClvOfQuasiIso_torusClass (S : VacuumSewing G K pin) (h5A : S.zeroIncl.QuasiIso) (j : ℕ) :
    S.toClvOfQuasiIso h5A (S.eval.torusClass (K.cap 0) j) =
      DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j)
        S.kO_closed S.kO_deg := by
  have h : (LinearEquiv.ofBijective S.zeroIncl.mapH h5A).symm
      (S.toIni.mapH (S.eval.torusClass (K.cap 0) j)) = S.torusZero j := by
    rw [LinearEquiv.symm_apply_eq]
    exact (S.torus_width_zero j).symm
  simp only [toClvOfQuasiIso, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h]
  exact S.vert_torus j

/-- Page-bar marked-pair transport along any `h5A : S.zeroIncl.QuasiIso` without using
`S.signedWidthTests` (X l.8164–8171). -/
theorem toClvOfQuasiIso_marked_pair (S : VacuumSewing G K pin)
    {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
    (C : DetectionPageSewing S loops lifts) (h5A : S.zeroIncl.QuasiIso) (j : ℕ) :
    (S.vert ∘ₗ S.proj0.mapH ∘ₗ S.zeroToW.mapH ∘ₗ
      (LinearEquiv.ofBijective S.zeroIncl.mapH h5A).symm.toLinearMap)
      (((C.loc.pushBarTensor C.posMap C.negMap).comp C.refineCut).mapH
        (S.eval.caps.pair _ (lifts j).transverse (lifts j).lift)) =
      DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j)
        S.kO_closed S.kO_deg := by
  rw [C.marked_pair j]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hinv : (LinearEquiv.ofBijective S.zeroIncl.mapH h5A).symm
      (S.zeroIncl.mapH (S.torusZero j)) = S.torusZero j :=
    (LinearEquiv.ofBijective S.zeroIncl.mapH h5A).symm_apply_apply (S.torusZero j)
  rw [hinv]
  exact S.vert_torus j

/-- By proof irrelevance of `S.zeroIncl.QuasiIso`, `S.toClvOfQuasiIso h5A` agrees definitionally
with the canonical map `S.toClv`. -/
theorem toClvOfQuasiIso_eq_toClv (S : VacuumSewing G K pin) (h5A : S.zeroIncl.QuasiIso) :
    S.toClvOfQuasiIso h5A = S.toClv := rfl

/-- **Combined sweep-width + page-localization transport package** on a `DetectionPageSewing`
(Deliverable 3; F l.2805–2933, 3061–3179, X l.2023–2038, 2221–2245, 8162–8171):
jointly delivers `widthZeroQuasiIso : S.zeroIncl.QuasiIso` (discharged purely from
`WidthRegularizationTests S C.sweeps` without using `S.signedWidthTests`),
`pageLoc : DetectionPageSewing.PageLocalizationPackage C`, and exact cleaved torus-class and
marked-pair transport along `S.toClvOfQuasiIso widthZeroQuasiIso`. -/
structure WidthRegPageSweepPackage {S : VacuumSewing G K pin}
    {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
    (C : DetectionPageSewing S loops lifts) where
  /-- Width-zero quasi-isomorphism (Theorem 5.A), independent of `S.signedWidthTests`. -/
  widthZeroQuasiIso : S.zeroIncl.QuasiIso
  /-- Complete triangulated page localization and quotient comparison package on `C`. -/
  pageLoc : DetectionPageSewing.PageLocalizationPackage C
  /-- Cleaved torus-class transport along `S.toClvOfQuasiIso widthZeroQuasiIso`. -/
  torusToClv : ∀ j : ℕ,
    S.toClvOfQuasiIso widthZeroQuasiIso (S.eval.torusClass (K.cap 0) j) =
      DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j) S.kO_closed S.kO_deg
  /-- Marked page-bar cap-pair transport along `widthZeroQuasiIso`. -/
  markedPairToClv : ∀ j : ℕ,
    (S.vert ∘ₗ S.proj0.mapH ∘ₗ S.zeroToW.mapH ∘ₗ
      (LinearEquiv.ofBijective S.zeroIncl.mapH widthZeroQuasiIso).symm.toLinearMap)
      (((C.loc.pushBarTensor C.posMap C.negMap).comp C.refineCut).mapH
        (S.eval.caps.pair _ (lifts j).transverse (lifts j).lift)) =
      DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j) S.kO_closed S.kO_deg

namespace WidthRegPageSweepPackage

variable {S : VacuumSewing G K pin} {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}

/-- Combined constructor from `S.WidthRegularizationTests C.sweeps` and `PageEndComparison` on all
translated tuples (without relying on `S.signedWidthTests`). -/
def ofPageEndComparison (C : DetectionPageSewing S loops lifts)
    (tests : S.WidthRegularizationTests C.sweeps)
    (hEnd : ∀ (b : S.Tuple) (r : ℤ), C.PageEndComparison b r) :
    WidthRegPageSweepPackage C :=
  let h5A : S.zeroIncl.QuasiIso :=
    MarkedInitialSewing.zeroIncl_quasiIso_of_widthRegularization S.sweeps C.sweeps tests
  { widthZeroQuasiIso := h5A
    pageLoc := DetectionPageSewing.PageLocalizationPackage.ofPageEndComparison C hEnd
    torusToClv := S.toClvOfQuasiIso_torusClass h5A
    markedPairToClv := S.toClvOfQuasiIso_marked_pair C h5A }

/-- Combined constructor from `S.WidthRegularizationTests C.sweeps` and strict `LengthFiltration`
lowering of `ordinaryEndDifference` on non-contractible loops (without relying on
`S.signedWidthTests`). -/
def ofLengthFiltration (C : DetectionPageSewing S loops lifts)
    (tests : S.WidthRegularizationTests C.sweeps)
    (filt : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : SweepAlgebra.LengthFiltration (R := k) (C.ordinary.Hom (C.tuple a) (C.tuple b)).H,
        (∀ x ∈ F.piece 0, C.ordinaryEndDifference a b (X (w, n)) x = 0) ∧
        (∀ m x, x ∈ F.piece (m + 1) →
          C.ordinaryEndDifference a b (X (w, n)) x ∈ F.piece m)) :
    WidthRegPageSweepPackage C :=
  ofPageEndComparison C tests fun b r =>
    C.pageEndComparison_of_lengthFiltration b r (fun a => filt a b)

/-- Combined constructor from `S.WidthRegularizationTests C.sweeps`, face tensor presentations, and
strict `LengthFiltration` lowering of `faceEndDifference` on non-contractible loops (without
relying on `S.signedWidthTests`). -/
def ofFaceLengthFiltration (C : DetectionPageSewing S loops lifts)
    (tests : S.WidthRegularizationTests C.sweeps)
    (presentation : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      C.FaceTensorPresentationAt a b w n)
    (faceFilt : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : SweepAlgebra.LengthFiltration (R := k)
          ((S.pageMarking.face w.1).C.Hom
            (DetectionPageSewing.pageEntry a w.1) (DetectionPageSewing.pageEntry b w.1)).H,
        (∀ y ∈ F.piece 0, C.faceEndDifference a b w n y = 0) ∧
        (∀ m y, y ∈ F.piece (m + 1) → C.faceEndDifference a b w n y ∈ F.piece m)) :
    WidthRegPageSweepPackage C :=
  ofPageEndComparison C tests fun b r =>
    C.pageEndComparison_of_face_lengthFiltration b r (fun a => presentation a b)
      (fun a => faceFilt a b)

/-- Combined constructor from `S.WidthRegularizationTests C.sweeps`, face tensor presentations, and
`FilteredBarEnd` associated-graded agreement on the active page face Hom (without relying on
`S.signedWidthTests`). -/
def ofFaceFilteredBarEnd (C : DetectionPageSewing S loops lifts)
    (tests : S.WidthRegularizationTests C.sweeps)
    (presentation : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      C.FaceTensorPresentationAt a b w n)
    (faceBar : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (DC : DGCat k) (M : DC.RightModule) (L : DC.LeftModule)
        (Φ₁ Φ₂ : SweepAlgebra.FilteredBarEnd M L)
        (π : (DGCat.barTensor M L).H →ₗ[k]
          ((S.pageMarking.face w.1).C.Hom
            (DetectionPageSewing.pageEntry a w.1) (DetectionPageSewing.pageEntry b w.1)).H),
        Function.Surjective π ∧
        (∀ m, Φ₁.associatedGradedMapH m = Φ₂.associatedGradedMapH m) ∧
        (∀ ξ, π ((Φ₁.mapH - Φ₂.mapH) ξ) = C.faceEndDifference a b w n (π ξ))) :
    WidthRegPageSweepPackage C :=
  ofPageEndComparison C tests fun b r =>
    C.pageEndComparison_of_face_filteredBarEnd b r (fun a => presentation a b)
      (fun a => faceBar a b)

end WidthRegPageSweepPackage

/-- **Upgraded Theorem 5.A + `PageLocalizationPackage` + cleaved torus-class transport discharged
jointly from `WidthRegularization` and bar-length filtration lowering**
(Deliverable 3; F l.2805–2933, 3061–3179, X l.2023–2038, 2221–2245, 8162–8171):
upgrades `VacuumSewing.thm_5A_and_toClv_of_widthRegularization` using the page sweep theories
`C.sweeps` carried by `C : DetectionPageSewing S loops lifts` (without relying on
`S.signedWidthTests`), jointly delivering `h5A : S.zeroIncl.QuasiIso`,
`Nonempty (PageLocalizationPackage C)`, and cleaved torus-class + marked-pair transport. -/
theorem thm_5A_pageLocalization_and_toClv_of_widthRegularization (S : VacuumSewing G K pin)
    {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
    (C : DetectionPageSewing S loops lifts)
    (tests : S.WidthRegularizationTests C.sweeps)
    (filt : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : SweepAlgebra.LengthFiltration (R := k) (C.ordinary.Hom (C.tuple a) (C.tuple b)).H,
        (∀ x ∈ F.piece 0, C.ordinaryEndDifference a b (X (w, n)) x = 0) ∧
        (∀ m x, x ∈ F.piece (m + 1) →
          C.ordinaryEndDifference a b (X (w, n)) x ∈ F.piece m)) :
    ∃ h5A : S.zeroIncl.QuasiIso,
      Nonempty (DetectionPageSewing.PageLocalizationPackage C) ∧
      (∀ j : ℕ,
        S.toClvOfQuasiIso h5A (S.eval.torusClass (K.cap 0) j) =
          DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j)
            S.kO_closed S.kO_deg) ∧
      (∀ j : ℕ,
        (S.vert ∘ₗ S.proj0.mapH ∘ₗ S.zeroToW.mapH ∘ₗ
          (LinearEquiv.ofBijective S.zeroIncl.mapH h5A).symm.toLinearMap)
          (((C.loc.pushBarTensor C.posMap C.negMap).comp C.refineCut).mapH
            (S.eval.caps.pair _ (lifts j).transverse (lifts j).lift)) =
          DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j)
            S.kO_closed S.kO_deg) :=
  let pkg := WidthRegPageSweepPackage.ofLengthFiltration C tests filt
  ⟨pkg.widthZeroQuasiIso, ⟨pkg.pageLoc⟩, pkg.torusToClv, pkg.markedPairToClv⟩

/-- Face-slot filtration variant of `thm_5A_pageLocalization_and_toClv_of_widthRegularization`,
jointly discharging `S.zeroIncl.QuasiIso`, `PageLocalizationPackage C`, and cleaved torus-class +
marked-pair transport from `WidthRegularizationTests S C.sweeps` and face-slot bar-length
filtration lowering (without relying on `S.signedWidthTests`). -/
theorem thm_5A_pageLocalization_and_toClv_of_widthRegularization_face (S : VacuumSewing G K pin)
    {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
    (C : DetectionPageSewing S loops lifts)
    (tests : S.WidthRegularizationTests C.sweeps)
    (presentation : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      C.FaceTensorPresentationAt a b w n)
    (faceFilt : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : SweepAlgebra.LengthFiltration (R := k)
          ((S.pageMarking.face w.1).C.Hom
            (DetectionPageSewing.pageEntry a w.1) (DetectionPageSewing.pageEntry b w.1)).H,
        (∀ y ∈ F.piece 0, C.faceEndDifference a b w n y = 0) ∧
        (∀ m y, y ∈ F.piece (m + 1) → C.faceEndDifference a b w n y ∈ F.piece m)) :
    ∃ h5A : S.zeroIncl.QuasiIso,
      Nonempty (DetectionPageSewing.PageLocalizationPackage C) ∧
      (∀ j : ℕ,
        S.toClvOfQuasiIso h5A (S.eval.torusClass (K.cap 0) j) =
          DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j)
            S.kO_closed S.kO_deg) ∧
      (∀ j : ℕ,
        (S.vert ∘ₗ S.proj0.mapH ∘ₗ S.zeroToW.mapH ∘ₗ
          (LinearEquiv.ofBijective S.zeroIncl.mapH h5A).symm.toLinearMap)
          (((C.loc.pushBarTensor C.posMap C.negMap).comp C.refineCut).mapH
            (S.eval.caps.pair _ (lifts j).transverse (lifts j).lift)) =
          DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j)
            S.kO_closed S.kO_deg) :=
  let pkg := WidthRegPageSweepPackage.ofFaceLengthFiltration C tests presentation faceFilt
  ⟨pkg.widthZeroQuasiIso, ⟨pkg.pageLoc⟩, pkg.torusToClv, pkg.markedPairToClv⟩

/-- Construct `VacuumSewingSweepPackage S` using `WidthRegularizationTests S B` to discharge
`widthZero_qi` and `torus_to_clv` directly (without invoking `S.thm_5A` in the proof of
`widthZero_qi`). -/
def sweepPackageOfWidthRegularization (S : VacuumSewing G K pin)
    (B : ∀ j, SweepTheory k (S.pageMarking.face j) (S.pageMarking.geometry j))
    (tests : S.WidthRegularizationTests B) :
    VacuumSewingSweepPackage S :=
  let h5A : S.zeroIncl.QuasiIso :=
    MarkedInitialSewing.zeroIncl_quasiIso_of_widthRegularization S.sweeps B tests
  { vacTrace := S.sweeps.vacRankTwoTrace
    paired_eq_vacuumCoeff := S.sweeps.vacRankTwoTrace_pairedTrace_val
    winiFiltration := SweepAlgebra.barCohomologyFiltration S.initialSewing.pos S.initialSewing.neg
    wclvFiltration := SweepAlgebra.barCohomologyFiltration S.N S.Kmod
    jointTest_mem_pin := pin.jointTest_mem
    two_isUnit := isUnit_iff_ne_zero.mpr (by norm_num)
    widthZero_qi := h5A
    torus_to_clv := S.toClvOfQuasiIso_torusClass h5A }

end VacuumSewing

namespace DetectionGeometry

/-- Assemble `VacuumPageSweepPackage D` directly from width regularization on `D.pageSewing.sweeps`
and strict `LengthFiltration` lowering of `ordinaryEndDifference` on non-contractible loops
(discharging Theorem 5.A without relying on `D.sewing.signedWidthTests`). -/
def vacuumPageSweepPackageOfWidthRegularization (D : DetectionGeometry G)
    (tests : D.sewing.WidthRegularizationTests D.pageSewing.sweeps)
    (filt : ∀ (a b : D.sewing.Tuple) (w : D.loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : SweepAlgebra.LengthFiltration (R := k)
          (D.pageSewing.ordinary.Hom (D.pageSewing.tuple a) (D.pageSewing.tuple b)).H,
        (∀ x ∈ F.piece 0, D.pageSewing.ordinaryEndDifference a b (X (w, n)) x = 0) ∧
        (∀ m x, x ∈ F.piece (m + 1) →
          D.pageSewing.ordinaryEndDifference a b (X (w, n)) x ∈ F.piece m)) :
    VacuumPageSweepPackage D where
  sweep := D.sewing.sweepPackageOfWidthRegularization D.pageSewing.sweeps tests
  pageLoc := D.pageLocalizationPackageOfLengthFiltration filt
  pinRealizable := D.pin_realizable

/-- Assemble `VacuumPageSweepPackage D` directly from width regularization on `D.pageSewing.sweeps`,
face tensor presentations, and strict `LengthFiltration` lowering of `faceEndDifference` on
non-contractible loops (discharging Theorem 5.A without relying on `D.sewing.signedWidthTests`). -/
def vacuumPageSweepPackageOfWidthRegularizationFace (D : DetectionGeometry G)
    (tests : D.sewing.WidthRegularizationTests D.pageSewing.sweeps)
    (presentation : ∀ (a b : D.sewing.Tuple) (w : D.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 → D.pageSewing.FaceTensorPresentationAt a b w n)
    (faceFilt : ∀ (a b : D.sewing.Tuple) (w : D.loops.Words) (n : ℤ),
      KnotBar.pathClass w.2.val ≠ 1 →
      ∃ F : SweepAlgebra.LengthFiltration (R := k)
          ((D.sewing.pageMarking.face w.1).C.Hom
            (DetectionPageSewing.pageEntry a w.1) (DetectionPageSewing.pageEntry b w.1)).H,
        (∀ y ∈ F.piece 0, D.pageSewing.faceEndDifference a b w n y = 0) ∧
        (∀ m y, y ∈ F.piece (m + 1) → D.pageSewing.faceEndDifference a b w n y ∈ F.piece m)) :
    VacuumPageSweepPackage D where
  sweep := D.sewing.sweepPackageOfWidthRegularization D.pageSewing.sweeps tests
  pageLoc := D.pageLocalizationPackageOfFaceLengthFiltration presentation faceFilt
  pinRealizable := D.pin_realizable

end DetectionGeometry

end WidthRegularizationPageBridge

end ExoticS4
