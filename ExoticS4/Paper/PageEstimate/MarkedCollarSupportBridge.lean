/-
Paper X, Sections 11.1–11.6 & Section 13 (nodes IV.1–IV.8, IV.9, IV.12):
Reflected three-annulus marked collar (`MarkedPageCollar`), cap-coend normalized adjunction
(`CapCoend`, `HoopCap`), good homological upper truncations (`UpperTruncation`), and
surgery-cube support inputs (`CubeSupportInputs`) connected to `PageTestModel`,
`CellResolution`, `CubePageEstimateData`, `PageEstimate`, and conditional Theorems
X:11.1 / X:11.1_f / X:13.1 (`scalFin_injective`).
-/
import ExoticS4.Paper.DetectionAssemblyWiring
import ExoticS4.Paper.PageEstimate.HoopCap
import ExoticS4.Paper.PageEstimate.Results

/-!
# Marked-Collar, Cap-Coend, Collar-Cap, and Upper-Truncation Assembly for C11 Page Estimates

This module connects the reflected collar and cap-coend constructions of
`ExoticS4/Paper/PageEstimate/{CapCoend,HoopCap,MarkedCollar,MarkedCollarTest,UpperTruncation,
TestModel,SupportDerivation}.lean` to `PageSupportAssembly` (`CubeSupportInputs`,
`PageTestModel.ofCubeSupportInputs`) and `DetectionAssemblyWiring` (`CubePageEstimateData`,
`CubeDetectionInputs`, `DetectionSetup`). All detection conclusions are **conditional** on the
supplied collar and page-estimate input structures:

1. **Reflected cap-coend and collar-saddle transport (`CollarCapAdjunction`)**:
   packages `MarkedPageCollar`, `Strict.NormalizedAdjunction`, `capCoendComparison`
   (`capCoendComparison_quasiIso`, `capCoendComparison_pair`), `hoopCapMap_mate`, and
   `vacuumHomComparison_barPair_movie` to transport reflected cap actions, length-zero bar
   pairings, collar-saddle actions, and simple-retract lower bounds
   (`MarkedPageCollar.simple_cohGE`)
   onto arbitrary right test modules `N : R.RightModule` and their homological upper
   truncations `N.upperTruncation hR n`.
2. **Truncation-compatible `PageTestModel`, `CellResolution`, & `CubePageEstimateData` assembly
   (`CollarCubePageData`, `CollarCubePagePackage`)**:
   connects `MarkedPageCollar` + `CollarCapAdjunction` + `UpperTruncation` + `CubeSupportInputs`
   to `PageTestModel.ofCubeSupportInputs` and `CubePageEstimateData`, builds direct
   `PageTestModel` constructors from parallel-collar and cap-coend `IntersectionSupport` on
   nonpositive homological truncations, upgrades `CellResolution` across reflected collar and
   cap-coend retracts, and derives `PageTestModel.relative_bound` and `CellResolution` bounds.
3. **Conditional C11 theorems given `CollarCubePagePackage` or `CollarDetectionInputs`**:
   proves `PageEstimate.thm_11_1` (**Theorem X:11.1**), `localized_page_estimate`
   (**Theorem X:11.1_f**), `PageEstimate.thm_13_1` (**Theorem X:13.1**), and `scalFin_injective`
   given `CollarCubePagePackage` via `CubeSupportInputs` and directly from
   `MarkedPageCollar.simple_cohGE` (and `CollarCapAdjunction.simple_cohGE`) on homological
   truncations, and passes `CollarDetectionInputs` into `CubeDetectionInputs` and `DetectionSetup`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4

/-! ## Section 1: Reflected cap-coend and collar-saddle transport (`CollarCapAdjunction`) -/

namespace PageCalculation

open DGCat Strict
open scoped TensorProduct

section GeneralCapCoend

variable {k : Type} [Field k] {D P Q : DGCat k}

/-- A linear map on cohomology that preserves every `(h, q)` bidegree preserves every
diagonal `δ`-degree `Hδ d`. -/
theorem map_mem_Hδ_of_map_Hdeg {A B : GComplex k} (f : A.H →ₗ[k] B.H)
    (hf : ∀ h q ξ, ξ ∈ A.Hdeg h q → f ξ ∈ B.Hdeg h q)
    {d : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hδ d) : f ξ ∈ B.Hδ d :=
  Submodule.iSup_induction _ (motive := fun x => f x ∈ B.Hδ d) hξ
    (fun h x hx => Submodule.mem_iSup_of_mem h (hf h (d - h) x hx))
    (by simp) (fun _ _ hx hy => by rw [map_add]; exact add_mem hx hy)

/-- The target-restricted cap bimodule `((capBank i).restrictTarget r).left x` agrees strictly
as a left `Q`-module with `vacuumHom (r.comp i) x`. -/
def capBankRestrictLeftEquiv (i : D.DGFunctor P) (r : Q.DGFunctor D) (x : P.Obj) :
    (((capBank i).restrictTarget r).left x).Hom (vacuumHom (r.comp i) x) where
  app _ := GComplex.Hom.id _
  natural _ _ _ _ := rfl

/-- Left `Q`-module comparison from the cap coend `(capCoend i j).left x` to the reflected
vacuum Hom `vacuumHom (r.comp i) x`, induced by `capCoendComparison i adj` (X l.6822–6831). -/
def capCoendToVacuumHom (i : D.DGFunctor P) {j : D.DGFunctor Q} {r : Q.DGFunctor D}
    (adj : NormalizedAdjunction j r) (x : P.Obj) :
    ((capCoend i j).left x).Hom (vacuumHom (r.comp i) x) :=
  (capBankRestrictLeftEquiv i r x).comp ((capCoendComparison i adj).left x)

/-- Componentwise, `capCoendToVacuumHom i adj x` at `y` is `(capCoendComparison i adj).app x y`. -/
theorem capCoendToVacuumHom_app (i : D.DGFunctor P) {j : D.DGFunctor Q} {r : Q.DGFunctor D}
    (adj : NormalizedAdjunction j r) (x : P.Obj) (y : Q.Obj) :
    (capCoendToVacuumHom i adj x).app y = (capCoendComparison i adj).app x y := by
  refine GComplex.Hom.ext (LinearMap.ext fun _ => rfl)

/-- The cap-coend to vacuum-Hom comparison is an objectwise quasi-isomorphism
(`capCoendComparison_quasiIso`, X l.6822–6825). -/
theorem capCoendToVacuumHom_quasiIso (i : D.DGFunctor P) {j : D.DGFunctor Q}
    {r : Q.DGFunctor D} (adj : NormalizedAdjunction j r) (x : P.Obj) (y : Q.Obj) :
    ((capCoendToVacuumHom i adj x).app y).QuasiIso := by
  rw [capCoendToVacuumHom_app]
  exact capCoendComparison_quasiIso i adj x y

/-- Testing `capCoendToVacuumHom` against any right `Q`-module `N` is a quasi-isomorphism. -/
theorem capCoendToVacuumHom_barMap_quasiIso (i : D.DGFunctor P) {j : D.DGFunctor Q}
    {r : Q.DGFunctor D} (adj : NormalizedAdjunction j r) (x : P.Obj) (N : Q.RightModule) :
    (DGCat.barMap N (capCoendToVacuumHom i adj x)).QuasiIso :=
  DGCat.barMap_quasiIso N _ (capCoendToVacuumHom_quasiIso i adj x)

/-- Testing `capCoendToVacuumHom` against any good upper truncation `N.upperTruncation hQ n`
is a quasi-isomorphism. -/
theorem capCoendToVacuumHom_barMap_truncation_quasiIso (i : D.DGFunctor P) {j : D.DGFunctor Q}
    {r : Q.DGFunctor D} (adj : NormalizedAdjunction j r) (x : P.Obj)
    (hQ : Q.NonpositiveHomological) (N : Q.RightModule) (n : ℤ) :
    (DGCat.barMap (N.upperTruncation hQ n) (capCoendToVacuumHom i adj x)).QuasiIso :=
  capCoendToVacuumHom_barMap_quasiIso i adj x (N.upperTruncation hQ n)

/-- Length-zero bar-pair formula for `capCoendToVacuumHom` via `capCoendComparison_pair`
(X l.6822–6831, l.6860–6866). -/
theorem capCoendToVacuumHom_pair (i : D.DGFunctor P) {j : D.DGFunctor Q} {r : Q.DGFunctor D}
    (adj : NormalizedAdjunction j r) (x : P.Obj) (y : Q.Obj) (a : D.Obj)
    (g : (Q.Hom (j.obj a) y).V) (f : (P.Hom x (i.obj a)).V) :
    ((capCoendToVacuumHom i adj x).app y).f
        ((barPair ((Bimodule.ofFunctor j).right y) ((capBank i).left x) a).f (g ⊗ₜ[k] f)) =
      P.compL x (i.obj a) (i.obj (r.obj y))
        ((i.map a (r.obj y)).f ((adj.mateKernel.app a y).f g)) f :=
  capCoendComparison_pair i adj x y a g f

/-- Collar-saddle action transport via `hoopCapMap_mate`: under `capCoendToVacuumHom`, the cap
action of a closed degree-`(0, 0)` saddle `s : y' → y` becomes the reflected left `Q`-module
action of `s` on `vacuumHom (r.comp i) x` (X l.6822–6831, F l.251–274). -/
theorem capCoendToVacuumHom_hoopCapMap (i : D.DGFunctor P) {j : D.DGFunctor Q}
    {r : Q.DGFunctor D} (adj : NormalizedAdjunction j r) (x : P.Obj)
    {y' y : Q.Obj} (s : (Q.Hom y' y).V) (closed : (Q.Hom y' y).d s = 0)
    (degree : s ∈ (Q.Hom y' y).deg 0 0)
    (z : ((capBank i).tensorObj (.ofFunctor j) x y').V) :
    ((capCoendToVacuumHom i adj x).app y).f ((hoopCapMap i j x s closed degree).f z) =
      (vacuumHom (r.comp i) x).actL y' y s (((capCoendToVacuumHom i adj x).app y').f z) :=
  hoopCapMap_mate i adj x s closed degree z

/-- On cohomology, `capCoendComparison i adj` intertwines `(hoopCapMap i j x s ...).mapH`
with the left `Q`-module action of `s` on `vacuumHom (r.comp i) x`. -/
theorem hoopCapMap_mate_mapH (i : D.DGFunctor P) {j : D.DGFunctor Q}
    {r : Q.DGFunctor D} (adj : NormalizedAdjunction j r) (x : P.Obj)
    {y' y : Q.Obj} (s : (Q.Hom y' y).V) (closed : (Q.Hom y' y).d s = 0)
    (degree : s ∈ (Q.Hom y' y).deg 0 0) :
    let post : GComplex.Hom ((vacuumHom (r.comp i) x).obj y') ((vacuumHom (r.comp i) x).obj y) :=
      { f := (vacuumHom (r.comp i) x).actL y' y s
        comm := LinearMap.ext fun z => by
          have hs : (Q.Hom y' y).sgn s = s := by
            simpa only [Int.negOnePow_zero, Units.val_one, one_smul] using
              (Q.Hom y' y).sgn_deg 0 0 s degree
          change (vacuumHom (r.comp i) x).actL y' y s (((vacuumHom (r.comp i) x).obj y').d z) =
            ((vacuumHom (r.comp i) x).obj y).d ((vacuumHom (r.comp i) x).actL y' y s z)
          rw [LeftModule.d_actL, closed, hs, map_zero, LinearMap.zero_apply, zero_add]
        deg_le := fun h q _ hz => (vacuumHom (r.comp i) x).actL_mem y' y degree hz
          (zero_add h) (zero_add q) }
    ∀ ξ : ((capBank i).tensorObj (.ofFunctor j) x y').H,
      ((capCoendToVacuumHom i adj x).app y).mapH ((hoopCapMap i j x s closed degree).mapH ξ) =
        post.mapH (((capCoendToVacuumHom i adj x).app y').mapH ξ) := by
  intro post ξ
  obtain ⟨z, hz, rfl⟩ := GComplex.exists_cls ξ
  have h1 := congrArg ((capCoendToVacuumHom i adj x).app y).mapH
    (GComplex.Hom.mapH_cls (hoopCapMap i j x s closed degree) z hz)
  have h2 := GComplex.Hom.mapH_cls ((capCoendToVacuumHom i adj x).app y)
    ((hoopCapMap i j x s closed degree).f z)
    ((hoopCapMap i j x s closed degree).map_closed hz)
  have h3 := congrArg post.mapH
    (GComplex.Hom.mapH_cls ((capCoendToVacuumHom i adj x).app y') z hz)
  have h4 := GComplex.Hom.mapH_cls post
    (((capCoendToVacuumHom i adj x).app y').f z)
    (((capCoendToVacuumHom i adj x).app y').map_closed hz)
  exact h1.trans <| h2.trans <|
    (GComplex.cls_congr _ _ _ (capCoendToVacuumHom_hoopCapMap i adj x s closed degree z)).trans
      (h4.symm.trans h3.symm)

/-- Diagonal lower bounds after testing against any right `Q`-module `N` agree on the cap
coend `(capCoend i j).left x` and on `vacuumHom (r.comp i) x`. -/
theorem capCoend_cohGE_iff (i : D.DGFunctor P) {j : D.DGFunctor Q} {r : Q.DGFunctor D}
    (adj : NormalizedAdjunction j r) (x : P.Obj) (N : Q.RightModule) (d : ℤ) :
    (DGCat.barTensor N ((capCoend i j).left x)).CohGE d ↔
      (DGCat.barTensor N (vacuumHom (r.comp i) x)).CohGE d :=
  let hq := capCoendToVacuumHom_barMap_quasiIso i adj x N
  ⟨GComplex.CohGE.of_surjective _ hq.2, GComplex.CohGE.of_injective _ hq.1⟩

/-- Diagonal lower bounds on good upper truncations `N.upperTruncation hQ m` agree on the cap
coend and on `vacuumHom (r.comp i) x`. -/
theorem capCoend_truncation_cohGE_iff (i : D.DGFunctor P) {j : D.DGFunctor Q}
    {r : Q.DGFunctor D} (adj : NormalizedAdjunction j r) (x : P.Obj)
    (hQ : Q.NonpositiveHomological) (N : Q.RightModule) (m d : ℤ) :
    (DGCat.barTensor (N.upperTruncation hQ m) ((capCoend i j).left x)).CohGE d ↔
      (DGCat.barTensor (N.upperTruncation hQ m) (vacuumHom (r.comp i) x)).CohGE d :=
  capCoend_cohGE_iff i adj x (N.upperTruncation hQ m) d

/-- Over a homologically nonpositive dg category `Q`, a uniform diagonal lower bound `d` on all
`ℕ`-truncations `N.upperTruncation hQ m` descends to the full derived bar `N ⊗^L L`. -/
theorem barTensor_cohGE_of_truncations (hQ : Q.NonpositiveHomological) (N : Q.RightModule)
    (L : Q.LeftModule) (d : ℤ)
    (hbound : ∀ m : ℕ, (DGCat.barTensor (N.upperTruncation hQ m) L).CohGE d) :
    (DGCat.barTensor N L).CohGE d := by
  refine GComplex.cohGE_iff.mpr fun h q hlt => ?_
  by_contra hne
  obtain ⟨m, hm⟩ := ((N.upperTruncationFiltration hQ).test L).detect_bidegree h q hne
  exact hm (GComplex.cohGE_iff.mp (hbound m) h q hlt)

/-- If every `ℕ`-truncation of `N` satisfies the diagonal lower bound `d` against the cap coend
`(capCoend i j).left x`, then `N` satisfies `d` against `vacuumHom (r.comp i) x`. -/
theorem capCoend_cohGE_of_truncations (i : D.DGFunctor P) {j : D.DGFunctor Q}
    {r : Q.DGFunctor D} (adj : NormalizedAdjunction j r) (x : P.Obj)
    (hQ : Q.NonpositiveHomological) (N : Q.RightModule) (d : ℤ)
    (hbound : ∀ m : ℕ,
      (DGCat.barTensor (N.upperTruncation hQ m) ((capCoend i j).left x)).CohGE d) :
    (DGCat.barTensor N (vacuumHom (r.comp i) x)).CohGE d :=
  barTensor_cohGE_of_truncations hQ N (vacuumHom (r.comp i) x) d fun m =>
    (capCoend_truncation_cohGE_iff i adj x hQ N m d).mp (hbound m)

/-- Relative bounds agree between the cap coend `(capCoend i j).left x` and
`vacuumHom (r.comp i) x`. -/
theorem capCoend_hasRelativeBound_iff (i : D.DGFunctor P) {j : D.DGFunctor Q}
    {r : Q.DGFunctor D} (adj : NormalizedAdjunction j r) (x : P.Obj) (d : ℤ) :
    ((capCoend i j).left x).HasRelativeBound d ↔ (vacuumHom (r.comp i) x).HasRelativeBound d :=
  ⟨fun h N hN => (capCoend_cohGE_iff i adj x N d).mp (h N hN),
   fun h N hN => (capCoend_cohGE_iff i adj x N d).mpr (h N hN)⟩

end GeneralCapCoend

section MarkedCollarTransport

variable {k : Type} [Field k] {R E : DGCat k} {T : ThomModel}
  {Exterior : Type} [TopologicalSpace Exterior]
  {pt : R.Obj} {vacuum : R.DGFunctor E}
  {read : (s : SurfaceData Exterior) → FramedLift T s → E.Obj}

/-- Upgrading `MarkedPageCollar.compareParallel_simple_retract` to also preserve every
diagonal `δ`-degree `Hδ d`. -/
theorem MarkedPageCollar.simple_retract_Hδ (H : MarkedPageCollar pt vacuum read)
    (s : SurfaceData Exterior) (lift : FramedLift T s) (empty : H.annuli.HasEmptyStrips s lift)
    {simple : E.Obj} (incl : (E.Hom simple (read s lift)).V) (proj : (E.Hom (read s lift) simple).V)
    (hi : (E.Hom simple (read s lift)).d incl = 0) (hp : (E.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (E.Hom (read s lift) simple).deg 0 0)
    (split : E.compL simple (read s lift) simple proj incl = E.id simple) (N : R.RightModule) :
    ∃ sectionMap : (DGCat.barTensor N (vacuumHom vacuum simple)).H →ₗ[k]
        (DGCat.barTensor N (H.parallelTest s lift)).H,
      Function.Injective sectionMap ∧
      (∀ h q ξ, ξ ∈ (DGCat.barTensor N (vacuumHom vacuum simple)).Hdeg h q →
        sectionMap ξ ∈ (DGCat.barTensor N (H.parallelTest s lift)).Hdeg h q) ∧
      (∀ d ξ, ξ ∈ (DGCat.barTensor N (vacuumHom vacuum simple)).Hδ d →
        sectionMap ξ ∈ (DGCat.barTensor N (H.parallelTest s lift)).Hδ d) := by
  obtain ⟨sectionMap, hri, hdeg⟩ :=
    H.compareParallel_simple_retract s lift empty incl proj hi hp di dp split N
  exact ⟨sectionMap, hri.injective, hdeg, fun _ _ hξ => map_mem_Hδ_of_map_Hdeg sectionMap hdeg hξ⟩

/-- A simple retract of a marked parallel power transfers nonzero tested bidegrees to the
parallel collar test with zero shift (`TestedShift`). -/
theorem MarkedPageCollar.testedShift_simple_to_parallel (H : MarkedPageCollar pt vacuum read)
    (s : SurfaceData Exterior) (lift : FramedLift T s) (empty : H.annuli.HasEmptyStrips s lift)
    {simple : E.Obj} (incl : (E.Hom simple (read s lift)).V) (proj : (E.Hom (read s lift) simple).V)
    (hi : (E.Hom simple (read s lift)).d incl = 0) (hp : (E.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (E.Hom (read s lift) simple).deg 0 0)
    (split : E.compL simple (read s lift) simple proj incl = E.id simple) (N : R.RightModule) :
    TestedShift N (vacuumHom vacuum simple) (H.parallelTest s lift) 0 0 := by
  intro h q hne hbot
  obtain ⟨sectionMap, hinj, hdeg, -⟩ :=
    H.simple_retract_Hδ s lift empty incl proj hi hp di dp split N
  apply hne
  refine eq_bot_iff.mpr fun ξ hξ => (Submodule.mem_bot k).mpr ?_
  have hmem : sectionMap ξ ∈ (DGCat.barTensor N (H.parallelTest s lift)).Hdeg (h + 0) (q + 0) := by
    simpa only [add_zero] using hdeg h q ξ hξ
  rw [hbot, Submodule.mem_bot] at hmem
  exact hinj (hmem.trans (map_zero sectionMap).symm)

/-- The comparison `compareParallel` preserves tested bidegrees in both directions. -/
theorem MarkedPageCollar.testedShift_parallel_to_read (H : MarkedPageCollar pt vacuum read)
    (s : SurfaceData Exterior) (lift : FramedLift T s) (empty : H.annuli.HasEmptyStrips s lift)
    (N : R.RightModule) :
    TestedShift N (H.parallelTest s lift) (vacuumHom vacuum (read s lift)) 0 0 := by
  intro h q hne hbot
  exact hne (((H.compareParallel_test s lift empty N).Hdeg_eq_bot_iff h q).2
    (by rwa [add_zero, add_zero] at hbot))

/-- The inverse direction of `testedShift_parallel_to_read`. -/
theorem MarkedPageCollar.testedShift_read_to_parallel (H : MarkedPageCollar pt vacuum read)
    (s : SurfaceData Exterior) (lift : FramedLift T s) (empty : H.annuli.HasEmptyStrips s lift)
    (N : R.RightModule) :
    TestedShift N (vacuumHom vacuum (read s lift)) (H.parallelTest s lift) 0 0 := by
  intro h q hne hbot
  exact hne (((H.compareParallel_test s lift empty N).Hdeg_eq_bot_iff h q).1
    (by rwa [add_zero, add_zero] at hbot))

/-- Upper homological bounds on the parallel collar test pass to every closed simple retract. -/
theorem MarkedPageCollar.simple_cohHLE (H : MarkedPageCollar pt vacuum read)
    (s : SurfaceData Exterior) (lift : FramedLift T s) (empty : H.annuli.HasEmptyStrips s lift)
    {simple : E.Obj} (incl : (E.Hom simple (read s lift)).V) (proj : (E.Hom (read s lift) simple).V)
    (hi : (E.Hom simple (read s lift)).d incl = 0) (hp : (E.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (E.Hom (read s lift) simple).deg 0 0)
    (split : E.compL simple (read s lift) simple proj incl = E.id simple) (N : R.RightModule)
    (B : ℤ) (hup : (DGCat.barTensor N (H.parallelTest s lift)).CohHLE B) :
    (DGCat.barTensor N (vacuumHom vacuum simple)).CohHLE B := by
  intro h q hh
  by_contra hne
  have hts := H.testedShift_simple_to_parallel s lift empty incl proj hi hp di dp split N h q hne
  rw [add_zero, add_zero] at hts
  exact hts (hup h q hh)

/-- Passing a diagonal lower bound from the parallel collar test to its simple retract on any
homological upper truncation `N.upperTruncation hR m` (`MarkedPageCollar.simple_cohGE`). -/
theorem MarkedPageCollar.simple_cohGE_truncation (H : MarkedPageCollar pt vacuum read)
    (s : SurfaceData Exterior) (lift : FramedLift T s) (empty : H.annuli.HasEmptyStrips s lift)
    {simple : E.Obj} (incl : (E.Hom simple (read s lift)).V) (proj : (E.Hom (read s lift) simple).V)
    (hi : (E.Hom simple (read s lift)).d incl = 0) (hp : (E.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (E.Hom (read s lift) simple).deg 0 0)
    (split : E.compL simple (read s lift) simple proj incl = E.id simple)
    (hR : R.NonpositiveHomological) (N : R.RightModule) (m d : ℤ)
    (bound : (DGCat.barTensor (N.upperTruncation hR m) (H.parallelTest s lift)).CohGE d) :
    (DGCat.barTensor (N.upperTruncation hR m) (vacuumHom vacuum simple)).CohGE d :=
  H.simple_cohGE s lift empty incl proj hi hp di dp split (N.upperTruncation hR m) d bound

/-- Over a homologically nonpositive algebra `R`, if every `ℕ`-truncation `N.upperTruncation hR m`
satisfies the diagonal lower bound `d` on the parallel collar test, then `N` satisfies `d` on
the simple retract `vacuumHom vacuum simple`. -/
theorem MarkedPageCollar.simple_cohGE_of_truncations (H : MarkedPageCollar pt vacuum read)
    (s : SurfaceData Exterior) (lift : FramedLift T s) (empty : H.annuli.HasEmptyStrips s lift)
    {simple : E.Obj} (incl : (E.Hom simple (read s lift)).V) (proj : (E.Hom (read s lift) simple).V)
    (hi : (E.Hom simple (read s lift)).d incl = 0) (hp : (E.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (E.Hom (read s lift) simple).deg 0 0)
    (split : E.compL simple (read s lift) simple proj incl = E.id simple)
    (hR : R.NonpositiveHomological) (N : R.RightModule) (d : ℤ)
    (bound : ∀ m : ℕ,
      (DGCat.barTensor (N.upperTruncation hR m) (H.parallelTest s lift)).CohGE d) :
    (DGCat.barTensor N (vacuumHom vacuum simple)).CohGE d :=
  barTensor_cohGE_of_truncations hR N (vacuumHom vacuum simple) d fun m =>
    H.simple_cohGE_truncation s lift empty incl proj hi hp di dp split hR N m d (bound m)

/-- Relative bound for a simple retract directly from parallel-collar bounds on all
`ℕ`-truncations of nonnegative right test modules. -/
theorem MarkedPageCollar.simple_hasRelativeBound_of_truncations
    (H : MarkedPageCollar pt vacuum read) (s : SurfaceData Exterior) (lift : FramedLift T s)
    (empty : H.annuli.HasEmptyStrips s lift) {simple : E.Obj}
    (incl : (E.Hom simple (read s lift)).V) (proj : (E.Hom (read s lift) simple).V)
    (hi : (E.Hom simple (read s lift)).d incl = 0) (hp : (E.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (E.Hom (read s lift) simple).deg 0 0)
    (split : E.compL simple (read s lift) simple proj incl = E.id simple)
    (hR : R.NonpositiveHomological) (d : ℤ)
    (bound : ∀ N : R.RightModule, N.CohGE 0 → ∀ m : ℕ,
      (DGCat.barTensor (N.upperTruncation hR m) (H.parallelTest s lift)).CohGE d) :
    (vacuumHom vacuum simple).HasRelativeBound d :=
  fun N hN => H.simple_cohGE_of_truncations s lift empty incl proj hi hp di dp split hR N d
    (bound N hN)

/-- Reflected cap-coend and collar-saddle adjunction data on a `MarkedPageCollar`
(X l.5811–5817, l.6813–6839; F l.251–274). Packages the intermediate page/disk category
`pageCat`, the left- and right-side placement functors `leftBank` and `rightBank`, the normalized
right adjoint `rightAdjoint` with `Strict.NormalizedAdjunction`, and the factorization of the
localized collar vacuum `collar.vacuum`. -/
structure CollarCapAdjunction (collar : MarkedPageCollar pt vacuum read) where
  /-- The intermediate page/disk dg category of the thickened cap. -/
  pageCat : DGCat k
  /-- Left-side placement from the cap category into the localized collar model. -/
  leftBank : pageCat.DGFunctor collar.Local
  /-- Right-side placement from the cap category into the ordinary boundary algebra `R`. -/
  rightBank : pageCat.DGFunctor R
  /-- Normalized right adjoint of the right-side placement. -/
  rightAdjoint : R.DGFunctor pageCat
  /-- Strict normalized adjunction between `rightBank` and `rightAdjoint`. -/
  adjunction : Strict.NormalizedAdjunction rightBank rightAdjoint
  /-- Factorization of the localized collar vacuum through `rightAdjoint` and `leftBank`. -/
  vacuumFactor : rightAdjoint.comp leftBank = collar.vacuum

namespace CollarCapAdjunction

variable {H : MarkedPageCollar pt vacuum read} (A : CollarCapAdjunction H)

/-- The reflected cap-coend left `R`-module for an object `x` in the localized collar model. -/
abbrev capLeft (x : H.Local.Obj) : R.LeftModule :=
  (capCoend A.leftBank A.rightBank).left x

/-- The reflected cap-coend left `R`-module for the localized parallel collar pair of
`(s, lift)`. -/
abbrev parallelCapLeft (s : SurfaceData Exterior) (lift : FramedLift T s) : R.LeftModule :=
  A.capLeft (H.localize.obj (H.bankPair s lift))

/-- Transporting `vacuumHom` along an equality of vacuum functors. -/
private def vacuumHomTransport {v₁ v₂ : R.DGFunctor H.Local} (hv : v₁ = v₂) (x : H.Local.Obj) :
    (vacuumHom v₁ x).Hom (vacuumHom v₂ x) :=
  match hv with
  | rfl => LeftModule.Hom.id (vacuumHom v₁ x)

private theorem vacuumHomTransport_quasiIso {v₁ v₂ : R.DGFunctor H.Local} (hv : v₁ = v₂)
    (x : H.Local.Obj) (y : R.Obj) :
    ((vacuumHomTransport hv x).app y).QuasiIso := by
  cases hv
  exact (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id

/-- Left `R`-module comparison from the cap coend `A.capLeft x` to `vacuumHom H.vacuum x`,
induced by `capCoendComparison A.leftBank A.adjunction` and `A.vacuumFactor`. -/
def toLocalVacuum (x : H.Local.Obj) : (A.capLeft x).Hom (vacuumHom H.vacuum x) :=
  (vacuumHomTransport A.vacuumFactor x).comp
    (capCoendToVacuumHom A.leftBank A.adjunction x)

/-- `A.toLocalVacuum x` is an objectwise quasi-isomorphism via `capCoendComparison_quasiIso`. -/
theorem toLocalVacuum_quasiIso (x : H.Local.Obj) (y : R.Obj) :
    ((A.toLocalVacuum x).app y).QuasiIso :=
  (vacuumHomTransport_quasiIso A.vacuumFactor x y).comp
    (capCoendToVacuumHom_quasiIso A.leftBank A.adjunction x y)

/-- Testing `A.toLocalVacuum x` against any right `R`-module `N` is a quasi-isomorphism. -/
theorem toLocalVacuum_barMap_quasiIso (x : H.Local.Obj) (N : R.RightModule) :
    (DGCat.barMap N (A.toLocalVacuum x)).QuasiIso :=
  DGCat.barMap_quasiIso N _ (A.toLocalVacuum_quasiIso x)

/-- Testing `A.toLocalVacuum x` against any homological upper truncation
`N.upperTruncation hR m` is a quasi-isomorphism. -/
theorem toLocalVacuum_barMap_truncation_quasiIso (x : H.Local.Obj)
    (hR : R.NonpositiveHomological) (N : R.RightModule) (m : ℤ) :
    (DGCat.barMap (N.upperTruncation hR m) (A.toLocalVacuum x)).QuasiIso :=
  A.toLocalVacuum_barMap_quasiIso x (N.upperTruncation hR m)

/-- Left `R`-module comparison from `A.parallelCapLeft s lift` to `H.parallelTest s lift`. -/
def toParallelTest (s : SurfaceData Exterior) (lift : FramedLift T s) :
    (A.parallelCapLeft s lift).Hom (H.parallelTest s lift) :=
  A.toLocalVacuum (H.localize.obj (H.bankPair s lift))

/-- Left `R`-module comparison from the reflected cap coend `A.parallelCapLeft s lift` directly
to the exterior parallel Hom `vacuumHom vacuum (read s lift)`. -/
def toExterior (s : SurfaceData Exterior) (lift : FramedLift T s)
    (empty : H.annuli.HasEmptyStrips s lift) :
    (A.parallelCapLeft s lift).Hom (vacuumHom vacuum (read s lift)) :=
  (H.compareParallel s lift empty).comp (A.toParallelTest s lift)

/-- Testing `A.toExterior s lift empty` against any right `R`-module `N` is a
quasi-isomorphism (combining `capCoendComparison_quasiIso` and
`MarkedPageCollar.compareParallel_test`). -/
theorem toExterior_barMap_quasiIso (s : SurfaceData Exterior) (lift : FramedLift T s)
    (empty : H.annuli.HasEmptyStrips s lift) (N : R.RightModule) :
    (DGCat.barMap N (A.toExterior s lift empty)).QuasiIso := by
  have h1 := A.toLocalVacuum_barMap_quasiIso (H.localize.obj (H.bankPair s lift)) N
  have h2 := H.compareParallel_test s lift empty N
  have hbar : DGCat.barMap N (A.toExterior s lift empty) =
      (DGCat.barMap N (H.compareParallel s lift empty)).comp
        (DGCat.barMap N (A.toParallelTest s lift)) := by
    refine GComplex.Hom.ext (LinearMap.ext fun z => ?_)
    exact (DGCat.barMapV_comp false false N _ _ z).symm
  rw [hbar]
  exact h2.comp h1

/-- Testing `A.toExterior s lift empty` against any homological upper truncation
`N.upperTruncation hR m` is a quasi-isomorphism. -/
theorem toExterior_barMap_truncation_quasiIso (s : SurfaceData Exterior) (lift : FramedLift T s)
    (empty : H.annuli.HasEmptyStrips s lift) (hR : R.NonpositiveHomological)
    (N : R.RightModule) (m : ℤ) :
    (DGCat.barMap (N.upperTruncation hR m) (A.toExterior s lift empty)).QuasiIso :=
  A.toExterior_barMap_quasiIso s lift empty (N.upperTruncation hR m)

/-- Length-zero bar-pair formula for `A.toLocalVacuum x` via `capCoendComparison_pair`,
explicitly transporting along `A.vacuumFactor`. -/
theorem toLocalVacuum_pair (x : H.Local.Obj) (y : R.Obj) (a : A.pageCat.Obj)
    (g : (R.Hom (A.rightBank.obj a) y).V) (f : (H.Local.Hom x (A.leftBank.obj a)).V) :
    ((capCoendComparison A.leftBank A.adjunction).app x y).f
        ((barPair ((Bimodule.ofFunctor A.rightBank).right y)
          ((capBank A.leftBank).left x) a).f (g ⊗ₜ[k] f)) =
      H.Local.compL x (A.leftBank.obj a) (A.leftBank.obj (A.rightAdjoint.obj y))
        ((A.leftBank.map a (A.rightAdjoint.obj y)).f ((A.adjunction.mateKernel.app a y).f g)) f :=
  capCoendComparison_pair A.leftBank A.adjunction x y a g f

/-- Collar-saddle action transport on `A.toLocalVacuum x` via `hoopCapMap_mate`: the cap action
of a closed degree-`(0, 0)` saddle `s : y' → y` intertwines with the localized collar vacuum
action `(H.vacuum.map y' y).f s` (X l.6822–6831, F l.251–274). -/
theorem hoopCapMap_vacuumAction (x : H.Local.Obj) {y' y : R.Obj}
    (s : (R.Hom y' y).V) (closed : (R.Hom y' y).d s = 0)
    (degree : s ∈ (R.Hom y' y).deg 0 0)
    (z : ((capBank A.leftBank).tensorObj (.ofFunctor A.rightBank) x y').V) :
    ((A.toLocalVacuum x).app y).f ((hoopCapMap A.leftBank A.rightBank x s closed degree).f z) =
      H.Local.compL x (H.vacuum.obj y') (H.vacuum.obj y) ((H.vacuum.map y' y).f s)
        (((A.toLocalVacuum x).app y').f z) := by
  have h := A.toLocalVacuum x |>.natural y' y s z
  exact h

/-- Collar-saddle action transport to the exterior model `E` via `H.sew` and
`H.sew_vacuum`: the sewn cap action of a closed degree-`(0, 0)` saddle `s : y' → y` becomes
postcomposition with `(vacuum.map y' y).f s` in `E`. -/
theorem hoopCapMap_exteriorAction (s_surf : SurfaceData Exterior) (lift : FramedLift T s_surf)
    (empty : H.annuli.HasEmptyStrips s_surf lift) {y' y : R.Obj}
    (s : (R.Hom y' y).V) (closed : (R.Hom y' y).d s = 0)
    (degree : s ∈ (R.Hom y' y).deg 0 0)
    (z : ((capBank A.leftBank).tensorObj (.ofFunctor A.rightBank)
      (H.localize.obj (H.bankPair s_surf lift)) y').V) :
    ((A.toExterior s_surf lift empty).app y).f
        ((hoopCapMap A.leftBank A.rightBank (H.localize.obj (H.bankPair s_surf lift))
          s closed degree).f z) =
      E.compL (read s_surf lift) (vacuum.obj y') (vacuum.obj y) ((vacuum.map y' y).f s)
        (((A.toExterior s_surf lift empty).app y').f z) :=
  (A.toExterior s_surf lift empty).natural y' y s z

/-- Length-zero bar-pair movie transport through `H.sew` for arbitrary right test modules `N`,
connecting `vacuumHomComparison_barPair_movie` directly to the cap-coend comparison
(X l.6813–6839, l.7377–7387). -/
theorem barPair_movie_transport {source target : H.Local.Obj}
    (u : (H.Local.Hom target source).V) (hu : (H.Local.Hom target source).d u = 0)
    (du : u ∈ (H.Local.Hom target source).deg 0 0) (N : R.RightModule) (a : R.Obj)
    (t : (R.Hom a a).V) (m : (N.obj a).V) (x : (H.Local.Hom source (H.vacuum.obj a)).V) :
    let xₜ : ((vacuumHom H.vacuum source).obj a).V :=
      H.Local.compL source (H.vacuum.obj a) (H.vacuum.obj a) ((H.vacuum.map a a).f t) x
    (DGCat.barMap N (vacuumHomComparison H.vacuum H.sew target)).f
      ((DGCat.barMap N (vacuumHomMap H.vacuum u hu du)).f
        ((DGCat.barPair N (vacuumHom H.vacuum source) a).f (m ⊗ₜ[k] xₜ))) =
    (DGCat.barPair N (vacuumHom (H.vacuum.comp H.sew) (H.sew.obj target)) a).f
      (m ⊗ₜ[k] E.compL (H.sew.obj target) (H.sew.obj source) (H.sew.obj (H.vacuum.obj a))
        (E.compL (H.sew.obj source) (H.sew.obj (H.vacuum.obj a)) (H.sew.obj (H.vacuum.obj a))
          ((H.sew.map (H.vacuum.obj a) (H.vacuum.obj a)).f ((H.vacuum.map a a).f t))
          ((H.sew.map source (H.vacuum.obj a)).f x))
        ((H.sew.map target source).f u)) :=
  vacuumHomComparison_barPair_movie H.vacuum H.sew u hu du N a t m x

/-- Length-zero bar-pair movie transport specialized to a homological upper truncation
`N.upperTruncation hR n`. -/
theorem barPair_movie_transport_truncation {source target : H.Local.Obj}
    (u : (H.Local.Hom target source).V) (hu : (H.Local.Hom target source).d u = 0)
    (du : u ∈ (H.Local.Hom target source).deg 0 0)
    (hR : R.NonpositiveHomological) (N : R.RightModule) (n : ℤ) (a : R.Obj)
    (t : (R.Hom a a).V) (m : ((N.upperTruncation hR n).obj a).V)
    (x : (H.Local.Hom source (H.vacuum.obj a)).V) :
    let xₜ : ((vacuumHom H.vacuum source).obj a).V :=
      H.Local.compL source (H.vacuum.obj a) (H.vacuum.obj a) ((H.vacuum.map a a).f t) x
    (DGCat.barMap (N.upperTruncation hR n) (vacuumHomComparison H.vacuum H.sew target)).f
      ((DGCat.barMap (N.upperTruncation hR n) (vacuumHomMap H.vacuum u hu du)).f
        ((DGCat.barPair (N.upperTruncation hR n) (vacuumHom H.vacuum source) a).f (m ⊗ₜ[k] xₜ))) =
    (DGCat.barPair (N.upperTruncation hR n)
        (vacuumHom (H.vacuum.comp H.sew) (H.sew.obj target)) a).f
      (m ⊗ₜ[k] E.compL (H.sew.obj target) (H.sew.obj source) (H.sew.obj (H.vacuum.obj a))
        (E.compL (H.sew.obj source) (H.sew.obj (H.vacuum.obj a)) (H.sew.obj (H.vacuum.obj a))
          ((H.sew.map (H.vacuum.obj a) (H.vacuum.obj a)).f ((H.vacuum.map a a).f t))
          ((H.sew.map source (H.vacuum.obj a)).f x))
        ((H.sew.map target source).f u)) :=
  vacuumHomComparison_barPair_movie H.vacuum H.sew u hu du (N.upperTruncation hR n) a t m x

/-- Simple-retract injection on tested cohomology directly into the reflected cap coend
`A.parallelCapLeft s lift`, preserving every `(h, q)` bidegree and every diagonal `Hδ d`. -/
theorem simple_retract (s : SurfaceData Exterior) (lift : FramedLift T s)
    (empty : H.annuli.HasEmptyStrips s lift) {simple : E.Obj}
    (incl : (E.Hom simple (read s lift)).V) (proj : (E.Hom (read s lift) simple).V)
    (hi : (E.Hom simple (read s lift)).d incl = 0) (hp : (E.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (E.Hom (read s lift) simple).deg 0 0)
    (split : E.compL simple (read s lift) simple proj incl = E.id simple) (N : R.RightModule) :
    ∃ sectionMap : (DGCat.barTensor N (vacuumHom vacuum simple)).H →ₗ[k]
        (DGCat.barTensor N (A.parallelCapLeft s lift)).H,
      Function.Injective sectionMap ∧
      (∀ h q ξ, ξ ∈ (DGCat.barTensor N (vacuumHom vacuum simple)).Hdeg h q →
        sectionMap ξ ∈ (DGCat.barTensor N (A.parallelCapLeft s lift)).Hdeg h q) ∧
      (∀ d ξ, ξ ∈ (DGCat.barTensor N (vacuumHom vacuum simple)).Hδ d →
        sectionMap ξ ∈ (DGCat.barTensor N (A.parallelCapLeft s lift)).Hδ d) := by
  obtain ⟨secPar, hinjPar, hdegPar, -⟩ :=
    H.simple_retract_Hδ s lift empty incl proj hi hp di dp split N
  have hqi := A.toLocalVacuum_barMap_quasiIso (H.localize.obj (H.bankPair s lift)) N
  let e := LinearEquiv.ofBijective (DGCat.barMap N (A.toParallelTest s lift)).mapH hqi
  let secCap : (DGCat.barTensor N (vacuumHom vacuum simple)).H →ₗ[k]
      (DGCat.barTensor N (A.parallelCapLeft s lift)).H :=
    e.symm.toLinearMap.comp secPar
  have hdegCap : ∀ h q ξ, ξ ∈ (DGCat.barTensor N (vacuumHom vacuum simple)).Hdeg h q →
      secCap ξ ∈ (DGCat.barTensor N (A.parallelCapLeft s lift)).Hdeg h q := fun h q ξ hξ => by
    obtain ⟨z, hz, hz'⟩ := hqi.exists_mem_Hdeg (hdegPar h q ξ hξ)
    have hzeq : e.symm (secPar ξ) = z :=
      e.injective ((e.apply_symm_apply (secPar ξ)).trans hz'.symm)
    exact hzeq.symm ▸ hz
  exact ⟨secCap, e.symm.injective.comp hinjPar, hdegCap,
    fun _ _ hξ => map_mem_Hδ_of_map_Hdeg secCap hdegCap hξ⟩

/-- Diagonal lower bounds pass from the reflected cap coend `A.parallelCapLeft s lift` directly
to every closed simple retract `vacuumHom vacuum simple`, for any right test module `N`
(combining `capCoendComparison_quasiIso` and `MarkedPageCollar.simple_cohGE`). -/
theorem simple_cohGE (s : SurfaceData Exterior) (lift : FramedLift T s)
    (empty : H.annuli.HasEmptyStrips s lift) {simple : E.Obj}
    (incl : (E.Hom simple (read s lift)).V) (proj : (E.Hom (read s lift) simple).V)
    (hi : (E.Hom simple (read s lift)).d incl = 0) (hp : (E.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (E.Hom (read s lift) simple).deg 0 0)
    (split : E.compL simple (read s lift) simple proj incl = E.id simple) (N : R.RightModule)
    (n : ℤ) (bound : (DGCat.barTensor N (A.parallelCapLeft s lift)).CohGE n) :
    (DGCat.barTensor N (vacuumHom vacuum simple)).CohGE n :=
  H.simple_cohGE s lift empty incl proj hi hp di dp split N n
    (GComplex.CohGE.of_surjective _
      (A.toLocalVacuum_barMap_quasiIso (H.localize.obj (H.bankPair s lift)) N).2 bound)

/-- Diagonal lower bounds pass from the cap coend to the simple retract on every homological
upper truncation `N.upperTruncation hR m`. -/
theorem simple_cohGE_truncation (s : SurfaceData Exterior) (lift : FramedLift T s)
    (empty : H.annuli.HasEmptyStrips s lift) {simple : E.Obj}
    (incl : (E.Hom simple (read s lift)).V) (proj : (E.Hom (read s lift) simple).V)
    (hi : (E.Hom simple (read s lift)).d incl = 0) (hp : (E.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (E.Hom (read s lift) simple).deg 0 0)
    (split : E.compL simple (read s lift) simple proj incl = E.id simple)
    (hR : R.NonpositiveHomological) (N : R.RightModule) (m d : ℤ)
    (bound : (DGCat.barTensor (N.upperTruncation hR m) (A.parallelCapLeft s lift)).CohGE d) :
    (DGCat.barTensor (N.upperTruncation hR m) (vacuumHom vacuum simple)).CohGE d :=
  A.simple_cohGE s lift empty incl proj hi hp di dp split (N.upperTruncation hR m) d bound

/-- Over a homologically nonpositive algebra `R`, if every `ℕ`-truncation of `N` satisfies the
diagonal lower bound `d` on the cap coend `A.parallelCapLeft s lift`, then `N` satisfies `d`
on the simple retract `vacuumHom vacuum simple`. -/
theorem simple_cohGE_of_truncations (s : SurfaceData Exterior) (lift : FramedLift T s)
    (empty : H.annuli.HasEmptyStrips s lift) {simple : E.Obj}
    (incl : (E.Hom simple (read s lift)).V) (proj : (E.Hom (read s lift) simple).V)
    (hi : (E.Hom simple (read s lift)).d incl = 0) (hp : (E.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (E.Hom (read s lift) simple).deg 0 0)
    (split : E.compL simple (read s lift) simple proj incl = E.id simple)
    (hR : R.NonpositiveHomological) (N : R.RightModule) (d : ℤ)
    (bound : ∀ m : ℕ,
      (DGCat.barTensor (N.upperTruncation hR m) (A.parallelCapLeft s lift)).CohGE d) :
    (DGCat.barTensor N (vacuumHom vacuum simple)).CohGE d :=
  barTensor_cohGE_of_truncations hR N (vacuumHom vacuum simple) d fun m =>
    A.simple_cohGE_truncation s lift empty incl proj hi hp di dp split hR N m d (bound m)

/-- Full `HasRelativeBound d` on `vacuumHom vacuum simple` directly from cap-coend bounds on
all `ℕ`-truncations of nonnegative right test modules. -/
theorem simple_hasRelativeBound_of_truncations (s : SurfaceData Exterior) (lift : FramedLift T s)
    (empty : H.annuli.HasEmptyStrips s lift) {simple : E.Obj}
    (incl : (E.Hom simple (read s lift)).V) (proj : (E.Hom (read s lift) simple).V)
    (hi : (E.Hom simple (read s lift)).d incl = 0) (hp : (E.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (E.Hom (read s lift) simple).deg 0 0)
    (split : E.compL simple (read s lift) simple proj incl = E.id simple)
    (hR : R.NonpositiveHomological) (d : ℤ)
    (bound : ∀ N : R.RightModule, N.CohGE 0 → ∀ m : ℕ,
      (DGCat.barTensor (N.upperTruncation hR m) (A.parallelCapLeft s lift)).CohGE d) :
    (vacuumHom vacuum simple).HasRelativeBound d :=
  fun N hN => A.simple_cohGE_of_truncations s lift empty incl proj hi hp di dp split hR N d
    (bound N hN)

/-- `TestedShift` from the cap coend to `H.parallelTest s lift` (zero shift). -/
theorem testedShift_capCoend_to_parallel (s : SurfaceData Exterior) (lift : FramedLift T s)
    (N : R.RightModule) :
    TestedShift N (A.parallelCapLeft s lift) (H.parallelTest s lift) 0 0 :=
  TestedShift.of_quasiIso (A.toParallelTest s lift)
    (A.toLocalVacuum_quasiIso (H.localize.obj (H.bankPair s lift)))

/-- `TestedShift` from `H.parallelTest s lift` to the cap coend (zero shift). -/
theorem testedShift_parallel_to_capCoend (s : SurfaceData Exterior) (lift : FramedLift T s)
    (N : R.RightModule) :
    TestedShift N (H.parallelTest s lift) (A.parallelCapLeft s lift) 0 0 :=
  TestedShift.of_quasiIso' (A.toParallelTest s lift)
    (A.toLocalVacuum_quasiIso (H.localize.obj (H.bankPair s lift)))

/-- `TestedShift` from a closed simple retract directly to the cap coend (zero shift). -/
theorem testedShift_simple_to_capCoend (s : SurfaceData Exterior) (lift : FramedLift T s)
    (empty : H.annuli.HasEmptyStrips s lift) {simple : E.Obj}
    (incl : (E.Hom simple (read s lift)).V) (proj : (E.Hom (read s lift) simple).V)
    (hi : (E.Hom simple (read s lift)).d incl = 0) (hp : (E.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (E.Hom (read s lift) simple).deg 0 0)
    (split : E.compL simple (read s lift) simple proj incl = E.id simple) (N : R.RightModule) :
    TestedShift N (vacuumHom vacuum simple) (A.parallelCapLeft s lift) 0 0 :=
  ((H.testedShift_simple_to_parallel s lift empty incl proj hi hp di dp split N).trans
    (A.testedShift_parallel_to_capCoend s lift N)).congr (zero_add 0) (zero_add 0)

/-- Upper homological bounds on the cap coend pass to every closed simple retract. -/
theorem simple_cohHLE (s : SurfaceData Exterior) (lift : FramedLift T s)
    (empty : H.annuli.HasEmptyStrips s lift) {simple : E.Obj}
    (incl : (E.Hom simple (read s lift)).V) (proj : (E.Hom (read s lift) simple).V)
    (hi : (E.Hom simple (read s lift)).d incl = 0) (hp : (E.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (E.Hom (read s lift) simple).deg 0 0)
    (split : E.compL simple (read s lift) simple proj incl = E.id simple) (N : R.RightModule)
    (B : ℤ) (hup : (DGCat.barTensor N (A.parallelCapLeft s lift)).CohHLE B) :
    (DGCat.barTensor N (vacuumHom vacuum simple)).CohHLE B := by
  intro h q hh
  by_contra hne
  have hts := A.testedShift_simple_to_capCoend s lift empty incl proj hi hp di dp split N h q hne
  rw [add_zero, add_zero] at hts
  exact hts (hup h q hh)

end CollarCapAdjunction

end MarkedCollarTransport

/-! ## Section 2: Truncation-compatible `PageTestModel`, `CellResolution`, & `CollarCubePage` -/

section LabelCollarSupport

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj} {G : PageTestGeometry R pt}

/-- The parallel collar test module associated to a simple label `l : G.Label`. -/
abbrev MarkedPageCollar.labelParallelTest (H : MarkedPageCollar pt G.vacuum G.read)
    (l : G.Label) : R.LeftModule :=
  H.parallelTest l.link l.lift

/-- The reflected cap-coend test module associated to a simple label `l : G.Label`. -/
abbrev CollarCapAdjunction.labelCapLeft {H : MarkedPageCollar pt G.vacuum G.read}
    (A : CollarCapAdjunction H) (l : G.Label) : R.LeftModule :=
  A.parallelCapLeft l.link l.lift

/-- Label-level simple retract injection preserving both `Hdeg h q` and `Hδ d`. -/
theorem MarkedPageCollar.label_simple_retract (H : MarkedPageCollar pt G.vacuum G.read)
    (l : G.Label) (empty : H.annuli.HasEmptyStrips l.link l.lift) (N : R.RightModule) :
    ∃ sectionMap : (DGCat.barTensor N (G.test l)).H →ₗ[k]
        (DGCat.barTensor N (H.labelParallelTest l)).H,
      Function.Injective sectionMap ∧
      (∀ h q ξ, ξ ∈ (DGCat.barTensor N (G.test l)).Hdeg h q →
        sectionMap ξ ∈ (DGCat.barTensor N (H.labelParallelTest l)).Hdeg h q) ∧
      (∀ d ξ, ξ ∈ (DGCat.barTensor N (G.test l)).Hδ d →
        sectionMap ξ ∈ (DGCat.barTensor N (H.labelParallelTest l)).Hδ d) :=
  H.simple_retract_Hδ l.link l.lift empty l.incl l.proj l.incl_closed l.proj_closed
    l.incl_deg l.proj_deg l.split N

/-- Label-level simple retract lower bound from `MarkedPageCollar.simple_cohGE`. -/
theorem MarkedPageCollar.label_simple_cohGE (H : MarkedPageCollar pt G.vacuum G.read)
    (l : G.Label) (empty : H.annuli.HasEmptyStrips l.link l.lift) (N : R.RightModule) (d : ℤ)
    (bound : (DGCat.barTensor N (H.labelParallelTest l)).CohGE d) :
    (DGCat.barTensor N (G.test l)).CohGE d :=
  H.simple_cohGE l.link l.lift empty l.incl l.proj l.incl_closed l.proj_closed
    l.incl_deg l.proj_deg l.split N d bound

/-- Label-level simple retract lower bound on a homological upper truncation. -/
theorem MarkedPageCollar.label_simple_cohGE_truncation (H : MarkedPageCollar pt G.vacuum G.read)
    (l : G.Label) (empty : H.annuli.HasEmptyStrips l.link l.lift)
    (hR : R.NonpositiveHomological) (N : R.RightModule) (m d : ℤ)
    (bound : (DGCat.barTensor (N.upperTruncation hR m) (H.labelParallelTest l)).CohGE d) :
    (DGCat.barTensor (N.upperTruncation hR m) (G.test l)).CohGE d :=
  H.label_simple_cohGE l empty (N.upperTruncation hR m) d bound

/-- Label-level relative bound from parallel-collar bounds on `ℕ`-truncations. -/
theorem MarkedPageCollar.label_hasRelativeBound_of_truncations
    (H : MarkedPageCollar pt G.vacuum G.read) (l : G.Label)
    (empty : H.annuli.HasEmptyStrips l.link l.lift) (hR : R.NonpositiveHomological) (d : ℤ)
    (bound : ∀ N : R.RightModule, N.CohGE 0 → ∀ m : ℕ,
      (DGCat.barTensor (N.upperTruncation hR m) (H.labelParallelTest l)).CohGE d) :
    (G.test l).HasRelativeBound d :=
  H.simple_hasRelativeBound_of_truncations l.link l.lift empty l.incl l.proj l.incl_closed
    l.proj_closed l.incl_deg l.proj_deg l.split hR d bound

/-- Label-level `TestedShift` from `G.test l` into `H.labelParallelTest l`. -/
theorem MarkedPageCollar.label_testedShift_to_parallel (H : MarkedPageCollar pt G.vacuum G.read)
    (l : G.Label) (empty : H.annuli.HasEmptyStrips l.link l.lift) (N : R.RightModule) :
    TestedShift N (G.test l) (H.labelParallelTest l) 0 0 :=
  H.testedShift_simple_to_parallel l.link l.lift empty l.incl l.proj l.incl_closed
    l.proj_closed l.incl_deg l.proj_deg l.split N

/-- Label-level simple retract lower bound from `CollarCapAdjunction.simple_cohGE`. -/
theorem CollarCapAdjunction.label_simple_cohGE {H : MarkedPageCollar pt G.vacuum G.read}
    (A : CollarCapAdjunction H) (l : G.Label) (empty : H.annuli.HasEmptyStrips l.link l.lift)
    (N : R.RightModule) (d : ℤ)
    (bound : (DGCat.barTensor N (A.labelCapLeft l)).CohGE d) :
    (DGCat.barTensor N (G.test l)).CohGE d :=
  A.simple_cohGE l.link l.lift empty l.incl l.proj l.incl_closed l.proj_closed
    l.incl_deg l.proj_deg l.split N d bound

/-- Label-level relative bound from cap-coend bounds on `ℕ`-truncations. -/
theorem CollarCapAdjunction.label_hasRelativeBound_of_truncations
    {H : MarkedPageCollar pt G.vacuum G.read} (A : CollarCapAdjunction H) (l : G.Label)
    (empty : H.annuli.HasEmptyStrips l.link l.lift) (hR : R.NonpositiveHomological) (d : ℤ)
    (bound : ∀ N : R.RightModule, N.CohGE 0 → ∀ m : ℕ,
      (DGCat.barTensor (N.upperTruncation hR m) (A.labelCapLeft l)).CohGE d) :
    (G.test l).HasRelativeBound d :=
  A.simple_hasRelativeBound_of_truncations l.link l.lift empty l.incl l.proj l.incl_closed
    l.proj_closed l.incl_deg l.proj_deg l.split hR d bound

/-- The parallel-collar tested support of a label `l : G.Label` over some relift. -/
abbrev PageTestGeometry.parallelSupport (G : PageTestGeometry R pt)
    (H : MarkedPageCollar pt G.vacuum G.read) (T : R.RightModule) (l : G.Label) (h q : ℤ) : Prop :=
  ∃ a : l.Relift, (DGCat.barTensor T (H.labelParallelTest a.val)).Hdeg h q ≠ ⊥

/-- The reflected cap-coend tested support of a label `l : G.Label` over some relift. -/
abbrev CollarCapAdjunction.capCoendSupport {H : MarkedPageCollar pt G.vacuum G.read}
    (A : CollarCapAdjunction H) (T : R.RightModule) (l : G.Label) (h q : ℤ) : Prop :=
  ∃ a : l.Relift, (DGCat.barTensor T (A.labelCapLeft a.val)).Hdeg h q ≠ ⊥

/-- Any nonzero tested bidegree of `G.test` occurs in the parallel collar support. -/
theorem testedSupport_imp_parallelSupport (H : MarkedPageCollar pt G.vacuum G.read)
    (empty : ∀ l : G.Label, H.annuli.HasEmptyStrips l.link l.lift)
    (T : R.RightModule) {l : G.Label} {h q : ℤ} (hs : G.testedSupport T l h q) :
    G.parallelSupport H T l h q := by
  obtain ⟨a, ha⟩ := hs
  have hts := H.label_testedShift_to_parallel a.val (empty a.val) T h q ha
  rw [add_zero, add_zero] at hts
  exact ⟨a, hts⟩

/-- Parallel-collar support and reflected cap-coend support coincide identically. -/
theorem parallelSupport_iff_capCoendSupport {H : MarkedPageCollar pt G.vacuum G.read}
    (A : CollarCapAdjunction H) (T : R.RightModule) (l : G.Label) (h q : ℤ) :
    G.parallelSupport H T l h q ↔ A.capCoendSupport T l h q := by
  constructor
  · rintro ⟨a, ha⟩
    have hts := A.testedShift_parallel_to_capCoend a.val.link a.val.lift T h q ha
    rw [add_zero, add_zero] at hts
    exact ⟨a, hts⟩
  · rintro ⟨a, ha⟩
    have hts := A.testedShift_capCoend_to_parallel a.val.link a.val.lift T h q ha
    rw [add_zero, add_zero] at hts
    exact ⟨a, hts⟩

/-- Transport an `IntersectionSupport` on the parallel collar tests directly onto the simple
label support `G.testedSupport T` via `MarkedPageCollar.compareParallel_simple_retract`. -/
def IntersectionSupport.ofParallelCollar (H : MarkedPageCollar pt G.vacuum G.read)
    (empty : ∀ l : G.Label, H.annuli.HasEmptyStrips l.link l.lift) (T : R.RightModule)
    (S : IntersectionSupport G.nodeInt (G.parallelSupport H T)) :
    IntersectionSupport G.nodeInt (G.testedSupport T) where
  upper := S.upper
  bounded l h q hs := S.bounded l h q (testedSupport_imp_parallelSupport H empty T hs)
  small l _ _ h q hs hn :=
    absurd hn (not_lt.mpr (S.nonnegative l h q (testedSupport_imp_parallelSupport H empty T hs)))
  large l _ _ := ⟨l, fun h q hs hn _ =>
    absurd hn (not_lt.mpr (S.nonnegative l h q (testedSupport_imp_parallelSupport H empty T hs)))⟩

/-- Transport an `IntersectionSupport` on the reflected cap-coend tests directly onto the
simple label support `G.testedSupport T`. -/
def IntersectionSupport.ofCapCoend {H : MarkedPageCollar pt G.vacuum G.read}
    (A : CollarCapAdjunction H) (empty : ∀ l : G.Label, H.annuli.HasEmptyStrips l.link l.lift)
    (T : R.RightModule) (S : IntersectionSupport G.nodeInt (A.capCoendSupport T)) :
    IntersectionSupport G.nodeInt (G.testedSupport T) where
  upper := S.upper
  bounded l h q hs := S.bounded l h q
    ((parallelSupport_iff_capCoendSupport A T l h q).mp
      (testedSupport_imp_parallelSupport H empty T hs))
  small l _ _ h q hs hn :=
    absurd hn (not_lt.mpr (S.nonnegative l h q
      ((parallelSupport_iff_capCoendSupport A T l h q).mp
        (testedSupport_imp_parallelSupport H empty T hs))))
  large l _ _ := ⟨l, fun h q hs hn _ =>
    absurd hn (not_lt.mpr (S.nonnegative l h q
      ((parallelSupport_iff_capCoendSupport A T l h q).mp
        (testedSupport_imp_parallelSupport H empty T hs))))⟩

/-- Build a `PageTestModel G` directly from `MarkedPageCollar`, nonpositive homological
truncations `UpperTruncation`, and `IntersectionSupport` on the parallel collar tests. -/
def PageTestModel.ofParallelCollarSupport (H : MarkedPageCollar pt G.vacuum G.read)
    (empty : ∀ l : G.Label, H.annuli.HasEmptyStrips l.link l.lift)
    (hR : R.NonpositiveHomological)
    (support : ∀ T : R.RightModule, T.CohGE 0 → ∀ n : ℕ,
      IntersectionSupport G.nodeInt (G.parallelSupport H (T.upperTruncation hR n))) :
    PageTestModel G :=
  PageTestModel.ofNonpositive hR fun T hT n =>
    IntersectionSupport.ofParallelCollar H empty (T.upperTruncation hR n) (support T hT n)

/-- Build a `PageTestModel G` directly from `CollarCapAdjunction`, nonpositive homological
truncations `UpperTruncation`, and `IntersectionSupport` on the reflected cap-coend tests. -/
def PageTestModel.ofCapCoendSupport {H : MarkedPageCollar pt G.vacuum G.read}
    (A : CollarCapAdjunction H) (empty : ∀ l : G.Label, H.annuli.HasEmptyStrips l.link l.lift)
    (hR : R.NonpositiveHomological)
    (support : ∀ T : R.RightModule, T.CohGE 0 → ∀ n : ℕ,
      IntersectionSupport G.nodeInt (A.capCoendSupport (T.upperTruncation hR n))) :
    PageTestModel G :=
  PageTestModel.ofNonpositive hR fun T hT n =>
    IntersectionSupport.ofCapCoend A empty (T.upperTruncation hR n) (support T hT n)

/-- Discharge `PageTestModel.relative_bound` directly from parallel-collar truncation bounds
via `MarkedPageCollar.simple_cohGE`. -/
theorem relative_bound_of_parallelCollarBounds (H : MarkedPageCollar pt G.vacuum G.read)
    (empty : ∀ l : G.Label, H.annuli.HasEmptyStrips l.link l.lift)
    (hR : R.NonpositiveHomological)
    (bounds : ∀ (T : R.RightModule), T.CohGE 0 → ∀ (n : ℕ) (l : G.Label),
      (DGCat.barTensor (T.upperTruncation hR n) (H.labelParallelTest l)).CohGE 0) :
    ∀ l : G.Label, (G.test l).HasRelativeBound 0 :=
  fun l => H.label_hasRelativeBound_of_truncations l (empty l) hR 0
    (fun T hT n => bounds T hT n l)

/-- Discharge `PageTestModel.relative_bound` directly from reflected cap-coend truncation
bounds via `CollarCapAdjunction.simple_cohGE`. -/
theorem relative_bound_of_capCoendBounds {H : MarkedPageCollar pt G.vacuum G.read}
    (A : CollarCapAdjunction H) (empty : ∀ l : G.Label, H.annuli.HasEmptyStrips l.link l.lift)
    (hR : R.NonpositiveHomological)
    (bounds : ∀ (T : R.RightModule), T.CohGE 0 → ∀ (n : ℕ) (l : G.Label),
      (DGCat.barTensor (T.upperTruncation hR n) (A.labelCapLeft l)).CohGE 0) :
    ∀ l : G.Label, (G.test l).HasRelativeBound 0 :=
  fun l => A.label_hasRelativeBound_of_truncations l (empty l) hR 0
    (fun T hT n => bounds T hT n l)

end LabelCollarSupport

end PageCalculation

/-! ### `CellResolution` compatibility with reflected collar retracts and upper truncations -/

section CellResolutionCollar

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj} {G : PageCalculation.PageTestGeometry R pt}

/-- Upgrade a `CellResolution G.test V` onto the reflected parallel collar tests
`fun l => H.labelParallelTest l` by composing each cell retraction with the bidegree-preserving
retract of `MarkedPageCollar.compareParallel_simple_retract`. -/
def CellResolution.toParallelCollar {V : R.LeftModule} (res : CellResolution G.test V)
    (H : PageCalculation.MarkedPageCollar pt G.vacuum G.read)
    (empty : ∀ l : G.Label, H.annuli.HasEmptyStrips l.link l.lift) :
    CellResolution (fun l : G.Label => H.labelParallelTest l) V where
  cell := res.cell
  label := res.label
  shift := res.shift
  filtration := res.filtration
  retract p n T := by
    obtain ⟨r, hrInj, hrDeg⟩ := res.retract p n T
    obtain ⟨sec, hsecInj, -, hsecHδ⟩ := H.label_simple_retract (res.label p n) (empty _) T
    exact ⟨sec.comp r, hsecInj.comp hrInj, fun d x hx => hsecHδ _ _ (hrDeg d x hx)⟩

/-- Upgrade a `CellResolution G.test V` onto the reflected cap-coend tests
`fun l => A.labelCapLeft l` via `CollarCapAdjunction.simple_retract`. -/
def CellResolution.toCapCoend {V : R.LeftModule} (res : CellResolution G.test V)
    {H : PageCalculation.MarkedPageCollar pt G.vacuum G.read}
    (A : PageCalculation.CollarCapAdjunction H)
    (empty : ∀ l : G.Label, H.annuli.HasEmptyStrips l.link l.lift) :
    CellResolution (fun l : G.Label => A.labelCapLeft l) V where
  cell := res.cell
  label := res.label
  shift := res.shift
  filtration := res.filtration
  retract p n T := by
    obtain ⟨r, hrInj, hrDeg⟩ := res.retract p n T
    let l := res.label p n
    obtain ⟨sec, hsecInj, -, hsecHδ⟩ :=
      A.simple_retract l.link l.lift (empty l) l.incl l.proj l.incl_closed l.proj_closed
        l.incl_deg l.proj_deg l.split T
    exact ⟨sec.comp r, hsecInj.comp hrInj, fun d x hx => hsecHδ _ _ (hrDeg d x hx)⟩

/-- `CellResolution` transfers parallel-collar lower bounds on a single test module `T` to `V`
via `MarkedPageCollar.simple_cohGE`. -/
theorem CellResolution.cohGE_of_parallelCollar {V : R.LeftModule} (res : CellResolution G.test V)
    (H : PageCalculation.MarkedPageCollar pt G.vacuum G.read)
    (empty : ∀ l : G.Label, H.annuli.HasEmptyStrips l.link l.lift) (T : R.RightModule)
    (h : ∀ l : G.Label, (DGCat.barTensor T (H.labelParallelTest l)).CohGE 0) :
    (DGCat.barTensor T V).CohGE 0 :=
  res.cohGE_tensor T fun l => H.label_simple_cohGE l (empty l) T 0 (h l)

/-- `CellResolution` transfers reflected cap-coend lower bounds on a single test module `T` to
`V` via `CollarCapAdjunction.simple_cohGE`. -/
theorem CellResolution.cohGE_of_capCoend {V : R.LeftModule} (res : CellResolution G.test V)
    {H : PageCalculation.MarkedPageCollar pt G.vacuum G.read}
    (A : PageCalculation.CollarCapAdjunction H)
    (empty : ∀ l : G.Label, H.annuli.HasEmptyStrips l.link l.lift) (T : R.RightModule)
    (h : ∀ l : G.Label, (DGCat.barTensor T (A.labelCapLeft l)).CohGE 0) :
    (DGCat.barTensor T V).CohGE 0 :=
  res.cohGE_tensor T fun l => A.label_simple_cohGE l (empty l) T 0 (h l)

/-- `CellResolution` discharges `V.HasRelativeBound 0` from truncation bounds on simple labels
over a homologically nonpositive algebra `R`. -/
theorem CellResolution.hasRelativeBound_of_truncations {V : R.LeftModule}
    (res : CellResolution G.test V) (hR : R.NonpositiveHomological)
    (h : ∀ T : R.RightModule, T.CohGE 0 → ∀ (n : ℕ) (l : G.Label),
      (DGCat.barTensor (T.upperTruncation hR n) (G.test l)).CohGE 0) :
    V.HasRelativeBound 0 :=
  res.hasRelativeBound fun l T hT =>
    PageCalculation.barTensor_cohGE_of_truncations hR T (G.test l) 0 (fun n => h T hT n l)

/-- `CellResolution` discharges `V.HasRelativeBound 0` from parallel-collar truncation bounds
via `MarkedPageCollar.simple_cohGE`. -/
theorem CellResolution.hasRelativeBound_of_parallelCollarTruncations {V : R.LeftModule}
    (res : CellResolution G.test V) (H : PageCalculation.MarkedPageCollar pt G.vacuum G.read)
    (empty : ∀ l : G.Label, H.annuli.HasEmptyStrips l.link l.lift)
    (hR : R.NonpositiveHomological)
    (h : ∀ T : R.RightModule, T.CohGE 0 → ∀ (n : ℕ) (l : G.Label),
      (DGCat.barTensor (T.upperTruncation hR n) (H.labelParallelTest l)).CohGE 0) :
    V.HasRelativeBound 0 :=
  res.hasRelativeBound (PageCalculation.relative_bound_of_parallelCollarBounds H empty hR h)

/-- `CellResolution` discharges `V.HasRelativeBound 0` from reflected cap-coend truncation
bounds via `CollarCapAdjunction.simple_cohGE`. -/
theorem CellResolution.hasRelativeBound_of_capCoendTruncations {V : R.LeftModule}
    (res : CellResolution G.test V) {H : PageCalculation.MarkedPageCollar pt G.vacuum G.read}
    (A : PageCalculation.CollarCapAdjunction H)
    (empty : ∀ l : G.Label, H.annuli.HasEmptyStrips l.link l.lift)
    (hR : R.NonpositiveHomological)
    (h : ∀ T : R.RightModule, T.CohGE 0 → ∀ (n : ℕ) (l : G.Label),
      (DGCat.barTensor (T.upperTruncation hR n) (A.labelCapLeft l)).CohGE 0) :
    V.HasRelativeBound 0 :=
  res.hasRelativeBound (PageCalculation.relative_bound_of_capCoendBounds A empty hR h)

/-- `CellResolution` discharges `V.HasRelativeBound 0` directly from `CubeSupportInputs` via
`PageTestModel.ofCubeSupportInputs`. -/
theorem CellResolution.hasRelativeBound_of_cubeSupportInputs {V : R.LeftModule}
    (res : CellResolution G.test V) (hR : R.NonpositiveHomological)
    (inputs : ∀ T : R.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.CubeSupportInputs G (T.upperTruncation hR n)) :
    V.HasRelativeBound 0 :=
  res.hasRelativeBound (PageCalculation.PageTestModel.ofCubeSupportInputs hR inputs).relative_bound

end CellResolutionCollar

/-! ### `CollarCubePageData` and `CollarCubePagePackage` assembly -/

section CollarCubeAssembly

variable {k : Type} [Field k] [CharZero k]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}

/-- **Truncation-compatible C11 marked-collar & surgery-cube page data** (nodes IV.1–IV.8):
connects `CubePageEstimateData M` (carrying `nonpositiveR3o`, `cubeInputs`, `resK`, `resCone`,
and diagram (13.1)) with the reflected three-annulus `MarkedPageCollar`, its empty-strip
condition on every placed label, and its `CollarCapAdjunction`. -/
structure CollarCubePageData (M : PolygonModule S) where
  /-- Underlying surgery-cube C11 page estimate data (`R'_o`, `pageGeometry`, `nonpositiveR3o`,
  `cubeInputs`, `resK`, `resCone`, and diagram (13.1) data). -/
  cubeData : CubePageEstimateData M
  /-- Reflected three-annulus marked collar on `cubeData.pageGeometry`. -/
  collar : PageCalculation.MarkedPageCollar cubeData.pt3o cubeData.pageGeometry.vacuum
    cubeData.pageGeometry.read
  /-- Every simple label's placed link has empty joining strips in the marked collar. -/
  emptyStrips : ∀ l : cubeData.pageGeometry.Label, collar.annuli.HasEmptyStrips l.link l.lift
  /-- Reflected cap-coend normalized adjunction attached to `collar`. -/
  capAdjunction : PageCalculation.CollarCapAdjunction collar

namespace CollarCubePageData

variable {M : PolygonModule S} (D : CollarCubePageData M)

/-- The truncation-compatible `PageTestModel` synthesized from `D.cubeData.cubeInputs` via
`PageTestModel.ofCubeSupportInputs`. -/
def pageTestModel : PageCalculation.PageTestModel D.cubeData.pageGeometry :=
  PageCalculation.PageTestModel.ofCubeSupportInputs D.cubeData.nonpositiveR3o D.cubeData.cubeInputs

/-- Extract `CubePageEstimateData M` directly from `CollarCubePageData M`. -/
def toCubePageEstimateData : CubePageEstimateData M :=
  D.cubeData

/-- Assemble `PageEstimateData M` from `CollarCubePageData M`. -/
def toPageEstimateData : PageEstimateData M :=
  D.cubeData.toPageEstimateData

/-- Upgrade the cap cell resolution `resK` onto the reflected parallel collar tests. -/
def resKParallel :
    CellResolution (fun l : D.cubeData.pageGeometry.Label => D.collar.labelParallelTest l)
      (D.cubeData.omit3o.restrictLeft S.Kmod) :=
  D.cubeData.resK.toParallelCollar D.collar D.emptyStrips

/-- Upgrade the cofiber cell resolution `resCone` onto the reflected parallel collar tests. -/
def resConeParallel :
    CellResolution (fun l : D.cubeData.pageGeometry.Label => D.collar.labelParallelTest l)
      (DGCat.LeftModule.cone ((D.cubeData.omit3o.restrictLeft S.Kmod).ofElement
        D.cubeData.pt3o D.cubeData.kO3 D.cubeData.kO3_closed D.cubeData.kO3_deg)) :=
  D.cubeData.resCone.toParallelCollar D.collar D.emptyStrips

/-- Upgrade the cap cell resolution `resK` onto the reflected cap-coend tests. -/
def resKCapCoend :
    CellResolution (fun l : D.cubeData.pageGeometry.Label => D.capAdjunction.labelCapLeft l)
      (D.cubeData.omit3o.restrictLeft S.Kmod) :=
  D.cubeData.resK.toCapCoend D.capAdjunction D.emptyStrips

/-- Upgrade the cofiber cell resolution `resCone` onto the reflected cap-coend tests. -/
def resConeCapCoend :
    CellResolution (fun l : D.cubeData.pageGeometry.Label => D.capAdjunction.labelCapLeft l)
      (DGCat.LeftModule.cone ((D.cubeData.omit3o.restrictLeft S.Kmod).ofElement
        D.cubeData.pt3o D.cubeData.kO3 D.cubeData.kO3_closed D.cubeData.kO3_deg)) :=
  D.cubeData.resCone.toCapCoend D.capAdjunction D.emptyStrips

/-- Sections X:11.2–11.6 (`TestBound`) directly from `CollarCubePageData`. -/
theorem testBound : D.toPageEstimateData.TestBound :=
  D.pageTestModel.relative_bound

/-- **Theorem X:11.1 (`BoundZero`)** directly from `CollarCubePageData` via
`PageEstimateData.boundZero_of_cubeSupportInputs`. -/
theorem boundZero : D.toPageEstimateData.BoundZero :=
  D.cubeData.boundZero

/-- **Theorem X:11.1_f (`LocalizedBoundZero`)** directly from `CollarCubePageData`. -/
theorem localizedBoundZero : D.toPageEstimateData.LocalizedBoundZero :=
  D.cubeData.localizedBoundZero

/-- Sections X:11.2–11.6 (`TestBound`) directly from parallel-collar truncation bounds via
`MarkedPageCollar.simple_cohGE` (without using `cubeInputs`). -/
theorem testBound_of_parallelCollarBounds
    (bounds : ∀ (T : D.cubeData.R3o.RightModule), T.CohGE 0 →
      ∀ (n : ℕ) (l : D.cubeData.pageGeometry.Label),
        (DGCat.barTensor (T.upperTruncation D.cubeData.nonpositiveR3o n)
          (D.collar.labelParallelTest l)).CohGE 0) :
    D.toPageEstimateData.TestBound :=
  PageCalculation.relative_bound_of_parallelCollarBounds D.collar D.emptyStrips
    D.cubeData.nonpositiveR3o bounds

/-- **Theorem X:11.1 (`BoundZero`)** directly from parallel-collar truncation bounds via
`MarkedPageCollar.simple_cohGE` and the cell resolutions `resK`, `resCone`. -/
theorem boundZero_of_parallelCollarBounds
    (bounds : ∀ (T : D.cubeData.R3o.RightModule), T.CohGE 0 →
      ∀ (n : ℕ) (l : D.cubeData.pageGeometry.Label),
        (DGCat.barTensor (T.upperTruncation D.cubeData.nonpositiveR3o n)
          (D.collar.labelParallelTest l)).CohGE 0) :
    D.toPageEstimateData.BoundZero :=
  D.toPageEstimateData.boundZero_of_testBound (D.testBound_of_parallelCollarBounds bounds)

/-- **Theorem X:11.1_f (`LocalizedBoundZero`)** directly from parallel-collar truncation bounds
via `MarkedPageCollar.simple_cohGE` and `markedLocalization`. -/
theorem localizedBoundZero_of_parallelCollarBounds
    (bounds : ∀ (T : D.cubeData.R3o.RightModule), T.CohGE 0 →
      ∀ (n : ℕ) (l : D.cubeData.pageGeometry.Label),
        (DGCat.barTensor (T.upperTruncation D.cubeData.nonpositiveR3o n)
          (D.collar.labelParallelTest l)).CohGE 0) :
    D.toPageEstimateData.LocalizedBoundZero :=
  D.toPageEstimateData.localizedBoundZero_of_boundZero
    (D.boundZero_of_parallelCollarBounds bounds)

/-- Sections X:11.2–11.6 (`TestBound`) directly from reflected cap-coend truncation bounds via
`CollarCapAdjunction.simple_cohGE`. -/
theorem testBound_of_capCoendBounds
    (bounds : ∀ (T : D.cubeData.R3o.RightModule), T.CohGE 0 →
      ∀ (n : ℕ) (l : D.cubeData.pageGeometry.Label),
        (DGCat.barTensor (T.upperTruncation D.cubeData.nonpositiveR3o n)
          (D.capAdjunction.labelCapLeft l)).CohGE 0) :
    D.toPageEstimateData.TestBound :=
  PageCalculation.relative_bound_of_capCoendBounds D.capAdjunction D.emptyStrips
    D.cubeData.nonpositiveR3o bounds

/-- **Theorem X:11.1 (`BoundZero`)** directly from reflected cap-coend truncation bounds via
`CollarCapAdjunction.simple_cohGE`. -/
theorem boundZero_of_capCoendBounds
    (bounds : ∀ (T : D.cubeData.R3o.RightModule), T.CohGE 0 →
      ∀ (n : ℕ) (l : D.cubeData.pageGeometry.Label),
        (DGCat.barTensor (T.upperTruncation D.cubeData.nonpositiveR3o n)
          (D.capAdjunction.labelCapLeft l)).CohGE 0) :
    D.toPageEstimateData.BoundZero :=
  D.toPageEstimateData.boundZero_of_testBound (D.testBound_of_capCoendBounds bounds)

/-- **Theorem X:11.1_f (`LocalizedBoundZero`)** directly from reflected cap-coend truncation
bounds via `CollarCapAdjunction.simple_cohGE`. -/
theorem localizedBoundZero_of_capCoendBounds
    (bounds : ∀ (T : D.cubeData.R3o.RightModule), T.CohGE 0 →
      ∀ (n : ℕ) (l : D.cubeData.pageGeometry.Label),
        (DGCat.barTensor (T.upperTruncation D.cubeData.nonpositiveR3o n)
          (D.capAdjunction.labelCapLeft l)).CohGE 0) :
    D.toPageEstimateData.LocalizedBoundZero :=
  D.toPageEstimateData.localizedBoundZero_of_boundZero (D.boundZero_of_capCoendBounds bounds)

/-- Assemble `PageEstimateData M` with `pageTests` built from parallel-collar
`IntersectionSupport` on nonpositive homological truncations. -/
def toPageEstimateDataOfParallelSupport
    (support : ∀ T : D.cubeData.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.IntersectionSupport D.cubeData.pageGeometry.nodeInt
        (D.cubeData.pageGeometry.parallelSupport D.collar
          (T.upperTruncation D.cubeData.nonpositiveR3o n))) :
    PageEstimateData M :=
  { D.toPageEstimateData with
    pageTests := PageCalculation.PageTestModel.ofParallelCollarSupport D.collar D.emptyStrips
      D.cubeData.nonpositiveR3o support }

/-- Assemble `PageEstimateData M` with `pageTests` built from reflected cap-coend
`IntersectionSupport` on nonpositive homological truncations. -/
def toPageEstimateDataOfCapCoendSupport
    (support : ∀ T : D.cubeData.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.IntersectionSupport D.cubeData.pageGeometry.nodeInt
        (D.capAdjunction.capCoendSupport (T.upperTruncation D.cubeData.nonpositiveR3o n))) :
    PageEstimateData M :=
  { D.toPageEstimateData with
    pageTests := PageCalculation.PageTestModel.ofCapCoendSupport D.capAdjunction D.emptyStrips
      D.cubeData.nonpositiveR3o support }

end CollarCubePageData

/-- **Complete C11 marked-collar & surgery-cube page package** (nodes IV.1–IV.12):
extends `CollarCubePageData M` with the signed vacuum boundary `volumeFixesKO`, assembling a
complete `PageEstimate M` and yielding Theorems X:11.1, X:11.1_f, and X:13.1
(`scalFin_injective`). -/
structure CollarCubePagePackage (M : PolygonModule S) extends CollarCubePageData M where
  /-- The geometric volume acts as the identity on the class of the empty filling
  (X l.8095–8127). -/
  volumeFixesKO : ∃ v, (M.Kf.obj M.ptf).d v =
    M.Kf.actL M.ptf M.ptf (M.volume M.ptf) M.kOf - M.kOf

/-! ## Section 3: Conditional C11 theorems given `CollarCubePagePackage` -/

namespace CollarCubePagePackage

variable {M : PolygonModule S} (P : CollarCubePagePackage M)

/-- Assemble `PageEstimate M` directly from `CollarCubePagePackage M`. -/
def toPageEstimate : PageEstimate M where
  toPageEstimateData := P.toPageEstimateData
  volume_fixes_kO := P.volumeFixesKO

/-- Assemble `PageEstimate M` from parallel-collar `IntersectionSupport` on truncations. -/
def toPageEstimateOfParallelSupport
    (support : ∀ T : P.cubeData.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.IntersectionSupport P.cubeData.pageGeometry.nodeInt
        (P.cubeData.pageGeometry.parallelSupport P.collar
          (T.upperTruncation P.cubeData.nonpositiveR3o n))) :
    PageEstimate M where
  toPageEstimateData := P.toPageEstimateDataOfParallelSupport support
  volume_fixes_kO := P.volumeFixesKO

/-- Assemble `PageEstimate M` from reflected cap-coend `IntersectionSupport` on truncations. -/
def toPageEstimateOfCapCoendSupport
    (support : ∀ T : P.cubeData.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.IntersectionSupport P.cubeData.pageGeometry.nodeInt
        (P.capAdjunction.capCoendSupport (T.upperTruncation P.cubeData.nonpositiveR3o n))) :
    PageEstimate M where
  toPageEstimateData := P.toPageEstimateDataOfCapCoendSupport support
  volume_fixes_kO := P.volumeFixesKO

/-- **Theorem X:11.1 (`PageEstimate.thm_11_1`)** directly from `CollarCubePagePackage`. -/
theorem thm_11_1 :
    (P.cubeData.omit3o.restrictLeft S.Kmod).HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone ((P.cubeData.omit3o.restrictLeft S.Kmod).ofElement
        P.cubeData.pt3o P.cubeData.kO3 P.cubeData.kO3_closed P.cubeData.kO3_deg)).HasRelativeBound
          0 :=
  P.toPageEstimate.thm_11_1

/-- **Theorem X:11.1_f (`localized_page_estimate`)** directly from `CollarCubePagePackage`. -/
theorem localized_page_estimate :
    (P.cubeData.omit3f.restrictLeft M.Kf).HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone ((P.cubeData.omit3f.restrictLeft M.Kf).ofElement
        (P.cubeData.lower.obj P.cubeData.ptF)
        (M.Kf.elemAt P.cubeData.lower_pt M.kOf)
        (M.Kf.elemAt_closed P.cubeData.lower_pt M.kOf_closed)
        (M.Kf.elemAt_deg P.cubeData.lower_pt M.kOf_deg))).HasRelativeBound 0 :=
  PageCalculation.localized_page_estimate P.toPageEstimate

/-- **Theorem X:13.1 (`PageEstimate.thm_13_1`)** directly from `CollarCubePagePackage`. -/
theorem thm_13_1 (P : CollarCubePagePackage M) :
    M.Wfin.CohGE 0 ∧
      ∀ ξ ∈ (M.Nf.obj M.ptf).Hδ 0, ((M.sectors.toRight false).app M.ptf).mapH ξ = 0 →
        M.sewKO ξ = 0 → ξ = 0 :=
  P.toPageEstimate.thm_13_1

/-- **Theorem X:13.1 (`scalFin_injective`)** directly from `CollarCubePagePackage`. -/
theorem scalFin_injective (P : CollarCubePagePackage M) : Function.Injective M.scalFin :=
  P.toPageEstimate.scalFin_injective

/-- **Theorem X:11.1** directly from `CollarCubePagePackage` + `MarkedPageCollar.simple_cohGE`
on parallel-collar truncations (independent of `cubeInputs`). -/
theorem thm_11_1_of_parallelCollarBounds
    (bounds : ∀ (T : P.cubeData.R3o.RightModule), T.CohGE 0 →
      ∀ (n : ℕ) (l : P.cubeData.pageGeometry.Label),
        (DGCat.barTensor (T.upperTruncation P.cubeData.nonpositiveR3o n)
          (P.collar.labelParallelTest l)).CohGE 0) :
    (P.cubeData.omit3o.restrictLeft S.Kmod).HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone ((P.cubeData.omit3o.restrictLeft S.Kmod).ofElement
        P.cubeData.pt3o P.cubeData.kO3 P.cubeData.kO3_closed P.cubeData.kO3_deg)).HasRelativeBound
          0 :=
  P.boundZero_of_parallelCollarBounds bounds

/-- **Theorem X:11.1_f** directly from `CollarCubePagePackage` + `MarkedPageCollar.simple_cohGE`
on parallel-collar truncations. -/
theorem localized_page_estimate_of_parallelCollarBounds
    (bounds : ∀ (T : P.cubeData.R3o.RightModule), T.CohGE 0 →
      ∀ (n : ℕ) (l : P.cubeData.pageGeometry.Label),
        (DGCat.barTensor (T.upperTruncation P.cubeData.nonpositiveR3o n)
          (P.collar.labelParallelTest l)).CohGE 0) :
    (P.cubeData.omit3f.restrictLeft M.Kf).HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone ((P.cubeData.omit3f.restrictLeft M.Kf).ofElement
        (P.cubeData.lower.obj P.cubeData.ptF)
        (M.Kf.elemAt P.cubeData.lower_pt M.kOf)
        (M.Kf.elemAt_closed P.cubeData.lower_pt M.kOf_closed)
        (M.Kf.elemAt_deg P.cubeData.lower_pt M.kOf_deg))).HasRelativeBound 0 :=
  P.localizedBoundZero_of_parallelCollarBounds bounds

/-- **Theorem X:13.1** directly from `CollarCubePagePackage` + `MarkedPageCollar.simple_cohGE`
on parallel-collar truncations. -/
theorem thm_13_1_of_parallelCollarBounds
    (bounds : ∀ (T : P.cubeData.R3o.RightModule), T.CohGE 0 →
      ∀ (n : ℕ) (l : P.cubeData.pageGeometry.Label),
        (DGCat.barTensor (T.upperTruncation P.cubeData.nonpositiveR3o n)
          (P.collar.labelParallelTest l)).CohGE 0) :
    M.Wfin.CohGE 0 ∧
      ∀ ξ ∈ (M.Nf.obj M.ptf).Hδ 0, ((M.sectors.toRight false).app M.ptf).mapH ξ = 0 →
        M.sewKO ξ = 0 → ξ = 0 :=
  P.toPageEstimate.thm_13_1_of_localizedBoundZero
    (P.localizedBoundZero_of_parallelCollarBounds bounds)

/-- **Theorem X:13.1 (`scalFin_injective`)** directly from `CollarCubePagePackage` +
`MarkedPageCollar.simple_cohGE` on parallel-collar truncations. -/
theorem scalFin_injective_of_parallelCollarBounds
    (bounds : ∀ (T : P.cubeData.R3o.RightModule), T.CohGE 0 →
      ∀ (n : ℕ) (l : P.cubeData.pageGeometry.Label),
        (DGCat.barTensor (T.upperTruncation P.cubeData.nonpositiveR3o n)
          (P.collar.labelParallelTest l)).CohGE 0) :
    Function.Injective M.scalFin := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := (P.thm_13_1_of_parallelCollarBounds bounds).2 (M.scal a) (M.thm_10_6_degree a)
    (M.thm_10_6_positive a) ha
  exact (injective_iff_map_eq_zero M.scal).mp M.thm_10_6_injective a h

/-- **Theorem X:11.1** directly from `CollarCubePagePackage` + `CollarCapAdjunction.simple_cohGE`
on reflected cap-coend truncations. -/
theorem thm_11_1_of_capCoendBounds
    (bounds : ∀ (T : P.cubeData.R3o.RightModule), T.CohGE 0 →
      ∀ (n : ℕ) (l : P.cubeData.pageGeometry.Label),
        (DGCat.barTensor (T.upperTruncation P.cubeData.nonpositiveR3o n)
          (P.capAdjunction.labelCapLeft l)).CohGE 0) :
    (P.cubeData.omit3o.restrictLeft S.Kmod).HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone ((P.cubeData.omit3o.restrictLeft S.Kmod).ofElement
        P.cubeData.pt3o P.cubeData.kO3 P.cubeData.kO3_closed P.cubeData.kO3_deg)).HasRelativeBound
          0 :=
  P.boundZero_of_capCoendBounds bounds

/-- **Theorem X:11.1_f** directly from `CollarCubePagePackage` +
`CollarCapAdjunction.simple_cohGE` on reflected cap-coend truncations. -/
theorem localized_page_estimate_of_capCoendBounds
    (bounds : ∀ (T : P.cubeData.R3o.RightModule), T.CohGE 0 →
      ∀ (n : ℕ) (l : P.cubeData.pageGeometry.Label),
        (DGCat.barTensor (T.upperTruncation P.cubeData.nonpositiveR3o n)
          (P.capAdjunction.labelCapLeft l)).CohGE 0) :
    (P.cubeData.omit3f.restrictLeft M.Kf).HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone ((P.cubeData.omit3f.restrictLeft M.Kf).ofElement
        (P.cubeData.lower.obj P.cubeData.ptF)
        (M.Kf.elemAt P.cubeData.lower_pt M.kOf)
        (M.Kf.elemAt_closed P.cubeData.lower_pt M.kOf_closed)
        (M.Kf.elemAt_deg P.cubeData.lower_pt M.kOf_deg))).HasRelativeBound 0 :=
  P.localizedBoundZero_of_capCoendBounds bounds

/-- **Theorem X:13.1** directly from `CollarCubePagePackage` +
`CollarCapAdjunction.simple_cohGE` on reflected cap-coend truncations. -/
theorem thm_13_1_of_capCoendBounds
    (bounds : ∀ (T : P.cubeData.R3o.RightModule), T.CohGE 0 →
      ∀ (n : ℕ) (l : P.cubeData.pageGeometry.Label),
        (DGCat.barTensor (T.upperTruncation P.cubeData.nonpositiveR3o n)
          (P.capAdjunction.labelCapLeft l)).CohGE 0) :
    M.Wfin.CohGE 0 ∧
      ∀ ξ ∈ (M.Nf.obj M.ptf).Hδ 0, ((M.sectors.toRight false).app M.ptf).mapH ξ = 0 →
        M.sewKO ξ = 0 → ξ = 0 :=
  P.toPageEstimate.thm_13_1_of_localizedBoundZero
    (P.localizedBoundZero_of_capCoendBounds bounds)

/-- **Theorem X:13.1 (`scalFin_injective`)** directly from `CollarCubePagePackage` +
`CollarCapAdjunction.simple_cohGE` on reflected cap-coend truncations. -/
theorem scalFin_injective_of_capCoendBounds
    (bounds : ∀ (T : P.cubeData.R3o.RightModule), T.CohGE 0 →
      ∀ (n : ℕ) (l : P.cubeData.pageGeometry.Label),
        (DGCat.barTensor (T.upperTruncation P.cubeData.nonpositiveR3o n)
          (P.capAdjunction.labelCapLeft l)).CohGE 0) :
    Function.Injective M.scalFin := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := (P.thm_13_1_of_capCoendBounds bounds).2 (M.scal a) (M.thm_10_6_degree a)
    (M.thm_10_6_positive a) ha
  exact (injective_iff_map_eq_zero M.scal).mp M.thm_10_6_injective a h

end CollarCubePagePackage

end CollarCubeAssembly

/-! ### Connecting `CollarCubePageData` to `CubeDetectionInputs` and `DetectionSetup` -/

section CollarDetectionWiring

/-- Dependent C6–C11 construction inputs on `G : DerivedGluingTheory ℂ` powered by
`CollarCubePageData` (combining `MarkedPageCollar`, `CollarCapAdjunction`, `UpperTruncation`,
and `CubeSupportInputs`). -/
structure CollarDetectionInputs (G : DerivedGluingTheory ℂ) where
  /-- C6: the sphere and its based exterior marking (X 815–963). -/
  c6 : DetectionManifold
  /-- C7: the pin and based page loops on these bars (X 1330–1468, 1998–2004). -/
  c7 : DetectionPin (k := ℂ) c6
  /-- C8: ordinary comparison, vacuum sewing and page refinement (X 1991–2028, 8164–8169). -/
  c8 : DetectionVacuum G c6 c7
  /-- C9: the meridional annular theory (X 1752–1760). -/
  c9 : AnnularTheory ℂ
  /-- C9's comparison with this disk theory (X 1752–1760). -/
  c9Comparison : AnnularComparison G.gl2 c9
  /-- C10: the polygon sector data (X 6498–6523). -/
  c10Sector : PolygonSectorData c8.sewing
  /-- C10 uses the chosen C9 theory (X 6498–6523). -/
  c10Annular : c10Sector.annular = c9
  /-- C10 uses the same C9 comparison (X 6498–6523). -/
  c10Comparison : (c10Annular ▸ c10Sector.annularTie) = c9Comparison
  /-- C10: horizontal cuts and geometric module markings (X 8096–8127). -/
  c10Markings : SeamVolume.GeometricModules c10Sector
  /-- C11: marked-collar, cap-coend, and surgery-cube page estimate data (X 6741–7632). -/
  c11CollarData : CollarCubePageData c10Markings.polygon

namespace CollarDetectionInputs

variable {G : DerivedGluingTheory ℂ} (inputs : CollarDetectionInputs G)

/-- Assemble `CubeDetectionInputs G` from `CollarDetectionInputs G`. -/
def toCubeDetectionInputs : CubeDetectionInputs G where
  c6 := inputs.c6
  c7 := inputs.c7
  c8 := inputs.c8
  c9 := inputs.c9
  c9Comparison := inputs.c9Comparison
  c10Sector := inputs.c10Sector
  c10Annular := inputs.c10Annular
  c10Comparison := inputs.c10Comparison
  c10Markings := inputs.c10Markings
  c11CubeEstimates := inputs.c11CollarData.toCubePageEstimateData

/-- Assemble `DetectionInputs G` from `CollarDetectionInputs G`. -/
def toDetectionInputs : DetectionInputs G :=
  inputs.toCubeDetectionInputs.toDetectionInputs

/-- Assemble `DetectionSetup G` directly from `CollarDetectionInputs G`. -/
def toSetup : DetectionSetup G :=
  inputs.toCubeDetectionInputs.toSetup

/-- Assemble `CollarCubePagePackage inputs.c10Markings.polygon` by supplying the volume-fixes-kO
boundary from `inputs.c10Markings.page`. -/
def toCollarCubePagePackage : CollarCubePagePackage inputs.c10Markings.polygon where
  toCollarCubePageData := inputs.c11CollarData
  volumeFixesKO :=
    (inputs.c10Markings.page inputs.c11CollarData.toPageEstimateData).volume_fixes_kO

/-- **Theorem X:11.1** directly from `CollarDetectionInputs`. -/
theorem thm_11_1 : inputs.c11CollarData.toPageEstimateData.BoundZero :=
  inputs.toCollarCubePagePackage.thm_11_1

/-- **Theorem X:11.1_f** directly from `CollarDetectionInputs`. -/
theorem localized_page_estimate : inputs.c11CollarData.toPageEstimateData.LocalizedBoundZero :=
  inputs.toCollarCubePagePackage.localized_page_estimate

/-- **Theorem X:13.1** directly from `CollarDetectionInputs`. -/
theorem thm_13_1 :
    inputs.c10Markings.polygon.Wfin.CohGE 0 ∧
      ∀ ξ ∈ (inputs.c10Markings.polygon.Nf.obj inputs.c10Markings.polygon.ptf).Hδ 0,
        ((inputs.c10Markings.polygon.sectors.toRight false).app
          inputs.c10Markings.polygon.ptf).mapH ξ = 0 →
        inputs.c10Markings.polygon.sewKO ξ = 0 → ξ = 0 :=
  inputs.toCollarCubePagePackage.thm_13_1

/-- **Theorem X:13.1 (`scalFin_injective`)** directly from `CollarDetectionInputs`. -/
theorem scalFin_injective : Function.Injective inputs.c10Markings.polygon.scalFin :=
  inputs.toCollarCubePagePackage.scalFin_injective

/-- **Theorem X:1.2 (Torus detection)** directly from `CollarDetectionInputs`. -/
theorem torus_detection : LinearIndependent ℂ inputs.toSetup.torusClass :=
  inputs.toCubeDetectionInputs.torus_detection

/-- **Theorem X:1.1(1)** directly from `CollarDetectionInputs`. -/
theorem torusPairs_linearIndependent :
    LinearIndependent ℂ
      (G.lasagna.torusPairs inputs.c6.sphere.X inputs.c6.sphere.o (inputs.c6.sphere.cap 0)) :=
  inputs.toCubeDetectionInputs.torusPairs_linearIndependent

/-- **Theorem X:1.1(2)** ("not diffeomorphic to `S⁴`") directly from `CollarDetectionInputs`. -/
theorem isEmpty_diffeo : IsEmpty (inputs.c6.sphere.X.Diffeo standardS4) :=
  inputs.toCubeDetectionInputs.isEmpty_diffeo

end CollarDetectionInputs

/-- Conditional negation of Mathlib's 4-dimensional smooth Poincaré statement given a derived
gluing theory `G` and `inputs : CollarDetectionInputs G`. Does not construct an inhabitant of
`CollarDetectionInputs G`. -/
theorem smooth_poincare_dimension_four_false_of_collarInputs (G : DerivedGluingTheory ℂ)
    (inputs : CollarDetectionInputs G) :
    ¬ ∀ (M : Type) [TopologicalSpace M] [T2Space M],
      ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4 :=
  smooth_poincare_dimension_four_false_of_cubeInputs G inputs.toCubeDetectionInputs

end CollarDetectionWiring

end ExoticS4
