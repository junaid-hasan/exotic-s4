/-
Assembly for Geometric Foundation #3: boundary-parallel bar Heegaard splittings,
boundary-handle foot transport, embedded pants-cuff return & factorization chains,
satellite compact-to-placed regular exterior & smooth cuff parametrization, and
narrow-marking pants-relation transcendence toward `MatchedPin` and `Detection`.
-/
import ExoticS4.Paper.Manifold.BarHeegaard
import ExoticS4.Paper.Manifold.BarBoundaryHandleTransport
import ExoticS4.Paper.Manifold.SignedCutCollar
import ExoticS4.Paper.Manifold.PolygonSectorCollar
import ExoticS4.Paper.Manifold.DrilledBarRetainedPerimeter
import ExoticS4.Paper.Manifold.PantsCuffReturn
import ExoticS4.Paper.Manifold.PantsCuffFactorizations
import ExoticS4.Paper.Manifold.PantsCuffReturnChains
import ExoticS4.Paper.Manifold.PantsCuffCutFour
import ExoticS4.Paper.Manifold.PantsCuffChartTransport
import ExoticS4.Paper.Manifold.SatelliteInnerEdgeStrips
import ExoticS4.Paper.Manifold.SatellitePreferredSixLegs
import ExoticS4.Paper.Manifold.SatelliteSmoothCuffParam
import ExoticS4.Paper.Manifold.SatelliteRoundedTorusRegions
import ExoticS4.Paper.Manifold.SatelliteRegularExterior
import ExoticS4.Paper.MatchedPin
import ExoticS4.Paper.Construction

/-!
# Bar Heegaard, Pants-Cuff Return, Satellite Placed Cuff & Narrow-Marking Assembly

This module attacks **Geometric Foundation #3** (`blueprint/spikes/GEOMETRIC-INPUTS.md`,
lines 25–26 & 39) across four unified components:

1. **Boundary-Parallel Bar Heegaard & Handle-Foot Transport (`BarHeegaardCollarPackage`)**:
   Unifies `BarHeegaard`, `BarBoundaryHandleTransport`, `SignedCutCollar`,
   `PolygonSectorCollar`, and `DrilledBarRetainedPerimeter`. Proves that every
   `CollaredGenusTwoEnd` is `SigmaCompactSpace`, enabling ambient compactly supported
   diffeotopy transport of boundary-handle feet from `range H.boundaryMap` onto the
   boundary-parallel splitting surface `range (H.boundaryParallelSurface hh).incl` (routing
   co-core feet off the forbidden boundary locus of `DrilledTube.coCore_requires_routing`),
   couples `SignedCutCollar` with `PlacedHandleBar`, glues cumulative-frame polygon sector
   charts into a smooth `PolygonCap.Collar`, and bundles calibrated bar-03 perimeter transport.

2. **Embedded Pants-Cuff Return & Longitudinal Chain Factorization (`PantsCuffReturnPackage`)**:
   Assembles `PantsCuffReturn`, `PantsCuffFactorizations`, `PantsCuffReturnChains`,
   `PantsCuffCutFour`, and `PantsCuffChartTransport`: closed embedding of the auxiliary
   return torus disjoint from the primary annulus, non-contractible midtime longitudes and
   cut-bank localization, joint Thom lift agreeing at both ends, top 4-cycle and longitudinal
   chain identity on `ReturnChains`, full exactness and contracting homotopy of the quantum-4
   cut slice `CutFour`, vanishing of quantum-4 homology on aperture factorization bars, and
   explicit chart-transport nullhomotopies for signed dot collisions.

3. **Satellite Compact-to-Placed Regular Exterior, Six-Leg Frame & Smooth Cuff
   Parametrization (`SatelliteCompactCuffModel`, `SatellitePlacedCuffPackage`)**:
   Combines `SatelliteRegularExterior`, `SatelliteRoundedTorusRegions`,
   `SatelliteInnerEdgeStrips`, `SatellitePreferredSixLegs`, and `SatelliteSmoothCuffParam`
   on the compact satellite model `MarkedSatellite.Bar p hp` and connects boundary-respecting
   placements into `PlacedHandleBar` and `MarkedBarSpace`, establishing
   the placed regular companion exterior image in the nonnegative bar side, the First Lemma
   meridian-strip transport identity, and calibrated external-cuff commutators.

4. **Narrow-Marking Pants-Relation Bridge to `MatchedPin`
   (`barPants_narrowMarking_transcendence`, `placedBar_narrowMarking_transcendence`)**:
   Connects `BarPantsDecomposition.cuffClass` directly to `NarrowMarking.pants_relation`,
   `NarrowMarking.transcendental_geometric_sq_trace`, non-rationality (and `tr² ≠ 4`) of
   every geometric cuff trace, `MatchedPin.exists_tangent`, and positive-side placement of
   the splitting surface inside `KnotBarSphere`.
-/

set_option autoImplicit false

open Set Topology Metric TopologicalSpace CategoryTheory Limits
open scoped Manifold ContDiff unitInterval commutatorElement

namespace ExoticS4.Paper.Manifold.BarHeegaardPantsAssembly

noncomputable section

/-! ### Part 1: Boundary-Parallel Bar Heegaard & Handle-Foot Transport -/

section BarHeegaardCollar

open ExoticS4.KnotBar
open ExoticS4.KnotBar.Satellite.MarkedSatellite

/-- Every collared genus-two end is `SigmaCompactSpace`, exhausted by its compact core and the
compact nonnegative collar slabs `boundary × [0, n]` (X l.652–656). -/
theorem collaredEnd_sigmaCompact (H : CollaredGenusTwoEnd) : SigmaCompactSpace H.carrier := by
  refine ⟨⟨fun n ↦ H.core ∪ H.collar '' ((univ : Set H.boundary.carrier) ×ˢ Icc (0 : ℝ) n),
    fun n ↦ H.compact_core.union
      ((isCompact_univ.prod isCompact_Icc).image H.continuous_collar), ?_⟩⟩
  ext x
  simp only [mem_iUnion, mem_union, mem_univ, iff_true]
  have hx : x ∈ H.core ∪ H.collar '' {p | 0 ≤ p.2} := H.core_cover ▸ mem_univ x
  rcases hx with hcore | ⟨p, hp, rfl⟩
  · exact ⟨0, Or.inl hcore⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge p.2
    exact ⟨n, Or.inr ⟨p, ⟨mem_univ _, hp, hn⟩, rfl⟩⟩

/-- Ambient compactly supported diffeotopy transporting compact boundary-handle feet from the
marked boundary `range H.boundaryMap` onto the boundary-parallel Heegaard surface at negative
collar level `height < 0`, while fixing a prescribed closed set `fixed` pointwise (Foundation #3
First Lemma, X l.1448–1455). -/
theorem exists_boundaryHandle_foot_transport (H : CollaredGenusTwoEnd)
    {height : ℝ} (hh : height < 0)
    {feet : Set H.boundary.carrier} (hfeet : IsCompact feet)
    {fixed : Set H.carrier} (hfixed : IsClosed fixed)
    (havoid : ∀ (t : I) (x : H.boundary.carrier),
      x ∈ feet → H.collar (x, height * (t : ℝ)) ∉ fixed) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, ℂ × ℝ) ∞ H.carrier,
      ∃ support : Set H.carrier, IsCompact support ∧
        (∀ (t : I) (y : H.carrier), y ∉ support → Φ (t, y) = y) ∧
        (∀ (t : I) (x : H.boundary.carrier), x ∈ feet →
          Φ (t, H.boundaryMap x) =
            H.collar (x, height * (unitInterval.smoothTransition t).val)) ∧
        (∀ (x : H.boundary.carrier), x ∈ feet →
          Φ.final (H.boundaryMap x) = (H.boundaryParallelSurface hh).incl x) ∧
        (∀ (t : I) (y : H.carrier), y ∈ fixed → Φ (t, y) = y) := by
  let _ : SigmaCompactSpace H.carrier := collaredEnd_sigmaCompact H
  have havoid' : ∀ (t : I) (x : H.boundary.carrier),
      x ∈ feet → H.collar (x, 0 + (height - 0) * t.val) ∉ fixed := by
    intro t x hx
    simpa only [zero_add, sub_zero] using havoid t x hx
  obtain ⟨Φ, K, hK, hsupp, hmove, hfix⟩ := exists_move_boundaryHandle_feet H.collar
    H.collar_source H.collar_smooth H.collar_symm_smooth hfeet hfixed 0 height havoid'
  refine ⟨Φ, K, hK, hsupp, ?_, ?_, hfix⟩
  · intro t x hx
    simpa only [CollaredGenusTwoEnd.boundaryMap, ContinuousMap.coe_mk, zero_add, sub_zero] using
      hmove t x hx
  · intro x hx
    have h1 := hmove 1 x hx
    rw [TauCeti.Diffeotopy.final_apply]
    change Φ (1, H.collar (x, 0)) = H.collar (x, height)
    rw [h1]
    simp only [Set.Icc.coe_one, unitInterval.smoothTransition_one, zero_add, sub_zero, mul_one]

/-- After boundary-handle transport to negative level `height < 0`, every transported foot lies
on the splitting surface `range split.surface.incl` and hence in the positive handlebody
`split.positive` (resolving the boundary obstruction of `positive_disjoint_boundary` and
`DrilledTube.coCore_requires_routing`, X l.1448–1455). -/
theorem transported_foot_mem_boundaryParallel_positive (H : CollaredGenusTwoEnd)
    {height : ℝ} (hh : height < 0)
    (hclosedRay : IsClosed (H.collar '' {p | height ≤ p.2}))
    (disks : BarDiskSystem (H.boundaryParallelSurface hh) (H.boundaryParallelCore height) 2)
    (complete : disks.cutSide ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {Φ : TauCeti.Diffeotopy 𝓘(ℝ, ℂ × ℝ) ∞ H.carrier} {x : H.boundary.carrier}
    (hfinal : Φ.final (H.boundaryMap x) = (H.boundaryParallelSurface hh).incl x) :
    let split := H.boundaryParallelSplitting hh hclosedRay disks complete
    Φ.final (H.boundaryMap x) ∈ split.positive ∧
      Φ.final (H.boundaryMap x) ∈ range split.surface.incl ∧
      H.boundaryMap x ∉ split.positive := by
  intro split
  have hsurf : Φ.final (H.boundaryMap x) ∈ range split.surface.incl := ⟨x, hfinal.symm⟩
  have hpos : Φ.final (H.boundaryMap x) ∈ split.positive :=
    (split.meets ▸ hsurf).1
  have hnot : H.boundaryMap x ∉ split.positive := fun hp ↦
    Set.disjoint_left.mp split.positive_disjoint_boundary hp ⟨x, rfl⟩
  exact ⟨hpos, hsurf, hnot⟩

/-- On a closed four-manifold cut by a `SignedCutCollar`, the compact closed piece of any
placed handle bar avoids the entire negative bank, and the interior of the compact piece
(in particular every embedded `BarHeegaardSurface`) avoids both the negative bank and the
cut face (X l.457–462, 624–656, 711–715). -/
theorem placedHandleBar_signedCutCollar_separation {X : ClosedSmooth4}
    (C : SignedCutCollar X) {B : BarGroups} {i : Fin 3}
    (P : PlacedHandleBar C.cut B i) :
    (∀ (z : Circle) (p : P.marked.space.carrier),
      p ∈ P.marked.space.closedPiece → P.place (z, p) ∉ C.negativeBank) ∧
    (∀ (z : Circle) (p : P.marked.space.carrier),
      p ∈ interior P.marked.space.closedPiece →
        P.place (z, p) ∉ C.negativeBank ∧ P.place (z, p) ∉ C.cut.Face) ∧
    (∀ {g : ℕ} (S : BarHeegaardSurface P.marked.space g) (z : Circle) (s : S.carrier),
      0 < C.cut.f (P.place (z, S.incl s)) ∧
        P.place (z, S.incl s) ∉ C.negativeBank ∧
        P.place (z, S.incl s) ∉ C.cut.Face) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z p hp hneg
    exact not_lt_of_ge (P.closedPiece_nonneg z p hp) (C.cut_neg hneg)
  · intro z p hp
    have hpos : 0 < C.cut.f (P.place (z, p)) := P.interior_pos z p hp
    refine ⟨fun hneg ↦ not_lt_of_ge hpos.le (C.cut_neg hneg), fun hface ↦ ?_⟩
    have hzero : C.cut.f (P.place (z, p)) = 0 := hface
    exact hpos.ne' hzero
  · intro g S z s
    have hint : S.incl s ∈ interior P.marked.space.closedPiece :=
      S.range_subset ⟨s, rfl⟩
    have hpos : 0 < C.cut.f (P.place (z, S.incl s)) := P.interior_pos z (S.incl s) hint
    refine ⟨hpos, fun hneg ↦ not_lt_of_ge hpos.le (C.cut_neg hneg), fun hface ↦ ?_⟩
    have hzero : C.cut.f (P.place (z, S.incl s)) = 0 := hface
    exact hpos.ne' hzero

/-- Assemble a smooth marked polygon-cap annular collar from a family of smooth sector charts
expressed in cumulative polygon frames `PolygonCap.framedSectorChart` (X l.692–711). -/
theorem exists_framedPolygonCollar {ι W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [Nonempty W]
    (j : Fin 4)
    (e : ι → OpenPartialHomeomorph W PolygonCap.Cap)
    (L R : ι → List (Matrix (Fin 2) (Fin 2) ℤ))
    (hmatch : ∀ i, polygonMatches j = L i ++ R i)
    (hcover : (⋃ i, (PolygonCap.framedSectorChart (e i) j (L i) (R i) (hmatch i)).target) =
      PolygonCap.annulus)
    (hagree : ∀ i k x, x ∈ (e i).source → x ∈ (e k).source →
      PolygonCap.framedSectorChart (e i) j (L i) (R i) (hmatch i) x =
        PolygonCap.framedSectorChart (e k) j (L k) (R k) (hmatch k) x)
    (hinj : ∀ i k x y, x ∈ (e i).source → y ∈ (e k).source →
      PolygonCap.framedSectorChart (e i) j (L i) (R i) (hmatch i) x =
        PolygonCap.framedSectorChart (e k) j (L k) (R k) (hmatch k) y → x = y)
    (hsmooth : letI := PolygonCap.capChartedSpace; ∀ i,
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (e i) (e i).source ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (e i).symm (e i).target) :
    ∃ C : PolygonCap.Collar W,
      C.chart.source = (⋃ i, (e i).source) ∧ C.IsSmooth ∧
      (∀ i x, x ∈ (e i).source →
        C.chart x = PolygonCap.framedSectorChart (e i) j (L i) (R i) (hmatch i) x) ∧
      (∀ i z, z ∈ (PolygonCap.framedSectorChart (e i) j (L i) (R i) (hmatch i)).target →
        C.chart.symm z =
          (PolygonCap.framedSectorChart (e i) j (L i) (R i) (hmatch i)).symm z) := by
  let F : ι → OpenPartialHomeomorph W PolygonCap.Cap :=
    fun i ↦ PolygonCap.framedSectorChart (e i) j (L i) (R i) (hmatch i)
  have hsrc : ∀ i, (F i).source = (e i).source :=
    fun i ↦ PolygonCap.framedSectorChart_source (e i) j (L i) (R i) (hmatch i)
  obtain ⟨C, hCsrc, hCsm, hCfwd, hCinv⟩ := PolygonCap.collar_of_sectorCharts F hcover
    (fun i k x hi hk ↦ hagree i k x ((hsrc i) ▸ hi) ((hsrc k) ▸ hk))
    (fun i k x y hx hy heq ↦ hinj i k x y ((hsrc i) ▸ hx) ((hsrc k) ▸ hy) heq)
    (fun i ↦ PolygonCap.framedSectorChart_smooth (e i) j (L i) (R i) (hmatch i) (hsmooth i))
  refine ⟨C, ?_, hCsm, fun i x hx ↦ hCfwd i x ((hsrc i).symm ▸ hx), hCinv⟩
  simpa only [hsrc] using hCsrc

/-- Adjacent framed sector charts related by a single strip-monomial transition agree on their
common collar value (X l.692–709). -/
theorem framedPolygonCollar_step_agree {W : Type} [TopologicalSpace W]
    (C : PolygonCap.Collar W) (j : Fin 4)
    (e e' : OpenPartialHomeomorph W PolygonCap.Cap)
    (L R : List (Matrix (Fin 2) (Fin 2) ℤ)) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (h : polygonMatches j = (L ++ [A]) ++ R) (x : W)
    (hC : C.chart x = PolygonCap.framedSectorChart e j (L ++ [A]) R h x)
    (hstep : e' x = (PolygonCap.torusMonomial A (e x).1, (e x).2)) :
    C.chart x =
      PolygonCap.framedSectorChart e' j L (A :: R) (h.trans (List.append_assoc L [A] R)) x :=
  hC.trans (PolygonCap.framedSectorChart_step e e' j L R A h x hstep)

/-- Unified Geometric Foundation #3 package on bar `03` of a `KnotBarSphere`:
combines the boundary-parallel genus-2 `BarHeegaardSplitting`, ambient boundary-handle foot
transport, `SignedCutCollar` separation, and calibrated physical exterior placement with
retained positive-longitude perimeter homotopy (X l.457–462, 624–656, 864–884, 1445–1455). -/
structure BarHeegaardCollarPackage {p p₂ : ℕ} (hp : Odd p) (S : KnotBarSphere p p₂) where
  /-- The group marking identifying `S.bars` with `satelliteBarGroups`. -/
  marking : SphereGroupMarking S
  /-- A signed cut collar on `S.X` realizing the sphere's cut `S.cutY`. -/
  cutCollar : SignedCutCollar S.X
  /-- Compatibility of the signed cut collar with the sphere's cut. -/
  cut_eq : cutCollar.cut = S.cutY
  /-- Negative collar level of the boundary-parallel Heegaard surface on bar `03`. -/
  level : ℝ
  /-- Strict negativity of the boundary-parallel collar level. -/
  level_neg : level < 0
  /-- Closedness of the outward collar ray from `level` on bar `03`. -/
  closedRay : IsClosed ((S.placedBar 0).marked.space.collar '' {q | level ≤ q.2})
  /-- Complete pair of positive compressing disks on the inward core of bar `03`. -/
  positiveDisks : BarDiskSystem ((S.placedBar 0).marked.space.boundaryParallelSurface level_neg)
    ((S.placedBar 0).marked.space.boundaryParallelCore level) 2
  /-- Cutting the positive disks leaves a three-ball. -/
  positiveComplete : positiveDisks.cutSide ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  /-- Continuous placement of the drilled physical satellite exterior into bar `03`. -/
  placement : C(DrilledTube.physicalExterior p hp, (S.placedBar 0).marked.space.carrier)
  /-- Basepoint whisker connecting bar `03`'s basepoint to the placed low end base. -/
  tail : Path (S.placedBar 0).marked.space.basepoint (placement (DrilledTube.endBase p hp 0))
  /-- Calibration of the first self meridian `a`. -/
  calibSelfA : DrilledTube.placedReading S placement tail
    (DrilledTube.endWord p hp 0 innerMeridianOne) = S.bars.selfA 0
  /-- Calibration of the preferred satellite longitude `λ`. -/
  calibLong : DrilledTube.placedReading S placement tail
    (pathClass (DrilledTube.peripheralLoop p hp
      (DrilledTube.closingLoop DrilledTube.longitudeWinding))) = S.bars.long 0

namespace BarHeegaardCollarPackage

variable {p p₂ : ℕ} {hp : Odd p} {S : KnotBarSphere p p₂} (P : BarHeegaardCollarPackage hp S)

/-- The assembled boundary-parallel relative genus-2 Heegaard splitting of bar `03`. -/
def splitting : BarHeegaardSplitting (S.placedBar 0).marked.space 2 :=
  (S.placedBar 0).marked.space.boundaryParallelSplitting P.level_neg P.closedRay
    P.positiveDisks P.positiveComplete

/-- Moving compact handle feet off `range boundaryMap` to `P.splitting.surface` places every
transported foot inside `P.splitting.positive` while keeping any closed set disjoint from the
track pointwise fixed (Foundation #3 First Lemma, X l.1448–1455). -/
theorem exists_foot_transport_to_positive
    {feet : Set (S.placedBar 0).marked.space.boundary.carrier} (hfeet : IsCompact feet)
    {fixed : Set (S.placedBar 0).marked.space.carrier} (hfixed : IsClosed fixed)
    (havoid : ∀ (t : I) (x : (S.placedBar 0).marked.space.boundary.carrier),
      x ∈ feet → (S.placedBar 0).marked.space.collar (x, P.level * (t : ℝ)) ∉ fixed) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, ℂ × ℝ) ∞ (S.placedBar 0).marked.space.carrier,
      ∃ support : Set (S.placedBar 0).marked.space.carrier, IsCompact support ∧
        (∀ (t : I) y, y ∉ support → Φ (t, y) = y) ∧
        (∀ x ∈ feet, Φ.final ((S.placedBar 0).marked.space.boundaryMap x) ∈
          P.splitting.positive ∧
          Φ.final ((S.placedBar 0).marked.space.boundaryMap x) ∈
            range P.splitting.surface.incl) ∧
        (∀ (t : I) y, y ∈ fixed → Φ (t, y) = y) := by
  obtain ⟨Φ, K, hK, hsupp, -, hfinal, hfix⟩ :=
    exists_boundaryHandle_foot_transport (S.placedBar 0).marked.space P.level_neg hfeet
      hfixed havoid
  refine ⟨Φ, K, hK, hsupp, fun x hx ↦ ?_, hfix⟩
  have h := transported_foot_mem_boundaryParallel_positive (S.placedBar 0).marked.space
    P.level_neg P.closedRay P.positiveDisks P.positiveComplete (hfinal x hx)
  exact ⟨h.1, h.2.1⟩

/-- Any co-core with a foot still on the marked boundary cannot lie inside `P.splitting.positive`
before transport (X l.1448–1450). -/
theorem coCore_blocked_before_routing (t : I)
    (hfoot : P.placement (DrilledTube.physicalBar p hp (BandDisk.coCore p hp (0, t))) ∈
      range (S.placedBar 0).marked.space.boundaryMap) :
    ¬ range (P.placement.comp
      ((DrilledTube.physicalBar p hp).toContinuousMap.comp (BandDisk.coCore p hp))) ⊆
      P.splitting.positive :=
  DrilledTube.coCore_requires_routing S P.splitting P.placement t hfoot

/-- The `Circle`-product of the splitting surface lies strictly on the positive side of
`P.cutCollar.cut` and misses both `P.cutCollar.negativeBank` and `P.cutCollar.cut.Face`. -/
theorem splittingSurface_positive_side (z : Circle) (s : P.splitting.surface.carrier) :
    0 < P.cutCollar.cut.f ((S.placedBar 0).place (z, P.splitting.surface.incl s)) ∧
      (S.placedBar 0).place (z, P.splitting.surface.incl s) ∉ P.cutCollar.negativeBank ∧
      (S.placedBar 0).place (z, P.splitting.surface.incl s) ∉ P.cutCollar.cut.Face := by
  have hint : P.splitting.surface.incl s ∈ interior (S.placedBar 0).marked.space.closedPiece :=
    P.splitting.surface.range_subset ⟨s, rfl⟩
  have hpos : 0 < P.cutCollar.cut.f ((S.placedBar 0).place (z, P.splitting.surface.incl s)) := by
    rw [P.cut_eq]
    exact (S.placedBar 0).interior_pos z (P.splitting.surface.incl s) hint
  refine ⟨hpos, fun hneg ↦ not_lt_of_ge hpos.le (P.cutCollar.cut_neg hneg), fun hface ↦ ?_⟩
  exact hpos.ne' hface

/-- The placed physical positive perimeter is based-homotopic to the marked external cuff `2`
of bar `03`, and the placed external return reads `⁅selfA 0, (long 0)⁻¹⁆` (X l.876–884). -/
theorem placed_perimeter_and_return :
    ((S.placedBar 0).marked.space.basedCuff 2).Homotopic
      ((P.tail.trans ((DrilledTube.positivePerimeter p hp).map P.placement.continuous)).trans
        P.tail.symm) ∧
    DrilledTube.placedReading S P.placement P.tail
      (DrilledTube.externalReturn p hp innerMeridianOne) =
        ⁅S.bars.selfA 0, (S.bars.long 0)⁻¹⁆ ∧
    (∀ g : PathGroup Pants (outerCuff 1),
      DrilledTube.placedReading S P.placement P.tail
        (PathGroup.conjPath (DrilledTube.stripPath p hp) (DrilledTube.endWord p hp 1 g)) =
      DrilledTube.placedReading S P.placement P.tail (DrilledTube.endWord p hp 0 g)) := by
  refine ⟨DrilledTube.retained_perimeter_homotopic S P.marking P.placement P.tail
    P.calibSelfA P.calibLong,
    DrilledTube.placed_externalReturn S P.placement P.tail P.calibSelfA P.calibLong,
    fun g ↦ congrArg (DrilledTube.placedReading S P.placement P.tail)
      (DrilledTube.strip_endWord p hp g)⟩

end BarHeegaardCollarPackage

end BarHeegaardCollar

/-! ### Part 2: Embedded Pants-Cuff Return & Longitudinal Chain Factorization -/

section PantsCuffReturnAssembly

open ExoticS4.DGCat
open ExoticS4.PantsCuffMovie
open ExoticS4.PantsCuffMovie.OtherCuff
open ExoticS4.PantsCuffMovie.Factorizations
open ExoticS4.PantsCuffMovie.CutFour
open ExoticS4.PantsCuffMovie.ChartTransport
open Gl2 Gl2.Tangle MatchingModel FoamCat.Reduced

/-- The auxiliary return torus `Circle × Circle → Movie` is a closed topological embedding
disjoint from the primary marked annulus (F 354–368, 378–385, 578–586). -/
theorem otherCuff_isClosedEmbedding :
    IsClosedEmbedding (Function.uncurry OtherCuff.point) :=
  OtherCuff.continuous_point.isClosedEmbedding OtherCuff.point_injective

/-- The return torus embedding has range disjoint from the primary annulus carrier. -/
theorem otherCuff_disjoint_annulus :
    Disjoint (range (Function.uncurry OtherCuff.point)) PantsCuffMovie.annulus.carrier := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨u, v⟩, rfl⟩ hmem
  exact OtherCuff.disjoint_primary u v hmem

/-- Exactness and split homotopy properties of the quantum-4 cut slice `CutFour` in
characteristic zero: `second k` is injective, `first k` is surjective, and
`ker (first k) = range (second k)` (F 254–266, 427–438). -/
theorem cutFour_exact (k : Type*) [Field k] [CharZero k] :
    Function.Injective (CutFour.second k).mulVec ∧
    Function.Surjective (CutFour.first k).mulVec ∧
    (∀ v : Fin 4 → k, (CutFour.first k).mulVec v = 0 ↔
      ∃ w : Fin 3 → k, (CutFour.second k).mulVec w = v) := by
  obtain ⟨hcomp, hright, hhom, hleft⟩ := CutFour.contraction k
  refine ⟨?_, ?_, ?_⟩
  · intro w₁ w₂ heq
    have h := congrArg (CutFour.liftEdge k).mulVec heq
    simpa only [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec] using h
  · intro y
    refine ⟨(CutFour.liftVertex k).mulVec y, ?_⟩
    rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
  · intro v
    constructor
    · intro hv
      refine ⟨(CutFour.liftEdge k).mulVec v, ?_⟩
      have h1 := congrArg (fun M : Matrix (Fin 4) (Fin 4) k ↦ M.mulVec v) hhom
      simp only [Matrix.add_mulVec, Matrix.one_mulVec] at h1
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, add_zero] at h1
      exact h1
    · rintro ⟨w, rfl⟩
      rw [Matrix.mulVec_mulVec, hcomp, Matrix.zero_mulVec]

/-- In any small foam-complex aperture (`m ≤ 1`) over a field with transcendental `P.teeVal`,
every quantum-4 cycle in the factorization bar is an explicit boundary via `insertEndpoint`
(F 354–368, 427–438). -/
theorem aperture_four_cycle_is_boundary {k R : Type} [Field k] [CommRing R] [Algebra k R]
    [Invertible (2 : R)] {P : Pigments R} (hT : Transcendental k P.teeVal)
    {m : ℕ} (small : m ≤ 1) (r a : Matching m) {J : Type}
    (W : J → Cx (FoamCat P k (Matching.Evens m))) (h : ℤ)
    (x : (Factorizations.strings (Factorizations.aperture r a W) none none).V)
    (hx : x ∈ (Factorizations.strings (Factorizations.aperture r a W) none none).deg h 4)
    (hcyc : (Factorizations.strings (Factorizations.aperture r a W) none none).d x = 0) :
    let C := Factorizations.aperture r a W
    let B := Factorizations.strings C none none
    Factorizations.insertEndpoint C none none h 4 x ∈ B.deg (h - 1) 4 ∧
      B.d (Factorizations.insertEndpoint C none none h 4 x) = x := by
  intro C B
  refine ⟨Factorizations.insertEndpoint_mem C none none h 4 x, ?_⟩
  have hbd := Factorizations.aperture_four hT small r a W h x hx
  have h0 : Factorizations.insertEndpoint C none none (h + 1) 4 (B.d x) = 0 := by
    change B.proj (h + 1 - 1, 4) (yonedaK (C.coyoneda none) none (B.d x)) = 0
    rw [hcyc, map_zero, map_zero]
  change B.d (Factorizations.insertEndpoint C none none h 4 x) +
      Factorizations.insertEndpoint C none none (h + 1) 4 (B.d x) = x at hbd
  rw [h0, add_zero] at hbd
  exact hbd

/-- On any cycle in the one-strand filling Hom complex, inserting a deformation retract between
two signed dot operators produces an explicit boundary (F 354–368, 578–586). -/
theorem signed_chart_collision_cycle_boundary {k R : Type} [Field k] [CommRing R] [Algebra k R]
    [Invertible (2 : R)] {P : Pigments R} (ht : Transcendental k P.teeVal)
    (r a : Matching 1) (W : Cx (FoamCat P k (Matching.Evens 1)))
    (f g : matchingCx P (Matching.toArc P k r a) ⟶
      (FoamCat.shiftCx 2).obj (matchingCx P (Matching.toArc P k r a)))
    {D : GComplex k}
    (s : GComplex.DeformationRetract (homComplex W (matchingCx P (Matching.toArc P k r a))) D)
    (x : (homComplex W (matchingCx P (Matching.toArc P k r a))).V)
    (hcyc : (homComplex W (matchingCx P (Matching.toArc P k r a))).d x = 0) :
    let V := homComplex W (matchingCx P (Matching.toArc P k r a))
    let u := ChartTransport.dotOperator k r a W f
    let v := ChartTransport.dotOperator k r a W g
    V.d (-v (s.homotopy (u x))) = v (s.embed.f (s.project.f (u x))) := by
  intro V u v
  have hcol := ChartTransport.signed_chart_collision k r a W ht f g s x
  have hzero : -v (s.homotopy (u (V.d x))) = 0 := by
    rw [hcyc, map_zero, map_zero, map_zero, neg_zero]
  simpa only [V, u, v, hzero, add_zero] using hcol

/-- Unified pants-cuff return & longitudinal chain factorization package over a characteristic-zero
field `k` and Thom model `T` (F 220–228, 254–266, 354–385, 427–438, 561–586). -/
structure PantsCuffReturnPackage (k : Type) [Field k] [CharZero k] (T : ThomModel) where
  /-- The auxiliary return torus embeds as a closed submanifold of the cuff movie. -/
  return_embedding : IsClosedEmbedding (Function.uncurry OtherCuff.point)
  /-- The return torus is disjoint from the primary annulus carrier. -/
  return_disjoint : Disjoint (range (Function.uncurry OtherCuff.point))
    PantsCuffMovie.annulus.carrier
  /-- At midtime `7/8`, the return torus intersects in precisely the two longitudes `v = ±1`. -/
  midtime_slice : ∀ u v, ((OtherCuff.point u v).1 : ℝ) = 7 / 8 ↔ v = 1 ∨ v = -1
  /-- Real cuts slice the return torus at `u = ±1`, landing in the middle and right seams. -/
  cut_banks_mem : ∀ v,
    ((OtherCuff.point (-1) v).2.1 : ℂ).re ∈ Icc (1 / 4) (3 / 4) ∧
      ((OtherCuff.point 1 v).2.1 : ℂ).re ∈ Icc (5 / 4) 2
  /-- Neither return-torus longitude contracts in `compactPants`. -/
  longitude_essential : ∀ (v : Circle) (F : C(I × I, ↥KnotBar.StandardMarking.compactPants)),
    (∀ t, F (0, t) = (OtherCuff.point (Circle.expLoop t) v).2.1) →
    (∀ s, F (s, 0) = F (s, 1)) → (∀ t, F (1, t) = F (1, 0)) → False
  /-- Joint Thom lift of the annulus together with the return torus. -/
  jointLift : FramedLift T (TorusPairDisk.surface.pullback OtherCuff.jointDisk)
  /-- The joint normal disk cuts out precisely the union of the annulus and return torus. -/
  joint_carrier_eq : (TorusPairDisk.surface.pullback OtherCuff.jointDisk).carrier =
    PantsCuffMovie.annulus.carrier ∪ range (Function.uncurry OtherCuff.point)
  /-- The joint lift agrees with the primary lift at both ends of the movie. -/
  joint_ends : ∀ (s : I) (x : Movie),
    ((x.1 : ℝ) ≤ 13 / 16 ∨ 15 / 16 ≤ (x.1 : ℝ)) →
      jointLift.path (s, x) = (PantsCuffMovie.lift T).path (s, x)
  /-- The integral symmetric-square top chain is a 4-cycle with unit leading coefficient. -/
  return_top_cycle : (∀ w, OtherCuff.ReturnChains.coeff
      (OtherCuff.ReturnChains.faces 4 OtherCuff.ReturnChains.top) w = 0) ∧
    OtherCuff.ReturnChains.coeff OtherCuff.ReturnChains.top ((1, 2), (3, 4)) = 1
  /-- The longitudinal dot-reading map commutes with the simplicial boundary. -/
  return_longitude_chain : ∀ (n : ℕ) (a b c d : Fin (n + 1)),
    OtherCuff.ReturnChains.readBoundary n ((a, b), (c, d)) =
      if n = 2 then 2 * OtherCuff.ReturnChains.longitude n ((a, b), (c, d)) else 0
  /-- Full contracting homotopy and exactness on the quantum-4 cut slice over `k`. -/
  cutFour_contract :
    CutFour.first k * CutFour.second k = 0 ∧
    CutFour.first k * CutFour.liftVertex k = 1 ∧
    CutFour.second k * CutFour.liftEdge k + CutFour.liftVertex k * CutFour.first k = 1 ∧
    CutFour.liftEdge k * CutFour.second k = 1
  /-- Exactness of the quantum-4 cut slice `0 → k³ → k⁴ → k → 0`. -/
  cutFour_exactness :
    Function.Injective (CutFour.second k).mulVec ∧
    Function.Surjective (CutFour.first k).mulVec ∧
    (∀ v : Fin 4 → k, (CutFour.first k).mulVec v = 0 ↔
      ∃ w : Fin 3 → k, (CutFour.second k).mulVec w = v)

/-- Canonical constructor of `PantsCuffReturnPackage` for any characteristic-zero field `k`
and Thom model `T`. -/
def pantsCuffReturnPackage (k : Type) [Field k] [CharZero k] (T : ThomModel) :
    PantsCuffReturnPackage k T where
  return_embedding := otherCuff_isClosedEmbedding
  return_disjoint := otherCuff_disjoint_annulus
  midtime_slice := OtherCuff.midtime
  cut_banks_mem := OtherCuff.cut_banks
  longitude_essential := OtherCuff.no_longitude_contraction
  jointLift := OtherCuff.jointLift T
  joint_carrier_eq := OtherCuff.joint_carrier
  joint_ends := OtherCuff.joint_end_path T
  return_top_cycle := OtherCuff.ReturnChains.top_cycle
  return_longitude_chain := OtherCuff.ReturnChains.longitude_chain
  cutFour_contract := CutFour.contraction k
  cutFour_exactness := cutFour_exact k

/-- Chart transport along any strict DG functor preserves factorization-string quasi-isomorphisms
precisely when it is a quasi-isomorphism on the endpoint Hom, while exterior flag placements
carry swept double-dot collisions to explicit nullhomotopies (F 354–368, 498–505, 569–576). -/
theorem pantsCuff_transport_and_flag_bridge (k : Type) [Field k]
    {C D : DGCat k} (F : DGFunctor C D) (a b : C.Obj)
    {M : ChainComplex (ModuleCat k) ℕ}
    (fS : CollisionFlag.charts k (TopCat.of Circle) (Fin 2) ⟶ M)
    (fJ : CollisionFlag.charts k (TopCat.of Circle) Unit ⟶ M)
    (H : Homotopy fS (CollisionFlag.fold k (TopCat.of Circle) ≫ fJ)) :
    ((Factorizations.push F a b).QuasiIso ↔ (F.map a b).QuasiIso) ∧
    (∀ n : ℕ,
      HomologicalComplex.homotopyCofiber.inlX
          (CollisionFlag.boundary k (TopCat.of Circle)) n (n + 1) rfl ≫
        (ChartTransport.placement k fS fJ H).f (n + 1) = H.hom n (n + 1)) ∧
    Nonempty (Homotopy (CollisionFlag.raw k ≫ fS) 0) :=
  ⟨Factorizations.push_quasiIso_iff F a b,
    ChartTransport.placement_edge k fS fJ H,
    ⟨ChartTransport.sweptCollision k fS fJ H⟩⟩

end PantsCuffReturnAssembly

/-! ### Part 3: Satellite Compact-to-Placed Regular Exterior, Six-Leg Frame & Smooth Cuffs -/

section SatellitePlacedCuff

open _root_.Manifold TauCeti
open ExoticS4.KnotBar
open ExoticS4.KnotBar.Satellite
open ExoticS4.KnotBar.Satellite.MarkedSatellite

/-- Local bar atlas matching the successor dimension of the intrinsic satellite boundary. -/
local instance satelliteAssemblyBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  BarAtlas.barChartedSpace p hp

/-- Smoothness of the compact satellite bar atlas in dimension `2 + 1`. -/
local instance satelliteAssemblyBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  BarAtlas.barIsManifold p hp

/-- Intrinsic smooth boundary manifold structure on `∂ Bar p hp`. -/
local instance satelliteAssemblyBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- Compact satellite cuff, regular-exterior, inner-edge, six-leg, and smooth external-cuff
model on `MarkedSatellite.Bar p hp` for any odd `p` (X l.652–656, 857–884, 947–961). -/
structure SatelliteCompactCuffModel (p : ℕ) (hp : Odd p) where
  /-- Closed embedding of the compact regular torus-knot exterior into `Bar p hp`. -/
  regularExterior_closed :
    IsClosedEmbedding (RegularExterior.barMap p hp ∘ RegularExterior.regularInNative p hp)
  /-- Open ambient chart embedding of the native companion exterior sphere region. -/
  nativeChart_open : IsOpenEmbedding (RegularExterior.barMap p hp)
  /-- Exact frontier of the regular companion exterior in `Bar p hp`. -/
  regularExterior_frontier :
    frontier (range (RegularExterior.barMap p hp ∘ RegularExterior.regularInNative p hp)) =
      (RegularExterior.barMap p hp ∘ RegularExterior.regularInNative p hp) ''
        (𝓡∂ 3).boundary (torusCompanionExterior p hp)
  /-- Uniform negative gap of the defining equation on the peripheral tube. -/
  equationGap : ℝ
  /-- Positivity of the uniform equation gap. -/
  equationGap_pos : 0 < equationGap
  /-- Upper bound of the defining equation across the peripheral tube. -/
  equationGap_bound : ∀ x ∈ range (companionTube (companionKnot p hp)).peripheralTube,
    (companionTube (companionKnot p hp)).equation x ≤ -equationGap
  /-- Negative-depth seam points coincide with the preimage of the native companion chart. -/
  seam_preimage :
    CompanionSeam.barChart p hp ⁻¹' range (RegularExterior.barMap p hp) = {u | (u.2 : ℝ) < 0}
  /-- The four smooth unfolded inner-edge strip diffeomorphisms. -/
  innerEdge : ∀ b u : Bool,
    (Circle × BarAtlas.innerEdgeDepths) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ), 𝓡 2⟯
      BarAtlas.innerEdgeRegion p hp b u
  /-- Pairwise disjointness of the four unfolded inner-edge bands. -/
  innerEdge_disjoint : ∀ {i j : Bool × Bool}, i ≠ j →
    Disjoint (BarAtlas.innerEdgeRegion p hp i.1 i.2 : Set ((𝓡∂ 3).boundary (Bar p hp)))
      (BarAtlas.innerEdgeRegion p hp j.1 j.2 : Set ((𝓡∂ 3).boundary (Bar p hp)))
  /-- The two planar normalizing diffeomorphisms of the preferred six-leg frame. -/
  planarNormalizer : Bool → (ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
  /-- The three disjoint full cuff collars at every rounding time `s : I`. -/
  cuffCollars : I → Fin 3 →
    OpenPartialHomeomorph (Circle × ℝ) (DrilledTube.boundaryFaces p hp)
  /-- Both normalized planar charts hit the exact open pants target. -/
  normalized_target : ∀ s b,
    (CutPants.normalizedChart p hp DrilledTube.longitudeWinding s b (planarNormalizer b)).target =
      PantsShear.pants
  /-- Each cuff collar has domain `univ` and zero slice equal to `threeCuffs`. -/
  cuffCollars_zero : ∀ s r,
    (cuffCollars s r).source = univ ∧
      ∀ w, cuffCollars s r (w, 0) = CutPants.threeCuffs p hp DrilledTube.longitudeWinding s r w
  /-- The external cuff collar's zero slice reads the based `roundedPerimeter`. -/
  cuffCollars_external : ∀ s t,
    cuffCollars s 2 (TauCeti.unitToCircle t, 0) =
      CornerRounding.roundedPerimeter p hp DrilledTube.longitudeWinding s t
  /-- Pairwise disjointness of the three full cuff collars at every rounding time. -/
  cuffCollars_disjoint : ∀ s,
    Pairwise fun i j ↦ Disjoint (cuffCollars s i).target (cuffCollars s j).target
  /-- All six leg equations match `pantsLegCuff`, `pantsLegReversed`, and `pantsLegHeight`. -/
  sixLeg_equations : ∀ (s : I) (i : Fin 2) (r : Fin 3) (t : I),
    (CutPants.normalizedChart p hp DrilledTube.longitudeWinding s (decide (i = 1))
        (planarNormalizer (decide (i = 1)))).symm (PantsShear.legLoop r t) =
      cuffCollars s (pantsLegCuff i r)
        ((if pantsLegReversed i r then Circle.expLoop.symm t else Circle.expLoop t),
          pantsLegHeight i r)
  /-- The two rounded punctured-torus regions decompose as normalized pants plus self cuff. -/
  torusRegions_eq : ∀ (s : I) (i : Fin 2),
    (CutPants.roundedTorusRegion p hp DrilledTube.longitudeWinding s i :
        Set (DrilledTube.boundaryFaces p hp)) =
      (CutPants.normalizedChart p hp DrilledTube.longitudeWinding s (decide (i = 1))
        (planarNormalizer (decide (i = 1)))).source ∪
      range (CutPants.threeCuffs p hp DrilledTube.longitudeWinding s i.castSucc)
  /-- The two rounded punctured-torus regions are disjoint and path-connected, with common
  frontier equal to the external circle. -/
  torusRegions_topology : ∀ (s : I),
    Disjoint (CutPants.roundedTorusRegion p hp DrilledTube.longitudeWinding s 0 :
        Set (DrilledTube.boundaryFaces p hp))
      (CutPants.roundedTorusRegion p hp DrilledTube.longitudeWinding s 1 :
        Set (DrilledTube.boundaryFaces p hp)) ∧
    (∀ i, IsPathConnected (CutPants.roundedTorusRegion p hp DrilledTube.longitudeWinding s i :
        Set (DrilledTube.boundaryFaces p hp))) ∧
    (range (CutPants.threeCuffs p hp DrilledTube.longitudeWinding s 2))ᶜ =
      (CutPants.roundedTorusRegion p hp DrilledTube.longitudeWinding s 0 :
        Set (DrilledTube.boundaryFaces p hp)) ∪
      (CutPants.roundedTorusRegion p hp DrilledTube.longitudeWinding s 1 :
        Set (DrilledTube.boundaryFaces p hp)) ∧
    (∀ i, frontier (CutPants.roundedTorusRegion p hp DrilledTube.longitudeWinding s i :
        Set (DrilledTube.boundaryFaces p hp)) =
      range (CutPants.threeCuffs p hp DrilledTube.longitudeWinding s 2))
  /-- Smooth based parametrization of the rounded external cuff on the intrinsic boundary. -/
  smoothExternalCuff : C(Circle, (𝓡∂ 3).boundary (Bar p hp))
  /-- Physical based loop realized by `smoothExternalCuff` on the drilled satellite boundary. -/
  smoothExternalLoop :
    Path (DrilledTube.endPantsOnBoundary p hp 0 (Or.inl rfl)
        (OneHoleContour.loop OneHoleContour.upperCut))
      (DrilledTube.endPantsOnBoundary p hp 0 (Or.inl rfl)
        (OneHoleContour.loop OneHoleContour.upperCut))
  /-- Smooth embedding of `smoothExternalCuff` onto `smoothCuffSet` at `longitudeWinding`. -/
  smoothExternalCuff_embedding :
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ smoothExternalCuff ∧
      range smoothExternalCuff = CornerRounding.smoothCuffSet p hp DrilledTube.longitudeWinding
  /-- Pointwise agreement of `smoothExternalLoop` with `smoothExternalCuff` in `physicalBar`. -/
  smoothExternalLoop_val : ∀ t,
    (smoothExternalLoop t).val =
      DrilledTube.physicalBar p hp (smoothExternalCuff (TauCeti.unitToCircle t)).val
  /-- The based image of `smoothExternalLoop` reads the marked commutator
  `⁅innerMeridianOne, λ⁻¹⁆` in the drilled physical exterior. -/
  smoothExternalLoop_commutator :
    PathGroup.map (ContinuousMap.subtypeVal _) _
      (PathGroup.conjPath (SeparatingSlit.perimeterAccess p hp) (pathClass smoothExternalLoop)) =
      ⁅DrilledTube.endWord p hp 0 innerMeridianOne,
        (pathClass (DrilledTube.peripheralLoop p hp
          (DrilledTube.closingLoop DrilledTube.longitudeWinding)))⁻¹⁆

/-- Canonical construction of `SatelliteCompactCuffModel p hp` for any odd `p`. -/
def satelliteCompactCuffModel (p : ℕ) (hp : Odd p) : SatelliteCompactCuffModel p hp := by
  let hgap := RegularExterior.exists_equation_gap p hp
  let hlegs := CutPants.exists_preferredSixLegs p hp DrilledTube.longitudeWinding
  let hsmooth := CornerRounding.exists_smoothParam_preferred_commutator p hp
  exact
    { regularExterior_closed := RegularExterior.regularInBar_isClosedEmbedding p hp
      nativeChart_open := RegularExterior.barMap_isOpenEmbedding p hp
      regularExterior_frontier := RegularExterior.frontier_regularInBar p hp
      equationGap := hgap.choose
      equationGap_pos := hgap.choose_spec.1
      equationGap_bound := hgap.choose_spec.2
      seam_preimage := RegularExterior.seam_preimage_native p hp
      innerEdge := fun b u ↦ BarAtlas.innerEdgeDiffeomorph p hp b u
      innerEdge_disjoint := fun hij ↦ BarAtlas.innerEdgeRegions_disjoint p hp hij
      planarNormalizer := hlegs.choose
      cuffCollars := hlegs.choose_spec.choose
      normalized_target := hlegs.choose_spec.choose_spec.1
      cuffCollars_zero := hlegs.choose_spec.choose_spec.2.1
      cuffCollars_external := hlegs.choose_spec.choose_spec.2.2.1
      cuffCollars_disjoint := hlegs.choose_spec.choose_spec.2.2.2.1
      sixLeg_equations := hlegs.choose_spec.choose_spec.2.2.2.2
      torusRegions_eq := fun s i ↦
        CutPants.roundedTorusRegion_eq p hp DrilledTube.longitudeWinding s i _
      torusRegions_topology := fun s ↦
        ⟨CutPants.roundedTorusRegion_disjoint p hp DrilledTube.longitudeWinding s,
          CutPants.roundedTorusRegion_pathConnected p hp DrilledTube.longitudeWinding s,
          CutPants.roundedTorusRegion_external_complement p hp DrilledTube.longitudeWinding s,
          CutPants.roundedTorusRegion_frontier p hp DrilledTube.longitudeWinding s⟩
      smoothExternalCuff := hsmooth.choose
      smoothExternalLoop := hsmooth.choose_spec.choose
      smoothExternalCuff_embedding :=
        ⟨hsmooth.choose_spec.choose_spec.1, hsmooth.choose_spec.choose_spec.2.1⟩
      smoothExternalLoop_val := hsmooth.choose_spec.choose_spec.2.2.1
      smoothExternalLoop_commutator := hsmooth.choose_spec.choose_spec.2.2.2 }

/-- Compact-to-placed satellite exterior and cuff package wiring `SatelliteCompactCuffModel p hp`
into a `PlacedHandleBar` (`S.placedBar 0`) and `MarkedBarSpace` of a `KnotBarSphere`
(Foundation #3, X l.624–656, 857–888, 947–961). -/
structure SatellitePlacedCuffPackage {p p₂ : ℕ} (hp : Odd p) (S : KnotBarSphere p p₂) where
  /-- The underlying compact satellite cuff and regular-exterior model. -/
  compactModel : SatelliteCompactCuffModel p hp
  /-- Sphere-level marked group comparison. -/
  sphereMarking : SphereGroupMarking S
  /-- Nonempty three-dimensional charted interior subset of the drilled physical exterior. -/
  interiorChart : Set (DrilledTube.physicalExterior p hp)
  /-- Nonemptiness of the interior chart. -/
  [interiorNonempty : Nonempty interiorChart]
  /-- Three-dimensional charted-space structure on the interior subset. -/
  [interiorCharted : ChartedSpace (ℂ × ℝ) interiorChart]
  /-- Closedness of the outward nonnegative collar ray on bar `03`. -/
  closedOutwardRay : IsClosed ((S.placedBar 0).marked.space.collar '' {q | 0 ≤ q.2})
  /-- Injective continuous placement of the drilled physical exterior into bar `03`. -/
  placeExterior : C(DrilledTube.physicalExterior p hp, (S.placedBar 0).marked.space.carrier)
  /-- Injectivity of the physical exterior placement. -/
  placeExterior_injective : Function.Injective placeExterior
  /-- Points outside the charted interior land on the marked boundary zero slice. -/
  boundary_to_slice : MapsTo placeExterior interiorChartᶜ
    (range (S.placedBar 0).marked.space.boundaryMap)
  /-- Basepoint whisker from bar `03`'s basepoint to the placed low end base. -/
  whisker : Path (S.placedBar 0).marked.space.basepoint
    (placeExterior (DrilledTube.endBase p hp 0))
  /-- Calibration of the first self meridian `a` to `S.bars.selfA 0`. -/
  calibSelfA : DrilledTube.placedReading S placeExterior whisker
    (DrilledTube.endWord p hp 0 innerMeridianOne) = S.bars.selfA 0
  /-- Calibration of the second self meridian `b` to `S.bars.selfB 0`. -/
  calibSelfB : DrilledTube.placedReading S placeExterior whisker
    (DrilledTube.endWord p hp 0 innerMeridianZero) = S.bars.selfB 0
  /-- Calibration of the preferred satellite longitude to `S.bars.long 0`. -/
  calibLong : DrilledTube.placedReading S placeExterior whisker
    (pathClass (DrilledTube.peripheralLoop p hp
      (DrilledTube.closingLoop DrilledTube.longitudeWinding))) = S.bars.long 0

attribute [instance] SatellitePlacedCuffPackage.interiorNonempty
  SatellitePlacedCuffPackage.interiorCharted

namespace SatellitePlacedCuffPackage

variable {p p₂ : ℕ} {hp : Odd p} {S : KnotBarSphere p p₂}
  (P : SatellitePlacedCuffPackage hp S)

/-- The image of the placed drilled physical satellite exterior fills precisely the compact
`closedPiece` of `(S.placedBar 0).marked.space` (X l.649–656, 857–867). -/
theorem range_placeExterior_eq_closedPiece :
    range P.placeExterior = (S.placedBar 0).marked.space.closedPiece := by
  have _ : CompactSpace (DrilledTube.physicalExterior p hp) :=
    (DrilledTube.physicalBar p hp).compactSpace
  exact (S.placedBar 0).marked.space.range_eq_closedPiece_of_boundary
    P.interiorChart P.placeExterior P.placeExterior_injective P.closedOutwardRay
    P.boundary_to_slice

/-- The induced two-piece annulus cover of `(S.placedBar 0).marked.space`. -/
def annulusCover : AnnulusCover p hp (S.placedBar 0).marked.space :=
  DrilledTube.coverOfBoundary S P.interiorChart P.placeExterior P.placeExterior_injective
    P.closedOutwardRay P.boundary_to_slice

/-- Composite embedding of the compact regular torus-knot companion exterior into the placed
bar `03` three-manifold `(S.placedBar 0).marked.space.carrier`. -/
def placedRegularExterior (x : torusCompanionExterior p hp) :
    (S.placedBar 0).marked.space.carrier :=
  P.placeExterior (DrilledTube.physicalBar p hp
    (RegularExterior.barMap p hp (RegularExterior.regularInNative p hp x)))

/-- The compact regular companion exterior embeds as a closed subset of the compact `closedPiece`
of bar `03`, and its `Circle`-product under `(S.placedBar 0).place` lies entirely on the
nonnegative bar side of `S.cutY` (X l.624–656, 947–961). -/
theorem placedRegularExterior_closed_and_nonneg :
    IsClosedEmbedding P.placedRegularExterior ∧
    range P.placedRegularExterior ⊆ (S.placedBar 0).marked.space.closedPiece ∧
    ∀ (z : Circle) (x : torusCompanionExterior p hp),
      0 ≤ S.cutY.f ((S.placedBar 0).place (z, P.placedRegularExterior x)) := by
  have _ : CompactSpace (DrilledTube.physicalExterior p hp) :=
    (DrilledTube.physicalBar p hp).compactSpace
  have hplaceClosed : IsClosedEmbedding P.placeExterior :=
    P.placeExterior.continuous.isClosedEmbedding P.placeExterior_injective
  have hcompClosed : IsClosedEmbedding P.placedRegularExterior :=
    hplaceClosed.comp ((DrilledTube.physicalBar p hp).isClosedEmbedding.comp
      P.compactModel.regularExterior_closed)
  have hsub : range P.placedRegularExterior ⊆ (S.placedBar 0).marked.space.closedPiece := by
    rintro _ ⟨x, rfl⟩
    rw [← P.range_placeExterior_eq_closedPiece]
    exact mem_range_self _
  refine ⟨hcompClosed, hsub, fun z x ↦
    (S.placedBar 0).closedPiece_nonneg z (P.placedRegularExterior x) (hsub ⟨x, rfl⟩)⟩

/-- First Lemma meridian-strip transport in the placed bar: transporting the product of the two
self meridians `(ab)` along `stripPath` gives the exact same class `S.bars.selfA 0 * S.bars.selfB 0`
at both ends in `S.bars.H 0`, which lies in the link constituent `(S.bars.incl 0 1).range`, while
the smooth external cuff commutator reads `⁅selfA 0, (long 0)⁻¹⁆` and the positive perimeter
is based-homotopic to `basedCuff 2` (Foundation #3 First Lemma, X l.864–884, 960–961). -/
theorem placed_meridian_strip_and_smooth_cuff :
    let ab := innerMeridianOne * innerMeridianZero
    DrilledTube.placedReading S P.placeExterior P.whisker
        (PathGroup.conjPath (DrilledTube.stripPath p hp) (DrilledTube.endWord p hp 1 ab)) =
      S.bars.selfA 0 * S.bars.selfB 0 ∧
    DrilledTube.placedReading S P.placeExterior P.whisker (DrilledTube.endWord p hp 0 ab) =
      S.bars.selfA 0 * S.bars.selfB 0 ∧
    S.bars.selfA 0 * S.bars.selfB 0 ∈ (S.bars.incl 0 1).range ∧
    DrilledTube.placedReading S P.placeExterior P.whisker
      (PathGroup.map (ContinuousMap.subtypeVal _) _
        (PathGroup.conjPath (SeparatingSlit.perimeterAccess p hp)
          (pathClass P.compactModel.smoothExternalLoop))) =
      ⁅S.bars.selfA 0, (S.bars.long 0)⁻¹⁆ ∧
    ((S.placedBar 0).marked.space.basedCuff 2).Homotopic
      ((P.whisker.trans ((DrilledTube.positivePerimeter p hp).map P.placeExterior.continuous)).trans
        P.whisker.symm) := by
  intro ab
  have hab0 : DrilledTube.placedReading S P.placeExterior P.whisker
      (DrilledTube.endWord p hp 0 ab) = S.bars.selfA 0 * S.bars.selfB 0 := by
    change DrilledTube.placedReading S P.placeExterior P.whisker
      (DrilledTube.endWord p hp 0 (innerMeridianOne * innerMeridianZero)) = _
    rw [DrilledTube.endWord, map_mul, map_mul, ← DrilledTube.endWord, ← DrilledTube.endWord,
      P.calibSelfA, P.calibSelfB]
  have hab1 : DrilledTube.placedReading S P.placeExterior P.whisker
      (PathGroup.conjPath (DrilledTube.stripPath p hp) (DrilledTube.endWord p hp 1 ab)) =
      S.bars.selfA 0 * S.bars.selfB 0 := by
    rw [DrilledTube.strip_endWord p hp ab, hab0]
  have hsmooth : DrilledTube.placedReading S P.placeExterior P.whisker
      (PathGroup.map (ContinuousMap.subtypeVal _) _
        (PathGroup.conjPath (SeparatingSlit.perimeterAccess p hp)
          (pathClass P.compactModel.smoothExternalLoop))) =
      ⁅S.bars.selfA 0, (S.bars.long 0)⁻¹⁆ := by
    rw [P.compactModel.smoothExternalLoop_commutator, map_commutatorElement, map_inv,
      P.calibSelfA, P.calibLong]
  exact ⟨hab1, hab0, S.bars.meridian_mem 0 (by decide), hsmooth,
    DrilledTube.retained_perimeter_homotopic S P.sphereMarking P.placeExterior P.whisker
      P.calibSelfA P.calibLong⟩

end SatellitePlacedCuffPackage

end SatellitePlacedCuff

/-! ### Part 4: Narrow-Marking Pants-Relation Bridge to `MatchedPin` -/

section NarrowMarkingBridge

variable {k : Type} [Field k] [CharZero k]

/-- Transport `NarrowMarking.pants_relation` through `NarrowMarking.cuffClass_eq` directly to
the geometric `BarPantsDecomposition.cuffClass` loops, yielding the boundary relation both in
the presented group `B.H i` and inside the actual bar fundamental group `PathGroup`
(X l.1490–1503). -/
theorem barPants_geometric_pants_relation {B : BarGroups} {i : Fin 3}
    {ρ : B.H i →* Matrix.SpecialLinearGroup (Fin 2) k}
    (M : NarrowMarking B i ρ) (P : Fin (2 * M.genus - 2)) :
    (∃ u v w : B.H i, u * v = w ∧
      (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 0)) = u ∨
        M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 0)) = u⁻¹) ∧
      (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 1)) = v ∨
        M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 1)) = v⁻¹) ∧
      (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 2)) = w ∨
        M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 2)) = w⁻¹)) ∧
    (∃ u v w : KnotBar.PathGroup M.bar.space.carrier M.bar.space.basepoint, u * v = w ∧
      (M.embeddedPants.cuffClass (M.pants P 0) = u ∨
        M.embeddedPants.cuffClass (M.pants P 0) = u⁻¹) ∧
      (M.embeddedPants.cuffClass (M.pants P 1) = v ∨
        M.embeddedPants.cuffClass (M.pants P 1) = v⁻¹) ∧
      (M.embeddedPants.cuffClass (M.pants P 2) = w ∨
        M.embeddedPants.cuffClass (M.pants P 2) = w⁻¹)) := by
  obtain ⟨u, v, w, huv, h0, h1, h2⟩ := M.pants_relation P
  have hc (t : Fin 3) :
      M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P t)) = M.cuff (M.pants P t) :=
    M.cuffClass_eq (M.pants P t)
  refine ⟨⟨u, v, w, huv, by simpa only [hc 0] using h0, by simpa only [hc 1] using h1,
      by simpa only [hc 2] using h2⟩, ?_⟩
  let e := M.bar.groupEquiv
  refine ⟨e.symm u, e.symm v, e.symm w, by rw [← map_mul, huv], ?_, ?_, ?_⟩
  · rcases h0 with h0 | h0
    · exact Or.inl (e.injective (by rw [hc 0, h0, e.apply_symm_apply]))
    · exact Or.inr (e.injective (by rw [hc 0, h0, map_inv, e.apply_symm_apply]))
  · rcases h1 with h1 | h1
    · exact Or.inl (e.injective (by rw [hc 1, h1, e.apply_symm_apply]))
    · exact Or.inr (e.injective (by rw [hc 1, h1, map_inv, e.apply_symm_apply]))
  · rcases h2 with h2 | h2
    · exact Or.inl (e.injective (by rw [hc 2, h2, e.apply_symm_apply]))
    · exact Or.inr (e.injective (by rw [hc 2, h2, map_inv, e.apply_symm_apply]))

/-- Every geometric cuff class on `M.embeddedPants` is conjugate under `M.bar.groupEquiv` into
a single constituent vertex group `(B.incl i j).range` (Proposition 3.4(1), X l.1462–1464). -/
theorem barPants_narrow_constituent {B : BarGroups} {i : Fin 3}
    {ρ : B.H i →* Matrix.SpecialLinearGroup (Fin 2) k}
    (M : NarrowMarking B i ρ) (e : Fin (3 * M.genus - 3)) :
    ∃ (j : Fin 3) (g : B.H i),
      g * M.bar.groupEquiv (M.embeddedPants.cuffClass e) * g⁻¹ ∈ (B.incl i j).range := by
  simpa only [M.cuffClass_eq e] using M.narrow e

/-- Every geometric pants cuff of a narrow marking avoids every rational squared trace (in
particular `tr² ≠ 4` and `tr² ≠ 0`, so every cuff is regular semisimple at the pin). -/
theorem barPants_geometric_sq_trace_ne_rat {B : BarGroups} {i : Fin 3}
    {ρ : B.H i →* Matrix.SpecialLinearGroup (Fin 2) k}
    (M : NarrowMarking B i ρ) (P : Fin (2 * M.genus - 2)) (t : Fin 3) :
    (∀ q : ℚ,
      (ρ (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P t)))).val.trace ^ 2 ≠
        algebraMap ℚ k q) ∧
    (ρ (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P t)))).val.trace ^ 2 ≠ 4 := by
  have htr := M.transcendental_geometric_sq_trace P t
  refine ⟨fun q hq ↦ htr (hq ▸ isAlgebraic_algebraMap q), fun h4 ↦ ?_⟩
  have h4' : (ρ (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P t)))).val.trace ^ 2 =
      algebraMap ℚ k (4 : ℚ) := by
    simpa only [map_ofNat] using h4
  exact htr (h4' ▸ isAlgebraic_algebraMap (4 : ℚ))

/-- **Narrow-Marking Pants-Relation Bridge to `MatchedPin`** (Proposition 3.4 & Proposition 3.2(1),
X l.1156–1160, 1456–1629): for any `pin : MatchedPin k B`, every bar `i : Fin 3`, every pair of
pants `P`, every leg `t : Fin 3`, and every polygon trace index `v : Fin 4`:
1. The three geometric `BarPantsDecomposition.cuffClass` loops of `P` satisfy the pants boundary
   relation `u * v = w` up to inversion (via `NarrowMarking.pants_relation`),
2. The geometric cuff has transcendental squared trace over `ℚ` at `pin.ρ i` (via
   `NarrowMarking.transcendental_geometric_sq_trace`) and avoids `4`,
3. The geometric cuff is conjugate into a single constituent group `(B.incl i j).range`,
4. The pants decomposition is nonempty (`0 < 2 * g - 2` and `3 ≤ 3 * g - 3`), and
5. The matching Jacobian admits a nonzero tangent vector `ξ` with nonzero `v`-th polygon
   coordinate (`MatchedPin.exists_tangent`). -/
theorem barPants_narrowMarking_transcendence {B : BarGroups} (pin : MatchedPin k B)
    (i : Fin 3) (P : Fin (2 * (pin.marking i).genus - 2)) (t : Fin 3) (v : Fin 4) :
    let M := pin.marking i
    (∃ u w₁ w₂ : B.H i, u * w₁ = w₂ ∧
      (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 0)) = u ∨
        M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 0)) = u⁻¹) ∧
      (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 1)) = w₁ ∨
        M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 1)) = w₁⁻¹) ∧
      (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 2)) = w₂ ∨
        M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 2)) = w₂⁻¹)) ∧
    Transcendental ℚ
      ((pin.ρ i (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P t)))).val.trace ^ 2) ∧
    (pin.ρ i (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P t)))).val.trace ^ 2 ≠ 4 ∧
    (∃ (j : Fin 3) (g : B.H i),
      g * M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P t)) * g⁻¹ ∈
        (B.incl i j).range) ∧
    (0 < 2 * M.genus - 2 ∧ 3 ≤ 3 * M.genus - 3) ∧
    (∃ ξ : Fin 5 → k,
      (matchingJacobian pin.c pin.h pin.C pin.H' pin.x pin.y pin.X pin.Y pin.Z).mulVec ξ = 0 ∧
        ξ v.castSucc ≠ 0) := by
  intro M
  exact ⟨(barPants_geometric_pants_relation M P).1,
    M.transcendental_geometric_sq_trace P t,
    (barPants_geometric_sq_trace_ne_rat M P t).2,
    barPants_narrow_constituent M (M.pants P t),
    M.pos,
    pin.exists_tangent v⟩

private theorem mem_interior_closedPiece_cast {B : BarGroups} {i : Fin 3}
    {M₁ M₂ : MarkedBarSpace B i} (h : M₁ = M₂) {x : M₁.space.carrier}
    (hx : x ∈ interior M₁.space.closedPiece) :
    (h ▸ x : M₂.space.carrier) ∈ interior M₂.space.closedPiece := by
  subst h
  exact hx

/-- Pin-to-placed-bar geometric bridge toward `Detection.lean:212` (`DetectionPin.pin_bar`):
when a `MatchedPin` is aligned with the placed handle bars of a `KnotBarSphere`
(`(pin.marking i).bar = (S.placedBar i).marked`), the splitting surface of every bar embeds into
the strict positive side of `S.cutY`, its positive handlebody misses the marked boundary zero
slice, and every geometric pants cuff carries the full pants-relation, transcendence, narrowness,
and tangent-deformation package. -/
theorem placedBar_narrowMarking_transcendence {p₁ p₂ : ℕ} (S : KnotBarSphere p₁ p₂)
    (pin : MatchedPin k S.bars)
    (hpin : ∀ i : Fin 3, (pin.marking i).bar = (S.placedBar i).marked)
    (i : Fin 3) (P : Fin (2 * (pin.marking i).genus - 2)) (t : Fin 3) (v : Fin 4) :
    let M := pin.marking i
    (∀ (z : Circle) (s : M.splitting.surface.carrier),
      0 < S.cutY.f ((S.placedBar i).place (z, (hpin i ▸ M.splitting.surface.incl s)))) ∧
    Disjoint M.splitting.positive (range M.bar.space.boundaryMap) ∧
    Transcendental ℚ
      ((pin.ρ i (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P t)))).val.trace ^ 2) ∧
    (∃ u w₁ w₂ : S.bars.H i, u * w₁ = w₂ ∧
      (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 0)) = u ∨
        M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 0)) = u⁻¹) ∧
      (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 1)) = w₁ ∨
        M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 1)) = w₁⁻¹) ∧
      (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 2)) = w₂ ∨
        M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P 2)) = w₂⁻¹)) ∧
    (∃ ξ : Fin 5 → k,
      (matchingJacobian pin.c pin.h pin.C pin.H' pin.x pin.y pin.X pin.Y pin.Z).mulVec ξ = 0 ∧
        ξ v.castSucc ≠ 0) := by
  intro M
  have hbridge := barPants_narrowMarking_transcendence pin i P t v
  refine ⟨?_, M.splitting.positive_disjoint_boundary, hbridge.2.1, hbridge.1, hbridge.2.2.2.2.2⟩
  intro z s
  have hint : M.splitting.surface.incl s ∈ interior M.bar.space.closedPiece :=
    M.splitting.surface.range_subset ⟨s, rfl⟩
  exact (S.placedBar i).interior_pos z _ (mem_interior_closedPiece_cast (hpin i) hint)

end NarrowMarkingBridge

end

end ExoticS4.Paper.Manifold.BarHeegaardPantsAssembly
