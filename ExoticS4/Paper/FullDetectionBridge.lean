/-
Conditional assembly combining the input structures across C3 (`MultiInputKhovanovBridge`,
`ArcMovieFunctoriality`), C4/C8 (`VacuumSewingWiring`), C6 (`EulerCharacteristic`),
C7 (`DetectionPinAssembly`), C9 (`AnnularHeartAssembly`), C10 (`CleavedPolygonAssembly`,
`GeometricDetectionModules`), and C11 (`DetectionAssemblyWiring`) into `DetectionInputs`
and `DetectionSetup`.
-/
import ExoticS4.Lib.Gluing.ArcMovieFunctoriality
import ExoticS4.Lib.Gluing.MultiInputKhovanovBridge
import ExoticS4.Paper.AnnularHeartAssembly
import ExoticS4.Paper.Characters.DetectionPinAssembly
import ExoticS4.Paper.DetectionAssemblyWiring
import ExoticS4.Paper.Handles.CleavedPolygonAssembly
import ExoticS4.Paper.Manifold.EulerCharacteristic
import ExoticS4.Paper.VacuumSewingWiring

/-!
# Conditional C3 + C4/C8 + C6 + C7 + C9 + C10 + C11 Detection Assembly

This module defines a combined input structure (`FullDetectionPackage`) collecting the
conditional input structures across C3 and C4–C11 and mapping them into
`ExoticS4/Paper/Detection.lean` (`DetectionInputs`, `DetectionSetup`). Every detection theorem
in this file is **conditional** on an inhabitant of `FullDetectionPackage` (which assumes the
open geometric constructions of Papers F and X); it does not discharge `ExoticS4/Main.lean`:

1. **C3 local gluing theory (`GeometricSplitGluingData`, `C3GluingSource`)**: accepts either
   `GeometricSplitMovieData.toDerivedGluingTheory` (`Lib/Gluing/MultiInputKhovanovBridge.lean`)
   or `ArcDiskGluingInputs.toDerivedGluingTheory` (`Lib/Gluing/ArcMovieFunctoriality.lean`,
   with `equatorialUnknot` and `MatchingDiskTraceComparison.arc` into C9).
2. **C6 knot-bar four-manifold (`EulerCoveredKnotBarSphere`, `EulerCoveredDetectionManifold`)**:
   deduces `KnotBarSphere.euler` (`eulerChar4 X = 2`) and `homotopyEquiv_sphere` given
   `EulerCharacteristic.KnotBarEulerCover` (`Paper/Manifold/EulerCharacteristic.lean`).
3. **C7 satellite matched pin (`SatellitePinData`)**: transports an affine-rigid satellite
   `MatchedPinData` across `BarGroups.MarkedEquiv` onto the placed handle bars via
   `DetectionPin.ofSatellitePinDataPlaced` and `PlacedBarNarrowMarking`
   (`Paper/Characters/DetectionPinAssembly.lean`), with `pin_bar` satisfied definitionally and
   `Realizable` and finite-word pole exclusion deduced from the supplied pin data.
4. **C4/C8 vacuum sewing and width regularization (`WidthRegularizationWitness`)**: attaches a
   `VacuumSewingWiring` width-regularization hypothesis to `DetectionVacuum`, deriving
   Theorem 5.A (`zeroIncl.QuasiIso`) and the `toClv` torus-class transport alongside
   `VacuumSewing.sweepPackage`.
5. **C9 annular heart, cocenter traces, and wire-jet obstructions**: passes
   `AnnularHeartPackage` + `VanishingWitness` (`Paper/AnnularHeartAssembly.lean`) into
   `DetectionSetup.annular` and `DetectionSetup.annularComparison`, recording Catalan ranks,
   `δ = 0` concentration, and first-order plus all-order Artin moving-wire non-lifting
   obstructions.
6. **C10 cleaved polygon Koszul model and geometric modules (`CleavedSectorData`,
   `MatchedArcTraceData`)**: passes `CleavedPolygonPackage`, `SeamVolume.GeometricModules`, and
   `PolygonTraceLocalization.ofMatchedArcs` (`Paper/Handles/CleavedPolygonAssembly.lean`,
   `Paper/GeometricDetectionModules.lean`) into `DetectionSetup.polygon` and
   `DetectionSetup.traceLocalization`, recording Corollary 8.4, Proposition 9.3, Theorem 10.6,
   and `koszulScal_injective`.
7. **C11 surgery-cube page estimates and conditional detection conclusions**: passes
   `CubePageEstimateData` (`Paper/DetectionAssemblyWiring.lean`) into
   `FullDetectionPackage.toDetectionInputs` and `FullDetectionPackage.toSetup`, yielding the
   conditional statements `exists_full_exotic_s4_of_fullPackage` and
   `smooth_poincare_dimension_four_false_of_fullPackage` given `FullDetectionPackage`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4

open CategoryTheory Matrix
open scoped TensorProduct Manifold ContDiff Topology

/-! ### Section 1: C3 gluing packages (`GeometricSplitMovieData` and `ArcDiskGluingInputs`) -/

section C3FullGluing

variable {k : Type} [Field k]

/-- Bundled C3 geometric split-movie data (`Lib/Gluing/MultiInputKhovanovBridge.lean`) together
with matching bends on `theory.toGl2DiskTheory`, assembling `DerivedGluingTheory k` via
`GeometricSplitMovieData.toDerivedGluingTheory` (F Theorem 1.1; nodes C3 and C5a). -/
structure GeometricSplitGluingData (k : Type) [Field k] where
  /-- Underlying functorial `gl₂` movie theory. -/
  theory : FunctorialGl2Theory.{0, 0, 0} k
  /-- Multi-input geometric split-ball presentations, exterior cobordisms, and factorization
  laws. -/
  movieData : GeometricSplitMovieData theory
  /-- Rounded boundary framed link assigned to each pair of matching generators. -/
  round : ∀ {m : ℕ}, Matching m → Matching m → FramedLink
  /-- The one-arc self-closure cone matches the equatorial circle in `S³ ⊂ E4`. -/
  unknotCone : (round Matching.oneArc Matching.oneArc).cone =
    {x | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0}
  /-- The transverse framing germ on the one-arc self-closure is the equatorial normal framing. -/
  unknotFrame : ∀ᶠ x in 𝓝ˢ (round Matching.oneArc Matching.oneArc).cone,
    (round Matching.oneArc Matching.oneArc).f x =
      ‖x‖⁻¹ • (WithLp.toLp 2 ![x 2, x 3] : E2)
  /-- Matching bend equivalences from disk-category Homs to spherical link homology. -/
  bend : ∀ {m : ℕ} (a b : Matching m),
    ((theory.toGl2DiskTheory.disk m).Hom (theory.toGl2DiskTheory.web a)
      (theory.toGl2DiskTheory.web b)).H ≃ₗ[k] theory.linkHomology (round a b)
  /-- Quantum grading shift associated with rounding each pair of matchings. -/
  roundShift : ∀ {m : ℕ}, Matching m → Matching m → ℤ
  /-- Compatibility of `bend` with bigraded cohomology degrees. -/
  bendGrade : ∀ {m : ℕ} (a b : Matching m) (h q : ℤ),
    (((theory.toGl2DiskTheory.disk m).Hom (theory.toGl2DiskTheory.web a)
        (theory.toGl2DiskTheory.web b)).Hdeg h q).map (bend a b).toLinearMap =
      (theory.linkComplex (round a b)).Hdeg h (q + roundShift a b)

namespace GeometricSplitGluingData

variable (g : GeometricSplitGluingData k)

/-- Assemble `DerivedGluingTheory k` directly from `GeometricSplitGluingData k`. -/
def toDerivedGluingTheory : DerivedGluingTheory k :=
  g.movieData.toDerivedGluingTheory g.round g.unknotCone g.unknotFrame g.bend g.roundShift
    g.bendGrade

/-- Definitional identification of the underlying disk theory. -/
theorem toDerivedGluingTheory_gl2 :
    g.toDerivedGluingTheory.gl2 = g.theory.toGl2DiskTheory :=
  rfl

/-- Definitional identification of the stationary coherent disk algebra. -/
theorem toDerivedGluingTheory_disks :
    g.toDerivedGluingTheory.disks = CoherentDiskAlgebra.stationary g.theory.toGl2DiskTheory :=
  rfl

/-- Definitional identification of the assembled signed lasagna theory. -/
theorem toDerivedGluingTheory_lasagna :
    g.toDerivedGluingTheory.lasagna = g.movieData.toLasagnaTheory :=
  rfl

end GeometricSplitGluingData

/-- Bundled C3 arc-disk gluing data (`Lib/Gluing/ArcMovieFunctoriality.lean`) packaging a
coefficient ring `R` with invertible `2`, shaded foam pigments with transcendental `T`, and
`ArcDiskGluingInputs`. -/
structure ArcDiskGluingData (k : Type) [Field k] where
  /-- Coefficient ring for shaded foam pigments. -/
  R : Type
  /-- Commutative ring structure on `R`. -/
  [ring : CommRing R]
  /-- `k`-algebra structure on `R`. -/
  [alg : Algebra k R]
  /-- Invertibility of `2` in `R`. -/
  [invTwo : Invertible (2 : R)]
  /-- Shaded foam pigments over `R`. -/
  pigments : Gl2.Pigments R
  /-- Transcendence of `T` over `k`. -/
  teeTranscendental : Transcendental k pigments.teeVal
  /-- Concrete arc-disk gluing inputs with `equatorialUnknot` and `ofArcBend`. -/
  inputs : ArcDiskGluingInputs pigments teeTranscendental

attribute [instance] ArcDiskGluingData.ring ArcDiskGluingData.alg ArcDiskGluingData.invTwo

namespace ArcDiskGluingData

variable (a : ArcDiskGluingData k)

/-- Assemble `DerivedGluingTheory k` directly from `ArcDiskGluingData k`. -/
def toDerivedGluingTheory : DerivedGluingTheory k :=
  a.inputs.toDerivedGluingTheory

/-- Definitional identification of the underlying `gl₂` disk theory. -/
theorem toDerivedGluingTheory_gl2 :
    a.toDerivedGluingTheory.gl2 = Gl2DiskTheory.arc a.pigments a.teeTranscendental :=
  rfl

/-- Definitional identification of the assembled signed lasagna theory. -/
theorem toDerivedGluingTheory_lasagna :
    a.toDerivedGluingTheory.lasagna =
      khovanovLasagnaTheoryOfSplitPresentations a.inputs.toSphericalFunctoriality
        a.inputs.toSplitPresentationCoherence :=
  rfl

/-- Canonical strict matching-disk trace comparison required by C9
(`AnnularHeartPackage.traceComparison`), given by
`MatchingDiskTraceComparison.arc`. -/
def toMatchingDiskTraceComparison :
    MatchingDiskTraceComparison
      a.toDerivedGluingTheory.marking.evaluator.signed.tee_transcendental
      a.toDerivedGluingTheory.gl2 :=
  MatchingDiskTraceComparison.arc a.teeTranscendental

end ArcDiskGluingData

/-- Unified C3 gluing input supporting both `GeometricSplitMovieData`
(`Lib/Gluing/MultiInputKhovanovBridge.lean`) and `ArcDiskGluingInputs`
(`Lib/Gluing/ArcMovieFunctoriality.lean`, with concrete `equatorialUnknot` and `ofArcBend`). -/
inductive C3GluingSource (k : Type) [Field k] : Type 2 where
  /-- General geometric multi-input split-movie gluing inputs with matching bends. -/
  | geometricSplit (data : GeometricSplitGluingData k)
  /-- Concrete arc disk theory `Gl2DiskTheory.arc` with `equatorialUnknot` and `ofArcBend`. -/
  | arcDisk (data : ArcDiskGluingData k)

namespace C3GluingSource

/-- Assemble `DerivedGluingTheory k` from either C3 gluing source. -/
def toDerivedGluingTheory (c : C3GluingSource k) : DerivedGluingTheory k :=
  match c with
  | .geometricSplit data => data.toDerivedGluingTheory
  | .arcDisk data => data.toDerivedGluingTheory

/-- The assembled signed Khovanov `LasagnaTheory k` underlying `c`. -/
def toLasagnaTheory (c : C3GluingSource k) : LasagnaTheory k :=
  match c with
  | .geometricSplit data => data.movieData.toLasagnaTheory
  | .arcDisk data =>
      khovanovLasagnaTheoryOfSplitPresentations data.inputs.toSphericalFunctoriality
        data.inputs.toSplitPresentationCoherence

/-- Exact identification of the signed lasagna theory of `c.toDerivedGluingTheory`. -/
theorem toDerivedGluingTheory_lasagna (c : C3GluingSource k) :
    c.toDerivedGluingTheory.lasagna = c.toLasagnaTheory := by
  cases c <;> rfl

/-- On an `arcDisk` C3 source, the underlying `gl₂` disk theory is definitionally
`Gl2DiskTheory.arc`. -/
theorem toDerivedGluingTheory_arcDisk_gl2 (a : ArcDiskGluingData k) :
    (C3GluingSource.arcDisk a).toDerivedGluingTheory.gl2 =
      Gl2DiskTheory.arc a.pigments a.teeTranscendental :=
  rfl

/-- On an `arcDisk` C3 source, the strict matching-disk trace comparison required by C9
(`AnnularHeartPackage.traceComparison`) is given by
`MatchingDiskTraceComparison.arc`. -/
def arcDiskTraceComparison (a : ArcDiskGluingData k) :
    MatchingDiskTraceComparison
      (C3GluingSource.arcDisk a).toDerivedGluingTheory.marking.evaluator.signed.tee_transcendental
      (C3GluingSource.arcDisk a).toDerivedGluingTheory.gl2 :=
  a.toMatchingDiskTraceComparison

end C3GluingSource

end C3FullGluing

/-! ### Section 2: C6 Euler-covered knot-bar four-manifold (`KnotBarEulerCover`) -/

section C6EulerCoverManifold

/-- Geometric knot-bar sphere data with `KnotBarSphere.euler` (`eulerChar4 X = 2`) deduced
from an explicit `EulerCharacteristic.KnotBarEulerCover`
(`Paper/Manifold/EulerCharacteristic.lean`, C6 / I.4 / Proposition 2.3). -/
structure EulerCoveredKnotBarSphere (p1 p2 : ℕ) where
  /-- The closed smooth four-manifold `X(K(p₁), K(p₂))`. -/
  manifold : ClosedSmooth4
  /-- Orientation of the four-manifold. -/
  orient : manifold.Orientation
  /-- The cut along `Y = ∂O`. -/
  cutY : Cut manifold
  /-- The four polygon torus caps `T² × D²` on the `Z` side. -/
  cap : Fin 4 → TorusCap manifold
  /-- Every polygon cap lies strictly on the positive side of `cutY`. -/
  capPos : ∀ j p, 0 < cutY.f ((cap j).ι p)
  /-- The four polygon caps have pairwise disjoint ranges. -/
  capDisjoint : ∀ i j, i ≠ j → Disjoint (Set.range (cap i).ι) (Set.range (cap j).ι)
  /-- Presented fundamental groups of the three handle bars. -/
  bars : BarGroups
  /-- Marked handle bars placed in `manifold` on the bar side of `cutY`. -/
  placedBar : ∀ i, PlacedHandleBar cutY bars i
  /-- Companion constituent `0` is isomorphic to the torus knot group `T(2, p₁)`. -/
  companion1 : Nonempty (bars.piece 0 2 ≃* PresentedGroup
    ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ p1)⁻¹} : Set (FreeGroup (Fin 2))))
  /-- Companion constituent `1` is isomorphic to the torus knot group `T(2, p₂)`. -/
  companion2 : Nonempty (bars.piece 1 2 ≃* PresentedGroup
    ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ p2)⁻¹} : Set (FreeGroup (Fin 2))))
  /-- Theorem 2.2: the fundamental group of the cap exterior is free of rank four. -/
  exteriorFree : ∀ w : ↥(⋃ j, (cap j).closedDisk)ᶜ,
    Nonempty (FundamentalGroup ↥(⋃ j, (cap j).closedDisk)ᶜ w ≃* FreeGroup (Fin 4))
  /-- Proposition 2.3(1): the closed four-manifold is simply connected. -/
  [simplyConnected : SimplyConnectedSpace manifold]
  /-- Mayer–Vietoris knot-bar open-cover filtration discharging `eulerChar4 manifold = 2`. -/
  eulerCover : EulerCharacteristic.KnotBarEulerCover manifold

attribute [instance] EulerCoveredKnotBarSphere.simplyConnected

namespace EulerCoveredKnotBarSphere

variable {p1 p2 : ℕ} (s : EulerCoveredKnotBarSphere p1 p2)

/-- Assemble `KnotBarSphere p1 p2`, discharging `euler` via
`KnotBarEulerCover.eulerChar4_eq_two`. -/
def toKnotBarSphere : KnotBarSphere p1 p2 where
  X := s.manifold
  o := s.orient
  cutY := s.cutY
  cap := s.cap
  cap_pos := s.capPos
  cap_disjoint := s.capDisjoint
  bars := s.bars
  placedBar := s.placedBar
  companion₁ := s.companion1
  companion₂ := s.companion2
  exterior_free := s.exteriorFree
  simplyConnected := s.simplyConnected
  euler := s.eulerCover.eulerChar4_eq_two

/-- The rational Euler characteristic of `s.manifold` equals `2` via `KnotBarEulerCover`. -/
theorem eulerChar4_eq_two : eulerChar4 s.manifold = 2 :=
  s.eulerCover.eulerChar4_eq_two

/-- Proposition 2.3: `s.manifold` is homotopy equivalent to `S⁴`. -/
theorem homotopyEquiv_sphere : Nonempty (ContinuousMap.HomotopyEquiv s.manifold S4) :=
  s.eulerCover.homotopyEquiv_sphere

end EulerCoveredKnotBarSphere

/-- C6 detection manifold whose Euler characteristic `eulerChar4 X = 2` is certified by an
explicit `EulerCharacteristic.KnotBarEulerCover` (Paper X Section 2, C6 / I.4). -/
structure EulerCoveredDetectionManifold where
  /-- First knot prime `p₁ ≥ 5`. -/
  p1 : ℕ
  /-- Second knot prime `p₂ ≥ 5`. -/
  p2 : ℕ
  /-- Primality of `p₁`. -/
  prime1 : p1.Prime
  /-- Primality of `p₂`. -/
  prime2 : p2.Prime
  /-- The two knot primes are distinct. -/
  distinct : p1 ≠ p2
  /-- Lower bound `5 ≤ p₁`. -/
  fiveLe1 : 5 ≤ p1
  /-- Lower bound `5 ≤ p₂`. -/
  fiveLe2 : 5 ≤ p2
  /-- The Euler-covered knot-bar sphere `X(K(p₁), K(p₂))`. -/
  sphere : EulerCoveredKnotBarSphere p1 p2
  /-- Based exterior and satellite bar-group comparison marking. -/
  groups : SphereGroupMarking sphere.toKnotBarSphere

namespace EulerCoveredDetectionManifold

variable (M : EulerCoveredDetectionManifold)

/-- Assemble `DetectionManifold` from `EulerCoveredDetectionManifold`. -/
def toDetectionManifold : DetectionManifold where
  p₁ := M.p1
  p₂ := M.p2
  prime₁ := M.prime1
  prime₂ := M.prime2
  distinct := M.distinct
  five_le₁ := M.fiveLe1
  five_le₂ := M.fiveLe2
  sphere := M.sphere.toKnotBarSphere
  groups := M.groups

/-- Upgrade any `DetectionManifold` with an explicit `KnotBarEulerCover` to an
`EulerCoveredDetectionManifold`. -/
def ofDetectionManifold (m : DetectionManifold)
    (cover : EulerCharacteristic.KnotBarEulerCover m.sphere.X) :
    EulerCoveredDetectionManifold where
  p1 := m.p₁
  p2 := m.p₂
  prime1 := m.prime₁
  prime2 := m.prime₂
  distinct := m.distinct
  fiveLe1 := m.five_le₁
  fiveLe2 := m.five_le₂
  sphere :=
    { manifold := m.sphere.X
      orient := m.sphere.o
      cutY := m.sphere.cutY
      cap := m.sphere.cap
      capPos := m.sphere.cap_pos
      capDisjoint := m.sphere.cap_disjoint
      bars := m.sphere.bars
      placedBar := m.sphere.placedBar
      companion1 := m.sphere.companion₁
      companion2 := m.sphere.companion₂
      exteriorFree := m.sphere.exterior_free
      simplyConnected := m.sphere.simplyConnected
      eulerCover := cover }
  groups := m.groups

/-- Upgrading a `DetectionManifold` with a `KnotBarEulerCover` recovers `m` definitionally. -/
theorem ofDetectionManifold_toDetectionManifold (m : DetectionManifold)
    (cover : EulerCharacteristic.KnotBarEulerCover m.sphere.X) :
    (ofDetectionManifold m cover).toDetectionManifold = m :=
  rfl

end EulerCoveredDetectionManifold

end C6EulerCoverManifold

/-! ### Section 3: C7 satellite matched pin package (`DetectionPinAssembly`) -/

section C7SatellitePin

/-- Bundled C7 satellite matched-pin inputs on a `DetectionManifold m`, assembling `DetectionPin`
via `DetectionPin.ofSatellitePinDataPlaced` with `pin_bar` satisfied definitionally and
realizability and finite-word pole exclusion deduced from the supplied pin data
(`Paper/Characters/DetectionPinAssembly.lean`, X 1330–1468, 1998–2024). -/
structure SatellitePinData (k : Type) [Field k] [CharZero k] (m : DetectionManifold) where
  /-- Matched pin data on the satellite bar groups of `m`. -/
  pinData : MatchedPinData k
    (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)
  /-- Affine rigidity of the satellite matched pin. -/
  affineRigid : pinData.AffineRigid
  /-- Narrow Heegaard markings directly on the placed bars of `m.sphere`. -/
  marking : ∀ i, PlacedBarNarrowMarking m i ((pinData.transport m.groups.bars.symm).ρ i)
  /-- Basepoints on the Heegaard splitting surfaces of the three bars. -/
  base : ∀ i, (marking i).splitting.surface.carrier
  /-- Basing paths from the marked bar basepoints to the Heegaard basepoints. -/
  tail : ∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
    ((marking i).splitting.surface.incl (base i))

namespace SatellitePinData

variable {k : Type} [Field k] [CharZero k] {m : DetectionManifold} (d : SatellitePinData k m)

/-- Assemble `DetectionPin (k := k) m` with `pin_bar` satisfied definitionally (`rfl`). -/
def toDetectionPin : DetectionPin (k := k) m :=
  DetectionPin.ofSatellitePinDataPlaced m d.pinData d.affineRigid d.marking d.base d.tail

/-- Construct `SatellitePinData k m` by base-changing an affine-rigid satellite pin from any
characteristic-zero field `K` along a field homomorphism `f : K →+* k`. -/
def ofBaseChange {K : Type} [Field K] [CharZero K] (f : K →+* k)
    (pinData : MatchedPinData K
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hrigid : pinData.AffineRigid)
    (marking : ∀ i, PlacedBarNarrowMarking m i
      (((pinData.baseChange f).transport m.groups.bars.symm).ρ i))
    (base : ∀ i, (marking i).splitting.surface.carrier)
    (tail : ∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
      ((marking i).splitting.surface.incl (base i))) :
    SatellitePinData k m where
  pinData := pinData.baseChange f
  affineRigid := hrigid.baseChange f
  marking := marking
  base := base
  tail := tail

/-- Definitional identification of the transported `MatchedPinData`. -/
theorem toDetectionPin_toMatchedPinData :
    d.toDetectionPin.pin.toMatchedPinData = d.pinData.transport m.groups.bars.symm :=
  rfl

/-- Definitional identification of the placed bar marking equality `pin_bar`. -/
theorem toDetectionPin_pinBar (i : Fin 3) :
    (d.toDetectionPin.pin.marking i).bar = (m.sphere.placedBar i).marked :=
  rfl

/-- Realizability of the transported satellite pin (`DetectionPin.realizable`), given
`SatellitePinData`. -/
theorem realizable : d.toDetectionPin.pin.toMatchedPinData.Realizable :=
  d.toDetectionPin.realizable

open Characters.SL2 Characters.MatchedPoint Characters.MatchedCoordinateRing in
open scoped PowerSeries LaurentSeries in
/-- Finite-word pole exclusion for any finite set of `BasedPageLoops.Words` on
`d.toDetectionPin` (`DetectionPin.basedPageLoops_finite_pole_exclusion`), given
`SatellitePinData`. -/
theorem basedPageLoops_finite_pole_exclusion (R : Type) [CommRing R] [IsNoetherianRing R]
    (W : Finset d.toDetectionPin.loops.Words) :
    ∃ s : Finset (Σ i, ExternalWord m.sphere.bars i),
      (∀ w ∈ W, (⟨w.1, d.toDetectionPin.loops.toExternalWord w⟩ :
        Σ i, ExternalWord m.sphere.bars i) ∈ s) ∧
      Algebra.adjoin R
        (Set.range fun j : s =>
          squareSymbol (universal m.sphere.bars R) R j.val.1 j.val.2) = ⊤ ∧
      ∀ (K' L : Type) [Field K'] [IsAlgClosed K'] [Field L] [IsAlgClosed L] [Algebra k L]
        (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
        (d0 : ℕ) (A : s → O⟦X⟧) (φ : ExternalAlgebra m.sphere.bars R →+* K'⸨X⸩),
        (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
        (∀ j : s, φ (squareSymbol (universal m.sphere.bars R) R j.val.1 j.val.2) =
          integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d0)) →
        (∀ j n, n < d0 → IsLocalRing.residue O ((A j).coeff n) = 0) →
        (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d0)) =
          algebraMap k L (tr (d.toDetectionPin.pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
        (∀ j n, n < d0 → (A j).coeff n = 0) ∧
        (∀ w : d.toDetectionPin.loops.Words,
          φ (squareSymbol (universal m.sphere.bars R) R w.1
            (d.toDetectionPin.loops.toExternalWord w)) ∈ (integralSeries O).range) ∧
        (∀ z : ExternalAlgebra m.sphere.bars R, φ z ∈ (integralSeries O).range) :=
  d.toDetectionPin.basedPageLoops_finite_pole_exclusion R W

end SatellitePinData

end C7SatellitePin

/-! ### Section 4: C4/C8 width-regularization witness (`VacuumSewingWiring`) -/

section C4C8VacuumSewing

variable {k : Type} [Field k] [CharZero k]

/-- Width-regularization leading-unit witness on `S : VacuumSewing G K pin`
(`Paper/VacuumSewingWiring.lean`, F l.2805–2933, X l.2034–2035, 2221–2245), independently
discharging Theorem 5.A (`S.zeroIncl.QuasiIso`) and the `toClv` torus-class transport via
`MarkedInitialSewing.zeroIncl_quasiIso_of_widthRegularization` without invoking
`S.signedWidthTests`. -/
structure WidthRegularizationWitness {G : DerivedGluingTheory k} {p1 p2 : ℕ}
    {K : KnotBarSphere p1 p2} {pin : MatchedPin k K.bars} (S : VacuumSewing G K pin) where
  /-- Sweep theories on the three placed Heegaard pages of `S.pageMarking`. -/
  pageSweeps : ∀ j, SweepTheory k (S.pageMarking.face j) (S.pageMarking.geometry j)
  /-- Width-regularized leading-unit witnesses with locally nilpotent lower-width ideals and
  formal power series evaluations at the pin at every occupied positive width level. -/
  tests : ∀ n (a : S.initialSewing.localized.Obj), S.initialSewing.widthIndex a = n + 1 →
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
          ∃ (faces : MarkedInitialSewing.SignedFourFaces S.sweeps pageSweeps x.val (A i s))
            (W : MarkedInitialSewing.WidthRegLeadingWitness (S := S.initialSewing)
              x.val site (A i s) S.sweeps pageSweeps faces),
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

namespace WidthRegularizationWitness

variable {G : DerivedGluingTheory k} {p1 p2 : ℕ} {K : KnotBarSphere p1 p2}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}

/-- **Theorem 5.A (`S.zeroIncl.QuasiIso`)** discharged directly from `WidthRegularization`
(`Paper/VacuumSewingWiring.lean`). -/
theorem thm_5A (w : WidthRegularizationWitness S) : S.zeroIncl.QuasiIso :=
  MarkedInitialSewing.zeroIncl_quasiIso_of_widthRegularization S.sweeps w.pageSweeps w.tests

/-- **Theorem 5.A + `toClv` torus-class transport** discharged directly from
`WidthRegularization`. -/
theorem thm_5A_and_toClv (w : WidthRegularizationWitness S) :
    ∃ h5A : S.zeroIncl.QuasiIso, ∀ j : ℕ,
      (S.vert ∘ₗ S.proj0.mapH ∘ₗ S.zeroToW.mapH ∘ₗ
        (LinearEquiv.ofBijective S.zeroIncl.mapH h5A).symm.toLinearMap ∘ₗ S.toIni.mapH)
        (S.eval.torusClass (K.cap 0) j) =
      DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j)
        S.kO_closed S.kO_deg :=
  S.thm_5A_and_toClv_of_widthRegularization w.pageSweeps w.tests

/-- `VacuumSewingSweepPackage S` (vacuum trace algebra `VacTraceRing`, paired rank-two trace,
bar-length filtrations, `pin.jointTest`, Theorem 5.A via `WidthRegularization`, and
Theorem 6.8). -/
def toSweepPackage (w : WidthRegularizationWitness S) :
    VacuumSewing.VacuumSewingSweepPackage S where
  vacTrace := S.sweeps.vacRankTwoTrace
  paired_eq_vacuumCoeff := S.sweeps.vacRankTwoTrace_pairedTrace_val
  winiFiltration := SweepAlgebra.barCohomologyFiltration S.initialSewing.pos S.initialSewing.neg
  wclvFiltration := SweepAlgebra.barCohomologyFiltration S.N S.Kmod
  jointTest_mem_pin := pin.jointTest_mem
  two_isUnit := isUnit_iff_ne_zero.mpr (by norm_num)
  widthZero_qi := w.thm_5A
  torus_to_clv := S.toClv_torusClass

end WidthRegularizationWitness

end C4C8VacuumSewing

/-! ### Section 5: C10 cleaved sector splitting and matched-arc trace localization -/

section C10CleavedData

variable {k : Type} [Field k] [CharZero k]

/-- Sector splitting and normalized seam-volume data extending a `CleavedPolygonPackage S` to
`PolygonSectorData S` (`Paper/Handles/CleavedPolygonAssembly.lean`, X l.8039–8094). -/
structure CleavedSectorData {G : DerivedGluingTheory k} {p1 p2 : ℕ} {K : KnotBarSphere p1 p2}
    {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} (P : CleavedPolygonPackage S) where
  /-- Algebraic sector splitting of `(P.Rf, P.Nf, P.Kf)`. -/
  sectors : DGCat.SectorSplitting P.Rf P.Nf P.Kf
  /-- Normalized seam volume cycle at each object of `P.Rf`. -/
  volume : ∀ a, (P.Rf.Hom a a).V
  /-- The seam volume is a cycle. -/
  volumeClosed : ∀ a, (P.Rf.Hom a a).d (volume a) = 0
  /-- The seam volume lies in bidegree `(0, 0)`. -/
  volumeDegree : ∀ a, volume a ∈ (P.Rf.Hom a a).deg 0 0
  /-- Sector projection of `volume` equals `±id` up to boundary. -/
  volumeProj : ∀ χ a, let D := sectors.alg χ
    let b := (sectors.proj χ).obj a
    ∃ w, (D.Hom b b).d w = ((sectors.proj χ).map a a).f (volume a) -
      (if χ then (1 : k) else -1) • D.id b

namespace CleavedSectorData

variable {G : DerivedGluingTheory k} {p1 p2 : ℕ} {K : KnotBarSphere p1 p2}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {P : CleavedPolygonPackage S}
  (d : CleavedSectorData P)

/-- Assemble `PolygonSectorData S` from `CleavedPolygonPackage S` and `CleavedSectorData P`. -/
def toPolygonSectorData : PolygonSectorData S :=
  P.toPolygonSectorData d.sectors d.volume d.volumeClosed d.volumeDegree d.volumeProj

/-- Definitional identification of the underlying `PolygonData S`. -/
theorem toPolygonSectorData_toPolygonData :
    d.toPolygonSectorData.toPolygonData = P.toPolygonData :=
  rfl

end CleavedSectorData

/-- Geometric matched-arc trace comparison data assembling `PolygonTraceLocalization M` via
`PolygonTraceLocalization.ofMatchedArcs` (`Paper/Handles/CleavedPolygonAssembly.lean`,
X l.6049–6052, 6090–6177), automatically discharging `arc`, `universal`, `arcToFinal`, `tower`,
`localization`, and `trace_eq`. -/
structure MatchedArcTraceData {G : DerivedGluingTheory k} {p1 p2 : ℕ} {K : KnotBarSphere p1 p2}
    {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} (M : PolygonModule S) where
  /-- Squared-trace functions on the three bar groups valued in `OrderZeroRing`. -/
  squaredTrace : ∀ i, K.bars.H i →
    Handles.MatchedArcs.OrderZeroRing M.matchedActive
      (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests)
  /-- Polygon matching of `squaredTrace` with `orderZeroPolygon`. -/
  matched : PolygonMatched K.bars squaredTrace
    (Handles.MatchedArcs.orderZeroPolygon M.matchedActive
      (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests))
  /-- Geometric `PGL₂` holonomy realization of every algebraically closed point of
  `OrderZeroRing`. -/
  holonomy : ∀ (B : Type) [Field B] [IsAlgClosed B] [Algebra k B]
    (p : Handles.MatchedArcs.OrderZeroRing M.matchedActive
      (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests) →ₐ[k] B),
    ∃ r : ∀ i, K.bars.H i → Matrix.GeneralLinearGroup (Fin 2) B,
      (∀ i g h, ∃ u : Bˣ, (r i (g * h)).val = (u : B) • ((r i g).val * (r i h).val)) ∧
      ∀ i g, p (squaredTrace i g) = sqTrace (r i g).val
  /-- Pin point of `OrderZeroRing`. -/
  atPin : Handles.MatchedArcs.OrderZeroRing M.matchedActive
    (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests) →ₐ[k] k
  /-- Evaluation at `atPin` recovers the squared traces of `pin`. -/
  pinEq : ∀ i g, atPin (squaredTrace i g) = (pin.ρ i g).val.trace ^ 2
  /-- Final localized cohomology classes of the eleven slot first jets. -/
  slotClass : ∀ (_ : Fin 11), (M.Rf.Hom M.ptf M.ptf).H
  /-- Compatibility of `slotClass` with `M.slotFirstJet` pushed forward by `vacuumToFinal`. -/
  slotClassEq : ∀ e, let a := M.slotVacuum e
    HEq (slotClass e) ((((S.slotToR e).comp M.vacuumToFinal).map a a).mapH
      (((S.slotAlg e).Hom a a).cls ((M.slotFirstJet e).cycle a) ((M.slotFirstJet e).closed a)))
  /-- Action of `slotClass e` on `M.scal b` multiplies by the first-jet polygon coefficient. -/
  slotAction : ∀ e b, (M.Nf.act M.ptf M.ptf).mapH₂ (M.scal b) (slotClass e) =
    M.scal (b * Handles.MatchedArcs.toFinal M.matchedActive
      (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests)
      (Handles.MatchedArcs.polygonCoeff M.matchedActive
        (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests) false
        (slotPolygon e) 1))

namespace MatchedArcTraceData

variable {G : DerivedGluingTheory k} {p1 p2 : ℕ} {K : KnotBarSphere p1 p2}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}
  (d : MatchedArcTraceData M)

/-- Assemble `PolygonTraceLocalization M` directly from `MatchedArcTraceData M` via
`PolygonTraceLocalization.ofMatchedArcs`. -/
def toPolygonTraceLocalization : PolygonTraceLocalization M :=
  PolygonTraceLocalization.ofMatchedArcs M d.squaredTrace d.matched d.holonomy d.atPin d.pinEq
    d.slotClass d.slotClassEq d.slotAction

/-- Definitional identification of the order-zero chart ring `OrderZeroRing`. -/
theorem toPolygonTraceLocalization_chart :
    d.toPolygonTraceLocalization.chart =
      Handles.MatchedArcs.OrderZeroRing M.matchedActive
        (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests) :=
  rfl

/-- Definitional identification of the formal arc ring `Ring ... false`. -/
theorem toPolygonTraceLocalization_arcs :
    d.toPolygonTraceLocalization.arcs =
      Handles.MatchedArcs.Ring M.matchedActive
        (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests) false :=
  rfl

/-- Definitional identification of the universal formal arc `orderZeroUniversalArc`. -/
theorem toPolygonTraceLocalization_arc :
    d.toPolygonTraceLocalization.arc =
      Handles.MatchedArcs.orderZeroUniversalArc M.matchedActive
        (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests) :=
  rfl

end MatchedArcTraceData

end C10CleavedData

/-! ### Section 6: Unified `FullDetectionPackage` → `DetectionInputs` & `DetectionSetup` -/

section FullBridge

/-- Combined conditional input structure across C3, C4/C8, C6, C7, C9, C10, and C11:

* **C3**: `C3GluingSource ℂ` (`GeometricSplitMovieData` + matching bends or `ArcDiskGluingInputs`)
  producing `DerivedGluingTheory ℂ`;
* **C6**: `EulerCoveredDetectionManifold` (`KnotBarEulerCover` giving `eulerChar4 X = 2`
  and `homotopyEquiv_sphere`);
* **C7**: `SatellitePinData ℂ` (`DetectionPin.ofSatellitePinDataPlaced` + `PlacedBarNarrowMarking`,
  giving `pin_bar`, `Realizable`, and finite-word pole exclusion);
* **C4/C8**: `DetectionVacuum` + `WidthRegularizationWitness` (`VacuumSewingWiring`, giving
  Theorem 5.A `zeroIncl.QuasiIso` and `VacuumSewingSweepPackage`);
* **C9**: `AnnularHeartPackage ℂ` + `VanishingWitness` (`AnnularHeartAssembly`, giving
  Catalan ranks, `δ = 0` concentration, and first-order / Artin `MixedDefectWireJet` obstructions);
* **C10**: `CleavedPolygonPackage` + `CleavedSectorData` + `SeamVolume.GeometricModules` +
  `MatchedArcTraceData` (`CleavedPolygonAssembly`, `GeometricDetectionModules`, giving
  Corollary 8.4, Proposition 9.3, Theorem 10.6, `koszulScal_injective`, positive sector signs, and
  `PolygonTraceLocalization.ofMatchedArcs`);
* **C11**: `CubePageEstimateData` (`DetectionAssemblyWiring`, giving Theorem 11.1,
  Theorem 13.1 `scalFin_injective`, Theorem 1.2, Theorem 1.1(1) over `ℂ` and `ℚ`, and
  Theorem 1.1(2)). -/
structure FullDetectionPackage.{u, v} where
  /-- C3: geometric split-movie or arc-disk gluing source assembling `DerivedGluingTheory ℂ`. -/
  c3 : C3GluingSource ℂ
  /-- C6: Euler-covered knot-bar four-manifold and based exterior marking. -/
  c6 : EulerCoveredDetectionManifold
  /-- C7: affine-rigid satellite pin and placed-bar narrow Heegaard markings on `c6`. -/
  c7 : SatellitePinData ℂ c6.toDetectionManifold
  /-- C8: ordinary comparison, vacuum sewing, and three-page refinement on `c3`, `c6`, `c7`. -/
  c8 : DetectionVacuum c3.toDerivedGluingTheory c6.toDetectionManifold c7.toDetectionPin
  /-- C4/C8: width-regularization witness independently discharging Theorem 5.A. -/
  c8WidthReg : WidthRegularizationWitness c8.sewing
  /-- C9: unified annular heart, Proposition 7.2, cocenter trace, and wire-jet package. -/
  c9 : AnnularHeartPackage.{u, v} ℂ
  /-- Identification of C9's disk theory with C3's assembled `DerivedGluingTheory ℂ`. -/
  c9Disk : c9.disk = c3.toDerivedGluingTheory
  /-- Degree-two character-lift vanishing witness discharging Theorem 7.1 invariants. -/
  c9Vanish : c9.VanishingWitness
  /-- C10: cleaved polygon Koszul assembly package on `c8.sewing`. -/
  c10 : CleavedPolygonPackage c8.sewing
  /-- C10 uses the C9-assembled `AnnularTheory ℂ`. -/
  c10Annular : c10.annular = c9.toAnnularTheory c9Vanish
  /-- C10 uses the C9-assembled `AnnularComparison`. -/
  c10Comparison : (c10Annular ▸ c10.annularTie) =
    (congrArg DerivedGluingTheory.gl2 c9Disk ▸ c9.toAnnularComparison c9Vanish)
  /-- C10: sector splitting and normalized seam-volume data extending `c10`. -/
  c10SectorData : CleavedSectorData c10
  /-- C10: horizontal cylinder cuts and geometric module markings discharging both detection
  signs and the cap-slide intertwining square. -/
  c10Markings : SeamVolume.GeometricModules c10SectorData.toPolygonSectorData
  /-- C10: matched-arc trace comparison data discharging `PolygonTraceLocalization`. -/
  c10TraceData : MatchedArcTraceData c10Markings.polygon
  /-- C11: surgery-cube page estimates, cell resolutions, and marked localization. -/
  c11CubeEstimates : CubePageEstimateData c10Markings.polygon

namespace FullDetectionPackage

variable (P : FullDetectionPackage.{u, v})

/-- Construct `FullDetectionPackage` from a C3 `GeometricSplitGluingData ℂ`. -/
def ofGeometricSplit (g : GeometricSplitGluingData ℂ)
    (c6 : EulerCoveredDetectionManifold)
    (c7 : SatellitePinData ℂ c6.toDetectionManifold)
    (c8 : DetectionVacuum g.toDerivedGluingTheory c6.toDetectionManifold c7.toDetectionPin)
    (c8WidthReg : WidthRegularizationWitness c8.sewing)
    (c9 : AnnularHeartPackage.{u, v} ℂ)
    (c9Disk : c9.disk = g.toDerivedGluingTheory)
    (c9Vanish : c9.VanishingWitness)
    (c10 : CleavedPolygonPackage c8.sewing)
    (c10Annular : c10.annular = c9.toAnnularTheory c9Vanish)
    (c10Comparison : (c10Annular ▸ c10.annularTie) =
      (congrArg DerivedGluingTheory.gl2 c9Disk ▸ c9.toAnnularComparison c9Vanish))
    (c10SectorData : CleavedSectorData c10)
    (c10Markings : SeamVolume.GeometricModules c10SectorData.toPolygonSectorData)
    (c10TraceData : MatchedArcTraceData c10Markings.polygon)
    (c11CubeEstimates : CubePageEstimateData c10Markings.polygon) :
    FullDetectionPackage.{u, v} where
  c3 := .geometricSplit g
  c6 := c6
  c7 := c7
  c8 := c8
  c8WidthReg := c8WidthReg
  c9 := c9
  c9Disk := c9Disk
  c9Vanish := c9Vanish
  c10 := c10
  c10Annular := c10Annular
  c10Comparison := c10Comparison
  c10SectorData := c10SectorData
  c10Markings := c10Markings
  c10TraceData := c10TraceData
  c11CubeEstimates := c11CubeEstimates

/-- Construct `FullDetectionPackage` from a C3 `ArcDiskGluingInputs` (using `equatorialUnknot`
and `ofArcBend` on `Gl2DiskTheory.arc`). -/
def ofArcDisk {R : Type} [CommRing R] [Algebra ℂ R] [Invertible (2 : R)]
    {pig : Gl2.Pigments R} {hT : Transcendental ℂ pig.teeVal}
    (I : ArcDiskGluingInputs pig hT)
    (c6 : EulerCoveredDetectionManifold)
    (c7 : SatellitePinData ℂ c6.toDetectionManifold)
    (c8 : DetectionVacuum I.toDerivedGluingTheory c6.toDetectionManifold c7.toDetectionPin)
    (c8WidthReg : WidthRegularizationWitness c8.sewing)
    (c9 : AnnularHeartPackage.{u, v} ℂ)
    (c9Disk : c9.disk = I.toDerivedGluingTheory)
    (c9Vanish : c9.VanishingWitness)
    (c10 : CleavedPolygonPackage c8.sewing)
    (c10Annular : c10.annular = c9.toAnnularTheory c9Vanish)
    (c10Comparison : (c10Annular ▸ c10.annularTie) =
      (congrArg DerivedGluingTheory.gl2 c9Disk ▸ c9.toAnnularComparison c9Vanish))
    (c10SectorData : CleavedSectorData c10)
    (c10Markings : SeamVolume.GeometricModules c10SectorData.toPolygonSectorData)
    (c10TraceData : MatchedArcTraceData c10Markings.polygon)
    (c11CubeEstimates : CubePageEstimateData c10Markings.polygon) :
    FullDetectionPackage.{u, v} where
  c3 := .arcDisk ⟨R, pig, hT, I⟩
  c6 := c6
  c7 := c7
  c8 := c8
  c8WidthReg := c8WidthReg
  c9 := c9
  c9Disk := c9Disk
  c9Vanish := c9Vanish
  c10 := c10
  c10Annular := c10Annular
  c10Comparison := c10Comparison
  c10SectorData := c10SectorData
  c10Markings := c10Markings
  c10TraceData := c10TraceData
  c11CubeEstimates := c11CubeEstimates

/-- The C3-assembled `DerivedGluingTheory ℂ`. -/
abbrev toDerivedGluingTheory : DerivedGluingTheory ℂ :=
  P.c3.toDerivedGluingTheory

/-- The C6-assembled `DetectionManifold`. -/
abbrev toDetectionManifold : DetectionManifold :=
  P.c6.toDetectionManifold

/-- The C7-assembled `DetectionPin`. -/
abbrev toDetectionPin : DetectionPin (k := ℂ) P.toDetectionManifold :=
  P.c7.toDetectionPin

/-- The C9-assembled `AnnularTheory ℂ`. -/
abbrev toAnnularTheory : AnnularTheory ℂ :=
  P.c9.toAnnularTheory P.c9Vanish

/-- The C9-assembled `AnnularComparison` transported onto `P.toDerivedGluingTheory.gl2`. -/
abbrev toAnnularComparison :
    AnnularComparison P.toDerivedGluingTheory.gl2 P.toAnnularTheory :=
  congrArg DerivedGluingTheory.gl2 P.c9Disk ▸ P.c9.toAnnularComparison P.c9Vanish

/-- The C10-assembled `PolygonSectorData`. -/
abbrev toPolygonSectorData : PolygonSectorData P.c8.sewing :=
  P.c10SectorData.toPolygonSectorData

/-- The C10-assembled `PolygonModule`. -/
abbrev toPolygonModule : PolygonModule P.c8.sewing :=
  P.c10Markings.polygon

/-- The C10-assembled `PolygonTraceLocalization`. -/
abbrev toPolygonTraceLocalization : PolygonTraceLocalization P.toPolygonModule :=
  P.c10TraceData.toPolygonTraceLocalization

/-- Assemble `CubeDetectionInputs P.toDerivedGluingTheory` from `P`. -/
def toCubeDetectionInputs : CubeDetectionInputs P.toDerivedGluingTheory where
  c6 := P.toDetectionManifold
  c7 := P.toDetectionPin
  c8 := P.c8
  c9 := P.toAnnularTheory
  c9Comparison := P.toAnnularComparison
  c10Sector := P.toPolygonSectorData
  c10Annular := P.c10Annular
  c10Comparison := P.c10Comparison
  c10Markings := P.c10Markings
  c10Trace := P.toPolygonTraceLocalization
  c11CubeEstimates := P.c11CubeEstimates

/-- Assemble `DetectionInputs P.toDerivedGluingTheory` directly from `P`. -/
def toDetectionInputs : DetectionInputs P.toDerivedGluingTheory :=
  P.toCubeDetectionInputs.toDetectionInputs

/-- Assemble `DetectionSetup P.toDerivedGluingTheory` directly from `P`. -/
def toSetup : DetectionSetup P.toDerivedGluingTheory :=
  P.toDetectionInputs.toSetup

/-- Canonical `VacuumSewingSweepPackage` on `P.toSetup.sewing`. -/
def toSweepPackage : VacuumSewing.VacuumSewingSweepPackage P.toSetup.sewing :=
  P.c8WidthReg.toSweepPackage

/-- Attach a C8 `PageLocalizationPackage` directly to `P.toSetup.pageSewing` from
`PageEndComparison`. -/
def toPageLocalizationPackage
    (hEnd : ∀ (b : P.toSetup.sewing.Tuple) (r : ℤ), P.toSetup.pageSewing.PageEndComparison b r) :
    DetectionPageSewing.PageLocalizationPackage P.toSetup.pageSewing :=
  P.toSetup.pageLocalizationPackageOfPageEndComparison hEnd

/-! #### Exact definitional and propositional identifications for `toSetup` -/

/-- Exact identification of the signed lasagna theory of `P.toDerivedGluingTheory`. -/
theorem toDerivedGluingTheory_lasagna :
    P.toDerivedGluingTheory.lasagna = P.c3.toLasagnaTheory :=
  P.c3.toDerivedGluingTheory_lasagna

/-- Definitional identification of `P.toSetup.annular` with C9's `AnnularTheory`. -/
theorem toSetup_annular :
    P.toSetup.annular = P.c9.toAnnularTheory P.c9Vanish :=
  rfl

/-- Definitional identification of the annular core geometry with `Prop72AnnularPackage`. -/
theorem toSetup_annular_core :
    P.toSetup.annular.toAnnularCoreGeometry = P.c9.toAnnularCoreGeometry :=
  rfl

/-- Definitional identification of `P.toSetup.annularComparison` with C9's `AnnularComparison`. -/
theorem toSetup_annularComparison :
    P.toSetup.annularComparison = P.toAnnularComparison :=
  rfl

/-- Definitional identification of `P.toSetup.polygon` with `SeamVolume.GeometricModules`. -/
theorem toSetup_polygon :
    P.toSetup.polygon = P.c10Markings.polygon :=
  rfl

/-- Definitional identification of `P.toSetup.polygon.toPolygonData` with
`CleavedPolygonPackage`. -/
theorem toSetup_polygon_toPolygonData :
    P.toSetup.polygon.toPolygonData = P.c10.toPolygonData :=
  rfl

/-- Definitional identification of `P.toSetup.traceLocalization` with `MatchedArcTraceData`. -/
theorem toSetup_traceLocalization :
    P.toSetup.traceLocalization = P.c10TraceData.toPolygonTraceLocalization :=
  rfl

/-- Definitional identification of `P.toSetup.traceLocalization.chart` with `OrderZeroRing`. -/
theorem toSetup_traceLocalization_chart :
    P.toSetup.traceLocalization.chart =
      Handles.MatchedArcs.OrderZeroRing P.c10.matchedActive
        (Handles.MatchedArcs.cableTests P.c10.cableOrdinaryTests P.c10.matchedTests) :=
  rfl

/-- Definitional identification of `P.toSetup.traceLocalization.arcs` with `MatchedArcs.Ring`. -/
theorem toSetup_traceLocalization_arcs :
    P.toSetup.traceLocalization.arcs =
      Handles.MatchedArcs.Ring P.c10.matchedActive
        (Handles.MatchedArcs.cableTests P.c10.cableOrdinaryTests P.c10.matchedTests) false :=
  rfl

/-- Definitional identification of `P.toSetup.traceLocalization.arc` with
`orderZeroUniversalArc`. -/
theorem toSetup_traceLocalization_arc :
    P.toSetup.traceLocalization.arc =
      Handles.MatchedArcs.orderZeroUniversalArc P.c10.matchedActive
        (Handles.MatchedArcs.cableTests P.c10.cableOrdinaryTests P.c10.matchedTests) :=
  rfl

/-- Definitional identification of `P.toSetup.pin` with the transported satellite pin. -/
theorem toSetup_pin :
    P.toSetup.pin = P.c7.toDetectionPin.pin :=
  rfl

/-- Definitional identification of `P.toSetup.pin.toMatchedPinData` with `BarGroups.MarkedEquiv`
transport of `P.c7.pinData`. -/
theorem toSetup_pin_toMatchedPinData :
    P.toSetup.pin.toMatchedPinData = P.c7.pinData.transport P.c6.groups.bars.symm :=
  rfl

/-- Definitional identification of `P.toSetup.sphere` with `P.c6.sphere.toKnotBarSphere`. -/
theorem toSetup_sphere :
    P.toSetup.sphere = P.c6.sphere.toKnotBarSphere :=
  rfl

/-! #### Pillar-by-pillar certified theorems on `FullDetectionPackage` -/

/-- C6: `eulerChar4 X = 2` discharged from `KnotBarEulerCover`. -/
theorem eulerChar4_eq_two : eulerChar4 P.toSetup.sphere.X = 2 :=
  P.c6.sphere.eulerChar4_eq_two

/-- C6: Proposition 2.3 homotopy equivalence `X ≃ₕ S⁴` discharged from `KnotBarEulerCover`. -/
theorem homotopyEquiv_sphere :
    Nonempty (ContinuousMap.HomotopyEquiv P.toSetup.sphere.X S4) :=
  P.c6.sphere.homotopyEquiv_sphere

/-- C7: realizability of the transported satellite pin, given `FullDetectionPackage`. -/
theorem pin_realizable : P.toSetup.pin.toMatchedPinData.Realizable :=
  P.c7.realizable

/-- C4/C8: **Theorem 5.A (`zeroIncl.QuasiIso`)** discharged via `WidthRegularization`. -/
theorem thm_5A : P.toSetup.sewing.zeroIncl.QuasiIso :=
  P.c8WidthReg.thm_5A

/-- C4/C8: Theorem 5.A and `toClv` torus-class transport discharged via `WidthRegularization`. -/
theorem thm_5A_and_toClv :
    ∃ h5A : P.toSetup.sewing.zeroIncl.QuasiIso, ∀ j : ℕ,
      (P.toSetup.sewing.vert ∘ₗ P.toSetup.sewing.proj0.mapH ∘ₗ P.toSetup.sewing.zeroToW.mapH ∘ₗ
        (LinearEquiv.ofBijective P.toSetup.sewing.zeroIncl.mapH h5A).symm.toLinearMap ∘ₗ
        P.toSetup.sewing.toIni.mapH)
        (P.toSetup.sewing.eval.torusClass (P.toSetup.sphere.cap 0) j) =
      DGCat.barClass P.toSetup.sewing.N P.toSetup.sewing.Kmod P.toSetup.sewing.pt
        (P.toSetup.sewing.torusN j) P.toSetup.sewing.kO (P.toSetup.sewing.torusN_closed j)
        P.toSetup.sewing.kO_closed P.toSetup.sewing.kO_deg :=
  P.c8WidthReg.thm_5A_and_toClv

/-- C9: Catalan rank in bidegree `(0, 0)` and `δ = 0` concentration on `P.toSetup.annular`
(`AnnularHeartPackage.exists_comparison_assembled`). -/
theorem annular_catalan_and_concentration (Q₁ Q₂ : List Bool) (m : ℕ)
    (hm : Q₁.length + Q₂.length = 2 * m) (hw : coreWinding Q₁ = coreWinding Q₂) :
    Module.finrank ℂ
        ((P.toSetup.annular.Ann.Hom (P.toSetup.annular.core Q₁)
          (P.toSetup.annular.core Q₂)).Hdeg 0 0) = catalan m ∧
      ∀ {h q : ℤ}, h + q = 0 → h ≠ 0 →
        (P.toSetup.annular.Ann.Hom (P.toSetup.annular.core Q₁)
          (P.toSetup.annular.core Q₂)).Hdeg h q = ⊥ := by
  let C := P.c9.toAnnularComparison P.c9Vanish
  exact ⟨C.hom_finrank_Hdeg_zero_of_traceComparison P.c9.toPlacement.teeTranscendental
      P.c9.traceComparison Q₁ Q₂ m hm hw,
    fun hq hh => C.hom_Hdeg_eq_bot_of_traceComparison P.c9.toPlacement.teeTranscendental
      P.c9.traceComparison Q₁ Q₂ m hm hw hq hh⟩

/-- C9: first-order moving-wire detection on `P.toSetup.annular.reconstruction`. -/
theorem annular_detectsWireJet :
    Annular.DetectsWireJet P.toSetup.annular.reconstruction.nu.hom :=
  P.toSetup.annular.detectsWireJet

/-- C9: all-order Artin moving-wire detection on `P.toSetup.annular.reconstruction`. -/
theorem annular_detectsArtinWireJet {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    Gl2.Annular.DetectsArtinWireJet P.toSetup.annular.reconstruction.nu.hom N s hN :=
  P.toSetup.annular.detectsArtinWireJet hN hs

private theorem annular_wireJet_obstructions_aux {G₁ G₂ : DerivedGluingTheory ℂ}
    (hG : G₁ = G₂) (A : AnnularTheory ℂ) :
    letI : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
    (Gl2.Annular.ObstructsOnePortLift G₁.marking.evaluator.signed.tee_transcendental
        (Annular.wireResidue ℂ).hom (Gl2.Annular.upperJetDisplacement A.reconstruction) ∧
      Gl2.Annular.ObstructsOnePortLift G₁.marking.evaluator.signed.tee_transcendental
        (Annular.wireResidue ℂ).hom (Gl2.Annular.reflectedJetDisplacement A.radialWire) ∧
      ∀ {N s : ℕ} (hN : 2 ≤ N), s < N →
        Gl2.Annular.ObstructsOnePortLift G₁.marking.evaluator.signed.tee_transcendental
          (Gl2.Annular.wireArtinResidue ℂ N (by omega)).hom
          (Gl2.Annular.artinUpperJetDisplacement A.reconstruction N s) ∧
        Gl2.Annular.ObstructsOnePortLift G₁.marking.evaluator.signed.tee_transcendental
          (Gl2.Annular.wireArtinResidue ℂ N (by omega)).hom
          (Gl2.Annular.reflectedArtinJetDisplacement A.radialWire N s)) →
    (Gl2.Annular.ObstructsOnePortLift G₂.marking.evaluator.signed.tee_transcendental
        (Annular.wireResidue ℂ).hom (Gl2.Annular.upperJetDisplacement A.reconstruction) ∧
      Gl2.Annular.ObstructsOnePortLift G₂.marking.evaluator.signed.tee_transcendental
        (Annular.wireResidue ℂ).hom (Gl2.Annular.reflectedJetDisplacement A.radialWire) ∧
      ∀ {N s : ℕ} (hN : 2 ≤ N), s < N →
        Gl2.Annular.ObstructsOnePortLift G₂.marking.evaluator.signed.tee_transcendental
          (Gl2.Annular.wireArtinResidue ℂ N (by omega)).hom
          (Gl2.Annular.artinUpperJetDisplacement A.reconstruction N s) ∧
        Gl2.Annular.ObstructsOnePortLift G₂.marking.evaluator.signed.tee_transcendental
          (Gl2.Annular.wireArtinResidue ℂ N (by omega)).hom
          (Gl2.Annular.reflectedArtinJetDisplacement A.radialWire N s)) := by
  subst hG
  exact id

/-- C9: first-order and all-order Artin `MixedDefectWireJet` curved one-port non-lifting
obstructions on `P.toSetup.annular.reconstruction` and `P.toSetup.annular.radialWire` over
`P.toDerivedGluingTheory`. -/
theorem annular_wireJet_obstructions :
    letI : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
    Gl2.Annular.ObstructsOnePortLift
        P.toDerivedGluingTheory.marking.evaluator.signed.tee_transcendental
        (Annular.wireResidue ℂ).hom
        (Gl2.Annular.upperJetDisplacement P.toSetup.annular.reconstruction) ∧
      Gl2.Annular.ObstructsOnePortLift
        P.toDerivedGluingTheory.marking.evaluator.signed.tee_transcendental
        (Annular.wireResidue ℂ).hom
        (Gl2.Annular.reflectedJetDisplacement P.toSetup.annular.radialWire) ∧
      ∀ {N s : ℕ} (hN : 2 ≤ N), s < N →
        Gl2.Annular.ObstructsOnePortLift
          P.toDerivedGluingTheory.marking.evaluator.signed.tee_transcendental
          (Gl2.Annular.wireArtinResidue ℂ N (by omega)).hom
          (Gl2.Annular.artinUpperJetDisplacement P.toSetup.annular.reconstruction N s) ∧
        Gl2.Annular.ObstructsOnePortLift
          P.toDerivedGluingTheory.marking.evaluator.signed.tee_transcendental
          (Gl2.Annular.wireArtinResidue ℂ N (by omega)).hom
          (Gl2.Annular.reflectedArtinJetDisplacement P.toSetup.annular.radialWire N s) := by
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  refine annular_wireJet_obstructions_aux P.c9Disk P.toSetup.annular ?_
  refine ⟨P.toSetup.annular.onePort_nonlifting_upperJet P.c9.toPlacement.teeTranscendental,
    P.toSetup.annular.onePort_nonlifting_radialWire P.c9.toPlacement.teeTranscendental,
    fun hN hs => ⟨?_, ?_⟩⟩
  · exact P.toSetup.annular.onePort_nonlifting_artinUpperJet P.c9.toPlacement.teeTranscendental
      hN hs
  · exact P.toSetup.annular.onePort_nonlifting_artinRadialWire P.c9.toPlacement.teeTranscendental
      hN hs

/-- C10: **Corollary 8.4** directly from `P.c10`. -/
theorem cor_8_4 : P.c10.classicalToHandle.IsStrict :=
  P.c10.cor_8_4

/-- C10: **Proposition 9.3** directly from `P.c10`. -/
theorem prop_9_3 :
    P.c10.Rcab.HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone P.c10.toPolygonData.cabUnitMap).HasRelativeBound 0 :=
  P.c10.prop_9_3

/-- C10: **Theorem 10.6** (`N.CohGE 0`) directly from `P.c10`. -/
theorem thm_10_6_N : P.toSetup.sewing.N.CohGE 0 :=
  P.c10.thm_10_6_N

/-- C10: **Theorem 10.6** (`Nf.CohGE 0`) directly from `P.c10`. -/
theorem thm_10_6_Nf : P.toSetup.polygon.Nf.CohGE 0 :=
  P.c10.thm_10_6_Nf

/-- C10: **Theorem 10.6** scalar injection `A_f ↪ H_δ^0 N_f`. -/
theorem thm_10_6_injective : Function.Injective P.toSetup.polygon.scal :=
  P.c10.thm_10_6_injective

/-- C10: **Theorem 10.6** Koszul-level scalar injection `H (localizedKoszul) ↪ H_δ^0 N_f`. -/
theorem koszulScal_injective : Function.Injective P.c10.koszulScal :=
  P.c10.koszulScal_injective

/-- C10: sewn cap-power identity on `P.toSetup.polygon` (`SeamVolume.GeometricModules.cap_powers`).
-/
theorem cap_powers (j : ℕ) :
    P.toSetup.polygon.fin.mapH (P.toSetup.sewing.toClv (P.toSetup.torusClass j)) =
      (DGCat.barPair P.toSetup.polygon.Nf P.toSetup.polygon.Kf P.toSetup.polygon.ptf).mapH₂
        (P.toSetup.polygon.scal (P.toSetup.polygon.t 0 ^ j))
        (SeamVolume.vacuum P.toSetup.polygon.toPolygonData) :=
  P.c10Markings.cap_powers j

/-- C11: Sections X:11.2–11.6 (`TestBound`) from `P.c11CubeEstimates`. -/
theorem testBound : P.toSetup.page.toPageEstimateData.TestBound :=
  P.c11CubeEstimates.testBound

/-- C11: **Theorem X:11.1 (`BoundZero`)** from `P.c11CubeEstimates`. -/
theorem thm_11_1 : P.toSetup.page.toPageEstimateData.BoundZero :=
  P.c11CubeEstimates.boundZero

/-- C11: **Theorem X:11.1_f (`LocalizedBoundZero`)** from `P.c11CubeEstimates`. -/
theorem localizedBoundZero : P.toSetup.page.toPageEstimateData.LocalizedBoundZero :=
  P.c11CubeEstimates.localizedBoundZero

/-- **Theorem X:13.1** on `P.toSetup`. -/
theorem thm_13_1 :
    P.toSetup.polygon.Wfin.CohGE 0 ∧
      ∀ ξ ∈ (P.toSetup.polygon.Nf.obj P.toSetup.polygon.ptf).Hδ 0,
        ((P.toSetup.polygon.sectors.toRight false).app P.toSetup.polygon.ptf).mapH ξ = 0 →
        P.toSetup.polygon.sewKO ξ = 0 → ξ = 0 :=
  P.toSetup.page.thm_13_1_of_cubeSupportInputs P.c11CubeEstimates.nonpositiveR3o
    P.c11CubeEstimates.cubeInputs

/-- **Theorem X:13.1 (`scalFin_injective`)** on `P.toSetup`. -/
theorem scalFin_injective : Function.Injective P.toSetup.polygon.scalFin :=
  P.toCubeDetectionInputs.scalFin_injective

/-- **Theorem X:1.2 (Torus detection)** on `P.toSetup`. -/
theorem torus_detection : LinearIndependent ℂ P.toSetup.torusClass :=
  P.toCubeDetectionInputs.torus_detection

/-- **Theorem X:1.1(1)** over `ℂ` on `P.toSetup`. -/
theorem torusPairs_linearIndependent :
    LinearIndependent ℂ
      (P.toDerivedGluingTheory.lasagna.torusPairs P.toSetup.sphere.X P.toSetup.sphere.o
        (P.toSetup.sphere.cap 0)) :=
  P.toCubeDetectionInputs.torusPairs_linearIndependent

/-- **Theorem X:1.1(1)** rational descent over `ℚ` on `P.toSetup`. -/
theorem rational_torusPairs_linearIndependent :
    LinearIndependent ℚ
      (P.toSetup.ordinary.rational.torusPairs P.toSetup.sphere.X P.toSetup.sphere.o
        (P.toSetup.sphere.cap 0)) :=
  P.toCubeDetectionInputs.rational_torusPairs_linearIndependent

/-- **Theorem X:1.1(2)** ("not diffeomorphic to `S⁴`") on `P.toSetup`. -/
theorem isEmpty_diffeo : IsEmpty (P.toSetup.sphere.X.Diffeo standardS4) :=
  P.toCubeDetectionInputs.isEmpty_diffeo

include P in
/-- Conditional existence of an exotic `S⁴` given `P : FullDetectionPackage`. -/
theorem exists_exotic_sphere :
    ∃ X : ClosedSmooth4, Nonempty (ContinuousMap.HomotopyEquiv X S4) ∧
      IsEmpty (X.Diffeo standardS4) :=
  ⟨P.toSetup.sphere.X, P.homotopyEquiv_sphere, P.isEmpty_diffeo⟩

end FullDetectionPackage

/-! ### Section 7: Conditional detection theorems given `FullDetectionPackage` -/

/-- Conditional exotic `S⁴` detection theorem: given an inhabitant `P : FullDetectionPackage`
(assuming all bundled inputs across C3 and C4–C11), produces `G : DerivedGluingTheory ℂ` and
`D : DetectionSetup G` recording:

* **C6**: `eulerChar4 D.sphere.X = 2` (from `KnotBarEulerCover`) and `D.sphere.X ≃ₕ S⁴`;
* **C7**: `Realizable` of the transported satellite matched pin;
* **C4/C8**: **Theorem 5.A** (`D.sewing.zeroIncl.QuasiIso`, from `WidthRegularizationWitness`)
  and `VacuumSewingSweepPackage D.sewing`;
* **C9**: Catalan `(0, 0)` ranks, `δ = 0` concentration, and first-order plus all-order Artin
  `MixedDefectWireJet` curved one-port non-lifting obstructions;
* **C10**: **Theorem 10.6** (`N.CohGE 0`, `Nf.CohGE 0`, `scal` injective) and Koszul-level
  injectivity `koszulScal_injective`;
* **C11**: **Theorem 11.1** (`BoundZero` and `LocalizedBoundZero`);
* **Theorem 13.1**: `scalFin_injective`;
* **Theorem 1.2**: torus detection (`LinearIndependent ℂ D.torusClass`);
* **Theorem 1.1(1)**: linear independence of parallel torus pairs over `ℂ` and `ℚ`;
* **Theorem 1.1(2)**: `IsEmpty (D.sphere.X.Diffeo standardS4)`.

This theorem is conditional on `P : FullDetectionPackage` and does not construct an inhabitant
of `FullDetectionPackage`. -/
theorem exists_full_exotic_s4_of_fullPackage (P : FullDetectionPackage.{u, v}) :
    ∃ (G : DerivedGluingTheory ℂ) (D : DetectionSetup G),
      eulerChar4 D.sphere.X = 2 ∧
      D.pin.toMatchedPinData.Realizable ∧
      D.sewing.zeroIncl.QuasiIso ∧
      Nonempty (VacuumSewing.VacuumSewingSweepPackage D.sewing) ∧
      (∀ (Q₁ Q₂ : List Bool) (m : ℕ), Q₁.length + Q₂.length = 2 * m →
        coreWinding Q₁ = coreWinding Q₂ →
        Module.finrank ℂ
            ((D.annular.Ann.Hom (D.annular.core Q₁) (D.annular.core Q₂)).Hdeg 0 0) = catalan m ∧
          ∀ {h q : ℤ}, h + q = 0 → h ≠ 0 →
            (D.annular.Ann.Hom (D.annular.core Q₁) (D.annular.core Q₂)).Hdeg h q = ⊥) ∧
      Annular.DetectsWireJet D.annular.reconstruction.nu.hom ∧
      (∀ {N s : ℕ} (hN : 1 ≤ N), 1 ≤ s →
        Gl2.Annular.DetectsArtinWireJet D.annular.reconstruction.nu.hom N s hN) ∧
      (letI : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
       Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
         (Annular.wireResidue ℂ).hom (Gl2.Annular.upperJetDisplacement D.annular.reconstruction) ∧
       Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
         (Annular.wireResidue ℂ).hom (Gl2.Annular.reflectedJetDisplacement D.annular.radialWire) ∧
       ∀ {N s : ℕ} (hN : 2 ≤ N), s < N →
         Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
           (Gl2.Annular.wireArtinResidue ℂ N (by omega)).hom
           (Gl2.Annular.artinUpperJetDisplacement D.annular.reconstruction N s) ∧
         Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
           (Gl2.Annular.wireArtinResidue ℂ N (by omega)).hom
           (Gl2.Annular.reflectedArtinJetDisplacement D.annular.radialWire N s)) ∧
      (D.sewing.N.CohGE 0 ∧ D.polygon.Nf.CohGE 0 ∧ Function.Injective D.polygon.scal ∧
        Function.Injective P.c10.koszulScal) ∧
      (D.page.toPageEstimateData.BoundZero ∧ D.page.toPageEstimateData.LocalizedBoundZero) ∧
      Function.Injective D.polygon.scalFin ∧
      LinearIndependent ℂ D.torusClass ∧
      LinearIndependent ℂ (G.lasagna.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0)) ∧
      LinearIndependent ℚ
        (D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0)) ∧
      Nonempty (ContinuousMap.HomotopyEquiv D.sphere.X S4) ∧
      IsEmpty (D.sphere.X.Diffeo standardS4) :=
  ⟨P.toDerivedGluingTheory, P.toSetup, P.eulerChar4_eq_two, P.pin_realizable, P.thm_5A,
    ⟨P.toSweepPackage⟩, P.annular_catalan_and_concentration, P.annular_detectsWireJet,
    fun hN hs => P.annular_detectsArtinWireJet hN hs, P.annular_wireJet_obstructions,
    ⟨P.thm_10_6_N, P.thm_10_6_Nf, P.thm_10_6_injective, P.koszulScal_injective⟩,
    ⟨P.thm_11_1, P.localizedBoundZero⟩, P.scalFin_injective, P.torus_detection,
    P.torusPairs_linearIndependent, P.rational_torusPairs_linearIndependent,
    P.homotopyEquiv_sphere, P.isEmpty_diffeo⟩

/-- Conditional negation of Mathlib's 4-dimensional smooth Poincaré statement
(`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere`), given `P : FullDetectionPackage`.

The proof discards 14 of the 16 conjuncts of `exists_full_exotic_s4_of_fullPackage P` and uses
only `DetectionSetup.isEmpty_diffeo` (applied to `D := P.toSetup`, which yields
`IsEmpty (D.sphere.X.Diffeo standardS4)`) together with the homotopy equivalence
`D.sphere.X ≃ₕ S⁴` (from `P.c6.sphere.homotopyEquiv_sphere`, i.e., `KnotBarEulerCover`).

It does not construct an inhabitant of `FullDetectionPackage` or discharge `ExoticS4/Main.lean`.
Specifically, `P : FullDetectionPackage` takes the following assumed inputs:
* `c3 : C3GluingSource ℂ` (assembling `DerivedGluingTheory ℂ`);
* `c6 : EulerCoveredDetectionManifold` (closed smooth 4-manifold, cut, torus caps, bar groups,
  free exterior `π₁`, `SimplyConnectedSpace`, `KnotBarEulerCover`, and `SphereGroupMarking`);
* `c7 : SatellitePinData ℂ` (affine-rigid satellite `MatchedPinData ℂ` and placed narrow Heegaard
  markings);
* `c8 : DetectionVacuum` (ordinary comparison, vacuum sewing, and three-page refinement) and
  `c8WidthReg : WidthRegularizationWitness` (not used by `P.toSetup` or `isEmpty_diffeo`);
* `c9 : AnnularHeartPackage ℂ` with `c9Disk` and `c9Vanish : c9.VanishingWitness`;
* `c10 : CleavedPolygonPackage` with `c10Annular`, `c10Comparison`,
  `c10SectorData : CleavedSectorData`, `c10Markings : SeamVolume.GeometricModules`, and
  `c10TraceData : MatchedArcTraceData`;
* `c11CubeEstimates : CubePageEstimateData`. -/
theorem smooth_poincare_dimension_four_false_of_fullPackage (P : FullDetectionPackage.{u, v}) :
    ¬ ∀ (M : Type) [TopologicalSpace M] [T2Space M],
      ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4 := by
  intro H
  obtain ⟨_, D, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨e⟩, hne⟩ :=
    exists_full_exotic_s4_of_fullPackage P
  exact hne.false (H D.sphere.X.carrier D.sphere.X.charted D.sphere.X.smooth e).some

end FullBridge

end ExoticS4
