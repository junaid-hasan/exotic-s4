/-
Paper X, Theorem 1.2 (torus detection) and Theorem 1.1: assembly.
-/
module

public import ExoticS4.Paper.DetectionPageSewing
public import ExoticS4.Paper.DetectionCapLift
public import ExoticS4.Paper.DetectionRationalFillings
public import ExoticS4.Paper.GeometricDetectionModules
public import ExoticS4.Paper.Manifold.EulerCharacteristic
public import ExoticS4.Paper.Handles.CleavedPolygonAssembly
public import ExoticS4.Paper.Heart.PageInputs
public import ExoticS4.Paper.Characters.ComplexPinData

/-!
# Torus detection (paper X, Theorems 1.1 and 1.2)

`DetectionSetup G` bundles the constructions of the paper for one pair of primes: the knot-bar
sphere, the pin, the vacuum sewing, the polygon module and the page estimate.
`DetectionInputs G` names the dependent C6–C11 construction inputs on the local C3 theory.
`DetectionInputs.toSetup` and `exists_detectionSetup_of_inputs` assemble them without
admissions. The unconditional `exists_detectionSetup` obtains C3 and then admits only
existence of these named inputs; constructing that joint witness remains open.

From a `DetectionSetup` the theorems below are proved, not assumed: equality of images
(node G.1), Theorem 1.2 (node G.2), Theorem 1.1(1) (node G.3a) and the headline (node G.3b).
-/

@[expose] public section

namespace ExoticS4

variable {k : Type} [Field k] [CharZero k]

/-- C6: the chosen knot-bar sphere and its based exterior marking
(X 815–963, 1103–1116). This record asserts no existence of the construction. -/
structure DetectionManifold where
  /-- The knot primes chosen in X 1103–1116. -/
  (p₁ p₂ : ℕ)
  prime₁ : p₁.Prime
  prime₂ : p₂.Prime
  distinct : p₁ ≠ p₂
  five_le₁ : 5 ≤ p₁
  five_le₂ : 5 ≤ p₂
  /-- The marked knot-bar sphere (C6, X 815–963). -/
  sphere : KnotBarSphere p₁ p₂
  /-- Based exterior and bar-group comparisons (C6, X 816–963). -/
  groups : SphereGroupMarking sphere

/-- C7: the pin and its based page loops on the very bars of C6
(X 1330–1468, 1998–2004). -/
structure DetectionPin (m : DetectionManifold) where
  /-- The pin on the placed knot bars (C7, X 1330–1468). -/
  pin : MatchedPin k m.sphere.bars
  pin_bar : ∀ i, (pin.marking i).bar = (m.sphere.placedBar i).marked
  /-- Based representatives of the page loops (X 1998–2004). -/
  loops : BasedPageLoops pin

/-- Narrow Heegaard marking data directly on the placed bar `(m.sphere.placedBar i).marked` of a
`DetectionManifold m`. Converting via `toNarrowMarking` satisfies `pin_bar` definitionally
(Proposition 3.4, X 1330–1468). -/
structure PlacedBarNarrowMarking (m : DetectionManifold) (i : Fin 3)
    (ρ : m.sphere.bars.H i →* Matrix.SpecialLinearGroup (Fin 2) k) where
  /-- The genus of the Heegaard surface. -/
  genus : ℕ
  two_le_genus : 2 ≤ genus
  /-- The images of `x₀ = 1, x₁, …, x_g` in `π₁ H`. -/
  word : Fin (genus + 1) → m.sphere.bars.H i
  word_zero : word 0 = 1
  generates : Subgroup.closure (Set.range word) = ⊤
  /-- The two vertices of each edge of the triangulation. -/
  edge : Fin (3 * genus - 3) → Fin (genus + 1) × Fin (genus + 1)
  /-- The three edges of each triangle. -/
  pants : Fin (2 * genus - 2) → Fin 3 → Fin (3 * genus - 3)
  triangle : ∀ P, ∃ a b c : Fin (genus + 1), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    s((edge (pants P 0)).1, (edge (pants P 0)).2) = s(a, b) ∧
    s((edge (pants P 1)).1, (edge (pants P 1)).2) = s(b, c) ∧
    s((edge (pants P 2)).1, (edge (pants P 2)).2) = s(a, c)
  two_faces : ∀ e, (Finset.univ.filter fun P => ∃ t, pants P t = e).card = 2
  /-- A relative splitting of the placed bar factor and both complete disk systems. -/
  splitting : KnotBar.BarHeegaardSplitting (m.sphere.placedBar i).marked.space genus
  /-- Embedded cuffs and complementary pants on that splitting surface. -/
  embeddedPants : KnotBar.BarPantsDecomposition splitting.surface pants
  /-- The cuff words match the based, oriented embedded cuffs. -/
  cuffClass_eq : ∀ e, (m.sphere.placedBar i).marked.groupEquiv (embeddedPants.cuffClass e) =
    word (edge e).1 * (word (edge e).2)⁻¹
  narrow : ∀ e, ∃ (j : Fin 3) (g : m.sphere.bars.H i),
    g * (word (edge e).1 * (word (edge e).2)⁻¹) * g⁻¹ ∈ (m.sphere.bars.incl i j).range
  independent : ∀ (P : Fin (2 * genus - 2)) (r : Fin 3 → AlgebraicClosure k),
    (∀ t, r t ≠ 0 ∧ r t + (r t)⁻¹ = algebraMap k (AlgebraicClosure k)
      ((ρ (word (edge (pants P t)).1 * (word (edge (pants P t)).2)⁻¹)).val.trace ^ 2 - 2)) →
    ∀ e : Fin 3 → ℤ, e ≠ 0 → ¬ IsAlgebraic ℚ (∏ t, r t ^ e t)

/-- Convert placed-bar narrow marking data to a `NarrowMarking` whose `bar` field is definitionally
`(m.sphere.placedBar i).marked`. -/
def PlacedBarNarrowMarking.toNarrowMarking {m : DetectionManifold} {i : Fin 3}
    {ρ : m.sphere.bars.H i →* Matrix.SpecialLinearGroup (Fin 2) k}
    (M : PlacedBarNarrowMarking m i ρ) :
    NarrowMarking m.sphere.bars i ρ where
  genus := M.genus
  two_le_genus := M.two_le_genus
  word := M.word
  word_zero := M.word_zero
  generates := M.generates
  edge := M.edge
  pants := M.pants
  triangle := M.triangle
  two_faces := M.two_faces
  bar := (m.sphere.placedBar i).marked
  splitting := M.splitting
  embeddedPants := M.embeddedPants
  cuffClass_eq := M.cuffClass_eq
  narrow := M.narrow
  independent := M.independent

/-- The knot-bar sphere, pin and marked vacuum sewing for one member of the
family (construct nodes C6–C8). The ordinary coefficient comparison and chosen
closed evaluation are C8 inputs, beyond the local C3 theory. -/
structure DetectionGeometry (G : DerivedGluingTheory k) extends DetectionManifold where
  /-- Ordinary scalar extension to the pin field (X 273–280). -/
  ordinary : RationalFillingComparison G.lasagna sphere
  /-- The pin on the placed knot bars (C7, X 1330–1468). -/
  pin : MatchedPin k sphere.bars
  pin_bar : ∀ i, (pin.marking i).bar = (sphere.placedBar i).marked
  /-- Based representatives of the page loops (X 1998–2004). -/
  loops : BasedPageLoops pin
  /-- The chosen vacuum sewing on this sphere and pin (C8, X 1984–2028). -/
  sewing : VacuumSewing G sphere pin
  /-- The actual three-page refinement with supported cap lifts (X 8164–8169). -/
  pageSewing : DetectionPageSewing sewing loops (CapLift.ofPolygonPairs sewing.eval)

/-- C8: the ordinary coefficient comparison, vacuum sewing and actual three-page
refinement on the specified C6 sphere and C7 pin (X 1991–2028, 8164–8169). -/
structure DetectionVacuum (G : DerivedGluingTheory k) (m : DetectionManifold)
    (p : DetectionPin (k := k) m) where
  /-- Ordinary scalar extension to the pin field (X 273–280). -/
  ordinary : RationalFillingComparison G.lasagna m.sphere
  /-- The chosen vacuum sewing on this sphere and pin (C8, X 1984–2028). -/
  sewing : VacuumSewing G m.sphere p.pin
  /-- The actual three-page refinement with supported cap lifts (X 8164–8169). -/
  pageSewing : DetectionPageSewing sewing p.loops (CapLift.ofPolygonPairs sewing.eval)

/-- Assemble only the C6–C8 records, keeping all their geometric inputs explicit. -/
def DetectionVacuum.geometry {G : DerivedGluingTheory k} {m : DetectionManifold}
    {p : DetectionPin (k := k) m} (v : DetectionVacuum G m p) : DetectionGeometry G where
  toDetectionManifold := m
  ordinary := v.ordinary
  pin := p.pin
  pin_bar := p.pin_bar
  loops := p.loops
  sewing := v.sewing
  pageSewing := v.pageSewing

/-- All geometric and module data used by the detection theorem
(X 8156–8180). -/
structure DetectionSetup (G : DerivedGluingTheory k) extends DetectionGeometry G where
  /-- The fixed ordinary evaluation of this cut (F l.275–280). -/
  cutEvaluation : ClosedEvaluation k G.lasagna sphere.X sphere.o sphere.cutY
  eval_eq : sewing.eval = cutEvaluation
  /-- The meridional cut comparison from C9 on the same disk theory (X l.1752–1760). -/
  annular : AnnularTheory k
  /-- The comparison with the full meridional trace of the chosen disk theory. -/
  annularComparison : AnnularComparison G.gl2 annular
  /-- The polygon module (C10). -/
  polygon : PolygonModule sewing
  annular_eq : polygon.annular = annular
  annularComparison_eq : (annular_eq ▸ polygon.annularTie) = annularComparison
  /-- Scalar comparison on the ordinary and first-jet charts (X l.6090–6177). -/
  traceLocalization : PolygonTraceLocalization polygon
  /-- The page estimate (C11). -/
  page : PageEstimate polygon
  /-- Pointed cap comparisons (X l.8160–8173). -/
  finalComparison : FinalSewingComparison page

/-- Geometric construction inputs before calculating either detection sign
(X 6498–6523, 8096–8127, 8162–8173). The original cut evaluation is already
specified by C8, and the annular theory and comparison by the polygon data. -/
structure DetectionConstruction (G : DerivedGluingTheory k) extends DetectionGeometry G where
  /-- The polygon model and the splitting at the algebra level. -/
  sector : PolygonSectorData sewing
  /-- Horizontal cuts, page and polygon markings, and pointed cap comparisons. -/
  modules : SeamVolume.GeometricModules sector
  /-- The independent ordinary and first-jet trace comparison. -/
  traceLocalization : PolygonTraceLocalization modules.polygon
  /-- Page estimates prior to the vacuum-sign boundary. -/
  estimates : PageEstimateData modules.polygon

/-- Construct C10 and C11 from unsigned module data and their local
geometric markings. Neither positive-sector statement, the boundary for the
volume action, nor the cap intertwining square is a construction input
(X 6498–6523, 8096–8127, 8162–8173). -/
noncomputable def DetectionConstruction.toSetup {G : DerivedGluingTheory k}
    (d : DetectionConstruction G) : DetectionSetup G where
  toDetectionGeometry := d.toDetectionGeometry
  cutEvaluation := d.sewing.eval
  eval_eq := rfl
  annular := d.sector.annular
  annularComparison := d.sector.annularTie
  polygon := d.modules.polygon
  annular_eq := rfl
  annularComparison_eq := rfl
  traceLocalization := d.traceLocalization
  page := d.modules.page d.estimates
  finalComparison := d.modules.finalComparison d.estimates

/-- Named, dependent C6–C11 construction inputs on the local C3 theory
(X 6498–6523, 7962–8038, 8096–8127, 8156–8180).

C9 is compared with the same disk theory and tied to the C10 sector. The
markings construct both positive signs and the supported cap comparison;
neither sign is assumed separately. This record asserts no existence and
does not certify a numerical good prime for an integral marking (X 8121–8125). -/
structure DetectionInputs (G : DerivedGluingTheory ℂ) where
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
  /-- C10: ordinary and first-jet trace localization (X 6090–6177). -/
  c10Trace : PolygonTraceLocalization c10Markings.polygon
  /-- C11: page estimates before the vacuum-sign boundary (X 6741–7632). -/
  c11Estimates : PageEstimateData c10Markings.polygon

/-- Assemble C6–C11 from the named inputs, including the proved positive signs
and supported cap comparison (X 6498–6523, 8096–8127, 8162–8173). -/
noncomputable def DetectionInputs.toSetup {G : DerivedGluingTheory ℂ}
    (inputs : DetectionInputs G) : DetectionSetup G where
  toDetectionGeometry := inputs.c8.geometry
  cutEvaluation := inputs.c8.sewing.eval
  eval_eq := rfl
  annular := inputs.c9
  annularComparison := inputs.c9Comparison
  polygon := inputs.c10Markings.polygon
  annular_eq := inputs.c10Annular
  annularComparison_eq := inputs.c10Comparison
  traceLocalization := inputs.c10Trace
  page := inputs.c10Markings.page inputs.c11Estimates
  finalComparison := inputs.c10Markings.finalComparison inputs.c11Estimates


/-- **Conditional assembly of C6–C11 on the local C3 theory**
(X 6498–6523, 7962–8038, 8096–8127, 8156–8180).
No existence of the named geometric inputs is asserted. -/
theorem exists_detectionSetup_of_inputs (G : DerivedGluingTheory ℂ)
    (inputs : DetectionInputs G) : Nonempty (DetectionSetup G) :=
  ⟨inputs.toSetup⟩

/-- C6 sphere inputs with `eulerChar4 X = 2` discharged by an iterated Mayer–Vietoris open
cover (`EulerCharacteristic.KnotBarEulerCover`, X 705–715, 889–907). -/
structure ReducedKnotBarSphere (p₁ p₂ : ℕ) where
  /-- The closed smooth four-manifold. -/
  X : ClosedSmooth4
  /-- Its orientation. -/
  o : X.Orientation
  /-- The cut along `Y = ∂O`. -/
  cutY : Cut X
  /-- The four framed polygon torus caps. -/
  cap : Fin 4 → TorusCap X
  cap_pos : ∀ j p, 0 < cutY.f ((cap j).ι p)
  cap_disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (cap i).ι) (Set.range (cap j).ι)
  /-- The groups of the three handle bars. -/
  bars : BarGroups
  /-- The marked bar factors placed on the bar side of the cut. -/
  placedBar : ∀ i, PlacedHandleBar cutY bars i
  /-- Torus-knot companion identifications `T(2, p₁)` and `T(2, p₂)`. -/
  companion₁ : Nonempty (bars.piece 0 2 ≃* PresentedGroup
    ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ p₁)⁻¹} : Set (FreeGroup (Fin 2))))
  companion₂ : Nonempty (bars.piece 1 2 ≃* PresentedGroup
    ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ p₂)⁻¹} : Set (FreeGroup (Fin 2))))
  /-- The fundamental group of the cap exterior is free of rank four (Theorem 2.2). -/
  exterior_free : ∀ w : ↥(⋃ j, (cap j).closedDisk)ᶜ,
    Nonempty (FundamentalGroup ↥(⋃ j, (cap j).closedDisk)ᶜ w ≃* FreeGroup (Fin 4))
  /-- Simple connectivity (Proposition 2.3). -/
  simplyConnected : SimplyConnectedSpace X
  /-- Iterated Mayer–Vietoris cover discharging `eulerChar4 X = 2`. -/
  eulerCover : EulerCharacteristic.KnotBarEulerCover X

/-- Assemble a `KnotBarSphere` from `ReducedKnotBarSphere`, proving `eulerChar4 X = 2`
via `KnotBarEulerCover.eulerChar4_eq_two`. -/
def ReducedKnotBarSphere.toKnotBarSphere {p₁ p₂ : ℕ}
    (s : ReducedKnotBarSphere p₁ p₂) : KnotBarSphere p₁ p₂ where
  X := s.X
  o := s.o
  cutY := s.cutY
  cap := s.cap
  cap_pos := s.cap_pos
  cap_disjoint := s.cap_disjoint
  bars := s.bars
  placedBar := s.placedBar
  companion₁ := s.companion₁
  companion₂ := s.companion₂
  exterior_free := s.exterior_free
  simplyConnected := s.simplyConnected
  euler := s.eulerCover.eulerChar4_eq_two

/-- Reduced C6 manifold inputs on fixed knot primes `(p₁, p₂)`, replacing `KnotBarSphere.euler`
by `KnotBarEulerCover`. The prime pair itself is chosen unconditionally by
`Characters.exists_two_prime_rigid_matchedPin_complex_rat` (X 815–963, 1103–1116). -/
structure ReducedDetectionManifold (p₁ p₂ : ℕ) where
  /-- The marked knot-bar sphere with its Mayer–Vietoris cover. -/
  sphere : ReducedKnotBarSphere p₁ p₂
  /-- Based exterior and bar-group comparisons (X 816–963). -/
  groups : SphereGroupMarking sphere.toKnotBarSphere

/-- Assemble `DetectionManifold` from `ReducedDetectionManifold` and the unconditionally chosen
prime witnesses. -/
def ReducedDetectionManifold.toDetectionManifold {p₁ p₂ : ℕ}
    (m : ReducedDetectionManifold p₁ p₂) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) (h5₁ : 5 ≤ p₁) (h5₂ : 5 ≤ p₂) :
    DetectionManifold where
  p₁ := p₁
  p₂ := p₂
  prime₁ := hp₁
  prime₂ := hp₂
  distinct := hne
  five_le₁ := h5₁
  five_le₂ := h5₂
  sphere := m.sphere.toKnotBarSphere
  groups := m.groups

/-- Reduced C7 pin inputs: given an unconditionally constructed affine-rigid complex pin `pin₀` on
`satelliteBarGroups`, assembling `DetectionPin (k := ℂ) m` reduces purely to placed-bar narrow
Heegaard/pants markings and page-loop basepoints and basing tails (Proposition 3.4, X 1330–1468,
1998–2004). `MatchedPinData`, `AffineRigid`, and `pin_bar` are discharged automatically. -/
structure ReducedDetectionPin (m : DetectionManifold)
    (pin₀ : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)) where
  /-- Narrow Heegaard and pants markings on the three placed bars (Proposition 3.4, X 1330–1468). -/
  marking : ∀ i, PlacedBarNarrowMarking (k := ℂ) m i
    ((pin₀.transport m.groups.bars.symm).ρ i)
  /-- Basepoints on the three embedded Heegaard surfaces (X 1998–2004). -/
  base : ∀ i, (marking i).splitting.surface.carrier
  /-- Basing paths from each placed bar basepoint to the corresponding Heegaard surface. -/
  tail : ∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
    ((marking i).splitting.surface.incl (base i))

/-- Assemble `DetectionPin (k := ℂ) m` from `ReducedDetectionPin` and `pin₀.AffineRigid`,
discharging `MatchedPinData`, `AffineRigid`, and `pin_bar` (satisfied definitionally). -/
noncomputable def ReducedDetectionPin.toDetectionPin {m : DetectionManifold}
    {pin₀ : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)}
    (p : ReducedDetectionPin m pin₀) (hrigid : pin₀.AffineRigid) :
    DetectionPin (k := ℂ) m where
  pin :=
    { toMatchedPinData := pin₀.transport m.groups.bars.symm
      affineRigid := hrigid.transport m.groups.bars.symm
      marking := fun i => (p.marking i).toNarrowMarking }
  pin_bar _ := rfl
  loops := { base := p.base, tail := p.tail }

open scoped TensorProduct in
/-- Reduced C8 vacuum inputs: replaces `RationalFillingComparison` (6 fields) with the 4
ball-level inputs of `RationalFillingComparison.ofBallComparison`, discharging `fillings`
and `filling_eq` via `Skein.lift` (X 273–280; F 199–210). -/
structure ReducedDetectionVacuum (G : DerivedGluingTheory ℂ) (m : DetectionManifold)
    (p : DetectionPin (k := ℂ) m) where
  /-- The ordinary lasagna theory over `ℚ`. -/
  rational : LasagnaTheory ℚ
  /-- Scalar extension on link homology labels. -/
  label : ∀ ℓ, (ℂ ⊗[ℚ] rational.algebra.H ℓ) ≃ₗ[ℂ] G.lasagna.algebra.H ℓ
  /-- Grading compatibility of label extension. -/
  label_grade : ∀ ℓ h, Submodule.span ℂ
    {x | ∃ v ∈ rational.algebra.grade ℓ h, label ℓ ((1 : ℂ) ⊗ₜ[ℚ] v) = x} =
      G.lasagna.algebra.grade ℓ h
  /-- Ball-evaluation compatibility of label extension. -/
  ball_eq : ∀ {ℓ} (B : BallFilling rational.algebra.H ℓ),
    label ℓ ((1 : ℂ) ⊗ₜ[ℚ] rational.algebra.ev B) =
      G.lasagna.algebra.ev (B.mapLabels fun j v => label j ((1 : ℂ) ⊗ₜ[ℚ] v))
  /-- The chosen vacuum sewing on this sphere and pin (X 1984–2028). -/
  sewing : VacuumSewing G m.sphere p.pin
  /-- The three-page refinement with cap-supported lifts (X 8164–8169). -/
  pageSewing : DetectionPageSewing sewing p.loops (CapLift.ofPolygonPairs sewing.eval)

/-- Assemble `DetectionVacuum` from `ReducedDetectionVacuum`. -/
noncomputable def ReducedDetectionVacuum.toDetectionVacuum {G : DerivedGluingTheory ℂ}
    {m : DetectionManifold} {p : DetectionPin (k := ℂ) m}
    (v : ReducedDetectionVacuum G m p) : DetectionVacuum G m p where
  ordinary := RationalFillingComparison.ofBallComparison v.rational v.label v.label_grade v.ball_eq
  sewing := v.sewing
  pageSewing := v.pageSewing

/-- Reduced C10 trace-localization inputs: supplies the 8 geometric/pin comparison fields of
`PolygonTraceLocalization.ofMatchedArcs`, discharging the 9 algebraic arc-ring, universal-arc,
and localization fields (X 6090–6177). -/
structure ReducedTraceLocalization {G : DerivedGluingTheory ℂ} {p₁ p₂ : ℕ}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin ℂ K.bars} {S : VacuumSewing G K pin}
    (M : PolygonModule S) where
  /-- Squared-trace functions on the bar groups landing in `OrderZeroRing`. -/
  squaredTrace : ∀ i, K.bars.H i →
    Handles.MatchedArcs.OrderZeroRing M.matchedActive
      (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests)
  /-- Matching of polygon traces with the order-zero coordinate ring. -/
  matched : PolygonMatched K.bars squaredTrace
    (Handles.MatchedArcs.orderZeroPolygon M.matchedActive
      (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests))
  /-- Projective holonomy realization over algebraically closed extensions. -/
  holonomy : ∀ (B : Type) [Field B] [IsAlgClosed B] [Algebra ℂ B]
    (p : Handles.MatchedArcs.OrderZeroRing M.matchedActive
      (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests) →ₐ[ℂ] B),
    ∃ r : ∀ i, K.bars.H i → Matrix.GeneralLinearGroup (Fin 2) B,
      (∀ i g h, ∃ u : Bˣ, (r i (g * h)).val = (u : B) • ((r i g).val * (r i h).val)) ∧
      ∀ i g, p (squaredTrace i g) = sqTrace (r i g).val
  /-- Specialization to the chosen pin. -/
  atPin : Handles.MatchedArcs.OrderZeroRing M.matchedActive
    (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests) →ₐ[ℂ] ℂ
  pin_eq : ∀ i g, atPin (squaredTrace i g) = (pin.ρ i g).val.trace ^ 2
  /-- First-jet slot classes in the finally localized face algebra. -/
  slotClass : ∀ (_ : Fin 11), (M.Rf.Hom M.ptf M.ptf).H
  slotClass_eq : ∀ e, let a := M.slotVacuum e
    HEq (slotClass e) ((((S.slotToR e).comp M.vacuumToFinal).map a a).mapH
      (((S.slotAlg e).Hom a a).cls ((M.slotFirstJet e).cycle a) ((M.slotFirstJet e).closed a)))
  /-- Action of the first-jet slot classes on matched scalars. -/
  slot_action : ∀ e b, (M.Nf.act M.ptf M.ptf).mapH₂ (M.scal b) (slotClass e) =
    M.scal (b * Handles.MatchedArcs.toFinal M.matchedActive
      (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests)
      (Handles.MatchedArcs.polygonCoeff M.matchedActive
        (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests) false
        (slotPolygon e) 1))

/-- Assemble `PolygonTraceLocalization` from `ReducedTraceLocalization`. -/
noncomputable def ReducedTraceLocalization.toPolygonTraceLocalization {G : DerivedGluingTheory ℂ}
    {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin ℂ K.bars} {S : VacuumSewing G K pin}
    {M : PolygonModule S} (t : ReducedTraceLocalization M) : PolygonTraceLocalization M :=
  PolygonTraceLocalization.ofMatchedArcs M t.squaredTrace t.matched t.holonomy
    t.atPin t.pin_eq t.slotClass t.slotClass_eq t.slot_action

/-- Reduced C11 page-estimate inputs: replaces `PageEstimateData.pageTests : PageTestModel`
with a nonpositive dg model `R3o` and `PageCalculation.SupportInputs` on all bounded-above
truncations, discharging `PageTestModel` via `PageTestModel.ofSupportInputs`
(Sections 11.2–11.6, Lemma 11.3, Lemma 11.5, Propositions 7.2/7.3; X 6877–7586). -/
structure ReducedPageEstimateData {G : DerivedGluingTheory ℂ} {p₁ p₂ : ℕ}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin ℂ K.bars} {S : VacuumSewing G K pin}
    (M : PolygonModule S) where
  /-- Three-page dg category `R'_o` before localization (X 6877–6885). -/
  R3o : DGCat ℂ
  /-- Distinguished vacuum object of `R'_o`. -/
  pt3o : R3o.Obj
  /-- Forgetful functor from `R'_o` to the vacuum category `S.R`. -/
  omit3o : DGCat.DGFunctor R3o S.R
  /-- Distinguished closed `(0, 0)`-cycle lifting `S.kO` in `omit3o.restrictLeft S.Kmod`. -/
  kO3 : ((omit3o.restrictLeft S.Kmod).obj pt3o).V
  kO3_closed : ((omit3o.restrictLeft S.Kmod).obj pt3o).d kO3 = 0
  kO3_deg : kO3 ∈ ((omit3o.restrictLeft S.Kmod).obj pt3o).deg 0 0
  omit3o_pt : omit3o.obj pt3o = S.pt
  kO3_eq : HEq kO3 S.kO
  /-- Test module and geometric data for the Section 11 page estimate. -/
  pageGeometry : PageCalculation.PageTestGeometry R3o pt3o
  /-- Nonpositive chain model for `R'_o` (X 6877–6885). -/
  nonpositiveR3o : R3o.NonpositiveHomological
  /-- Named inputs of Sections 11.2–11.6 on every bounded-above truncation. -/
  supportInputs : ∀ T : R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
    PageCalculation.SupportInputs pageGeometry (T.upperTruncation nonpositiveR3o n)
  /-- Cell resolution of `omit3o.restrictLeft S.Kmod` by `pageGeometry.test`. -/
  resK : CellResolution pageGeometry.test (omit3o.restrictLeft S.Kmod)
  /-- Cell resolution of the cone of the vacuum-cycle map `kO3` by `pageGeometry.test`. -/
  resCone : CellResolution pageGeometry.test
    (DGCat.LeftModule.cone ((omit3o.restrictLeft S.Kmod).ofElement pt3o kO3 kO3_closed kO3_deg))
  /-- Localized three-page dg category `R'_f`. -/
  R3f : DGCat ℂ
  /-- Forgetful functor from `R'_f` to the finally localized category `M.Rf`. -/
  omit3f : DGCat.DGFunctor R3f M.Rf
  omit3f_surj : Function.Surjective omit3f.obj
  /-- Lower-page dg category `F_p` sitting over `R'_f`. -/
  Fp : DGCat ℂ
  /-- Distinguished vacuum object of `F_p`. -/
  ptF : Fp.Obj
  /-- Strict comparison functor from `F_p` to `R'_f`. -/
  lower : DGCat.DGFunctor Fp R3f
  lower_surj : Function.Surjective lower.obj
  lower_strict : lower.IsStrict
  lower_pt : omit3f.obj (lower.obj ptF) = M.ptf
  /-- Localization functor `R'_o → R'_f`. -/
  loc3 : DGCat.DGFunctor R3o R3f
  loc3_pt : loc3.obj pt3o = lower.obj ptF
  /-- Slot-algebra embeddings into `R'_o`. -/
  ordinarySlot : ∀ e, DGCat.DGFunctor (S.slotAlg e) R3o
  ordinarySlot_vacuum : ∀ e, (ordinarySlot e).comp omit3o = S.slotToR e
  ordinarySlot_pt : ∀ e, (ordinarySlot e).obj (M.slotVacuum e) = pt3o
  localizedSlot_vacuum : ∀ e, ((ordinarySlot e).comp loc3).comp omit3f =
    (S.slotToR e).comp M.vacuumToFinal
  invertedSlotJets : ∀ e a,
    ((M.slotFirstJet e).placedNext ((ordinarySlot e).comp loc3)
      (M.slotVacuum e) a 0).QuasiIso
  /-- Marked induction identification along `loc3`. -/
  markedLocalization : DGCat.DGFunctor.MarkedInduction loc3
    ((omit3o.restrictLeft S.Kmod).ofElement pt3o kO3 kO3_closed kO3_deg)
    (loc3_pt.symm ▸ (omit3f.restrictLeft M.Kf).ofElement (lower.obj ptF)
      (M.Kf.elemAt lower_pt M.kOf) (M.Kf.elemAt_closed lower_pt M.kOf_closed)
      (M.Kf.elemAt_deg lower_pt M.kOf_deg))
  /-- First intermediate sector category `F_1(χ)`. -/
  F1 : Bool → DGCat ℂ
  /-- Second intermediate sector category `F_2(χ)`. -/
  F2 : Bool → DGCat ℂ
  /-- Quasi-fully-faithful comparison from `F_p` to `F_1(χ)`. -/
  toF1 : ∀ χ, DGCat.DGFunctor Fp (F1 χ)
  toF1_surj : ∀ χ, Function.Surjective (toF1 χ).obj
  toF1_equiv : ∀ χ, (toF1 χ).IsQuasiFullyFaithful
  /-- Seam-sewing functor `F_1(χ) → F_2(χ)`. -/
  f12 : ∀ χ, DGCat.DGFunctor (F1 χ) (F2 χ)
  f12_surj : ∀ χ, Function.Surjective (f12 χ).obj
  /-- Remaining sewing functor `F_2(χ) → M.sectors.alg χ`. -/
  f2R : ∀ χ, DGCat.DGFunctor (F2 χ) (M.sectors.alg χ)
  /-- Intermediate category `F_1^♯(χ)` between axis and cuff sewing. -/
  F1sharp : Bool → DGCat ℂ
  /-- Axis-sewing step `F_1(χ) → F_1^♯(χ)`. -/
  f1Axis : ∀ χ, DGCat.DGFunctor (F1 χ) (F1sharp χ)
  /-- Cuff-sewing step `F_1^♯(χ) → F_2(χ)`. -/
  f1Cuff : ∀ χ, DGCat.DGFunctor (F1sharp χ) (F2 χ)
  /-- Cofiber data for the axis-sewing step. -/
  f1AxisSewing : ∀ χ, Handles.SewnCofibers (M.boundaryFirstJet 3).axisFirstJet (f1Axis χ)
  /-- Cofiber data for the cuff-sewing step. -/
  f1CuffSewing : ∀ χ, Handles.SewnCofibers (M.boundaryFirstJet 3).fullFirstJet (f1Cuff χ)
  f1_same_seam : ∀ χ, (f1AxisSewing χ).target = (f1CuffSewing χ).source
  f12_eq : ∀ χ, f12 χ = (f1Axis χ).comp (f1Cuff χ)
  f1Axis_surj : ∀ χ, Function.Surjective (f1Axis χ).obj
  /-- Intermediate category after sewing boundary seam `0`. -/
  F2afterZero : Bool → DGCat ℂ
  /-- Intermediate category after sewing boundary seams `0` and `1`. -/
  F2afterOne : Bool → DGCat ℂ
  /-- Boundary-seam `0` sewing step. -/
  f2Zero : ∀ χ, DGCat.DGFunctor (F2 χ) (F2afterZero χ)
  /-- Boundary-seam `1` sewing step. -/
  f2One : ∀ χ, DGCat.DGFunctor (F2afterZero χ) (F2afterOne χ)
  /-- Boundary-seam `2` sewing step into `M.sectors.alg χ`. -/
  f2Two : ∀ χ, DGCat.DGFunctor (F2afterOne χ) (M.sectors.alg χ)
  /-- Cofiber data for boundary-seam `0` sewing. -/
  f2ZeroSewing : ∀ χ, Handles.SewnCofibers (M.boundaryFirstJet 0).fullFirstJet (f2Zero χ)
  /-- Cofiber data for boundary-seam `1` sewing. -/
  f2OneSewing : ∀ χ, Handles.SewnCofibers (M.boundaryFirstJet 1).fullFirstJet (f2One χ)
  /-- Cofiber data for boundary-seam `2` sewing. -/
  f2TwoSewing : ∀ χ, Handles.SewnCofibers (M.boundaryFirstJet 2).fullFirstJet (f2Two χ)
  f2R_eq : ∀ χ, f2R χ = ((f2Zero χ).comp (f2One χ)).comp (f2Two χ)
  f2Zero_surj : ∀ χ, Function.Surjective (f2Zero χ).obj
  f2One_surj : ∀ χ, Function.Surjective (f2One χ).obj
  /-- Incident slot embeddings into the lower-page category `F_p`. -/
  forkSlot : ∀ j, DGCat.DGFunctor (S.slotAlg (incidentSlots j)) Fp
  fork_slot_lower : ∀ j, (forkSlot j).comp lower =
    (ordinarySlot (incidentSlots j)).comp loc3
  exterior_axis : ∀ χ j, (f1AxisSewing χ).Retains ((forkSlot j).comp (toF1 χ))
  exterior_cuff : ∀ χ j, (f1CuffSewing χ).Retains
    (((forkSlot j).comp (toF1 χ)).comp (f1Axis χ))
  exterior_zero : ∀ χ j, (f2ZeroSewing χ).Retains
    (((forkSlot j).comp (toF1 χ)).comp (f12 χ))
  exterior_one : ∀ χ j, (f2OneSewing χ).Retains
    ((((forkSlot j).comp (toF1 χ)).comp (f12 χ)).comp (f2Zero χ))
  exterior_two : ∀ χ j, (f2TwoSewing χ).Retains
    (((((forkSlot j).comp (toF1 χ)).comp (f12 χ)).comp (f2Zero χ)).comp (f2One χ))
  /-- Common sewing square comparing the page-sewing chain with `M.sectors.proj χ`. -/
  diagram : ∀ χ, DGCat.DGFunctor.CommonSewing (((toF1 χ).comp (f12 χ)).comp (f2R χ))
    ((lower.comp omit3f).comp (M.sectors.proj χ))

/-- Assemble `PageEstimateData` from `ReducedPageEstimateData`, discharging `pageTests`
via `PageTestModel.ofSupportInputs`. -/
noncomputable def ReducedPageEstimateData.toPageEstimateData {G : DerivedGluingTheory ℂ}
    {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin ℂ K.bars} {S : VacuumSewing G K pin}
    {M : PolygonModule S} (p : ReducedPageEstimateData M) : PageEstimateData M where
  R3o := p.R3o
  pt3o := p.pt3o
  omit3o := p.omit3o
  kO3 := p.kO3
  kO3_closed := p.kO3_closed
  kO3_deg := p.kO3_deg
  omit3o_pt := p.omit3o_pt
  kO3_eq := p.kO3_eq
  pageGeometry := p.pageGeometry
  pageTests := PageCalculation.PageTestModel.ofSupportInputs p.nonpositiveR3o p.supportInputs
  resK := p.resK
  resCone := p.resCone
  R3f := p.R3f
  omit3f := p.omit3f
  omit3f_surj := p.omit3f_surj
  Fp := p.Fp
  ptF := p.ptF
  lower := p.lower
  lower_surj := p.lower_surj
  lower_strict := p.lower_strict
  lower_pt := p.lower_pt
  loc3 := p.loc3
  loc3_pt := p.loc3_pt
  ordinarySlot := p.ordinarySlot
  ordinarySlot_vacuum := p.ordinarySlot_vacuum
  ordinarySlot_pt := p.ordinarySlot_pt
  localizedSlot_vacuum := p.localizedSlot_vacuum
  invertedSlotJets := p.invertedSlotJets
  markedLocalization := p.markedLocalization
  F1 := p.F1
  F2 := p.F2
  toF1 := p.toF1
  toF1_surj := p.toF1_surj
  toF1_equiv := p.toF1_equiv
  f12 := p.f12
  f12_surj := p.f12_surj
  f2R := p.f2R
  F1sharp := p.F1sharp
  f1Axis := p.f1Axis
  f1Cuff := p.f1Cuff
  f1AxisSewing := p.f1AxisSewing
  f1CuffSewing := p.f1CuffSewing
  f1_same_seam := p.f1_same_seam
  f12_eq := p.f12_eq
  f1Axis_surj := p.f1Axis_surj
  F2afterZero := p.F2afterZero
  F2afterOne := p.F2afterOne
  f2Zero := p.f2Zero
  f2One := p.f2One
  f2Two := p.f2Two
  f2ZeroSewing := p.f2ZeroSewing
  f2OneSewing := p.f2OneSewing
  f2TwoSewing := p.f2TwoSewing
  f2R_eq := p.f2R_eq
  f2Zero_surj := p.f2Zero_surj
  f2One_surj := p.f2One_surj
  forkSlot := p.forkSlot
  fork_slot_lower := p.fork_slot_lower
  exterior_axis := p.exterior_axis
  exterior_cuff := p.exterior_cuff
  exterior_zero := p.exterior_zero
  exterior_one := p.exterior_one
  exterior_two := p.exterior_two
  diagram := p.diagram

/-- **Reduced, faithful C6–C11 construction inputs on the local C3 theory**
(see `blueprint/spikes/S4-detection-inputs.md`).

Composes only the genuine, satisfiable, zero-unconsumed-obligation reductions available
below `Detection.lean`:
* C6: `KnotBarEulerCover` discharges `eulerChar4 X = 2` via Mayer–Vietoris;
* C7: `Characters.exists_two_prime_rigid_matchedPin_complex_rat` (`ComplexPinData.lean`)
  unconditionally supplies `(p₁, p₂)` and a rigid complex `MatchedPinData ℂ`, discharging
  `MatchedPinData`, `AffineRigid`, and `pin_bar` and leaving only `PlacedBarNarrowMarking` and
  `BasedPageLoops` (`ReducedDetectionPin`);
* C8: `RationalFillingComparison.ofBallComparison` discharges `fillings` and `filling_eq`;
* C9/C10: `CleavedPolygonPackage` discharges `afDomain`, `thm_10_6_N`, `word`, `skel`, and
  `v0_lowest`, projects `c9`/`c9Comparison` directly without duplication, and
  `PolygonTraceLocalization.ofMatchedArcs` discharges 9 of 15 trace-localization fields;
* C11: `PageTestModel.ofSupportInputs` discharges `pageTests` from `SupportInputs`. -/
structure ReducedDetectionInputs (G : DerivedGluingTheory ℂ)
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (hp₁_p : p₁.Prime) (hp₂_p : p₂.Prime) (hne : p₁ ≠ p₂)
    (h5₁ : 5 ≤ p₁) (h5₂ : 5 ≤ p₂)
    (pin₀ : MatchedPinData ℂ (KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (haff : pin₀.AffineRigid) where
  /-- Reduced C6 manifold and Mayer–Vietoris Euler-cover data on the chosen primes `(p₁, p₂)`. -/
  c6 : ReducedDetectionManifold p₁ p₂
  /-- Reduced C7 geometric narrow markings and page basepoints/tails for the transported pin. -/
  c7 : ReducedDetectionPin (c6.toDetectionManifold hp₁_p hp₂_p hne h5₁ h5₂) pin₀
  /-- Reduced C8 rational ball comparison and vacuum sewing data. -/
  c8 : ReducedDetectionVacuum G (c6.toDetectionManifold hp₁_p hp₂_p hne h5₁ h5₂)
    (c7.toDetectionPin haff)
  /-- Bundled C9/C10 cleaved polygon Koszul package. -/
  c10Cleaved : CleavedPolygonPackage c8.sewing
  /-- Sector splitting of `c10Cleaved.Rf` into `±1` volume eigensectors. -/
  c10Sectors : DGCat.SectorSplitting c10Cleaved.Rf c10Cleaved.Nf c10Cleaved.Kf
  /-- Closed `(0, 0)`-cycle representing the seam volume operator. -/
  c10Volume : ∀ a, (c10Cleaved.Rf.Hom a a).V
  c10Volume_closed : ∀ a, (c10Cleaved.Rf.Hom a a).d (c10Volume a) = 0
  c10Volume_degree : ∀ a, c10Volume a ∈ (c10Cleaved.Rf.Hom a a).deg 0 0
  c10Volume_proj : ∀ χ a, let D := c10Sectors.alg χ
    let b := (c10Sectors.proj χ).obj a
    ∃ w, (D.Hom b b).d w = ((c10Sectors.proj χ).map a a).f (c10Volume a) -
      (if χ then (1 : ℂ) else -1) • D.id b
  /-- Geometric seam-volume modules on the cleaved polygon sector data. -/
  c10Markings : SeamVolume.GeometricModules
    (c10Cleaved.toPolygonSectorData c10Sectors c10Volume c10Volume_closed
      c10Volume_degree c10Volume_proj)
  /-- Reduced C10 matched-arc trace localization inputs. -/
  c10Trace : ReducedTraceLocalization c10Markings.polygon
  /-- Reduced C11 page-estimate inputs via `SupportInputs`. -/
  c11Estimates : ReducedPageEstimateData c10Markings.polygon

/-- Assemble `DetectionInputs G` from `ReducedDetectionInputs G`, with every field consumed. -/
noncomputable def ReducedDetectionInputs.toDetectionInputs {G : DerivedGluingTheory ℂ}
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    {hp₁_p : p₁.Prime} {hp₂_p : p₂.Prime} {hne : p₁ ≠ p₂}
    {h5₁ : 5 ≤ p₁} {h5₂ : 5 ≤ p₂}
    {pin₀ : MatchedPinData ℂ (KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂)}
    {haff : pin₀.AffineRigid}
    (inputs : ReducedDetectionInputs G hp₁_p hp₂_p hne h5₁ h5₂ pin₀ haff) :
    DetectionInputs G where
  c6 := inputs.c6.toDetectionManifold hp₁_p hp₂_p hne h5₁ h5₂
  c7 := inputs.c7.toDetectionPin haff
  c8 := inputs.c8.toDetectionVacuum
  c9 := inputs.c10Cleaved.annular
  c9Comparison := inputs.c10Cleaved.annularTie
  c10Sector := inputs.c10Cleaved.toPolygonSectorData inputs.c10Sectors inputs.c10Volume
    inputs.c10Volume_closed inputs.c10Volume_degree inputs.c10Volume_proj
  c10Annular := rfl
  c10Comparison := rfl
  c10Markings := inputs.c10Markings
  c10Trace := inputs.c10Trace.toPolygonTraceLocalization
  c11Estimates := inputs.c11Estimates.toPageEstimateData

/-- **Construct nodes C3, C6–C11** (F Sections 1–2; X Sections 2–13):
one local theory over `ℂ` has the named, compatible detection inputs.

The conditional assembly and the existence of distinct odd primes `5 ≤ p₁ < p₂` with an
affine-rigid complex matched pin `pin₀` on `satelliteBarGroups p₁ p₂` are proved above; the
remaining admission is joint existence of `ReducedDetectionInputs` on the theory obtained from C3
and the unconditionally chosen primes and complex pin. Local C3 data alone do not construct the
chosen evaluation or the nonvanishing comparisons (review `blueprint/astra-skeleton-review.md`,
item 4). This scaffolding does not establish their geometric existence or certify a numerical good
prime. The field is `ℂ` because C7 needs eigenvalue ratios multiplicatively independent modulo
algebraic constants (Proposition 3.4(2), X 1464–1468). -/
theorem exists_detectionSetup :
    ∃ G : DerivedGluingTheory ℂ, Nonempty (DetectionSetup G) := by
  obtain ⟨G⟩ := exists_derivedGluingTheory ℂ
  obtain ⟨p₁, p₂, hp₁, hp₂, pin₀, hp₁_p, hp₂_p, _, hp₁5, hp12, -, haff, -, -⟩ :=
    Characters.exists_two_prime_rigid_matchedPin_complex_rat 5 1 one_ne_zero
  obtain ⟨inputs⟩ : Nonempty (ReducedDetectionInputs G hp₁_p hp₂_p
    (Nat.ne_of_lt hp12) hp₁5 (le_trans hp₁5 (le_of_lt hp12)) pin₀ haff) := by sorry
  exact ⟨G, exists_detectionSetup_of_inputs G inputs.toDetectionInputs⟩

namespace DetectionSetup

variable {G : DerivedGluingTheory k} (D : DetectionSetup G)

/-- The integral lift of each marked insertion is supported in its closed polygon
cap (X l.8164–8169). -/
noncomputable abbrev lifts := CapLift.ofPolygonPairs D.sewing.eval

/-- The class `c_j ∈ H V(X)` of `j` parallel torus pairs on polygon `0` (X l.8158-8160). -/
noncomputable abbrev torusClass (j : ℕ) : D.sewing.eval.V.H :=
  D.sewing.eval.torusClass (D.sphere.cap 0) j

/-- The left map `H V(X) → H W^fin` of X l.8161-8165. -/
noncomputable def toFin :
    D.sewing.eval.V.H →ₗ[k] D.polygon.Wfin.H :=
  D.polygon.fin.mapH ∘ₗ D.sewing.toClv

/-- **Node G.1, equality of images** (X l.8160-8173): "under the two maps
`H^{0,0} V(X_i) → H^{0,0} W^fin ← (A_f)_{00}`, `c_j` and `t^j` have the same image." -/
theorem toFin_torusClass (j : ℕ) :
    D.toFin (D.torusClass j) = D.polygon.scalFin (D.polygon.t 0 ^ j) := by
  simp only [toFin, LinearMap.comp_apply, torusClass, D.sewing.toClv_torusClass j]
  exact D.polygon.fin_torus j

/-- Follow the supported integral lift through the two actual cap module maps.
The image is the power of the ordinary polygon trace paired with the marked page
vacuum (X l.8160–8173). -/
theorem localized_pair (j : ℕ) :
    (D.polygon.vacuumToFinal.pushBarTensor D.finalComparison.right D.finalComparison.left).mapH
      (D.sewing.toClv (D.sewing.eval.caps.pair _ (D.lifts j).transverse (D.lifts j).lift)) =
      D.polygon.scalFin (D.polygon.t 0 ^ j) := by
  simpa only [toFin, torusClass, LinearMap.comp_apply, ← D.finalComparison.fin_eq,
    (D.lifts j).pair_eq] using D.toFin_torusClass j

/-- **Theorem 1.2 (Torus detection)** (node G.2; X l.269-272, proof l.8156-8180): "The images
in `H^{0,0} V(X_i)` of the surfaces in Theorem 1.1(1), including the empty filling, are
linearly independent." -/
theorem torus_detection [IsAlgClosed k] : LinearIndependent k D.torusClass :=
  linearIndependent_of_detection D.toFin D.polygon.scalFin D.page.scalFin_injective
    D.torusClass (fun j : ℕ => D.polygon.t 0 ^ j) D.polygon.t_pow_linearIndependent
    D.toFin_torusClass

/-- **Theorem 1.1(1)** (node G.3a; X l.75-80, proof l.273-280): the parallel torus pairs are
linearly independent in the skein lasagna module. -/
theorem torusPairs_linearIndependent [IsAlgClosed k] :
    LinearIndependent k
      (G.lasagna.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0)) :=
  D.sewing.eval.torusPairs_linearIndependent (D.sphere.cap 0)
    D.torus_detection

open scoped TensorProduct in
/-- The ordinary rational parallel pairs detect the same family before extension to the
pin field. Their ball-label tuples are empty (X l.269–280, 8156–8173). -/
theorem rational_torusPairs_of_linearIndependent
    (h : LinearIndependent k (G.lasagna.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0))) :
    LinearIndependent ℚ
      (D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0)) := by
  let : Module ℚ (G.lasagna.S D.sphere.X D.sphere.o) := Module.compHom _ (algebraMap ℚ k)
  let : IsScalarTower ℚ k (G.lasagna.S D.sphere.X D.sphere.o) :=
    ⟨fun r a x => by rw [Algebra.smul_def r a]; exact mul_smul _ _ _⟩
  let f := (D.ordinary.fillings.restrictScalars ℚ).comp
    (TensorProduct.mk ℚ k (D.ordinary.rational.S D.sphere.X D.sphere.o) 1)
  apply LinearIndependent.of_comp f
  have hj (j : ℕ) :
      f (D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) j) =
        G.lasagna.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) j := by
    refine (D.ordinary.filling_eq (D.sphere.polygonPairs D.ordinary.rational j)).trans ?_
    apply congrArg G.lasagna.cls
    congr 1
    funext i
    exact Fin.elim0 i
  simpa only [Function.comp_def, hj] using h.restrict_scalars' ℚ

/-- Apply ordinary rational descent to the independence obtained from the two detection
maps (X l.269–280). -/
theorem rational_torusPairs_linearIndependent [IsAlgClosed k] :
    LinearIndependent ℚ
      (D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0)) :=
  D.rational_torusPairs_of_linearIndependent D.torusPairs_linearIndependent

/-- **Theorem 1.1(2), "not diffeomorphic"** (node G.3b, ordinary route; blueprint 1.5): the
knot-bar sphere is not diffeomorphic to `S⁴`. -/
theorem isEmpty_diffeo [IsAlgClosed k] : IsEmpty (D.sphere.X.Diffeo standardS4) :=
  D.ordinary.rational.isEmpty_diffeo_of_linearIndependent D.sphere.X D.sphere.o
    (fun i : Fin 2 => D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) i)
    (D.rational_torusPairs_linearIndependent.comp (fun i : Fin 2 => (i : ℕ)) Fin.val_injective)

end DetectionSetup

end ExoticS4
