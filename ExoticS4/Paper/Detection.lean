/-
Paper X, Theorem 1.2 (torus detection) and Theorem 1.1: assembly.
-/
module

public import ExoticS4.Paper.DetectionPageSewing
public import ExoticS4.Paper.DetectionCapLift
public import ExoticS4.Paper.DetectionRationalFillings
public import ExoticS4.Paper.GeometricDetectionModules
public import ExoticS4.Paper.Manifold.PolygonCapSphereAssembly
public import ExoticS4.Paper.Manifold.FourBarSphereAssembly
public import ExoticS4.Paper.Manifold.ProductBarDiskTransport
public import ExoticS4.Paper.Manifold.ProductBarThetaCombinatorics
public import ExoticS4.Paper.Manifold.ProductBarThetaPants
public import ExoticS4.Paper.Manifold.SatelliteBarGenerators
public import ExoticS4.Paper.Manifold.KnotBarPantsRealization
public import ExoticS4.Paper.Handles.CleavedSectorVolume
public import ExoticS4.Paper.Heart.PageInputs
public import ExoticS4.Paper.Characters.ComplexPinData
public import ExoticS4.Paper.Characters.KnotBarPantsIndependence
public import ExoticS4.Lib.Gluing.BaseChange
public import ExoticS4.Lib.Lasagna.BaseChange

/-!
# Torus detection (paper X, Theorems 1.1 and 1.2)

`DetectionSetup G` bundles the constructions of the paper for one pair of primes: the knot-bar
sphere, the pin, the vacuum sewing, the polygon module and the page estimate.
`DetectionInputs G` names the dependent C6–C11 construction inputs on the local C3 theory.
`DetectionInputs.toSetup` and `exists_detectionSetup_of_inputs` assemble them without
admissions. `exists_detectionSetup` obtains C3 and then admits (by `sorry`) only the
existence of these named inputs; constructing that joint witness remains open.

The independent ordinary/first-jet trace comparison is stated in `DetectionComparison.lean`.
The detection theorem uses the explicit matched scalar ring and the cap-insertion
normalization, so that comparison is not an input to this assembly.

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

section FourBarDetection

open KnotBar KnotBar.PolygonCap KnotBar.FourBarAttachment

/-- **C6 `DetectionManifold` assembly**: assemble a complete `DetectionManifold` for distinct
primes `p₁, p₂ ≥ 5` from the closed four-bar + four-cap smooth manifold data
(X l.815–963, 1103–1116). -/
noncomputable def DetectionManifold.ofFourBarClosed {p₁ p₂ : ℕ}
    {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
    {p : CableBar.Section × CableBar.Band}
    {M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (h5₁ : 5 ≤ p₁) (h5₂ : 5 ≤ p₂)
    (S : FourBarClosedSphere p₁ p₂ M) :
    DetectionManifold where
  p₁ := p₁
  p₂ := p₂
  prime₁ := hp₁
  prime₂ := hp₂
  distinct := hne
  five_le₁ := h5₁
  five_le₂ := h5₂
  sphere := KnotBarSphere.ofFourBarClosed S
  groups := SphereGroupMarking.ofFourBarClosed S

end FourBarDetection

/-- C7: the pin and its based page loops on the very bars of C6
(X 1330–1468, 1998–2004). -/
structure DetectionPin (m : DetectionManifold) where
  /-- The pin on the placed knot bars (C7, X 1330–1468). -/
  pin : MatchedPin k m.sphere.bars
  pin_bar : ∀ i, (pin.marking i).bar = (m.sphere.placedBar i).marked
  /-- Based representatives of the page loops (X 1998–2004). -/
  loops : BasedPageLoops pin

/-- The topological and word data of a placed narrow Heegaard marking, before
proving generation and eigenvalue-ratio independence (X l.1456–1522). -/
structure PlacedBarPantsMarking (m : DetectionManifold) (i : Fin 3) where
  /-- The genus of the Heegaard surface. -/
  genus : ℕ
  two_le_genus : 2 ≤ genus
  /-- The images of `x₀ = 1, x₁, …, x_g` in `π₁ H`. -/
  word : Fin (genus + 1) → m.sphere.bars.H i
  word_zero : word 0 = 1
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

/-- Eigenvalue ratios on each actual pants face are multiplicatively independent
modulo algebraic constants (Proposition 3.4(2), X l.1464–1468, 1595–1618). -/
def PlacedBarPantsMarking.Independent {m : DetectionManifold} {i : Fin 3}
    (M : PlacedBarPantsMarking m i)
    (ρ : m.sphere.bars.H i →* Matrix.SpecialLinearGroup (Fin 2) k) : Prop :=
  ∀ (P : Fin (2 * M.genus - 2)) (r : Fin 3 → AlgebraicClosure k),
    (∀ t, r t ≠ 0 ∧ r t + (r t)⁻¹ = algebraMap k (AlgebraicClosure k)
      ((ρ (M.word (M.edge (M.pants P t)).1 *
        (M.word (M.edge (M.pants P t)).2)⁻¹)).val.trace ^ 2 - 2)) →
    ∀ e : Fin 3 → ℤ, e ≠ 0 → ¬ IsAlgebraic ℚ (∏ t, r t ^ e t)

/-- Narrow Heegaard marking on the placed bar; the two extra assertions are
exactly those consumed by `NarrowMarking` (X l.1456–1468, 1505–1522). -/
structure PlacedBarNarrowMarking (m : DetectionManifold) (i : Fin 3)
    (ρ : m.sphere.bars.H i →* Matrix.SpecialLinearGroup (Fin 2) k)
    extends PlacedBarPantsMarking m i where
  generates : Subgroup.closure (Set.range word) = ⊤
  independent : toPlacedBarPantsMarking.Independent ρ

/-- Purely topological and combinatorial data of a zoned Heegaard splitting and embedded pants
decomposition on knot bar `i : Fin 2`, realizing the canonical word assignment `word` constructed
from the complex satellite pin (X l.1481–1522). Generation, narrowness, and eigenvalue-ratio
independence are discharged automatically from `triangulation` and the pin. -/
structure PlacedKnotBarGeometricMarking (m : DetectionManifold) (i : Fin 2)
    (word : ∀ T : KnotBar.Satellite.ZonedTriangulation,
      Fin (T.genus + 1) → (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂
        m.groups.odd₁ m.groups.odd₂).H i.castSucc) where
  /-- Combinatorial zoned sphere triangulation of genus `g ≥ 2` (X l.1489–1522). -/
  triangulation : KnotBar.Satellite.ZonedTriangulation
  /-- Relative Heegaard splitting of the placed knot bar of genus `triangulation.genus`. -/
  splitting : KnotBar.BarHeegaardSplitting (m.sphere.placedBar i.castSucc).marked.space
    triangulation.genus
  /-- Embedded cuffs and complementary pants on that splitting surface. -/
  embeddedPants : KnotBar.BarPantsDecomposition splitting.surface triangulation.pants
  /-- The based oriented cuffs realize the prescribed zoned vertex-difference words. -/
  cuffClass_eq : ∀ e : Fin (3 * triangulation.genus - 3),
    (m.sphere.placedBar i.castSucc).marked.groupEquiv (embeddedPants.cuffClass e) =
      m.groups.bars.group i.castSucc
        (word triangulation (triangulation.edge e).1 *
          (word triangulation (triangulation.edge e).2)⁻¹)

/-- Construct the knot-bar marking from just the geometric realization of the
explicit three-zone pants words. Genus, reference word, triangle incidence,
two-face incidence, narrowness and reserved generator values are constructed
(X l.1489–1522). This does not assert existence of the realization. -/
noncomputable def KnotBar.KnotBarPantsRealization.toPlacedBarPantsMarking
    {m : DetectionManifold} {i : Fin 2}
    (R : KnotBar.KnotBarPantsRealization m.groups.bars (m.sphere.placedBar i.castSucc).marked) :
    PlacedBarPantsMarking m i.castSucc where
  genus := KnotBar.Pants.genus
  two_le_genus := by decide
  word := m.groups.bars.knotPantsWord R.words
  word_zero := m.groups.bars.knotPantsWord_zero R.words
  edge := KnotBar.Pants.edge
  pants := KnotBar.Pants.pants
  triangle := KnotBar.Pants.triangle
  two_faces := KnotBar.Pants.two_faces
  splitting := R.splitting
  embeddedPants := R.embeddedPants
  cuffClass_eq := R.cuffClass_eq
  narrow := m.groups.bars.knotPantsWord_narrow R.words

/-- A geometric realization of the explicit genus-27 knot-bar triangulation carrying the canonical
independent words `Characters.independentKnotPantsWords` produces a `PlacedKnotBarGeometricMarking`,
discharging generation, narrowness, and eigenvalue-ratio independence on all 52 pants faces
(X l.1489–1618). -/
noncomputable def KnotBar.KnotBarPantsRealization.toPlacedKnotBarGeometricMarking
    {m : DetectionManifold} {i : Fin 2}
    {pin₀ : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)}
    {hmer : Characters.SatellitePinMeridianTranscendental pin₀}
    (R : KnotBar.KnotBarPantsRealization m.groups.bars (m.sphere.placedBar i.castSucc).marked)
    (hwords : R.words = Characters.independentKnotPantsWords m.groups.bars pin₀ hmer i) :
    PlacedKnotBarGeometricMarking m i (Characters.knotBarMarkingWord pin₀ hmer i) where
  triangulation := KnotBar.Pants.zonedTriangulation
  splitting := R.splitting
  embeddedPants := R.embeddedPants
  cuffClass_eq e := by
    have h1 := R.cuffClass_eq e
    rw [hwords, Characters.independentKnotPantsWords_eq_markingWord,
      Characters.independentKnotPantsWords_eq_markingWord, ← map_inv, ← map_mul] at h1
    exact h1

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
  page := inputs.c10Markings.page inputs.c11Estimates
  finalComparison := inputs.c10Markings.finalComparison inputs.c11Estimates


/-- **Conditional assembly of C6–C11 on the local C3 theory**
(X 6498–6523, 7962–8038, 8096–8127, 8156–8180).
No existence of the named geometric inputs is asserted. -/
theorem exists_detectionSetup_of_inputs (G : DerivedGluingTheory ℂ)
    (inputs : DetectionInputs G) : Nonempty (DetectionSetup G) :=
  ⟨inputs.toSetup⟩

open scoped Manifold ContDiff in
/-- Reduced C6 manifold inputs on fixed odd knot primes `(p₁, p₂)`: supplies only the smooth
four-manifold exterior `W` of rational Euler characteristic `2`, a single-basepoint rank-four
free basis of `π₁(W, base)`, four disjoint smooth polygon cap collars reading their meridians
onto that free basis (`PolygonCapClosureData`), an orientation and separating cut `cutY` on the
resulting closed four-manifold `caps.closedManifold`, and the three placed handle bars marked by
`satelliteBarGroups p₁ p₂`, with bar `45` in its native rounded product model (X 692–715, 815–963).

`X`, `cap`, `cap_disjoint`, `bars`, `companion₁`, `companion₂`, `exterior_free`, `simplyConnected`
(Proposition 2.3), `euler` (`eulerChar4 = 2`), and all twelve fields of `SphereGroupMarking` are
discharged automatically via `KnotBarSphere.ofPolygonCapClosure` and
`SphereGroupMarking.ofPolygonCapClosure`. -/
structure ReducedDetectionManifold (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) where
  /-- The open four-manifold exterior `W` prior to attaching the four polygon caps. -/
  W : Type
  /-- Topology on the exterior `W`. -/
  [topW : TopologicalSpace W]
  /-- Hausdorffness of the exterior `W`. -/
  [t2W : T2Space W]
  /-- Path connectedness of the exterior `W`. -/
  [pcW : PathConnectedSpace W]
  /-- Smooth chart atlas on the exterior `W`. -/
  [chartedW : ChartedSpace E4 W]
  /-- Smooth manifold structure on the exterior `W`. -/
  [smoothW : IsManifold (𝓡 4) ∞ W]
  /-- Basepoint in the exterior `W`. -/
  base : W
  /-- Rank-four free basis of `π₁(W, base)` (Theorem 2.2 at one basepoint, X 816–856). -/
  freeBasis : FreeGroupBasis (Fin 4) (OAI.AlgebraicTopology.VanKampen.Loops W base)
  /-- Rational singular Euler characteristic `χ(W) = 2` (X 705–715). -/
  hasEuler : OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ W 2
  /-- Four smooth disjoint polygon cap collars and meridian readings onto `freeBasis`. -/
  caps : KnotBar.PolygonCap.PolygonCapClosureData W base (fun i ↦ freeBasis i)
  /-- Orientation of the closed four-manifold `caps.closedManifold`. -/
  o : caps.closedManifold.Orientation
  /-- Smooth separating cut along `Y = ∂O`. -/
  cutY : Cut caps.closedManifold
  /-- All four polygon caps lie strictly on the positive side of `cutY`. -/
  capPos : ∀ j p, 0 < cutY.f ((caps.cap j).ι p)
  /-- The three placed handle bars marked by `satelliteBarGroups p₁ p₂`. -/
  placedBar : ∀ i,
    PlacedHandleBar cutY (KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂) i
  /-- Bar `45` uses the native rounded product factor, as in `ofFourBarClosed`
  (X l.624–632, 1619–1620). This fixes the model on which the complete splitting is proved. -/
  productSpace : (placedBar 2).marked.space = KnotBar.ProductBar.roundedCollaredGenusTwoEnd

/-- Assemble `DetectionManifold` from `ReducedDetectionManifold` and the prime witnesses
constructed by `Characters.exists_two_prime_rigid_matchedPin_complex_rat`,
discharging `X`, `cap`, `cap_disjoint`, `bars`, `companion₁`, `companion₂`,
`exterior_free`, `simplyConnected`, `euler`, and all of `SphereGroupMarking`. -/
noncomputable def ReducedDetectionManifold.toDetectionManifold {p₁ p₂ : ℕ}
    {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (m : ReducedDetectionManifold p₁ p₂ hp₁ hp₂) (hp₁_p : p₁.Prime) (hp₂_p : p₂.Prime)
    (hne : p₁ ≠ p₂) (h5₁ : 5 ≤ p₁) (h5₂ : 5 ≤ p₂) :
    DetectionManifold :=
  letI := m.topW
  letI := m.t2W
  letI := m.pcW
  letI := m.chartedW
  letI := m.smoothW
  { p₁ := p₁
    p₂ := p₂
    prime₁ := hp₁_p
    prime₂ := hp₂_p
    distinct := hne
    five_le₁ := h5₁
    five_le₂ := h5₂
    sphere := KnotBarSphere.ofPolygonCapClosure hp₁ hp₂ m.freeBasis m.hasEuler m.caps m.o m.cutY
      m.capPos m.placedBar
    groups := SphereGroupMarking.ofPolygonCapClosure hp₁ hp₂ m.freeBasis m.hasEuler m.caps m.o
      m.cutY m.capPos m.placedBar }

/-- The reduced C6 product bar has the proved boundary-parallel genus-two splitting,
with complete disk systems on both sides (X l.1619–1620). -/
noncomputable def ReducedDetectionManifold.productSplitting {p₁ p₂ : ℕ}
    {hp₁ : Odd p₁} {hp₂ : Odd p₂} (m : ReducedDetectionManifold p₁ p₂ hp₁ hp₂)
    (hp₁_p : p₁.Prime) (hp₂_p : p₂.Prime) (hne : p₁ ≠ p₂)
    (h5₁ : 5 ≤ p₁) (h5₂ : 5 ≤ p₂) :
    KnotBar.BarHeegaardSplitting
      ((m.toDetectionManifold hp₁_p hp₂_p hne h5₁ h5₂).sphere.placedBar 2).marked.space 2 :=
  (m.placedBar 2).marked.space.productThetaSplitting m.productSpace

/-- Reduced C7 pin inputs: given the affine-rigid complex pin `pin₀` constructed by
`Characters.exists_two_prime_rigid_matchedPin_complex_indep` on `satelliteBarGroups` (whose four
ordinary polygon traces are algebraically independent over `ℚ` and whose four shared meridian
squared traces are transcendental over `ℚ`), only the topological knot-bar zoned splittings /
embedded pants and the normalized planar charts on the two components of the product-bar
theta cut remain (Proposition 3.4, X l.1456–1629). Words, generation, narrowness and
eigenvalue-ratio independence are constructed for all three bars. The smooth cuff placements,
annuli and two complementary components are constructed for bar `45`. -/
structure ReducedDetectionPin (m : DetectionManifold)
    (pin₀ : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hmer : Characters.SatellitePinMeridianTranscendental pin₀)
    (productModel : (m.sphere.placedBar 2).marked.space =
      KnotBar.ProductBar.roundedCollaredGenusTwoEnd) where
  /-- Zoned Heegaard splittings and embedded pants decompositions on the two knot bars realizing
  the canonical independent marking words (X l.1445–1522). -/
  knotMarking : ∀ i : Fin 2, PlacedKnotBarGeometricMarking m i
    (Characters.knotBarMarkingWord pin₀ hmer i)
  /-- Planar parametrizations of the two constructed components, with the prescribed
  leg circles on their assigned sides of the fixed annuli (X l.1619–1624). -/
  productPants : KnotBar.ProductBar.ThetaBand.HasThetaPantsCharts

/-- A reduced C7 constructor for the explicit genus-27 knot-bar pants model. The knot arguments
are only the remaining geometric realizations carrying `Characters.independentKnotPantsWords`;
generation, narrowness, and eigenvalue-ratio independence on all 52 faces are discharged
automatically (X l.1445–1618). The general input still allows arbitrary stabilized genus. -/
noncomputable def ReducedDetectionPin.ofKnotPantsRealizations {m : DetectionManifold}
    {pin₀ : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)}
    {hmer : Characters.SatellitePinMeridianTranscendental pin₀}
    {hmodel : (m.sphere.placedBar 2).marked.space =
      KnotBar.ProductBar.roundedCollaredGenusTwoEnd}
    (R : ∀ i : Fin 2,
      KnotBar.KnotBarPantsRealization m.groups.bars (m.sphere.placedBar i.castSucc).marked)
    (hwords : ∀ i : Fin 2,
      (R i).words = Characters.independentKnotPantsWords m.groups.bars pin₀ hmer i) :=
  @ReducedDetectionPin.mk m pin₀ hmer hmodel
    (fun i => (R i).toPlacedKnotBarGeometricMarking (hwords i))

/-- Construct all knot-bar marking fields (`word`, `word_zero`, `generates`, `narrow`, and
`independent`) on knot bar `i : Fin 2` from its zoned triangulation, splitting, and embedded pants
(Proposition 3.4(2), X l.1481–1618). -/
noncomputable def ReducedDetectionPin.knotBarMarking {m : DetectionManifold}
    {pin₀ : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)}
    {hmer : Characters.SatellitePinMeridianTranscendental pin₀}
    {hmodel : (m.sphere.placedBar 2).marked.space =
      KnotBar.ProductBar.roundedCollaredGenusTwoEnd}
    (p : ReducedDetectionPin m pin₀ hmer hmodel) (i : Fin 2) :
    PlacedBarNarrowMarking (k := ℂ) m i.castSucc
      ((pin₀.transport m.groups.bars.symm).ρ i.castSucc) where
  genus := (p.knotMarking i).triangulation.genus
  two_le_genus := (p.knotMarking i).triangulation.two_le_genus
  word v := m.groups.bars.group i.castSucc
    (Characters.knotBarMarkingWord pin₀ hmer i (p.knotMarking i).triangulation v)
  word_zero := by rw [Characters.knotBarMarkingWord_zero, map_one]
  generates := by
    let T := (p.knotMarking i).triangulation
    change Subgroup.closure (Set.range
      ((m.groups.bars.group i.castSucc).toMonoidHom ∘
        Characters.knotBarMarkingWord pin₀ hmer i T)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, Characters.knotBarMarkingWord_generates,
      Subgroup.map_top_of_surjective _ (m.groups.bars.group i.castSucc).surjective]
  edge := (p.knotMarking i).triangulation.edge
  pants := (p.knotMarking i).triangulation.pants
  triangle := (p.knotMarking i).triangulation.triangle
  two_faces := (p.knotMarking i).triangulation.two_faces
  splitting := (p.knotMarking i).splitting
  embeddedPants := (p.knotMarking i).embeddedPants
  cuffClass_eq e := by
    rw [(p.knotMarking i).cuffClass_eq e, map_mul, map_inv]
  narrow e := by
    obtain ⟨j, x, hx⟩ := Characters.knotBarMarkingWord_narrow pin₀ hmer i
      (p.knotMarking i).triangulation e
    refine ⟨j, 1, m.groups.bars.piece i.castSucc j x, ?_⟩
    rw [one_mul, inv_one, mul_one, ← m.groups.bars.incl_eq, hx, map_mul, map_inv]
  independent P r hr := by
    have hr' : ∀ t, r t ≠ 0 ∧ r t + (r t)⁻¹ = algebraMap ℂ (AlgebraicClosure ℂ)
        ((pin₀.ρ i.castSucc
          (Characters.knotBarMarkingWord pin₀ hmer i (p.knotMarking i).triangulation
            ((p.knotMarking i).triangulation.edge
              ((p.knotMarking i).triangulation.pants P t)).1 *
            (Characters.knotBarMarkingWord pin₀ hmer i (p.knotMarking i).triangulation
              ((p.knotMarking i).triangulation.edge
                ((p.knotMarking i).triangulation.pants P t)).2)⁻¹)).val.trace ^ 2 - 2) := by
      intro t
      have ht := hr t
      have hρ_eq :
          (pin₀.transport m.groups.bars.symm).ρ i.castSucc
            (m.groups.bars.group i.castSucc
              (Characters.knotBarMarkingWord pin₀ hmer i (p.knotMarking i).triangulation
                ((p.knotMarking i).triangulation.edge
                  ((p.knotMarking i).triangulation.pants P t)).1) *
              (m.groups.bars.group i.castSucc
                (Characters.knotBarMarkingWord pin₀ hmer i (p.knotMarking i).triangulation
                  ((p.knotMarking i).triangulation.edge
                    ((p.knotMarking i).triangulation.pants P t)).2))⁻¹) =
          pin₀.ρ i.castSucc
            (Characters.knotBarMarkingWord pin₀ hmer i (p.knotMarking i).triangulation
              ((p.knotMarking i).triangulation.edge
                ((p.knotMarking i).triangulation.pants P t)).1 *
              (Characters.knotBarMarkingWord pin₀ hmer i (p.knotMarking i).triangulation
                ((p.knotMarking i).triangulation.edge
                  ((p.knotMarking i).triangulation.pants P t)).2)⁻¹) := by
        rw [← map_inv, ← map_mul]
        change pin₀.ρ i.castSucc ((m.groups.bars.group i.castSucc).symm
          (m.groups.bars.group i.castSucc _)) = _
        rw [MulEquiv.symm_apply_apply]
      simpa only [hρ_eq] using ht
    exact Characters.knotBarMarkingWord_independent pin₀ hmer i (p.knotMarking i).triangulation P
      r hr'

/-- Construct all product-bar combinatorial marking fields and eigenvalue-ratio independence on
the specified splitting from algebraic independence of the four ordinary polygon traces.
The fixed annuli and the two complementary components supply all geometric data except the
normalized parametrizations (X l.1619–1629). -/
noncomputable def ReducedDetectionPin.productMarking {m : DetectionManifold}
    {pin₀ : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)}
    {hmer : Characters.SatellitePinMeridianTranscendental pin₀}
    {hmodel : (m.sphere.placedBar 2).marked.space =
      KnotBar.ProductBar.roundedCollaredGenusTwoEnd}
    (p : ReducedDetectionPin m pin₀ hmer hmodel)
    (hgen : AlgebraicIndependent ℚ ![pin₀.x, pin₀.y, pin₀.X, pin₀.Y]) :
    PlacedBarNarrowMarking (k := ℂ) m 2 ((pin₀.transport m.groups.bars.symm).ρ 2) where
  genus := 2
  two_le_genus := le_refl 2
  word := m.groups.bars.thetaWord
  word_zero := m.groups.bars.thetaWord_zero
  generates := m.groups.bars.thetaWord_generates
  edge := KnotBar.ProductBar.Theta.edge
  pants := KnotBar.ProductBar.Theta.pants
  triangle := KnotBar.ProductBar.Theta.triangle
  two_faces := KnotBar.ProductBar.Theta.two_faces
  splitting := (m.sphere.placedBar 2).marked.space.productThetaSplitting hmodel
  embeddedPants := ((m.sphere.placedBar 2).marked.space.productThetaComplement hmodel
    p.productPants).complete
    ((m.sphere.placedBar 2).marked.space.productThetaPlacement hmodel)
  cuffClass_eq := fun r ↦ (congrArg (m.sphere.placedBar 2).marked.groupEquiv
    ((m.sphere.placedBar 2).marked.space.productThetaPlacement_cuffClass hmodel r)).trans
      ((m.sphere.placedBar 2).marked.thetaCuffClass_eq m.groups.bars r)
  narrow := m.groups.bars.thetaWord_narrow
  independent := fun _ ↦ Characters.productBar_theta_eigenvalueRatios_independent
    m.groups.bars (pin₀.transport m.groups.bars.symm) hgen

/-- Assemble `DetectionPin (k := ℂ) m` from `ReducedDetectionPin`, `pin₀.AffineRigid`, and
algebraic independence of the four ordinary polygon traces, discharging `MatchedPinData`,
`AffineRigid`, `pin_bar`, knot-bar and product-bar words, generation, narrowness, eigenvalue-ratio
independence, and page-loop basing via `BasedPageLoops.ofMatchedPin`
(X l.1481–1629, 1998–2004). -/
noncomputable def ReducedDetectionPin.toDetectionPin {m : DetectionManifold}
    {pin₀ : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)}
    {hmer : Characters.SatellitePinMeridianTranscendental pin₀}
    {hmodel : (m.sphere.placedBar 2).marked.space =
      KnotBar.ProductBar.roundedCollaredGenusTwoEnd}
    (p : ReducedDetectionPin m pin₀ hmer hmodel) (hrigid : pin₀.AffineRigid)
    (hgen : AlgebraicIndependent ℚ ![pin₀.x, pin₀.y, pin₀.X, pin₀.Y]) :
    DetectionPin (k := ℂ) m where
  pin :=
    { toMatchedPinData := pin₀.transport m.groups.bars.symm
      affineRigid := hrigid.transport m.groups.bars.symm
      marking := Fin.lastCases (p.productMarking hgen).toNarrowMarking
        (fun i ↦ (p.knotBarMarking i).toNarrowMarking) }
  pin_bar := Fin.lastCases rfl (fun _ ↦ by
    simp only [Fin.lastCases_castSucc, PlacedBarNarrowMarking.toNarrowMarking])
  loops := BasedPageLoops.ofMatchedPin _

/-- Reduced C8 vacuum inputs on the scalar extension `G₀.baseChange ℂ` of a rational
`DerivedGluingTheory ℚ`: `ordinary : RationalFillingComparison` is constructed by
`RationalFillingComparison.ofBaseChange` (X 273–280; F 199–210), leaving only the vacuum
sewing and three-page refinement. -/
structure ReducedDetectionVacuum (G₀ : DerivedGluingTheory ℚ) (m : DetectionManifold)
    (p : DetectionPin (k := ℂ) m) where
  /-- The chosen vacuum sewing on this sphere and pin (X 1984–2028). -/
  sewing : VacuumSewing (G₀.baseChange ℂ) m.sphere p.pin
  /-- The three-page refinement with cap-supported lifts (X 8164–8169). -/
  pageSewing : DetectionPageSewing sewing p.loops (CapLift.ofPolygonPairs sewing.eval)

/-- Assemble `DetectionVacuum` from `ReducedDetectionVacuum`, constructing `ordinary`
via `RationalFillingComparison.ofBaseChange`. -/
noncomputable def ReducedDetectionVacuum.toDetectionVacuum {G₀ : DerivedGluingTheory ℚ}
    {m : DetectionManifold} {p : DetectionPin (k := ℂ) m}
    (v : ReducedDetectionVacuum G₀ m p) : DetectionVacuum (G₀.baseChange ℂ) m p where
  ordinary := RationalFillingComparison.ofBaseChange G₀.lasagna m.sphere
  sewing := v.sewing
  pageSewing := v.pageSewing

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

/-- **Reduced, faithful C6–C11 construction inputs on the scalar-extended local C3 theory**
(see `blueprint/spikes/S4-detection-inputs.md`).

Composes only the genuine, satisfiable, zero-unconsumed-obligation reductions available
below `Detection.lean`:
* C6: `KnotBarSphere.ofPolygonCapClosure` and `SphereGroupMarking.ofPolygonCapClosure`
  (`PolygonCapSphereAssembly.lean`) discharge `X`, `cap`, `cap_disjoint`, `bars`, `companion₁`,
  `companion₂`, `exterior_free`, `simplyConnected` (Proposition 2.3), `euler` (`eulerChar4 = 2`),
  and all twelve fields of `SphereGroupMarking` from the open exterior `W` of Euler characteristic
  `2`, a single-basepoint rank-four `FreeGroupBasis`, four polygon cap collars reading their
  meridians onto that basis, an orientation and separating cut, and three placed handle bars;
* C7: `Characters.exists_two_prime_rigid_matchedPin_complex_indep` (`ComplexPinData.lean`)
  constructs `(p₁, p₂)` and a rigid complex `MatchedPinData ℂ` with algebraically independent
  ordinary polygon traces and transcendental shared meridian squared traces over `ℚ`, discharging
  `MatchedPinData`, `AffineRigid`, `pin_bar`, and eigenvalue-ratio independence on all three bars;
  `BasedPageLoops.ofMatchedPin` supplies page basing. `ReducedDetectionPin` constructs the
  product-bar genus-two words, incidence, narrowness, splitting, based cuffs, disjoint annuli,
  two complementary components and eigenvalue-ratio independence. It constructs the knot-bar
  words, generation, narrowness and eigenvalue-ratio independence from any combinatorial
  `ZonedTriangulation` (`KnotBarMarkingIndependence.lean`, `KnotBarPantsIndependence.lean`).
  Only the topological zoned Heegaard splittings, embedded pants and product-bar complement
  charts remain;
* C8: `DerivedGluingTheory.baseChange` from `G₀ : DerivedGluingTheory ℚ` to `ℂ` discharges
  `ordinary : RationalFillingComparison` completely via `RationalFillingComparison.ofBaseChange`;
* C9/C10: `CleavedPolygonPackage` discharges `afDomain`, `thm_10_6_N`, `word`, `skel`, and
  `v0_lowest`, and projects `c9`/`c9Comparison` directly without duplication;
  the sector decomposition determines the volume cycle and its projection equations;
* C11: `PageTestModel.ofSupportInputs` discharges `pageTests` from `SupportInputs`. -/
structure ReducedDetectionInputs (G₀ : DerivedGluingTheory ℚ)
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (hp₁_p : p₁.Prime) (hp₂_p : p₂.Prime) (hne : p₁ ≠ p₂)
    (h5₁ : 5 ≤ p₁) (h5₂ : 5 ≤ p₂)
    (pin₀ : MatchedPinData ℂ (KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (haff : pin₀.AffineRigid)
    (hgen : AlgebraicIndependent ℚ ![pin₀.x, pin₀.y, pin₀.X, pin₀.Y])
    (hmer : Characters.SatellitePinMeridianTranscendental pin₀) where
  /-- Reduced C6 exterior, four-cap closure, cut, and placed-bar data on `(p₁, p₂)`. -/
  c6 : ReducedDetectionManifold p₁ p₂ hp₁ hp₂
  /-- Reduced C7 knot-bar zoned splittings and pants, and planar parametrizations of the
  product-bar components for the transported pin. The product splitting, based cuffs and
  annuli are constructed, as are page basing, words, generation, narrowness and
  eigenvalue-ratio independence on all three bars. -/
  c7 : ReducedDetectionPin (c6.toDetectionManifold hp₁_p hp₂_p hne h5₁ h5₂) pin₀ hmer
    c6.productSpace
  /-- Reduced C8 vacuum sewing and page refinement (`ordinary` is discharged by base change). -/
  c8 : ReducedDetectionVacuum G₀ (c6.toDetectionManifold hp₁_p hp₂_p hne h5₁ h5₂)
    (c7.toDetectionPin haff hgen)
  /-- Bundled C9/C10 cleaved polygon Koszul package. -/
  c10Cleaved : CleavedPolygonPackage c8.sewing
  /-- Sector splitting of `c10Cleaved.Rf` into `±1` volume eigensectors. -/
  c10Sectors : DGCat.SectorSplitting c10Cleaved.Rf c10Cleaved.Nf c10Cleaved.Kf
  /-- Geometric seam-volume modules on the cleaved polygon sector data. -/
  c10Markings : SeamVolume.GeometricModules
    (c10Cleaved.withSectors c10Sectors)
  /-- Reduced C11 page-estimate inputs via `SupportInputs`. -/
  c11Estimates : ReducedPageEstimateData c10Markings.polygon

/-- Assemble `DetectionInputs (G₀.baseChange ℂ)` from `ReducedDetectionInputs G₀`, with every
field consumed. -/
noncomputable def ReducedDetectionInputs.toDetectionInputs {G₀ : DerivedGluingTheory ℚ}
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    {hp₁_p : p₁.Prime} {hp₂_p : p₂.Prime} {hne : p₁ ≠ p₂}
    {h5₁ : 5 ≤ p₁} {h5₂ : 5 ≤ p₂}
    {pin₀ : MatchedPinData ℂ (KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂)}
    {haff : pin₀.AffineRigid}
    {hgen : AlgebraicIndependent ℚ ![pin₀.x, pin₀.y, pin₀.X, pin₀.Y]}
    {hmer : Characters.SatellitePinMeridianTranscendental pin₀}
    (inputs : ReducedDetectionInputs G₀ hp₁_p hp₂_p hne h5₁ h5₂ pin₀ haff hgen hmer) :
    DetectionInputs (G₀.baseChange ℂ) where
  c6 := inputs.c6.toDetectionManifold hp₁_p hp₂_p hne h5₁ h5₂
  c7 := inputs.c7.toDetectionPin haff hgen
  c8 := inputs.c8.toDetectionVacuum
  c9 := inputs.c10Cleaved.annular
  c9Comparison := inputs.c10Cleaved.annularTie
  c10Sector := inputs.c10Cleaved.withSectors inputs.c10Sectors
  c10Annular := rfl
  c10Comparison := rfl
  c10Markings := inputs.c10Markings
  c11Estimates := inputs.c11Estimates.toPageEstimateData

/-- **Construct nodes C3, C6–C11** (F Sections 1–2; X Sections 2–13):
one local theory over `ℂ` has the named, compatible detection inputs.

The conditional assembly, the rational-to-complex base change discharging `c8.ordinary`, the
existence of distinct odd primes `5 ≤ p₁ < p₂` with an affine-rigid complex matched pin `pin₀` on
`satelliteBarGroups p₁ p₂` whose ordinary polygon traces are algebraically independent over `ℚ`
and whose shared meridian squared traces are transcendental over `ℚ`, and eigenvalue-ratio
independence on all three bars are proved above; the remaining admission is joint existence of
`ReducedDetectionInputs` on the scalar-extended rational theory `G₀.baseChange ℂ` obtained from
C3 and the primes and complex pin constructed by
`Characters.exists_two_prime_rigid_matchedPin_complex_indep`. Local C3 data alone do not construct
the chosen evaluation or the nonvanishing comparisons (review `blueprint/astra-skeleton-review.md`,
item 4). This scaffolding does not establish their geometric existence or certify a numerical good
prime. The field is `ℂ` because C7 needs eigenvalue ratios multiplicatively independent modulo
algebraic constants (Proposition 3.4(2), X 1464–1468). -/
theorem exists_detectionSetup :
    ∃ G : DerivedGluingTheory ℂ, Nonempty (DetectionSetup G) := by
  obtain ⟨G₀⟩ := exists_derivedGluingTheory ℚ
  obtain ⟨p₁, p₂, hp₁, hp₂, pin₀, hp₁_p, hp₂_p, _, hp₁5, hp12, -, haff, -, -, hgen,
    hc, hgl0, hC, hgl1⟩ :=
    Characters.exists_two_prime_rigid_matchedPin_complex_indep 5 1 one_ne_zero
  have hmer : Characters.SatellitePinMeridianTranscendental pin₀ := ⟨hc, hgl0, hC, hgl1⟩
  obtain ⟨inputs⟩ : Nonempty (ReducedDetectionInputs G₀ hp₁_p hp₂_p
    (Nat.ne_of_lt hp12) hp₁5 (le_trans hp₁5 (le_of_lt hp12)) pin₀ haff hgen hmer) := by sorry
  exact ⟨G₀.baseChange ℂ,
    exists_detectionSetup_of_inputs (G₀.baseChange ℂ) inputs.toDetectionInputs⟩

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
