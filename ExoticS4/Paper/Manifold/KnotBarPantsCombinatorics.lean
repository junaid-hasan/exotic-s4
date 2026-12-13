module

public import ExoticS4.Paper.Manifold.SatelliteBarGenerators

/-! # Three-zone pants incidence for the knot bars

X l.1497–1512 requires two disjoint cycles, collars with interior third vertices,
and nonadjacent reserved vertices. Start with six triangular latitude cycles,
cap both ends, and subdivide eight triangular faces at their centres. Vertex
zero is reserved for the identity; vertices 21–27 carry the seven generators.
The resulting finite incidence has 28 vertices, 78 edges and 52 faces, hence
has the counts for a genus-27 handlebody in X l.1489–1496. No identification
with a handlebody inside the actual knot bar is asserted by these counts.
-/

@[expose] public section

set_option maxRecDepth 16384

namespace ExoticS4.KnotBar.Pants.Seed

/-- Genus prescribed by this finite incidence, not the minimal Heegaard genus
of the satellite exterior (X l.1489–1505). -/
abbrev genus : ℕ := 27

/-- The unoriented edges, with the smaller endpoint first (X l.1493–1496). -/
def edge : Fin 78 → Fin 28 × Fin 28 :=
  ![(0, 1),
    (0, 2),
    (0, 19),
    (1, 2),
    (1, 3),
    (1, 4),
    (1, 6),
    (1, 19),
    (1, 22),
    (2, 3),
    (2, 4),
    (2, 5),
    (2, 19),
    (2, 21),
    (3, 5),
    (3, 6),
    (3, 19),
    (3, 21),
    (3, 22),
    (4, 5),
    (4, 6),
    (4, 7),
    (4, 9),
    (5, 6),
    (5, 7),
    (5, 8),
    (6, 8),
    (6, 9),
    (7, 8),
    (7, 9),
    (7, 10),
    (7, 12),
    (7, 23),
    (7, 25),
    (8, 9),
    (8, 10),
    (8, 11),
    (8, 23),
    (8, 24),
    (9, 11),
    (9, 12),
    (9, 24),
    (9, 25),
    (10, 11),
    (10, 12),
    (10, 13),
    (10, 15),
    (10, 23),
    (11, 12),
    (11, 13),
    (11, 14),
    (11, 24),
    (12, 14),
    (12, 15),
    (12, 25),
    (13, 14),
    (13, 15),
    (13, 16),
    (13, 18),
    (14, 15),
    (14, 16),
    (14, 17),
    (15, 17),
    (15, 18),
    (16, 17),
    (16, 18),
    (16, 20),
    (16, 26),
    (17, 18),
    (17, 20),
    (17, 26),
    (17, 27),
    (18, 20),
    (18, 27),
    (19, 21),
    (19, 22),
    (20, 26),
    (20, 27)]

/-- The three vertices of each triangle, in cyclic order (X l.1489–1496). -/
def face : Fin 52 → Fin 3 → Fin 28 :=
  ![![19, 1, 0],
    ![1, 2, 0],
    ![2, 19, 0],
    ![19, 2, 21],
    ![2, 3, 21],
    ![3, 19, 21],
    ![19, 3, 22],
    ![3, 1, 22],
    ![1, 19, 22],
    ![1, 4, 2],
    ![2, 4, 5],
    ![2, 5, 3],
    ![3, 5, 6],
    ![3, 6, 1],
    ![1, 6, 4],
    ![4, 7, 5],
    ![5, 7, 8],
    ![5, 8, 6],
    ![6, 8, 9],
    ![6, 9, 4],
    ![4, 9, 7],
    ![7, 10, 23],
    ![10, 8, 23],
    ![8, 7, 23],
    ![8, 10, 11],
    ![8, 11, 24],
    ![11, 9, 24],
    ![9, 8, 24],
    ![9, 11, 12],
    ![9, 12, 25],
    ![12, 7, 25],
    ![7, 9, 25],
    ![7, 12, 10],
    ![10, 13, 11],
    ![11, 13, 14],
    ![11, 14, 12],
    ![12, 14, 15],
    ![12, 15, 10],
    ![10, 15, 13],
    ![13, 16, 14],
    ![14, 16, 17],
    ![14, 17, 15],
    ![15, 17, 18],
    ![15, 18, 13],
    ![13, 18, 16],
    ![20, 17, 26],
    ![17, 16, 26],
    ![16, 20, 26],
    ![20, 18, 27],
    ![18, 17, 27],
    ![17, 20, 27],
    ![20, 16, 18]]

/-- Pants legs are dual to the sides of the triangles (X l.1490–1496). -/
def pants : Fin 52 → Fin 3 → Fin 78 :=
  ![![7, 0, 2],
    ![3, 1, 0],
    ![12, 2, 1],
    ![12, 13, 74],
    ![9, 17, 13],
    ![16, 74, 17],
    ![16, 18, 75],
    ![4, 8, 18],
    ![7, 75, 8],
    ![5, 10, 3],
    ![10, 19, 11],
    ![11, 14, 9],
    ![14, 23, 15],
    ![15, 6, 4],
    ![6, 20, 5],
    ![21, 24, 19],
    ![24, 28, 25],
    ![25, 26, 23],
    ![26, 34, 27],
    ![27, 22, 20],
    ![22, 29, 21],
    ![30, 47, 32],
    ![35, 37, 47],
    ![28, 32, 37],
    ![35, 43, 36],
    ![36, 51, 38],
    ![39, 41, 51],
    ![34, 38, 41],
    ![39, 48, 40],
    ![40, 54, 42],
    ![31, 33, 54],
    ![29, 42, 33],
    ![31, 44, 30],
    ![45, 49, 43],
    ![49, 55, 50],
    ![50, 52, 48],
    ![52, 59, 53],
    ![53, 46, 44],
    ![46, 56, 45],
    ![57, 60, 55],
    ![60, 64, 61],
    ![61, 62, 59],
    ![62, 68, 63],
    ![63, 58, 56],
    ![58, 65, 57],
    ![69, 70, 76],
    ![64, 67, 70],
    ![66, 76, 67],
    ![72, 73, 77],
    ![68, 71, 73],
    ![69, 77, 71],
    ![66, 65, 72]]

/-- Every vertex belongs to one zone or to the two zones meeting on a cycle
(X l.1497–1512). Zone order is free pair, link, companion. -/
def inZone : Fin 28 → Fin 3 → Bool :=
  ![![true, false, false],
    ![true, false, false],
    ![true, false, false],
    ![true, false, false],
    ![true, true, false],
    ![true, true, false],
    ![true, true, false],
    ![false, true, false],
    ![false, true, false],
    ![false, true, false],
    ![false, true, false],
    ![false, true, false],
    ![false, true, false],
    ![false, true, true],
    ![false, true, true],
    ![false, true, true],
    ![false, false, true],
    ![false, false, true],
    ![false, false, true],
    ![true, false, false],
    ![false, false, true],
    ![true, false, false],
    ![true, false, false],
    ![false, true, false],
    ![false, true, false],
    ![false, true, false],
    ![false, false, true],
    ![false, false, true]]

/-- A constituent containing both endpoints of each edge (X l.1511–1512). -/
def edgeZone : Fin 78 → Fin 3 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 2, 2]

/-- The first cycle carries powers of the knot meridian; the second carries
powers of the companion meridian (X l.1509–1512). -/
def cycle : Fin 2 → Fin 3 → Fin 28 := ![![4, 5, 6], ![13, 14, 15]]

/-- Reserved vertices for the free, link and companion generators
(X l.1505–1508). -/
def generatorVertex : Satellite.BarGenerator → Fin 28
  | .inl i => ![21, 22] i
  | .inr (.inl i) => ![23, 24, 25] i
  | .inr (.inr i) => ![26, 27] i

/-- Adjacency in the one-skeleton (X l.1499–1503). -/
def Adjacent (a b : Fin 28) : Prop :=
  ∃ e, s((edge e).1, (edge e).2) = s(a, b)

instance (a b : Fin 28) : Decidable (Adjacent a b) := inferInstanceAs
  (Decidable (∃ e, s((edge e).1, (edge e).2) = s(a, b)))

/-- The displayed vertices witness the triangle condition (X l.1493–1496). -/
theorem face_incidence : ∀ P,
    face P 0 ≠ face P 1 ∧ face P 1 ≠ face P 2 ∧ face P 0 ≠ face P 2 ∧
    s((edge (pants P 0)).1, (edge (pants P 0)).2) = s(face P 0, face P 1) ∧
    s((edge (pants P 1)).1, (edge (pants P 1)).2) = s(face P 1, face P 2) ∧
    s((edge (pants P 2)).1, (edge (pants P 2)).2) = s(face P 0, face P 2) := by
  decide

/-- The triangle condition used by the common Heegaard interface (X l.1493–1496). -/
theorem triangle : ∀ P, ∃ a b c : Fin 28, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    s((edge (pants P 0)).1, (edge (pants P 0)).2) = s(a, b) ∧
    s((edge (pants P 1)).1, (edge (pants P 1)).2) = s(b, c) ∧
    s((edge (pants P 2)).1, (edge (pants P 2)).2) = s(a, c) :=
  fun P => ⟨face P 0, face P 1, face P 2, face_incidence P⟩

/-- Each edge belongs to exactly two distinct faces (X l.1490–1496). -/
theorem two_faces : ∀ e, (Finset.univ.filter fun P => ∃ t, pants P t = e).card = 2 := by
  decide

/-- Both endpoints of every edge belong to its chosen constituent
(X l.1511–1512). -/
theorem edge_inZone : ∀ e,
    inZone (edge e).1 (edgeZone e) = true ∧ inZone (edge e).2 (edgeZone e) = true := by
  decide

/-- All three vertices of each face lie in a common zone, so that the
three associated cuff differences use one constituent (X l.1497–1512). -/
theorem face_inZone : ∀ P, ∃ z, ∀ t, inZone (face P t) z = true := by
  decide

/-- The reserved vertices, including the identity vertex, are distinct and
pairwise nonadjacent (X l.1499–1508). -/
theorem reserved_separated :
    Function.Injective generatorVertex ∧
    (∀ j, generatorVertex j ≠ 0 ∧ ¬ Adjacent 0 (generatorVertex j)) ∧
    (∀ j k, j ≠ k → ¬ Adjacent (generatorVertex j) (generatorVertex k)) := by
  decide

/-- No reserved vertex is on or adjacent to either separating cycle
(X l.1499–1508). -/
theorem reserved_away_cycles : ∀ c t,
    cycle c t ≠ 0 ∧ ¬ Adjacent 0 (cycle c t) ∧
    ∀ j, generatorVertex j ≠ cycle c t ∧ ¬ Adjacent (generatorVertex j) (cycle c t) := by
  decide

/-- The two cycles are disjoint embedded combinatorial triangles, with no
additional edges between their vertices (X l.1497–1501). -/
theorem cycles :
    Function.Injective (fun p : Fin 2 × Fin 3 => cycle p.1 p.2) ∧
    (∀ c t u, t ≠ u → Adjacent (cycle c t) (cycle c u)) ∧
    (∀ t u, ¬ Adjacent (cycle 0 t) (cycle 1 u)) := by
  decide

/-- Every triangle incident to a cycle edge has third vertex off both cycles
(X l.1498–1501). -/
theorem cycle_third_vertex : ∀ c P r s t,
    r ≠ s → s ≠ t → r ≠ t →
    (∃ a, face P r = cycle c a) → (∃ b, face P s = cycle c b) →
    ∀ d u, face P t ≠ cycle d u := by
  decide

end ExoticS4.KnotBar.Pants.Seed
