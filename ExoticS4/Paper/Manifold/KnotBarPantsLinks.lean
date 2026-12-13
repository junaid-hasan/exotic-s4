module

public import ExoticS4.Paper.Manifold.KnotBarPantsCombinatorics

/-! # Vertex links of the knot-bar pants incidence

Triangle incidence and two faces per edge alone do not certify a surface:
a vertex link could be disconnected (the example in blueprint/spikes/U04.md).
For the explicit finite construction of X l.1497–1503 we verify that each
vertex link is one simple cycle. We also give paths to vertex zero. These
finite certificates do not identify a smooth handlebody in the knot bar.
-/

@[expose] public section

set_option maxRecDepth 16384

namespace ExoticS4.KnotBar.Pants

/-- The cyclically ordered neighbors of every vertex (X l.1489–1503). -/
def linkCycle : Fin 28 → List (Fin 28) :=
  ![[1, 2, 19],
    [0, 19, 22, 3, 6, 4, 2],
    [0, 1, 4, 5, 3, 21, 19],
    [1, 22, 19, 21, 2, 5, 6],
    [1, 6, 9, 7, 5, 2],
    [2, 4, 7, 8, 6, 3],
    [1, 3, 5, 8, 9, 4],
    [4, 9, 25, 12, 10, 23, 8, 5],
    [5, 7, 23, 10, 11, 24, 9, 6],
    [4, 6, 8, 24, 11, 12, 25, 7],
    [7, 12, 15, 13, 11, 8, 23],
    [8, 10, 13, 14, 12, 9, 24],
    [7, 25, 9, 11, 14, 15, 10],
    [10, 15, 18, 16, 14, 11],
    [11, 13, 16, 17, 15, 12],
    [10, 12, 14, 17, 18, 13],
    [13, 18, 20, 26, 17, 14],
    [14, 16, 26, 20, 27, 18, 15],
    [13, 15, 17, 27, 20, 16],
    [0, 2, 21, 3, 22, 1],
    [16, 18, 27, 17, 26],
    [2, 3, 19],
    [1, 19, 3],
    [7, 10, 8],
    [8, 11, 9],
    [7, 9, 12],
    [16, 20, 17],
    [17, 20, 18]]

/-- The link edge contributed by one face, if it contains the given vertex
(X l.1489–1496). -/
def faceLink (v : Fin 28) (P : Fin 52) : Finset (Sym2 (Fin 28)) :=
  if face P 0 = v then {s(face P 1, face P 2)} else
  if face P 1 = v then {s(face P 2, face P 0)} else
  if face P 2 = v then {s(face P 0, face P 1)} else ∅

/-- The actual link edges from all incident triangles (X l.1489–1496). -/
def vertexLink (v : Fin 28) : Finset (Sym2 (Fin 28)) :=
  Finset.univ.biUnion (faceLink v)

/-- Edges of the cyclic list, including its closing edge (X l.1489–1503). -/
def cyclicEdges (v : Fin 28) : Finset (Sym2 (Fin 28)) :=
  ((linkCycle v).zip ((linkCycle v).tail ++ [(linkCycle v).head!])).map
    (fun p => s(p.1, p.2)) |>.toFinset

/-- Every vertex link is exactly one cycle on at least three distinct neighbors
(X l.1489–1503). In particular it is never a disjoint union of cycles. -/
theorem vertex_links : ∀ v,
    (linkCycle v).Nodup ∧ 3 ≤ (linkCycle v).length ∧
      v ∉ linkCycle v ∧ vertexLink v = cyclicEdges v := by
  decide

/-- Explicit paths from each vertex to the reference vertex (X l.1489–1503). -/
def pathToZero : Fin 28 → List (Fin 28) :=
  ![[0],
    [1, 0],
    [2, 0],
    [3, 1, 0],
    [4, 1, 0],
    [5, 2, 0],
    [6, 1, 0],
    [7, 4, 1, 0],
    [8, 5, 2, 0],
    [9, 4, 1, 0],
    [10, 7, 4, 1, 0],
    [11, 8, 5, 2, 0],
    [12, 7, 4, 1, 0],
    [13, 10, 7, 4, 1, 0],
    [14, 11, 8, 5, 2, 0],
    [15, 10, 7, 4, 1, 0],
    [16, 13, 10, 7, 4, 1, 0],
    [17, 14, 11, 8, 5, 2, 0],
    [18, 13, 10, 7, 4, 1, 0],
    [19, 0],
    [20, 16, 13, 10, 7, 4, 1, 0],
    [21, 2, 0],
    [22, 1, 0],
    [23, 7, 4, 1, 0],
    [24, 8, 5, 2, 0],
    [25, 7, 4, 1, 0],
    [26, 16, 13, 10, 7, 4, 1, 0],
    [27, 17, 14, 11, 8, 5, 2, 0]]

/-- The paths are nonempty, start at the given vertex, end at zero, and follow
edges of the one-skeleton (X l.1489–1503). -/
theorem paths_to_zero : ∀ v,
    (pathToZero v).head? = some v ∧ (pathToZero v).getLast? = some 0 ∧
      (pathToZero v).IsChain Adjacent := by
  decide

/-- The vertex, edge and face counts have Euler characteristic two, and exactly
the handlebody counts of X l.1489–1496. This is a finite incidence count,
not a calculation of the singular Euler characteristic of the splitting surface. -/
theorem cell_counts :
    Fintype.card (Fin 28) + Fintype.card (Fin 52) = Fintype.card (Fin 78) + 2 ∧
    28 = genus + 1 ∧ 78 = 3 * genus - 3 ∧ 52 = 2 * genus - 2 := by
  decide

end ExoticS4.KnotBar.Pants
