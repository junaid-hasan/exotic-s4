module

public import ExoticS4.Paper.Manifold.ZonedTriangulation
public import ExoticS4.Paper.Manifold.KnotBarPantsCombinatorics

/-! # Initial three-zone vertex roles

The finite roles and separation certificates of the initial triangulation are
used by every refinement of X 1489–1512.
-/

@[expose] public section

set_option maxRecDepth 16384

namespace ExoticS4.KnotBar.Pants.Seed

open KnotBar.Satellite

/-- Explicit vertex roles on the 28-vertex genus-27 triangulation matching `knotPantsWord`. -/
def vertexRole : Fin 28 → VertexRole :=
  ![.interior 0, .interior 0, .interior 0, .interior 0,
    .cycle 0 1, .cycle 0 2, .cycle 0 3,
    .interior 1, .interior 1, .interior 1, .interior 1, .interior 1, .interior 1,
    .cycle 1 1, .cycle 1 2, .cycle 1 3,
    .interior 2, .interior 2, .interior 2, .interior 0, .interior 2,
    .interior 0, .interior 0,
    .interior 1, .interior 1, .interior 1,
    .interior 2, .interior 2]

/-- Constituent zone (`0` free pair, `1` link, `2` companion) of each of the 52 faces. -/
def faceZone (P : Fin 52) : Fin 3 :=
  if P.val < 15 then 0 else if P.val < 39 then 1 else 2

/-- Boolean indicator for the 14 fixed vertices (`0`, the two 3-cycles, and the 7 generators). -/
def isFixedBool (v : Fin 28) : Bool :=
  v == 0 || v == 4 || v == 5 || v == 6 || v == 13 || v == 14 || v == 15 ||
    v == 21 || v == 22 || v == 23 || v == 24 || v == 25 || v == 26 || v == 27

/-- Decidable boolean version of `VertexRole.compatZone`. -/
def compatZoneBool : VertexRole → Fin 3 → Bool
  | .interior z', z => z' == z
  | .cycle c _, z => if c == 0 then z == 0 || z == 1 else z == 1 || z == 2

theorem compatZone_of_bool {r : VertexRole} {z : Fin 3} (h : compatZoneBool r z = true) :
    r.compatZone z := by
  cases r with
  | interior z' => simpa [compatZoneBool, VertexRole.compatZone] using h
  | cycle c k =>
    fin_cases c <;> simpa [compatZoneBool, VertexRole.compatZone] using h

theorem fixed_iff_isFixedBool (v : Fin 28) :
    (v = 0 ∨ (∃ j : BarGenerator, generatorVertex j = v) ∨ ∃ c k, vertexRole v = .cycle c k) ↔
      isFixedBool v = true := by
  constructor
  · rintro (rfl | ⟨j, rfl⟩ | ⟨c, k, hck⟩)
    · rfl
    · rcases j with j | (j | j) <;> fin_cases j <;> rfl
    · fin_cases v <;> simp [vertexRole] at hck <;> rfl
  · intro hv
    fin_cases v <;> simp [isFixedBool] at hv
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨0, 1, rfl⟩)
    · exact Or.inr (Or.inr ⟨0, 2, rfl⟩)
    · exact Or.inr (Or.inr ⟨0, 3, rfl⟩)
    · exact Or.inr (Or.inr ⟨1, 1, rfl⟩)
    · exact Or.inr (Or.inr ⟨1, 2, rfl⟩)
    · exact Or.inr (Or.inr ⟨1, 3, rfl⟩)
    · exact Or.inr (Or.inl ⟨.inl 0, rfl⟩)
    · exact Or.inr (Or.inl ⟨.inl 1, rfl⟩)
    · exact Or.inr (Or.inl ⟨.inr (.inl 0), rfl⟩)
    · exact Or.inr (Or.inl ⟨.inr (.inl 1), rfl⟩)
    · exact Or.inr (Or.inl ⟨.inr (.inl 2), rfl⟩)
    · exact Or.inr (Or.inl ⟨.inr (.inr 0), rfl⟩)
    · exact Or.inr (Or.inl ⟨.inr (.inr 1), rfl⟩)

theorem pants_vertex_compat_face_bool : ∀ (P : Fin 52) (t : Fin 3),
    compatZoneBool (vertexRole (edge (pants P t)).1) (faceZone P) = true ∧
    compatZoneBool (vertexRole (edge (pants P t)).2) (faceZone P) = true := by
  decide

theorem pants_fixed_edge_prop :
    ∀ e : Fin 78, isFixedBool (edge e).1 = true → isFixedBool (edge e).2 = true →
      (((edge e).1 = 4 ∨ (edge e).1 = 5 ∨ (edge e).1 = 6) ∧
        ((edge e).2 = 4 ∨ (edge e).2 = 5 ∨ (edge e).2 = 6) ∧
        (edge e).1 ≠ (edge e).2) ∨
      (((edge e).1 = 13 ∨ (edge e).1 = 14 ∨ (edge e).1 = 15) ∧
        ((edge e).2 = 13 ∨ (edge e).2 = 14 ∨ (edge e).2 = 15) ∧
        (edge e).1 ≠ (edge e).2) := by
  decide

theorem pants_triangle_free_bool :
    ∀ P : Fin 52, ∃ t : Fin 3,
      isFixedBool (edge (pants P t)).1 = false ∨ isFixedBool (edge (pants P t)).2 = false := by
  decide

/-- The explicit genus-27 three-zone triangulation `ExoticS4.KnotBar.Pants` packaged as a
`ZonedTriangulation` (paper X, lines 1489–1522). -/
def zonedTriangulation : ZonedTriangulation where
  genus := genus
  two_le_genus := by decide
  edge := edge
  pants := pants
  triangle := triangle
  two_faces := two_faces
  role := vertexRole
  generatorVertex := generatorVertex
  generatorVertex_injective := reserved_separated.1
  generatorVertex_ne_zero j := (reserved_separated.2.1 j).1
  generatorVertex_role j := by rcases j with j | (j | j) <;> fin_cases j <;> rfl
  zero_role := ⟨0, rfl⟩
  faceZone := faceZone
  vertex_compat_face P t :=
    ⟨compatZone_of_bool (pants_vertex_compat_face_bool P t).1,
      compatZone_of_bool (pants_vertex_compat_face_bool P t).2⟩
  fixed_edge_same_cycle e h1 h2 := by
    have hb := pants_fixed_edge_prop e ((fixed_iff_isFixedBool _).mp h1)
      ((fixed_iff_isFixedBool _).mp h2)
    rcases hb with ⟨h1' | h1' | h1', h2' | h2' | h2', hne⟩ |
      ⟨h1' | h1' | h1', h2' | h2' | h2', hne⟩
    all_goals first
      | exact absurd (h1'.trans h2'.symm) hne
      | exact ⟨0, _, _, by rw [h1']; rfl, by rw [h2']; rfl, by decide⟩
      | exact ⟨1, _, _, by rw [h1']; rfl, by rw [h2']; rfl, by decide⟩
  triangle_has_free_vertex P := by
    obtain ⟨t, ht⟩ := pants_triangle_free_bool P
    refine ⟨t, ht.imp (fun h hfix => ?_) (fun h hfix => ?_)⟩
    · rw [(fixed_iff_isFixedBool _).mp hfix] at h; exact Bool.noConfusion h
    · rw [(fixed_iff_isFixedBool _).mp hfix] at h; exact Bool.noConfusion h

theorem isFree_iff_not_isFixedBool (v : Fin 28) :
    zonedTriangulation.IsFree v ↔ isFixedBool v = false := by
  have h1 : zonedTriangulation.IsFixed v ↔ isFixedBool v = true :=
    (zonedTriangulation.isFixed_iff v).trans (fixed_iff_isFixedBool v)
  change ¬ zonedTriangulation.IsFixed v ↔ isFixedBool v = false
  rw [h1]
  cases isFixedBool v <;> simp

end ExoticS4.KnotBar.Pants.Seed
