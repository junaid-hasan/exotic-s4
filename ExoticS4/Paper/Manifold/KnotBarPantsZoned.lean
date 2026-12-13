module

public import ExoticS4.Paper.Manifold.KnotBarPantsSeedRoles
public import ExoticS4.Paper.Manifold.KnotBarPantsIndexing

/-! # Zoned triangulations at arbitrary larger genus

Every stellar subdivision is in the companion-zone interior, so the reserved
and cycle roles of X 1497–1512 extend unchanged. This packages the resulting
triangulation for the independence theorem of X 1595–1618.
-/

@[expose] public section

set_option maxRecDepth 16384

namespace ExoticS4.KnotBar.Pants

open Satellite

/-- Roles on every refined triangulation (X 1500–1512). -/
def vertexRole {n : ℕ} : Vertex n → VertexRole
  | .inl v => Seed.vertexRole v
  | .inr _ => .interior 2

/-- The additional triangles lie in the companion zone (X 1500–1512). -/
def faceZone {n : ℕ} : Face n → Fin 3
  | .inl P => Seed.faceZone P
  | .inr _ => 2

/-- New vertices are unrestricted interior vertices (X 1500–1512). -/
def isFixedBool {n : ℕ} : Vertex n → Bool
  | .inl v => Seed.isFixedBool v
  | .inr _ => false

/-- Boolean fixedness agrees with the reference, generator and cycle roles
(X 1505–1512). -/
theorem fixed_iff_isFixedBool {n : ℕ} (v : Vertex n) :
    (v = .inl 0 ∨ (∃ j : BarGenerator, generatorVertex j = v) ∨
      ∃ c k, vertexRole v = .cycle c k) ↔ isFixedBool v = true := by
  cases v with
  | inl v => simpa [generatorVertex, vertexRole, isFixedBool] using Seed.fixed_iff_isFixedBool v
  | inr v => simp [generatorVertex, vertexRole, isFixedBool]

/-- Every tip has companion-zone interior role (X 1500–1512). -/
theorem tip_role {n : ℕ} (j : Fin (n + 1)) : vertexRole (tip j) = .interior 2 := by
  unfold tip
  split_ifs <;> rfl

/-- Both endpoints of every pants side have the face's zone role
(X 1497–1512). -/
theorem vertex_compat_face {n : ℕ} (P : Face n) (t : Fin 3) :
    (vertexRole (edge (pants P t)).1).compatZone (faceZone P) ∧
    (vertexRole (edge (pants P t)).2).compatZone (faceZone P) := by
  cases P with
  | inl P =>
    by_cases hP : P = 51
    · subst P
      cases n <;> fin_cases t <;> simp [pants, edge, side, tip, vertexRole,
        Seed.vertexRole, faceZone, Seed.faceZone, Seed.edge, VertexRole.compatZone]
    · simpa only [pants, ite_eq_right hP, edge, vertexRole, faceZone,
        Seed.zonedTriangulation] using
        Seed.zonedTriangulation.vertex_compat_face P t
  | inr P =>
    rcases P with ⟨j,u⟩
    by_cases h : j.val = 0
    all_goals fin_cases t <;> fin_cases u <;> simp [pants, edge, side, tip, vertexRole,
      Seed.vertexRole, faceZone, Seed.edge, VertexRole.compatZone, h]

/-- Fixed edges still join two distinct powers on the same separating cycle
(X 1499–1512). -/
theorem fixed_edge_same_cycle {n : ℕ} (e : Edge n)
    (h₁ : (edge e).1 = .inl 0 ∨ (∃ j, generatorVertex j = (edge e).1) ∨
      ∃ c k, vertexRole (edge e).1 = .cycle c k)
    (h₂ : (edge e).2 = .inl 0 ∨ (∃ j, generatorVertex j = (edge e).2) ∨
      ∃ c k, vertexRole (edge e).2 = .cycle c k) :
    ∃ c k₁ k₂, vertexRole (edge e).1 = .cycle c k₁ ∧
      vertexRole (edge e).2 = .cycle c k₂ ∧ k₁ ≠ k₂ := by
  cases e with
  | inl e =>
    exact Seed.zonedTriangulation.fixed_edge_same_cycle e
      (by
        rcases h₁ with h | ⟨j,h⟩ | ⟨c,k,h⟩
        · exact Or.inl (Sum.inl.inj h)
        · exact Or.inr (Or.inl ⟨j, Sum.inl.inj h⟩)
        · exact Or.inr (Or.inr ⟨c,k,h⟩))
      (by
        rcases h₂ with h | ⟨j,h⟩ | ⟨c,k,h⟩
        · exact Or.inl (Sum.inl.inj h)
        · exact Or.inr (Or.inl ⟨j, Sum.inl.inj h⟩)
        · exact Or.inr (Or.inr ⟨c,k,h⟩))
  | inr e =>
    have h := (fixed_iff_isFixedBool _).mp h₂
    simp [edge, isFixedBool] at h

/-- Every refined triangle contains an unrestricted interior vertex
(X 1499–1504). -/
theorem triangle_has_free_vertex {n : ℕ} (P : Face n) : ∃ t,
    isFixedBool (edge (pants P t)).1 = false ∨
      isFixedBool (edge (pants P t)).2 = false := by
  cases P with
  | inl P =>
    by_cases hP : P = 51
    · subst P
      exact ⟨0, Or.inl rfl⟩
    · simpa only [pants, ite_eq_right hP, edge, isFixedBool] using
        Seed.pants_triangle_free_bool P
  | inr P => exact ⟨2, Or.inr rfl⟩

/-- The refined sphere data satisfy every combinatorial condition consumed by
C7 and the independence theorem (X 1489–1522, 1595–1618). -/
noncomputable def zonedTriangulation (n : ℕ) : ZonedTriangulation where
  genus := genus n
  two_le_genus := by dsimp [genus]; omega
  edge := indexedEdge n
  pants := indexedPants n
  triangle := indexed_triangle n
  two_faces := indexed_two_faces n
  role v := vertexRole ((vertexEquiv n).symm v)
  generatorVertex j := vertexEquiv n (generatorVertex j)
  generatorVertex_injective := (vertexEquiv n).injective.comp (reserved_separated n).1
  generatorVertex_ne_zero j := by
    simpa only [← vertexEquiv_zero n, ne_eq, Equiv.apply_eq_iff_eq]
      using (reserved_separated n).2.1 j |>.1
  generatorVertex_role j := by
    simp only [Equiv.symm_apply_apply, generatorVertex, vertexRole]
    exact Seed.zonedTriangulation.generatorVertex_role j
  zero_role := ⟨0, by simp [vertexRole, Seed.vertexRole]⟩
  faceZone P := faceZone ((faceEquiv n).symm P)
  vertex_compat_face P t := by
    simpa only [indexedPants, indexedEdge, Equiv.symm_apply_apply] using
      vertex_compat_face ((faceEquiv n).symm P) t
  fixed_edge_same_cycle e h₁ h₂ := by
    have h := fixed_edge_same_cycle ((edgeEquiv n).symm e)
    simp only [indexedEdge, Equiv.symm_apply_apply] at h₁ h₂ ⊢
    apply h
    · simpa only [← vertexEquiv_zero n, ne_eq, Equiv.apply_eq_iff_eq] using h₁
    · simpa only [← vertexEquiv_zero n, ne_eq, Equiv.apply_eq_iff_eq] using h₂
  triangle_has_free_vertex P := by
    obtain ⟨t, ht⟩ := triangle_has_free_vertex ((faceEquiv n).symm P)
    refine ⟨t, ht.imp (fun h hfix => ?_) (fun h hfix => ?_)⟩
    all_goals
      simp only [indexedPants, indexedEdge, Equiv.symm_apply_apply] at hfix
      have hf := (fixed_iff_isFixedBool _).mp
        (by simpa only [← vertexEquiv_zero n, ne_eq, Equiv.apply_eq_iff_eq] using hfix)
      rw [h] at hf
      contradiction

/-- Free-vertex tests on conventional indices reduce to the explicit Boolean
role test (X 1505–1512). -/
theorem isFree_iff_not_isFixedBool (n : ℕ) (v : Vertex n) :
    (zonedTriangulation n).IsFree (vertexEquiv n v) ↔ isFixedBool v = false := by
  simp only [ZonedTriangulation.IsFree, ZonedTriangulation.IsFixed,
    ZonedTriangulation.IsReserved, zonedTriangulation, Equiv.symm_apply_apply]
  change ¬ (((vertexEquiv n v = (0 : Fin (genus n + 1))) ∨
    ∃ j, vertexEquiv n (generatorVertex j) = vertexEquiv n v) ∨
      ∃ c k, vertexRole v = .cycle c k) ↔ isFixedBool v = false
  rw [← vertexEquiv_zero n]
  simp only [Equiv.apply_eq_iff_eq, or_assoc, fixed_iff_isFixedBool]
  cases isFixedBool v <;> simp

/-- A zoned triangulation exists at every target genus at least 27
(X 1489–1504). The threshold is that of this explicit refinement family. -/
theorem exists_zonedTriangulation (g : ℕ) (hg : 27 ≤ g) :
    ∃ T : ZonedTriangulation, T.genus = g :=
  ⟨zonedTriangulation (g - 27), show 27 + (g - 27) = g by omega⟩

end ExoticS4.KnotBar.Pants
