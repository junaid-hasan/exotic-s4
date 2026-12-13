module

public import ExoticS4.Paper.Manifold.KnotBarPantsRefinementIncidence
public import ExoticS4.Paper.Manifold.KnotBarPantsSubdivision

/-! # Finite indices for arbitrary knot-bar pants genus

Transport the explicit refined vertices, edges and triangles to the conventional
`Fin (g+1)`, `Fin (3*g-3)` and `Fin (2*g-2)` indices of X 1489–1496.
-/

@[expose] public section

namespace ExoticS4.KnotBar.Pants

/-- Conventional vertex indices, preserving vertex zero (X 1493–1495). -/
def vertexEquiv (n : ℕ) : Vertex n ≃ Fin (genus n + 1) :=
  finSumFinEquiv.trans (finCongr (by dsimp [genus]; omega))

@[simp] theorem vertexEquiv_zero (n : ℕ) : vertexEquiv n (.inl 0) = 0 := rfl

@[simp] theorem vertexEquiv_symm_zero (n : ℕ) : (vertexEquiv n).symm 0 = .inl 0 :=
  (vertexEquiv n).symm_apply_eq.mpr (vertexEquiv_zero n).symm

/-- Conventional edge indices (X 1489–1496). -/
noncomputable def edgeEquiv (n : ℕ) : Edge n ≃ Fin (3 * genus n - 3) :=
  Fintype.equivOfCardEq (by simpa using (cell_counts n).2.1)

/-- Conventional pants indices (X 1489–1496). -/
noncomputable def faceEquiv (n : ℕ) : Face n ≃ Fin (2 * genus n - 2) :=
  Fintype.equivOfCardEq (by simpa using (cell_counts n).2.2)

/-- Edge endpoints in the conventional indices (X 1493–1496). -/
noncomputable def indexedEdge (n : ℕ) (r : Fin (3 * genus n - 3)) :
    Fin (genus n + 1) × Fin (genus n + 1) :=
  (vertexEquiv n (edge ((edgeEquiv n).symm r)).1,
   vertexEquiv n (edge ((edgeEquiv n).symm r)).2)

/-- Pants sides in the conventional indices (X 1493–1496). -/
noncomputable def indexedPants (n : ℕ) (P : Fin (2 * genus n - 2))
    (t : Fin 3) : Fin (3 * genus n - 3) :=
  edgeEquiv n (pants ((faceEquiv n).symm P) t)

/-- Reindexing preserves triangle incidence (X 1493–1496). -/
theorem indexed_triangle (n : ℕ) (P : Fin (2 * genus n - 2)) :
    ∃ a b c : Fin (genus n + 1), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    s((indexedEdge n (indexedPants n P 0)).1,
      (indexedEdge n (indexedPants n P 0)).2) = s(a,b) ∧
    s((indexedEdge n (indexedPants n P 1)).1,
      (indexedEdge n (indexedPants n P 1)).2) = s(b,c) ∧
    s((indexedEdge n (indexedPants n P 2)).1,
      (indexedEdge n (indexedPants n P 2)).2) = s(a,c) := by
  obtain ⟨a,b,c,ha,hb,hc,h₀,h₁,h₂⟩ := triangle ((faceEquiv n).symm P)
  refine ⟨vertexEquiv n a, vertexEquiv n b, vertexEquiv n c,
    (vertexEquiv n).injective.ne ha, (vertexEquiv n).injective.ne hb,
    (vertexEquiv n).injective.ne hc, ?_, ?_, ?_⟩
  all_goals simp only [indexedEdge, indexedPants, Equiv.symm_apply_apply]
  · exact congrArg (Sym2.map (vertexEquiv n)) h₀
  · exact congrArg (Sym2.map (vertexEquiv n)) h₁
  · exact congrArg (Sym2.map (vertexEquiv n)) h₂

/-- Reindexing preserves exactly two faces per edge (X 1489–1496). -/
theorem indexed_two_faces (n : ℕ) (r : Fin (3 * genus n - 3)) :
    (Finset.univ.filter fun P => ∃ t, indexedPants n P t = r).card = 2 := by
  calc
    _ = (Finset.univ.filter fun P => ∃ t, pants P t = (edgeEquiv n).symm r).card := by
      apply Finset.card_equiv (faceEquiv n).symm
      intro P
      simp [indexedPants, ← Equiv.eq_symm_apply]
    _ = 2 := two_faces ((edgeEquiv n).symm r)

end ExoticS4.KnotBar.Pants
