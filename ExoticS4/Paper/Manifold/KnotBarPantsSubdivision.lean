module

public import ExoticS4.Paper.Manifold.KnotBarPantsRefinement

/-! # Stellar subdivision certificates for the three-zone sphere

The genus parameter is implemented by actual stellar subdivisions of one
triangle, rather than by adding isolated vertices or repeated pants. The
initial vertex links are simple cycles. The certificates below describe each
successive replacement of a triangle by its three stellar subtriangles
(X 1489–1504). They do not identify a smooth splitting in the actual bar.
-/

@[expose] public section

namespace ExoticS4.KnotBar.Pants

/-- Inclusion of vertices under the next subdivision (X 1500–1504). -/
def oldVertex {n : ℕ} : Vertex n → Vertex (n + 1)
  | .inl v => .inl v
  | .inr j => .inr j.castSucc

/-- Inclusion of unchanged face labels under subdivision (X 1500–1504). -/
def oldFace {n : ℕ} : Face n → Face (n + 1)
  | .inl P => .inl P
  | .inr (j,t) => .inr (j.castSucc,t)

/-- The centre of the new stellar subdivision (X 1500–1504). -/
def newVertex (n : ℕ) : Vertex (n + 1) := .inr (Fin.last n)

/-- Earlier disk vertices are preserved (X 1500–1504). -/
theorem tip_oldVertex {n : ℕ} (j : Fin (n + 1)) :
    tip j.castSucc = oldVertex (tip j) := by
  unfold tip
  simp only [Fin.val_castSucc]
  split_ifs <;> rfl

/-- Every triangle except the selected one is unchanged (X 1500–1504). -/
theorem unchanged_faces {n : ℕ} (P : Face n) (hP : P ≠ .inl 51) (t : Fin 3) :
    face (oldFace P) t = oldVertex (face P t) := by
  cases P with
  | inl P =>
    have h : P ≠ 51 := fun h => hP (congrArg Sum.inl h)
    simp [oldFace, face, h, oldVertex]
  | inr P =>
    rcases P with ⟨j,u⟩
    fin_cases t <;> simp [oldFace, face, oldVertex, tip_oldVertex]

/-- Every old vertex is retained injectively (X 1500–1504). -/
theorem oldVertex_injective (n : ℕ) : Function.Injective (oldVertex (n := n)) := by
  rintro (a | a) (b | b) h <;> simp_all [oldVertex, Fin.ext_iff]

/-- The subdivision centre is a new vertex (X 1500–1504). -/
theorem newVertex_not_old {n : ℕ} (v : Vertex n) : oldVertex v ≠ newVertex n := by
  cases v <;> simp [oldVertex, newVertex, Fin.ext_iff]
  omega

/-- The three new faces have the three boundary edges and a common new
centre: exactly a stellar subdivision (X 1500–1504). -/
def StellarStep (n : ℕ) : Prop :=
  Function.Injective (oldVertex (n := n)) ∧
  (∀ v : Vertex n, oldVertex v ≠ newVertex n) ∧
  (∀ P : Face n, P ≠ .inl 51 → ∀ t, face (oldFace P) t = oldVertex (face P t)) ∧
  face (n := n + 1) (.inl 51) =
    ![oldVertex (face (n := n) (.inl 51) 0),
      oldVertex (face (n := n) (.inl 51) 1), newVertex n] ∧
  face (.inr (Fin.last n,0)) =
    ![oldVertex (face (n := n) (.inl 51) 0),
      oldVertex (face (n := n) (.inl 51) 2), newVertex n] ∧
  face (.inr (Fin.last n,1)) =
    ![oldVertex (face (n := n) (.inl 51) 1),
      oldVertex (face (n := n) (.inl 51) 2), newVertex n]

/-- The final disk vertex is the newly inserted centre (X 1500–1504). -/
theorem tip_last_succ (n : ℕ) : tip (Fin.last (n + 1)) = newVertex n := by
  simp [tip, newVertex, Fin.ext_iff]

/-- The displayed family performs one stellar subdivision at every step
(X 1500–1504). -/
theorem stellar_step (n : ℕ) : StellarStep n := by
  refine ⟨oldVertex_injective n, newVertex_not_old, unchanged_faces, ?_⟩
  simp [face, tip_last_succ, tip_oldVertex, newVertex, oldVertex]

/-- The initial simple cyclic vertex links and each successive stellar step
certify the entire finite refinement sequence (X 1489–1504). -/
theorem subdivision_certificate (n : ℕ) :
    (∀ v, (Seed.linkCycle v).Nodup ∧ 3 ≤ (Seed.linkCycle v).length ∧
      v ∉ Seed.linkCycle v ∧ Seed.vertexLink v = Seed.cyclicEdges v) ∧
    (∀ k : Fin n, StellarStep k.val) :=
  ⟨Seed.vertex_links, fun k => stellar_step k.val⟩

/-- Paths in the refined one-skeleton to the reference vertex (X 1489–1504). -/
def pathToZero {n : ℕ} : Vertex n → List (Vertex n)
  | .inl v => (Seed.pathToZero v).map Sum.inl
  | .inr j => .inr j :: (Seed.pathToZero 20).map Sum.inl

/-- Every new vertex is adjacent to the original companion-zone vertex 20
(X 1500–1504). -/
theorem adjacent_new {n : ℕ} (j : Fin n) : Adjacent (.inr j) (.inl 20) :=
  ⟨.inr (j,0), Sym2.eq_swap⟩

/-- The refined one-skeleton stays connected through explicit paths to zero
(X 1489–1504). -/
theorem paths_to_zero {n : ℕ} (v : Vertex n) :
    (pathToZero v).head? = some v ∧ (pathToZero v).getLast? = some (.inl 0) ∧
      (pathToZero v).IsChain Adjacent := by
  cases v with
  | inl v =>
    have h := Seed.paths_to_zero v
    simpa [pathToZero, List.isChain_map, adjacent_old] using h
  | inr j =>
    simp only [pathToZero, Seed.pathToZero, Fin.isValue, Matrix.cons_val,
      List.map_cons, List.map_nil, List.head?_cons, List.getLast?_cons_cons,
      List.getLast?_singleton, List.isChain_cons, Option.mem_def, Option.some.injEq,
      forall_eq', adjacent_new, adjacent_old, List.head?_nil, reduceCtorEq,
      IsEmpty.forall_iff, implies_true, List.IsChain.nil, and_self, and_true, true_and]
    decide

end ExoticS4.KnotBar.Pants
