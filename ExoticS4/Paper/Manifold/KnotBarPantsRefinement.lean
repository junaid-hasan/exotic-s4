module

public import ExoticS4.Paper.Manifold.KnotBarPantsLinks

/-! # Arbitrarily large three-zone knot-bar triangulations

Starting from the triangulation of X 1497–1508, subdivide its companion-zone
triangle `(20,16,18)` repeatedly. Each subdivision adds one vertex, three
edges and two faces, without changing either separating cycle or any
reserved vertex. Thus X 1500–1504 supplies every genus `27 + n`.
-/

@[expose] public section

set_option maxRecDepth 16384

namespace ExoticS4.KnotBar.Pants

/-- The genus after `n` interior stellar subdivisions (X 1489–1504). -/
abbrev genus (n : ℕ) : ℕ := 27 + n

/-- Vertex labels, retaining all reserved and cycle labels (X 1497–1512). -/
abbrev Vertex (n : ℕ) := Fin 28 ⊕ Fin n
/-- Edge labels, three new edges per subdivision (X 1489–1504). -/
abbrev Edge (n : ℕ) := Fin 78 ⊕ (Fin n × Fin 3)
/-- Face labels, two new faces per subdivision (X 1489–1504). -/
abbrev Face (n : ℕ) := Fin 52 ⊕ (Fin n × Fin 2)

/-- The successive vertices on the subdivided disk (X 1500–1504). -/
def tip {n : ℕ} (j : Fin (n + 1)) : Vertex n :=
  if h : j.val = 0 then .inl 18 else .inr ⟨j.val - 1, by omega⟩

/-- The edges joining either fixed endpoint to a successive vertex
(X 1500–1504). -/
def side {n : ℕ} (j : Fin (n + 1)) (t : Fin 2) : Edge n :=
  if h : j.val = 0 then .inl (![72,65] t)
  else .inr (⟨j.val - 1, by omega⟩, t.castSucc)

/-- Endpoints of the refined edges (X 1493–1504). -/
def edge {n : ℕ} : Edge n → Vertex n × Vertex n
  | .inl r => (.inl (Seed.edge r).1, .inl (Seed.edge r).2)
  | .inr (j,t) =>
    ((![.inl 20, .inl 16, tip j.castSucc] : Fin 3 → Vertex n) t, .inr j)

/-- Vertices of the refined triangles (X 1493–1504). -/
def face {n : ℕ} : Face n → Fin 3 → Vertex n
  | .inl P => if P = 51 then ![.inl 20, .inl 16, tip (Fin.last n)]
      else fun t => .inl (Seed.face P t)
  | .inr (j,t) => ![.inl (![20,16] t), tip j.castSucc, .inr j]

/-- The three edge labels of each refined triangle (X 1493–1504). -/
def pants {n : ℕ} : Face n → Fin 3 → Edge n
  | .inl P => if P = 51 then
      ![.inl 66, side (Fin.last n) 1, side (Fin.last n) 0]
      else fun t => .inl (Seed.pants P t)
  | .inr (j,t) => ![side j.castSucc t, .inr (j,2), .inr (j,t.castSucc)]

/-- New vertices lie in the companion zone (X 1500–1512). -/
def inZone {n : ℕ} : Vertex n → Fin 3 → Bool
  | .inl v => Seed.inZone v
  | .inr _ => ![false,false,true]

/-- A constituent containing both edge endpoints (X 1511–1512). -/
def edgeZone {n : ℕ} : Edge n → Fin 3
  | .inl e => Seed.edgeZone e
  | .inr _ => 2

/-- The separating cycles retain their original labels (X 1497–1512). -/
def cycle {n : ℕ} (c : Fin 2) (t : Fin 3) : Vertex n := .inl (Seed.cycle c t)

/-- The seven reserved generators retain their original labels (X 1505–1508). -/
def generatorVertex {n : ℕ} (j : Satellite.BarGenerator) : Vertex n :=
  .inl (Seed.generatorVertex j)

/-- Adjacency in the refined one-skeleton (X 1499–1504). -/
def Adjacent {n : ℕ} (a b : Vertex n) : Prop :=
  ∃ e, s((edge e).1, (edge e).2) = s(a,b)

/-- Every genus at least 27 occurs in this family (X 1500–1504). -/
theorem exists_genus (g : ℕ) (hg : 27 ≤ g) : ∃ n, genus n = g := by
  exact ⟨g - 27, show 27 + (g - 27) = g by omega⟩

/-- Endpoints of a side of the subdivided disk (X 1500–1504). -/
theorem edge_side {n : ℕ} (j : Fin (n + 1)) (t : Fin 2) :
    s((edge (side j t)).1, (edge (side j t)).2) =
      s((.inl (![20,16] t) : Vertex n), tip j) := by
  unfold side tip
  split_ifs <;> fin_cases t <;> simp [edge, Seed.edge, Sym2.eq_swap]

/-- Distinct vertices and the three sides of every refined triangle
(X 1493–1504). -/
theorem face_incidence {n : ℕ} (P : Face n) :
    face P 0 ≠ face P 1 ∧ face P 1 ≠ face P 2 ∧ face P 0 ≠ face P 2 ∧
    s((edge (pants P 0)).1, (edge (pants P 0)).2) = s(face P 0, face P 1) ∧
    s((edge (pants P 1)).1, (edge (pants P 1)).2) = s(face P 1, face P 2) ∧
    s((edge (pants P 2)).1, (edge (pants P 2)).2) = s(face P 0, face P 2) := by
  cases P with
  | inl P =>
    by_cases h : P = 51
    · subst P
      cases n <;> simp [face, pants, side, edge, Seed.edge, tip]
    · rcases Seed.face_incidence P with ⟨ha,hb,hc,h₀,h₁,h₂⟩
      simpa only [face, pants, ite_eq_right h, edge, Sum.inl.injEq, ne_eq, Sym2.map_mk]
        using (show
          (.inl (Seed.face P 0) : Vertex n) ≠ .inl (Seed.face P 1) ∧
          (.inl (Seed.face P 1) : Vertex n) ≠ .inl (Seed.face P 2) ∧
          (.inl (Seed.face P 0) : Vertex n) ≠ .inl (Seed.face P 2) ∧
          _ ∧ _ ∧ _ from
          ⟨fun h => ha (Sum.inl.inj h), fun h => hb (Sum.inl.inj h),
           fun h => hc (Sum.inl.inj h), congrArg (Sym2.map Sum.inl) h₀,
           congrArg (Sym2.map Sum.inl) h₁, congrArg (Sym2.map Sum.inl) h₂⟩)
  | inr P =>
    rcases P with ⟨j,t⟩
    fin_cases t <;> simp only [face, pants, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, edge_side]
    all_goals simp [edge, tip]
    all_goals split_ifs <;> simp_all [Fin.ext_iff]; omega

/-- The triangle condition for every genus in the family (X 1493–1496). -/
theorem triangle {n : ℕ} (P : Face n) : ∃ a b c : Vertex n,
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    s((edge (pants P 0)).1, (edge (pants P 0)).2) = s(a,b) ∧
    s((edge (pants P 1)).1, (edge (pants P 1)).2) = s(b,c) ∧
    s((edge (pants P 2)).1, (edge (pants P 2)).2) = s(a,c) :=
  ⟨face P 0, face P 1, face P 2, face_incidence P⟩

/-- Refinement does not move a meridian-cycle vertex into the disk
(X 1498–1504). -/
theorem tip_away_cycles {n : ℕ} (j : Fin (n + 1)) (c : Fin 2) (t : Fin 3) :
    tip j ≠ cycle c t := by
  fin_cases c <;> fin_cases t <;> simp [tip, cycle, Seed.cycle]
  all_goals split_ifs <;> simp

/-- The triangle being subdivided is disjoint from both cycles
(X 1498–1504). -/
theorem patch_away_cycles {n : ℕ} (t : Fin 3) (c : Fin 2) (u : Fin 3) :
    face (n := n) (.inl 51) t ≠ cycle c u := by
  fin_cases t <;> fin_cases c <;> fin_cases u <;> simp [face, cycle, Seed.cycle, tip]
  all_goals split_ifs <;> simp

/-- Every added triangle stays off the separating cycles (X 1498–1504). -/
theorem added_away_cycles {n : ℕ} (j : Fin n) (t : Fin 2)
    (r : Fin 3) (c : Fin 2) (u : Fin 3) :
    face (.inr (j,t)) r ≠ cycle c u := by
  fin_cases t <;> fin_cases r <;> fin_cases c <;> fin_cases u <;>
    simp [face, cycle, Seed.cycle, tip]
  all_goals split_ifs <;> simp

/-- The collar third-vertex condition is preserved at every genus
(X 1498–1504). -/
theorem cycle_third_vertex {n : ℕ} (c : Fin 2) (P : Face n) (r s t : Fin 3)
    (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t)
    (hr : ∃ a, face P r = cycle c a) (hs : ∃ b, face P s = cycle c b) :
    ∀ d u, face P t ≠ cycle d u := by
  cases P with
  | inl P =>
    by_cases h : P = 51
    · subst P
      exact False.elim (hr.elim (fun a ha => patch_away_cycles r c a ha))
    · simpa only [face, ite_eq_right h, cycle, ne_eq, Sum.inl.injEq] using
        Seed.cycle_third_vertex c P r s t hrs hst hrt
          (by simpa only [face, ite_eq_right h, cycle, Sum.inl.injEq] using hr)
          (by simpa only [face, ite_eq_right h, cycle, Sum.inl.injEq] using hs)
  | inr P => exact fun d u => added_away_cycles P.1 P.2 t d u

/-- All vertices along the subdivided disk stay in the companion zone
(X 1500–1512). -/
theorem tip_inZone {n : ℕ} (j : Fin (n + 1)) : inZone (tip j) 2 = true := by
  unfold tip
  split_ifs <;> rfl

/-- Both endpoints of every edge lie in the indicated constituent
(X 1511–1512). -/
theorem edge_inZone {n : ℕ} (e : Edge n) :
    inZone (edge e).1 (edgeZone e) = true ∧ inZone (edge e).2 (edgeZone e) = true := by
  cases e with
  | inl e => exact Seed.edge_inZone e
  | inr e =>
    rcases e with ⟨j,t⟩
    fin_cases t <;> simp [edge, edgeZone, inZone, Seed.inZone, tip]
    split_ifs <;> rfl

/-- Every refined triangle lies in one constituent zone (X 1497–1512). -/
theorem face_inZone {n : ℕ} (P : Face n) : ∃ z, ∀ t, inZone (face P t) z = true := by
  cases P with
  | inl P =>
    by_cases h : P = 51
    · subst P
      refine ⟨2, ?_⟩
      intro t
      fin_cases t <;> simp [face, inZone, Seed.inZone, tip]
      split_ifs <;> rfl
    · simpa only [face, ite_eq_right h, inZone] using Seed.face_inZone P
  | inr P =>
    rcases P with ⟨j,t⟩
    refine ⟨2, ?_⟩
    intro u
    fin_cases t <;> fin_cases u <;> simp [face, inZone, Seed.inZone, tip]
    all_goals split_ifs <;> rfl

/-- Refinement adds no adjacency between old vertices (X 1499–1504). -/
theorem adjacent_old {n : ℕ} (a b : Fin 28) :
    Adjacent (n := n) (.inl a) (.inl b) ↔ Seed.Adjacent a b := by
  simp [Adjacent, Seed.Adjacent, edge, Prod.ext_iff]

/-- The identity and all seven constituent generators remain distinct and
pairwise nonadjacent (X 1499–1508). -/
theorem reserved_separated (n : ℕ) :
    Function.Injective (generatorVertex (n := n)) ∧
    (∀ j, generatorVertex (n := n) j ≠ .inl 0 ∧
      ¬ Adjacent (n := n) (.inl 0) (generatorVertex j)) ∧
    (∀ j k, j ≠ k → ¬ Adjacent (generatorVertex (n := n) j) (generatorVertex k)) := by
  simpa only [generatorVertex, adjacent_old, ne_eq, Sum.inl.injEq, Function.Injective]
    using Seed.reserved_separated

/-- Reserved vertices remain off and nonadjacent to both separating cycles
(X 1499–1508). -/
theorem reserved_away_cycles (n : ℕ) : ∀ c t,
    cycle (n := n) c t ≠ .inl 0 ∧ ¬ Adjacent (n := n) (.inl 0) (cycle c t) ∧
    ∀ j, generatorVertex (n := n) j ≠ cycle c t ∧
      ¬ Adjacent (n := n) (generatorVertex j) (cycle c t) := by
  simpa only [cycle, generatorVertex, adjacent_old, ne_eq, Sum.inl.injEq] using
    Seed.reserved_away_cycles

/-- The separating cycles remain embedded, disjoint and without extra edges
between their vertices (X 1497–1501). -/
theorem cycles (n : ℕ) :
    Function.Injective (fun p : Fin 2 × Fin 3 => cycle (n := n) p.1 p.2) ∧
    (∀ c t u, t ≠ u → Adjacent (cycle (n := n) c t) (cycle c u)) ∧
    (∀ t u, ¬ Adjacent (cycle (n := n) 0 t) (cycle 1 u)) := by
  simpa only [cycle, adjacent_old, Function.Injective, Sum.inl.injEq] using Seed.cycles

/-- The cell counts agree with a genus-`27 + n` planar-graph exterior
(X 1489–1504). -/
theorem cell_counts (n : ℕ) :
    Fintype.card (Vertex n) = genus n + 1 ∧
    Fintype.card (Edge n) = 3 * genus n - 3 ∧
    Fintype.card (Face n) = 2 * genus n - 2 := by
  simp [Vertex, Edge, Face, genus]
  omega

/-- The least target allowed by this triangulation family and the seven
reserved new generators is `max 27 (h + 7)`, for initial genus `h`
(X 1500–1504, 1513–1522). This places no upper bound on `h`. -/
theorem stabilization_genus_iff (h g : ℕ) :
    (∃ n k, genus n = g ∧ h + k = g ∧
      Fintype.card Satellite.BarGenerator ≤ k) ↔ max 27 (h + 7) ≤ g := by
  have hcard : Fintype.card Satellite.BarGenerator = 7 := by decide
  simp only [hcard, genus]
  constructor
  · rintro ⟨n,k,hn,hk,hseven⟩
    omega
  · intro hg
    exact ⟨g - 27, g - h, by omega, by omega, by omega⟩

end ExoticS4.KnotBar.Pants
