module

public import ExoticS4.Paper.Manifold.SatelliteBarGenerators
public import Mathlib.Data.Sym.Sym2

/-!
# Combinatorial zoned sphere triangulations for knot-bar narrow markings

Paper X (lines 1481–1522) marks a knot bar `H i` (`i ∈ {0, 1}`) using a triangulated 2-sphere
divided by two disjoint simple cycles into three open zones corresponding to the three constituent
pieces of the satellite knot bar:
- zone `0`: the free pair `F(a, b)`,
- zone `1`: the link complement (sharing meridian `a b` with zone `0` and `gluingMeridian` with
  zone `2`),
- zone `2`: the companion knot complement.

`ZonedTriangulation` isolates the purely combinatorial triangulation and vertex-role data consumed
by the algebraic word-construction and eigenvalue-independence theorem in
`KnotBarMarkingIndependence.lean`. Every field is used either directly in `PlacedBarPantsMarking`
or in the simultaneous projective prescription argument (X 1523–1618).
-/

@[expose] public section

namespace ExoticS4.KnotBar.Satellite

/-- The constituent zone (`0` free pair, `1` link, `2` companion) containing each of the seven
satellite bar generators (X 1505–1512). -/
def BarGenerator.zone : BarGenerator → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- The zone role of a vertex in the zoned sphere triangulation (X 1489–1511):
either an interior vertex of one of the three zones `0, 1, 2`, or a vertex on one of the two
separating cycles (`0` for `a b` between zones `0` and `1`; `1` for `gluingMeridian` between zones
`1` and `2`) carrying an integer meridian exponent. -/
inductive VertexRole where
  | interior (zone : Fin 3)
  | cycle (c : Fin 2) (power : ℤ)
  deriving DecidableEq

/-- Compatibility of a vertex role with the zone `z : Fin 3` of an incident triangle face. -/
def VertexRole.compatZone : VertexRole → Fin 3 → Prop
  | .interior z', z => z' = z
  | .cycle c _, z => if c = 0 then z = 0 ∨ z = 1 else z = 1 ∨ z = 2

/-- Combinatorial zoned sphere triangulation of genus `g ≥ 2` for a satellite knot bar
(paper X, lines 1489–1522). -/
structure ZonedTriangulation where
  /-- Genus `g ≥ 2` of the dual Heegaard surface (giving `g + 1` vertices, `3g - 3` edges, and
  `2g - 2` triangles). -/
  genus : ℕ
  two_le_genus : 2 ≤ genus
  /-- Endpoints of each triangulation edge. -/
  edge : Fin (3 * genus - 3) → Fin (genus + 1) × Fin (genus + 1)
  /-- Three boundary edges of each triangle face. -/
  pants : Fin (2 * genus - 2) → Fin 3 → Fin (3 * genus - 3)
  /-- Each face is bounded by a triangle on three distinct vertices. -/
  triangle : ∀ P, ∃ a b c : Fin (genus + 1), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    s((edge (pants P 0)).1, (edge (pants P 0)).2) = s(a, b) ∧
    s((edge (pants P 1)).1, (edge (pants P 1)).2) = s(b, c) ∧
    s((edge (pants P 2)).1, (edge (pants P 2)).2) = s(a, c)
  /-- Each edge is incident to exactly two triangle faces. -/
  two_faces : ∀ e, (Finset.univ.filter fun P => ∃ t, pants P t = e).card = 2
  /-- Role of each vertex (interior in zone `0, 1, 2`, or cycle `0, 1` with integer exponent). -/
  role : Fin (genus + 1) → VertexRole
  /-- Reserved interior vertices carrying the seven `BarGenerator` words. -/
  generatorVertex : BarGenerator → Fin (genus + 1)
  generatorVertex_injective : Function.Injective generatorVertex
  generatorVertex_ne_zero : ∀ j, generatorVertex j ≠ 0
  generatorVertex_role : ∀ j, role (generatorVertex j) = .interior j.zone
  /-- The base vertex `0` (assigned `1`) lies in the interior of some zone. -/
  zero_role : ∃ z : Fin 3, role 0 = .interior z
  /-- The zone (`0` free pair, `1` link, `2` companion) containing each triangle face. -/
  faceZone : Fin (2 * genus - 2) → Fin 3
  /-- Every vertex of a triangle in zone `z` is compatible with zone `z`. -/
  vertex_compat_face : ∀ P t,
    (role (edge (pants P t)).1).compatZone (faceZone P) ∧
    (role (edge (pants P t)).2).compatZone (faceZone P)
  /-- Fixed vertices (base vertex `0`, reserved generator vertices, and cycle vertices) are
  adjacent only along edges of the same separating cycle, with distinct integer exponents
  (X 1495–1512). -/
  fixed_edge_same_cycle : ∀ e,
    ((edge e).1 = 0 ∨ (∃ j, generatorVertex j = (edge e).1) ∨
      ∃ c k, role (edge e).1 = .cycle c k) →
    ((edge e).2 = 0 ∨ (∃ j, generatorVertex j = (edge e).2) ∨
      ∃ c k, role (edge e).2 = .cycle c k) →
    ∃ c k₁ k₂, role (edge e).1 = .cycle c k₁ ∧ role (edge e).2 = .cycle c k₂ ∧ k₁ ≠ k₂
  /-- Every triangle has at least one unreserved interior vertex (collar condition, X 1495–1502). -/
  triangle_has_free_vertex : ∀ P, ∃ t,
    (¬ ((edge (pants P t)).1 = 0 ∨ (∃ j, generatorVertex j = (edge (pants P t)).1) ∨
      ∃ c k, role (edge (pants P t)).1 = .cycle c k)) ∨
    (¬ ((edge (pants P t)).2 = 0 ∨ (∃ j, generatorVertex j = (edge (pants P t)).2) ∨
      ∃ c k, role (edge (pants P t)).2 = .cycle c k))

namespace ZonedTriangulation

/-- A vertex is reserved if it is `0` or one of the seven `BarGenerator` vertices. -/
def IsReserved (T : ZonedTriangulation) (v : Fin (T.genus + 1)) : Prop :=
  v = 0 ∨ ∃ j : BarGenerator, T.generatorVertex j = v

/-- A vertex is fixed if it is reserved (`0` or a `BarGenerator`) or lies on a separating cycle. -/
def IsFixed (T : ZonedTriangulation) (v : Fin (T.genus + 1)) : Prop :=
  T.IsReserved v ∨ ∃ c k, T.role v = .cycle c k

/-- A vertex is free (unreserved interior) if it is not fixed. -/
def IsFree (T : ZonedTriangulation) (v : Fin (T.genus + 1)) : Prop :=
  ¬ T.IsFixed v

theorem isFixed_iff (T : ZonedTriangulation) (v : Fin (T.genus + 1)) :
    T.IsFixed v ↔
      v = 0 ∨ (∃ j, T.generatorVertex j = v) ∨ ∃ c k, T.role v = .cycle c k := by
  simp [IsFixed, IsReserved, or_assoc]

/-- Every free vertex has an interior role in some zone `z : Fin 3`. -/
theorem exists_interior_zone_of_isFree (T : ZonedTriangulation) {v : Fin (T.genus + 1)}
    (hv : T.IsFree v) : ∃ z : Fin 3, T.role v = .interior z := by
  cases h : T.role v with
  | interior z => exact ⟨z, rfl⟩
  | cycle c k => exact (hv (Or.inr ⟨c, k, h⟩)).elim

/-- Every edge belongs to at least one triangle face. -/
theorem exists_face_of_edge (T : ZonedTriangulation) (e : Fin (3 * T.genus - 3)) :
    ∃ (P : Fin (2 * T.genus - 2)) (t : Fin 3), T.pants P t = e := by
  have hpos : 0 < (Finset.univ.filter fun P => ∃ t, T.pants P t = e).card := by
    rw [T.two_faces e]; decide
  obtain ⟨P, hP⟩ := Finset.card_pos.mp hpos
  obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hP).2
  exact ⟨P, t, ht⟩

/-- Endpoints of every triangulation edge are distinct. -/
theorem edge_fst_ne_snd (T : ZonedTriangulation) (e : Fin (3 * T.genus - 3)) :
    (T.edge e).1 ≠ (T.edge e).2 := by
  obtain ⟨P, t, rfl⟩ := T.exists_face_of_edge e
  obtain ⟨a, b, c, hab, hbc, hac, h0, h1, h2⟩ := T.triangle P
  intro heq
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
  · rw [heq, Sym2.eq_iff] at h0; rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab rfl
  · rw [heq, Sym2.eq_iff] at h1; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hbc rfl
  · rw [heq, Sym2.eq_iff] at h2; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hac rfl

/-- An edge is a cycle edge iff both of its endpoints are fixed (hence lie on the same separating
cycle with distinct integer exponents). -/
def IsCycleEdge (T : ZonedTriangulation) (e : Fin (3 * T.genus - 3)) : Prop :=
  T.IsFixed (T.edge e).1 ∧ T.IsFixed (T.edge e).2

/-- Every cycle edge joins two vertices of the same cycle with distinct integer exponents. -/
theorem isCycleEdge_spec (T : ZonedTriangulation) {e : Fin (3 * T.genus - 3)}
    (he : T.IsCycleEdge e) :
    ∃ c k₁ k₂, T.role (T.edge e).1 = .cycle c k₁ ∧ T.role (T.edge e).2 = .cycle c k₂ ∧ k₁ ≠ k₂ :=
  T.fixed_edge_same_cycle e ((T.isFixed_iff _).mp he.1) ((T.isFixed_iff _).mp he.2)

/-- Maximum exponent difference `|k₁ - k₂|` across all pairs of cycle vertices. -/
def cyclePowerDiff (T : ZonedTriangulation) (u v : Fin (T.genus + 1)) : ℕ :=
  match T.role u, T.role v with
  | .cycle _ k₁, .cycle _ k₂ => (k₁ - k₂).natAbs
  | _, _ => 0

/-- Uniform upper bound on `|k₁ - k₂|` for all cycle edges of `T`. -/
def maxCyclePowerDiff (T : ZonedTriangulation) : ℕ :=
  (Finset.univ : Finset (Fin (T.genus + 1) × Fin (T.genus + 1))).sup
    fun uv => T.cyclePowerDiff uv.1 uv.2

theorem natAbs_sub_le_maxCyclePowerDiff (T : ZonedTriangulation) {u v : Fin (T.genus + 1)}
    {c₁ c₂ : Fin 2} {k₁ k₂ : ℤ} (hu : T.role u = .cycle c₁ k₁) (hv : T.role v = .cycle c₂ k₂) :
    (k₁ - k₂).natAbs ≤ T.maxCyclePowerDiff := by
  have hle : T.cyclePowerDiff u v ≤ T.maxCyclePowerDiff :=
    Finset.le_sup (f := fun uv : Fin (T.genus + 1) × Fin (T.genus + 1) =>
      T.cyclePowerDiff uv.1 uv.2) (Finset.mem_univ (u, v))
  simpa [cyclePowerDiff, hu, hv] using hle

/-- Every triangle has at most one cycle edge (since it has at least one free vertex). -/
theorem not_both_cycleEdge_of_triangle (T : ZonedTriangulation) (P : Fin (2 * T.genus - 2))
    {t₁ t₂ : Fin 3} (hne : t₁ ≠ t₂) :
    ¬ (T.IsCycleEdge (T.pants P t₁) ∧ T.IsCycleEdge (T.pants P t₂)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨a, b, c, hab, hbc, hac, he0, he1, he2⟩ := T.triangle P
  have hfix_pair : ∀ t, T.IsCycleEdge (T.pants P t) →
      ∀ v, v ∈ s((T.edge (T.pants P t)).1, (T.edge (T.pants P t)).2) → T.IsFixed v := by
    intro t ht v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ht.1
    · exact ht.2
  have hfixed_all : T.IsFixed a ∧ T.IsFixed b ∧ T.IsFixed c := by
    have hf1 := hfix_pair t₁ h1
    have hf2 := hfix_pair t₂ h2
    rcases (show t₁ = 0 ∨ t₁ = 1 ∨ t₁ = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show t₂ = 0 ∨ t₂ = 1 ∨ t₂ = 2 by omega) with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact ⟨hf1 a (he0 ▸ Sym2.mem_mk_left _ _), hf1 b (he0 ▸ Sym2.mem_mk_right _ _),
        hf2 c (he1 ▸ Sym2.mem_mk_right _ _)⟩
    · exact ⟨hf1 a (he0 ▸ Sym2.mem_mk_left _ _), hf1 b (he0 ▸ Sym2.mem_mk_right _ _),
        hf2 c (he2 ▸ Sym2.mem_mk_right _ _)⟩
    · exact ⟨hf2 a (he0 ▸ Sym2.mem_mk_left _ _), hf1 b (he1 ▸ Sym2.mem_mk_left _ _),
        hf1 c (he1 ▸ Sym2.mem_mk_right _ _)⟩
    · exact absurd rfl hne
    · exact ⟨hf2 a (he2 ▸ Sym2.mem_mk_left _ _), hf1 b (he1 ▸ Sym2.mem_mk_left _ _),
        hf1 c (he1 ▸ Sym2.mem_mk_right _ _)⟩
    · exact ⟨hf1 a (he2 ▸ Sym2.mem_mk_left _ _), hf2 b (he0 ▸ Sym2.mem_mk_right _ _),
        hf1 c (he2 ▸ Sym2.mem_mk_right _ _)⟩
    · exact ⟨hf1 a (he2 ▸ Sym2.mem_mk_left _ _), hf2 b (he1 ▸ Sym2.mem_mk_left _ _),
        hf1 c (he2 ▸ Sym2.mem_mk_right _ _)⟩
    · exact absurd rfl hne
  obtain ⟨t, ht⟩ := T.triangle_has_free_vertex P
  have hfixed_t : T.IsFixed (T.edge (T.pants P t)).1 ∧ T.IsFixed (T.edge (T.pants P t)).2 := by
    have hmem : ∀ v, v ∈ s((T.edge (T.pants P t)).1, (T.edge (T.pants P t)).2) → T.IsFixed v := by
      intro v hv
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · rw [he0, Sym2.mem_iff] at hv
        exact hv.elim (fun h => h ▸ hfixed_all.1) (fun h => h ▸ hfixed_all.2.1)
      · rw [he1, Sym2.mem_iff] at hv
        exact hv.elim (fun h => h ▸ hfixed_all.2.1) (fun h => h ▸ hfixed_all.2.2)
      · rw [he2, Sym2.mem_iff] at hv
        exact hv.elim (fun h => h ▸ hfixed_all.1) (fun h => h ▸ hfixed_all.2.2)
    exact ⟨hmem _ (Sym2.mem_mk_left _ _), hmem _ (Sym2.mem_mk_right _ _)⟩
  rcases ht with hnf | hnf
  · exact hnf ((T.isFixed_iff _).mp hfixed_t.1)
  · exact hnf ((T.isFixed_iff _).mp hfixed_t.2)

end ZonedTriangulation

/-! ### Combinatorial word assembly and narrowness on a `ZonedTriangulation` -/

/-- The group element of separating cycle `c : Fin 2` on knot bar `b : Fin 2`:
`selfA * selfB` for `c = 0` and `gluingMeridian` for `c = 1`. -/
def knotCycleMeridian {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} (b c : Fin 2) :
    (satelliteBarGroups p₁ p₂ hp₁ hp₂).H b.castSucc :=
  if c = 0 then
    (satelliteBarGroups p₁ p₂ hp₁ hp₂).selfA b.castSucc *
      (satelliteBarGroups p₁ p₂ hp₁ hp₂).selfB b.castSucc
  else
    (satelliteBarGroups p₁ p₂ hp₁ hp₂).gluingMeridian b

/-- Fixed vertex word assignment for `0`, the seven `BarGenerator` vertices, and cycle vertices
(free vertices get placeholder `1`, overridden in `zonedFullWord`). -/
noncomputable def zonedFixedWord {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (T : ZonedTriangulation) (b : Fin 2) (v : Fin (T.genus + 1)) :
    (satelliteBarGroups p₁ p₂ hp₁ hp₂).H b.castSucc := by
  classical
  by_cases h0 : v = 0
  · exact 1
  · by_cases hg : ∃ j : BarGenerator, T.generatorVertex j = v
    · exact knotBarGenerator p₁ p₂ b hg.choose
    · exact match T.role v with
      | .interior _ => 1
      | .cycle c k => (knotCycleMeridian (hp₁ := hp₁) (hp₂ := hp₂) b c) ^ k

theorem zonedFixedWord_zero {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (T : ZonedTriangulation) (b : Fin 2) :
    zonedFixedWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b 0 = 1 := by
  simp [zonedFixedWord]

theorem zonedFixedWord_generator {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (T : ZonedTriangulation) (b : Fin 2) (j : BarGenerator) :
    zonedFixedWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b
        (T.generatorVertex j) = knotBarGenerator p₁ p₂ b j := by
  classical
  have hne : T.generatorVertex j ≠ 0 := T.generatorVertex_ne_zero j
  have hex : ∃ j' : BarGenerator, T.generatorVertex j' = T.generatorVertex j := ⟨j, rfl⟩
  simp only [zonedFixedWord, hne, ↓reduceDIte, hex]
  congr 1
  exact T.generatorVertex_injective hex.choose_spec

theorem zonedFixedWord_cycle {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (T : ZonedTriangulation) (b : Fin 2) {v : Fin (T.genus + 1)} {c : Fin 2} {k : ℤ}
    (hv : T.role v = .cycle c k) :
    zonedFixedWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b v =
      (knotCycleMeridian (hp₁ := hp₁) (hp₂ := hp₂) b c) ^ k := by
  classical
  have hne0 : v ≠ 0 := by
    intro h0; subst h0
    obtain ⟨z, hz⟩ := T.zero_role
    rw [hz] at hv; exact VertexRole.noConfusion hv
  have hng : ¬ ∃ j : BarGenerator, T.generatorVertex j = v := by
    rintro ⟨j, rfl⟩
    have hj := T.generatorVertex_role j
    rw [hj] at hv; exact VertexRole.noConfusion hv
  simp [zonedFixedWord, hne0, hng, hv]

private theorem knotBarGenerator_mem_incl_range {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (b : Fin 2) (j : BarGenerator) :
    knotBarGenerator p₁ p₂ b j ∈
      ((satelliteBarGroups p₁ p₂ hp₁ hp₂).incl b.castSucc j.zone).range := by
  fin_cases b <;> rcases j with i | (i | i)
  · exact ⟨FreeGroup.of i, rfl⟩
  · exact ⟨PresentedGroup.of i, rfl⟩
  · exact ⟨PresentedGroup.of i, rfl⟩
  · exact ⟨FreeGroup.of i, rfl⟩
  · exact ⟨PresentedGroup.of i, rfl⟩
  · exact ⟨PresentedGroup.of i, rfl⟩

private theorem knotCycleMeridian_mem_incl_range {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (b c : Fin 2) {z : Fin 3} (hz : (VertexRole.cycle c 0).compatZone z) :
    knotCycleMeridian (hp₁ := hp₁) (hp₂ := hp₂) b c ∈
      ((satelliteBarGroups p₁ p₂ hp₁ hp₂).incl b.castSucc z).range := by
  let B := satelliteBarGroups p₁ p₂ hp₁ hp₂
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · simp only [VertexRole.compatZone, ↓reduceIte] at hz
    simp only [knotCycleMeridian, ↓reduceIte]
    rcases hz with rfl | rfl
    · obtain ⟨⟨a, ha⟩, ⟨b', hb'⟩⟩ := B.self_mem b.castSucc
      exact ⟨a * b', by rw [map_mul, ha, hb']⟩
    · exact B.meridian_mem b.castSucc (by fin_cases b <;> decide)
  · simp only [VertexRole.compatZone, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hz
    simp only [knotCycleMeridian, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    obtain ⟨h1, h2⟩ := B.gluingMeridian_mem b
    rcases hz with rfl | rfl
    · exact h1
    · exact h2

/-- Assemble a full vertex word assignment from free-vertex zone words `freeWord`. -/
noncomputable def zonedFullWord {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (T : ZonedTriangulation) (b : Fin 2)
    (freeWord : ∀ (v : Fin (T.genus + 1)) (hv : T.IsFree v),
      (satelliteBarGroups p₁ p₂ hp₁ hp₂).piece b.castSucc
        (T.exists_interior_zone_of_isFree hv).choose) :
    Fin (T.genus + 1) → (satelliteBarGroups p₁ p₂ hp₁ hp₂).H b.castSucc := fun v =>
  letI := Classical.dec (T.IsFree v)
  if hv : T.IsFree v then
    (satelliteBarGroups p₁ p₂ hp₁ hp₂).incl b.castSucc
      (T.exists_interior_zone_of_isFree hv).choose (freeWord v hv)
  else
    zonedFixedWord T b v

theorem zonedFullWord_of_isFixed {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (T : ZonedTriangulation) (b : Fin 2) (freeWord) {v : Fin (T.genus + 1)} (hv : T.IsFixed v) :
    zonedFullWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b freeWord v =
      zonedFixedWord T b v := by
  classical
  have hnf : ¬ T.IsFree v := not_not.mpr hv
  simp [zonedFullWord, hnf]

theorem zonedFullWord_zero {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (T : ZonedTriangulation) (b : Fin 2) (freeWord) :
    zonedFullWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b freeWord 0 = 1 := by
  rw [zonedFullWord_of_isFixed T b freeWord (Or.inl (Or.inl rfl)), zonedFixedWord_zero]

theorem zonedFullWord_generator {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (T : ZonedTriangulation) (b : Fin 2) (freeWord) (j : BarGenerator) :
    zonedFullWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b freeWord
      (T.generatorVertex j) = knotBarGenerator p₁ p₂ b j := by
  rw [zonedFullWord_of_isFixed T b freeWord (Or.inl (Or.inr ⟨j, rfl⟩)), zonedFixedWord_generator]

theorem zonedFullWord_generates {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (T : ZonedTriangulation) (b : Fin 2) (freeWord) :
    Subgroup.closure
      (Set.range (zonedFullWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b freeWord)) =
        ⊤ := by
  let gen : BarGenerator → (satelliteBarGroups p₁ p₂ hp₁ hp₂).H b.castSucc :=
    knotBarGenerator p₁ p₂ b
  have htop : Subgroup.closure (Set.range gen) = ⊤ := knotBarGenerator_generates p₁ p₂ b
  rw [eq_top_iff, ← htop, Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  exact Subgroup.subset_closure ⟨T.generatorVertex j, zonedFullWord_generator T b freeWord j⟩

theorem zonedFullWord_narrow {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (T : ZonedTriangulation) (b : Fin 2) (freeWord) (e : Fin (3 * T.genus - 3)) :
    ∃ j : Fin 3,
      zonedFullWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b freeWord (T.edge e).1 *
      (zonedFullWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b freeWord (T.edge e).2)⁻¹ ∈
        ((satelliteBarGroups p₁ p₂ hp₁ hp₂).incl b.castSucc j).range := by
  obtain ⟨P, t, rfl⟩ := T.exists_face_of_edge e
  refine ⟨T.faceZone P, ?_⟩
  have hmem : ∀ v : Fin (T.genus + 1), (T.role v).compatZone (T.faceZone P) →
      zonedFullWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b freeWord v ∈
        ((satelliteBarGroups p₁ p₂ hp₁ hp₂).incl b.castSucc (T.faceZone P)).range := by
    intro v hv_compat
    by_cases hf : T.IsFree v
    · classical
      simp only [zonedFullWord, hf, ↓reduceDIte]
      have hz : (T.exists_interior_zone_of_isFree hf).choose = T.faceZone P := by
        have hrole := (T.exists_interior_zone_of_isFree hf).choose_spec
        rw [hrole] at hv_compat
        exact hv_compat
      rw [← hz]
      exact ⟨_, rfl⟩
    · have hfix : T.IsFixed v := not_not.mp hf
      rw [zonedFullWord_of_isFixed T b freeWord hfix]
      rcases (T.isFixed_iff v).mp hfix with rfl | ⟨j, rfl⟩ | ⟨c, k, hrole⟩
      · rw [zonedFixedWord_zero]; exact Subgroup.one_mem _
      · rw [zonedFixedWord_generator]
        have hz : j.zone = T.faceZone P := by
          rw [T.generatorVertex_role j] at hv_compat; exact hv_compat
        rw [← hz]
        exact knotBarGenerator_mem_incl_range b j
      · rw [zonedFixedWord_cycle T b hrole]
        have hc : (VertexRole.cycle c 0).compatZone (T.faceZone P) := by
          rw [hrole] at hv_compat; exact hv_compat
        exact Subgroup.zpow_mem _ (knotCycleMeridian_mem_incl_range b c hc) k
  exact Subgroup.mul_mem _ (hmem _ (T.vertex_compat_face P t).1)
    (Subgroup.inv_mem _ (hmem _ (T.vertex_compat_face P t).2))

end ExoticS4.KnotBar.Satellite
