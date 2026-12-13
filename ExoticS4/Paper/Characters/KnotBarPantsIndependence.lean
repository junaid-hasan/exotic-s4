module

public import ExoticS4.Paper.Characters.KnotBarMarkingIndependence
public import ExoticS4.Paper.Manifold.KnotBarPantsWords

/-!
# Eigenvalue-ratio independence on the explicit genus-27 knot-bar pants triangulation

Bridges the concrete genus-27 three-zone triangulation `ExoticS4.KnotBar.Pants` (X l.1489–1522)
to `ZonedTriangulation` and `KnotBarMarkingIndependence`:
1. `KnotBar.Pants.zonedTriangulation : ZonedTriangulation` certifies that `ExoticS4.KnotBar.Pants`
   satisfies every combinatorial collar and separation axiom of `ZonedTriangulation` (also
   establishing `Nonempty ZonedTriangulation`).
2. `Characters.independentKnotPantsWords` extracts the 14 constituent words (`free : Fin 4`,
   `link : Fin 6`, `companion : Fin 4`) directly from `knotBarFreeWord` on
   `KnotBar.Pants.zonedTriangulation`.
3. `Characters.independentKnotPantsWords_eq_markingWord` proves that `e.knotPantsWord` on those 14
   words agrees pointwise with `e.group i.castSucc ∘ knotBarMarkingWord`.
4. `Characters.independentKnotPantsWords_independent` proves `CuffEigenvalueRatiosIndependent` on
   all 52 pants faces of both knot bars (`i : Fin 2`) for `(pin₀.transport e.symm).ρ i.castSucc`
   (paper X, Proposition 3.4(2), lines 1595–1618).
-/

@[expose] public section

set_option maxRecDepth 16384

namespace ExoticS4.KnotBar.Pants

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

end ExoticS4.KnotBar.Pants

namespace ExoticS4.Characters

open KnotBar KnotBar.Satellite KnotBar.Pants

private theorem incl_eq_rec {B : BarGroups} {b z₁ z₂ : Fin 3} (h : z₁ = z₂)
    (x : B.piece b z₁) : B.incl b z₂ (h ▸ x) = B.incl b z₁ x := by
  subst h; rfl

/-- Helper extracting a free vertex's constituent piece element into its known zone `z : Fin 3`. -/
noncomputable def extractFreePiece
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin₀)
    (b : Fin 2) (v : Fin 28) (hv : zonedTriangulation.IsFree v) (z : Fin 3)
    (hz : zonedTriangulation.role v = .interior z) :
    (satelliteBarGroups p₁ p₂ hp₁ hp₂).piece b.castSucc z :=
  have heq : (zonedTriangulation.exists_interior_zone_of_isFree hv).choose = z :=
    VertexRole.interior.inj
      ((zonedTriangulation.exists_interior_zone_of_isFree hv).choose_spec.symm.trans hz)
  heq ▸ knotBarFreeWord pin₀ hmer b zonedTriangulation v hv

private theorem incl_extractFreePiece
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin₀)
    (b : Fin 2) (v : Fin 28) (hv : zonedTriangulation.IsFree v) (z : Fin 3)
    (hz : zonedTriangulation.role v = .interior z) :
    (satelliteBarGroups p₁ p₂ hp₁ hp₂).incl b.castSucc z
      (extractFreePiece pin₀ hmer b v hv z hz) =
    knotBarMarkingWord pin₀ hmer b zonedTriangulation v := by
  classical
  simp only [extractFreePiece, knotBarMarkingWord, zonedFullWord, hv, ↓reduceDIte]
  exact incl_eq_rec _ _

/-- Canonical 14-tuple of free-vertex constituent words on the explicit genus-27 knot-bar pants
triangulation `ExoticS4.KnotBar.Pants`, transported across `e : MarkedEquiv`
(paper X, Proposition 3.4(2), lines 1481–1618). -/
noncomputable def independentKnotPantsWords
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}
    (e : BarGroups.MarkedEquiv (satelliteBarGroups p₁ p₂ hp₁ hp₂) B)
    (pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin₀)
    (i : Fin 2) : BarGroups.MarkedEquiv.KnotPantsWords (B := B) i where
  free :=
    ![e.piece i.castSucc 0 (extractFreePiece pin₀ hmer i 1
        ((isFree_iff_not_isFixedBool 1).mpr rfl) 0 rfl),
      e.piece i.castSucc 0 (extractFreePiece pin₀ hmer i 2
        ((isFree_iff_not_isFixedBool 2).mpr rfl) 0 rfl),
      e.piece i.castSucc 0 (extractFreePiece pin₀ hmer i 3
        ((isFree_iff_not_isFixedBool 3).mpr rfl) 0 rfl),
      e.piece i.castSucc 0 (extractFreePiece pin₀ hmer i 19
        ((isFree_iff_not_isFixedBool 19).mpr rfl) 0 rfl)]
  link :=
    ![e.piece i.castSucc 1 (extractFreePiece pin₀ hmer i 7
        ((isFree_iff_not_isFixedBool 7).mpr rfl) 1 rfl),
      e.piece i.castSucc 1 (extractFreePiece pin₀ hmer i 8
        ((isFree_iff_not_isFixedBool 8).mpr rfl) 1 rfl),
      e.piece i.castSucc 1 (extractFreePiece pin₀ hmer i 9
        ((isFree_iff_not_isFixedBool 9).mpr rfl) 1 rfl),
      e.piece i.castSucc 1 (extractFreePiece pin₀ hmer i 10
        ((isFree_iff_not_isFixedBool 10).mpr rfl) 1 rfl),
      e.piece i.castSucc 1 (extractFreePiece pin₀ hmer i 11
        ((isFree_iff_not_isFixedBool 11).mpr rfl) 1 rfl),
      e.piece i.castSucc 1 (extractFreePiece pin₀ hmer i 12
        ((isFree_iff_not_isFixedBool 12).mpr rfl) 1 rfl)]
  companion :=
    ![e.piece i.castSucc 2 (extractFreePiece pin₀ hmer i 16
        ((isFree_iff_not_isFixedBool 16).mpr rfl) 2 rfl),
      e.piece i.castSucc 2 (extractFreePiece pin₀ hmer i 17
        ((isFree_iff_not_isFixedBool 17).mpr rfl) 2 rfl),
      e.piece i.castSucc 2 (extractFreePiece pin₀ hmer i 18
        ((isFree_iff_not_isFixedBool 18).mpr rfl) 2 rfl),
      e.piece i.castSucc 2 (extractFreePiece pin₀ hmer i 20
        ((isFree_iff_not_isFixedBool 20).mpr rfl) 2 rfl)]

/-- Pointwise agreement of `e.knotPantsWord (independentKnotPantsWords ...)` with the transported
canonical word `knotBarMarkingWord` on `KnotBar.Pants.zonedTriangulation`. -/
theorem independentKnotPantsWords_eq_markingWord
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}
    (e : BarGroups.MarkedEquiv (satelliteBarGroups p₁ p₂ hp₁ hp₂) B)
    (pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin₀)
    (i : Fin 2) (v : Fin 28) :
    e.knotPantsWord (independentKnotPantsWords e pin₀ hmer i) v =
      e.group i.castSucc (knotBarMarkingWord pin₀ hmer i zonedTriangulation v) := by
  have hfree (u : Fin 28) (hu : zonedTriangulation.IsFree u) (z : Fin 3)
      (hz : zonedTriangulation.role u = .interior z) :
      B.incl i.castSucc z (e.piece i.castSucc z (extractFreePiece pin₀ hmer i u hu z hz)) =
        e.group i.castSucc (knotBarMarkingWord pin₀ hmer i zonedTriangulation u) := by
    rw [← e.incl_eq, incl_extractFreePiece]
  have hcyc0 (u : Fin 28) (k : ℕ) (hk : zonedTriangulation.role u = .cycle 0 (k : ℤ)) :
      (B.selfA i.castSucc * B.selfB i.castSucc) ^ k =
        e.group i.castSucc (knotBarMarkingWord pin₀ hmer i zonedTriangulation u) := by
    have hfix : zonedTriangulation.IsFixed u := Or.inr ⟨0, k, hk⟩
    rw [knotBarMarkingWord, zonedFullWord_of_isFixed _ _ _ hfix, zonedFixedWord_cycle _ _ hk]
    simp [knotCycleMeridian, e.selfA_eq, e.selfB_eq]
  have hcyc1 (u : Fin 28) (k : ℕ) (hk : zonedTriangulation.role u = .cycle 1 (k : ℤ)) :
      B.gluingMeridian i ^ k =
        e.group i.castSucc (knotBarMarkingWord pin₀ hmer i zonedTriangulation u) := by
    have hfix : zonedTriangulation.IsFixed u := Or.inr ⟨1, k, hk⟩
    rw [knotBarMarkingWord, zonedFullWord_of_isFixed _ _ _ hfix, zonedFixedWord_cycle _ _ hk]
    simp [knotCycleMeridian, e.meridian_eq]
  have hgen (j : BarGenerator) :
      e.knotGenerator i j =
        e.group i.castSucc
          (knotBarMarkingWord pin₀ hmer i zonedTriangulation (generatorVertex j)) := by
    rw [show generatorVertex j = zonedTriangulation.generatorVertex j from rfl,
      knotBarMarkingWord_generator]; rfl
  fin_cases v <;>
    dsimp only [BarGroups.MarkedEquiv.knotPantsWord, independentKnotPantsWords, Matrix.vecCons]
  · change 1 = e.group i.castSucc (knotBarMarkingWord pin₀ hmer i zonedTriangulation 0)
    rw [knotBarMarkingWord_zero, map_one]
  · exact hfree 1 ((isFree_iff_not_isFixedBool 1).mpr rfl) 0 rfl
  · exact hfree 2 ((isFree_iff_not_isFixedBool 2).mpr rfl) 0 rfl
  · exact hfree 3 ((isFree_iff_not_isFixedBool 3).mpr rfl) 0 rfl
  · exact hcyc0 4 1 rfl
  · exact hcyc0 5 2 rfl
  · exact hcyc0 6 3 rfl
  · exact hfree 7 ((isFree_iff_not_isFixedBool 7).mpr rfl) 1 rfl
  · exact hfree 8 ((isFree_iff_not_isFixedBool 8).mpr rfl) 1 rfl
  · exact hfree 9 ((isFree_iff_not_isFixedBool 9).mpr rfl) 1 rfl
  · exact hfree 10 ((isFree_iff_not_isFixedBool 10).mpr rfl) 1 rfl
  · exact hfree 11 ((isFree_iff_not_isFixedBool 11).mpr rfl) 1 rfl
  · exact hfree 12 ((isFree_iff_not_isFixedBool 12).mpr rfl) 1 rfl
  · exact hcyc1 13 1 rfl
  · exact hcyc1 14 2 rfl
  · exact hcyc1 15 3 rfl
  · exact hfree 16 ((isFree_iff_not_isFixedBool 16).mpr rfl) 2 rfl
  · exact hfree 17 ((isFree_iff_not_isFixedBool 17).mpr rfl) 2 rfl
  · exact hfree 18 ((isFree_iff_not_isFixedBool 18).mpr rfl) 2 rfl
  · exact hfree 19 ((isFree_iff_not_isFixedBool 19).mpr rfl) 0 rfl
  · exact hfree 20 ((isFree_iff_not_isFixedBool 20).mpr rfl) 2 rfl
  · exact hgen (.inl 0)
  · exact hgen (.inl 1)
  · exact hgen (.inr (.inl 0))
  · exact hgen (.inr (.inl 1))
  · exact hgen (.inr (.inl 2))
  · exact hgen (.inr (.inr 0))
  · exact hgen (.inr (.inr 1))

/-- Eigenvalue-ratio multiplicative independence on all 52 pants faces of the explicit genus-27
knot-bar triangulation for `independentKnotPantsWords` (paper X, Proposition 3.4(2),
lines 1595–1618). -/
theorem independentKnotPantsWords_independent
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}
    (e : BarGroups.MarkedEquiv (satelliteBarGroups p₁ p₂ hp₁ hp₂) B)
    (pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin₀)
    (i : Fin 2) (P : Fin 52) :
    CuffEigenvalueRatiosIndependent (fun t : Fin 3 =>
      (pin₀.transport e.symm).ρ i.castSucc
        (e.knotPantsWord (independentKnotPantsWords e pin₀ hmer i)
            (Pants.edge (Pants.pants P t)).1 *
          (e.knotPantsWord (independentKnotPantsWords e pin₀ hmer i)
            (Pants.edge (Pants.pants P t)).2)⁻¹)) := by
  have heq : (fun t : Fin 3 =>
      (pin₀.transport e.symm).ρ i.castSucc
        (e.knotPantsWord (independentKnotPantsWords e pin₀ hmer i)
            (Pants.edge (Pants.pants P t)).1 *
          (e.knotPantsWord (independentKnotPantsWords e pin₀ hmer i)
            (Pants.edge (Pants.pants P t)).2)⁻¹)) =
      (fun t : Fin 3 =>
        pin₀.ρ i.castSucc
          (knotBarMarkingWord pin₀ hmer i zonedTriangulation
              (zonedTriangulation.edge (zonedTriangulation.pants P t)).1 *
            (knotBarMarkingWord pin₀ hmer i zonedTriangulation
              (zonedTriangulation.edge (zonedTriangulation.pants P t)).2)⁻¹)) := by
    funext t
    rw [independentKnotPantsWords_eq_markingWord, independentKnotPantsWords_eq_markingWord,
      ← map_inv, ← map_mul]
    change pin₀.ρ i.castSucc ((e.group i.castSucc).symm (e.group i.castSucc _)) = _
    rw [MulEquiv.symm_apply_apply]; rfl
  rw [heq]
  exact knotBarMarkingWord_independent pin₀ hmer i zonedTriangulation P

end ExoticS4.Characters
