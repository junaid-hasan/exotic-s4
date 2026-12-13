module

public import ExoticS4.Paper.Characters.KnotBarMarkingIndependence
public import ExoticS4.Paper.Manifold.KnotBarPantsWords
public import ExoticS4.Paper.Manifold.KnotBarPantsZoned

/-! # Independent knot-bar words at arbitrary larger genus

Extract all fourteen original and every added interior word from the canonical
independent assignment on the refined zoned triangulation (X 1500–1512,
1595–1618). This identifies the word prescription with the independence
construction without imposing a bound on the initial splitting genus.
-/

@[expose] public section

set_option maxRecDepth 16384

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
    (n : ℕ) (b : Fin 2) (v : Vertex n)
    (hv : (zonedTriangulation n).IsFree (vertexEquiv n v)) (z : Fin 3)
    (hz : (zonedTriangulation n).role (vertexEquiv n v) = .interior z) :
    (satelliteBarGroups p₁ p₂ hp₁ hp₂).piece b.castSucc z :=
  have heq : ((zonedTriangulation n).exists_interior_zone_of_isFree hv).choose = z :=
    VertexRole.interior.inj
      (((zonedTriangulation n).exists_interior_zone_of_isFree hv).choose_spec.symm.trans hz)
  heq ▸ knotBarFreeWord pin₀ hmer b (zonedTriangulation n) (vertexEquiv n v) hv

private theorem incl_extractFreePiece
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin₀)
    (n : ℕ) (b : Fin 2) (v : Vertex n)
    (hv : (zonedTriangulation n).IsFree (vertexEquiv n v)) (z : Fin 3)
    (hz : (zonedTriangulation n).role (vertexEquiv n v) = .interior z) :
    (satelliteBarGroups p₁ p₂ hp₁ hp₂).incl b.castSucc z
      (extractFreePiece pin₀ hmer n b v hv z hz) =
    knotBarMarkingWord pin₀ hmer b (zonedTriangulation n) (vertexEquiv n v) := by
  classical
  simp only [extractFreePiece, knotBarMarkingWord, zonedFullWord, hv, ↓reduceDIte]
  exact incl_eq_rec _ _

/-- Canonical constituent words at all unrestricted vertices on a refined knot-bar pants
triangulation `ExoticS4.KnotBar.Pants`, transported across `e : MarkedEquiv`
(paper X, Proposition 3.4(2), lines 1481–1618). -/
noncomputable def independentKnotPantsWords
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}
    (e : BarGroups.MarkedEquiv (satelliteBarGroups p₁ p₂ hp₁ hp₂) B)
    (pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin₀)
    (n : ℕ) (i : Fin 2) : BarGroups.MarkedEquiv.KnotPantsWords (B := B) n i where
  initial := {
    free :=
      ![e.piece i.castSucc 0 (extractFreePiece pin₀ hmer n i (.inl 1)
          ((isFree_iff_not_isFixedBool n (.inl 1)).mpr rfl) 0 rfl),
        e.piece i.castSucc 0 (extractFreePiece pin₀ hmer n i (.inl 2)
          ((isFree_iff_not_isFixedBool n (.inl 2)).mpr rfl) 0 rfl),
        e.piece i.castSucc 0 (extractFreePiece pin₀ hmer n i (.inl 3)
          ((isFree_iff_not_isFixedBool n (.inl 3)).mpr rfl) 0 rfl),
        e.piece i.castSucc 0 (extractFreePiece pin₀ hmer n i (.inl 19)
          ((isFree_iff_not_isFixedBool n (.inl 19)).mpr rfl) 0 rfl)]
    link :=
      ![e.piece i.castSucc 1 (extractFreePiece pin₀ hmer n i (.inl 7)
          ((isFree_iff_not_isFixedBool n (.inl 7)).mpr rfl) 1 rfl),
        e.piece i.castSucc 1 (extractFreePiece pin₀ hmer n i (.inl 8)
          ((isFree_iff_not_isFixedBool n (.inl 8)).mpr rfl) 1 rfl),
        e.piece i.castSucc 1 (extractFreePiece pin₀ hmer n i (.inl 9)
          ((isFree_iff_not_isFixedBool n (.inl 9)).mpr rfl) 1 rfl),
        e.piece i.castSucc 1 (extractFreePiece pin₀ hmer n i (.inl 10)
          ((isFree_iff_not_isFixedBool n (.inl 10)).mpr rfl) 1 rfl),
        e.piece i.castSucc 1 (extractFreePiece pin₀ hmer n i (.inl 11)
          ((isFree_iff_not_isFixedBool n (.inl 11)).mpr rfl) 1 rfl),
        e.piece i.castSucc 1 (extractFreePiece pin₀ hmer n i (.inl 12)
          ((isFree_iff_not_isFixedBool n (.inl 12)).mpr rfl) 1 rfl)]
    companion :=
      ![e.piece i.castSucc 2 (extractFreePiece pin₀ hmer n i (.inl 16)
          ((isFree_iff_not_isFixedBool n (.inl 16)).mpr rfl) 2 rfl),
        e.piece i.castSucc 2 (extractFreePiece pin₀ hmer n i (.inl 17)
          ((isFree_iff_not_isFixedBool n (.inl 17)).mpr rfl) 2 rfl),
        e.piece i.castSucc 2 (extractFreePiece pin₀ hmer n i (.inl 18)
          ((isFree_iff_not_isFixedBool n (.inl 18)).mpr rfl) 2 rfl),
        e.piece i.castSucc 2 (extractFreePiece pin₀ hmer n i (.inl 20)
          ((isFree_iff_not_isFixedBool n (.inl 20)).mpr rfl) 2 rfl)]
  }
  additional j := e.piece i.castSucc 2 (extractFreePiece pin₀ hmer n i (.inr j)
    ((isFree_iff_not_isFixedBool n (.inr j)).mpr rfl) 2
      (by simp [zonedTriangulation, vertexRole]))

/-- Pointwise agreement of `e.knotPantsWord (independentKnotPantsWords ...)` with the transported
canonical word `knotBarMarkingWord` on the refined triangulation. -/
theorem independentKnotPantsWords_eq_markingWord
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}
    (e : BarGroups.MarkedEquiv (satelliteBarGroups p₁ p₂ hp₁ hp₂) B)
    (pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin₀)
    (n : ℕ) (i : Fin 2) (v : Vertex n) :
    e.knotPantsWord (independentKnotPantsWords e pin₀ hmer n i) v =
      e.group i.castSucc
        (knotBarMarkingWord pin₀ hmer i (zonedTriangulation n) (vertexEquiv n v)) := by
  have hfree (u : Vertex n) (hu : (zonedTriangulation n).IsFree (vertexEquiv n u)) (z : Fin 3)
      (hz : (zonedTriangulation n).role (vertexEquiv n u) = .interior z) :
      B.incl i.castSucc z (e.piece i.castSucc z (extractFreePiece pin₀ hmer n i u hu z hz)) =
        e.group i.castSucc
          (knotBarMarkingWord pin₀ hmer i (zonedTriangulation n) (vertexEquiv n u)) := by
    rw [← e.incl_eq, incl_extractFreePiece]
  have hcyc0 (u : Vertex n) (k : ℕ)
      (hk : (zonedTriangulation n).role (vertexEquiv n u) = .cycle 0 (k : ℤ)) :
      (B.selfA i.castSucc * B.selfB i.castSucc) ^ k =
        e.group i.castSucc
          (knotBarMarkingWord pin₀ hmer i (zonedTriangulation n) (vertexEquiv n u)) := by
    have hfix : (zonedTriangulation n).IsFixed (vertexEquiv n u) := Or.inr ⟨0, k, hk⟩
    rw [knotBarMarkingWord, zonedFullWord_of_isFixed _ _ _ hfix, zonedFixedWord_cycle _ _ hk]
    simp [knotCycleMeridian, e.selfA_eq, e.selfB_eq]
  have hcyc1 (u : Vertex n) (k : ℕ)
      (hk : (zonedTriangulation n).role (vertexEquiv n u) = .cycle 1 (k : ℤ)) :
      B.gluingMeridian i ^ k =
        e.group i.castSucc
          (knotBarMarkingWord pin₀ hmer i (zonedTriangulation n) (vertexEquiv n u)) := by
    have hfix : (zonedTriangulation n).IsFixed (vertexEquiv n u) := Or.inr ⟨1, k, hk⟩
    rw [knotBarMarkingWord, zonedFullWord_of_isFixed _ _ _ hfix, zonedFixedWord_cycle _ _ hk]
    simp [knotCycleMeridian, e.meridian_eq]
  have hgen (j : BarGenerator) :
      e.knotGenerator i j =
        e.group i.castSucc
          (knotBarMarkingWord pin₀ hmer i (zonedTriangulation n)
            (vertexEquiv n (generatorVertex j))) := by
    rw [show vertexEquiv n (generatorVertex j) = (zonedTriangulation n).generatorVertex j from rfl,
      knotBarMarkingWord_generator]; rfl
  cases v with
  | inl v =>
    fin_cases v <;>
      dsimp only [BarGroups.MarkedEquiv.knotPantsWord, Sum.elim_inl,
        BarGroups.MarkedEquiv.seedKnotPantsWord, independentKnotPantsWords, Matrix.vecCons]
    · change 1 = e.group i.castSucc (knotBarMarkingWord pin₀ hmer i (zonedTriangulation n) 0)
      rw [knotBarMarkingWord_zero, map_one]
    · exact hfree (.inl 1) ((isFree_iff_not_isFixedBool n (.inl 1)).mpr rfl) 0 rfl
    · exact hfree (.inl 2) ((isFree_iff_not_isFixedBool n (.inl 2)).mpr rfl) 0 rfl
    · exact hfree (.inl 3) ((isFree_iff_not_isFixedBool n (.inl 3)).mpr rfl) 0 rfl
    · exact hcyc0 (.inl 4) 1 rfl
    · exact hcyc0 (.inl 5) 2 rfl
    · exact hcyc0 (.inl 6) 3 rfl
    · exact hfree (.inl 7) ((isFree_iff_not_isFixedBool n (.inl 7)).mpr rfl) 1 rfl
    · exact hfree (.inl 8) ((isFree_iff_not_isFixedBool n (.inl 8)).mpr rfl) 1 rfl
    · exact hfree (.inl 9) ((isFree_iff_not_isFixedBool n (.inl 9)).mpr rfl) 1 rfl
    · exact hfree (.inl 10) ((isFree_iff_not_isFixedBool n (.inl 10)).mpr rfl) 1 rfl
    · exact hfree (.inl 11) ((isFree_iff_not_isFixedBool n (.inl 11)).mpr rfl) 1 rfl
    · exact hfree (.inl 12) ((isFree_iff_not_isFixedBool n (.inl 12)).mpr rfl) 1 rfl
    · exact hcyc1 (.inl 13) 1 rfl
    · exact hcyc1 (.inl 14) 2 rfl
    · exact hcyc1 (.inl 15) 3 rfl
    · exact hfree (.inl 16) ((isFree_iff_not_isFixedBool n (.inl 16)).mpr rfl) 2 rfl
    · exact hfree (.inl 17) ((isFree_iff_not_isFixedBool n (.inl 17)).mpr rfl) 2 rfl
    · exact hfree (.inl 18) ((isFree_iff_not_isFixedBool n (.inl 18)).mpr rfl) 2 rfl
    · exact hfree (.inl 19) ((isFree_iff_not_isFixedBool n (.inl 19)).mpr rfl) 0 rfl
    · exact hfree (.inl 20) ((isFree_iff_not_isFixedBool n (.inl 20)).mpr rfl) 2 rfl
    · exact hgen (.inl 0)
    · exact hgen (.inl 1)
    · exact hgen (.inr (.inl 0))
    · exact hgen (.inr (.inl 1))
    · exact hgen (.inr (.inl 2))
    · exact hgen (.inr (.inr 0))
    · exact hgen (.inr (.inr 1))
  | inr j =>
    exact hfree (.inr j) ((isFree_iff_not_isFixedBool n (.inr j)).mpr rfl) 2
      (by simp [zonedTriangulation, vertexRole])

end ExoticS4.Characters
