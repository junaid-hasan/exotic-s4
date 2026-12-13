module

public import ExoticS4.Paper.Detection

/-! # Reduced detection inputs on the closed four-bar construction

The reduced C6 model uses the actual bar factors of `KnotBarSphere.ofFourBarClosed`.
In particular its product-bar splitting is constructed, rather than supplied
again as C7 data (X l.624–632, 815–963, 1619–1620).
-/

@[expose] public section

open Set Topology
open OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff

namespace ExoticS4

open KnotBar KnotBar.PolygonCap KnotBar.FourBarAttachment

/-- Use the closed four-bar assembly directly in the reduced detection inputs.
The only change to the cap record is its meridian equation: the polygon words
are the proved free basis (X l.815–856). The native product-bar model is retained
definitionally, so `productSpace` requires no new geometric assumption
(X l.624–632, 1619–1620). -/
noncomputable def ReducedDetectionManifold.ofFourBarClosed {p₁ p₂ : ℕ}
    {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
    {p : CableBar.Section × CableBar.Band}
    {M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p}
    (S : FourBarClosedSphere p₁ p₂ M) :
    ReducedDetectionManifold p₁ p₂ S.oddOne S.oddTwo :=
  letI : T2Space M.exterior := M.exterior_t2Space
  letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  letI : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  letI : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let hB := polygonWordValue_freeBasis H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
    M.shearTwelve M.shearFortyFive M.shearZeroThree
  let B : FreeGroupBasis (Fin 4) (Loops M.exterior M.basepoint) := hB.choose
  let caps : PolygonCapClosureData M.exterior M.basepoint (fun i ↦ B i) :=
    { M.caps with meridianReading := (funext hB.choose_spec).symm ▸ M.caps.meridianReading }
  { W := M.exterior
    base := M.basepoint
    freeBasis := B
    hasEuler := FourBarAttachment.hasEulerCharacteristic H₁₂ H₀₃
      a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ M.hasEulerTwelve M.hasEulerZeroThree
    caps := caps
    o := S.orientation
    cutY := S.cutY
    capPos := S.capPos
    placedBar := FourBarClosedSphere.placedHandleBar S
    productSpace := rfl }

/-- The reduced constructor recovers the same knot-bar sphere, including the
three placed bars; it does not substitute an
abstract group model for the four-bar construction (X l.815–963). -/
@[simp]
theorem ReducedDetectionManifold.ofFourBarClosed_sphere {p₁ p₂ : ℕ}
    {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
    {p : CableBar.Section × CableBar.Band}
    {M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p}
    (S : FourBarClosedSphere p₁ p₂ M)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (h5₁ : 5 ≤ p₁) (h5₂ : 5 ≤ p₂) :
    ((ReducedDetectionManifold.ofFourBarClosed S).toDetectionManifold hp₁ hp₂ hne h5₁ h5₂).sphere =
      KnotBarSphere.ofFourBarClosed S := by
  rfl

end ExoticS4
