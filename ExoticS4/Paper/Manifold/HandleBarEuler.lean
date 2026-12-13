module

public import ExoticS4.Paper.Manifold.BundleEuler
public import ExoticS4.Paper.Manifold.ProductBarCut
public import ExoticS4.Paper.Manifold.SeamBarAttachment

/-!
# Euler characteristic of the stationary handle bars

The rounded product exterior is homeomorphic to the punctured-torus product.
On the two stationary attachments, each bar and each component of the actual
open intersection has a circle factor (X l.624–632, 712–715, 902–904).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular

namespace ExoticS4.KnotBar

namespace ProductBar

/-- The two actual open cylinders and their contractible overlap compute the
rational singular Euler characteristic of the punctured torus (X l.624–632). -/
theorem euler_puncturedTorus : HasEulerCharacteristic ℚ puncturedTorus (-1) := by
  let : ContractibleSpace ↥({(-1 : Circle)}ᶜ : Set Circle) := puncturedCircle_contractible
  obtain ⟨U,V,_,_,hc,⟨eU⟩,⟨eV⟩,⟨eI⟩⟩ := puncturedTorus_cylinderCover
  have hU : HasEulerCharacteristic ℚ U 0 :=
    HasEulerCharacteristic.homeomorph eU.symm (euler_circleProd HasEulerCharacteristic.contractible)
  have hV : HasEulerCharacteristic ℚ V 0 :=
    HasEulerCharacteristic.homeomorph eV.symm (euler_circleProd HasEulerCharacteristic.contractible)
  have hI : HasEulerCharacteristic ℚ ↥(U ∩ V) 1 :=
    HasEulerCharacteristic.homeomorph eI.symm (euler_contractibleFactor HasEulerCharacteristic.contractible)
  simpa using HasEulerCharacteristic.open_cover hc.ge hU hV hI

/-- The actual rounded open product bar has Euler characteristic `−1`.
The radial opening identifies its interior with the punctured-torus product
without changing its marked model (X l.624–632). -/
theorem euler_roundedInterior : HasEulerCharacteristic ℚ roundedInterior (-1) :=
  HasEulerCharacteristic.homeomorph
    (roundedProductHomeomorph.trans (Homeomorph.prodComm puncturedTorus ℝ)).symm
    (euler_contractibleFactor euler_puncturedTorus)

end ProductBar

/-- The actual successive 12 and 45 attachments preserve the filled core's
Euler characteristic two, for any two marked exteriors of finite rational
Euler characteristic (X l.712–715, 902–904). -/
theorem euler_twoHandleBarsSpace (H₁₂ H₄₅ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ : Fin 2 → ℤ)
    {e₁₂ e₄₅ : ℤ} (h₁₂ : HasEulerCharacteristic ℚ H₁₂.space.carrier e₁₂)
    (h₄₅ : HasEulerCharacteristic ℚ H₄₅.space.carrier e₄₅) :
    HasEulerCharacteristic ℚ (TwoHandleBarsSpace H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅) 2 :=
  barAttachment_hasEulerCharacteristic (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
    H₄₅ a₄₅ b₄₅ (barAttachment_hasEulerCharacteristic barTwelveSeamPair H₁₂ a₁₂ b₁₂ euler_oSpace h₁₂) h₄₅

end ExoticS4.KnotBar
