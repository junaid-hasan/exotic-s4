module

public import ExoticS4.Paper.Manifold.CableHandleEuler
public import ExoticS4.Paper.Manifold.FourBarAttachment

/-!
# Euler characteristic after the four actual attachments

Bars 12 and 03 can have any finite rational Euler characteristic in their
three-dimensional factors. Their circle products and the marked attaching
regions contribute zero, so the actual four-bar exterior has Euler
characteristic two (X l.902–904).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

noncomputable section

open OAI.AlgebraicTopology.AugmentedSingular

namespace ExoticS4.KnotBar.FourBarAttachment

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

local notation "Y" => Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- All four successive attachments preserve rational Euler characteristic two.
The two certified knot-bar exteriors must have finite rational Euler characteristic. -/
theorem hasEulerCharacteristic {e₁₂ e₀₃ : ℤ}
    (h₁₂ : HasEulerCharacteristic ℚ H₁₂.space.carrier e₁₂)
    (h₀₃ : HasEulerCharacteristic ℚ H₀₃.space.carrier e₀₃) :
    HasEulerCharacteristic ℚ Y 2 :=
  barAttachment_hasEulerCharacteristic (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃
    (CableHandleAttachment.euler_rounded_tapered H₁₂ a₁₂ b₁₂ a₄₅ b₄₅ h₁₂) h₀₃

end ExoticS4.KnotBar.FourBarAttachment
