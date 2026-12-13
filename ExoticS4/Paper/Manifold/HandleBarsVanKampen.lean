module

public import ExoticS4.Paper.Manifold.OSpaceVanKampen
public import ExoticS4.Paper.Manifold.SeamBarAttachment

/-!
# Marked van Kampen for the stationary handle-bar collars

Paper X l.642–656, 718–732. The concrete stationary collars for bars `12` and `45`
give two-component marked groupoid pushouts, including for the actual sequential
attachment `TwoHandleBarsSpace`. The bar pieces and their framing exponents are inputs.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace ExoticS4.KnotBar

open BarAttachment

/-- The marked groupoid pushout for `BarTwelveSpace`. -/
theorem barTwelveSpace_isMarkedPushout (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    IsMarkedPushout barTwelveSeamPair H a b :=
  AttachToO.isPushout_fundamentalGroupoidOn barTwelveSeamPair H a b

/-- The marked groupoid pushout for `BarFortyFiveSpace`. -/
theorem barFortyFiveSpace_isMarkedPushout (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    IsMarkedPushout barFortyFiveSeamPair H a b :=
  AttachToO.isPushout_fundamentalGroupoidOn barFortyFiveSeamPair H a b

/-- The second marked pushout for `TwoHandleBarsSpace`, after attaching bar `12`. -/
theorem twoHandleBarsSpace_isMarkedPushout (H₁₂ H₄₅ : KnotBarPiece)
    (a₁₂ b₁₂ a₄₅ b₄₅ : Fin 2 → ℤ) :
    IsMarkedPushout (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
      H₄₅ a₄₅ b₄₅ :=
  BarAttachment.isPushout_fundamentalGroupoidOn _ H₄₅ a₄₅ b₄₅

end ExoticS4.KnotBar
