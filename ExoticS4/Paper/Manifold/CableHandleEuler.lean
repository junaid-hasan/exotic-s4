module

public import ExoticS4.Paper.Manifold.CableBarEuler
public import ExoticS4.Paper.Manifold.CableHandleAttachment
public import ExoticS4.Paper.Manifold.HandleBarEuler

/-!
# Euler characteristic after attaching the cable to the two handle bars

The original core remains an open subspace of the two-bar space. Its
inclusion carries the actual two cable end collars, so the intersection
with the added cylinder is still the disjoint pair of end products
(X l.712–715, 902–904).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular

namespace ExoticS4.KnotBar.CableHandleAttachment

open CableBar ProductBar

variable (H K : KnotBarPiece) (a b c d : Fin 2 → ℤ)

private def overlapHomeomorph (L : EndCollars) :
    ((Section × Band) ⊕ (Section × Band)) ≃ₜ
      ↥(OpenGlue.leftImage (attachment H K a b c d L) ∩ OpenGlue.rightImage (attachment H K a b c d L)) := by
  let ι := twoHandleCoreMap H K a b c d
  let g := attachment H K a b c d L
  have hι : IsOpenEmbedding ι :=
    (BarAttachment.isOpenEmbedding_core _ K c d).comp (BarAttachment.isOpenEmbedding_core _ H a b)
  exact (endPairHomeomorph L).trans <|
    (hι.isEmbedding.homeomorphImage (CableBar.attachment L).source).trans <|
      (Homeomorph.setCongr (attachment_source H K a b c d L).symm).trans <|
        ((OpenGlue.isOpenEmbedding_inl (e := g)).isEmbedding.homeomorphImage g.source).trans <|
          Homeomorph.setCongr OpenGlue.range_inl_inter_range_inr.symm

/-- The cable attached after the two handle bars preserves Euler characteristic
two for any pair of disjoint cable end collars and finite-Euler handle exteriors. -/
theorem euler_space (L : EndCollars) {eH eK : ℤ}
    (hH : HasEulerCharacteristic ℚ H.space.carrier eH)
    (hK : HasEulerCharacteristic ℚ K.space.carrier eK) :
    HasEulerCharacteristic ℚ (Space H K a b c d L) 2 := by
  simpa using euler_openGlue (attachment H K a b c d L) (overlapHomeomorph H K a b c d L)
    (euler_twoHandleBarsSpace H K a b c d hH hK) euler_cylinder euler_endParameters

/-- In particular, the rounded bar 45 and the tapered cable used in the
four-bar model preserve Euler characteristic two. -/
theorem euler_rounded_tapered {eH : ℤ} (hH : HasEulerCharacteristic ℚ H.space.carrier eH) :
    HasEulerCharacteristic ℚ (Space H roundedProductBarPiece a b c d taperedEndCollars) 2 :=
  euler_space H roundedProductBarPiece a b c d taperedEndCollars hH
    (HasEulerCharacteristic.homeomorph roundedCollaredGenusTwoEndHomeomorph euler_roundedInterior)

end ExoticS4.KnotBar.CableHandleAttachment
