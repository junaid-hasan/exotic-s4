module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryClosureEvaluation
public import ExoticS4.Lib.Gl2.Blanchet.PartialSewingBoundaryCompatibility
public import ExoticS4.Lib.Gl2.Blanchet.SignedSaddleEquations

/-!
# Signed saddle insertion along closed common webs

Insert either red saddle replacement into an arbitrary exterior by
partial sewing along full-incidence closed common webs, and close the
entire remaining boundary against the same arbitrary test
(BHPW (2.10), l.514–523; Theorem 2.13, l.774).

Marked common webs with regular boundary points require their further
complementary sewing construction; this module asserts the closed
common-web case only.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SignedSaddle

open PartialComposition

variable {W U : BicoloredWeb} (c : Bool) (G : WebPrefoam U)
  (ι : W.Embedding web) (κ : W.reverse.Embedding U)
  (h : Compatible (foam false c) G ι κ)

include h in
/-- The same exterior sewing is compatible with the saddle replacement
(BHPW (2.10), l.514–523, 774). -/
theorem partialCompatible : Compatible (foam true c) G ι κ :=
  h.of_blueCornersCompatible_left (foam_blueCornersCompatible false true c)

variable (H : WebPrefoam (externalWeb ι κ))
  (hH : (webPrefoam (foam false c) G ι κ h).BlueCornersCompatible H)

include hH in
/-- Both saddle outputs close against the same arbitrary test; no
output matching or topology is assumed (BHPW l.514–523, 774). -/
theorem partialClosingCompatible :
    (webPrefoam (foam true c) G ι κ (partialCompatible c G ι κ h)).BlueCornersCompatible H :=
  fun v s => (webPrefoam_blueCornersCompatible_left h (partialCompatible c G ι κ h)
    (foam_blueCornersCompatible false true c) v s).symm.trans (hH v s)

/-- Both signs of the red saddle relation survive insertion into an
arbitrary exterior along closed common webs, against every actual
compatible remaining-boundary test (BHPW (2.10), l.514–523, 774). -/
theorem partial_eval_signed (R : Type*) [CommRing R] :
    ((webPrefoam (foam false c) G ι κ h).closedWebComposite H hH).eval R =
      (if c then 1 else -1) *
        ((webPrefoam (foam true c) G ι κ (partialCompatible c G ι κ h)).closedWebComposite H
          (partialClosingCompatible c G ι κ h H hH)).eval R :=
  (ComplementaryPrefoam.eval_eq (foam false c) G ι κ h H hH R).trans
    ((foam_eval_signed R c (ComplementaryPrefoam.prefoam (foam false c) G ι κ h H hH)
      (ComplementaryPrefoam.blueCornersCompatible (foam false c) G ι κ h H hH)).trans
      (congrArg ((if c then 1 else -1) * ·)
        (ComplementaryPrefoam.eval_eq (foam true c) G ι κ (partialCompatible c G ι κ h) H
          (partialClosingCompatible c G ι κ h H hH) R).symm))

end ExoticS4.Gl2.Blanchet.SignedSaddle
