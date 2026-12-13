module

public import ExoticS4.Lib.Gl2.Blanchet.SignedSaddleBoundary
public import ExoticS4.Lib.Gl2.Blanchet.BindingMatrixFactorization

/-!
# Elementary closure tests for the red saddle diagrams

The four local prefoams of BHPW (2.10), l.514–520, are actual elementary
disk prefoams. Their independently assigned boundary states are the
undotted tensor basis vectors. The general whole-web evaluation theorem
therefore reduces each arbitrary closing prefoam to elementary tests,
retaining its original genus, dots and internal binding contractions
(BHPW l.710–747, 774). The comparison of the two different local sewing
matrices, and hence the signed saddle relation itself, remains separate.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SignedSaddle

/-- Each local saddle diagram is exactly its elementary undotted disk
prefoam; there are no omitted internal bindings
(BHPW (2.10), l.514–520). -/
theorem foam_eq_elementary (saddle centralPositive : Bool) :
    foam saddle centralPositive =
      ((WebCutBoundary.ofPrefoam (foam saddle centralPositive)).external.elementary
        (fun _ => 0)) := rfl

variable (R : Type*) [CommRing R]

/-- The local state comes from the original undotted disk surfaces,
not from imposing a saddle relation (BHPW l.514–520, 710–747). -/
theorem boundaryState_foam (saddle centralPositive : Bool) :
    WebPrefoam.boundaryState R (foam saddle centralPositive) = Finsupp.single (fun _ => 0) 1 :=
  WebPrefoam.boundaryState_elementary R
    (WebCutBoundary.ofPrefoam (foam saddle centralPositive)) (fun _ => 0)

/-- The actual evaluation against an arbitrary closing prefoam is one
row of the independently defined elementary interval-sewing matrix.
All genera, dots and old binding signs of the closing prefoam are
retained in its boundary state (BHPW l.514–520, 728–747, 774). -/
theorem foam_eval_boundaryPairing (saddle centralPositive : Bool) (G : WebPrefoam web)
    (h : (foam saddle centralPositive).BlueCornersCompatible G) :
    ((foam saddle centralPositive).closedWebComposite G h).eval R =
      WebPrefoam.boundaryStatePairing R (foam saddle centralPositive) G h
        (Finsupp.single (fun _ => 0) 1) (WebPrefoam.boundaryState R G) := by
  rw [WebPrefoam.closedWebComposite_eval_boundaryStatePairing, boundaryState_foam]

/-- There are finitely many boundary basis assignments after contracting
internal circular bindings (BHPW l.728–747). -/
local instance (G : WebPrefoam web) :
    Fintype (WebCutBoundary.ofPrefoam G).external.BlueIndex :=
  WebCutBoundary.instFintypeBlueIndex _

/-- Every arbitrary closure of an actual saddle diagram is a finite
linear combination of actual elementary closures. The coefficients
are independently computed from the closing prefoam, including its
internal circular-binding signs (BHPW l.514–520, 728–747, 774).
This does not assume an evaluation equation for the saddle change. -/
theorem foam_eval_sum_elementary (saddle centralPositive : Bool) (G : WebPrefoam web)
    (h : (foam saddle centralPositive).BlueCornersCompatible G) :
    ((foam saddle centralPositive).closedWebComposite G h).eval R =
      ∑ b : (WebCutBoundary.ofPrefoam G).external.BlueIndex,
        WebPrefoam.boundaryState R G b *
          ((foam saddle centralPositive).closedWebComposite
            ((WebCutBoundary.ofPrefoam G).external.elementary b) h).eval R := by
  rw [foam_eval_boundaryPairing]
  nth_rw 1 [← Finsupp.univ_sum_single (WebPrefoam.boundaryState R G)]
  simp only [map_sum, WebPrefoam.boundaryStatePairing, WebCutBoundary.pairing_single, one_mul]
  rfl

end ExoticS4.Gl2.Blanchet.SignedSaddle
