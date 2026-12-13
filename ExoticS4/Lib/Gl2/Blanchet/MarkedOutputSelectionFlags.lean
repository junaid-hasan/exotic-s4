module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedOrderedFlagTransport

/-!
# Ordered flags after transporting intervals and whole circles

Removing disjoint untouched whole circles leaves the transported
trivalent flags in their original cyclic order. These are equalities of
the actual output endpoints (BHPW Figure 1, l.478–487,
(2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- Simultaneous left-input interval and whole-circle transport retains
the exact cyclic flag at each external vertex (BHPW l.478–487, 616–620). -/
theorem outputLeftSelection_endpoint_ordered (h : D.Compatible) (red : Bool) {T I : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (ι : I ↪ RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft)
    (hι : Disjoint (Set.range (D.sewing red).intervalLeft) (Set.range ι))
    (hc : ∀ i t c, κ t = .inl c →
      (regularPieceEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft (ι i)).1 ≠
        .inr c.val)
    (i : I) (v : {v : W.Vertex // v ∉ Set.range D.vertexLeft}) (k : Fin 3)
    (hx : endpoint F red (D.sewing red).circleLeft (D.sewing red).marksLeft (ι i)
      (W.ends (v.val, k)).2 = some (W.ends (v.val, k))) :
    endpoint (D.webPrefoam h) red (D.outputCircleSelection red κ) (D.outputCircleMarks red κ)
      (D.outputLeftSelection h red κ ι hι hc i) (W.ends (v.val, k)).2 =
      some (D.outputWeb.ends (.inl v, k)) :=
  (D.outputResidualSelection_endpoint h red κ ((D.sewing red).residualLeftSelection ι hι)
    (fun j => D.residualLeft_avoidsUntouched red κ _ (hc j)) i (W.ends (v.val, k)).2).trans
    (D.residualLeft_endpoint_ordered red h _ v k hx)

/-- Simultaneous right-input interval and whole-circle transport retains
the exact cyclic flag at each external vertex (BHPW l.478–487, 616–620). -/
theorem outputRightSelection_endpoint_ordered (h : D.Compatible) (red : Bool) {T I : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (ι : I ↪ RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight)
    (hι : Disjoint (Set.range (D.sewing red).intervalRight) (Set.range ι))
    (hc : ∀ i t c, κ t = .inr c →
      (regularPieceEquiv G red (D.sewing red).circleRight (D.sewing red).marksRight (ι i)).1 ≠
        .inr c.val)
    (i : I) (v : {v : V.Vertex // v ∉ Set.range D.vertexRight}) (k : Fin 3)
    (hx : endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight (ι i)
      (V.ends (v.val, k)).2 = some (V.ends (v.val, k))) :
    endpoint (D.webPrefoam h) red (D.outputCircleSelection red κ) (D.outputCircleMarks red κ)
      (D.outputRightSelection h red κ ι hι hc i) (V.ends (v.val, k)).2 =
      some (D.outputWeb.ends (.inr v, k)) :=
  (D.outputResidualSelection_endpoint h red κ ((D.sewing red).residualRightSelection ι hι)
    (fun j => D.residualRight_avoidsUntouched red κ _ (hc j)) i (V.ends (v.val, k)).2).trans
    (D.residualRight_endpoint_ordered red h _ v k hx)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
