module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedOutputResidualSelections
public import ExoticS4.Lib.Gl2.Blanchet.MarkedTransportPorts

/-!
# Original selections on actual restricted open output boundaries

An interval selection from either original marked input transports together
with any disjoint untouched whole-circle selection. Separation and regular
port incidence follow from the original data
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- Simultaneous whole-circle and left-input interval transport uses
only original disjointness (BHPW (2.19), l.616–620). -/
def outputLeftSelection (h : D.Compatible) (red : Bool) {T I : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (ι : I ↪ RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft)
    (hι : Disjoint (Set.range (D.sewing red).intervalLeft) (Set.range ι))
    (hc : ∀ i t c, κ t = .inl c →
      (regularPieceEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft (ι i)).1 ≠ .inr
        c.val) :
    I ↪ RegularPiece (D.webPrefoam h) red (D.outputCircleSelection red κ)
      (D.outputCircleMarks red κ) :=
  D.outputResidualSelection h red κ ((D.sewing red).residualLeftSelection ι hι)
    (fun i => D.residualLeft_avoidsUntouched red κ _ (hc i))

/-- Original separation suffices for separation after transporting
both left-input intervals and whole circles (BHPW l.616–620). -/
theorem outputLeftSelection_separated (h : D.Compatible) (red : Bool) {T I : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (ι : I ↪ RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft)
    (hι : Disjoint (Set.range (D.sewing red).intervalLeft) (Set.range ι))
    (hc : ∀ i t c, κ t = .inl c →
      (regularPieceEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft (ι i)).1 ≠ .inr
        c.val)
    (hsep : ∀ a b, next F red (D.sewing red).circleLeft (D.sewing red).marksLeft (ι a).val ≠ (ι
      b).val)
    (a b : I) :
    next (D.webPrefoam h) red (D.outputCircleSelection red κ) (D.outputCircleMarks red κ)
        (D.outputLeftSelection h red κ ι hι hc a).val ≠
      (D.outputLeftSelection h red κ ι hι hc b).val :=
  D.outputResidualSelection_separated h red κ ((D.sewing red).residualLeftSelection ι hι)
    (fun i => D.residualLeft_avoidsUntouched red κ _ (hc i))
    ((D.sewing red).residualLeftSelection_separated ι hι hsep) a b

/-- The actual transported left-input intervals retain precisely their
original regular boundary ports, including after whole-circle removal
(BHPW (2.19), l.616–620). -/
theorem outputLeftSelection_port_iff (h : D.Compatible) (red : Bool) {T I : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (ι : I ↪ RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft)
    (hι : Disjoint (Set.range (D.sewing red).intervalLeft) (Set.range ι))
    (hc : ∀ i t c, κ t = .inl c →
      (regularPieceEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft (ι i)).1 ≠ .inr
        c.val) (i : I) (b : Bool) :
    endpoint (D.webPrefoam h) red (D.outputCircleSelection red κ) (D.outputCircleMarks red κ)
        (D.outputLeftSelection h red κ ι hι hc i) b = none ↔
      endpoint F red (D.sewing red).circleLeft (D.sewing red).marksLeft (ι i) b = none := by
  have he := D.outputResidualSelection_endpoint h red κ ((D.sewing red).residualLeftSelection ι hι)
    (fun i => D.residualLeft_avoidsUntouched red κ _ (hc i)) i b
  change endpoint (D.webPrefoam h) red (D.outputCircleSelection red κ) (D.outputCircleMarks red κ)
    (D.outputResidualSelection h red κ ((D.sewing red).residualLeftSelection ι hι)
      (fun i => D.residualLeft_avoidsUntouched red κ _ (hc i)) i) b = none ↔ _
  rw [he]
  exact D.residualLeft_endpoint_none_iff h red _ b

/-- Simultaneous whole-circle and right-input interval transport uses
only original disjointness (BHPW (2.19), l.616–620). -/
def outputRightSelection (h : D.Compatible) (red : Bool) {T I : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (ι : I ↪ RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight)
    (hι : Disjoint (Set.range (D.sewing red).intervalRight) (Set.range ι))
    (hc : ∀ i t c, κ t = .inr c →
      (regularPieceEquiv G red (D.sewing red).circleRight (D.sewing red).marksRight (ι i)).1 ≠ .inr
        c.val) :
    I ↪ RegularPiece (D.webPrefoam h) red (D.outputCircleSelection red κ)
      (D.outputCircleMarks red κ) :=
  D.outputResidualSelection h red κ ((D.sewing red).residualRightSelection ι hι)
    (fun i => D.residualRight_avoidsUntouched red κ _ (hc i))

/-- Original separation suffices for separation after transporting
both right-input intervals and whole circles (BHPW l.616–620). -/
theorem outputRightSelection_separated (h : D.Compatible) (red : Bool) {T I : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (ι : I ↪ RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight)
    (hι : Disjoint (Set.range (D.sewing red).intervalRight) (Set.range ι))
    (hc : ∀ i t c, κ t = .inr c →
      (regularPieceEquiv G red (D.sewing red).circleRight (D.sewing red).marksRight (ι i)).1 ≠ .inr
        c.val)
    (hsep : ∀ a b, next G red (D.sewing red).circleRight (D.sewing red).marksRight (ι a).val ≠ (ι
      b).val)
    (a b : I) :
    next (D.webPrefoam h) red (D.outputCircleSelection red κ) (D.outputCircleMarks red κ)
        (D.outputRightSelection h red κ ι hι hc a).val ≠
      (D.outputRightSelection h red κ ι hι hc b).val :=
  D.outputResidualSelection_separated h red κ ((D.sewing red).residualRightSelection ι hι)
    (fun i => D.residualRight_avoidsUntouched red κ _ (hc i))
    ((D.sewing red).residualRightSelection_separated ι hι hsep) a b

/-- The actual transported right-input intervals retain precisely their
original regular boundary ports, including after whole-circle removal
(BHPW (2.19), l.616–620). -/
theorem outputRightSelection_port_iff (h : D.Compatible) (red : Bool) {T I : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (ι : I ↪ RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight)
    (hι : Disjoint (Set.range (D.sewing red).intervalRight) (Set.range ι))
    (hc : ∀ i t c, κ t = .inr c →
      (regularPieceEquiv G red (D.sewing red).circleRight (D.sewing red).marksRight (ι i)).1 ≠ .inr
        c.val) (i : I) (b : Bool) :
    endpoint (D.webPrefoam h) red (D.outputCircleSelection red κ) (D.outputCircleMarks red κ)
        (D.outputRightSelection h red κ ι hι hc i) b = none ↔
      endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight (ι i) b = none := by
  have he := D.outputResidualSelection_endpoint h red κ ((D.sewing red).residualRightSelection ι hι)
    (fun i => D.residualRight_avoidsUntouched red κ _ (hc i)) i b
  change endpoint (D.webPrefoam h) red (D.outputCircleSelection red κ) (D.outputCircleMarks red κ)
    (D.outputResidualSelection h red κ ((D.sewing red).residualRightSelection ι hι)
      (fun i => D.residualRight_avoidsUntouched red κ _ (hc i)) i) b = none ↔ _
  rw [he]
  exact D.residualRight_endpoint_none_iff h red _ b

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
