module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedWebBindings
public import ExoticS4.Lib.Gl2.Blanchet.IndependentMarkedRefinement

/-!
# Re-marking a common open-web sewing

Changing marked positions while retaining the original selected closed
intervals preserves the common vertices, their cyclic slots and all
regular ports. This constructs full marked sewings from the new interval
embeddings and the proved endpoint comparisons
(BHPW Figure 1, l.478–487, (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open WebPrefoam.MarkedBoundary

namespace MarkedSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)

/-- Replace the first marking and its actual interval embedding, retaining
the original second marking and every whole-circle selection
(BHPW (2.19), l.616–620). -/
def remarkLeft (n : Regular red D.circleLeft → ℕ)
    (ι : D.Interval ↪ RegularPiece F red D.circleLeft n)
    (hsep : ∀ a b, next F red D.circleLeft n (ι a).val ≠ (ι b).val) :
    MarkedSewing F G red where
  Circle := D.Circle
  Interval := D.Interval
  circleLeft := D.circleLeft
  circleRight := D.circleRight
  marksLeft := n
  marksRight := D.marksRight
  intervalLeft := ι
  intervalRight := D.intervalRight
  separatedLeft := hsep
  separatedRight := D.separatedRight

/-- Replace the second marking with its original induced orientation
(BHPW (2.19), l.601–603, 616–620). -/
def remarkRight (n : Regular red D.circleRight → ℕ)
    (ι : D.Interval ↪ RegularPiece G red D.circleRight n)
    (hsep : ∀ a b, next G red D.circleRight n (ι a).val ≠ (ι b).val) :
    MarkedSewing F G red where
  Circle := D.Circle
  Interval := D.Interval
  circleLeft := D.circleLeft
  circleRight := D.circleRight
  marksLeft := D.marksLeft
  marksRight := n
  intervalLeft := D.intervalLeft
  intervalRight := ι
  separatedLeft := D.separatedLeft
  separatedRight := hsep

end MarkedSewing

namespace MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)
  (n : (red : Bool) → Regular red (D.sewing red).circleLeft → ℕ)
  (ι : (red : Bool) → (D.sewing red).Interval ↪
    RegularPiece F red (D.sewing red).circleLeft (n red))
  (hsep : ∀ red a b, next F red (D.sewing red).circleLeft (n red) (ι red a).val ≠ (ι red b).val)
  (hend : ∀ red i b, endpoint F red (D.sewing red).circleLeft (n red) (ι red i) b =
    (D.sewing red).endpointLeft i b)

/-- All original ordered flags and both port conditions survive re-marking
on the first prefoam. No new vertex or port incidence is assumed
(BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
def remarkLeft : MarkedWebSewing F G where
  sewing red := (D.sewing red).remarkLeft (n red) (ι red) (hsep red)
  Vertex := D.Vertex
  vertexLeft := D.vertexLeft
  vertexRight := D.vertexRight
  ends := D.ends
  ends_left v k := (hend _ _ _).trans (D.ends_left v k)
  ends_right := D.ends_right
  ports_left p hp := (hend _ _ _).trans (D.ports_left p hp)
  ports_right := D.ports_right

/-- Ordered blue-side compatibility is unchanged by first-side re-marking
(BHPW Figure 1, l.478–487). -/
theorem remarkLeft_compatible (h : D.Compatible) : (D.remarkLeft n ι hsep hend).Compatible := h

end MarkedWebSewing

namespace MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)
  (n : (red : Bool) → Regular red (D.sewing red).circleRight → ℕ)
  (ι : (red : Bool) → (D.sewing red).Interval ↪
    RegularPiece G red (D.sewing red).circleRight (n red))
  (hsep : ∀ red a b, next G red (D.sewing red).circleRight (n red) (ι red a).val ≠ (ι red b).val)
  (hend : ∀ red i b, endpoint G red (D.sewing red).circleRight (n red) (ι red i) (!b) =
    (D.sewing red).endpointRight i b)

/-- Second-side re-marking retains all cyclic flags and regular ports,
with the required opposite induced endpoint orientation
(BHPW Figure 1, l.478–487, (2.19), l.601–603, 616–620). -/
def remarkRight : MarkedWebSewing F G where
  sewing red := (D.sewing red).remarkRight (n red) (ι red) (hsep red)
  Vertex := D.Vertex
  vertexLeft := D.vertexLeft
  vertexRight := D.vertexRight
  ends := D.ends
  ends_left := D.ends_left
  ends_right v k := (hend _ _ _).trans (D.ends_right v k)
  ports_left := D.ports_left
  ports_right p hp := (hend _ _ _).trans (D.ports_right p hp)

/-- Ordered blue-side compatibility is unchanged by second-side re-marking
(BHPW Figure 1, l.478–487). -/
theorem remarkRight_compatible (h : D.Compatible) : (D.remarkRight n ι hsep hend).Compatible := h

end MarkedWebSewing

end ExoticS4.Gl2.Blanchet
