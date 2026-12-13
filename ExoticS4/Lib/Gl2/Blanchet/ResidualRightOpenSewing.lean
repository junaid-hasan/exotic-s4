module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedOutputSelectionFlags

/-!
# An additional open sewing in a common original subdivision

Specify a second sewing on the second original input and a third prefoam.
The source intervals use the original subdivision of the first sewing;
new whole circles are untouched original circles. All disjointness and
incidence conditions concern original inputs. The actual induced output
sewing is constructed from these data (BHPW (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open WebPrefoam.MarkedBoundary

/-- A second regular sewing expressed in the first sewing's original
subdivision, before constructing an intermediate output
(BHPW (2.19), l.616–620). -/
structure ResidualRightOpenSewing {W V U : BicoloredWeb}
    {F : WebPrefoam W} {G : WebPrefoam V} (D : MarkedWebSewing F G)
    (H : WebPrefoam U) (red : Bool) where
  /-- Whole circles of the second sewing. -/
  Circle : Type
  /-- There are finitely many selected whole circles. -/
  [fintypeCircle : Fintype Circle]
  /-- Intervals of the second sewing. -/
  Interval : Type
  /-- There are finitely many selected intervals. -/
  [fintypeInterval : Fintype Interval]
  /-- Original source circles untouched by the first sewing. -/
  circleLeft : Circle ↪ (D.sewing red).UntouchedRightCircle
  /-- Their original occurrences on the third input. -/
  circleRight : Circle ↪ U.CircleOf red
  /-- The original third-input subdivision. -/
  marksRight : Regular red circleRight → ℕ
  /-- Source intervals in the common original subdivision. -/
  intervalLeft : Interval ↪ RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight
  /-- Original third-input intervals. -/
  intervalRight : Interval ↪ RegularPiece H red circleRight marksRight
  /-- The source intervals avoid the first sewing intervals. -/
  disjointLeft : Disjoint (Set.range (D.sewing red).intervalRight) (Set.range intervalLeft)
  /-- The second source intervals avoid its selected whole circles. -/
  circleDisjointLeft : ∀ i c,
    (regularPieceEquiv G red (D.sewing red).circleRight (D.sewing red).marksRight
      (intervalLeft i)).1 ≠ .inr (circleLeft c).val
  /-- The source closed intervals have distinct endpoints. -/
  separatedLeft : ∀ a b, next G red (D.sewing red).circleRight (D.sewing red).marksRight
    (intervalLeft a).val ≠ (intervalLeft b).val
  /-- The target closed intervals have distinct endpoints. -/
  separatedRight : ∀ a b, next H red circleRight marksRight
    (intervalRight a).val ≠ (intervalRight b).val

attribute [instance] ResidualRightOpenSewing.fintypeCircle ResidualRightOpenSewing.fintypeInterval

namespace ResidualRightOpenSewing

variable {W V U : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {H : WebPrefoam U}
  {D : MarkedWebSewing F G} {red : Bool} (E : ResidualRightOpenSewing D H red)

/-- Include the new whole circles among the two original untouched
families (BHPW (2.19), l.616–620). -/
def circleIndices : E.Circle ↪
    (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle :=
  E.circleLeft.trans ⟨Sum.inr, Sum.inr_injective⟩

/-- Original circle disjointness gives exactly the condition consumed
by actual output interval transport (BHPW l.616–620). -/
theorem avoidsCircles (i : E.Interval) (t : E.Circle)
    (c : (D.sewing red).UntouchedRightCircle) (hc : E.circleIndices t = .inr c) :
    (regularPieceEquiv G red (D.sewing red).circleRight (D.sewing red).marksRight
      (E.intervalLeft i)).1 ≠ .inr c.val :=
  (Sum.inr.inj hc) ▸ E.circleDisjointLeft i t

/-- Construct the full induced regular sewing on the actual composite,
including whole circles, both markings and separated intervals
(BHPW (2.19), l.616–620). -/
def induced (h : D.Compatible) : MarkedSewing (D.webPrefoam h) H red where
  Circle := E.Circle
  Interval := E.Interval
  circleLeft := D.outputCircleSelection red E.circleIndices
  circleRight := E.circleRight
  marksLeft := D.outputCircleMarks red E.circleIndices
  marksRight := E.marksRight
  intervalLeft := D.outputRightSelection h red E.circleIndices E.intervalLeft E.disjointLeft
    E.avoidsCircles
  intervalRight := E.intervalRight
  separatedLeft := D.outputRightSelection_separated h red E.circleIndices E.intervalLeft
    E.disjointLeft E.avoidsCircles E.separatedLeft
  separatedRight := E.separatedRight

end ResidualRightOpenSewing

end ExoticS4.Gl2.Blanchet
