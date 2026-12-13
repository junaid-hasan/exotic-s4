module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedOutputSelectionFlags

/-!
# An additional open sewing in a common original subdivision

Specify a second sewing on the first original input and a third prefoam.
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
structure ResidualOpenSewing {W V U : BicoloredWeb}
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
  circleLeft : Circle ↪ (D.sewing red).UntouchedLeftCircle
  /-- Their original occurrences on the third input. -/
  circleRight : Circle ↪ U.CircleOf red
  /-- The original third-input subdivision. -/
  marksRight : Regular red circleRight → ℕ
  /-- Source intervals in the common original subdivision. -/
  intervalLeft : Interval ↪ RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft
  /-- Original third-input intervals. -/
  intervalRight : Interval ↪ RegularPiece H red circleRight marksRight
  /-- The source intervals avoid the first sewing intervals. -/
  disjointLeft : Disjoint (Set.range (D.sewing red).intervalLeft) (Set.range intervalLeft)
  /-- The second source intervals avoid its selected whole circles. -/
  circleDisjointLeft : ∀ i c,
    (regularPieceEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft
      (intervalLeft i)).1 ≠ .inr (circleLeft c).val
  /-- The source closed intervals have distinct endpoints. -/
  separatedLeft : ∀ a b, next F red (D.sewing red).circleLeft (D.sewing red).marksLeft
    (intervalLeft a).val ≠ (intervalLeft b).val
  /-- The target closed intervals have distinct endpoints. -/
  separatedRight : ∀ a b, next H red circleRight marksRight
    (intervalRight a).val ≠ (intervalRight b).val

attribute [instance] ResidualOpenSewing.fintypeCircle ResidualOpenSewing.fintypeInterval

namespace ResidualOpenSewing

variable {W V U : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {H : WebPrefoam U}
  {D : MarkedWebSewing F G} {red : Bool} (E : ResidualOpenSewing D H red)

/-- Include the new whole circles among the two original untouched
families (BHPW (2.19), l.616–620). -/
def circleIndices : E.Circle ↪
    (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle :=
  E.circleLeft.trans ⟨Sum.inl, Sum.inl_injective⟩

/-- Original circle disjointness gives exactly the condition consumed
by actual output interval transport (BHPW l.616–620). -/
theorem avoidsCircles (i : E.Interval) (t : E.Circle)
    (c : (D.sewing red).UntouchedLeftCircle) (hc : E.circleIndices t = .inl c) :
    (regularPieceEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft
      (E.intervalLeft i)).1 ≠ .inr c.val :=
  (Sum.inl.inj hc) ▸ E.circleDisjointLeft i t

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
  intervalLeft := D.outputLeftSelection h red E.circleIndices E.intervalLeft E.disjointLeft
    E.avoidsCircles
  intervalRight := E.intervalRight
  separatedLeft := D.outputLeftSelection_separated h red E.circleIndices E.intervalLeft
    E.disjointLeft E.avoidsCircles E.separatedLeft
  separatedRight := E.separatedRight

end ResidualOpenSewing

end ExoticS4.Gl2.Blanchet
