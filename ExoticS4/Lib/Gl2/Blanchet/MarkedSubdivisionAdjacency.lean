module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedOutputSubdivision

/-!
# Successor compatibility of open composite subdivisions

Subdivision transport identifies the actual regular adjacency relations.
Thus separated selections can be transported to the actual marked output
boundary (BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- Internal marked positions follow the retained boundary successor on
both intervals and circles (BHPW (2.19), l.616–620). -/
theorem retainedSubdivision_position_succ (h : D.Compatible) (red : Bool)
    (r : Regular red (D.subdivisionCircle red)) (i : Fin (D.subdivisionMarks red r + 1))
    (hi : i.val < D.subdivisionMarks red r) :
    (D.retainedSubdivision h red (D.subdivisionPiece h red r ⟨i.val + 1, by omega⟩)).val =
      (D.sewing red).remainingNext
        (D.retainedSubdivision h red (D.subdivisionPiece h red r i)).val := by
  cases r with
  | inl e =>
    exact RegularContinuation.subdivision_interval_succ
      (D.sewing red).remainingNext (D.sewing red).IsRegular (D.outputEdgeEquiv red e) i hi
  | inr c =>
    exact RegularContinuation.subdivision_circle_succ
      (D.sewing red).remainingNext (D.sewing red).IsRegular (D.outputCircleEquiv red c.val) i hi

/-- If the retained successor is regular, the corresponding actual
marked output successor is regular (BHPW (2.19), l.616–620). -/
theorem next_regular_of_retainedSubdivision (h : D.Compatible) (red : Bool)
    (x : RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red))
    (hx : (D.sewing red).IsRegular ((D.sewing red).remainingNext
      (D.retainedSubdivision h red x).val)) :
    IsRegular (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
      (next (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red) x.val) := by
  obtain ⟨⟨r, i⟩, rfl⟩ := (regularPieceEquiv (D.webPrefoam h) red (D.subdivisionCircle red)
    (D.subdivisionMarks red)).symm.surjective x
  cases r with
  | inl e =>
    by_cases hi : i.val < D.subdivisionMarks red (.inl e)
    · exact (next_position (D.webPrefoam h) red (D.subdivisionCircle red)
        (D.subdivisionMarks red) (.inl e) i hi).symm ▸
          (D.subdivisionPiece h red (.inl e) ⟨i.val + 1, by omega⟩).property
    · have he : i = Fin.last (D.subdivisionMarks red (.inl e)) := Fin.ext (by dsimp; omega)
      have ht : D.retainedSubdivision h red
          (D.subdivisionPiece h red (.inl e) (Fin.last (D.subdivisionMarks red (.inl e)))) =
          (RegularContinuation.endpoints (D.sewing red).remainingNext (D.sewing red).IsRegular
            (D.outputEdgeEquiv red e)).val :=
        RegularContinuation.subdivision_terminal (D.sewing red).remainingNext
          (D.sewing red).IsRegular (D.outputEdgeEquiv red e)
      exact False.elim ((RegularContinuation.endpoints (D.sewing red).remainingNext
        (D.sewing red).IsRegular (D.outputEdgeEquiv red e)).property (by
          simpa only [he, ht]
            using hx))
  | inr c =>
    exact (next_regular_iff (D.webPrefoam h) red (D.subdivisionCircle red)
      (D.subdivisionMarks red) (D.subdivisionPiece h red (.inr c) i)).mpr rfl

/-- Internal output positions commute with the actual retained
successor (BHPW (2.19), l.616–620). -/
theorem retainedSubdivision_next_internal (h : D.Compatible) (red : Bool)
    (r : Regular red (D.subdivisionCircle red)) (i : Fin (D.subdivisionMarks red r + 1))
    (hi : i.val < D.subdivisionMarks red r)
    (hx : IsRegular (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
      (next (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        (D.subdivisionPiece h red r i).val)) :
    (D.retainedSubdivision h red
      ⟨next (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        (D.subdivisionPiece h red r i).val, hx⟩).val =
      (D.sewing red).remainingNext
        (D.retainedSubdivision h red (D.subdivisionPiece h red r i)).val :=
  (congrArg (fun z => (D.retainedSubdivision h red z).val)
    (show (⟨_, hx⟩ : RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red)
        (D.subdivisionMarks red)) = D.subdivisionPiece h red r ⟨i.val + 1, by omega⟩ from
      Subtype.ext (next_position (D.webPrefoam h) red (D.subdivisionCircle red)
        (D.subdivisionMarks red) r i hi))).trans (D.retainedSubdivision_position_succ h red r i hi)

/-- Regular output continuation is the actual retained continuation,
with its incoming/outgoing orientation unchanged
(BHPW (2.19), l.616–620). -/
theorem retainedSubdivision_next (h : D.Compatible) (red : Bool)
    (x : RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red))
    (hx : IsRegular (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
      (next (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red) x.val)) :
    (D.retainedSubdivision h red
      ⟨next (D.webPrefoam h) red (D.subdivisionCircle red)
        (D.subdivisionMarks red) x.val, hx⟩).val =
      (D.sewing red).remainingNext (D.retainedSubdivision h red x).val := by
  obtain ⟨⟨r, i⟩, rfl⟩ := (regularPieceEquiv (D.webPrefoam h) red (D.subdivisionCircle red)
    (D.subdivisionMarks red)).symm.surjective x
  cases r with
  | inl e =>
    by_cases hi : i.val < D.subdivisionMarks red (.inl e)
    · exact D.retainedSubdivision_next_internal h red (.inl e) i hi hx
    · have he : i = Fin.last (D.subdivisionMarks red (.inl e)) := Fin.ext (by dsimp; omega)
      exact False.elim (next_edge_last_not_regular (D.webPrefoam h) red (D.subdivisionCircle red)
        (D.subdivisionMarks red) e (he ▸ hx))
  | inr c =>
    by_cases hi : i.val < D.subdivisionMarks red (.inr c)
    · exact D.retainedSubdivision_next_internal h red (.inr c) i hi hx
    · have he : i = Fin.last (D.subdivisionMarks red (.inr c)) := Fin.ext (by dsimp; omega)
      subst i
      have hz : (⟨_, hx⟩ : RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red)
          (D.subdivisionMarks red)) = D.subdivisionPiece h red (.inr c) 0 :=
        Subtype.ext (next_circle_last (D.webPrefoam h) red (D.subdivisionCircle red)
          (D.subdivisionMarks red) c)
      exact (congrArg (fun z => (D.retainedSubdivision h red z).val) hz).trans
        (RegularContinuation.subdivision_circle_last (D.sewing red).remainingNext
          (D.sewing red).IsRegular (D.outputCircleEquiv red c.val)).symm

/-- Actual marked output adjacency is equivalent to adjacency of the
retained original regular pieces. This includes the last-to-first step
on every regular circle (BHPW (2.19), l.616–620). -/
theorem retainedSubdivision_adjacency (h : D.Compatible) (red : Bool)
    (x y : RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)) :
    next (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red) x.val = y.val ↔
      (D.sewing red).remainingNext (D.retainedSubdivision h red x).val =
        (D.retainedSubdivision h red y).val := by
  constructor
  · intro he
    have hreg := he.symm ▸ y.property
    exact (D.retainedSubdivision_next h red x hreg).symm.trans
      (congrArg (fun z => (D.retainedSubdivision h red z).val)
        (show (⟨_, hreg⟩ : RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red)
          (D.subdivisionMarks red)) = y from Subtype.ext he))
  · intro he
    have hreg := D.next_regular_of_retainedSubdivision h red x
      (he.symm ▸ (D.retainedSubdivision h red y).property)
    exact congrArg Subtype.val ((D.retainedSubdivision h red).injective
      (Subtype.ext ((D.retainedSubdivision_next h red x hreg).trans he)))

/-- Transport an actual retained regular selection into the constructed
marked output boundary (BHPW (2.19), l.616–620). -/
def transportSelection (h : D.Compatible) (red : Bool) {I : Type}
    (ι : I ↪ RegularContinuation.Piece (D.sewing red).IsRegular) :
    I ↪ RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red) :=
  ι.trans (D.retainedSubdivision h red).symm.toEmbedding

/-- Separation of selected closed intervals is preserved by actual
subdivision transport (BHPW (2.19), l.616–620). -/
theorem transportSelection_separated (h : D.Compatible) (red : Bool) {I : Type}
    (ι : I ↪ RegularContinuation.Piece (D.sewing red).IsRegular)
    (hι : ∀ a b, (D.sewing red).remainingNext (ι a).val ≠ (ι b).val) (a b : I) :
    next (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
      (D.transportSelection h red ι a).val ≠ (D.transportSelection h red ι b).val := by
  intro he
  exact hι a b (by simpa [transportSelection] using
    (D.retainedSubdivision_adjacency h red _ _).mp he)

/-- Disjoint retained regular selections remain disjoint in the actual
marked output boundary (BHPW (2.19), l.616–620). -/
theorem transportSelection_disjoint (h : D.Compatible) (red : Bool) {I J : Type}
    (ι : I ↪ RegularContinuation.Piece (D.sewing red).IsRegular)
    (κ : J ↪ RegularContinuation.Piece (D.sewing red).IsRegular)
    (hικ : Disjoint (Set.range ι) (Set.range κ)) :
    Disjoint (Set.range (D.transportSelection h red ι))
      (Set.range (D.transportSelection h red κ)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  exact Set.disjoint_left.mp hικ ⟨a, rfl⟩
    ⟨b, by simpa [transportSelection] using congrArg (D.retainedSubdivision h red) hb⟩

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
