module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCircleRestriction
public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionPositions

/-!
# Replacing the whole-circle selection in an actual marking

When the new whole-circle family is disjoint from the old one, the old
whole circles become unselected regular circles with no inserted marks.
All other regular components keep their original markings. This restores
the first sewing's whole circles in the complementary marked boundary
(BHPW l.430–432, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C S : Type} (circle : C ↪ W.CircleOf red) (selected : S ↪ W.CircleOf red)
  (h : Disjoint (Set.range selected) (Set.range circle))

/-- Retain each old whole-circle sewing component as an actual regular
circle after replacing the whole-circle selection (BHPW l.616–627, 774). -/
def replacedCircle : C ↪ UnselectedCircle red selected where
  toFun c := ⟨circle c, fun hc => Set.disjoint_left.mp h hc ⟨c, rfl⟩⟩
  inj' _ _ hc := circle.injective (congrArg Subtype.val hc)

open Classical in
/-- Preserve every existing regular marking and introduce no marks
on the old whole-circle components (BHPW l.430–432, 616–627, 774). -/
def replacementMarks (n : Regular red circle → ℕ) : Regular red selected → ℕ
  | .inl e => n (.inl e)
  | .inr c => if hc : c.val ∈ Set.range circle then 0 else n (.inr ⟨c.val, hc⟩)

/-- Original edges retain their actual marked positions
(BHPW (2.19), l.616–620). -/
@[simp] theorem replacementMarks_edge (n : Regular red circle → ℕ)
    (e : {e : W.Edge // W.redEdge e = red}) :
    replacementMarks red circle selected n (.inl e) = n (.inl e) := rfl

/-- Every restored whole circle has exactly one regular piece
(BHPW l.430–432, 616–627, 774). -/
@[simp] theorem replacementMarks_replaced (n : Regular red circle → ℕ) (c : C) :
    replacementMarks red circle selected n (.inr (replacedCircle red circle selected h c)) = 0 := by
  exact dite_eq_left ⟨c, rfl⟩

/-- Every other remaining original circle retains its original
marking (BHPW l.430–432, 616–627). -/
theorem replacementMarks_unselected (n : Regular red circle → ℕ)
    (c : UnselectedCircle red selected) (hc : c.val ∉ Set.range circle) :
    replacementMarks red circle selected n (.inr c) = n (.inr ⟨c.val, hc⟩) := by
  simp only [replacementMarks, hc, ↓reduceDIte]

/-- The single actual regular piece on each restored original circle
(BHPW l.430–432, 616–627, 774). -/
def replacedCirclePiece (n : Regular red circle → ℕ) : C ↪
    RegularPiece F red selected (replacementMarks red circle selected n) where
  toFun c := (regularPieceEquiv F red selected (replacementMarks red circle selected n)).symm
    ⟨.inr (replacedCircle red circle selected h c), 0⟩
  inj' _ _ hc := (replacedCircle red circle selected h).injective
    (Sum.inr.inj (congrArg
      (fun x => (regularPieceEquiv F red selected (replacementMarks red circle selected n) x).1)
      hc))

/-- Restored whole circles have no trivalent endpoints or regular
ports of a selected sewing interval (BHPW l.430–432, 616–627). -/
@[simp] theorem replacedCirclePiece_endpoint (n : Regular red circle → ℕ)
    (c : C) (b : Bool) :
    endpoint F red selected (replacementMarks red circle selected n)
      (replacedCirclePiece F red circle selected h n c) b = none := rfl

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance replacedCircleSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.616–627). -/
local instance replacedCircleCornerFintype : Fintype (F.intervals.Segment red) :=
  Fintype.ofFinite _

/-- The restored original circle is a whole closed component in the
actual new marking, rather than an omitted boundary component
(BHPW l.430–432, 616–627, 774). -/
theorem replacedCirclePiece_next (n : Regular red circle → ℕ) (c : C) :
    next F red selected (replacementMarks red circle selected n)
        (replacedCirclePiece F red circle selected h n c).val =
      (replacedCirclePiece F red circle selected h n c).val := by
  have hl : (Fin.last (replacementMarks red circle selected n
      (.inr (replacedCircle red circle selected h c))) :
        Fin (replacementMarks red circle selected n
          (.inr (replacedCircle red circle selected h c)) + 1)) = 0 :=
    Fin.ext (replacementMarks_replaced red circle selected h n c)
  exact (congrArg (fun i => next F red selected (replacementMarks red circle selected n)
    ((regularPieceEquiv F red selected (replacementMarks red circle selected n)).symm
      ⟨.inr (replacedCircle red circle selected h c), i⟩).val) hl.symm).trans
    (next_circle_last F red selected (replacementMarks red circle selected n)
      (replacedCircle red circle selected h c))

variable [Fintype S]

/-- Each restored circle has exactly its original facet attachment
in the actual new marking (BHPW l.478–487, 616–627, 728–740). -/
theorem replacedCirclePiece_facet (n : Regular red circle → ℕ) (c : C) :
    (surface F red selected (replacementMarks red circle selected n)).boundary
        (.inr (.inr ⟦(replacedCirclePiece F red circle selected h n c).val⟧)) =
      (F.surface red).boundary (.inr (.inl (circle c))) :=
  surface_boundary_circle_piece F red selected (replacementMarks red circle selected n)
    (replacedCircle red circle selected h c) 0

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
