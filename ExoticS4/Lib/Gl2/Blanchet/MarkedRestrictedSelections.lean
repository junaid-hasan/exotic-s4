module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCircleRestriction

/-!
# Interval selections after removing whole regular circles

Exactly the pieces avoiding the selected whole circles remain selectable.
Restricting a separated interval selection preserves its endpoints and
facet attachments (BHPW (2.19), l.616–620; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C S : Type} (circle : C ↪ W.CircleOf red) (selected : S ↪ W.CircleOf red)
  (h : Set.range circle ⊆ Set.range selected) (n : Regular red circle → ℕ)

/-- A regular piece avoids a whole-circle selection precisely when its
original circle, if any, is unselected (BHPW (2.19), l.616–620). -/
def AvoidsCircles (x : RegularPiece F red circle n) : Prop :=
  ∀ c, (regularPieceEquiv F red circle n x).1 = .inr c → c.val ∉ Set.range selected

/-- Recover a piece in the restricted marking from its actual original
occurrence avoiding the removed circles (BHPW (2.19), l.616–620). -/
def removeCircles (x : RegularPiece F red circle n)
    (hx : AvoidsCircles F red circle selected n x) :
    RegularPiece F red selected (restrictedMarks red circle selected h n) :=
  match x with
  | ⟨⟨.inl (.inl _), _⟩, hx⟩ => False.elim hx
  | ⟨⟨.inl (.inr e), i⟩, _⟩ => ⟨⟨.inl (.inr e), i⟩, trivial⟩
  | ⟨⟨.inr c, i⟩, _⟩ => ⟨⟨.inr ⟨c.val, hx c rfl⟩, i⟩, trivial⟩

/-- Removing circles and then including the remaining piece recovers
its exact original marked occurrence (BHPW (2.19), l.616–620). -/
@[simp] theorem restrictPiece_removeCircles (x : RegularPiece F red circle n)
    (hx : AvoidsCircles F red circle selected n x) :
    restrictPiece F red circle selected h n (removeCircles F red circle selected h n x hx) = x := by
  rcases x with ⟨⟨((s | e) | c), i⟩, hr⟩
  · exact False.elim hr
  · rfl
  · rfl

/-- Every piece in the restricted marking avoids the selected whole
circles (BHPW (2.19), l.616–620). -/
theorem restrictPiece_avoids
    (x : RegularPiece F red selected (restrictedMarks red circle selected h n)) :
    AvoidsCircles F red circle selected n (restrictPiece F red circle selected h n x) := by
  rcases x with ⟨⟨((s | e) | c), i⟩, hx⟩
  · exact False.elim hx
  · intro c hc
    cases hc
  · intro d hd
    have he : restrictCircle red circle selected h c = d := Sum.inr.inj hd
    exact he ▸ c.property

/-- The actual restricted marking contains exactly the original pieces
avoiding the selected whole circles (BHPW (2.19), l.616–620). -/
def restrictedPieceEquiv :
    RegularPiece F red selected (restrictedMarks red circle selected h n) ≃
      {x : RegularPiece F red circle n // AvoidsCircles F red circle selected n x} where
  toFun x := ⟨restrictPiece F red circle selected h n x,
    restrictPiece_avoids F red circle selected h n x⟩
  invFun x := removeCircles F red circle selected h n x.val x.property
  left_inv _ :=  (restrictPiece F red circle selected h n).injective
    (restrictPiece_removeCircles F red circle selected h n _ _)
  right_inv _ :=  Subtype.ext (restrictPiece_removeCircles F red circle selected h n _ _)

/-- Restrict an actual interval selection disjoint from the selected
whole circles (BHPW (2.19), l.616–620). -/
def restrictedSelection {I : Type} (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle selected n (ι i)) :
    I ↪ RegularPiece F red selected (restrictedMarks red circle selected h n) where
  toFun i := removeCircles F red circle selected h n (ι i) (hι i)
  inj' a b he := ι.injective (by
    simpa only [restrictPiece_removeCircles] using
      congrArg (restrictPiece F red circle selected h n) he)

/-- Inclusion of a restricted interval selection recovers its original
selected marked piece (BHPW (2.19), l.616–620). -/
@[simp] theorem restrictedSelection_include {I : Type} (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle selected n (ι i)) (i : I) :
    restrictPiece F red circle selected h n
      (restrictedSelection F red circle selected h n ι hι i) = ι i :=
  restrictPiece_removeCircles F red circle selected h n _ _

/-- Whole-circle removal retains the original trivalent endpoints and
regular ports of every selected interval (BHPW l.478–487, 616–620). -/
theorem restrictedSelection_endpoint {I : Type} (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle selected n (ι i)) (i : I) (b : Bool) :
    endpoint F red selected (restrictedMarks red circle selected h n)
        (restrictedSelection F red circle selected h n ι hι i) b =
      endpoint F red circle n (ι i) b := by
  rw [← restrictPiece_endpoint F red circle selected h n]
  exact congrArg (fun x => endpoint F red circle n x b)
    (restrictPiece_removeCircles F red circle selected h n _ _)

/-- Original interval separation survives whole-circle removal; no
new separation assumption is imposed on the restricted marking
(BHPW (2.19), l.616–620). -/
theorem restrictedSelection_separated {I : Type} (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle selected n (ι i))
    (hsep : ∀ a b, next F red circle n (ι a).val ≠ (ι b).val) (a b : I) :
    next F red selected (restrictedMarks red circle selected h n)
        (restrictedSelection F red circle selected h n ι hι a).val ≠
      (restrictedSelection F red circle selected h n ι hι b).val := by
  intro he
  have he' := (restrictPiece_adjacency F red circle selected h n _ _).mpr he
  rw [restrictedSelection_include, restrictedSelection_include] at he'
  exact hsep a b he'

/-- Ordered binding sides are finite (BHPW Figure 1, l.478–487). -/
local instance restrictedSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Original corner segments are finite (BHPW l.616–620). -/
local instance restrictedCornerFintype : Fintype (F.intervals.Segment red) := Fintype.ofFinite _
/-- Marked original circles are finite (BHPW l.616–620). -/
local instance restrictedCircleFintype {T : Type} (ι : T ↪ W.CircleOf red) :
    Fintype (UnselectedCircle red ι) := Fintype.ofFinite _

variable [Fintype C] [Fintype S]

/-- Restricting the marking retains the actual cut-facet attachment of
all surviving regular pieces (BHPW l.616–620, 728–740). -/
theorem restrictPiece_facet
    (x : RegularPiece F red selected (restrictedMarks red circle selected h n)) :
    (surface F red circle n).boundary
        (.inr (.inr ⟦(restrictPiece F red circle selected h n x).val⟧)) =
      (surface F red selected (restrictedMarks red circle selected h n)).boundary
        (.inr (.inr ⟦x.val⟧)) := by
  rcases x with ⟨⟨((s | e) | c), i⟩, hx⟩
  · exact False.elim hx
  · exact (surface_boundary_segment F red circle n (.inr e) _).trans
      (surface_boundary_segment F red selected
        (restrictedMarks red circle selected h n) (.inr e) i).symm
  · exact (surface_boundary_circle_piece F red circle n
      (restrictCircle red circle selected h c) _).trans
        (surface_boundary_circle_piece F red selected
          (restrictedMarks red circle selected h n) c i).symm

/-- The selected interval's original facet attachment is unchanged
when disjoint whole circles are removed (BHPW l.616–620, 728–740). -/
theorem restrictedSelection_facet {I : Type} (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle selected n (ι i)) (i : I) :
    (surface F red selected (restrictedMarks red circle selected h n)).boundary
        (.inr (.inr ⟦(restrictedSelection F red circle selected h n ι hι i).val⟧)) =
      (surface F red circle n).boundary (.inr (.inr ⟦(ι i).val⟧)) := by
  have he := restrictPiece_facet F red circle selected h n
    (restrictedSelection F red circle selected h n ι hι i)
  rw [restrictedSelection_include] at he
  exact he.symm

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
