module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionFlatten
public import ExoticS4.Lib.Gl2.Blanchet.SewingSubdivision
public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingInterface

/-!
# Selected intervals in flattened marked boundaries

When no extra mark is inserted inside a selected interval, its single
new piece retains the original regular component and both original
trivalent endpoints. The selected closed intervals remain separated
(BHPW Figure 1, l.478–487, (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (m : RegularPiece F red circle n → ℕ)

/-- Extending the extra counts does not change any regular piece's
specified count (BHPW (2.19), l.616–620). -/
@[simp] theorem extraCount_regular (x : RegularPiece F red circle n) :
    extraCount F red circle n m x.val = m x := by
  rcases x with ⟨⟨(s | e) | c, i⟩, h⟩ <;> first | exact False.elim h | rfl

/-- Embed an old regular piece by its initial new piece in the actual
flattened marking (BHPW (2.19), l.616–620). -/
def firstFlattenPiece : RegularPiece F red circle n ↪
    RegularPiece F red circle (flattenMarks F red circle n m) where
  toFun x := ⟨flattenSegment F red circle n m
    (RegularSubdivision.first (extraCount F red circle n m) x.val),
    (flattenSegment_regular F red circle n m _).mpr x.property⟩
  inj' _ _ h := Subtype.ext (congrArg Sigma.fst
    ((flattenSegment F red circle n m).injective (congrArg Subtype.val h)))

/-- The embedded initial piece has its explicit flattened position
(BHPW (2.19), l.616–620). -/
theorem firstFlattenPiece_position (x : RegularPiece F red circle n) :
    (firstFlattenPiece F red circle n m x).val.2.val =
      (RegularSubdivision.flattenPosition (count F red circle n)
        (extraCount F red circle n m) x.val.1 ⟨x.val.2, 0⟩).val := rfl

/-- The original regular component is unchanged by selecting its
initial new piece (BHPW (2.19), l.616–620). -/
theorem firstFlattenPiece_component (x : RegularPiece F red circle n) :
    (regularPieceEquiv F red circle (flattenMarks F red circle n m)
      (firstFlattenPiece F red circle n m x)).1 =
    (regularPieceEquiv F red circle n x).1 := by
  rcases x with ⟨⟨(s | e) | c, i⟩, h⟩ <;> first | exact False.elim h | rfl

/-- An unsubdivided selected interval keeps each original trivalent
endpoint, in its original orientation (BHPW l.478–487, l.616–620). -/
theorem firstFlattenPiece_endpoint (x : RegularPiece F red circle n) (hm : m x = 0)
    (b : Bool) :
    endpoint F red circle (flattenMarks F red circle n m)
      (firstFlattenPiece F red circle n m x) b = endpoint F red circle n x b := by
  rcases x with ⟨⟨(s | e) | c, i⟩, h⟩
  · exact False.elim h
  · cases b
    · change (if (firstFlattenPiece F red circle n m ⟨⟨.inl (.inr e), i⟩, h⟩).val.2.val = 0
          then some (e.val, false) else none) =
        (if i.val = 0 then some (e.val, false) else none)
      simp only [firstFlattenPiece_position, RegularSubdivision.flattenPosition_first_zero_iff]
    · change (if (firstFlattenPiece F red circle n m ⟨⟨.inl (.inr e), i⟩, h⟩).val.2.val =
          RegularSubdivision.flattenCount (count F red circle n) (extraCount F red circle n m)
            (.inl (.inr e)) then some (e.val, true) else none) =
        (if i.val = n (.inl e) then some (e.val, true) else none)
      rw [firstFlattenPiece_position]
      exact if_congr (RegularSubdivision.flattenPosition_first_last_iff
        (count F red circle n) (extraCount F red circle n m) (.inl (.inr e)) i hm) rfl rfl
  · rfl

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance flattenSelectionSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.616–620). -/
local instance flattenSelectionCornerFintype : Fintype (F.intervals.Segment red) :=
  Fintype.ofFinite _
/-- Finite original regular circles (BHPW l.430–432, l.616–620). -/
local instance flattenSelectionCircleFintype : Fintype (UnselectedCircle red circle) :=
  Fintype.ofFinite _
/-- Finite actual marked segments (BHPW l.616–620). -/
local instance flattenSelectionSegmentFintype : Fintype (Segment F red circle n) :=
  Fintype.ofFinite _

/-- Selected closed intervals stay separated after the actual marking
is flattened, including cyclic wraparound (BHPW l.616–620). -/
theorem firstFlattenPiece_separated {I : Type} (ι : I ↪ RegularPiece F red circle n)
    (hsep : ∀ a b, next F red circle n (ι a).val ≠ (ι b).val)
    (hm : ∀ a, m (ι a) = 0) (a b : I) :
    next F red circle (flattenMarks F red circle n m)
      (firstFlattenPiece F red circle n m (ι a)).val ≠
        (firstFlattenPiece F red circle n m (ι b)).val := by
  intro he
  have hn : extraCount F red circle n m (ι a).val = 0 :=
    (extraCount_regular F red circle n m (ι a)).trans (hm a)
  have hs := flattenSegment_next F red circle n m
    (RegularSubdivision.first (extraCount F red circle n m) (ι a).val)
  rw [RegularSubdivision.next_zero (next F red circle n) (extraCount F red circle n m) _ hn] at hs
  exact hsep a b (congrArg Sigma.fst ((flattenSegment F red circle n m).injective (hs.trans he)))

/-- Flattening fixes each actual ordered binding occurrence
(BHPW Figure 1, l.478–487, l.616–620). -/
theorem flattenSegment_binding (s : F.intervals.Interval × FacetSide red) :
    flattenSegment F red circle n m
      (RegularSubdivision.first (extraCount F red circle n m)
        (bindingPiece F red circle n s)) =
      bindingPiece F red circle (flattenMarks F red circle n m) s :=
  congrArg (RegularSubdivision.countEquiv _ (flattenMarks_count F red circle n m))
    (RegularSubdivision.flatten_first (count F red circle n) (extraCount F red circle n m)
      (.inl (.inl s)))

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
