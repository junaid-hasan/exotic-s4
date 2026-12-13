module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionPositions

/-!
# Changing the initial marked piece of a regular circle

Independent oriented circle cuts differ by cyclic shifts. The following
permutation rotates each unselected regular circle separately, retaining
all original corner segments, regular edge positions and endpoint labels
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace RegularSubdivision

variable {A : Type} [Fintype A] (p : Equiv.Perm A) (n : A → ℕ)

/-- Subdivision of a fixed original circle is the cyclic rotation of
its marked positions (BHPW l.616–620). -/
theorem next_fixed (a : A) (ha : p a = a) (i : Fin (n a + 1)) :
    next p n ⟨a, i⟩ = ⟨a, finRotate (n a + 1) i⟩ := by
  by_cases hi : i.val < n a
  · simpa only [finRotate_of_lt hi] using next_of_lt p n a i hi
  · have he : i = Fin.last (n a) := Fin.ext (by simp only [Fin.val_last]; omega)
    simp only [he, next_last, finRotate_last, ha, first_apply]

end RegularSubdivision

namespace WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (k : UnselectedCircle red circle → ℕ)

/-- Rotate the initial marked piece of each original regular circle,
fixing every original corner and regular edge position (BHPW l.616–620). -/
def circleCutShift : Equiv.Perm (Segment F red circle n) :=
  Equiv.sigmaCongrRight (fun a => match a with
    | .inl _ => Equiv.refl _
    | .inr c => (finRotate (n (.inr c) + 1)) ^ k c)

/-- Every shifted piece stays on its original boundary segment
(BHPW l.616–620). -/
@[simp] theorem circleCutShift_component (x : Segment F red circle n) :
    (circleCutShift F red circle n k x).1 = x.1 := rfl

/-- Original corner and edge positions are fixed by changing circle cuts
(BHPW Figure 1, l.478–487, l.616–620). -/
@[simp] theorem circleCutShift_corner (a : F.intervals.Segment red)
    (i : Fin (count F red circle n (.inl a) + 1)) :
    circleCutShift F red circle n k ⟨.inl a, i⟩ = ⟨.inl a, i⟩ := rfl

/-- A cut shift is the specified cyclic rotation on every regular circle
(BHPW l.616–620). -/
@[simp] theorem circleCutShift_circle (c : UnselectedCircle red circle)
    (i : Fin (n (.inr c) + 1)) :
    circleCutShift F red circle n k ⟨.inr c, i⟩ =
      ⟨.inr c, (finRotate (n (.inr c) + 1) ^ k c) i⟩ := rfl

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance circleCutFintype1 : Fintype (FacetSide red) := Fintype.ofFinite _

/-- Finite original corner segments (BHPW l.458–487). -/
local instance circleCutFintype2 : Fintype (F.intervals.Segment red) := Fintype.ofFinite _

/-- Finite original regular circles (BHPW l.430–432). -/
local instance circleCutFintype3 : Fintype (UnselectedCircle red circle) := Fintype.ofFinite _

/-- The circle successor uses its cyclic positions (BHPW l.616–620). -/
theorem next_circle_rotate (c : UnselectedCircle red circle)
    (i : Fin (n (.inr c) + 1)) :
    next F red circle n ⟨.inr c, i⟩ = ⟨.inr c, finRotate (n (.inr c) + 1) i⟩ :=
  RegularSubdivision.next_fixed (baseNext F red circle) (count F red circle n) (.inr c) rfl i

/-- Changing a regular circle cut commutes with the actual oriented
boundary successor (BHPW l.616–620). -/
theorem circleCutShift_next (x : Segment F red circle n) :
    circleCutShift F red circle n k (next F red circle n x) =
      next F red circle n (circleCutShift F red circle n k x) := by
  rcases x with ⟨a | c, i⟩
  · by_cases hi : i.val < count F red circle n (.inl a)
    · simp only [circleCutShift_corner,
        RegularSubdivision.next_of_lt (baseNext F red circle) (count F red circle n) _ i hi]
    · have he : i = Fin.last (count F red circle n (.inl a)) :=
        Fin.ext (by simp only [Fin.val_last]; omega)
      simp only [circleCutShift_corner, he, next, RegularSubdivision.next_last,
        baseNext, Equiv.sumCongr_apply, Sum.map_inl, RegularSubdivision.first_apply]
  · change Fin (n (.inr c) + 1) at i
    change circleCutShift F red circle n k (next F red circle n ⟨.inr c, i⟩) =
      next F red circle n ⟨.inr c, (finRotate (n (.inr c) + 1) ^ k c) i⟩
    simp only [next_circle_rotate, circleCutShift_circle]
    exact congrArg (fun r : Equiv.Perm (Fin (n (.inr c) + 1)) =>
      (⟨.inr c, r i⟩ : Segment F red circle n))
        ((pow_succ (finRotate (n (.inr c) + 1)) (k c)).symm.trans
          (pow_succ' (finRotate (n (.inr c) + 1)) (k c)))

/-- Cut shifts preserve regularity, excluding every binding side
(BHPW Figure 1, l.478–487, l.616–620). -/
theorem circleCutShift_regular (x : Segment F red circle n) :
    IsRegular F red circle n (circleCutShift F red circle n k x) ↔
      IsRegular F red circle n x := by
  rcases x with ⟨a | c, i⟩ <;> rfl

/-- The actual regular pieces after changing circle cuts
(BHPW l.616–620). -/
def circleCutShiftPiece : Equiv.Perm (RegularPiece F red circle n) :=
  (circleCutShift F red circle n k).subtypeEquiv (circleCutShift_regular F red circle n k)

/-- Every selected interval retains its original regular component
when the cut on a containing circle changes (BHPW l.616–620). -/
theorem circleCutShiftPiece_component (x : RegularPiece F red circle n) :
    (regularPieceEquiv F red circle n (circleCutShiftPiece F red circle n k x)).1 =
      (regularPieceEquiv F red circle n x).1 := by
  rcases x with ⟨⟨((s | e) | c), i⟩, h⟩ <;> first | exact False.elim h | rfl

/-- A circle has no original trivalent endpoint. All original edge
endpoints stay fixed by a cut shift (BHPW Figure 1, l.478–487, l.616–620). -/
theorem circleCutShiftPiece_endpoint (x : RegularPiece F red circle n) (b : Bool) :
    endpoint F red circle n (circleCutShiftPiece F red circle n k x) b =
      endpoint F red circle n x b := by
  rcases x with ⟨⟨((s | e) | c), i⟩, h⟩ <;> first | exact False.elim h | rfl

variable [Fintype C]

/-- The actual original facet attachment is independent of the initial
piece chosen on a marked circle (BHPW l.478–487, l.616–620). -/
theorem surface_circleCutShift (x : Segment F red circle n) :
    (surface F red circle n).boundary (.inr (.inr ⟦circleCutShift F red circle n k x⟧)) =
      (surface F red circle n).boundary (.inr (.inr ⟦x⟧)) := by
  rcases x with ⟨a | c, i⟩
  · rfl
  · exact (surface_boundary_circle_piece F red circle n c
      ((finRotate (n (.inr c) + 1) ^ k c) i)).trans
        (surface_boundary_circle_piece F red circle n c i).symm

end WebPrefoam.MarkedBoundary

end ExoticS4.Gl2.Blanchet
