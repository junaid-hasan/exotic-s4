module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlattenRegularCircles
public import ExoticS4.Lib.Gl2.Blanchet.SubdivisionSelection
public import ExoticS4.Lib.Gl2.Blanchet.RegularRefinement

/-!
# Remaining marked pieces after flattening

The actual remaining pieces after flattening are precisely subdivisions
of the original remaining pieces, including across a suppressed sewing
occurrence (BHPW l.597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)
  (m : RegularPiece F red D.circleLeft D.marksLeft → ℕ)
  (n : RegularPiece G red D.circleRight D.marksRight → ℕ)
  (hm : ∀ i, m (D.intervalLeft i) = 0) (hn : ∀ i, n (D.intervalRight i) = 0)

/-- Extra regular marks restricted to actual remaining pieces
(BHPW l.616–620). -/
def remainingExtraMarks (x : D.RemainingSegment) : ℕ := D.extraMarks m n x.val

/-- The actual remaining-segment bijection after all selected
occurrences have been suppressed (BHPW l.616–620). -/
def flattenRemainingSegment :
    RegularSubdivision.Segment (D.remainingExtraMarks m n) ≃
      (D.flatten m n hm hn).RemainingSegment :=
  (RegularSubdivision.unselectedEquiv D.selection (D.extraMarks m n)
    (D.extraMarks_selected m n hm hn)).trans
    ((D.flattenAllSegment m n hm hn).subtypeEquiv (fun _ => not_congr
      ⟨fun ⟨i, hi⟩ => ⟨i, (D.flattenAllSegment_selected m n hm hn i).symm.trans
        (congrArg (D.flattenAllSegment m n hm hn) hi)⟩,
        fun ⟨i, hi⟩ => ⟨i, (D.flattenAllSegment m n hm hn).injective
          ((D.flattenAllSegment_selected m n hm hn i).trans hi)⟩⟩))

/-- The remaining-segment map is the actual concatenation on the
original occurrences (BHPW l.616–620). -/
@[simp] theorem flattenRemainingSegment_val
    (x : RegularSubdivision.Segment (D.remainingExtraMarks m n)) :
    (D.flattenRemainingSegment m n hm hn x).val =
      D.flattenAllSegment m n hm hn ⟨x.1.val, x.2⟩ := rfl

/-- Flattening preserves and reflects regularity on every retained
piece (BHPW l.478–487, 616–620). -/
theorem flattenRemainingSegment_regular
    (x : RegularSubdivision.Segment (D.remainingExtraMarks m n)) :
    (D.flatten m n hm hn).IsRegular (D.flattenRemainingSegment m n hm hn x) ↔
      D.IsRegular x.1 := by
  rcases x with ⟨⟨x | y, hx⟩, i⟩
  · exact flattenSegment_regular F red D.circleLeft D.marksLeft m ⟨x, i⟩
  · exact flattenSegment_regular G red D.circleRight D.marksRight n ⟨y, i⟩

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance flattenRetainedSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite first-side marked segments (BHPW l.616–620). -/
local instance flattenRetainedLeftFintype (k : Regular red D.circleLeft → ℕ) :
    Fintype (Segment F red D.circleLeft k) := Fintype.ofFinite _
/-- Finite second-side marked segments (BHPW l.616–620). -/
local instance flattenRetainedRightFintype (k : Regular red D.circleRight → ℕ) :
    Fintype (Segment G red D.circleRight k) := Fintype.ofFinite _

/-- Concatenation intertwines the subdivision of the actual sewn
successor with the actual flattened sewn successor (BHPW l.597–620). -/
theorem flattenAllSegment_subdivisionNext
    (x : RegularSubdivision.Segment (D.extraMarks m n)) :
    D.flattenAllSegment m n hm hn (RegularSubdivision.next D.sewnNext (D.extraMarks m n) x) =
      (D.flatten m n hm hn).sewnNext (D.flattenAllSegment m n hm hn x) :=
  (congrArg (D.flattenAllSegment m n hm hn)
    (D.subdividedSewnNext_eq (D.extraMarks m n) (D.extraMarks_selected m n hm hn) x)).symm.trans
      (D.flattenAllSegment_next m n hm hn x)

/-- Suppression crosses precisely one selected occurrence whenever
the actual sewn successor meets it (BHPW l.597–620). -/
theorem remainingNext_skip_selected (x : D.RemainingSegment) (i : D.Interval ⊕ D.Interval)
    (h : D.sewnNext x.val = D.selection i) :
    (D.remainingNext x).val = D.sewnNext (D.selection i) := by
  let y : D.RemainingSegment := ⟨D.sewnNext (D.selection i), D.next_selected_not_selected i⟩
  have hx : D.suppressionNext (.inl x) = .inr i := D.partition.injective
    ((D.partition_next (.inl x)).trans h)
  have hy : D.suppressionNext (.inr i) = .inl y := D.partition.injective
    (D.partition_next (.inr i))
  exact congrArg Subtype.val (D.suppressionNext.trace_apply_of_apply_inl_eq_inr hx ⟨0, hy⟩)

/-- The last added position reaches the first position on its actual
sewn successor before suppression (BHPW l.616–620). -/
theorem flattenRemainingSegment_sewnNext_last (x : D.RemainingSegment) :
    (D.flatten m n hm hn).sewnNext
      (D.flattenRemainingSegment m n hm hn
        ⟨x, Fin.last (D.remainingExtraMarks m n x)⟩).val =
    D.flattenAllSegment m n hm hn
      (RegularSubdivision.first (D.extraMarks m n) (D.sewnNext x.val)) :=
  (D.flattenAllSegment_subdivisionNext m n hm hn
    ⟨x.val, Fin.last (D.remainingExtraMarks m n x)⟩).symm.trans
    (congrArg (D.flattenAllSegment m n hm hn)
      (RegularSubdivision.next_last D.sewnNext (D.extraMarks m n) x.val))

/-- A selected occurrence has no extra internal position, so its
flattened successor retains its original sewn successor (BHPW l.597–620). -/
theorem flattenAllSegment_sewnNext_selected (i : D.Interval ⊕ D.Interval) :
    (D.flatten m n hm hn).sewnNext ((D.flatten m n hm hn).selection i) =
      D.flattenAllSegment m n hm hn
        (RegularSubdivision.first (D.extraMarks m n) (D.sewnNext (D.selection i))) := by
  have h := D.flattenAllSegment_subdivisionNext m n hm hn
    (RegularSubdivision.first (D.extraMarks m n) (D.selection i))
  simpa only [RegularSubdivision.next_zero D.sewnNext (D.extraMarks m n)
    (D.selection i) (D.extraMarks_selected m n hm hn i), D.flattenAllSegment_selected] using h.symm

/-- After selected occurrences are suppressed, the final subdivision
position reaches the initial position on the original remaining successor
(BHPW l.597–620). -/
theorem flattenRemainingSegment_last (x : D.RemainingSegment) :
    (D.flatten m n hm hn).remainingNext
      (D.flattenRemainingSegment m n hm hn
        ⟨x, Fin.last (D.remainingExtraMarks m n x)⟩) =
      D.flattenRemainingSegment m n hm hn ⟨D.remainingNext x, 0⟩ := by
  classical
  by_cases h : D.sewnNext x.val ∈ Set.range D.selection
  · obtain ⟨i, hi⟩ := h
    have ho := D.remainingNext_skip_selected x i hi.symm
    have hs := D.flattenRemainingSegment_sewnNext_last m n hm hn x
    rw [← hi, D.flattenAllSegment_selected] at hs
    have ht := (D.flatten m n hm hn).remainingNext_skip_selected _ i hs
    apply Subtype.ext
    change ((D.flatten m n hm hn).remainingNext _).val =
      D.flattenAllSegment m n hm hn
        (RegularSubdivision.first (D.extraMarks m n) (D.remainingNext x).val)
    rw [ho]
    exact ht.trans (D.flattenAllSegment_sewnNext_selected m n hm hn i)
  · have ho : D.remainingNext x = ⟨D.sewnNext x.val, h⟩ :=
      D.remainingNext_of_sewnNext rfl
    rw [ho]
    exact (D.flatten m n hm hn).remainingNext_of_sewnNext
      (D.flattenRemainingSegment_sewnNext_last m n hm hn x)

/-- Finite original remaining occurrences (BHPW l.616–620). -/
local instance flattenRetainedFintype : Fintype D.RemainingSegment := Fintype.ofFinite _

set_option maxHeartbeats 800000 in
-- Comparing both dependent segment types normalizes their flattened marking counts.
/-- Flattening conjugates the actual remaining successor with the
subdivision of the original remaining successor, including continuation
across selected sewing occurrences (BHPW l.597–620). -/
theorem flattenRemainingSegment_next
    (x : RegularSubdivision.Segment (D.remainingExtraMarks m n)) :
    D.flattenRemainingSegment m n hm hn
      (RegularSubdivision.next D.remainingNext (D.remainingExtraMarks m n) x) =
      (D.flatten m n hm hn).remainingNext (D.flattenRemainingSegment m n hm hn x) := by
  rcases x with ⟨a, i⟩
  by_cases hi : i.val < D.remainingExtraMarks m n a
  · have hs := D.flattenAllSegment_subdivisionNext m n hm hn ⟨a.val, i⟩
    rw [RegularSubdivision.next_of_lt D.sewnNext (D.extraMarks m n) a.val i hi] at hs
    rw [RegularSubdivision.next_of_lt D.remainingNext (D.remainingExtraMarks m n) a i hi]
    exact ((D.flatten m n hm hn).remainingNext_of_sewnNext
      (x := D.flattenRemainingSegment m n hm hn ⟨a, i⟩)
      (y := D.flattenRemainingSegment m n hm hn ⟨a, ⟨i.val + 1, by omega⟩⟩) hs.symm).symm
  · have he : i = Fin.last (D.remainingExtraMarks m n a) :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    simpa only [he, RegularSubdivision.next_last, RegularSubdivision.first_apply] using
      (D.flattenRemainingSegment_last m n hm hn a).symm

end ExoticS4.Gl2.Blanchet.MarkedSewing
