module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedWebFlatten
public import ExoticS4.Lib.Gl2.Blanchet.RegularCircleSupport

/-!
# Actual maximal regular output circles after flattening

Suppress the selected sewing occurrences and characterize the closed
regular components by absence of original ordered binding sides.
The constructed flattening comparison retains all these sides, so it
restricts to the actual maximal regular output circles
(BHPW l.430–432, 478–487, 597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)
  (m : RegularPiece F red D.circleLeft D.marksLeft → ℕ)
  (n : RegularPiece G red D.circleRight D.marksRight → ℕ)
  (hm : ∀ i, m (D.intervalLeft i) = 0) (hn : ∀ i, n (D.intervalRight i) = 0)

/-- Actual remaining boundary circles after flattening, after the
selected occurrences on both sides have been suppressed
(BHPW l.597–620). -/
def flattenRemainingCircleEquiv :
    BoundaryCycles (D.flatten m n hm hn).remainingNext ≃ BoundaryCycles D.remainingNext :=
  (D.flatten m n hm hn).remainingCircleEquiv.symm.trans
    ((D.flattenCircleEquiv m n hm hn).trans D.remainingCircleEquiv)

/-- Nonregular remaining pieces correspond through their actual
original ordered binding-side labels (BHPW Figure 1, l.478–487). -/
def flattenBindingPieceEquiv : (D.flatten m n hm hn).BindingPiece ≃ D.BindingPiece :=
  (D.flatten m n hm hn).originalBindingEquiv.symm.trans D.originalBindingEquiv

/-- Concatenating nested positions fixes each original ordered
binding-side occurrence (BHPW l.478–487, 616–620). -/
theorem flattenAllSegment_binding (s : D.OriginalSide) :
    D.flattenAllSegment m n hm hn
      (RegularSubdivision.first (D.extraMarks m n) (D.originalBindingPiece s).val.val) =
      ((D.flatten m n hm hn).originalBindingPiece s).val.val := by
  cases s with
  | inl s =>
    exact congrArg Sum.inl (flattenSegment_binding F red D.circleLeft D.marksLeft m s)
  | inr s =>
    exact congrArg Sum.inr (flattenSegment_binding G red D.circleRight D.marksRight n s)

/-- Every actual nonregular remaining piece keeps its remaining
boundary circle under flattening (BHPW l.478–487, 616–620). -/
theorem flattenRemainingCircleEquiv_binding (b : (D.flatten m n hm hn).BindingPiece) :
    D.flattenRemainingCircleEquiv m n hm hn ⟦b.val⟧ =
      ⟦(D.flattenBindingPieceEquiv m n hm hn b).val⟧ := by
  obtain ⟨s, rfl⟩ := (D.flatten m n hm hn).originalBindingEquiv.surjective b
  simp only [flattenBindingPieceEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  change D.remainingCircleEquiv (D.flattenCircleEquiv m n hm hn
    ((D.flatten m n hm hn).remainingCircleEquiv.symm
      ⟦((D.flatten m n hm hn).originalBindingPiece s).val⟧)) =
    ⟦(D.originalBindingPiece s).val⟧
  rw [show (D.flatten m n hm hn).remainingCircleEquiv.symm
      ⟦((D.flatten m n hm hn).originalBindingPiece s).val⟧ =
      ⟦((D.flatten m n hm hn).originalBindingPiece s).val.val⟧ from
    (Equiv.symm_apply_eq _).mpr
      ((D.flatten m n hm hn).remainingCircleEquiv_mk _).symm]
  simp only [← D.flattenAllSegment_binding m n hm hn s,
    D.flattenCircleEquiv_mk m n hm hn, RegularSubdivision.first_apply,
    D.remainingCircleEquiv_mk]

/-- Actual maximal regular output circles correspond after suppressing
selected occurrences and all extra marks (BHPW l.430–432, 616–620). -/
def flattenRegularCircleEquiv : (D.flatten m n hm hn).RegularCircle ≃ D.RegularCircle :=
  RegularContinuation.regularCircleCongr
    (D.flatten m n hm hn).remainingNext (D.flatten m n hm hn).IsRegular
    D.remainingNext D.IsRegular (D.flattenRemainingCircleEquiv m n hm hn)
    (D.flattenBindingPieceEquiv m n hm hn)
    (D.flattenRemainingCircleEquiv_binding m n hm hn)

/-- The constructed regular-circle bijection commutes with inclusion
into the actual remaining boundary circles (BHPW l.430–432, 616–620). -/
theorem flattenRegularCircleEquiv_boundary (c : (D.flatten m n hm hn).RegularCircle) :
    (RegularContinuation.circleSupportEquiv D.remainingNext D.IsRegular
      (D.flattenRegularCircleEquiv m n hm hn c)).val =
    D.flattenRemainingCircleEquiv m n hm hn
      (RegularContinuation.circleSupportEquiv
        (D.flatten m n hm hn).remainingNext (D.flatten m n hm hn).IsRegular c).val :=
  RegularContinuation.regularCircleCongr_boundary _ _ _ _ _ _ _ c

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance flattenCircleSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite first-side marked segments (BHPW l.616–620). -/
local instance flattenCircleLeftFintype (k : Regular red D.circleLeft → ℕ) :
    Fintype (Segment F red D.circleLeft k) := Fintype.ofFinite _
/-- Finite second-side marked segments (BHPW l.616–620). -/
local instance flattenCircleRightFintype (k : Regular red D.circleRight → ℕ) :
    Fintype (Segment G red D.circleRight k) := Fintype.ofFinite _

/-- The support characterization keeps the actual sewn-facet
attachment of a regular circle (BHPW l.430–432, 616–620, 728–740). -/
theorem regularCircleFacet_support (c : D.RegularCircle) :
    D.regularCircleFacet c = D.remainingSurface.boundary
      (.inr (RegularContinuation.circleSupportEquiv D.remainingNext D.IsRegular c).val) := by
  induction c using Quotient.inductionOn with
  | h u =>
    rw [RegularContinuation.circleSupportEquiv_mk, regularCircleFacet_mk]
    rfl

/-- Flattening preserves every remaining boundary's actual facet
attachment, after selected occurrences have been suppressed
(BHPW l.478–487, 597–620). -/
theorem flatten_remainingBoundary (c : BoundaryCycles (D.flatten m n hm hn).remainingNext) :
    D.flattenFacetEquiv m n hm hn
      (D.remainingSurface.boundary (.inr (D.flattenRemainingCircleEquiv m n hm hn c))) =
      (D.flatten m n hm hn).remainingSurface.boundary (.inr c) := by
  simpa only [remainingSurface, FacetSurface.reindexBoundary,
    flattenRemainingCircleEquiv, flattenBoundaryEquiv, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply] using
    D.flatten_boundary m n hm hn (.inr ((D.flatten m n hm hn).remainingCircleEquiv.symm c))

/-- Every maximal regular output circle retains its actual attached
connected sewn facet (BHPW l.430–432, 616–620, 728–740). -/
theorem flatten_regularCircleFacet (c : (D.flatten m n hm hn).RegularCircle) :
    D.flattenFacetEquiv m n hm hn
      (D.regularCircleFacet (D.flattenRegularCircleEquiv m n hm hn c)) =
      (D.flatten m n hm hn).regularCircleFacet c := by
  rw [D.regularCircleFacet_support, D.flattenRegularCircleEquiv_boundary,
    D.flatten_remainingBoundary, (D.flatten m n hm hn).regularCircleFacet_support]

end ExoticS4.Gl2.Blanchet.MarkedSewing
