module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSewingFlatten

/-!
# Actual sewn boundary circles after flattening

The nested sewing boundary and the actual flattened marked sewing have
explicit conjugate successors. Their actual sewn circles are therefore
identified, retaining original labels (BHPW (2.19), l.597–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)
  (m : RegularPiece F red D.circleLeft D.marksLeft → ℕ)
  (n : RegularPiece G red D.circleRight D.marksRight → ℕ)
  (hm : ∀ i, m (D.intervalLeft i) = 0) (hn : ∀ i, n (D.intervalRight i) = 0)

/-- Finite first-side marked pieces (BHPW l.616–620). -/
local instance flattenBoundaryLeftFintype : Fintype (Segment F red D.circleLeft D.marksLeft) :=
  Fintype.ofFinite _
/-- Finite second-side marked pieces (BHPW l.616–620). -/
local instance flattenBoundaryRightFintype : Fintype (Segment G red D.circleRight D.marksRight) :=
  Fintype.ofFinite _
/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance flattenBoundarySideFintype : Fintype (FacetSide red) := Fintype.ofFinite _

/-- Sewing on the extra input subdivisions and then concatenating is
exactly sewing the computed flattened markings (BHPW l.597–620). -/
theorem flattenAllSegment_next (x : RegularSubdivision.Segment (D.extraMarks m n)) :
    D.flattenAllSegment m n hm hn (D.subdividedSewnNext (D.extraMarks m n) x) =
      (D.flatten m n hm hn).sewnNext (D.flattenAllSegment m n hm hn x) := by
  have h := SewingSubdivision.refinedNext_relabel D.selection (Equiv.sumComm _ _)
    (Equiv.sumCongr (next F red D.circleLeft D.marksLeft)
      (next G red D.circleRight D.marksRight)) (D.extraMarks m n)
    (D.flattenAllSegment m n hm hn)
    (Equiv.sumCongr (next F red D.circleLeft (D.flatten m n hm hn).marksLeft)
      (next G red D.circleRight (D.flatten m n hm hn).marksRight))
    (D.flattenAllSegment_inputNext m n hm hn) x
  rw [D.flattenAllSegment_selection m n hm hn] at h
  exact h.trans (congrArg (fun p => p (D.flattenAllSegment m n hm hn x))
    (D.flatten m n hm hn).originalSewnNext_eq)


/-- The actual sewn circles in the flattened marking are the original
sewn circles, with no proposed circle bijection assumed (BHPW l.597–620). -/
def flattenCircleEquiv : BoundaryCycles (D.flatten m n hm hn).sewnNext ≃
    BoundaryCycles D.sewnNext :=
  (BoundaryCycles.congr _ _ (D.flattenAllSegment m n hm hn)
    (D.flattenAllSegment_next m n hm hn)).symm.trans
      (D.subdividedSewnCircleEquiv (D.extraMarks m n) (D.extraMarks_selected m n hm hn))

/-- Each actual flattened piece belongs to its original sewn circle,
even across a sewing interval (BHPW l.597–620). -/
@[simp] theorem flattenCircleEquiv_mk
    (x : RegularSubdivision.Segment (D.extraMarks m n)) :
    D.flattenCircleEquiv m n hm hn ⟦D.flattenAllSegment m n hm hn x⟧ = ⟦x.1⟧ := by
  change D.subdividedSewnCircleEquiv (D.extraMarks m n) (D.extraMarks_selected m n hm hn)
    ⟦(D.flattenAllSegment m n hm hn).symm (D.flattenAllSegment m n hm hn x)⟧ = ⟦x.1⟧
  simp only [Equiv.symm_apply_apply, subdividedSewnCircleEquiv_mk]

end ExoticS4.Gl2.Blanchet.MarkedSewing
