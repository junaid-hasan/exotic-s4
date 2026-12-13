module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCirclePieces
public import ExoticS4.Lib.Gl2.Blanchet.MarkedResidualIntervals
public import ExoticS4.Lib.Gl2.Blanchet.RegularCircleEmbedding

/-!
# Untouched original circles in marked open composition

An original regular circle disjoint from the selected intervals remains
an actual output circle. Both input families are embedded together, so
no two such circles are identified by sewing
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)

/-- An original first-input regular circle is untouched when none of
the selected sewing intervals lies on it (BHPW (2.19), l.616–620). -/
abbrev UntouchedLeftCircle :=
  {c : UnselectedCircle red D.circleLeft // ∀ e,
    (regularPieceEquiv F red D.circleLeft D.marksLeft (D.intervalLeft e)).1 ≠ .inr c}

/-- The corresponding actual untouched circles of the second input
(BHPW (2.19), l.616–620). -/
abbrev UntouchedRightCircle :=
  {c : UnselectedCircle red D.circleRight // ∀ e,
    (regularPieceEquiv G red D.circleRight D.marksRight (D.intervalRight e)).1 ≠ .inr c}

/-- Use the finite original untouched circle indices (BHPW l.616–620). -/
local instance untouchedLeftFintype : Fintype D.UntouchedLeftCircle := Fintype.ofFinite _
/-- Use the finite second-input untouched circle indices (BHPW l.616–620). -/
local instance untouchedRightFintype : Fintype D.UntouchedRightCircle := Fintype.ofFinite _

/-- Include untouched first-input circles in their existing marking
(BHPW (2.19), l.616–620). -/
def untouchedLeft : D.UntouchedLeftCircle ↪ UnselectedCircle red D.circleLeft :=
  Function.Embedding.subtype _

/-- Include untouched second-input circles in their existing marking
(BHPW (2.19), l.616–620). -/
def untouchedRight : D.UntouchedRightCircle ↪ UnselectedCircle red D.circleRight :=
  Function.Embedding.subtype _

/-- Every marked piece on an untouched first-input circle is unselected
(BHPW (2.19), l.616–620). -/
theorem untouchedLeft_not_selected
    (x : CirclePiece red D.circleLeft D.marksLeft D.untouchedLeft) :
    circlePiece F red D.circleLeft D.marksLeft D.untouchedLeft x ∉ Set.range D.intervalLeft := by
  rintro ⟨e, he⟩
  exact x.1.property e (congrArg (fun y =>
    (regularPieceEquiv F red D.circleLeft D.marksLeft y).1) he)

/-- Every marked piece on an untouched second-input circle is unselected
(BHPW (2.19), l.616–620). -/
theorem untouchedRight_not_selected
    (x : CirclePiece red D.circleRight D.marksRight D.untouchedRight) :
    circlePiece G red D.circleRight D.marksRight D.untouchedRight x ∉
      Set.range D.intervalRight := by
  rintro ⟨e, he⟩
  exact x.1.property e (congrArg (fun y =>
    (regularPieceEquiv G red D.circleRight D.marksRight y).1) he)

/-- All actual pieces of untouched circles, retaining their input
occurrence (BHPW (2.19), l.616–620). -/
abbrev UntouchedPiece :=
  CirclePiece red D.circleLeft D.marksLeft D.untouchedLeft ⊕
    CirclePiece red D.circleRight D.marksRight D.untouchedRight

/-- The original oriented successor on all untouched circle pieces
(BHPW (2.19), l.616–620). -/
abbrev untouchedNext : Equiv.Perm D.UntouchedPiece :=
  Equiv.Perm.sumCongr (circleNext red D.circleLeft D.marksLeft D.untouchedLeft)
    (circleNext red D.circleRight D.marksRight D.untouchedRight)

/-- Embed all untouched original circle pieces in the actual retained
regular boundary (BHPW (2.19), l.616–620). -/
def untouchedPiece : D.UntouchedPiece ↪ RegularContinuation.Piece D.IsRegular where
  toFun := Sum.elim
    (fun x => D.residualLeft ⟨circlePiece F red D.circleLeft D.marksLeft D.untouchedLeft x,
      D.untouchedLeft_not_selected x⟩)
    (fun x => D.residualRight ⟨circlePiece G red D.circleRight D.marksRight D.untouchedRight x,
      D.untouchedRight_not_selected x⟩)
  inj' := by
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl ((circlePiece F red D.circleLeft D.marksLeft D.untouchedLeft).injective
        (congrArg Subtype.val (D.residualLeft.injective he)))
    · exact False.elim (Sum.inl_ne_inr (congrArg (fun z => z.val.val) he))
    · exact False.elim (Sum.inr_ne_inl (congrArg (fun z => z.val.val) he))
    · exact congrArg Sum.inr
        ((circlePiece G red D.circleRight D.marksRight D.untouchedRight).injective
        (congrArg Subtype.val (D.residualRight.injective he)))

/-- Untouched circles follow precisely their original oriented
successors in the actual sewn boundary (BHPW (2.19), l.616–620). -/
theorem untouchedPiece_next (x : D.UntouchedPiece) :
    D.remainingNext (D.untouchedPiece x).val = (D.untouchedPiece (D.untouchedNext x)).val := by
  cases x with
  | inl x =>
    exact (D.residualLeft_adjacency _ _).mpr
      (circlePiece_next F red D.circleLeft D.marksLeft D.untouchedLeft x)
  | inr x =>
    exact (D.residualRight_adjacency _ _).mpr
      (circlePiece_next G red D.circleRight D.marksRight D.untouchedRight x)

/-- The cycles of untouched pieces are exactly the original untouched
circles from both inputs (BHPW (2.19), l.616–620). -/
def untouchedCycleEquiv : BoundaryCycles D.untouchedNext ≃
    D.UntouchedLeftCircle ⊕ D.UntouchedRightCircle :=
  (Equiv.Perm.sameCycleQuotientSumCongrEquiv _ _).trans
    (Equiv.sumCongr (circlePieceCycles red D.circleLeft D.marksLeft D.untouchedLeft)
      (circlePieceCycles red D.circleRight D.marksRight D.untouchedRight))

/-- Untouched original circles embed jointly into the actual regular
output circles. This proves disjointness between the two original
families, rather than assuming it (BHPW (2.19), l.616–620). -/
def untouchedCircles : D.UntouchedLeftCircle ⊕ D.UntouchedRightCircle ↪ D.RegularCircle :=
  D.untouchedCycleEquiv.symm.toEmbedding.trans
    (RegularContinuation.embeddedCircles D.untouchedNext D.remainingNext D.IsRegular
      D.untouchedPiece D.untouchedPiece_next)

end ExoticS4.Gl2.Blanchet.MarkedSewing
