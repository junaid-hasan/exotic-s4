module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionAdjacency

/-!
# Retained interval selections from the original marked boundaries

A disjoint second interval selection remains separated after the first
sewing. Subdivision transport gives actual marked output intervals
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)

/-- An unselected second-input segment remains an actual segment after
sewing (BHPW (2.19), l.616–620). -/
theorem right_not_selected (x : Segment G red D.circleRight D.marksRight)
    (hx : x ∉ Set.range D.rightPiece) : Sum.inr x ∉ Set.range D.selection := by
  rintro ⟨a | b, hb⟩
  · exact Sum.inl_ne_inr hb
  · exact hx ⟨b, Sum.inr.inj hb⟩

/-- Include an actual unselected second-input segment in the retained
boundary (BHPW (2.19), l.616–620). -/
def residualRightSegment (x : Segment G red D.circleRight D.marksRight)
    (hx : x ∉ Set.range D.rightPiece) : D.RemainingSegment :=
  ⟨.inr x, D.right_not_selected x hx⟩

/-- Every unselected second-input regular piece retains its original
occurrence and regularity (BHPW (2.19), l.616–620). -/
def residualRight :
    {x : RegularPiece G red D.circleRight D.marksRight // x ∉ Set.range D.intervalRight} ↪
      RegularContinuation.Piece D.IsRegular where
  toFun x := ⟨D.residualRightSegment x.val.val (fun ⟨e, he⟩ =>
    x.property ⟨e, Subtype.ext he⟩), x.val.property⟩
  inj' _ _ h := Subtype.ext (Subtype.ext (Sum.inr.inj
    (congrArg (fun z => z.val.val) h)))

/-- For two retained pieces of the second input, adjacency after sewing
is exactly their original adjacency. Crossing a first sewing interval
exits on the first input, so cannot create another second-input adjacency
(BHPW (2.19), l.616–620). -/
theorem residualRight_adjacency
    (x y : {x : RegularPiece G red D.circleRight D.marksRight // x ∉ Set.range D.intervalRight}) :
    D.remainingNext (D.residualRight x).val = (D.residualRight y).val ↔
      next G red D.circleRight D.marksRight x.val.val = y.val.val := by
  by_cases hs : next G red D.circleRight D.marksRight x.val.val ∈ Set.range D.rightPiece
  · obtain ⟨e, he⟩ := hs
    have hx : (D.residualRight x).val = D.portBeforeRemaining e true :=
      Subtype.ext (congrArg Sum.inr
        ((Equiv.eq_symm_apply (next G red D.circleRight D.marksRight)).mpr he.symm))
    exact iff_of_false
      (fun hh => by
        have hcross := ((congrArg D.remainingNext hx).trans
          (D.remainingNext_port e true)).symm.trans hh
        exact Sum.inl_ne_inr (by
          simpa only [portAfterRemaining, portAfter_true, residualRight,
            residualRightSegment, Function.Embedding.coeFn_mk] using congrArg Subtype.val hcross))
      (fun hh => y.property ⟨e, Subtype.ext (he.trans hh)⟩)
  · have hn : D.remainingNext (D.residualRight x).val =
        D.residualRightSegment (next G red D.circleRight D.marksRight x.val.val) hs :=
      D.remainingNext_of_sewnNext (D.sewnNext_remaining (D.residualRight x).val)
    exact ⟨fun hh => Sum.inr.inj (congrArg Subtype.val (hn.symm.trans hh)),
      fun hh => hn.trans (Subtype.ext (congrArg Sum.inr hh))⟩

/-- An unselected first-input segment remains an actual segment after
sewing (BHPW (2.19), l.616–620). -/
theorem left_not_selected (x : Segment F red D.circleLeft D.marksLeft)
    (hx : x ∉ Set.range D.leftPiece) : Sum.inl x ∉ Set.range D.selection := by
  rintro ⟨a | b, hb⟩
  · exact hx ⟨a, Sum.inl.inj hb⟩
  · exact Sum.inr_ne_inl hb

/-- Include an actual unselected first-input segment in the retained
boundary (BHPW (2.19), l.616–620). -/
def residualLeftSegment (x : Segment F red D.circleLeft D.marksLeft)
    (hx : x ∉ Set.range D.leftPiece) : D.RemainingSegment :=
  ⟨.inl x, D.left_not_selected x hx⟩

/-- Every unselected first-input regular piece retains its original
occurrence and regularity (BHPW (2.19), l.616–620). -/
def residualLeft :
    {x : RegularPiece F red D.circleLeft D.marksLeft // x ∉ Set.range D.intervalLeft} ↪
      RegularContinuation.Piece D.IsRegular where
  toFun x := ⟨D.residualLeftSegment x.val.val (fun ⟨e, he⟩ =>
    x.property ⟨e, Subtype.ext he⟩), x.val.property⟩
  inj' _ _ h := Subtype.ext (Subtype.ext (Sum.inl.inj
    (congrArg (fun z => z.val.val) h)))

/-- For two retained pieces of the first input, adjacency after sewing
is exactly their original adjacency. Crossing a first sewing interval
exits on the second input, so cannot create another first-input adjacency
(BHPW (2.19), l.616–620). -/
theorem residualLeft_adjacency
    (x y : {x : RegularPiece F red D.circleLeft D.marksLeft // x ∉ Set.range D.intervalLeft}) :
    D.remainingNext (D.residualLeft x).val = (D.residualLeft y).val ↔
      next F red D.circleLeft D.marksLeft x.val.val = y.val.val := by
  by_cases hs : next F red D.circleLeft D.marksLeft x.val.val ∈ Set.range D.leftPiece
  · obtain ⟨e, he⟩ := hs
    have hx : (D.residualLeft x).val = D.portBeforeRemaining e false :=
      Subtype.ext (congrArg Sum.inl
        ((Equiv.eq_symm_apply (next F red D.circleLeft D.marksLeft)).mpr he.symm))
    exact iff_of_false
      (fun hh => by
        have hcross := ((congrArg D.remainingNext hx).trans
          (D.remainingNext_port e false)).symm.trans hh
        exact Sum.inr_ne_inl (by
          simpa only [portAfterRemaining, portAfter_false, residualLeft,
            residualLeftSegment, Function.Embedding.coeFn_mk] using congrArg Subtype.val hcross))
      (fun hh => y.property ⟨e, Subtype.ext (he.trans hh)⟩)
  · have hn : D.remainingNext (D.residualLeft x).val =
        D.residualLeftSegment (next F red D.circleLeft D.marksLeft x.val.val) hs :=
      D.remainingNext_of_sewnNext (D.sewnNext_remaining (D.residualLeft x).val)
    exact ⟨fun hh => Sum.inl.inj (congrArg Subtype.val (hn.symm.trans hh)),
      fun hh => hn.trans (Subtype.ext (congrArg Sum.inl hh))⟩

/-- Include a disjoint second-input interval selection in the actual
retained regular pieces (BHPW (2.19), l.616–620). -/
def residualRightSelection {I : Type}
    (ι : I ↪ RegularPiece G red D.circleRight D.marksRight)
    (hι : Disjoint (Set.range D.intervalRight) (Set.range ι)) :
    I ↪ RegularContinuation.Piece D.IsRegular where
  toFun i := D.residualRight ⟨ι i, fun hi => Set.disjoint_left.mp hι hi ⟨i, rfl⟩⟩
  inj' _ _ h := ι.injective (congrArg Subtype.val (D.residualRight.injective h))

/-- Disjointness and original separation suffice for separation of the
retained second-input selection. No separation after sewing is assumed
(BHPW (2.19), l.616–620). -/
theorem residualRightSelection_separated {I : Type}
    (ι : I ↪ RegularPiece G red D.circleRight D.marksRight)
    (hι : Disjoint (Set.range D.intervalRight) (Set.range ι))
    (hsep : ∀ a b, next G red D.circleRight D.marksRight (ι a).val ≠ (ι b).val) (a b : I) :
    D.remainingNext (D.residualRightSelection ι hι a).val ≠
      (D.residualRightSelection ι hι b).val :=
  fun he => hsep a b ((D.residualRight_adjacency _ _).mp he)

/-- Include a disjoint first-input interval selection in the actual
retained regular pieces (BHPW (2.19), l.616–620). -/
def residualLeftSelection {I : Type}
    (ι : I ↪ RegularPiece F red D.circleLeft D.marksLeft)
    (hι : Disjoint (Set.range D.intervalLeft) (Set.range ι)) :
    I ↪ RegularContinuation.Piece D.IsRegular where
  toFun i := D.residualLeft ⟨ι i, fun hi => Set.disjoint_left.mp hι hi ⟨i, rfl⟩⟩
  inj' _ _ h := ι.injective (congrArg Subtype.val (D.residualLeft.injective h))

/-- Original separation is preserved for a disjoint first-input interval
selection as well (BHPW (2.19), l.616–620). -/
theorem residualLeftSelection_separated {I : Type}
    (ι : I ↪ RegularPiece F red D.circleLeft D.marksLeft)
    (hι : Disjoint (Set.range D.intervalLeft) (Set.range ι))
    (hsep : ∀ a b, next F red D.circleLeft D.marksLeft (ι a).val ≠ (ι b).val) (a b : I) :
    D.remainingNext (D.residualLeftSelection ι hι a).val ≠
      (D.residualLeftSelection ι hι b).val :=
  fun he => hsep a b ((D.residualLeft_adjacency _ _).mp he)

end ExoticS4.Gl2.Blanchet.MarkedSewing

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- The actual marked output selection of disjoint intervals from the
original second boundary, in its original subdivision
(BHPW (2.19), l.616–620). -/
def transportedRightSelection (h : D.Compatible) (red : Bool) {I : Type}
    (ι : I ↪ RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight)
    (hι : Disjoint (Set.range (D.sewing red).intervalRight) (Set.range ι)) :
    I ↪ RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red) :=
  D.transportSelection h red ((D.sewing red).residualRightSelection ι hι)

/-- The transported second-input selection has disjoint closed intervals
in the actual output boundary. The original disjointness and separation
are both consumed (BHPW (2.19), l.616–620). -/
theorem transportedRightSelection_separated (h : D.Compatible) (red : Bool) {I : Type}
    (ι : I ↪ RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight)
    (hι : Disjoint (Set.range (D.sewing red).intervalRight) (Set.range ι))
    (hsep : ∀ a b, next G red (D.sewing red).circleRight (D.sewing red).marksRight
      (ι a).val ≠ (ι b).val) (a b : I) :
    next (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
      (D.transportedRightSelection h red ι hι a).val ≠
        (D.transportedRightSelection h red ι hι b).val :=
  D.transportSelection_separated h red _
    ((D.sewing red).residualRightSelection_separated ι hι hsep) a b

/-- The actual marked output selection of disjoint intervals from the
original first boundary (BHPW (2.19), l.616–620). -/
def transportedLeftSelection (h : D.Compatible) (red : Bool) {I : Type}
    (ι : I ↪ RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft)
    (hι : Disjoint (Set.range (D.sewing red).intervalLeft) (Set.range ι)) :
    I ↪ RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red) :=
  D.transportSelection h red ((D.sewing red).residualLeftSelection ι hι)

/-- The transported first-input selection retains its original
separation (BHPW (2.19), l.616–620). -/
theorem transportedLeftSelection_separated (h : D.Compatible) (red : Bool) {I : Type}
    (ι : I ↪ RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft)
    (hι : Disjoint (Set.range (D.sewing red).intervalLeft) (Set.range ι))
    (hsep : ∀ a b, next F red (D.sewing red).circleLeft (D.sewing red).marksLeft
      (ι a).val ≠ (ι b).val) (a b : I) :
    next (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
      (D.transportedLeftSelection h red ι hι a).val ≠
        (D.transportedLeftSelection h red ι hι b).val :=
  D.transportSelection_separated h red _
    ((D.sewing red).residualLeftSelection_separated ι hι hsep) a b

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
