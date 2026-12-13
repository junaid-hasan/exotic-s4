module

public import ExoticS4.Lib.Gl2.Blanchet.SubdivisionEmbedding
public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionPositions

/-!
# Oriented pieces on selected families of marked circles

A family of original regular circles is a closed subpermutation of the
marked cut boundary, with exactly one cycle per circle
(BHPW (2.19), l.616–620; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C T : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (ι : T ↪ UnselectedCircle red circle)

/-- The existing marking on each member of the chosen circle family
(BHPW (2.19), l.616–620). -/
def circleMarks (t : T) : ℕ := n (.inr (ι t))

/-- The actual oriented pieces on the chosen original circles
(BHPW (2.19), l.616–620). -/
abbrev CirclePiece := RegularSubdivision.Segment (circleMarks red circle n ι)

/-- Include a chosen circle as its original regular boundary segment
(BHPW (2.19), l.616–620). -/
def circleBase : T ↪ BaseSegment F red circle where
  toFun t := .inr (ι t)
  inj' _ _ he := ι.injective (Sum.inr.inj he)

/-- The chosen circle pieces retain their original finite positions
(BHPW (2.19), l.616–620). -/
def circlePiece : CirclePiece red circle n ι ↪ RegularPiece F red circle n where
  toFun x := ⟨⟨.inr (ι x.1), x.2⟩, trivial⟩
  inj' := by
    rintro ⟨a, i⟩ ⟨b, j⟩ he
    obtain rfl := ι.injective (Sum.inr.inj (congrArg (fun x => x.val.1) he))
    exact congrArg (Sigma.mk a) (Fin.ext (congrArg (fun y => y.val.2.val) he))

/-- Original ordered sides are finite (BHPW Figure 1, l.478–487). -/
local instance circlePiecesSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Original corner segments are finite (BHPW l.616–620). -/
local instance circlePiecesCornerFintype : Fintype (F.intervals.Segment red) := Fintype.ofFinite _
/-- The actual remaining circles are finite (BHPW l.616–620). -/
local instance circlePiecesCircleFintype : Fintype (UnselectedCircle red circle) :=
  Fintype.ofFinite _

variable [Fintype T]

/-- Advance around each original marked circle in its actual oriented
order (BHPW (2.19), l.616–620). -/
abbrev circleNext : Equiv.Perm (CirclePiece red circle n ι) :=
  RegularSubdivision.next 1 (circleMarks red circle n ι)

/-- The oriented circle successor is exactly the original marked
boundary successor, including cyclic wraparound (BHPW l.616–620). -/
theorem circlePiece_next (x : CirclePiece red circle n ι) :
    next F red circle n (circlePiece F red circle n ι x).val =
      (circlePiece F red circle n ι (circleNext red circle n ι x)).val := by
  exact RegularSubdivision.embedding_next 1 (baseNext F red circle)
    (circleBase F red circle ι) (count F red circle n) (fun _ => rfl) x

/-- The cycle quotient contains exactly one cycle per chosen original
regular circle, independently of its number of marked points
(BHPW (2.19), l.616–620). -/
def circlePieceCycles : BoundaryCycles (circleNext red circle n ι) ≃ T :=
  (RegularSubdivision.circleEquiv 1 (circleMarks red circle n ι)).trans
    (BoundaryCycles.identityEquiv T)

/-- A piece belongs to its specified original circle (BHPW l.616–620). -/
@[simp] theorem circlePieceCycles_mk (x : CirclePiece red circle n ι) :
    circlePieceCycles red circle n ι ⟦x⟧ = x.1 := rfl

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
