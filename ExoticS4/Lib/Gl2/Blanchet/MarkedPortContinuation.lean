module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedRegularAdjacency

/-!
# Regular continuation across a common boundary point

Sewing at a regular boundary point joins actual residual regular pieces
on opposite inputs, with opposite induced directions at the sewing interval. Suppressing the
selected sewing symbol is exactly this continuation step
(BHPW (2.18)–(2.20), l.597–627; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance portContinuationSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite first-side marked segments (BHPW (2.19), l.616–620). -/
local instance portContinuationLeftFintype :
    Fintype (Segment F red D.circleLeft D.marksLeft) := Fintype.ofFinite _
/-- Finite second-side marked segments (BHPW (2.19), l.616–620). -/
local instance portContinuationRightFintype :
    Fintype (Segment G red D.circleRight D.marksRight) := Fintype.ofFinite _

/-- The selected occurrence reached before crossing a boundary point.
The terminal endpoint reaches the oppositely oriented second occurrence
(BHPW (2.19)–(2.20), l.616–627). -/
def portSelection (e : D.Interval) (b : Bool) : D.Interval ⊕ D.Interval :=
  if b then .inr e else .inl e

/-- The residual piece before crossing a common boundary point
(BHPW (2.19)–(2.20), l.616–627). -/
def portBefore (e : D.Interval) (b : Bool) : D.AllSegment :=
  if b then .inr ((next G red D.circleRight D.marksRight).symm (D.rightPiece e))
  else .inl ((next F red D.circleLeft D.marksLeft).symm (D.leftPiece e))

/-- Disjointness ensures that the piece before a common boundary point
is actually unselected (BHPW (2.18)–(2.19), l.597–620). -/
theorem portBefore_not_selected (e : D.Interval) (b : Bool) :
    D.portBefore e b ∉ Set.range D.selection := by
  cases b
  · rintro ⟨a | a, ha⟩
    · have hh := congrArg (next F red D.circleLeft D.marksLeft) (Sum.inl.inj ha)
      exact D.separatedLeft a e (by
        simpa only [portBefore, Bool.false_eq_true, ↓reduceIte,
          Equiv.apply_symm_apply, leftPiece, Function.Embedding.trans_apply,
          Function.Embedding.subtype_apply] using hh)
    · cases ha
  · rintro ⟨a | a, ha⟩
    · cases ha
    · have hh := congrArg (next G red D.circleRight D.marksRight) (Sum.inr.inj ha)
      exact D.separatedRight a e (by
        simpa only [portBefore, ↓reduceIte, Equiv.apply_symm_apply,
          rightPiece, Function.Embedding.trans_apply, Function.Embedding.subtype_apply] using hh)

/-- The original cut boundary reaches the selected occurrence from its
actual residual predecessor (BHPW (2.19)–(2.20), l.616–627). -/
theorem sewnNext_portBefore (e : D.Interval) (b : Bool) :
    D.sewnNext (D.portBefore e b) = D.selection (D.portSelection e b) := by
  classical
  have hx : PartialSewing.exchange D.leftPiece D.rightPiece (D.portBefore e b) =
      D.portBefore e b := by
    unfold PartialSewing.exchange
    exact @Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
      (D.Interval ⊕ D.Interval) D.AllSegment inferInstance
      (@instDecidableEqSum _ _ (Classical.decEq _) (Classical.decEq _))
      (Equiv.sumComm _ _) (D.leftPiece.sumMap D.rightPiece)
      (D.portBefore e b) (D.portBefore_not_selected e b)
  change (Equiv.sumCongr (next F red D.circleLeft D.marksLeft)
    (next G red D.circleRight D.marksRight))
      (PartialSewing.exchange D.leftPiece D.rightPiece (D.portBefore e b)) = _
  rw [hx]
  cases b <;> simp [portBefore, portSelection, selection]

/-- The residual piece after crossing the selected occurrence
(BHPW (2.19)–(2.20), l.616–627). -/
def portAfter (e : D.Interval) (b : Bool) : D.AllSegment :=
  D.sewnNext (D.selection (D.portSelection e b))

/-- At the initial endpoint, continuation exits on the original second
regular boundary (BHPW (2.19)–(2.20), l.616–627). -/
@[simp] theorem portAfter_false (e : D.Interval) :
    D.portAfter e false = .inr (next G red D.circleRight D.marksRight (D.rightPiece e)) := by
  simp [portAfter, portSelection, selection, sewnNext, PartialSewing.next]

/-- At the terminal endpoint, continuation exits on the first regular
boundary (BHPW (2.19)–(2.20), l.616–627). -/
@[simp] theorem portAfter_true (e : D.Interval) :
    D.portAfter e true = .inl (next F red D.circleLeft D.marksLeft (D.leftPiece e)) := by
  simp [portAfter, portSelection, selection, sewnNext, PartialSewing.next]

/-- The piece after crossing a common boundary point is unselected
(BHPW (2.18)–(2.19), l.597–620). -/
theorem portAfter_not_selected (e : D.Interval) (b : Bool) :
    D.portAfter e b ∉ Set.range D.selection :=
  D.next_selected_not_selected (D.portSelection e b)

/-- The actual residual predecessor at a common boundary point
(BHPW (2.19), l.616–620). -/
def portBeforeRemaining (e : D.Interval) (b : Bool) : D.RemainingSegment :=
  ⟨D.portBefore e b, D.portBefore_not_selected e b⟩

/-- The actual residual successor at a common boundary point
(BHPW (2.19), l.616–620). -/
def portAfterRemaining (e : D.Interval) (b : Bool) : D.RemainingSegment :=
  ⟨D.portAfter e b, D.portAfter_not_selected e b⟩

/-- The unselected predecessor reaches the common sewing symbol before
suppression (BHPW (2.19), l.616–620). -/
theorem suppressionNext_portBefore (e : D.Interval) (b : Bool) :
    D.suppressionNext (.inl (D.portBeforeRemaining e b)) = .inr (D.portSelection e b) := by
  apply D.partition.injective
  simpa only [D.partition_next, partition_inl, partition_inr, portBeforeRemaining] using
    D.sewnNext_portBefore e b

/-- Crossing the selected occurrence reaches the actual residual
successor before suppression (BHPW (2.19), l.616–620). -/
theorem suppressionNext_portAfter (e : D.Interval) (b : Bool) :
    D.suppressionNext (.inr (D.portSelection e b)) = .inl (D.portAfterRemaining e b) := by
  apply D.partition.injective
  rw [D.partition_next, partition_inr, partition_inl]
  rfl

/-- Suppression crosses precisely the indicated common boundary point
and joins its two residual pieces (BHPW (2.19), l.616–620). -/
theorem remainingNext_port (e : D.Interval) (b : Bool) :
    D.remainingNext (D.portBeforeRemaining e b) = D.portAfterRemaining e b :=
  D.suppressionNext.trace_apply_of_apply_inl_eq_inr
    (D.suppressionNext_portBefore e b) ⟨0, D.suppressionNext_portAfter e b⟩

/-- If the common endpoint is regular on both inputs, then its two
residual pieces are regular. Thus sewing continues regular edges through
boundary points rather than introducing new trivalent vertices
(BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
theorem port_regular (e : D.Interval) (b : Bool)
    (hl : D.endpointLeft e b = none) (hr : D.endpointRight e b = none) :
    D.IsRegular (D.portBeforeRemaining e b) ∧ D.IsRegular (D.portAfterRemaining e b) := by
  cases b
  · simp only [IsRegular, portBeforeRemaining, portAfterRemaining, portBefore,
      Bool.false_eq_true, ↓reduceIte, portAfter_false, Sum.elim_inl, Sum.elim_inr]
    simpa only [leftPiece, rightPiece, Function.Embedding.trans_apply,
      Function.Embedding.subtype_apply] using
      And.intro ((prev_regular_iff F red D.circleLeft D.marksLeft (D.intervalLeft e)).mpr hl)
        ((next_regular_iff G red D.circleRight D.marksRight (D.intervalRight e)).mpr hr)
  · simp only [IsRegular, portBeforeRemaining, portAfterRemaining, portBefore,
      ↓reduceIte, portAfter_true, Sum.elim_inl, Sum.elim_inr]
    simpa only [leftPiece, rightPiece, Function.Embedding.trans_apply,
      Function.Embedding.subtype_apply] using
      And.intro ((prev_regular_iff G red D.circleRight D.marksRight (D.intervalRight e)).mpr hr)
        ((next_regular_iff F red D.circleLeft D.marksLeft (D.intervalLeft e)).mpr hl)

end ExoticS4.Gl2.Blanchet.MarkedSewing

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- At each actual common boundary point, the residual predecessor is a
regular piece of its indicated color (BHPW (2.19), l.616–620). -/
def portBefore (p : D.Port) :
    RegularContinuation.Piece (D.sewing p.val.1).IsRegular :=
  ⟨(D.sewing p.val.1).portBeforeRemaining p.val.2.1 p.val.2.2,
    ((D.sewing p.val.1).port_regular p.val.2.1 p.val.2.2
      (D.endpoint_port p).1 (D.endpoint_port p).2).1⟩

/-- The residual successor at each actual common boundary point is
regular, retaining its original color (BHPW (2.19), l.616–620). -/
def portAfter (p : D.Port) :
    RegularContinuation.Piece (D.sewing p.val.1).IsRegular :=
  ⟨(D.sewing p.val.1).portAfterRemaining p.val.2.1 p.val.2.2,
    ((D.sewing p.val.1).port_regular p.val.2.1 p.val.2.2
      (D.endpoint_port p).1 (D.endpoint_port p).2).2⟩

/-- Sewing at an actual boundary point continues directly from its
regular predecessor to its regular successor. No vertex, candidate
output edge or endpoint hypothesis is added
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283). -/
theorem remainingNext_port (p : D.Port) :
    (D.sewing p.val.1).remainingNext (D.portBefore p).val = (D.portAfter p).val :=
  (D.sewing p.val.1).remainingNext_port p.val.2.1 p.val.2.2

/-- An actual common boundary point gives a directed path of regular
pieces in the sewn boundary (BHPW (2.19), l.616–620). -/
theorem port_path (p : D.Port) :
    RegularContinuation.Path (D.sewing p.val.1).remainingNext
      (D.sewing p.val.1).IsRegular (D.portBefore p) (D.portAfter p) :=
  Relation.ReflTransGen.single (D.remainingNext_port p)

/-- The actual regular pieces joined through a common boundary point
lie on the same sewn facet (BHPW l.458–487, 616–620, 728–740). -/
theorem port_facet (p : D.Port) :
    (D.sewing p.val.1).remainingFacet (D.portAfter p).val =
      (D.sewing p.val.1).remainingFacet (D.portBefore p).val :=
  (congrArg (D.sewing p.val.1).remainingFacet (D.remainingNext_port p)).symm.trans
    ((D.sewing p.val.1).remainingFacet_next (D.portBefore p).val)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
