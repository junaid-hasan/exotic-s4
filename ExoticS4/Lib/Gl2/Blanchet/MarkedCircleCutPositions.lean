module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCircleCuts
public import ExoticS4.Lib.Gl2.Blanchet.CutCircleContraction

/-!
# Original circle positions after choosing an unselected cut

Rotation retains every actual original marked piece and intertwines
cyclic successor, including wraparound. The resulting maximal intervals
are the actual complementary intervals on this circle
(BHPW (2.19)–(2.20), l.616–627, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance cutPositionsSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.616–627). -/
local instance cutPositionsCornerFintype : Fintype (F.intervals.Segment red) := Fintype.ofFinite _
/-- Finite original remaining circles (BHPW l.430–432, 616–627). -/
local instance cutPositionsCircleFintype : Fintype (UnselectedCircle red circle) :=
  Fintype.ofFinite _

/-- The actual circle successor advances the finite cyclic position
(BHPW l.616–627, 774). -/
theorem next_circle_position (c : UnselectedCircle red circle) (i : Fin (n (.inr c) + 1)) :
    next F red circle n ((regularPieceEquiv F red circle n).symm ⟨.inr c, i⟩).val =
      ((regularPieceEquiv F red circle n).symm
        ⟨.inr c, finRotate (n (.inr c) + 1) i⟩).val := by
  by_cases hi : i.val < n (.inr c)
  · exact (next_position F red circle n (.inr c) i hi).trans
      (congrArg (fun j => ((regularPieceEquiv F red circle n).symm ⟨.inr c, j⟩).val)
        (finRotate_of_lt hi).symm)
  · have he : i = Fin.last (n (.inr c)) := Fin.ext (by simp only [Fin.val_last]; omega)
    simpa only [he, finRotate_last] using next_circle_last F red circle n c

/-- Retain every original marked position, with the chosen cut rotated
to position zero (BHPW l.616–627, 774). -/
def rotatedCirclePosition (c : UnselectedCircle red circle) (k : Fin (n (.inr c) + 1)) :
    Fin (n (.inr c) + 1) ↪ RegularPiece F red circle n :=
  (finCycle k).toEmbedding.trans ((Function.Embedding.sigmaMk (.inr c)).trans
    (regularPieceEquiv F red circle n).symm.toEmbedding)

/-- Rotation preserves the actual successor at every position,
including at both cyclic cuts (BHPW l.616–627, 774). -/
theorem rotatedCirclePosition_next (c : UnselectedCircle red circle)
    (k i : Fin (n (.inr c) + 1)) :
    next F red circle n (rotatedCirclePosition F red circle n c k i).val =
      (rotatedCirclePosition F red circle n c k (finRotate (n (.inr c) + 1) i)).val := by
  simpa [rotatedCirclePosition, finCycle_apply, finRotate_apply, add_right_comm] using
    next_circle_position F red circle n c (finCycle k i)

/-- Rotation also preserves the actual predecessor at the cut
(BHPW l.616–627, 774). -/
theorem rotatedCirclePosition_prev (c : UnselectedCircle red circle)
    (k i : Fin (n (.inr c) + 1)) :
    (next F red circle n).symm (rotatedCirclePosition F red circle n c k i).val =
      (rotatedCirclePosition F red circle n c k ((finRotate (n (.inr c) + 1)).symm i)).val := by
  apply (Equiv.symm_apply_eq _).mpr
  simpa only [Equiv.apply_symm_apply] using
    (rotatedCirclePosition_next F red circle n c k ((finRotate (n (.inr c) + 1)).symm i)).symm

/-- Every original marked piece occurs after rotation, with no piece
omitted or repeated (BHPW l.616–627, 774). -/
theorem rotatedCirclePosition_surjective (c : UnselectedCircle red circle)
    (k i : Fin (n (.inr c) + 1)) :
    ∃ j, rotatedCirclePosition F red circle n c k j =
      (regularPieceEquiv F red circle n).symm ⟨.inr c, i⟩ :=
  ⟨(finCycle k).symm i, congrArg
    (fun j => (regularPieceEquiv F red circle n).symm ⟨.inr c, j⟩)
    ((finCycle k).apply_symm_apply i)⟩

variable (R : Segment F red circle n → Prop)

/-- Complementary support in the rotated actual circle positions
(BHPW l.616–627, 774). -/
def RotatedCircleSupport (c : UnselectedCircle red circle) (k : Fin (n (.inr c) + 1))
    (i : Fin (n (.inr c) + 1)) : Prop :=
  R (rotatedCirclePosition F red circle n c k i).val

/-- Every local maximal interval has its actual initial piece and
actual noncomplementary predecessor on the original circle
(BHPW l.616–627, 774). -/
def circleInitialEmbedding (c : UnselectedCircle red circle) (k : Fin (n (.inr c) + 1)) :
    Initial (finRotate (n (.inr c) + 1)) (RotatedCircleSupport F red circle n R c k) ↪
      Initial (next F red circle n) R where
  toFun a := ⟨⟨(rotatedCirclePosition F red circle n c k a.val.val).val, a.val.property⟩, by
    simpa only [rotatedCirclePosition_prev, RotatedCircleSupport] using a.property⟩
  inj' _ _ he := Subtype.ext (Subtype.ext ((rotatedCirclePosition F red circle n c k).injective
    (Subtype.ext (congrArg (fun a => a.val.val) he))))

/-- The local maximal intervals are exactly those actual maximal
intervals whose initial piece lies on this original circle
(BHPW l.616–627, 774). -/
theorem circleInitialEmbedding_mem_iff (c : UnselectedCircle red circle)
    (k : Fin (n (.inr c) + 1)) (a : Initial (next F red circle n) R) :
    (∃ i : Fin (n (.inr c) + 1),
      a.val.val = ((regularPieceEquiv F red circle n).symm ⟨.inr c, i⟩).val) ↔
      a ∈ Set.range (circleInitialEmbedding F red circle n R c k) := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := rotatedCirclePosition_surjective F red circle n c k i
    have hja : (rotatedCirclePosition F red circle n c k j).val = a.val.val :=
      (congrArg Subtype.val hj).trans hi.symm
    let b : Initial (finRotate (n (.inr c) + 1)) (RotatedCircleSupport F red circle n R c k) :=
      ⟨⟨j, by simpa only [RotatedCircleSupport, hja] using a.val.property⟩, by
        simpa only [RotatedCircleSupport, ← rotatedCirclePosition_prev, hja] using a.property⟩
    exact ⟨b, Subtype.ext (Subtype.ext hja)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨finCycle k b.val.val, rfl⟩

/-- Actual maximal complementary intervals beginning on a specified
original circle (BHPW l.616–627, 774). -/
abbrev CircleInterval (c : UnselectedCircle red circle) :=
  {a : Initial (next F red circle n) R // ∃ i : Fin (n (.inr c) + 1),
    a.val.val = ((regularPieceEquiv F red circle n).symm ⟨.inr c, i⟩).val}

/-- Complete identification of the actual circle intervals with their
rotated finite positions (BHPW l.616–627, 774). -/
def circleIntervalEquiv (c : UnselectedCircle red circle) (k : Fin (n (.inr c) + 1)) :
    Initial (finRotate (n (.inr c) + 1)) (RotatedCircleSupport F red circle n R c k) ≃
      CircleInterval F red circle n R c :=
  Equiv.ofBijective
    (fun a => ⟨circleInitialEmbedding F red circle n R c k a,
      (circleInitialEmbedding_mem_iff F red circle n R c k _).mpr ⟨a, rfl⟩⟩)
    ⟨fun _ _ he => (circleInitialEmbedding F red circle n R c k).injective
      (congrArg Subtype.val he), fun b =>
        ((circleInitialEmbedding_mem_iff F red circle n R c k b.val).mp b.property).elim
          (fun a ha => ⟨a, Subtype.ext ha⟩)⟩

/-- The terminal piece of every local maximal interval is the actual
terminal piece of its original complementary interval. Thus the cut
has not divided any maximal interval (BHPW l.616–627, 774). -/
theorem circleInterval_endpoints (c : UnselectedCircle red circle)
    (k : Fin (n (.inr c) + 1))
    (a : Initial (finRotate (n (.inr c) + 1)) (RotatedCircleSupport F red circle n R c k)) :
    (endpoints (next F red circle n) R (circleInitialEmbedding F red circle n R c k a)).val.val =
      (rotatedCirclePosition F red circle n c k
        (endpoints (finRotate (n (.inr c) + 1))
          (RotatedCircleSupport F red circle n R c k) a).val.val).val := by
  let t := endpoints (finRotate (n (.inr c) + 1)) (RotatedCircleSupport F red circle n R c k) a
  let b : Terminal (next F red circle n) R :=
    ⟨⟨(rotatedCirclePosition F red circle n c k t.val.val).val, t.val.property⟩, by
      simpa only [rotatedCirclePosition_next, RotatedCircleSupport] using t.property⟩
  have hp : Path (next F red circle n) R
      (circleInitialEmbedding F red circle n R c k a).val b.val :=
    (endpoints_path (finRotate (n (.inr c) + 1)) (RotatedCircleSupport F red circle n R c k) a).lift
      (fun x => (⟨(rotatedCirclePosition F red circle n c k x.val).val, x.property⟩ : Piece R))
      (fun x y hxy => (rotatedCirclePosition_next F red circle n c k x.val).trans
        (congrArg (fun i => (rotatedCirclePosition F red circle n c k i).val) hxy))
  exact congrArg (fun t => t.val.val) (terminal_path_unique (next F red circle n) R
    (circleInitialEmbedding F red circle n R c k a) b hp)

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
