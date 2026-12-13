module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionPositions
public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentTransport

/-!
# Original edge positions along maximal regular paths

An oriented regular path beginning on an original web edge stays on
that edge and advances through its actual finite positions. In
particular the endpoints used for interval coarsening are constructed
from the actual path, not supplied as proposed coordinates
(BHPW (2.19), l.616–620, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance pathPositionsSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.616–620). -/
local instance pathPositionsCornerFintype : Fintype (F.intervals.Segment red) :=
  Fintype.ofFinite _

/-- An actual regular successor of an edge piece is precisely its
next original finite position; the final position cannot have a regular
successor (BHPW Figure 1, l.478–487, 616–620). -/
theorem edge_regular_successor (e : {e : W.Edge // W.redEdge e = red})
    (i : Fin (n (.inl e) + 1)) (y : RegularPiece F red circle n)
    (hy : next F red circle n
      ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val = y.val) :
    ∃ j : Fin (n (.inl e) + 1),
      y = (regularPieceEquiv F red circle n).symm ⟨.inl e, j⟩ ∧ i.val + 1 = j.val := by
  by_cases hi : i.val < n (.inl e)
  · exact ⟨⟨i.val + 1, by omega⟩,
      Subtype.ext (hy.symm.trans (next_position F red circle n (.inl e) i hi)), rfl⟩
  · have he : i = Fin.last (n (.inl e)) := Fin.ext (by simp only [Fin.val_last]; omega)
    exact False.elim (next_edge_last_not_regular F red circle n e (he ▸ hy.symm ▸ y.property))

variable (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)

include hR in
/-- An actual regular path starting on an original edge stays on that
edge and has nondecreasing oriented position (BHPW l.616–620, 774). -/
theorem path_edge_position {x y : RegularContinuation.Piece R}
    (h : RegularContinuation.Path (next F red circle n) R x y)
    (e : {e : W.Edge // W.redEdge e = red}) (i : Fin (n (.inl e) + 1))
    (hx : x.val = ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val) :
    ∃ j : Fin (n (.inl e) + 1),
      y.val = ((regularPieceEquiv F red circle n).symm ⟨.inl e, j⟩).val ∧ i.val ≤ j.val := by
  induction h with
  | refl => exact ⟨i, hx, le_rfl⟩
  | @tail y z h hyz ih =>
    obtain ⟨j, hj, hij⟩ := ih
    obtain ⟨k, hk, hjk⟩ := edge_regular_successor F red circle n e j
      ⟨z.val, hR z.val z.property⟩ ((congrArg (next F red circle n) hj).symm.trans hyz)
    exact ⟨k, congrArg Subtype.val hk, by omega⟩

include hR in
/-- Every original edge position between the two ends of an actual
regular path belongs to its support (BHPW l.616–620, 774). -/
theorem path_edge_support {x y : RegularContinuation.Piece R}
    (h : RegularContinuation.Path (next F red circle n) R x y)
    (e : {e : W.Edge // W.redEdge e = red}) (i j : Fin (n (.inl e) + 1))
    (hx : x.val = ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val)
    (hy : y.val = ((regularPieceEquiv F red circle n).symm ⟨.inl e, j⟩).val)
    (k : Fin (n (.inl e) + 1)) (hik : i.val ≤ k.val) (hkj : k.val ≤ j.val) :
    R ((regularPieceEquiv F red circle n).symm ⟨.inl e, k⟩).val := by
  induction h generalizing j with
  | refl =>
    have hij : i = j := Fin.ext (congrArg
      (fun z : (r : Regular red circle) × Fin (n r + 1) => z.2.val)
      ((regularPieceEquiv F red circle n).symm.injective (Subtype.ext (hx.symm.trans hy))))
    have hki : k = i := Fin.ext (by subst j; omega)
    simpa only [hki, ← hx] using x.property
  | @tail y z h hyz ih =>
    obtain ⟨m, hm, _⟩ := path_edge_position F red circle n R hR h e i hx
    obtain ⟨l, hl, hml⟩ := edge_regular_successor F red circle n e m
      ⟨z.val, hR z.val z.property⟩ ((congrArg (next F red circle n) hm).symm.trans hyz)
    have hlj : l = j := Fin.ext (congrArg
      (fun z : (r : Regular red circle) × Fin (n r + 1) => z.2.val)
      ((regularPieceEquiv F red circle n).symm.injective
        (Subtype.ext ((congrArg Subtype.val hl).symm.trans hy))))
    by_cases hkm : k.val ≤ m.val
    · exact ih m hm hkm
    · have hkj' : k = j := Fin.ext (by subst l; omega)
      simpa only [hkj', ← hy] using z.property

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
