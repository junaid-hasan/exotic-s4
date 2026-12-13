module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedRetainedEdgeSupport
public import ExoticS4.Lib.Gl2.Blanchet.MarkedCoarsenedCirclePieces

/-!
# Untouched positions on a cut circle

The original unselected cut proves that every selected position lies
in an actual maximal interval. Retained coarsening positions are exactly
the original positions outside that support (BHPW l.616–620, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation.CutCircle

variable {n : ℕ} (R : Fin (n + 1) → Prop) (hzero : ¬ R 0)

include hzero in
/-- Every selected position on a circle with an unselected cut lies
in an actual maximal interval (BHPW l.616–620, 774). -/
theorem support_has_initial (i : Fin (n + 1)) (hi : R i) :
    ∃ a : Initial (finRotate (n + 1)) R,
      Path (finRotate (n + 1)) R a.val ⟨i, hi⟩ := by
  revert hi
  induction i using Fin.induction with
  | zero => exact fun hi => False.elim (hzero hi)
  | succ i ih =>
    intro hi
    by_cases hp : R i.castSucc
    · obtain ⟨a, ha⟩ := ih hp
      exact ⟨a, ha.tail (finRotate_of_lt i.isLt)⟩
    · exact ⟨⟨⟨i.succ, hi⟩,
        (show (finRotate (n + 1)).symm i.succ = i.castSucc from
          (Equiv.symm_apply_eq _).mpr (finRotate_of_lt i.isLt).symm) ▸ hp⟩,
        Relation.ReflTransGen.refl⟩

include hzero in
/-- Selected positions are exactly those inside an actual maximal
interval's closed endpoint coordinates (BHPW l.616–620, 774). -/
theorem support_iff_covered (i : Fin (n + 1)) :
    R i ↔ ∃ a, (intervalEndpoints R a).1 ≤ i.val ∧
      i.val < (intervalEndpoints R a).2 := by
  constructor
  · intro hi
    obtain ⟨a, ha⟩ := support_has_initial R hzero i hi
    exact ⟨a, path_position_le R hzero ha,
      Nat.lt_succ_of_le (path_position_le R hzero
        (path_to_terminal (finRotate (n + 1)) R a ha))⟩
  · rintro ⟨a, hi, hj⟩
    exact path_support R hzero (endpoints_path _ R a) i hi (Nat.le_of_lt_succ hj)

/-- Retained labels keep precisely the original unselected positions,
with the original cut fixed (BHPW l.616–620, 774). -/
def retainedPositionEquiv :
    IntervalCommonRefinement.RetainedPosition n (intervalEndpoints R) ≃
      {i : Fin (n + 1) // ¬ R i} :=
  Equiv.subtypeEquivRight (fun i =>
    not_exists.symm.trans (not_congr (support_iff_covered R hzero i)).symm)

end ExoticS4.Gl2.Blanchet.RegularContinuation.CutCircle
