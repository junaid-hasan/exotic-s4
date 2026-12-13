module

public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentTransport

/-!
# Reachability in one maximal oriented interval

A step between retained pieces preserves membership in each individual
maximal interval. This applies in particular to directed chains of
ordered binding sides (BHPW Figure 1, l.478–487, 616–627).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X : Type} [Finite X] (p : Equiv.Perm X) (R : X → Prop)

/-- An actual retained predecessor of a piece in a specified maximal
interval belongs to that same interval (BHPW l.478–487, 616–627). -/
theorem path_predecessor (a : Initial p R) {x y : Piece R}
    (hxy : p x.val = y.val) (hy : Path p R a.val y) : Path p R a.val x := by
  obtain ⟨i, hi⟩ := path_position p R a hy
  by_cases hz : i.val = 0
  · have he : p x.val = a.val.val := by
      simpa only [← hi, intervalPiece, hz, Function.iterate_zero_apply] using hxy
    exact False.elim (a.property (by
      simpa only [← he, Equiv.symm_apply_apply] using x.property))
  · have hx : intervalPiece p R a ⟨i.val - 1, by omega⟩ = x :=
      Subtype.ext ((intervalPiece_prev p R a i (by omega)).symm.trans
        ((congrArg (fun y : Piece R => p.symm y.val) hi).trans
          ((congrArg p.symm hxy.symm).trans (p.symm_apply_apply x.val))))
    exact hx ▸ intervalPiece_path p R a (i.val - 1) (by omega)

/-- Direct retained steps preserve membership in one specified maximal
interval in both directions (BHPW l.478–487, 616–627). -/
theorem path_step_iff (a : Initial p R) {x y : Piece R} (hxy : p x.val = y.val) :
    Path p R a.val x ↔ Path p R a.val y :=
  ⟨fun hx => hx.tail hxy, fun hy => path_predecessor p R a hxy hy⟩

/-- In a component meeting an initial interface, equality of connected
components implies directed reachability from that interface. The finite
interval cannot contain a branch or a closed cycle
(BHPW Figure 1, l.478–487, 616–627). -/
theorem path_of_component_eq (a : Initial p R) (x : Piece R)
    (he : Quot.mk (fun u v : Piece R => p u.val = v.val) a.val =
      Quot.mk (fun u v : Piece R => p u.val = v.val) x) : Path p R a.val x := by
  let contains : Quot (fun u v : Piece R => p u.val = v.val) → Prop :=
    Quot.lift (Path p R a.val) (fun _ _ h => propext (path_step_iff p R a h))
  exact Eq.mp (congrArg contains he) Relation.ReflTransGen.refl

end ExoticS4.Gl2.Blanchet.RegularContinuation
