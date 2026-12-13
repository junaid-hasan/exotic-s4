module

public import ExoticS4.Lib.Gl2.Blanchet.RegularCircleEmbedding
public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentTransport
public import ExoticS4.Lib.Gl2.Blanchet.ContractedCutSurface

/-!
# Reflection of maximal regular components

Reverse actual oriented paths and whole regular circles. The constructions
retain the original pieces, rather than choosing components solely by
their cardinalities (BHPW (2.20), l.621–627, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X : Type} (p : Equiv.Perm X) (R : X → Prop)

/-- A regular path reflects to the same actual pieces in opposite
order (BHPW (2.20), l.621–627). -/
theorem path_reverse {x y : Piece R} (h : Path p R x y) : Path p.symm R y x := by
  exact Relation.ReflTransGen.mono
    (fun (a b : Piece R) (hab : p b.val = a.val) =>
      (Equiv.symm_apply_eq p).mpr hab.symm) _ _
    (Relation.ReflTransGen.swap _ _ h)

variable [Finite X]

/-- Powers of the actual closed regular permutation retain the original
boundary traversal (BHPW l.430–432, 616–627). -/
theorem loop_pow (u : (suppressionNext p R).traceLoop) (n : ℕ) :
    (p ^ n) u.val.val =
      (((suppressionNext p R).traceLoopPerm ^ n) u).val.val := by
  simpa only [Equiv.Perm.coe_pow] using
    (((show Function.Semiconj (fun u : (suppressionNext p R).traceLoop => u.val.val)
      (suppressionNext p R).traceLoopPerm p from
        fun u => (loop_next p R u).symm).iterate_right n) u).symm

/-- Every piece on the original boundary circle of a closed regular
component belongs to its regular support (BHPW l.430–432, 616–627). -/
theorem loop_sameCycle (u : (suppressionNext p R).traceLoop) {y : X}
    (hy : p.SameCycle u.val.val y) : R y := by
  obtain ⟨n, rfl⟩ := hy.exists_nat_pow_eq
  exact (loop_pow p R u n).symm ▸
    (((suppressionNext p R).traceLoopPerm ^ n) u).val.property

/-- Reversing maximal continuation exchanges its initial and terminal
pieces (BHPW (2.20), l.621–627). -/
theorem endpoints_reverse (a : Initial p R) :
    endpoints p.symm R (endpoints p R a) = a :=
  terminal_path_unique p.symm R (endpoints p R a) a
    (path_reverse p R (endpoints_path p R a))

/-- An actual maximal regular interval has the same pieces in both
orientations (BHPW (2.20), l.621–627). -/
def reverseInterval : Initial p R ≃ Initial p.symm R := endpoints p R

/-- Predecessor traversal on an original closed regular component is
the actual reflected boundary traversal (BHPW l.430–432, 621–627). -/
theorem loop_prev (u : (suppressionNext p R).traceLoop) :
    p.symm u.val.val = ((suppressionNext p R).traceLoopPerm.symm u).val.val :=
  (Equiv.symm_apply_eq p).mpr
    ((loop_next p R ((suppressionNext p R).traceLoopPerm.symm u)).trans
      (congrArg (fun v : (suppressionNext p R).traceLoop => v.val.val)
        ((suppressionNext p R).traceLoopPerm.apply_symm_apply u))).symm

/-- Include the entire original closed regular support in the
reflected support, with every original piece retained (BHPW l.621–627). -/
def reverseLoop (u : (suppressionNext p R).traceLoop) :
    (suppressionNext p.symm R).traceLoop :=
  embeddedLoop (suppressionNext p R).traceLoopPerm.symm p.symm R
    (Function.Embedding.subtype _) (loop_prev p R) u

/-- Reflection of a closed regular piece keeps its actual label
(BHPW (2.20), l.621–627). -/
@[simp] theorem reverseLoop_val (u : (suppressionNext p R).traceLoop) :
    (reverseLoop p R u).val = u.val := rfl

/-- The original and reflected closed supports correspond bijectively,
including components with no retained interface (BHPW l.430–432, 621–627). -/
def reverseLoopEquiv : (suppressionNext p R).traceLoop ≃
    (suppressionNext p.symm R).traceLoop where
  toFun := reverseLoop p R
  invFun := reverseLoop p.symm R
  left_inv _ := rfl
  right_inv _ := rfl

/-- Closed-support reflection reverses the actual regular successor
(BHPW (2.20), l.621–627). -/
theorem reverseLoopEquiv_next (u : (suppressionNext p R).traceLoop) :
    reverseLoopEquiv p R ((suppressionNext p R).traceLoopPerm.symm u) =
      (suppressionNext p.symm R).traceLoopPerm (reverseLoopEquiv p R u) :=
  Subtype.ext (Subtype.ext
    ((loop_prev p R u).symm.trans (loop_next p.symm R (reverseLoopEquiv p R u))))

/-- Reflect every actual whole regular circle, retaining its complete
support and not just its number of pieces (BHPW l.430–432, 621–627). -/
def reverseCircle : Circle p R ≃ Circle p.symm R :=
  (BoundaryCycles.inverseEquiv (suppressionNext p R).traceLoopPerm).symm.trans
    (BoundaryCycles.congr _ _ (reverseLoopEquiv p R) (reverseLoopEquiv_next p R))

/-- Each reflected whole circle contains the same actual original
regular pieces (BHPW l.430–432, 621–627). -/
@[simp] theorem reverseCircle_mk (u : (suppressionNext p R).traceLoop) :
    reverseCircle p R ⟦u⟧ = ⟦reverseLoopEquiv p R u⟧ := rfl

end ExoticS4.Gl2.Blanchet.RegularContinuation
