module

public import ExoticS4.Lib.Gl2.Blanchet.CornerCycles

/-!
# Equivalences of oriented boundary cycles

Renaming segments compatibly with boundary traversal preserves the
oriented cut-boundary circles (BHPW l.478–487).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BoundaryCycles

/-- An equivalence commuting with the boundary successors induces an
equivalence of the oriented boundary circles (BHPW l.478–487). -/
def congr {A B : Type} [Finite A] [Finite B] (p : Equiv.Perm A) (q : Equiv.Perm B)
    (e : A ≃ B) (h : ∀ a, e (p a) = q (e a)) : BoundaryCycles p ≃ BoundaryCycles q where
  toFun := lift p (fun a => ⟦e a⟧) (fun a =>
    (congrArg (Quotient.mk _) (h a)).trans
      (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (f := q))))
  invFun := lift q (fun b => ⟦e.symm b⟧) (fun b =>
    (congrArg (Quotient.mk _) (show e.symm (q b) = p (e.symm b) from
      e.injective (by rw [e.apply_symm_apply, h, e.apply_symm_apply]))).trans
      (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (f := p))))
  left_inv c := Quotient.inductionOn c (fun a => congrArg (Quotient.mk _) (e.symm_apply_apply a))
  right_inv c := Quotient.inductionOn c (fun b => congrArg (Quotient.mk _) (e.apply_symm_apply b))

end ExoticS4.Gl2.Blanchet.BoundaryCycles

