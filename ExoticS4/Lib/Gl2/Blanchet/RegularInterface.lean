module

public import ExoticS4.Lib.Gl2.Blanchet.RegularContraction

/-!
# Interfaces of maximal regular intervals

The initial and terminal pieces of maximal regular intervals are
bijective with their actual adjacent nonregular binding pieces
(BHPW Figure 1, l.458–487, (2.19), l.616–620).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X : Type} (p : Equiv.Perm X) (R : X → Prop)

/-- A binding piece whose successor is regular determines the unique
initial regular piece immediately after it (BHPW l.458–487, 616–620). -/
def initialInterface : {x : {x : X // ¬ R x} // R (p x.val)} ≃ Initial p R where
  toFun x := ⟨⟨p x.val.val, x.property⟩, by simpa only [Equiv.symm_apply_apply]
    using x.val.property⟩
  invFun a := ⟨before p R a, by simpa only [before, Equiv.apply_symm_apply]
    using a.val.property⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; exact p.symm_apply_apply _
  right_inv a := by apply Subtype.ext; apply Subtype.ext; exact p.apply_symm_apply _

/-- The initial interface retains the actual binding piece before it
(BHPW Figure 1, l.478–487). -/
@[simp] theorem before_initialInterface (x : {x : {x : X // ¬ R x} // R (p x.val)}) :
    before p R (initialInterface p R x) = x.val := by
  apply Subtype.ext
  exact p.symm_apply_apply _

/-- A binding piece whose predecessor is regular determines the unique
terminal regular piece immediately before it (BHPW l.458–487, 616–620). -/
def terminalInterface : {x : {x : X // ¬ R x} // R (p.symm x.val)} ≃ Terminal p R where
  toFun x := ⟨⟨p.symm x.val.val, x.property⟩, by simpa only [Equiv.apply_symm_apply]
    using x.val.property⟩
  invFun a := ⟨after p R a, by simpa only [after, Equiv.symm_apply_apply]
    using a.val.property⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; exact p.apply_symm_apply _
  right_inv a := by apply Subtype.ext; apply Subtype.ext; exact p.symm_apply_apply _

/-- The terminal interface retains the actual binding piece after it
(BHPW Figure 1, l.478–487). -/
@[simp] theorem after_terminalInterface (x : {x : {x : X // ¬ R x} // R (p.symm x.val)}) :
    after p R (terminalInterface p R x) = x.val := by
  apply Subtype.ext
  exact p.apply_symm_apply _

end ExoticS4.Gl2.Blanchet.RegularContinuation
