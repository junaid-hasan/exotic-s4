module

public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentTransport
public import ExoticS4.Lib.Gl2.Blanchet.RegularInterface
public import ExoticS4.Lib.Gl2.Blanchet.MarkedRegularAdjacency

/-!
# Maximal regular intervals under subdivision

Subdividing oriented pieces retains both interfaces of each maximal
regular interval and its actual endpoint continuation
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularSubdivision

open RegularContinuation

variable {X : Type} [Fintype X] (p : Equiv.Perm X) (n : X → ℕ) (R : X → Prop)

/-- Every new piece has the regularity of its original piece
(BHPW (2.19), l.616–620). -/
abbrev RefinedRegular (x : Segment n) : Prop := R x.1

/-- The initial interfaces are exactly the original initial interfaces
at position zero (BHPW l.616–620). -/
theorem initial_iff (x : Segment n) (hx : RefinedRegular n R x) :
    ¬ RefinedRegular n R ((next p n).symm x) ↔
      x.2.val = 0 ∧ ¬ R (p.symm x.1) := by
  rcases x with ⟨a, i⟩
  by_cases h : i.val = 0
  · have he : i = 0 := Fin.ext h
    simpa only [he, RefinedRegular, first_apply, Fin.val_zero, true_and] using
      not_congr (congrArg (fun x : Segment n => R x.1) (prev_first p n a)).to_iff
  · simp only [prev_of_pos p n a i (Nat.pos_of_ne_zero h), RefinedRegular,
      show R a from hx, not_true_eq_false, h, false_and]

/-- Initial pieces of maximal regular intervals correspond by
forgetting the inserted marks (BHPW l.616–620). -/
def initialEquiv : Initial (next p n) (RefinedRegular n R) ≃ Initial p R where
  toFun a := ⟨⟨a.val.val.1, a.val.property⟩,
    ((initial_iff p n R a.val.val a.val.property).mp a.property).2⟩
  invFun a := ⟨⟨first n a.val.val, a.val.property⟩,
    (initial_iff p n R _ a.val.property).mpr ⟨rfl, a.property⟩⟩
  left_inv a := Subtype.ext (Subtype.ext (Sigma.ext rfl (heq_of_eq
    (Fin.ext ((initial_iff p n R a.val.val a.val.property).mp a.property).1.symm))))
  right_inv _ := rfl

/-- Terminal interfaces are exactly the final subdivision positions
at original terminal interfaces (BHPW l.616–620). -/
theorem terminal_iff (x : Segment n) (hx : RefinedRegular n R x) :
    ¬ RefinedRegular n R (next p n x) ↔
      x.2.val = n x.1 ∧ ¬ R (p x.1) := by
  rcases x with ⟨a, i⟩
  by_cases h : i.val < n a
  · simp only [next_of_lt p n a i h, RefinedRegular, show R a from hx,
      not_true_eq_false, show i.val ≠ n a from Nat.ne_of_lt h, false_and]
  · have he : i = Fin.last (n a) := Fin.ext (by simp only [Fin.val_last]; omega)
    simp only [he, next_last, RefinedRegular, first_apply, Fin.val_last, true_and]

/-- Terminal pieces of maximal intervals correspond by forgetting
marks, with the inverse at the final position (BHPW l.616–620). -/
def terminalEquiv : Terminal (next p n) (RefinedRegular n R) ≃ Terminal p R where
  toFun a := ⟨⟨a.val.val.1, a.val.property⟩,
    ((terminal_iff p n R a.val.val a.val.property).mp a.property).2⟩
  invFun a := ⟨⟨⟨a.val.val, Fin.last (n a.val.val)⟩, a.val.property⟩,
    (terminal_iff p n R _ a.val.property).mpr ⟨rfl, a.property⟩⟩
  left_inv a := Subtype.ext (Subtype.ext (Sigma.ext rfl (heq_of_eq
    (Fin.ext ((terminal_iff p n R a.val.val a.val.property).mp a.property).1.symm))))
  right_inv _ := rfl

/-- Forget inserted marks on an actual regular piece
(BHPW l.616–620). -/
def projectPiece (x : Piece (RefinedRegular n R)) : Piece R := ⟨x.val.1, x.property⟩

/-- A subdivided successor projects to a constant step or to an
original oriented regular step (BHPW l.616–620). -/
theorem project_step (x y : Piece (RefinedRegular n R))
    (h : next p n x.val = y.val) : Path p R (projectPiece n R x) (projectPiece n R y) := by
  by_cases hi : x.val.2.val < n x.val.1
  · have ht := congrArg (fun z : Segment n => z.1)
      ((next_of_lt p n x.val.1 x.val.2 hi).symm.trans h)
    exact (Subtype.ext ht : projectPiece n R x = projectPiece n R y) ▸
      Relation.ReflTransGen.refl
  · have he : x.val = ⟨x.val.1, Fin.last (n x.val.1)⟩ :=
      Sigma.ext rfl (heq_of_eq (Fin.ext (by simp only [Fin.val_last]; omega)))
    have ht := congrArg (fun z : Segment n => z.1)
      (((congrArg (next p n) he).trans (next_last p n x.val.1)).symm.trans h)
    exact Relation.ReflTransGen.single ht

/-- Every regular path projects through all inserted marks to an
oriented path of original regular pieces (BHPW l.616–620). -/
theorem project_path {x y : Piece (RefinedRegular n R)}
    (h : Path (next p n) (RefinedRegular n R) x y) :
    Path p R (projectPiece n R x) (projectPiece n R y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h hab ih => exact ih.trans (project_step p n R _ _ hab)

/-- Forgetting inserted marks commutes with actual continuation from
each initial interface to its terminal interface (BHPW l.616–620). -/
theorem endpoints_refinement (a : Initial (next p n) (RefinedRegular n R)) :
    terminalEquiv p n R (endpoints (next p n) (RefinedRegular n R) a) =
      endpoints p R (initialEquiv p n R a) :=
  (terminal_path_unique p R (initialEquiv p n R a)
    (terminalEquiv p n R (endpoints (next p n) (RefinedRegular n R) a))
    (project_path p n R (endpoints_path (next p n) (RefinedRegular n R) a))).symm

end ExoticS4.Gl2.Blanchet.RegularSubdivision
