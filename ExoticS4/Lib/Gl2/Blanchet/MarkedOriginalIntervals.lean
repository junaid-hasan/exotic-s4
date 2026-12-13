module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlagPieces
public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentTransport

/-!
# Original maximal marked regular intervals

Original oriented edges label all maximal regular intervals of a marked
prefoam boundary. Their first and last pieces are the original oriented
edge ends (BHPW l.478–487, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)

/-- Each original maximal marked regular interval begins at exactly
its original oriented edge end (BHPW l.478–487, 616–627). -/
theorem originalInitial_flagPiece (x : Initial (next F red circle n)
    (IsRegular F red circle n)) :
    ∃ e : {e : W.Edge // W.redEdge e = red}, x.val = flagPiece F red circle n e false := by
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp
    (fun hn => x.property ((prev_regular_iff F red circle n x.val).mpr hn))
  have hc := endpoint_color F red circle n he
  exact ⟨⟨e.1, hc.1⟩, eq_flagPiece F red circle n ⟨e.1, hc.1⟩ false
    (he.trans (congrArg some (Prod.ext rfl hc.2)))⟩

/-- Original colored edges label all maximal marked regular intervals,
independently of the filling's binding matching
(BHPW l.478–487, 616–627, 774). -/
def originalInitialEquiv : {e : W.Edge // W.redEdge e = red} ≃
    Initial (next F red circle n) (IsRegular F red circle n) :=
  Equiv.ofBijective
    (fun e => ⟨flagPiece F red circle n e false, fun hx => (Option.some_ne_none _)
      ((endpoint_flagPiece F red circle n e false).symm.trans
        ((prev_regular_iff F red circle n _).mp hx))⟩)
    ⟨fun _ _ he => Sum.inl.inj
      (congrArg (fun x : Initial (next F red circle n) (IsRegular F red circle n) =>
        (regularPieceEquiv F red circle n x.val).1) he),
      fun x => (originalInitial_flagPiece F red circle n x).elim
        (fun e he => ⟨e, Subtype.ext he.symm⟩)⟩

/-- Every original marked position is reached from the first piece of
its same oriented edge (BHPW l.616–627, 774). -/
theorem originalEdge_path (e : {e : W.Edge // W.redEdge e = red})
    (i : Fin (n (.inl e) + 1)) :
    Path (next F red circle n) (IsRegular F red circle n)
      (flagPiece F red circle n e false)
      ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩) := by
  induction i using Fin.induction with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih =>
    exact ih.tail (next_position F red circle n (.inl e) i.castSucc (by simp))

/-- The actual terminal piece of the original marked edge
(BHPW l.478–487, 616–627, 774). -/
def originalTerminal (e : {e : W.Edge // W.redEdge e = red}) :
    Terminal (next F red circle n) (IsRegular F red circle n) :=
  ⟨flagPiece F red circle n e true, fun hx => (Option.some_ne_none _)
    ((endpoint_flagPiece F red circle n e true).symm.trans
      ((next_regular_iff F red circle n _).mp hx))⟩

/-- Regular continuation along the original marked edge reaches its
original terminal end (BHPW l.478–487, 616–627, 774). -/
theorem originalInitial_endpoints (e : {e : W.Edge // W.redEdge e = red}) :
    endpoints (next F red circle n) (IsRegular F red circle n)
        (originalInitialEquiv F red circle n e) = originalTerminal F red circle n e :=
  terminal_path_unique _ _ _ _ (originalEdge_path F red circle n e (Fin.last _))

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
