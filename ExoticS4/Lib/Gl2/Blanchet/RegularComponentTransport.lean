module

public import ExoticS4.Lib.Gl2.Blanchet.RegularSubdivisionTransport
public import ExoticS4.Lib.Gl2.Blanchet.BoundaryCycleEquiv

/-!
# Transport of maximal regular components

A bijection of regular pieces preserving and reflecting oriented adjacency
preserves the actual maximal intervals, their endpoints and the closed
regular components. This applies to the complementary part of a marked
sewing, where successive retained pieces must be combined before selection
(BHPW (2.19), l.616–620, and the exercise at l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X Y : Type} (p : Equiv.Perm X) (q : Equiv.Perm Y)
  (R : X → Prop) (S : Y → Prop) (e : Piece R ≃ Piece S)
  (he : ∀ x y, p x.val = y.val ↔ q (e x).val = (e y).val)

include he

/-- The inverse bijection also preserves and reflects oriented adjacency
(BHPW (2.19), l.616–620). -/
theorem adjacency_symm (x y : Piece S) :
    q x.val = y.val ↔ p (e.symm x).val = (e.symm y).val := by
  simpa only [Equiv.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm

/-- A regular predecessor is carried to a regular predecessor; this
uses the actual adjacency, not just component membership
(BHPW (2.19), l.616–620). -/
theorem map_predecessor_regular (x : Piece R) (hx : R (p.symm x.val)) :
    S (q.symm (e x).val) :=
  ((Equiv.eq_symm_apply q).mpr
    ((he ⟨p.symm x.val, hx⟩ x).mp (p.apply_symm_apply x.val))) ▸
      (e ⟨p.symm x.val, hx⟩).property

/-- Both occurrences have exactly the same initial interfaces
(BHPW (2.19), l.616–620). -/
theorem predecessor_regular_iff (x : Piece R) :
    R (p.symm x.val) ↔ S (q.symm (e x).val) :=
  ⟨map_predecessor_regular p q R S e he x,
    fun hx => by
      simpa only [Equiv.symm_apply_apply] using
        map_predecessor_regular q p S R e.symm
          (adjacency_symm p q R S e he) (e x) hx⟩

/-- The bijection on actual initial pieces of maximal intervals
(BHPW (2.19), l.616–620). -/
def initialEquiv : Initial p R ≃ Initial q S :=
  e.subtypeEquiv (fun x => not_congr (predecessor_regular_iff p q R S e he x))

/-- Regular successors correspond as well, retaining terminal interfaces
(BHPW (2.19), l.616–620). -/
theorem map_successor_regular (x : Piece R) (hx : R (p x.val)) :
    S (q (e x).val) :=
  ((he x ⟨p x.val, hx⟩).mp rfl).symm ▸ (e ⟨p x.val, hx⟩).property

/-- Both occurrences have exactly the same terminal interfaces
(BHPW (2.19), l.616–620). -/
theorem successor_regular_iff (x : Piece R) :
    R (p x.val) ↔ S (q (e x).val) :=
  ⟨map_successor_regular p q R S e he x,
    fun hx => by
      simpa only [Equiv.symm_apply_apply] using
        map_successor_regular q p S R e.symm
          (adjacency_symm p q R S e he) (e x) hx⟩

/-- The bijection on actual terminal pieces of maximal intervals
(BHPW (2.19), l.616–620). -/
def terminalEquiv : Terminal p R ≃ Terminal q S :=
  e.subtypeEquiv (fun x => not_congr (successor_regular_iff p q R S e he x))

/-- Every oriented regular path is carried to an oriented regular path
(BHPW (2.19), l.616–620). -/
theorem map_path {x y : Piece R} (h : Path p R x y) : Path q S (e x) (e y) := by
  exact h.lift e (fun a b hab => (he a b).mp hab)

/-- Reachability is preserved and reflected on all retained pieces
(BHPW (2.19), l.616–620). -/
theorem path_iff (x y : Piece R) : Path p R x y ↔ Path q S (e x) (e y) :=
  ⟨map_path p q R S e he, fun h => by
    simpa only [Equiv.symm_apply_apply] using
      map_path q p S R e.symm (adjacency_symm p q R S e he) h⟩

/-- Membership in a maximal interval is preserved and reflected
(BHPW (2.19), l.616–620). -/
theorem interval_mem_iff (x : Piece R) :
    (∃ a : Initial p R, Path p R a.val x) ↔
      ∃ b : Initial q S, Path q S b.val (e x) :=
  ⟨fun ⟨a, ha⟩ => ⟨initialEquiv p q R S e he a, map_path p q R S e he ha⟩,
    fun ⟨b, hb⟩ => ⟨(initialEquiv p q R S e he).symm b,
      (path_iff p q R S e he _ x).mpr ((e.apply_symm_apply b.val).symm ▸ hb)⟩⟩

/-- The actual pieces outside maximal intervals correspond
(BHPW (2.19), l.616–620). -/
def outsideEquiv :
    {x : Piece R // ¬ ∃ a : Initial p R, Path p R a.val x} ≃
      {y : Piece S // ¬ ∃ b : Initial q S, Path q S b.val y} :=
  e.subtypeEquiv (fun x => not_congr (interval_mem_iff p q R S e he x))

variable [Finite X] [Finite Y]

/-- The actual closed regular pieces correspond, with complete support
on both boundaries (BHPW (2.19), l.616–620). -/
def loopEquiv : (suppressionNext p R).traceLoop ≃ (suppressionNext q S).traceLoop :=
  (loopEquivOutside p R).trans ((outsideEquiv p q R S e he).trans
    (loopEquivOutside q S).symm)

/-- Closed-piece transport is the original piece bijection
(BHPW (2.19), l.616–620). -/
@[simp] theorem loopEquiv_val (u : (suppressionNext p R).traceLoop) :
    (loopEquiv p q R S e he u).val = e u.val := rfl

/-- Closed-piece transport retains every oriented successor
(BHPW (2.19), l.616–620). -/
theorem loopEquiv_next (u : (suppressionNext p R).traceLoop) :
    (suppressionNext q S).traceLoopPerm (loopEquiv p q R S e he u) =
      loopEquiv p q R S e he ((suppressionNext p R).traceLoopPerm u) := by
  exact Subtype.ext (Subtype.ext
    ((loop_next q S (loopEquiv p q R S e he u)).symm.trans
      ((he u.val ((suppressionNext p R).traceLoopPerm u).val).mp (loop_next p R u))))

/-- The actual oriented closed components correspond bijectively
(BHPW (2.19), l.616–620). -/
def componentCircleEquiv : Circle p R ≃ Circle q S :=
  BoundaryCycles.congr (suppressionNext p R).traceLoopPerm
    (suppressionNext q S).traceLoopPerm (loopEquiv p q R S e he)
    (fun u => (loopEquiv_next p q R S e he u).symm)

/-- A closed component contains exactly the transported original pieces
(BHPW (2.19), l.616–620). -/
@[simp] theorem componentCircleEquiv_mk (u : (suppressionNext p R).traceLoop) :
    componentCircleEquiv p q R S e he ⟦u⟧ = ⟦loopEquiv p q R S e he u⟧ := rfl

omit he in
/-- A terminal piece reachable from an initial piece is the actual
terminal piece of that maximal interval (BHPW (2.19), l.616–620). -/
theorem terminal_path_unique (a : Initial p R) (t : Terminal p R)
    (h : Path p R a.val t.val) : endpoints p R a = t := by
  obtain ⟨i, hi⟩ := path_position p R a h
  have hilast : ¬ i.val + 1 < intervalLength p R a := fun hn =>
    t.property (by simpa only [← hi, intervalPiece, Function.iterate_succ_apply'] using
      interval_regular p R a hn)
  exact Subtype.ext ((intervalPiece_last p R a).symm.trans
    ((congrArg (intervalPiece p R a) (Fin.ext
      (show intervalLength p R a - 1 = i.val from by omega))).trans hi))

/-- Transport commutes with maximal-interval continuation to its actual
terminal interface (BHPW (2.19), l.616–620). -/
theorem endpoints_transport (a : Initial p R) :
    terminalEquiv p q R S e he (endpoints p R a) =
      endpoints q S (initialEquiv p q R S e he a) :=
  (terminal_path_unique q S (initialEquiv p q R S e he a)
    (terminalEquiv p q R S e he (endpoints p R a))
    (map_path p q R S e he (endpoints_path p R a))).symm

omit he in
/-- The finite positions on one maximal interval are exactly its
reachable actual pieces (BHPW (2.19), l.616–620). -/
def intervalPositionEquiv (a : Initial p R) :
    Fin (intervalLength p R a) ≃ {x : Piece R // Path p R a.val x} :=
  Equiv.ofBijective
    (fun i => ⟨intervalPiece p R a i, intervalPiece_path p R a i.val i.isLt⟩)
    ⟨fun i j h => Fin.ext (congrArg
      (fun z : (a : Initial p R) × Fin (intervalLength p R a) => z.2.val)
      (show (⟨a, i⟩ : (a : Initial p R) × Fin (intervalLength p R a)) = ⟨a, j⟩ from
        intervalPiece_injective p R (congrArg Subtype.val h))),
      fun x => (path_position p R a x.property).elim
        (fun i hi => ⟨i, Subtype.ext hi⟩)⟩

/-- Transport gives a bijection on all reachable pieces of each maximal
interval (BHPW (2.19), l.616–620). -/
def intervalPathEquiv (a : Initial p R) :
    {x : Piece R // Path p R a.val x} ≃
      {y : Piece S // Path q S (initialEquiv p q R S e he a).val y} :=
  e.subtypeEquiv (fun x => path_iff p q R S e he a.val x)

/-- Every complementary interval has the same number of actual pieces
on the two boundaries (BHPW (2.19), l.616–620). -/
theorem intervalLength_transport (a : Initial p R) :
    intervalLength p R a = intervalLength q S (initialEquiv p q R S e he a) := by
  simpa only [Nat.card_fin] using Nat.card_congr
    ((intervalPositionEquiv p R a).trans ((intervalPathEquiv p q R S e he a).trans
      (intervalPositionEquiv q S (initialEquiv p q R S e he a)).symm))

end ExoticS4.Gl2.Blanchet.RegularContinuation
