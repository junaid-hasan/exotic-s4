module

public import ExoticS4.Lib.Gl2.Blanchet.RegularPathSubdivision

/-!
# Partition of retained regular pieces into intervals and circles

The interval subdivision and closed regular continuation account for every
retained piece (BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X : Type} [Finite X] (p : Equiv.Perm X) (R : X → Prop)

/-- Closed regular continuation is invariant under taking the previous
oriented regular piece (BHPW (2.19), l.616–620). -/
theorem loop_backward {x y : Piece R} (h : p x.val = y.val)
    (hy : y ∈ (suppressionNext p R).traceLoop) : x ∈ (suppressionNext p R).traceLoop := by
  have he := loop_next p R ((suppressionNext p R).traceLoopPerm.symm ⟨y, hy⟩)
  have hx := p.injective (h.trans (by
    simpa only [Equiv.apply_symm_apply] using he.symm))
  exact (Subtype.ext hx).symm ▸
    ((suppressionNext p R).traceLoopPerm.symm ⟨y, hy⟩).property

/-- No initial regular piece belongs to a closed regular component
(BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
theorem initial_not_loop (a : Initial p R) : a.val ∉ (suppressionNext p R).traceLoop := by
  intro ha
  have he : p ((suppressionNext p R).traceLoopPerm.symm ⟨a.val, ha⟩).val.val = a.val.val := by
    simpa only [Equiv.apply_symm_apply] using
      loop_next p R ((suppressionNext p R).traceLoopPerm.symm ⟨a.val, ha⟩)
  exact a.property (by simpa only [← he, Equiv.symm_apply_apply] using
    ((suppressionNext p R).traceLoopPerm.symm ⟨a.val, ha⟩).val.property)

/-- A regular path cannot enter a closed regular component from an
interval (BHPW (2.19), l.616–620). -/
theorem path_loop_backward {x y : Piece R} (h : Path p R x y) :
    y ∈ (suppressionNext p R).traceLoop → x ∈ (suppressionNext p R).traceLoop := by
  induction h with
  | refl => exact id
  | tail h hab ih => exact fun hy => ih (loop_backward p R hab hy)

/-- Interval pieces and closed regular pieces are disjoint
(BHPW (2.19), l.616–620). -/
theorem interval_not_loop (x : IntervalPiece p R) :
    x.val ∉ (suppressionNext p R).traceLoop :=
  x.property.elim (fun a ha hx => initial_not_loop p R a (path_loop_backward p R ha hx))

/-- A terminal regular piece belongs to its uniquely continued interval
(BHPW (2.19), l.616–620). -/
theorem terminal_is_interval (t : Terminal p R) :
    ∃ a : Initial p R, Path p R a.val t.val :=
  ⟨(endpoints p R).symm t, by
    simpa only [Equiv.apply_symm_apply] using
      endpoints_path p R ((endpoints p R).symm t)⟩

/-- A regular piece outside all maximal intervals has a regular successor
(BHPW (2.19), l.616–620). -/
theorem outside_interval_next_regular (x : Piece R)
    (hx : ¬ ∃ a : Initial p R, Path p R a.val x) : R (p x.val) := by
  by_contra hn
  exact hx (terminal_is_interval p R ⟨x, hn⟩)

/-- Taking the predecessor of a noninitial subdivision position reduces
its position by one (BHPW (2.19), l.616–620). -/
theorem intervalPiece_prev (a : Initial p R) (i : Fin (intervalLength p R a))
    (hi : 0 < i.val) :
    p.symm (intervalPiece p R a i).val =
      (intervalPiece p R a ⟨i.val - 1, by omega⟩).val := by
  apply (Equiv.symm_apply_eq _).mpr
  simp only [intervalPiece, ← Function.iterate_succ_apply', show (i.val - 1).succ = i.val by omega]

/-- A regular predecessor of an interval piece belongs to the same
maximal interval (BHPW (2.19), l.616–620). -/
theorem interval_predecessor {x : Piece R} (hx : ∃ a : Initial p R, Path p R a.val x)
    (hprev : R (p.symm x.val)) :
    ∃ a : Initial p R, Path p R a.val ⟨p.symm x.val, hprev⟩ := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨i, rfl⟩ := path_position p R a ha
  by_cases hi : 0 < i.val
  · exact ⟨a, (show (⟨p.symm (intervalPiece p R a i).val, hprev⟩ : Piece R) =
        intervalPiece p R a ⟨i.val - 1, by omega⟩ from
          Subtype.ext (intervalPiece_prev p R a i hi)).symm ▸
      intervalPiece_path p R a (i.val - 1) (by omega)⟩
  · exact False.elim (a.property (by
      simpa only [intervalPiece, show i.val = 0 by omega, Function.iterate_zero_apply] using hprev))

/-- A successor of a regular piece outside the intervals remains outside
all intervals (BHPW (2.19), l.616–620). -/
theorem outside_interval_next (x : Piece R)
    (hx : ¬ ∃ a : Initial p R, Path p R a.val x) :
    ¬ ∃ a : Initial p R,
      Path p R a.val ⟨p x.val, outside_interval_next_regular p R x hx⟩ := by
  intro hn
  exact hx (by simpa only [Equiv.symm_apply_apply] using
    interval_predecessor p R hn (by simpa only [Equiv.symm_apply_apply] using x.property))

/-- The successor permutation on regular pieces outside the intervals.
Finiteness proves surjectivity from the original successor's injectivity
(BHPW (2.19), l.616–620). -/
def outsideNext : Equiv.Perm {x : Piece R // ¬ ∃ a : Initial p R, Path p R a.val x} :=
  Equiv.ofBijective
    (fun x => ⟨⟨p x.val.val, outside_interval_next_regular p R x.val x.property⟩,
      outside_interval_next p R x.val x.property⟩)
    (Finite.injective_iff_bijective.mp (fun _ _ h =>
      Subtype.ext (Subtype.ext (p.injective (congrArg (fun z => z.val.val) h)))))

/-- Outside the intervals, every continuation step remains in the
suppressed regular part (BHPW (2.19), l.616–620). -/
theorem outside_iterate
    (x : {x : Piece R // ¬ ∃ a : Initial p R, Path p R a.val x}) (n : ℕ) :
    (suppressionNext p R).traceStep^[n] (.inr x.val) =
      .inr ((outsideNext p R ^ n) x).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [Function.iterate_succ_apply', ih, Equiv.traceStep_inr,
      pow_succ', Equiv.Perm.mul_apply] using
      suppressionNext_regular p R (a := ((outsideNext p R ^ n) x).val)
        (b := (outsideNext p R ((outsideNext p R ^ n) x)).val) rfl

/-- Every regular piece outside all intervals lies on an actual closed
regular component. Finiteness supplies the periodicity, without any
termination assumption (BHPW (2.19), l.616–620). -/
theorem outside_mem_loop
    (x : {x : Piece R // ¬ ∃ a : Initial p R, Path p R a.val x}) :
    x.val ∈ (suppressionNext p R).traceLoop :=
  (Equiv.mem_traceLoop_iff (suppressionNext p R)).mpr
    ⟨orderOf (outsideNext p R), orderOf_pos _, by
    simpa only [pow_orderOf_eq_one, Equiv.Perm.one_apply] using
      outside_iterate p R x (orderOf (outsideNext p R))⟩

/-- Closed regular pieces are exactly the complement of the interval
pieces (BHPW (2.19), l.616–620). -/
def loopEquivOutside : (suppressionNext p R).traceLoop ≃
    {x : Piece R // ¬ ∃ a : Initial p R, Path p R a.val x} where
  toFun u := ⟨u.val, fun h => interval_not_loop p R ⟨u.val, h⟩ u.property⟩
  invFun x := ⟨x.val, outside_mem_loop p R x⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
/-- The complete decomposition of actual regular pieces into oriented
interval positions and closed regular pieces. Neither original nor newly
closed circles are omitted (BHPW (2.19), l.616–620). -/
def piecePartition :
    (((a : Initial p R) × Fin (intervalLength p R a)) ⊕
      (suppressionNext p R).traceLoop) ≃ Piece R :=
  (Equiv.sumCongr (intervalSubdivision p R) (loopEquivOutside p R)).trans
    (Equiv.sumCompl (fun x : Piece R => ∃ a : Initial p R, Path p R a.val x))

/-- Interval positions retain their actual oriented pieces
(BHPW (2.19), l.616–620). -/
@[simp] theorem piecePartition_interval (a : Initial p R) (i : Fin (intervalLength p R a)) :
    piecePartition p R (.inl ⟨a, i⟩) = intervalPiece p R a i := rfl

/-- Closed regular pieces retain their original occurrences
(BHPW (2.19), l.616–620). -/
@[simp] theorem piecePartition_loop (u : (suppressionNext p R).traceLoop) :
    piecePartition p R (.inr u) = u.val := rfl

end ExoticS4.Gl2.Blanchet.RegularContinuation
