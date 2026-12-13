module

public import ExoticS4.Lib.Gl2.Blanchet.RegularContraction

/-!
# Oriented subdivision of maximal regular intervals

Enumerate the actual regular pieces between successive binding interfaces.
These positions provide the interval part of subdivision transport for
open marked sewings (BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X : Type} (p : Equiv.Perm X) (R : X → Prop)

/-- A regular path follows a finite number of actual boundary successors
(BHPW (2.19), l.616–620). -/
theorem path_iterate {x y : Piece R} (h : Path p R x y) :
    ∃ n : ℕ, (p : X → X)^[n] x.val = y.val := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail h hab ih => exact ih.elim (fun n hn =>
      ⟨n + 1, (Function.iterate_succ_apply' p n x.val).trans ((congrArg p hn).trans hab)⟩)

variable [Finite X]

/-- A regular interval reaches a binding interface after finitely many
actual successor steps (BHPW (2.19), l.616–620). -/
theorem exists_interval_exit (a : Initial p R) :
    ∃ n : ℕ, ¬ R ((p : X → X)^[n] a.val.val) := by
  obtain ⟨n, hn⟩ := path_iterate p R (endpoints_path p R a)
  exact ⟨n + 1, by simpa only [Function.iterate_succ_apply', hn] using
    (endpoints p R a).property⟩

open Classical in
/-- The number of retained pieces of a maximal regular interval is its
first exit time, measured from its actual initial piece
(BHPW (2.19), l.616–620). -/
def intervalLength (a : Initial p R) : ℕ := Nat.find (exists_interval_exit p R a)

/-- Before the first exit, every enumerated piece is regular
(BHPW (2.19), l.616–620). -/
theorem interval_regular (a : Initial p R) {i : ℕ} (hi : i < intervalLength p R a) :
    R ((p : X → X)^[i] a.val.val) := by
  classical
  exact not_not.mp (Nat.find_min (exists_interval_exit p R a) hi)

open Classical in
/-- The first excluded successor is a binding-side piece
(BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
theorem interval_exit (a : Initial p R) :
    ¬ R ((p : X → X)^[intervalLength p R a] a.val.val) :=
  Nat.find_spec (exists_interval_exit p R a)

/-- Every maximal regular interval has at least one retained piece
(BHPW (2.19), l.616–620). -/
theorem intervalLength_pos (a : Initial p R) : 0 < intervalLength p R a := by
  by_contra h
  exact interval_exit p R a (by simpa only [show intervalLength p R a = 0 by omega,
    Function.iterate_zero_apply] using a.val.property)

/-- The oriented position `i` is the `i`th actual boundary successor of
the initial piece (BHPW (2.19), l.616–620). -/
def intervalPiece (a : Initial p R) (i : Fin (intervalLength p R a)) : Piece R :=
  ⟨(p : X → X)^[i.val] a.val.val, interval_regular p R a i.isLt⟩

/-- Position zero is the original initial piece
(BHPW (2.19), l.616–620). -/
@[simp] theorem intervalPiece_zero (a : Initial p R) :
    intervalPiece p R a ⟨0, intervalLength_pos p R a⟩ = a.val := rfl

/-- Internal positions follow the actual oriented successor, without
passing through a binding side (BHPW (2.19), l.616–620). -/
theorem intervalPiece_succ (a : Initial p R) (i : ℕ)
    (hi : i + 1 < intervalLength p R a) :
    (intervalPiece p R a ⟨i + 1, hi⟩).val =
      p (intervalPiece p R a ⟨i, by omega⟩).val :=
  Function.iterate_succ_apply' p i a.val.val

/-- Every enumerated position is reached by an actual regular path
(BHPW (2.19), l.616–620). -/
theorem intervalPiece_path (a : Initial p R) (i : ℕ)
    (hi : i < intervalLength p R a) :
    Path p R a.val (intervalPiece p R a ⟨i, hi⟩) := by
  induction i with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih => exact (ih (by omega)).tail (intervalPiece_succ p R a i hi).symm

/-- Every regular path from an initial piece occurs before its first
binding interface (BHPW (2.19), l.616–620). -/
theorem path_position (a : Initial p R) {x : Piece R} (h : Path p R a.val x) :
    ∃ i : Fin (intervalLength p R a), intervalPiece p R a i = x := by
  induction h with
  | refl => exact ⟨⟨0, intervalLength_pos p R a⟩, rfl⟩
  | @tail b c h hbc ih =>
    obtain ⟨i, rfl⟩ := ih
    have hi : i.val + 1 < intervalLength p R a := by
      by_contra hn
      exact interval_exit p R a (by
        simpa only [show intervalLength p R a = i.val + 1 by omega,
          Function.iterate_succ_apply'] using hbc.symm ▸ c.property)
    exact ⟨⟨i.val + 1, hi⟩, Subtype.ext ((intervalPiece_succ p R a i.val hi).trans hbc)⟩

/-- An initial piece cannot reappear inside a regular interval
(BHPW (2.19), l.616–620). -/
theorem initial_position {a b : Initial p R} {n : ℕ}
    (hn : n < intervalLength p R b) (h : (p : X → X)^[n] b.val.val = a.val.val) :
    n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    apply False.elim
    exact a.property (by simpa only [← h, Function.iterate_succ_apply',
      Equiv.symm_apply_apply] using interval_regular p R b (show n < intervalLength p R b by omega))

/-- Equal positions with ordered indices have the same index and initial
piece (BHPW (2.19), l.616–620). -/
theorem intervalPiece_eq_of_le {a b : Initial p R}
    (i : Fin (intervalLength p R a)) (j : Fin (intervalLength p R b))
    (hij : i.val ≤ j.val) (h : intervalPiece p R a i = intervalPiece p R b j) :
    i.val = j.val ∧ a = b := by
  have he : (p : X → X)^[j.val - i.val] b.val.val = a.val.val := by
    apply (p.injective.iterate i.val)
    simpa only [intervalPiece, ← Function.iterate_add_apply,
      show i.val + (j.val - i.val) = j.val by omega]
      using congrArg Subtype.val h.symm
  have hz := initial_position p R (show j.val - i.val < intervalLength p R b by omega) he
  exact ⟨by omega, Subtype.ext (Subtype.ext (by
    simpa only [hz, Function.iterate_zero_apply] using he.symm))⟩

/-- Every actual interval piece has a unique interval and oriented
position (BHPW (2.19), l.616–620). -/
theorem intervalPiece_injective : Function.Injective
    (fun z : (a : Initial p R) × Fin (intervalLength p R a) => intervalPiece p R z.1 z.2) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have hab : i.val = j.val ∧ a = b := (le_total i.val j.val).elim
    (fun hi => intervalPiece_eq_of_le p R i j hi h)
    (fun hj => let he := intervalPiece_eq_of_le p R j i hj h.symm; ⟨he.1.symm, he.2.symm⟩)
  rcases hab with ⟨hij, rfl⟩
  exact congrArg (Sigma.mk a) (Fin.ext hij)

/-- The last retained position is the actual terminal piece, so the
subdivision retains both binding interfaces (BHPW (2.19), l.616–620). -/
theorem intervalPiece_last (a : Initial p R) :
    intervalPiece p R a
      ⟨intervalLength p R a - 1, Nat.sub_lt (intervalLength_pos p R a) Nat.zero_lt_one⟩ =
      (endpoints p R a).val := by
  obtain ⟨i, hi⟩ := path_position p R a (endpoints_path p R a)
  have he : ¬ i.val + 1 < intervalLength p R a := fun h =>
    (endpoints p R a).property (by
      simpa only [← hi, intervalPiece, Function.iterate_succ_apply'] using interval_regular p R a h)
  exact (congrArg (intervalPiece p R a) (Fin.ext (by dsimp; omega))).trans hi

/-- Actual pieces on maximal regular intervals, with reachability used
only as a proved classification (BHPW (2.19), l.616–620). -/
abbrev IntervalPiece := {x : Piece R // ∃ a : Initial p R, Path p R a.val x}

/-- The complete interval subdivision bijection. Every position is an
actual retained piece and every interval piece occurs exactly once
(BHPW (2.19), l.616–620). -/
def intervalSubdivision :
    ((a : Initial p R) × Fin (intervalLength p R a)) ≃ IntervalPiece p R :=
  Equiv.ofBijective
    (fun z => ⟨intervalPiece p R z.1 z.2, z.1, intervalPiece_path p R z.1 z.2.val z.2.isLt⟩)
    ⟨fun _ _ h => intervalPiece_injective p R (congrArg Subtype.val h),
      fun x => x.property.elim (fun a ha => (path_position p R a ha).elim
        (fun i hi => ⟨⟨a, i⟩, Subtype.ext hi⟩))⟩

/-- Every label constant on oriented boundary successors is retained at
every subdivision position, including the actual sewn facet label
(BHPW l.458–487, 616–620, 728–740). -/
theorem intervalPiece_preserves {M : Type*} (l : X → M)
    (hl : ∀ x, l (p x) = l x) (a : Initial p R) (i : ℕ)
    (hi : i < intervalLength p R a) :
    l (intervalPiece p R a ⟨i, hi⟩).val = l a.val.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (congrArg l (intervalPiece_succ p R a i hi)).trans ((hl _).trans (ih (by omega)))

end ExoticS4.Gl2.Blanchet.RegularContinuation
