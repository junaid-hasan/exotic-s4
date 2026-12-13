module

public import ExoticS4.Lib.Gl2.Blanchet.BoundaryTrace

/-!
# Maximal oriented regular paths in a cut boundary

For a finite boundary permutation and its actual regular pieces, finite
trace continues a regular path from the first piece after a binding side
to the last piece before a binding side. Components made entirely of
regular pieces are retained as vertex-free regular circles. Marked points
require no special choice of endpoint or representative
(BHPW Figure 1, l.458–487, (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X : Type} (p : Equiv.Perm X) (R : X → Prop)

/-- Actual regular pieces of the cut boundary (BHPW l.458–487, 616–620). -/
abbrev Piece := {x : X // R x}

/-- The initial piece of a regular path follows a binding side
(BHPW Figure 1, l.458–487). -/
abbrev Initial := {x : Piece R // ¬ R (p.symm x.val)}

/-- The terminal piece of a regular path precedes a binding side
(BHPW Figure 1, l.458–487). -/
abbrev Terminal := {x : Piece R // ¬ R (p x.val)}

/-- A noninitial regular piece is preceded by another regular piece
(BHPW (2.19), l.616–620). -/
abbrev Interior := {x : Piece R // R (p.symm x.val)}

open Classical in
/-- Separate initial regular pieces from the other regular pieces
(BHPW (2.19), l.616–620). -/
def partition : Initial p R ⊕ Interior p R ≃ Piece R :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl (fun x : Piece R => R (p.symm x.val)))

/-- Initial pieces retain their actual boundary occurrence
(BHPW (2.19), l.616–620). -/
@[simp] theorem partition_initial (x : Initial p R) : partition p R (.inl x) = x.val := rfl

/-- Interior pieces retain their actual boundary occurrence
(BHPW (2.19), l.616–620). -/
@[simp] theorem partition_interior (x : Interior p R) : partition p R (.inr x) = x.val := rfl

open Classical in
/-- Advance to the next regular piece, or stop at the terminal piece
before a binding side. This is a bijection, including when a path has
only one piece (BHPW (2.19), l.616–620). -/
def advance : Piece R ≃ Terminal p R ⊕ Interior p R where
  toFun x := if h : R (p x.val) then
    .inr ⟨⟨p x.val, h⟩, by simpa only [Equiv.symm_apply_apply] using x.property⟩
    else .inl ⟨x, h⟩
  invFun := Sum.elim Subtype.val (fun x => ⟨p.symm x.val.val, x.property⟩)
  left_inv x := by
    dsimp only
    split_ifs <;> simp
  right_inv x := by
    cases x with
    | inl x => simp [x.property]
    | inr x => simp [x.val.property]

/-- One regular continuation step, with internal regular pieces separated
from the actual oriented endpoints (BHPW (2.19), l.616–620). -/
def step : Initial p R ⊕ Interior p R ≃ Terminal p R ⊕ Interior p R :=
  (partition p R).trans (advance p R)

open Classical in
/-- Retain each nonregular binding-side piece and suppress precisely
regular pieces (BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
def suppressionPartition : {x : X // ¬ R x} ⊕ Piece R ≃ X :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl R)

/-- The actual boundary successor with its regular pieces separated
(BHPW (2.19), l.616–620). -/
abbrev suppressionNext := (suppressionPartition R).symm.permCongr p

variable [Finite X]

/-- Continue each initial piece to its uniquely determined terminal
piece. Finiteness and injectivity prove termination; no exit condition
is assumed (BHPW (2.19), l.616–620; F l.1213–1219). -/
def endpoints : Initial p R ≃ Terminal p R := (step p R).trace

/-- Actual vertex-free regular circles, counted as cycles rather than
as chosen pieces or oriented endpoint pairs (BHPW l.430–432, 616–620). -/
abbrev Circle := (suppressionNext p R).TraceCycle

/-- Regular continuation has finitely many interval components
(BHPW (2.19), l.616–620). -/
instance : Finite (Initial p R) := inferInstance

/-- Regular continuation has finitely many circle components
(BHPW (2.19), l.616–620). -/
instance : Finite (Circle p R) := inferInstance

omit [Finite X] in
/-- An internal continuation step is precisely the original oriented
boundary successor on regular pieces (BHPW (2.19), l.616–620). -/
theorem step_interior {u v : Interior p R}
    (h : step p R (.inr u) = .inr v) : p u.val.val = v.val.val := by
  have hh : advance p R u.val = .inr v := h
  simpa only [Equiv.symm_apply_apply, advance, Sum.elim_inr, Equiv.coe_fn_symm_mk,
    Equiv.apply_symm_apply] using
    congrArg (fun z => p ((advance p R).symm z).val) hh

omit [Finite X] in
/-- Locations of the terminal and internal continuation states
(BHPW (2.19), l.616–620). -/
def location : Terminal p R ⊕ Interior p R → X :=
  Sum.elim (fun x => x.val.val) (fun x => x.val.val)

omit [Finite X] in
/-- A continuation step preserves every label constant around the
actual cut boundary, in particular its sewn facet attachment
(BHPW l.458–487, 616–620, 728–740). -/
theorem advance_preserves {M : Type*} (l : X → M) (hl : ∀ x, l (p x) = l x)
    (x : Piece R) : l (location p R (advance p R x)) = l x.val := by
  classical
  by_cases h : R (p x.val) <;> simp [advance, location, h, hl]

omit [Finite X] in
/-- A directed path consisting entirely of actual regular pieces
(BHPW (2.19), l.616–620). -/
abbrev Path (x y : Piece R) : Prop :=
  Relation.ReflTransGen (fun a b : Piece R => p a.val = b.val) x y

omit [Finite X] in
/-- The actual regular piece at a continuation state
(BHPW (2.19), l.616–620). -/
def pieceLocation : Terminal p R ⊕ Interior p R → Piece R :=
  Sum.elim Subtype.val Subtype.val

omit [Finite X] in
/-- Advancing either follows one oriented regular piece or stops at its
terminal piece (BHPW (2.19), l.616–620). -/
theorem advance_path (x : Piece R) : Path p R x (pieceLocation p R (advance p R x)) := by
  classical
  by_cases h : R (p x.val)
  · simpa only [advance, Equiv.coe_fn_mk, dite_eq_left h, pieceLocation, Sum.elim_inr] using
      (Relation.ReflTransGen.single rfl : Path p R x ⟨p x.val, h⟩)
  · simpa only [advance, Equiv.coe_fn_mk, dite_eq_right h, pieceLocation, Sum.elim_inl] using
      (Relation.ReflTransGen.refl : Path p R x x)

omit [Finite X] in
/-- Every continuation state advances along actual regular pieces only
(BHPW (2.19), l.616–620). -/
theorem traceStep_path (x : Terminal p R ⊕ Interior p R) :
    Path p R (pieceLocation p R x) (pieceLocation p R ((step p R).traceStep x)) := by
  cases x with
  | inl a => simpa only [Equiv.traceStep_inl, pieceLocation, Sum.elim_inl] using
      (Relation.ReflTransGen.refl : Path p R a.val a.val)
  | inr u => simpa only [Equiv.traceStep_inr, pieceLocation, Sum.elim_inr,
      step, Equiv.trans_apply, partition_interior] using advance_path p R u.val

omit [Finite X] in
/-- Iterated continuation remains in the regular part of the cut
boundary (BHPW (2.19), l.616–620). -/
theorem iterate_path (x : Terminal p R ⊕ Interior p R) (n : ℕ) :
    Path p R (pieceLocation p R x) (pieceLocation p R ((step p R).traceStep^[n] x)) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using
      ih.trans (traceStep_path p R ((step p R).traceStep^[n] x))

/-- Each continued interval is connected by an oriented path of actual
regular pieces. This rules out passage through binding sides, including
at common boundary points (BHPW (2.19), l.616–620; F l.1213–1219). -/
theorem endpoints_path (a : Initial p R) :
    Path p R a.val (endpoints p R a).val := by
  obtain ⟨n, hn⟩ := (step p R).exists_iterate_traceStep_eq_trace a
  change Path p R a.val (pieceLocation p R (.inl ((step p R).trace a)))
  rw [← hn]
  exact (advance_path p R a.val).trans (iterate_path p R ((step p R) (.inl a)) n)

/-- Labels constant on the actual boundary have equal values at the two
ends of each regular interval (BHPW l.458–487, 616–620, 728–740). -/
theorem endpoints_preserves {M : Type*} (l : X → M) (hl : ∀ x, l (p x) = l x)
    (a : Initial p R) : l ((endpoints p R a).val.val) = l a.val.val :=
  (step p R).apply_inl_trace
    (fun x => l ((partition p R x).val)) (l ∘ location p R)
    (fun x => advance_preserves p R l hl (partition p R x)) (fun _ => rfl) a

/-- The boundary successor on a closed regular component is the actual
original successor; no binding side is traversed
(BHPW (2.19), l.616–620). -/
theorem loop_next (u : (suppressionNext p R).traceLoop) :
    p u.val.val = ((suppressionNext p R).traceLoopPerm u).val.val := by
  have h := congrArg (suppressionPartition R)
    ((suppressionNext p R).apply_inr_eq_inr_traceLoopPerm u)
  simpa [suppressionNext, Equiv.permCongr_apply, suppressionPartition] using h

/-- Contract regular paths in the actual cut boundary and retain every
vertex-free regular circle. The retained boundary permutation is on the
original binding-side pieces; their own contraction is separate
(BHPW l.458–487, 616–620, 728–740; F l.1213–1219). -/
def boundaryEquiv : BoundaryCycles p ≃
    BoundaryCycles (suppressionNext p R).trace ⊕ Circle p R :=
  (Quotient.congr (suppressionPartition R).symm (fun _ _ =>
    (Equiv.Perm.sameCycle_permCongr p (suppressionPartition R).symm).symm)).trans
      (BoundaryTrace.circleEquiv (suppressionNext p R))

/-- A retained binding-side piece belongs to the corresponding contracted
boundary circle (BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
@[simp] theorem boundaryEquiv_nonregular (x : {x : X // ¬ R x}) :
    boundaryEquiv p R ⟦x.val⟧ = .inl ⟦x⟧ := by
  have h : (suppressionPartition R).symm x.val = .inl x :=
    (Equiv.symm_apply_eq _).mpr rfl
  simp [boundaryEquiv, h]

/-- A closed regular piece belongs to its actual vertex-free circle
(BHPW l.430–432, (2.19), l.616–620). -/
@[simp] theorem boundaryEquiv_loop (u : (suppressionNext p R).traceLoop) :
    boundaryEquiv p R ⟦u.val.val⟧ = .inr ⟦u⟧ := by
  have h : (suppressionPartition R).symm u.val.val = .inr u.val :=
    (Equiv.symm_apply_eq _).mpr rfl
  simp [boundaryEquiv, h]

/-- The attached value of an actual vertex-free regular circle. The
boundary invariance is consumed in descending to the cyclic quotient
(BHPW l.458–487, 616–620, 728–740). -/
def circleAttachment {M : Type*} (l : X → M) (hl : ∀ x, l (p x) = l x) :
    Circle p R → M :=
  Equiv.TraceCycle.lift (suppressionNext p R) (fun u => l u.val)
    (fun u v h => by
      have hh := congrArg (suppressionPartition R) h
      have hp : p u.val = v.val := by
        simpa [suppressionNext, Equiv.permCongr_apply, suppressionPartition] using hh
      exact (congrArg l hp).symm.trans (hl u.val))

/-- A circle retains the attachment of every actual regular piece on it
(BHPW l.458–487, 616–620, 728–740). -/
@[simp] theorem circleAttachment_mk {M : Type*} (l : X → M)
    (hl : ∀ x, l (p x) = l x) (u : (suppressionNext p R).traceLoop) :
    circleAttachment p R l hl ⟦u⟧ = l u.val.val :=
  Equiv.TraceCycle.lift_mk _ _ _ _

end ExoticS4.Gl2.Blanchet.RegularContinuation
