module

public import ExoticS4.Lib.Gl2.Blanchet.RegularInterface
public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentTransport
public import ExoticS4.Lib.Gl2.Blanchet.RegularSubdivision

/-!
# Replacing each maximal regular interval by one selectable interval

Suppress the internal marks of each maximal regular interval. Retain a
single interval immediately after its actual preceding interface, and
retain the all-regular circles separately. The resulting interval
selection is separated without an extra separation hypothesis. This is
needed for the complementary marked sewing in BHPW l.616–620, 774.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X : Type} [Finite X] (p : Equiv.Perm X) (R : X → Prop)

/-- Finite retained interfaces in interval contraction (BHPW l.616–620). -/
local instance contractionInterfaceFintype : Fintype {x : X // ¬ R x} := Fintype.ofFinite _

open Classical in
/-- Insert one interval after precisely those retained interfaces
followed by a nonempty regular path (BHPW (2.19), l.616–620). -/
def contractionMarks (x : {x : X // ¬ R x}) : ℕ := if R (p x.val) then 1 else 0

/-- The contracted cut-boundary pieces, with one symbol per maximal
regular interval (BHPW (2.19), l.616–620). -/
abbrev ContractedSegment := RegularSubdivision.Segment (contractionMarks p R)

/-- The actual successor after contraction of internal regular marks
(BHPW (2.19), l.616–620). -/
abbrev contractedNext : Equiv.Perm (ContractedSegment p R) :=
  RegularSubdivision.next (suppressionNext p R).trace (contractionMarks p R)

omit [Finite X] in
/-- The interface before a maximal interval receives exactly one new
interval symbol (BHPW (2.19), l.616–620). -/
@[simp] theorem contractionMarks_before (a : Initial p R) :
    contractionMarks p R (before p R a) = 1 := by
  simp only [contractionMarks, before, Equiv.apply_symm_apply, a.val.property, ite_true]

/-- Include each retained interface at position zero
(BHPW (2.19), l.616–620). -/
def contractedInterface : {x : X // ¬ R x} ↪ ContractedSegment p R :=
  RegularSubdivision.first (contractionMarks p R)

/-- Select exactly one symbol for each actual maximal regular interval,
regardless of its original number of marked pieces (BHPW l.616–620, 774). -/
def contractedSelection : Initial p R ↪ ContractedSegment p R where
  toFun a := ⟨before p R a, Fin.last (contractionMarks p R (before p R a))⟩
  inj' _ _ h := Subtype.ext (Subtype.ext (p.symm.injective
    (congrArg (fun z : ContractedSegment p R => z.1.val) h)))

/-- The selected interval ends immediately before its actual terminal
interface. All internal original marks have been suppressed
(BHPW (2.19), l.616–620). -/
theorem contractedNext_selection (a : Initial p R) :
    contractedNext p R (contractedSelection p R a) =
      contractedInterface p R (after p R (endpoints p R a)) :=
  (RegularSubdivision.next_last (suppressionNext p R).trace (contractionMarks p R)
    (before p R a)).trans
    (congrArg (contractedInterface p R) (bindingNext_before p R a))

omit [Finite X] in
/-- Retained interfaces and contracted regular intervals are disjoint
(BHPW (2.19), l.616–620). -/
theorem contractedInterface_ne_selection (x : {x : X // ¬ R x}) (a : Initial p R) :
    contractedInterface p R x ≠ contractedSelection p R a :=
  fun h => Nat.zero_ne_one ((congrArg (fun z : ContractedSegment p R => z.2.val) h).trans
    (contractionMarks_before p R a))

/-- The actual contracted intervals have disjoint closed endpoints.
No separation condition is supplied (BHPW l.616–620, 774). -/
theorem contractedSelection_separated (a b : Initial p R) :
    contractedNext p R (contractedSelection p R a) ≠ contractedSelection p R b :=
  fun h => contractedInterface_ne_selection p R _ b
    ((contractedNext_selection p R a).symm.trans h)

/-- Contracting internal marks retains every cut-boundary circle.
All-regular circles are the explicit second summand, even when the
original permutation has no retained interface (BHPW l.616–620, 774). -/
def contractionBoundaryEquiv :
    BoundaryCycles p ≃ BoundaryCycles (contractedNext p R) ⊕ Circle p R :=
  (boundaryEquiv p R).trans
    (Equiv.sumCongr (RegularSubdivision.circleEquiv (suppressionNext p R).trace
      (contractionMarks p R)).symm (Equiv.refl _))

/-- A retained interface stays on its original cut-boundary circle
(BHPW (2.19), l.616–620). -/
@[simp] theorem contractionBoundaryEquiv_interface (x : {x : X // ¬ R x}) :
    contractionBoundaryEquiv p R ⟦x.val⟧ = .inl ⟦contractedInterface p R x⟧ := by
  simp only [contractionBoundaryEquiv, Equiv.trans_apply, boundaryEquiv_nonregular,
    Equiv.sumCongr_apply, Sum.map_inl, RegularSubdivision.circleEquiv,
    Equiv.coe_fn_symm_mk, RegularSubdivision.fromOriginal, BoundaryCycles.lift]
  rfl

/-- A closed regular component becomes its actual whole-circle sewing
component, rather than being discarded (BHPW l.430–432, 616–620). -/
@[simp] theorem contractionBoundaryEquiv_loop (u : (suppressionNext p R).traceLoop) :
    contractionBoundaryEquiv p R ⟦u.val.val⟧ = .inr ⟦u⟧ := by
  simp only [contractionBoundaryEquiv, Equiv.trans_apply, boundaryEquiv_loop,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]

/-- Reflection also leaves the contracted selection separated
(BHPW (2.20), l.621–627, 774). -/
theorem contractedSelection_reverse_separated (a b : Initial p R) :
    (contractedNext p R).symm (contractedSelection p R a) ≠ contractedSelection p R b :=
  fun h => contractedSelection_separated p R b a
    ((Equiv.symm_apply_eq (contractedNext p R)).mp h).symm

/-- The contracted interval belongs to the cut circle of its actual
initial original piece (BHPW (2.19), l.616–620). -/
theorem contractionBoundaryEquiv_initial (a : Initial p R) :
    contractionBoundaryEquiv p R ⟦a.val.val⟧ = .inl ⟦contractedSelection p R a⟧ := by
  have hc : (⟦a.val.val⟧ : BoundaryCycles p) = ⟦(before p R a).val⟧ := by
    simpa only [before, Equiv.apply_symm_apply] using
      (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left
        (f := p) (x := p.symm a.val.val)) :
          (⟦p (p.symm a.val.val)⟧ : BoundaryCycles p) = ⟦p.symm a.val.val⟧)
  exact (congrArg (contractionBoundaryEquiv p R) hc).trans
    ((contractionBoundaryEquiv_interface p R (before p R a)).trans
      (congrArg Sum.inl (RegularSubdivision.circle_piece (suppressionNext p R).trace
        (contractionMarks p R) (before p R a)
        (Fin.last (contractionMarks p R (before p R a)))).symm))

end ExoticS4.Gl2.Blanchet.RegularContinuation
