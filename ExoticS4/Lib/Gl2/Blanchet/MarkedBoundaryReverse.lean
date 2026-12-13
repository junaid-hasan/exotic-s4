module

public import ExoticS4.Lib.Gl2.Blanchet.RegularSubdivisionReverse
public import ExoticS4.Lib.Gl2.Blanchet.WebPrefoamReverse

/-!
# Actual marked boundaries under reflection

Reverse every finite oriented position, retaining all original selected
whole circles, binding sides and facet attachments. The endpoint formula
identifies both original trivalent ends and regular marked points in the
actual reflected prefoam (BHPW (2.20), l.621–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} [Fintype C] (circle : C ↪ W.CircleOf red)
  (n : Regular red circle → ℕ)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance reverseSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.616–627). -/
local instance reverseCornerFintype : Fintype (F.intervals.Segment red) := Fintype.ofFinite _
/-- Finite remaining regular circles (BHPW l.430–432, 616–627). -/
local instance reverseRemainingCircleFintype : Fintype (UnselectedCircle red circle) :=
  Fintype.ofFinite _

omit [Fintype C] in
/-- Reflection reverses the original cut-boundary permutation, including
every unselected vertex-free regular circle (BHPW l.621–627). -/
theorem baseNext_reverse : baseNext F.reverse red circle = (baseNext F red circle).symm := rfl

omit [Fintype C] in
/-- Reflection preserves every subdivision count, including the zero
count on binding sides (BHPW l.478–487, 621–627). -/
@[simp] theorem count_reverse : count F.reverse red circle n = count F red circle n := by
  funext a
  rcases a with ((s | e) | c) <;> rfl

/-- Reflect each actual marked piece, preserving its original segment
and reversing its finite position (BHPW l.621–627). -/
def reverseSegment : Segment F red circle n ≃ Segment F.reverse red circle n := by
  exact (RegularSubdivision.reverse (count F red circle n)).trans
    (RegularSubdivision.countEquiv _ (count_reverse F red circle n).symm)

omit [Fintype C] in
/-- Reflection exchanges the actual marked successors and predecessors
(BHPW (2.20), l.621–627). -/
theorem reverseSegment_next (x : Segment F red circle n) :
    reverseSegment F red circle n (next F red circle n x) =
      (next F.reverse red circle n).symm (reverseSegment F red circle n x) :=
  (congrArg (RegularSubdivision.countEquiv _ (count_reverse F red circle n).symm)
    (RegularSubdivision.reverse_next (baseNext F red circle) (count F red circle n) x)).trans
      (RegularSubdivision.countEquiv_prev (baseNext F red circle).symm
        (count F red circle n) (count_reverse F red circle n).symm
        (RegularSubdivision.reverse (count F red circle n) x))

omit [Fintype C] in
/-- The marked predecessor becomes the successor on the actual
reflected prefoam (BHPW (2.20), l.621–627). -/
theorem reverseSegment_prev (x : Segment F red circle n) :
    reverseSegment F red circle n ((next F red circle n).symm x) =
      next F.reverse red circle n (reverseSegment F red circle n x) :=
  ((Equiv.eq_symm_apply (next F.reverse red circle n)).mp
    ((congrArg (reverseSegment F red circle n)
      ((next F red circle n).apply_symm_apply x)).symm.trans
        (reverseSegment_next F red circle n ((next F red circle n).symm x)))).symm

omit [Fintype C] in
/-- Binding sides remain binding sides, and regular pieces remain
regular, in the actual reflected marking (BHPW l.478–487, 621–627). -/
theorem reverseSegment_regular (x : Segment F red circle n) :
    IsRegular F.reverse red circle n (reverseSegment F red circle n x) ↔
      IsRegular F red circle n x := by
  rcases x with ⟨((s | e) | c), i⟩ <;> rfl

/-- The reflected regular piece has its actual reflected finite
position, with no binding side admitted (BHPW l.621–627, 774). -/
def reversePiece : RegularPiece F red circle n ≃ RegularPiece F.reverse red circle n :=
  (reverseSegment F red circle n).subtypeEquiv
    (fun x => (reverseSegment_regular F red circle n x).symm)

omit [Fintype C] in
/-- Reflection preserves and reflects adjacency with the direction
reversed, including regular-circle wraparound (BHPW l.621–627). -/
theorem reversePiece_adjacency (x y : RegularPiece F red circle n) :
    (next F red circle n).symm x.val = y.val ↔
      next F.reverse red circle n (reversePiece F red circle n x).val =
        (reversePiece F red circle n y).val := by
  exact (reverseSegment F red circle n).injective.eq_iff.symm.trans
    (congrArg (· = reverseSegment F red circle n y.val)
      (reverseSegment_prev F red circle n x.val)).to_iff

omit [Fintype C] in
/-- Both marked endpoints are reflected. In particular a regular port
remains regular, whereas an original trivalent end retains its edge
and reverses its orientation (BHPW l.478–487, 621–627, 774). -/
theorem reversePiece_endpoint (x : RegularPiece F red circle n) (b : Bool) :
    endpoint F.reverse red circle n (reversePiece F red circle n x) b =
      (endpoint F red circle n x (!b)).map (fun e => (e.1, !e.2)) := by
  rcases x with ⟨⟨((s | e) | c), i⟩, hx⟩
  · exact False.elim hx
  · change (if i.rev.val = (if b then n (.inl e) else 0) then some (e.val, b) else none) =
      (if i.val = (if !b then n (.inl e) else 0) then some (e.val, !b) else none).map
        (fun e => (e.1, !e.2))
    have hr : i.rev.val = n (.inl e) - i.val := Nat.succ_sub_succ_eq_sub _ _
    have hi : i.val < n (.inl e) + 1 := i.isLt
    cases b <;> simp only [hr, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Option.map_ite]
    all_goals congr 1
    all_goals exact propext (by omega)
  · rfl

/-- Every reflected marked piece retains its original cut-facet
attachment, including binding sides and regular circle pieces
(BHPW Figure 1, l.478–487, (2.20), l.621–627). -/
theorem reverseSegment_facet (x : Segment F red circle n) :
    (surface F.reverse red circle n).boundary
        (.inr (.inr ⟦reverseSegment F red circle n x⟧)) =
      (surface F red circle n).boundary (.inr (.inr ⟦x⟧)) := by
  rcases x with ⟨((s | e) | c), i⟩
  · exact (surface_boundary_segment F.reverse red circle n (.inl s) i.rev).trans
      (surface_boundary_segment F red circle n (.inl s) i).symm
  · exact (surface_boundary_segment F.reverse red circle n (.inr e) i.rev).trans
      (surface_boundary_segment F red circle n (.inr e) i).symm
  · exact (surface_boundary_circle_piece F.reverse red circle n c i.rev).trans
      (surface_boundary_circle_piece F red circle n c i).symm

/-- Reflection retains the marked whole-circle sewing components
and their actual original facet attachments (BHPW l.430–432, 621–627). -/
theorem reverseSurface_common_circle (c : C) :
    (surface F.reverse red circle n).boundary (.inr (.inl c)) =
      (F.surface red).boundary (.inr (.inl (circle c))) := rfl

/-- Ordered circular-binding sides retain their order under actual
marked reflection (BHPW Figure 1, l.478–487, (2.20), l.621–627). -/
theorem reverseSurface_binding (b : F.BindingCircle) (s : FacetSide red) :
    (surface F.reverse red circle n).boundary (.inl (b, s)) =
      (F.surface red).boundary (.inl (b, s)) := rfl

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
