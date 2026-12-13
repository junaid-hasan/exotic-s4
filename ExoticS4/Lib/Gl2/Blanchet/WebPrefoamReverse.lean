module

public import ExoticS4.Lib.Gl2.Blanchet.WebPrefoam
public import ExoticS4.Lib.Gl2.Blanchet.CircleGluing
public import ExoticS4.Lib.Gl2.Blanchet.BlueFacetAttachments

/-!
# Reflection of abstract prefoams

Reflection reverses all facet boundary orientations and binding directions.
It is distinct from stacking along opposite induced boundary orientations
(BHPW (2.19)–(2.20), l.616–627).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

/-- Reversing orientation preserves the distinguished edge (BHPW l.621–627). -/
@[simp] theorem BicoloredWeb.reverse_redEdgeAt (W : BicoloredWeb) (v : W.Vertex) :
    W.reverse.redEdgeAt v = W.redEdgeAt v := by
  rfl

namespace BindingIntervals

/-- Reverse each binding direction (BHPW (2.20), l.621–627). -/
abbrev reverse {W : BicoloredWeb} (I : BindingIntervals W) : BindingIntervals W.reverse where
  Interval := I.Interval
  endpoint := (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot).trans I.endpoint
  orientation i b := by
    change (!(W.ends (I.endpoint (i, !b), 0)).2) = b
    simp only [I.orientation, Bool.not_not]


/-- Reflection exchanges the two endpoints of every segment
(BHPW (2.20), l.621–627). -/
@[simp] theorem reverse_vertex {W : BicoloredWeb} (I : BindingIntervals W)
    (red : Bool) (s : I.Segment red) (b : Bool) :
    I.reverse.vertex red s b = I.vertex red s (!b) := by
  cases s <;> cases red <;> cases b <;> first | rfl | exact W.toClosedWeb.incident_reverse _

/-- Reflection preserves the incident binding (BHPW l.621–627). -/
@[simp] theorem reverse_intervalAt {W : BicoloredWeb} (I : BindingIntervals W)
    (v : W.Vertex) : I.reverse.intervalAt v = I.intervalAt v := rfl

/-- Reflection reverses the binding endpoint direction (BHPW l.621–627). -/
@[simp] theorem reverse_terminalAt {W : BicoloredWeb} (I : BindingIntervals W)
    (v : W.Vertex) : I.reverse.terminalAt v = !I.terminalAt v := rfl

end BindingIntervals

namespace FacetCorners

/-- Reverse cut-boundary traversal (BHPW (2.20), l.621–627). -/
abbrev reverse {W : BicoloredWeb} {I : BindingIntervals W} {red : Bool}
    (C : FacetCorners W I red) : FacetCorners W.reverse I.reverse red where
  next := C.next.symm
  junction a := by
    simpa only [BindingIntervals.reverse_vertex, Bool.not_false, Bool.not_true,
      Equiv.apply_symm_apply] using (C.junction (C.next.symm a)).symm


/-- A circle and its reverse have the same segments
(BHPW (2.20), l.621–627). -/
def reverseCircleEquiv {W : BicoloredWeb} {I : BindingIntervals W} {red : Bool}
    (C : FacetCorners W I red) : C.reverse.Circle ≃ C.Circle where
  toFun := Quotient.map id (fun _ _ h => h.of_inv)
  invFun := Quotient.map id (fun _ _ h => h.inv)
  left_inv := Quotient.ind (fun _ => rfl)
  right_inv := Quotient.ind (fun _ => rfl)

/-- The successor after reflection was the predecessor (BHPW l.621–627). -/
@[simp] theorem reverse_edgeAfter {W : BicoloredWeb} {I : BindingIntervals W} {red : Bool}
    (C : FacetCorners W I red) (s : I.Interval × FacetSide red) :
    C.reverse.edgeAfter s = C.edgeBefore s :=
  Sum.inr_injective ((C.reverse.next_edgeAfter s).symm.trans
    ((Equiv.symm_apply_eq _).mpr (C.next_edgeBefore s).symm))

/-- The predecessor after reflection was the successor (BHPW l.621–627). -/
@[simp] theorem reverse_edgeBefore {W : BicoloredWeb} {I : BindingIntervals W} {red : Bool}
    (C : FacetCorners W I red) (s : I.Interval × FacetSide red) :
    C.reverse.edgeBefore s = C.edgeAfter s :=
  Sum.inr_injective (((Equiv.symm_apply_eq _).mp (C.reverse.next_edgeBefore s)).trans
    (C.next_edgeAfter s))

end FacetCorners

namespace WebPrefoam

/-- The actual reflection, including corners and surface attachments.
Ordered sides, genera and dots are retained (BHPW (2.20), l.621–627). -/
abbrev reverse {W : BicoloredWeb} (F : WebPrefoam W) : WebPrefoam W.reverse where
  intervals := F.intervals.reverse
  BindingCircle := F.BindingCircle
  corners red := (F.corners red).reverse
  surface red :=
    letI := (F.corners red).instFintypeBoundaryOfFinite F.BindingCircle
    letI := (F.corners red).reverse.instFintypeBoundaryOfFinite F.BindingCircle
    (F.surface red).reindexBoundary
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr (Equiv.refl _) (F.corners red).reverseCircleEquiv))
  dots := F.dots

/-- The ordered blue side meets the same underlying edge after reflection
(BHPW Figure 1, l.478–487, (2.20), l.621–627). -/
@[simp] theorem reverse_blueEdgeAt {W : BicoloredWeb} (F : WebPrefoam W)
    (v : W.Vertex) (s : Fin 2) : F.reverse.blueEdgeAt v s = F.blueEdgeAt v s := by
  cases ht : F.intervals.terminalAt v <;> simp [blueEdgeAt, reverse, ht]

end WebPrefoam

end ExoticS4.Gl2.Blanchet
