module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionPositions
public import ExoticS4.Lib.Gl2.Blanchet.MarkedBoundaryReverse
public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentReverse

/-!
# Whole regular components in an actual marked boundary

Any closed component of regular marked pieces lies on a unique original
vertex-free web circle. An original regular edge cannot contain such a
component, since its terminal piece meets a binding side. This supplies
the actual whole-circle selections for complementary sewing
(BHPW l.430–432, 478–487, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X : Type} [Finite X] (p : Equiv.Perm X) (R : X → Prop)

/-- A closed regular component occupies its actual original
cut-boundary circle (BHPW l.430–432, 616–627). -/
def circleBoundary : Circle p R ↪ BoundaryCycles p :=
  Function.Embedding.inr.trans (boundaryEquiv p R).symm.toEmbedding

/-- Each original piece represents the original boundary circle
of its whole regular component (BHPW l.430–432, 616–627). -/
@[simp] theorem circleBoundary_mk (u : (suppressionNext p R).traceLoop) :
    circleBoundary p R ⟦u⟧ = ⟦u.val.val⟧ :=
  (Equiv.symm_apply_eq (boundaryEquiv p R)).mpr (boundaryEquiv_loop p R u).symm

end ExoticS4.Gl2.Blanchet.RegularContinuation

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red)
  (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance regularCirclesSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.616–627). -/
local instance regularCirclesCornerFintype : Fintype (F.intervals.Segment red) :=
  Fintype.ofFinite _
/-- Finite unselected original regular circles (BHPW l.430–432, 616–627). -/
local instance regularCirclesRemainingFintype : Fintype (UnselectedCircle red circle) :=
  Fintype.ofFinite _

include hR in
/-- A whole regular component cannot lie on an original edge: the
same boundary circle contains its following binding side
(BHPW Figure 1, l.478–487, 616–627). -/
theorem loop_ne_edge (u : (suppressionNext (next F red circle n) R).traceLoop)
    (e : {e : W.Edge // W.redEdge e = red})
    (i : Fin (n (.inl e) + 1)) :
    u.val.val ≠ ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val := by
  intro hu
  have hc : (next F red circle n).SameCycle u.val.val
      ((regularPieceEquiv F red circle n).symm ⟨.inl e, Fin.last (n (.inl e))⟩).val :=
    Quotient.exact ((congrArg (fun x : Segment F red circle n =>
      (⟦x⟧ : BoundaryCycles (next F red circle n))) hu).trans
        ((RegularSubdivision.circle_piece (baseNext F red circle) (count F red circle n)
          (.inl (.inr e)) i).trans
            (RegularSubdivision.circle_piece (baseNext F red circle) (count F red circle n)
              (.inl (.inr e)) (Fin.last (n (.inl e)))).symm))
  exact next_edge_last_not_regular F red circle n e
    (hR _ (loop_sameCycle (next F red circle n) R u hc.apply_right))

/-- Forget only the regular marking while retaining the distinction
between original regular circles and original corner circles
(BHPW l.430–432, 478–487, 616–627). -/
def originalCircleIndex : BoundaryCycles (next F red circle n) ≃
    UnselectedCircle red circle ⊕ (F.corners red).Circle :=
  (RegularSubdivision.circleEquiv (baseNext F red circle) (count F red circle n)).trans
    (baseCircleEquiv F red circle)

include hR in
/-- Every whole component of actual regular pieces belongs to an
original vertex-free web circle, never to a corner circle
(BHPW l.430–432, 478–487, 616–627). -/
theorem regularCircle_is_original (c : Circle (next F red circle n) R) :
    ∃ d : UnselectedCircle red circle,
      originalCircleIndex F red circle n (circleBoundary (next F red circle n) R c) = .inl d := by
  induction c using Quotient.inductionOn with
  | h u =>
    have hu := hR u.val.val u.val.property
    rcases hx : u.val.val with ⟨((s | e) | c), i⟩
    · exact False.elim (by simp only [hx, IsRegular] at hu)
    · exact False.elim (loop_ne_edge F red circle n R hR u e i hx)
    · refine ⟨c, ?_⟩
      rw [circleBoundary_mk, hx]
      simp [originalCircleIndex, baseCircleEquiv]

/-- Select every whole regular component as its actual original
vertex-free circle. Distinct components cannot select the same circle
(BHPW l.430–432, 616–627, 774). -/
def regularCircleEmbedding : Circle (next F red circle n) R ↪ UnselectedCircle red circle where
  toFun c := (regularCircle_is_original F red circle n R hR c).choose
  inj' a b hab := (circleBoundary (next F red circle n) R).injective
    ((originalCircleIndex F red circle n).injective
      ((regularCircle_is_original F red circle n R hR a).choose_spec.trans
        ((congrArg Sum.inl hab).trans
          (regularCircle_is_original F red circle n R hR b).choose_spec.symm)))

/-- Whole-circle selection preserves its actual original cut-boundary
circle (BHPW l.430–432, 616–627, 774). -/
theorem regularCircleEmbedding_boundary (c : Circle (next F red circle n) R) :
    originalCircleIndex F red circle n (circleBoundary (next F red circle n) R c) =
      .inl (regularCircleEmbedding F red circle n R hR c) :=
  (regularCircle_is_original F red circle n R hR c).choose_spec

/-- The whole-circle selection contains every marked position of its
original web circle; no extra support is assumed (BHPW l.430–432, 616–627). -/
theorem regularCircleEmbedding_support (c : Circle (next F red circle n) R)
    (i : Fin (n (.inr (regularCircleEmbedding F red circle n R hR c)) + 1)) :
    R ⟨.inr (regularCircleEmbedding F red circle n R hR c), i⟩ := by
  induction c using Quotient.inductionOn with
  | h u =>
    have he : (⟦u.val.val⟧ : BoundaryCycles (next F red circle n)) =
        ⟦Sigma.mk (.inr (regularCircleEmbedding F red circle n R hR ⟦u⟧)) i⟧ :=
      (originalCircleIndex F red circle n).injective
        (((congrArg (originalCircleIndex F red circle n)
          (circleBoundary_mk (next F red circle n) R u)).symm.trans
            (regularCircleEmbedding_boundary F red circle n R hR ⟦u⟧)).trans
              (by simp [originalCircleIndex, baseCircleEquiv]))
    exact loop_sameCycle (next F red circle n) R u (Quotient.exact he)

variable [Fintype C]

/-- The whole-circle embedding keeps the actual original facet
attachment, for any regular support (BHPW l.478–487, 616–627, 728–740). -/
theorem regularCircleEmbedding_facet (c : Circle (next F red circle n) R) :
    (surface F red circle n).boundary
        (.inr (.inr (circleBoundary (next F red circle n) R c))) =
      (F.surface red).boundary
        (.inr (.inl (regularCircleEmbedding F red circle n R hR c).val)) := by
  induction c using Quotient.inductionOn with
  | h u =>
    have hu := hR u.val.val u.val.property
    rcases hx : u.val.val with ⟨((s | e) | c), i⟩
    · exact False.elim (by simp only [hx, IsRegular] at hu)
    · exact False.elim (loop_ne_edge F red circle n R hR u e i hx)
    · have he : regularCircleEmbedding F red circle n R hR ⟦u⟧ = c :=
        Sum.inl.inj ((regularCircleEmbedding_boundary F red circle n R hR ⟦u⟧).symm.trans
          (by simp [circleBoundary_mk, hx, originalCircleIndex, baseCircleEquiv]))
      simpa only [circleBoundary_mk, hx, he] using
        surface_boundary_circle_piece F red circle n c i

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
