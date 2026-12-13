module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedBoundaryCoarsening

/-!
# Original components of actual complementary intervals

Every maximal interval belongs to a unique original edge or original
vertex-free circle. Actual regular adjacency preserves that component;
this supplies separation between different component families after
coarsening (BHPW l.430–432, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)

/-- Original regular components, forgetting only the selection subtype
of a circle (BHPW l.430–432, 616–627). -/
def originalRegular : Regular red circle ↪ {e : W.Edge // W.redEdge e = red} ⊕ W.CircleOf red :=
  Function.Embedding.sumMap (Function.Embedding.refl _) (Function.Embedding.subtype _)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance intervalComponentSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.616–627). -/
local instance intervalComponentCornerFintype : Fintype (F.intervals.Segment red) :=
  Fintype.ofFinite _
/-- Finite remaining original circles (BHPW l.430–432, 616–627). -/
local instance intervalComponentCircleFintype : Fintype (UnselectedCircle red circle) :=
  Fintype.ofFinite _

/-- Actual regular successors remain on the same original edge or
circle, including circle wraparound (BHPW l.616–627, 774). -/
theorem regular_successor_component (x y : RegularPiece F red circle n)
    (h : next F red circle n x.val = y.val) :
    (regularPieceEquiv F red circle n x).1 = (regularPieceEquiv F red circle n y).1 := by
  rcases (regularPieceEquiv F red circle n).symm.surjective x with ⟨⟨r, i⟩, rfl⟩
  cases r with
  | inl e =>
    obtain ⟨j, rfl, _⟩ := edge_regular_successor F red circle n e i y h
    simp only [Equiv.apply_symm_apply]
  | inr c =>
    have hy : y = (regularPieceEquiv F red circle n).symm
        ⟨.inr c, finRotate (n (.inr c) + 1) i⟩ :=
      Subtype.ext (h.symm.trans (next_circle_position F red circle n c i))
    simp only [hy, Equiv.apply_symm_apply]

variable (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)

/-- The unique original regular component containing the first piece
of an actual maximal complementary interval (BHPW l.616–627, 774). -/
def intervalComponent (a : Initial (next F red circle n) R) : Regular red circle :=
  (regularPieceEquiv F red circle n ⟨a.val.val, hR a.val.val a.val.property⟩).1

/-- The component index retains an actual original-piece occurrence
(BHPW l.616–627, 774). -/
theorem intervalComponent_eq_iff (a : Initial (next F red circle n) R) (r : Regular red circle) :
    intervalComponent F red circle n R hR a = r ↔
      ∃ i : Fin (n r + 1),
        a.val.val = ((regularPieceEquiv F red circle n).symm ⟨r, i⟩).val := by
  constructor
  · rintro rfl
    exact ⟨_, congrArg Subtype.val ((regularPieceEquiv F red circle n).symm_apply_apply
      ⟨a.val.val, hR a.val.val a.val.property⟩).symm⟩
  · rintro ⟨i, hi⟩
    exact congrArg Sigma.fst ((congrArg (regularPieceEquiv F red circle n) (Subtype.ext hi)).trans
      ((regularPieceEquiv F red circle n).apply_symm_apply ⟨r, i⟩))

/-- The complete family of actual maximal intervals on each original
regular component (BHPW l.616–627, 774). -/
abbrev ComponentInterval (r : Regular red circle) :=
  {a : Initial (next F red circle n) R // intervalComponent F red circle n R hR a = r}

/-- The original component families partition all actual maximal
intervals, with no omitted interval (BHPW l.616–627, 774). -/
def intervalComponentEquiv :
    ((r : Regular red circle) × ComponentInterval F red circle n R hR r) ≃
      Initial (next F red circle n) R :=
  Equiv.sigmaFiberEquiv (intervalComponent F red circle n R hR)

/-- Original-edge components retain the already constructed actual
edge interval family (BHPW l.616–627, 774). -/
def componentEdgeIntervalEquiv (e : {e : W.Edge // W.redEdge e = red}) :
    ComponentInterval F red circle n R hR (.inl e) ≃ EdgeInterval F red circle n R e :=
  Equiv.subtypeEquivRight (fun a => intervalComponent_eq_iff F red circle n R hR a (.inl e))

/-- Original-circle components retain the complete actual circle
interval family (BHPW l.430–432, 616–627, 774). -/
def componentCircleIntervalEquiv (c : UnselectedCircle red circle) :
    ComponentInterval F red circle n R hR (.inr c) ≃ CircleInterval F red circle n R c :=
  Equiv.subtypeEquivRight (fun a => intervalComponent_eq_iff F red circle n R hR a (.inr c))

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
