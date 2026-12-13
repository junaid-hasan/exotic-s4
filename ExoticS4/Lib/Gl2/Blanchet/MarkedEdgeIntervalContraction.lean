module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedRegularPathPositions
public import ExoticS4.Lib.Gl2.Blanchet.MarkedIntervalRefinement

/-!
# Coarsening maximal complementary intervals on original edges

Construct the ordered closed endpoints of each maximal regular interval
lying on an original edge, and suppress the internal marks. Endpoint
disjointness follows from maximality of the actual regular paths
(BHPW (2.19), l.616–620, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)
  (e : {e : W.Edge // W.redEdge e = red})

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance edgeContractionSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.616–620). -/
local instance edgeContractionCornerFintype : Fintype (F.intervals.Segment red) :=
  Fintype.ofFinite _
/-- Finite remaining original circles (BHPW l.430–432, 616–620). -/
local instance edgeContractionCircleFintype : Fintype (UnselectedCircle red circle) :=
  Fintype.ofFinite _

/-- Maximal regular intervals beginning on the specified original
edge, with the actual initial-piece occurrence (BHPW l.616–620, 774). -/
abbrev EdgeInterval :=
  {a : Initial (next F red circle n) R //
    ∃ i : Fin (n (.inl e) + 1),
      a.val.val = ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val}

/-- Actual original initial position of a maximal regular interval
(BHPW l.616–620, 774). -/
def edgeIntervalStart (a : EdgeInterval F red circle n R e) : Fin (n (.inl e) + 1) :=
  a.property.choose

/-- The initial position is the actual first piece of the interval
(BHPW l.616–620, 774). -/
theorem edgeIntervalStart_spec (a : EdgeInterval F red circle n R e) :
    a.val.val.val = ((regularPieceEquiv F red circle n).symm
      ⟨.inl e, edgeIntervalStart F red circle n R e a⟩).val := a.property.choose_spec

/-- Actual original terminal position, constructed by continuing the
maximal regular path (BHPW l.616–620, 774). -/
def edgeIntervalEnd (a : EdgeInterval F red circle n R e) : Fin (n (.inl e) + 1) :=
  (path_edge_position F red circle n R hR (endpoints_path (next F red circle n) R a.val)
    e (edgeIntervalStart F red circle n R e a) (edgeIntervalStart_spec F red circle n R e a)).choose

/-- The terminal position retains its actual piece and follows its
original initial position (BHPW l.616–620, 774). -/
theorem edgeIntervalEnd_spec (a : EdgeInterval F red circle n R e) :
    (endpoints (next F red circle n) R a.val).val.val =
        ((regularPieceEquiv F red circle n).symm
          ⟨.inl e, edgeIntervalEnd F red circle n R hR e a⟩).val ∧
      (edgeIntervalStart F red circle n R e a).val ≤
        (edgeIntervalEnd F red circle n R hR e a).val :=
  (path_edge_position F red circle n R hR (endpoints_path (next F red circle n) R a.val)
    e (edgeIntervalStart F red circle n R e a)
      (edgeIntervalStart_spec F red circle n R e a)).choose_spec

/-- The initial original position determines the entire maximal
regular interval (BHPW l.616–620, 774). -/
theorem edgeIntervalStart_injective : Function.Injective (edgeIntervalStart F red circle n R e) :=
  fun a b hab => Subtype.ext (Subtype.ext (Subtype.ext
    ((edgeIntervalStart_spec F red circle n R e a).trans
      ((congrArg (fun i => ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val) hab).trans
        (edgeIntervalStart_spec F red circle n R e b).symm))))

/-- Actual closed endpoint coordinates: the terminal boundary point
is immediately after the terminal original piece (BHPW l.616–620, 774). -/
def edgeIntervalEndpoints : EdgeInterval F red circle n R e ↪ ℕ × ℕ where
  toFun a := ((edgeIntervalStart F red circle n R e a).val,
    (edgeIntervalEnd F red circle n R hR e a).val + 1)
  inj' _ _ hab := edgeIntervalStart_injective F red circle n R e
    (Fin.ext (congrArg Prod.fst hab))

/-- Every actual maximal interval gives a nondegenerate closed
interval of endpoint positions (BHPW l.616–620, 774). -/
theorem edgeIntervalEndpoints_lt (a : EdgeInterval F red circle n R e) :
    (edgeIntervalEndpoints F red circle n R hR e a).1 <
      (edgeIntervalEndpoints F red circle n R hR e a).2 :=
  Nat.lt_succ_of_le (edgeIntervalEnd_spec F red circle n R hR e a).2

/-- Distinct maximal regular intervals have strictly separated
closed endpoints on an original edge (BHPW l.616–620, 774). -/
theorem edgeInterval_terminal_lt_initial (a b : EdgeInterval F red circle n R e) (hab : a ≠ b)
    (hle : (edgeIntervalStart F red circle n R e a).val ≤
      (edgeIntervalStart F red circle n R e b).val) :
    (edgeIntervalEnd F red circle n R hR e a).val + 1 <
      (edgeIntervalStart F red circle n R e b).val := by
  by_contra hn
  have hne : (edgeIntervalStart F red circle n R e a).val ≠
      (edgeIntervalStart F red circle n R e b).val :=
    fun he => hab (edgeIntervalStart_injective F red circle n R e (Fin.ext he))
  have hlt : (edgeIntervalStart F red circle n R e a).val <
      (edgeIntervalStart F red circle n R e b).val := lt_of_le_of_ne hle hne
  let k : Fin (n (.inl e) + 1) :=
    ⟨(edgeIntervalStart F red circle n R e b).val - 1,
      lt_of_le_of_lt (Nat.sub_le _ _) (edgeIntervalStart F red circle n R e b).isLt⟩
  have hk : R ((regularPieceEquiv F red circle n).symm ⟨.inl e, k⟩).val :=
    path_edge_support F red circle n R hR (endpoints_path (next F red circle n) R a.val)
      e (edgeIntervalStart F red circle n R e a) (edgeIntervalEnd F red circle n R hR e a)
      (edgeIntervalStart_spec F red circle n R e a) (edgeIntervalEnd_spec F red circle n R hR e a).1
      k (by dsimp [k]; omega) (by dsimp [k]; omega)
  have hp : (next F red circle n).symm b.val.val.val =
      ((regularPieceEquiv F red circle n).symm ⟨.inl e, k⟩).val :=
    (congrArg (next F red circle n).symm (edgeIntervalStart_spec F red circle n R e b)).trans
      (RegularSubdivision.prev_of_pos (baseNext F red circle) (count F red circle n)
        (.inl (.inr e)) (edgeIntervalStart F red circle n R e b)
        (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
  exact b.val.property (hp.symm ▸ hk)

/-- All actual closed endpoint intervals on one original edge are
pairwise disjoint; no separation hypothesis is supplied
(BHPW l.616–620, 774). -/
theorem edgeIntervalEndpoints_disjoint (a b : EdgeInterval F red circle n R e) (hab : a ≠ b) :
    (edgeIntervalEndpoints F red circle n R hR e a).2 <
        (edgeIntervalEndpoints F red circle n R hR e b).1 ∨
      (edgeIntervalEndpoints F red circle n R hR e b).2 <
        (edgeIntervalEndpoints F red circle n R hR e a).1 :=
  (le_total (edgeIntervalStart F red circle n R e a).val
    (edgeIntervalStart F red circle n R e b).val).elim
      (fun hle => .inl (edgeInterval_terminal_lt_initial F red circle n R hR e a b hab hle))
      (fun hle => .inr (edgeInterval_terminal_lt_initial F red circle n R hR e b a hab.symm hle))

/-- Every actual endpoint belongs to the original ordered endpoint
set (BHPW (2.19), l.616–620). -/
theorem edgeIntervalEndpoints_mem (a : EdgeInterval F red circle n R e) :
    (edgeIntervalEndpoints F red circle n R hR e a).1 ∈ Finset.range (n (.inl e) + 2) ∧
      (edgeIntervalEndpoints F red circle n R hR e a).2 ∈ Finset.range (n (.inl e) + 2) :=
  ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (edgeIntervalStart F red circle n R e a).isLt),
    Finset.mem_range.mpr (Nat.succ_lt_succ (edgeIntervalEnd F red circle n R hR e a).isLt)⟩

/-- Suppress exactly the marks inside the actual maximal regular
intervals of this original edge (BHPW (2.19), l.616–620, 774). -/
def edgeContractedEndpoints : Finset ℕ :=
  IntervalCommonRefinement.suppress (Finset.range (n (.inl e) + 2))
    (edgeIntervalEndpoints F red circle n R hR e)

/-- The initial original edge endpoint is retained during contraction
(BHPW (2.19), l.616–620). -/
theorem zero_mem_edgeContractedEndpoints : 0 ∈ edgeContractedEndpoints F red circle n R hR e :=
  (IntervalCommonRefinement.mem_suppress _ _ _).mpr
    ⟨Finset.mem_range.mpr (by omega), fun _ h => Nat.not_lt_zero _ h.1⟩

/-- The terminal original edge endpoint is retained during contraction
(BHPW (2.19), l.616–620). -/
theorem last_mem_edgeContractedEndpoints :
    n (.inl e) + 1 ∈ edgeContractedEndpoints F red circle n R hR e := by
  refine (IntervalCommonRefinement.mem_suppress _ _ _).mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
  exact fun a ha => (not_lt_of_ge
    (Nat.succ_le_of_lt (edgeIntervalEnd F red circle n R hR e a).isLt)) ha.2

/-- The two original edge endpoints give at least two retained marks
(BHPW (2.19), l.616–620). -/
theorem edgeContractedEndpoints_card : 2 ≤ (edgeContractedEndpoints F red circle n R hR e).card :=
  (Finset.one_lt_card.mpr ⟨0, zero_mem_edgeContractedEndpoints F red circle n R hR e,
    n (.inl e) + 1, last_mem_edgeContractedEndpoints F red circle n R hR e,
    Nat.zero_ne_add_one _⟩)

/-- Number of actual marks after suppressing the internal positions
of maximal complementary intervals on this edge (BHPW l.616–620, 774). -/
def edgeContractedMarks : ℕ := (edgeContractedEndpoints F red circle n R hR e).card - 2

/-- The contracted endpoint count is exactly the count needed by an
actual marked edge (BHPW (2.19), l.616–620). -/
theorem edgeContractedMarks_card :
    (edgeContractedEndpoints F red circle n R hR e).card =
      edgeContractedMarks F red circle n R hR e + 2 :=
  (Nat.sub_add_cancel (edgeContractedEndpoints_card F red circle n R hR e)).symm

/-- Each actual maximal complementary interval is one whole piece
of the constructed endpoint subdivision (BHPW l.616–620, 774). -/
def edgeContractedSelection : EdgeInterval F red circle n R e ↪
    IntervalCommonRefinement.Piece (edgeContractedEndpoints F red circle n R hR e) :=
  IntervalCommonRefinement.suppressedSelection (Finset.range (n (.inl e) + 2))
    (edgeIntervalEndpoints F red circle n R hR e)
    (edgeIntervalEndpoints_mem F red circle n R hR e)
    (edgeIntervalEndpoints_lt F red circle n R hR e)
    (edgeIntervalEndpoints_disjoint F red circle n R hR e)

/-- Actual marking counts on every original edge after contraction;
the marking on circles is retained for a separate choice of circle cuts
(BHPW l.616–620, 774). -/
def edgeContractionMarks : Regular red circle → ℕ
  | .inl e => edgeContractedMarks F red circle n R hR e
  | .inr c => n (.inr c)

variable {S : Type} (K : WebPrefoam W) (selected : S ↪ W.CircleOf red)
  (m : Regular red selected → ℕ)
  (hm : m (.inl e) = edgeContractedMarks F red circle n R hR e)

/-- Realize the coarsened original intervals in any actual marking
with the constructed count on this edge. Whole-circle selections and
binding matchings may differ (BHPW l.616–620, 774). -/
def edgeMarkedSelectionOn : EdgeInterval F red circle n R e ↪ RegularPiece K red selected m :=
  (edgeContractedSelection F red circle n R hR e).trans
    (IntervalCommonRefinement.pieceEmbedding K red selected m (.inl e)
      (edgeContractedEndpoints F red circle n R hR e)
      ((edgeContractedMarks_card F red circle n R hR e).trans (congrArg (· + 2) hm.symm)))

/-- The actual coarsened intervals are separated for the target
marking's actual successor; endpoint disjointness was proved from the
original maximal regular paths (BHPW l.616–620, 774). -/
theorem edgeMarkedSelectionOn_separated (a b : EdgeInterval F red circle n R e) :
    next K red selected m (edgeMarkedSelectionOn F red circle n R hR e K selected m hm a).val ≠
      (edgeMarkedSelectionOn F red circle n R hR e K selected m hm b).val :=
  IntervalCommonRefinement.pieceEmbedding_separated K red selected m (.inl e)
    (edgeContractedEndpoints F red circle n R hR e)
    ((edgeContractedMarks_card F red circle n R hR e).trans (congrArg (· + 2) hm.symm))
    (edgeContractedSelection F red circle n R hR e)
    (IntervalCommonRefinement.intervals_endpoints_ne (edgeIntervalEndpoints F red circle n R hR e)
      (edgeIntervalEndpoints_lt F red circle n R hR e)
      (edgeIntervalEndpoints_disjoint F red circle n R hR e))
    (fun _ hc => False.elim (Sum.inl_ne_inr hc)) a b

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
