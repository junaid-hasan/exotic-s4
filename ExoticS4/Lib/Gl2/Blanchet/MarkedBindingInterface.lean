module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedRegularEndpoints

/-!
# Ordered binding sides in marked cut boundaries

Every nonregular retained piece is an original ordered binding side.
The regular pieces adjacent to that side retain the original oriented
web ends (BHPW Figure 1, l.458–487, (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} [Fintype C] (circle : C ↪ W.CircleOf red)
  (n : Regular red circle → ℕ)

/-- Finite ordered sides (BHPW Figure 1, l.478–487). -/
local instance markedBindingSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original segments (BHPW l.458–487). -/
local instance markedBindingSegmentFintype : Fintype (F.intervals.Segment red) := Fintype.ofFinite _
/-- Finite remaining circles (BHPW l.616–620). -/
local instance markedBindingCircleFintype : Fintype (UnselectedCircle red circle) :=
  Fintype.ofFinite _

/-- The unique marked occurrence of an ordered binding side
(BHPW Figure 1, l.478–487). -/
def bindingPiece (s : F.intervals.Interval × FacetSide red) : Segment F red circle n :=
  ⟨.inl (.inl s), 0⟩

/-- The first piece of the regular edge after an ordered binding side
(BHPW Figure 1, l.478–487). -/
def afterBinding (s : F.intervals.Interval × FacetSide red) : RegularPiece F red circle n :=
  ⟨⟨.inl (.inr ((F.corners red).edgeAfter s)), 0⟩, trivial⟩

/-- The last piece of the regular edge before an ordered binding side
(BHPW Figure 1, l.478–487). -/
def beforeBinding (s : F.intervals.Interval × FacetSide red) : RegularPiece F red circle n :=
  ⟨⟨.inl (.inr ((F.corners red).edgeBefore s)),
    Fin.last (n (.inl ((F.corners red).edgeBefore s)))⟩, trivial⟩

omit [Fintype C] in
/-- A binding side is followed by the first piece of its actual adjacent
regular edge (BHPW Figure 1, l.478–487, 616–620). -/
theorem next_bindingPiece (s : F.intervals.Interval × FacetSide red) :
    next F red circle n (bindingPiece F red circle n s) =
      (afterBinding F red circle n s).val := by
  change next F red circle n
    ⟨.inl (.inl s), Fin.last (count F red circle n (.inl (.inl s)))⟩ = _
  rw [RegularSubdivision.next_last]
  simp [afterBinding, baseNext, (F.corners red).next_edgeAfter]

omit [Fintype C] in
/-- The last piece of the preceding edge reaches the actual binding
side (BHPW Figure 1, l.478–487, 616–620). -/
theorem next_beforeBinding (s : F.intervals.Interval × FacetSide red) :
    next F red circle n (beforeBinding F red circle n s).val =
      bindingPiece F red circle n s := by
  simpa only [bindingPiece, beforeBinding, count, baseNext, Equiv.sumCongr_apply,
    Sum.map_inl, (F.corners red).next_edgeBefore, RegularSubdivision.first_apply] using
      RegularSubdivision.next_last (baseNext F red circle) (count F red circle n)
        (.inl (.inr ((F.corners red).edgeBefore s)))

omit [Fintype C] in
/-- The outgoing regular piece meets the terminal binding corner
(BHPW Figure 1, l.478–487). -/
@[simp] theorem endpoint_afterBinding (s : F.intervals.Interval × FacetSide red) :
    endpoint F red circle n (afterBinding F red circle n s) false =
      some (((F.corners red).edgeAfter s).val, false) := by
  simp [endpoint, afterBinding]

omit [Fintype C] in
/-- The incoming regular piece meets the initial binding corner
(BHPW Figure 1, l.478–487). -/
@[simp] theorem endpoint_beforeBinding (s : F.intervals.Interval × FacetSide red) :
    endpoint F red circle n (beforeBinding F red circle n s) true =
      some (((F.corners red).edgeBefore s).val, true) := by
  simp [endpoint, beforeBinding]

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance markedBindingSewingSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite first-side pieces (BHPW l.616–620). -/
local instance markedBindingLeftFintype : Fintype (Segment F red D.circleLeft D.marksLeft) :=
  Fintype.ofFinite _
/-- Finite second-side pieces (BHPW l.616–620). -/
local instance markedBindingRightFintype : Fintype (Segment G red D.circleRight D.marksRight) :=
  Fintype.ofFinite _

/-- Include an actual unselected first-side regular piece in the sewn
boundary (BHPW (2.19), l.616–620). -/
def remainingLeft (x : RegularPiece F red D.circleLeft D.marksLeft)
    (h : x ∉ Set.range D.intervalLeft) : D.RemainingSegment :=
  ⟨.inl x.val, by
    rintro ⟨e | e, he⟩
    · exact h ⟨e, Subtype.ext (Sum.inl.inj he)⟩
    · cases he⟩

/-- Include an actual unselected second-side regular piece (BHPW (2.19)–(2.20), l.616–627). -/
def remainingRight (x : RegularPiece G red D.circleRight D.marksRight)
    (h : x ∉ Set.range D.intervalRight) : D.RemainingSegment :=
  ⟨.inr x.val, by
    rintro ⟨e | e, he⟩
    · cases he
    · exact h ⟨e, Subtype.ext (Sum.inr.inj he)⟩⟩

/-- Original ordered sides from either input (BHPW Figure 1, l.478–487). -/
abbrev OriginalSide (_D : MarkedSewing F G red) := (F.intervals.Interval × FacetSide red) ⊕
  (G.intervals.Interval × FacetSide red)

/-- Every original ordered binding side survives regular sewing
(BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
def originalBindingPiece (s : D.OriginalSide) : D.BindingPiece :=
  match s with
  | .inl s => ⟨⟨.inl (bindingPiece F red D.circleLeft D.marksLeft s), by
      rintro ⟨e | e, he⟩
      · have h := (D.intervalLeft e).property
        change WebPrefoam.MarkedBoundary.IsRegular F red D.circleLeft D.marksLeft (D.leftPiece
          e) at h
        rw [Sum.inl.inj he] at h
        exact h
      · cases he⟩, by simp [IsRegular, bindingPiece, WebPrefoam.MarkedBoundary.IsRegular]⟩
  | .inr s => ⟨⟨.inr (bindingPiece G red D.circleRight D.marksRight s), by
      rintro ⟨e | e, he⟩
      · cases he
      · have h := (D.intervalRight e).property
        change WebPrefoam.MarkedBoundary.IsRegular G red D.circleRight D.marksRight
          (D.rightPiece e) at h
        rw [Sum.inr.inj he] at h
        exact h⟩,
      by simp [IsRegular, bindingPiece, WebPrefoam.MarkedBoundary.IsRegular]⟩

/-- The nonregular retained pieces are exhaustively the original ordered
binding sides (BHPW Figure 1, l.478–487, 616–620). -/
def originalBindingEquiv : D.OriginalSide ≃ D.BindingPiece :=
  Equiv.ofBijective D.originalBindingPiece (by
    constructor
    · intro s t h
      have hh := congrArg (fun x : D.BindingPiece => x.val.val) h
      cases s <;> cases t
      · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj (congrArg Sigma.fst (Sum.inl.inj hh))))
      · cases hh
      · cases hh
      · exact congrArg Sum.inr (Sum.inl.inj (Sum.inl.inj (congrArg Sigma.fst (Sum.inr.inj hh))))
    · rintro ⟨⟨x | x, hx⟩, hn⟩
      · rcases x with ⟨((s | e) | c), i⟩
        · have hi : i = 0 := Fin.ext (by
            have := i.isLt
            change i.val < 1 at this
            change i.val = 0
            omega)
          subst i
          exact ⟨.inl s, rfl⟩
        · exact (hn trivial).elim
        · exact (hn trivial).elim
      · rcases x with ⟨((s | e) | c), i⟩
        · have hi : i = 0 := Fin.ext (by
            have := i.isLt
            change i.val < 1 at this
            change i.val = 0
            omega)
          subst i
          exact ⟨.inr s, rfl⟩
        · exact (hn trivial).elim
        · exact (hn trivial).elim)

/-- An unselected piece is unchanged by the exchange of sewing symbols
(BHPW (2.19), l.616–620). -/
theorem exchange_remaining (x : D.RemainingSegment) :
    PartialSewing.exchange D.leftPiece D.rightPiece x.val = x.val := by
  classical
  unfold PartialSewing.exchange
  exact @Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    (D.Interval ⊕ D.Interval) D.AllSegment inferInstance
    (@instDecidableEqSum _ _ (Classical.decEq _) (Classical.decEq _))
    (Equiv.sumComm _ _) D.selection x.val x.property

/-- If an actual sewn step already reaches an unselected piece,
suppression retains that step (BHPW (2.19), l.616–620). -/
theorem remainingNext_of_sewnNext {x y : D.RemainingSegment}
    (h : D.sewnNext x.val = y.val) : D.remainingNext x = y := by
  apply D.suppressionNext.trace_apply_of_apply_inl_eq_inl
  apply D.partition.injective
  simpa only [D.partition_next, partition_inl] using h

/-- The sewn successor of an unselected piece is its original successor,
with both original boundary orientations retained (BHPW (2.19)–(2.20), l.616–627). -/
theorem sewnNext_remaining (x : D.RemainingSegment) :
    D.sewnNext x.val = (Equiv.sumCongr (next F red D.circleLeft D.marksLeft)
      (next G red D.circleRight D.marksRight)) x.val := by
  change (Equiv.sumCongr _ _) (PartialSewing.exchange _ _ x.val) = _
  rw [D.exchange_remaining x]

end ExoticS4.Gl2.Blanchet.MarkedSewing

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- A piece at an original first-side web end is selected exactly when
that vertex is common (BHPW Figure 1, l.458–487, 616–620). -/
theorem selectedLeft_iff {x : RegularPiece F red (D.sewing red).circleLeft
    (D.sewing red).marksLeft} {b : Bool} {e : W.Edge × Bool}
    (hx : endpoint F red (D.sewing red).circleLeft (D.sewing red).marksLeft x b = some e) :
    x ∈ Set.range (D.sewing red).intervalLeft ↔
      W.toClosedWeb.incident e ∈ Set.range D.vertexLeft := by
  classical
  constructor
  · rintro ⟨a, rfl⟩
    have hp : (⟨red, (a, b)⟩ : D.End) ∈ Set.range D.ends :=
      (D.endpointLeft_ne_none_iff _).mp (by rw [endpointLeft, MarkedSewing.endpointLeft, hx]; simp)
    obtain ⟨⟨v, k⟩, hk⟩ := hp
    have he : W.ends (D.vertexLeft v, k) = e := Option.some.inj
      ((D.ends_left v k).symm.trans (by
        change D.endpointLeft (D.ends (v, k)) = some e
        rw [hk]
        exact hx))
    exact ⟨v, by rw [← he, W.toClosedWeb.incident_ends]⟩
  · intro hv
    by_contra hn
    exact D.endpointLeft_external red x hn b e hx hv

/-- The selected-piece criterion retains the same incidence before
sewing the oppositely oriented second endpoint (BHPW Figure 1, l.458–487, 616–627). -/
theorem selectedRight_iff {x : RegularPiece G red (D.sewing red).circleRight
    (D.sewing red).marksRight} {b : Bool} {e : V.Edge × Bool}
    (hx : endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight x b = some e) :
    x ∈ Set.range (D.sewing red).intervalRight ↔
      V.toClosedWeb.incident e ∈ Set.range D.vertexRight := by
  classical
  constructor
  · rintro ⟨a, rfl⟩
    have hp : (⟨red, (a, !b)⟩ : D.End) ∈ Set.range D.ends :=
      (D.endpointRight_ne_none_iff _).mp (by
        simp only [endpointRight, MarkedSewing.endpointRight, Bool.not_not, hx]
        simp)
    obtain ⟨⟨v, k⟩, hk⟩ := hp
    have he : V.ends (D.vertexRight v, k) = e := Option.some.inj
      ((D.ends_right v k).symm.trans (by
        change D.endpointRight (D.ends (v, k)) = some e
        rw [hk]
        simpa only [endpointRight, MarkedSewing.endpointRight, Bool.not_not] using hx))
    exact ⟨v, by rw [← he, V.toClosedWeb.incident_ends]⟩
  · intro hv
    by_contra hn
    exact D.endpointRight_external red x hn b e hx hv

/-- A selected flag is an original web end on both inputs or on neither;
regular boundary points are shared (BHPW (2.19), l.616–620). -/
theorem endpoint_none_iff (a : (D.sewing red).Interval) (b : Bool) :
    (D.sewing red).endpointLeft a b = none ↔ (D.sewing red).endpointRight a b = none := by
  have h := (D.endpointLeft_ne_none_iff ⟨red, a, b⟩).trans
    (D.endpointRight_ne_none_iff ⟨red, a, b⟩).symm
  simpa only [endpointLeft, endpointRight, not_iff_not] using h

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
