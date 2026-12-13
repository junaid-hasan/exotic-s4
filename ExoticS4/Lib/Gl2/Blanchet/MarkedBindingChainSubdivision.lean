module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingChainCircles

/-!
# The original subdivision of every continued ordered binding side

Both the interval and circular binding sides of the actual output retain
all original binding-side occurrences, with their finite oriented positions
and actual facet attachments. This supplies the binding part missing from
the regular-piece comparison `retainedSubdivision`
(BHPW Figure 1, l.478–487, 616–627, 728–740; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- The number of original pieces on an actual open continued ordered
binding side (BHPW Figure 1, l.478–487, 616–627). -/
def bindingIntervalLength (x : D.OpenContinuedBinding × FacetSide red) : ℕ :=
  RegularContinuation.intervalLength (D.sewing red).remainingNext
    (fun z => ¬ (D.sewing red).IsRegular z) (D.bindingIntervalInitial red x)

/-- The number of original pieces on an actual newly closed ordered
binding side (BHPW Figure 1, l.478–487, 728–740). -/
def bindingCircleLength (h : D.Compatible) (x : D.ClosedContinuedBinding × FacetSide red) : ℕ :=
  BoundaryCycles.length (D.bindingSuppressionNext red).traceLoopPerm
    ((D.bindingCircleEquiv red h).symm x)

/-- Every original binding occurrence appears exactly once, at its
oriented position on an open or newly closed continued ordered side.
Neither positions nor their exhaustive comparison are supplied as inputs
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
def bindingSubdivision (h : D.Compatible) :
    (((x : D.OpenContinuedBinding × FacetSide red) × Fin (D.bindingIntervalLength red x)) ⊕
      ((x : D.ClosedContinuedBinding × FacetSide red) × Fin (D.bindingCircleLength red h x))) ≃
        (D.sewing red).BindingPiece :=
  (Equiv.sumCongr
    (Equiv.sigmaCongrLeft (D.bindingIntervalInitial red))
    ((Equiv.sigmaCongrLeft (D.bindingCircleEquiv red h).symm).trans
      (BoundaryCycles.subdivision (D.bindingSuppressionNext red).traceLoopPerm))).trans
    (RegularContinuation.piecePartition (D.sewing red).remainingNext
      (fun z => ¬ (D.sewing red).IsRegular z))

/-- An interval position is the actual iterated original boundary
successor (BHPW Figure 1, l.478–487, 616–627). -/
@[simp] theorem bindingSubdivision_interval (h : D.Compatible)
    (x : D.OpenContinuedBinding × FacetSide red) (i : Fin (D.bindingIntervalLength red x)) :
    D.bindingSubdivision red h (.inl ⟨x, i⟩) =
      RegularContinuation.intervalPiece (D.sewing red).remainingNext
        (fun z => ¬ (D.sewing red).IsRegular z) (D.bindingIntervalInitial red x) i := rfl

/-- A circle position is its actual original closed-chain occurrence
(BHPW Figure 1, l.478–487, 728–740). -/
@[simp] theorem bindingSubdivision_circle (h : D.Compatible)
    (x : D.ClosedContinuedBinding × FacetSide red) (i : Fin (D.bindingCircleLength red h x)) :
    D.bindingSubdivision red h (.inr ⟨x, i⟩) =
      (BoundaryCycles.piece (D.bindingSuppressionNext red).traceLoopPerm
        ((D.bindingCircleEquiv red h).symm x) i).val := rfl

/-- An open continued binding has at least one original occurrence
(BHPW Figure 1, l.478–487). -/
theorem bindingIntervalLength_pos (x : D.OpenContinuedBinding × FacetSide red) :
    0 < D.bindingIntervalLength red x :=
  RegularContinuation.intervalLength_pos _ _ _

/-- A newly closed binding has at least one original occurrence
(BHPW Figure 1, l.478–487, 728–740). -/
theorem bindingCircleLength_pos (h : D.Compatible)
    (x : D.ClosedContinuedBinding × FacetSide red) : 0 < D.bindingCircleLength red h x :=
  BoundaryCycles.length_pos _ _

/-- Each internal binding-interval position follows the actual original
successor, with no regular piece traversed (BHPW l.478–487, 616–627). -/
theorem bindingSubdivision_interval_succ (h : D.Compatible)
    (x : D.OpenContinuedBinding × FacetSide red) (i : ℕ)
    (hi : i + 1 < D.bindingIntervalLength red x) :
    (D.bindingSubdivision red h (.inl ⟨x, ⟨i + 1, hi⟩⟩)).val =
      (D.sewing red).remainingNext
        (D.bindingSubdivision red h (.inl ⟨x, ⟨i, by omega⟩⟩)).val :=
  RegularContinuation.intervalPiece_succ _ _ _ i hi

/-- The initial chain position is its actual incoming interface
(BHPW Figure 1, l.478–487, 616–627). -/
theorem bindingSubdivision_initial (h : D.Compatible)
    (x : D.OpenContinuedBinding × FacetSide red) :
    D.bindingSubdivision red h (.inl ⟨x, ⟨0, D.bindingIntervalLength_pos red x⟩⟩) =
      (D.bindingIntervalInitial red x).val := rfl

/-- The last chain position is its actual outgoing interface
(BHPW Figure 1, l.478–487, 616–627). -/
theorem bindingSubdivision_terminal (h : D.Compatible)
    (x : D.OpenContinuedBinding × FacetSide red) :
    D.bindingSubdivision red h
        (.inl ⟨x, ⟨D.bindingIntervalLength red x - 1,
          Nat.sub_lt (D.bindingIntervalLength_pos red x) Nat.zero_lt_one⟩⟩) =
      (D.bindingIntervalTerminal red x).val :=
  (RegularContinuation.intervalPiece_last _ _ _).trans
    (congrArg Subtype.val (D.bindingInterval_endpoints red h x))

/-- Every enumerated open binding occurrence has its prescribed
continued component and ordered side (BHPW Figure 1, l.478–487). -/
theorem bindingSubdivision_interval_class (h : D.Compatible)
    (x : D.OpenContinuedBinding × FacetSide red) (i : Fin (D.bindingIntervalLength red x)) :
    D.bindingSideClass red (D.bindingSubdivision red h (.inl ⟨x, i⟩)) = (x.1.val, x.2) :=
  (D.bindingSideClass_path red h (RegularContinuation.intervalPiece_path _ _ _ i.val i.isLt)).symm
    |>.trans (D.bindingIntervalInitial_class red x)

/-- Every enumerated closed binding occurrence has its prescribed
continued circle and ordered side (BHPW l.478–487, 728–740). -/
theorem bindingSubdivision_circle_class (h : D.Compatible)
    (x : D.ClosedContinuedBinding × FacetSide red) (i : Fin (D.bindingCircleLength red h x)) :
    D.bindingSideClass red (D.bindingSubdivision red h (.inr ⟨x, i⟩)) = (x.1.val, x.2) := by
  have he := congrArg (D.bindingCircleEquiv red h)
    (BoundaryCycles.piece_class (D.bindingSuppressionNext red).traceLoopPerm
      ((D.bindingCircleEquiv red h).symm x) i)
  simpa only [bindingCircleEquiv_mk, Equiv.apply_symm_apply, bindingLoopSide,
    bindingSubdivision_circle] using
    congrArg (fun z : D.ClosedContinuedBinding × FacetSide red => (z.1.val, z.2)) he

/-- Internal closed-chain positions follow the actual original binding
successor (BHPW Figure 1, l.478–487, 728–740). -/
theorem bindingSubdivision_circle_succ (h : D.Compatible)
    (x : D.ClosedContinuedBinding × FacetSide red) (i : ℕ)
    (hi : i + 1 < D.bindingCircleLength red h x) :
    (D.bindingSubdivision red h (.inr ⟨x, ⟨i + 1, hi⟩⟩)).val =
      (D.sewing red).remainingNext
        (D.bindingSubdivision red h (.inr ⟨x, ⟨i, by omega⟩⟩)).val :=
  (congrArg (fun u : (D.bindingSuppressionNext red).traceLoop => u.val.val)
    (BoundaryCycles.piece_succ _ _ i hi)).trans
      (RegularContinuation.loop_next _ _ _).symm

/-- The final circular position returns to the chosen initial position
along the actual successor; the complete circle is retained
(BHPW Figure 1, l.478–487, 728–740). -/
theorem bindingSubdivision_circle_last (h : D.Compatible)
    (x : D.ClosedContinuedBinding × FacetSide red) :
    (D.sewing red).remainingNext
        (D.bindingSubdivision red h
          (.inr ⟨x, ⟨D.bindingCircleLength red h x - 1,
            Nat.sub_lt (D.bindingCircleLength_pos red h x) Nat.zero_lt_one⟩⟩)).val =
      (D.bindingSubdivision red h
        (.inr ⟨x, ⟨0, D.bindingCircleLength_pos red h x⟩⟩)).val :=
  (RegularContinuation.loop_next _ _ _).trans
    (congrArg (fun u : (D.bindingSuppressionNext red).traceLoop => u.val.val)
      (BoundaryCycles.piece_last _ _))

/-- Passing from an original binding occurrence to its continued ordered
side retains its actual sewn cut facet (BHPW l.478–487, 616–627, 728–740). -/
theorem bindingSideClass_facet (h : D.Compatible) (a : (D.sewing red).BindingPiece) :
    D.continuedAttachment h red (D.bindingSideClass red a).2 (D.bindingSideClass red a).1 =
      (D.sewing red).remainingFacet a.val := by
  obtain ⟨s, rfl⟩ := (D.sewing red).originalBindingEquiv.surjective a
  cases s <;> simp [MarkedSewing.originalBindingEquiv, Equiv.ofBijective,
    originalSideClass, MarkedSewing.remainingFacet_bindingLeft,
    MarkedSewing.remainingFacet_bindingRight]

/-- The entire original subdivision of an open binding side attaches
to the actual facet of that continued side
(BHPW Figure 1, l.478–487, 616–627). -/
theorem bindingSubdivision_interval_facet (h : D.Compatible)
    (x : D.OpenContinuedBinding × FacetSide red) (i : Fin (D.bindingIntervalLength red x)) :
    (D.sewing red).remainingFacet (D.bindingSubdivision red h (.inl ⟨x, i⟩)).val =
      D.continuedAttachment h red x.2 x.1.val := by
  simpa only [bindingSubdivision_interval_class] using
    (D.bindingSideClass_facet red h (D.bindingSubdivision red h (.inl ⟨x, i⟩))).symm

/-- The full original subdivision of a newly closed binding side
attaches to its actual continued facet, including its last-to-first step
(BHPW Figure 1, l.478–487, 728–740). -/
theorem bindingSubdivision_circle_facet (h : D.Compatible)
    (x : D.ClosedContinuedBinding × FacetSide red) (i : Fin (D.bindingCircleLength red h x)) :
    (D.sewing red).remainingFacet (D.bindingSubdivision red h (.inr ⟨x, i⟩)).val =
      D.continuedAttachment h red x.2 x.1.val := by
  simpa only [bindingSubdivision_circle_class] using
    (D.bindingSideClass_facet red h (D.bindingSubdivision red h (.inr ⟨x, i⟩))).symm

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
