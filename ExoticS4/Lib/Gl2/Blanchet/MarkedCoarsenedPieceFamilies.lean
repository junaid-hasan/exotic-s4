module

public import ExoticS4.Lib.Gl2.Blanchet.ContractedBoundaryOccurrences
public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingContractedComparison
public import ExoticS4.Lib.Gl2.Blanchet.MarkedCircleContractedComparison
public import ExoticS4.Lib.Gl2.Blanchet.MarkedCoarsenedSelections

/-!
# Complete component families of coarsened boundary pieces

Retain ordered binding sides, every coarsened original edge and every
original circle outside the whole selected support. These are the
component families used in the global comparison (BHPW l.478–487,
616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)

/-- Original circles with at least one unselected piece
(BHPW l.430–432, 616–627, 774). -/
abbrev PartiallySelectedCircle :=
  {c : UnselectedCircle red circle //
    c ∉ Set.range (regularCircleEmbedding F red circle n R hR)}

/-- All contracted pieces indexed by their original component,
including the untouched ordered binding sides (BHPW l.478–487, 616–627, 774). -/
abbrev CoarsenedPieceFamily :=
  (F.intervals.Interval × FacetSide red) ⊕
    (((e : {e : W.Edge // W.redEdge e = red}) × EdgePieceLabel F red circle n R e) ⊕
      ((c : PartiallySelectedCircle F red circle n R hR) ×
        ContractedSegment (finRotate (n (.inr c.val) + 1))
          (CircleCutSupport F red circle n R hR c.val c.property)))

/-- The actual original contracted occurrence of each component label
(BHPW l.478–487, 616–627, 774). -/
def coarsenedFamilyOriginal : CoarsenedPieceFamily F red circle n R hR →
    ContractedSegment (next F red circle n) R
  | .inl s => contractedBindingPiece F red circle n R hR s
  | .inr (.inl ⟨e, x⟩) => edgeContractedOriginalEmbedding F red circle n R e x
  | .inr (.inr ⟨c, z⟩) =>
      circleContractedOriginalEmbedding F red circle n R hR c.val c.property z

/-- The original component containing a labelled contracted piece
(BHPW l.478–487, 616–627, 774). -/
def coarsenedFamilyBase : CoarsenedPieceFamily F red circle n R hR → BaseSegment F red circle
  | .inl s => .inl (.inl s)
  | .inr (.inl ⟨e, _⟩) => .inl (.inr e)
  | .inr (.inr ⟨c, _⟩) => .inr c.val

/-- Circle contraction preserves its actual original initial position
(BHPW l.430–432, 616–627, 774). -/
theorem circleContractedOriginalEmbedding_start
    (c : PartiallySelectedCircle F red circle n R hR)
    (z : ContractedSegment (finRotate (n (.inr c.val) + 1))
      (CircleCutSupport F red circle n R hR c.val c.property)) :
    contractedStart (next F red circle n) R
        (circleContractedOriginalEmbedding F red circle n R hR c.val c.property z) =
      circleCutSegmentEmbedding F red circle n R hR c.val c.property
        (contractedStart _ _ z) :=
  contractionEmbedding_start _ _ _ _ _ _ _ z

/-- Every component label has its actual original component as the
base of its initial occurrence (BHPW l.478–487, 616–627, 774). -/
theorem coarsenedFamilyOriginal_base (x : CoarsenedPieceFamily F red circle n R hR) :
    (contractedStart (next F red circle n) R
      (coarsenedFamilyOriginal F red circle n R hR x)).1 =
        coarsenedFamilyBase F red circle n R hR x := by
  cases x with
  | inl s => exact congrArg Sigma.fst (contractedStart_interface _ _ _)
  | inr x => cases x with
    | inl x => exact congrArg Sigma.fst ((congrArg (contractedPieceStart _ _)
        ((contractedPieceEquiv _ _).symm_apply_apply
          (edgeOriginalLabelEmbedding F red circle n R x.1 x.2))).trans
            (edgeOriginalLabelEmbedding_start F red circle n R x.1 x.2))
    | inr x =>
      exact congrArg Sigma.fst (circleContractedOriginalEmbedding_start F red circle n R hR x.1 x.2)

/-- No two component labels have the same original contracted occurrence
(BHPW l.478–487, 616–627, 774). -/
theorem coarsenedFamilyOriginal_injective :
    Function.Injective (coarsenedFamilyOriginal F red circle n R hR) := by
  intro x y he
  have hb : coarsenedFamilyBase F red circle n R hR x =
      coarsenedFamilyBase F red circle n R hR y :=
    (coarsenedFamilyOriginal_base F red circle n R hR x).symm.trans
      ((congrArg (fun z => (contractedStart (next F red circle n) R z).1) he).trans
        (coarsenedFamilyOriginal_base F red circle n R hR y))
  rcases x with s | (⟨e, a⟩ | ⟨c, a⟩) <;>
    rcases y with t | (⟨f, b⟩ | ⟨d, b⟩) <;>
    simp only [coarsenedFamilyBase, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at hb
  · exact congrArg Sum.inl hb
  · subst f
    exact congrArg (fun a => Sum.inr (Sum.inl (Sigma.mk e a)))
      ((edgeContractedOriginalEmbedding F red circle n R e).injective he)
  · have hd : c = d := Subtype.ext hb
    subst d
    exact congrArg (fun a => Sum.inr (Sum.inr (Sigma.mk c a)))
      ((circleContractedOriginalEmbedding F red circle n R hR c.val c.property).injective he)

/-- The complete original maximal-interval family, indexed by its
original component (BHPW l.616–627, 774). -/
def coarsenedFamilyIntervalOn (r : Regular red circle)
    (a : ComponentInterval F red circle n R hR r) : CoarsenedPieceFamily F red circle n R hR :=
  match r with
  | .inl e => .inr (.inl ⟨e, .inl (componentEdgeIntervalEquiv F red circle n R hR e a)⟩)
  | .inr c =>
    let b := componentCircleIntervalEquiv F red circle n R hR c a
    let hc := circleInterval_not_whole F red circle n R hR c b
    .inr (.inr ⟨⟨c, hc⟩, contractedSelection _ _
      ((circleIntervalEquiv F red circle n R c (circleCut F red circle n R hR c hc)).symm b)⟩)

/-- Each component interval retains exactly its original selected
contracted piece (BHPW l.616–627, 774). -/
theorem coarsenedFamilyIntervalOn_original (r : Regular red circle)
    (a : ComponentInterval F red circle n R hR r) :
    coarsenedFamilyOriginal F red circle n R hR
        (coarsenedFamilyIntervalOn F red circle n R hR r a) =
      contractedSelection (next F red circle n) R a.val := by
  cases r with
  | inl e => rfl
  | inr c =>
    exact (circleContractedOriginalEmbedding_selection F red circle n R hR c _ _).trans
      (congrArg (contractedSelection (next F red circle n) R)
        (congrArg Subtype.val ((circleIntervalEquiv F red circle n R c _).apply_symm_apply
          (componentCircleIntervalEquiv F red circle n R hR c a))))

/-- Every original selected maximal interval occurs in the component
families (BHPW l.616–627, 774). -/
theorem coarsenedFamilyOriginal_covers_selection (a : Initial (next F red circle n) R) :
    ∃ x, coarsenedFamilyOriginal F red circle n R hR x =
      contractedSelection (next F red circle n) R a :=
  ⟨coarsenedFamilyIntervalOn F red circle n R hR _ ⟨a, rfl⟩,
    coarsenedFamilyIntervalOn_original F red circle n R hR _ ⟨a, rfl⟩⟩

/-- A circle containing an untouched original piece is outside the
whole selected support (BHPW l.430–432, 616–627, 774). -/
theorem retainedCircle_not_whole (c : UnselectedCircle red circle)
    (i : Fin (n (.inr c) + 1))
    (hi : ¬ R ((regularPieceEquiv F red circle n).symm ⟨.inr c, i⟩).val) :
    c ∉ Set.range (regularCircleEmbedding F red circle n R hR) := by
  rintro ⟨u, rfl⟩
  exact hi (regularCircleEmbedding_support F red circle n R hR u i)

/-- Every untouched piece of an original circle occurs in its full
contracted circle inclusion (BHPW l.430–432, 616–627, 774). -/
theorem circleContractedOriginalEmbedding_covers_interface
    (c : PartiallySelectedCircle F red circle n R hR)
    (i : Fin (n (.inr c.val) + 1))
    (hi : ¬ R ((regularPieceEquiv F red circle n).symm ⟨.inr c.val, i⟩).val) :
    ∃ z, circleContractedOriginalEmbedding F red circle n R hR c.val c.property z =
      contractedInterface (next F red circle n) R
        ⟨((regularPieceEquiv F red circle n).symm ⟨.inr c.val, i⟩).val, hi⟩ := by
  obtain ⟨j, hj⟩ := rotatedCirclePosition_surjective F red circle n c.val
    (circleCut F red circle n R hR c.val c.property) i
  exact ⟨contractedInterface _ _ ⟨j, fun h => hi ((congrArg Subtype.val hj) ▸ h)⟩,
    (circleContractedOriginalEmbedding_interface F red circle n R hR c.val c.property _).trans
      (congrArg (contractedInterface (next F red circle n) R)
        (Subtype.ext (show circleCutSegmentEmbedding F red circle n R hR c.val c.property j =
          ((regularPieceEquiv F red circle n).symm ⟨.inr c.val, i⟩).val from
            congrArg Subtype.val hj)))⟩

/-- Every retained original piece occurs in the complete component
families, including ordered binding sides (BHPW l.478–487, 616–627, 774). -/
theorem coarsenedFamilyOriginal_covers_interface
    (x : {x : Segment F red circle n // ¬ R x}) :
    ∃ y, coarsenedFamilyOriginal F red circle n R hR y =
      contractedInterface (next F red circle n) R x := by
  rcases x with ⟨⟨((s | e) | c), i⟩, hx⟩
  · have hi : i = 0 := @Subsingleton.elim (Fin 1) inferInstance i 0
    subst i
    exact ⟨.inl s, rfl⟩
  · exact ⟨.inr (.inl ⟨e, .inr ⟨i, hx⟩⟩), rfl⟩
  · exact (circleContractedOriginalEmbedding_covers_interface F red circle n R hR
      ⟨c, retainedCircle_not_whole F red circle n R hR c i hx⟩ i hx).elim
        (fun z hz =>
          ⟨.inr (.inr ⟨⟨c, retainedCircle_not_whole F red circle n R hR c i hx⟩, z⟩), hz⟩)

/-- The original contracted permutation has no pieces outside these
component families (BHPW l.478–487, 616–627, 774). -/
theorem coarsenedFamilyOriginal_surjective :
    Function.Surjective (coarsenedFamilyOriginal F red circle n R hR) :=
  fun z => (contractedSegment_cases (next F red circle n) R z).elim
    (fun ⟨a, ha⟩ => (coarsenedFamilyOriginal_covers_selection F red circle n R hR a).elim
      (fun x hx => ⟨x, hx.trans ha⟩))
    (fun ⟨a, ha⟩ => (coarsenedFamilyOriginal_covers_interface F red circle n R hR a).elim
      (fun x hx => ⟨x, hx.trans ha⟩))

/-- Complete original component decomposition of the contracted
boundary, with every untouched piece retained (BHPW l.478–487, 616–627, 774). -/
def coarsenedFamilyOriginalEquiv : CoarsenedPieceFamily F red circle n R hR ≃
    ContractedSegment (next F red circle n) R :=
  Equiv.ofBijective (coarsenedFamilyOriginal F red circle n R hR)
    ⟨coarsenedFamilyOriginal_injective F red circle n R hR,
      coarsenedFamilyOriginal_surjective F red circle n R hR⟩

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
