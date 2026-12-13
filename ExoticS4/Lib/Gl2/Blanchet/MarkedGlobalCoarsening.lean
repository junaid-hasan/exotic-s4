module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCoarsenedPieceFamilies

/-!
# Global pieces of the actual coarsened boundary

The actual coarsened marking contains all original contracted component
families and the old whole circles restored as single pieces. This
constructs the complete piece bijection (BHPW l.430–432, 478–487,
616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)
  {S : Type} (selected : S ↪ W.CircleOf red)
  (hwhole : Set.range selected = Set.range (wholeCircleSelection F red circle n R hR))

/-- Every contracted component family in the actual coarsened marking
(BHPW l.478–487, 616–627, 774). -/
def coarsenedFamilyActual : CoarsenedPieceFamily F red circle n R hR →
    Segment F red selected (coarsenedMarks F red circle n R hR selected hwhole)
  | .inl s => bindingPiece F red selected _ s
  | .inr (.inl ⟨e, x⟩) =>
      (edgeContractedPieceOn F red circle n R hR e F selected _ rfl x).val
  | .inr (.inr ⟨c, z⟩) =>
      (circleContractedEmbeddingOn F red circle n R hR c.val c.property F selected _
        (coarsenedCircle F red circle n R hR selected hwhole c.val c.property)
        (coarsenedMarks_circle F red circle n R hR selected hwhole c.val c.property) z).val

/-- Restore the original whole-circle family beside all contracted
pieces (BHPW l.430–432, 616–627, 774). -/
def coarsenedAllActual : CoarsenedPieceFamily F red circle n R hR ⊕ C →
    Segment F red selected (coarsenedMarks F red circle n R hR selected hwhole) :=
  Sum.elim (coarsenedFamilyActual F red circle n R hR selected hwhole)
    (fun c => (coarsenedRestoredPiece F red circle n R hR selected hwhole c).val)

/-- Original component labels, forgetting only the circle selection
subtypes (BHPW l.430–432, 478–487, 616–627, 774). -/
def coarsenedAllBase : CoarsenedPieceFamily F red circle n R hR ⊕ C →
    F.intervals.Segment red ⊕ W.CircleOf red
  | .inl (.inl s) => .inl (.inl s)
  | .inl (.inr (.inl ⟨e, _⟩)) => .inl (.inr e)
  | .inl (.inr (.inr ⟨c, _⟩)) => .inr c.val.val
  | .inr c => .inr (circle c)

/-- The actual coarsened occurrence has exactly the prescribed original
component (BHPW l.430–432, 478–487, 616–627, 774). -/
theorem coarsenedAllActual_base (x : CoarsenedPieceFamily F red circle n R hR ⊕ C) :
    Sum.map id Subtype.val
        (coarsenedAllActual F red circle n R hR selected hwhole x).1 =
      coarsenedAllBase F red circle n R hR x := by
  rcases x with (s | (⟨e, a⟩ | ⟨c, a⟩)) | c <;> rfl

/-- Distinct original component labels give distinct actual coarsened
pieces; restored circles remain disjoint (BHPW l.430–432, 478–487, 616–627, 774). -/
theorem coarsenedAllActual_injective :
    Function.Injective (coarsenedAllActual F red circle n R hR selected hwhole) := by
  intro x y he
  have hb : coarsenedAllBase F red circle n R hR x =
      coarsenedAllBase F red circle n R hR y :=
    (coarsenedAllActual_base F red circle n R hR selected hwhole x).symm.trans
      ((congrArg (fun z => Sum.map id Subtype.val z.1) he).trans
        (coarsenedAllActual_base F red circle n R hR selected hwhole y))
  rcases x with (s | (⟨e, a⟩ | ⟨c, a⟩)) | u <;>
    rcases y with (t | (⟨f, b⟩ | ⟨d, b⟩)) | v <;>
    simp only [coarsenedAllBase, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hb
  · exact congrArg (fun s => Sum.inl (Sum.inl s)) hb
  · subst f
    exact congrArg (fun a => Sum.inl (Sum.inr (Sum.inl (Sigma.mk e a))))
      ((edgeContractedPieceOn F red circle n R hR e F selected _ rfl).injective (Subtype.ext he))
  · have hd : c = d := Subtype.ext (Subtype.ext hb)
    subst d
    exact congrArg (fun a => Sum.inl (Sum.inr (Sum.inr (Sigma.mk c a))))
      ((circleContractedEmbeddingOn F red circle n R hR c.val c.property F selected _
        (coarsenedCircle F red circle n R hR selected hwhole c.val c.property)
        (coarsenedMarks_circle F red circle n R hR selected hwhole c.val c.property)).injective
          (Subtype.ext he))
  · exact False.elim (c.val.property ⟨v, hb.symm⟩)
  · exact False.elim (d.val.property ⟨u, hb⟩)
  · exact congrArg Sum.inr (circle.injective hb)

/-- Every actual coarsened piece belongs to an original contracted
component or a restored old whole circle (BHPW l.430–432, 478–487, 616–627, 774). -/
theorem coarsenedAllActual_surjective :
    Function.Surjective (coarsenedAllActual F red circle n R hR selected hwhole) := by
  rintro ⟨((s | e) | d), i⟩
  · have hi : i = 0 := @Subsingleton.elim (Fin 1) inferInstance i 0
    subst i
    exact ⟨.inl (.inl s), rfl⟩
  · obtain ⟨a, ha⟩ := (edgePiecePositionEquiv F red circle n R hR e selected
      (coarsenedMarks F red circle n R hR selected hwhole) rfl).surjective i
    exact ⟨.inl (.inr (.inl ⟨e, a⟩)), congrArg (fun j =>
      (⟨.inl (.inr e), j⟩ : Segment F red selected
        (coarsenedMarks F red circle n R hR selected hwhole))) ha⟩
  · by_cases hc : d.val ∈ Set.range circle
    · obtain ⟨c, hc⟩ := hc
      have hd : d = replacedCircle red circle selected
          (coarsenedCircle_disjoint F red circle n R hR selected hwhole) c :=
        Subtype.ext hc.symm
      subst d
      have hb := i.isLt
      simp only [count, coarsenedMarks_restored] at hb
      have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb))
      subst i
      exact ⟨.inr c, rfl⟩
    · let c : PartiallySelectedCircle F red circle n R hR :=
        ⟨⟨d.val, hc⟩, remainingCircle_not_whole F red circle n R hR selected hwhole d hc⟩
      obtain ⟨z, hz⟩ := circleContractedEmbeddingOn_surjective F red circle n R hR
        c.val c.property F selected _
        (coarsenedCircle F red circle n R hR selected hwhole c.val c.property)
        (coarsenedMarks_circle F red circle n R hR selected hwhole c.val c.property) i
      exact ⟨.inl (.inr (.inr ⟨c, z⟩)), congrArg Subtype.val hz⟩

/-- Complete component decomposition of the actual coarsened boundary,
including the essential old whole-circle summand (BHPW l.430–432, 616–627, 774). -/
def coarsenedAllActualEquiv : CoarsenedPieceFamily F red circle n R hR ⊕ C ≃
    Segment F red selected (coarsenedMarks F red circle n R hR selected hwhole) :=
  Equiv.ofBijective (coarsenedAllActual F red circle n R hR selected hwhole)
    ⟨coarsenedAllActual_injective F red circle n R hR selected hwhole,
      coarsenedAllActual_surjective F red circle n R hR selected hwhole⟩

/-- The global bijection between the original contracted boundary plus
restored whole circles and the actual coarsened marking
(BHPW l.430–432, 478–487, 616–627, 774). -/
def globalCoarseningEquiv : ContractedSegment (next F red circle n) R ⊕ C ≃
    Segment F red selected (coarsenedMarks F red circle n R hR selected hwhole) :=
  (Equiv.sumCongr (coarsenedFamilyOriginalEquiv F red circle n R hR).symm
    (Equiv.refl C)).trans (coarsenedAllActualEquiv F red circle n R hR selected hwhole)

/-- The global bijection retains each of the constructed local
comparisons (BHPW l.478–487, 616–627, 774). -/
@[simp] theorem globalCoarseningEquiv_family (x : CoarsenedPieceFamily F red circle n R hR) :
    globalCoarseningEquiv F red circle n R hR selected hwhole
        (.inl (coarsenedFamilyOriginal F red circle n R hR x)) =
      coarsenedFamilyActual F red circle n R hR selected hwhole x :=
  congrArg (fun y => coarsenedAllActual F red circle n R hR selected hwhole (.inl y))
    ((coarsenedFamilyOriginalEquiv F red circle n R hR).symm_apply_apply x)

/-- Old whole circles are restored as the same actual single pieces
by the global bijection (BHPW l.430–432, 616–627, 774). -/
@[simp] theorem globalCoarseningEquiv_restored (c : C) :
    globalCoarseningEquiv F red circle n R hR selected hwhole (.inr c) =
      (coarsenedRestoredPiece F red circle n R hR selected hwhole c).val := rfl

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
