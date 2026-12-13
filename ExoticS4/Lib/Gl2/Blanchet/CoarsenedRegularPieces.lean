module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedGlobalCoarseningSelections

/-!
# Regular pieces retained by coarsening

The complete coarsening comparison preserves regularity. Outside the
contracted interval selection it retains exactly the original unselected
regular pieces and the restored old whole circles
(BHPW l.430–432, 616–627, 774).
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

/-- A contracted piece is regular exactly when its original initial
occurrence is regular (BHPW l.478–487, 616–627, 774). -/
theorem globalCoarseningEquiv_regular
    (z : ContractedSegment (next F red circle n) R) :
    IsRegular F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (globalCoarseningEquiv F red circle n R hR selected hwhole (.inl z)) ↔
      IsRegular F red circle n (contractedStart (next F red circle n) R z) := by
  obtain ⟨x, rfl⟩ := coarsenedFamilyOriginal_surjective F red circle n R hR z
  simp only [globalCoarseningEquiv_family, IsRegular, coarsenedFamilyOriginal_base]
  rcases x with s | (⟨e, x⟩ | ⟨c, z⟩) <;> rfl

/-- Every untouched original regular piece has one actual coarsened
occurrence (BHPW l.616–627, 774). -/
def coarsenedRetainedPiece : {x : RegularPiece F red circle n // ¬ R x.val} ↪
    RegularPiece F red selected (coarsenedMarks F red circle n R hR selected hwhole) where
  toFun x := ⟨globalCoarseningEquiv F red circle n R hR selected hwhole
    (.inl (contractedInterface (next F red circle n) R ⟨x.val.val, x.property⟩)),
    (globalCoarseningEquiv_regular F red circle n R hR selected hwhole _).mpr
      (by simpa only [contractedStart_interface] using x.val.property)⟩
  inj' _ _ he := Subtype.ext (Subtype.ext (congrArg
    (fun z : {x : Segment F red circle n // ¬ R x} => z.val)
    ((contractedInterface (next F red circle n) R).injective (Sum.inl.inj
      ((globalCoarseningEquiv F red circle n R hR selected hwhole).injective
        (congrArg Subtype.val he))))))

/-- An untouched original regular piece is outside the actual
coarsened interval selection (BHPW l.616–627, 774). -/
theorem coarsenedRetainedPiece_not_selected
    (x : {x : RegularPiece F red circle n // ¬ R x.val}) :
    coarsenedRetainedPiece F red circle n R hR selected hwhole x ∉
      Set.range (coarsenedIntervalSelection F red circle n R hR selected hwhole) := by
  rintro ⟨a, ha⟩
  exact contractedInterface_ne_selection (next F red circle n) R
    ⟨x.val.val, x.property⟩ a (Sum.inl.inj
      ((globalCoarseningEquiv F red circle n R hR selected hwhole).injective
        ((congrArg Subtype.val ha).symm.trans
          (globalCoarseningEquiv_selection F red circle n R hR selected hwhole a).symm)))

/-- The restored original whole circles are outside every actual
contracted interval selection (BHPW l.430–432, 616–627, 774). -/
theorem coarsenedRestoredPiece_not_selected (c : C) :
    coarsenedRestoredPiece F red circle n R hR selected hwhole c ∉
      Set.range (coarsenedIntervalSelection F red circle n R hR selected hwhole) := by
  rintro ⟨a, ha⟩
  exact Sum.inl_ne_inr ((globalCoarseningEquiv F red circle n R hR selected hwhole).injective
    ((globalCoarseningEquiv_selection F red circle n R hR selected hwhole a).trans
      (congrArg Subtype.val ha)))

/-- Include every original untouched regular piece and restored whole
circle in the actual unselected coarsened regular boundary
(BHPW l.430–432, 616–627, 774). -/
def coarsenedResidualPiece : {x : RegularPiece F red circle n // ¬ R x.val} ⊕ C →
    {x : RegularPiece F red selected (coarsenedMarks F red circle n R hR selected hwhole) //
      x ∉ Set.range (coarsenedIntervalSelection F red circle n R hR selected hwhole)}
  | .inl x => ⟨coarsenedRetainedPiece F red circle n R hR selected hwhole x,
      coarsenedRetainedPiece_not_selected F red circle n R hR selected hwhole x⟩
  | .inr c => ⟨coarsenedRestoredPiece F red circle n R hR selected hwhole c,
      coarsenedRestoredPiece_not_selected F red circle n R hR selected hwhole c⟩

/-- Different original untouched pieces and whole circles give
different actual coarsened occurrences (BHPW l.616–627, 774). -/
theorem coarsenedResidualPiece_injective :
    Function.Injective (coarsenedResidualPiece F red circle n R hR selected hwhole) := by
  rintro (x | c) (y | d) he
  · exact congrArg Sum.inl ((coarsenedRetainedPiece F red circle n R hR selected hwhole).injective
      (congrArg Subtype.val he))
  · exact False.elim (Sum.inl_ne_inr
      ((globalCoarseningEquiv F red circle n R hR selected hwhole).injective
        (congrArg (fun z => z.val.val) he)))
  · exact False.elim (Sum.inr_ne_inl
      ((globalCoarseningEquiv F red circle n R hR selected hwhole).injective
        (congrArg (fun z => z.val.val) he)))
  · exact congrArg Sum.inr ((coarsenedRestoredPiece F red circle n R hR selected hwhole).injective
      (congrArg Subtype.val he))

/-- Every actual unselected regular piece is an original untouched
piece or an old whole circle. No coverage hypothesis is supplied
(BHPW l.430–432, 616–627, 774). -/
theorem coarsenedResidualPiece_surjective :
    Function.Surjective (coarsenedResidualPiece F red circle n R hR selected hwhole) := by
  rintro ⟨⟨y, hy⟩, hs⟩
  obtain ⟨z | c, rfl⟩ := (globalCoarseningEquiv F red circle n R hR selected hwhole).surjective y
  · rcases contractedSegment_cases (next F red circle n) R z with ⟨a, rfl⟩ | ⟨x, rfl⟩
    · exact False.elim (hs ⟨a, Subtype.ext
        (globalCoarseningEquiv_selection F red circle n R hR selected hwhole a).symm⟩)
    · exact ⟨.inl ⟨⟨x.val, by simpa only [contractedStart_interface] using
        (globalCoarseningEquiv_regular F red circle n R hR selected hwhole _).mp hy⟩,
          x.property⟩, rfl⟩
  · exact ⟨.inr c, rfl⟩

/-- Complete recovery of unselected regular pieces after coarsening,
including every restored original whole circle (BHPW l.430–432, 616–627, 774). -/
def coarsenedResidualEquiv : {x : RegularPiece F red circle n // ¬ R x.val} ⊕ C ≃
    {x : RegularPiece F red selected (coarsenedMarks F red circle n R hR selected hwhole) //
      x ∉ Set.range (coarsenedIntervalSelection F red circle n R hR selected hwhole)} :=
  Equiv.ofBijective (coarsenedResidualPiece F red circle n R hR selected hwhole)
    ⟨coarsenedResidualPiece_injective F red circle n R hR selected hwhole,
      coarsenedResidualPiece_surjective F red circle n R hR selected hwhole⟩

/-- Coarsening neither creates nor removes adjacency between two
untouched original regular pieces (BHPW l.616–627, 774). -/
theorem coarsenedRetainedPiece_adjacency
    (x y : {x : RegularPiece F red circle n // ¬ R x.val}) :
    next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (coarsenedRetainedPiece F red circle n R hR selected hwhole x).val =
      (coarsenedRetainedPiece F red circle n R hR selected hwhole y).val ↔
        next F red circle n x.val.val = y.val.val := by
  change next F red selected _
    (globalCoarseningEquiv F red circle n R hR selected hwhole
      (.inl (contractedInterface (next F red circle n) R ⟨x.val.val, x.property⟩))) =
    globalCoarseningEquiv F red circle n R hR selected hwhole
      (.inl (contractedInterface (next F red circle n) R ⟨y.val.val, y.property⟩)) ↔ _
  rw [← globalCoarseningEquiv_next_contracted,
    (globalCoarseningEquiv F red circle n R hR selected hwhole).injective.eq_iff,
    Sum.inl.injEq, contractedNext_iff, contractedEnd_interface, contractedStart_interface]

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
