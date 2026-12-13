module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryRegularPorts

/-!
# Recovery of all original regular adjacencies

The second complementary sewing restores every original regular step,
including both crossings through the selected complementary intervals.
Both directions are proved, without a proposed output web or an
adjacency hypothesis (BHPW l.616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Every original regular step is restored in the actual
complementary sewn boundary (BHPW l.616–627, 774). -/
theorem complementaryInputPiece_next
    (x y : RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft)
    (hxy : next F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val = y.val) :
    (D.complementaryMarkedSewing h H red).remainingNext
        (D.complementaryInputPieceEquiv h H red (.inl x)).val =
      (D.complementaryInputPieceEquiv h H red (.inl y)).val := by
  by_cases hx : x ∈ Set.range (D.sewing red).intervalLeft
  · obtain ⟨a, rfl⟩ := hx
    by_cases hy : y ∈ Set.range (D.sewing red).intervalLeft
    · exact False.elim (hy.elim (fun b hb => (D.sewing red).separatedLeft a b
        (hxy.trans (congrArg Subtype.val hb.symm))))
    · exact D.complementarySelected_next_residual h H red a ⟨y, hy⟩ hxy
  · by_cases hy : y ∈ Set.range (D.sewing red).intervalLeft
    · obtain ⟨a, rfl⟩ := hy
      exact D.complementaryResidual_next_selected h H red ⟨x, hx⟩ a hxy
    · exact (D.complementaryResidual_adjacency h H red ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy

/-- The complete complementary piece bijection preserves and reflects
all original regular adjacencies, including both kinds of original
regular port (BHPW l.616–627, 774). -/
theorem complementaryInputPiece_adjacency
    (x y : RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft) :
    next F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val = y.val ↔
      (D.complementaryMarkedSewing h H red).remainingNext
        (D.complementaryInputPieceEquiv h H red (.inl x)).val =
      (D.complementaryInputPieceEquiv h H red (.inl y)).val := by
  constructor
  · exact D.complementaryInputPiece_next h H red x y
  · intro hxy
    have hr : IsRegular F red (D.sewing red).circleLeft (D.sewing red).marksLeft
        (next F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val) :=
      (D.complementaryInputPiece_next_regular_iff h H red x).mp
        ((congrArg (D.complementaryMarkedSewing h H red).IsRegular hxy).mpr
          (D.complementaryInputPieceEquiv h H red (.inl y)).property)
    exact congrArg Subtype.val (Sum.inl.inj
      ((D.complementaryInputPieceEquiv h H red).injective (Subtype.ext
        ((D.complementaryInputPiece_next h H red x
          ⟨next F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val, hr⟩
          rfl).symm.trans hxy))))

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
