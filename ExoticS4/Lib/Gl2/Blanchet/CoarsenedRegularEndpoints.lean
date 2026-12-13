module

public import ExoticS4.Lib.Gl2.Blanchet.CoarsenedRegularPieces

/-!
# Endpoints of untouched coarsened regular pieces

An untouched piece retains both original trivalent endpoints and both
regular boundary ports when maximal intervals are coarsened. Restored
whole circles have no endpoints (BHPW l.430–432, 478–487, 616–627, 774).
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

/-- Both endpoint incidences of every original untouched piece survive
in the actual coarsened marking (BHPW l.478–487, 616–627, 774). -/
theorem coarsenedRetainedPiece_endpoint
    (x : {x : RegularPiece F red circle n // ¬ R x.val}) (b : Bool) :
    endpoint F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (coarsenedRetainedPiece F red circle n R hR selected hwhole x) b =
      endpoint F red circle n x.val b := by
  rcases x with ⟨⟨⟨((s | e) | c), i⟩, hr⟩, hx⟩
  · exact False.elim hr
  · have he := globalCoarseningEquiv_family F red circle n R hR selected hwhole
      (.inr (.inl ⟨e, .inr ⟨i, hx⟩⟩))
    have hp : coarsenedRetainedPiece F red circle n R hR selected hwhole
        ⟨⟨⟨.inl (.inr e), i⟩, hr⟩, hx⟩ =
      edgeContractedPieceOn F red circle n R hR e F selected
        (coarsenedMarks F red circle n R hR selected hwhole) rfl (.inr ⟨i, hx⟩) :=
      Subtype.ext he
    rw [hp]
    cases b <;> first
      | exact edgeContractedPieceOn_endpoint_false F red circle n R hR e F selected _ rfl
          (.inr ⟨i, hx⟩)
      | exact edgeContractedPieceOn_endpoint_true F red circle n R hR e F selected _ rfl
          (.inr ⟨i, hx⟩)
  · obtain ⟨z, hz⟩ := circleContractedOriginalEmbedding_covers_interface F red circle n R hR
      ⟨c, retainedCircle_not_whole F red circle n R hR c i hx⟩ i hx
    have he := globalCoarseningEquiv_family F red circle n R hR selected hwhole
      (.inr (.inr ⟨⟨c, retainedCircle_not_whole F red circle n R hR c i hx⟩, z⟩))
    simp only [coarsenedFamilyOriginal, hz] at he
    have hp : (coarsenedRetainedPiece F red circle n R hR selected hwhole
        ⟨⟨⟨.inr c, i⟩, hr⟩, hx⟩).val =
      coarsenedFamilyActual F red circle n R hR selected hwhole
        (.inr (.inr ⟨⟨c, retainedCircle_not_whole F red circle n R hR c i hx⟩, z⟩)) := he
    simp only [endpoint, hp, coarsenedFamilyActual]
    rfl

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
