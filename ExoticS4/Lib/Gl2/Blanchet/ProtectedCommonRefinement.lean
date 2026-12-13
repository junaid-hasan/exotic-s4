module

public import ExoticS4.Lib.Gl2.Blanchet.EndpointRefinementSubdivision

/-!
# Recovering marks suppressed by another selected interval

The joint common selection can remove an original mark inside an interval
of the other family. Restore the original endpoint set on each side
separately. The resulting intermediate endpoint set refines both that
original subdivision and the joint common subdivision, while keeping the
first family's selected intervals single pieces. Thus both directions
can use the extra-subdivision comparison (BHPW (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.IntervalCommonRefinement

variable {α I J : Type} [LinearOrder α] {s t : Finset α}
  (ι : I ↪ Piece s) (κ : J ↪ Piece t)

/-- Restore the first original marking after suppressing the interiors
of both selected families (BHPW (2.19), l.616–620). -/
def restoredCommonLeft : Finset α := common s (commonSuppressed ι κ)

/-- Restore the second original marking separately; there is no need to
retain the other family's interior marks (BHPW l.616–620). -/
def restoredCommonRight : Finset α := common t (commonSuppressed ι κ)

/-- The first intermediate subdivision contains both endpoint sets
that it compares (BHPW (2.19), l.616–620). -/
theorem restoredCommonLeft_subsets :
    s ⊆ restoredCommonLeft ι κ ∧ commonSuppressed ι κ ⊆ restoredCommonLeft ι κ :=
  ⟨subset_common_left _ _, subset_common_right _ _⟩

/-- The second intermediate subdivision also contains both endpoint sets
that it compares (BHPW (2.19), l.616–620). -/
theorem restoredCommonRight_subsets :
    t ⊆ restoredCommonRight ι κ ∧ commonSuppressed ι κ ⊆ restoredCommonRight ι κ :=
  ⟨subset_common_left _ _, subset_common_right _ _⟩

/-- A jointly retained mark is outside every first-family selected
interior (BHPW (2.19), l.616–620). -/
theorem commonSuppressed_not_interior_left (c : α) (hc : c ∈ commonSuppressed ι κ) (i : I) :
    ¬ ((ι i).val.1 < c ∧ c < (ι i).val.2) :=
  ((mem_suppress _ _ c).mp hc).2 (.inl i)

/-- A jointly retained mark is outside every second-family selected
interior (BHPW (2.19), l.616–620). -/
theorem commonSuppressed_not_interior_right (c : α) (hc : c ∈ commonSuppressed ι κ) (j : J) :
    ¬ ((κ j).val.1 < c ∧ c < (κ j).val.2) :=
  ((mem_suppress _ _ c).mp hc).2 (.inr j)

/-- Restoring the first marking leaves each first-family selected
interval a single piece (BHPW (2.19), l.616–620). -/
theorem consecutive_restoredCommonLeft (i : I) :
    Consecutive (restoredCommonLeft ι κ) (ι i).val.1 (ι i).val.2 :=
  (consecutive_common_iff (ι i).property).mpr
    (fun c hc => commonSuppressed_not_interior_left ι κ c hc i)

/-- Restoring the second marking leaves each second-family selected
interval a single piece (BHPW (2.19), l.616–620). -/
theorem consecutive_restoredCommonRight (j : J) :
    Consecutive (restoredCommonRight ι κ) (κ j).val.1 (κ j).val.2 :=
  (consecutive_common_iff (κ j).property).mpr
    (fun c hc => commonSuppressed_not_interior_right ι κ c hc j)

/-- The first comparison restores exactly the original marks lying in
second-family interiors, suppressing only the first-family interiors
(BHPW (2.19), l.616–620). -/
theorem restoredCommonLeft_eq :
    restoredCommonLeft ι κ = suppress (common s t) (fun i => (ι i).val) := by
  ext c
  simp only [restoredCommonLeft, commonSuppressed, common, Finset.mem_union, mem_suppress]
  constructor
  · rintro (hc | ⟨hc, h⟩)
    · exact ⟨Or.inl hc, fun i => (ι i).property.2.2.2 c hc⟩
    · exact ⟨hc, fun i => h (.inl i)⟩
  · rintro ⟨hc, h⟩
    by_cases hcs : c ∈ s
    · exact Or.inl hcs
    · refine Or.inr ⟨hc, ?_⟩
      intro x
      cases x with
      | inl i => exact h i
      | inr j => exact (κ j).property.2.2.2 c (hc.resolve_left hcs)

/-- The second comparison restores exactly the original marks lying in
first-family interiors (BHPW (2.19), l.616–620). -/
theorem restoredCommonRight_eq :
    restoredCommonRight ι κ = suppress (common s t) (fun j => (κ j).val) := by
  ext c
  simp only [restoredCommonRight, commonSuppressed, common, Finset.mem_union, mem_suppress]
  constructor
  · rintro (hc | ⟨hc, h⟩)
    · exact ⟨Or.inr hc, fun j => (κ j).property.2.2.2 c hc⟩
    · exact ⟨hc, fun j => h (.inr j)⟩
  · rintro ⟨hc, h⟩
    by_cases hct : c ∈ t
    · exact Or.inl hct
    · refine Or.inr ⟨hc, ?_⟩
      intro x
      cases x with
      | inl i => exact (ι i).property.2.2.2 c (hc.resolve_right hct)
      | inr j => exact h j

/-- Both intermediates have the same original extremes as the joint
common subdivision (BHPW (2.19), l.616–620). -/
theorem restoredCommon_extremes {a b : α} (hs : Extremes s a b) (ht : Extremes t a b) :
    Extremes (restoredCommonLeft ι κ) a b ∧ Extremes (restoredCommonRight ι κ) a b := by
  have hu := extremes_suppress (extremes_common hs ht) (joint ι κ) (joint_mem ι κ)
  exact ⟨extremes_common hs hu, extremes_common ht hu⟩

end ExoticS4.Gl2.Blanchet.IntervalCommonRefinement
