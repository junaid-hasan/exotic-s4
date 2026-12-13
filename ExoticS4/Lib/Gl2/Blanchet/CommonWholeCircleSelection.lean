module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedRestrictedSelections

/-!
# Reconciling disjoint whole-circle selections

Two independent sewings on the same boundary may select different whole
circles. Their disjoint union gives one common whole-circle family. Each
original interval selection avoiding the other whole circles restricts
to this family, retaining its original marking, labels, endpoints and
separation. The resulting two markings have the same regular-component
domain, without identifying their independent marked counts
(BHPW l.597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (red : Bool) {C S : Type}
  (circle : C ↪ W.CircleOf red) (other : S ↪ W.CircleOf red)
  (h : Disjoint (Set.range circle) (Set.range other))

/-- The actual union of two disjoint original whole-circle families,
retaining both original label types (BHPW l.597–620). -/
def jointWholeCircles : C ⊕ S ↪ W.CircleOf red where
  toFun := Sum.elim circle other
  inj' := by
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl (circle.injective he)
    · exact (Set.disjoint_left.mp h ⟨a, rfl⟩ ⟨b, he.symm⟩).elim
    · exact (Set.disjoint_left.mp h ⟨b, he.symm⟩ ⟨a, rfl⟩).elim
    · exact congrArg Sum.inr (other.injective he)

/-- Membership in the joint family means membership in one of the
original whole-circle selections (BHPW l.597–620). -/
theorem mem_jointWholeCircles (c : W.CircleOf red) :
    c ∈ Set.range (jointWholeCircles red circle other h) ↔
      c ∈ Set.range circle ∨ c ∈ Set.range other := by
  constructor
  · rintro ⟨a | b, rfl⟩ <;> first | exact Or.inl ⟨a, rfl⟩ | exact Or.inr ⟨b, rfl⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩) <;> first | exact ⟨.inl a, rfl⟩ | exact ⟨.inr b, rfl⟩

/-- The first original family is included without losing any label
(BHPW l.597–620). -/
theorem range_subset_jointWholeCircles_left :
    Set.range circle ⊆ Set.range (jointWholeCircles red circle other h) :=
  fun c hc => (mem_jointWholeCircles red circle other h c).mpr (Or.inl hc)

/-- The second original family is included without losing any label
(BHPW l.597–620). -/
theorem range_subset_jointWholeCircles_right :
    Set.range other ⊆ Set.range (jointWholeCircles red circle other h) :=
  fun c hc => (mem_jointWholeCircles red circle other h c).mpr (Or.inr hc)

variable (F : WebPrefoam W) (n : Regular red circle → ℕ)

/-- An interval originally avoids its own whole-circle selection.
Avoiding the second family is exactly the additional condition for
surviving in the joint regular boundary (BHPW l.597–620). -/
theorem avoids_jointWholeCircles (x : RegularPiece F red circle n)
    (hx : AvoidsCircles F red circle other n x) :
    AvoidsCircles F red circle (jointWholeCircles red circle other h) n x := by
  intro c hc hm
  exact ((mem_jointWholeCircles red circle other h c.val).mp hm).elim c.property (hx c hc)

/-- Restrict the first original interval labels and their independent
marking to the common whole-circle family (BHPW l.597–620). -/
def jointWholeCircleIntervals {I : Type} (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle other n (ι i)) :
    I ↪ RegularPiece F red (jointWholeCircles red circle other h)
      (restrictedMarks red circle (jointWholeCircles red circle other h)
        (range_subset_jointWholeCircles_left red circle other h) n) :=
  restrictedSelection F red circle (jointWholeCircles red circle other h)
    (range_subset_jointWholeCircles_left red circle other h) n ι
    (fun i => avoids_jointWholeCircles red circle other h F n (ι i) (hι i))

/-- Reconciliation retains both full original endpoint incidences
(BHPW Figure 1, l.478–487, l.616–620). -/
theorem jointWholeCircleIntervals_endpoint {I : Type} (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle other n (ι i)) (i : I) (b : Bool) :
    endpoint F red (jointWholeCircles red circle other h)
      (restrictedMarks red circle (jointWholeCircles red circle other h)
        (range_subset_jointWholeCircles_left red circle other h) n)
      (jointWholeCircleIntervals red circle other h F n ι hι i) b =
      endpoint F red circle n (ι i) b :=
  restrictedSelection_endpoint F red circle (jointWholeCircles red circle other h)
    (range_subset_jointWholeCircles_left red circle other h) n ι
    (fun i => avoids_jointWholeCircles red circle other h F n (ι i) (hι i)) i b

/-- Original separation implies actual separation in the common
whole-circle presentation, including cyclic wraparound (BHPW l.616–620). -/
theorem jointWholeCircleIntervals_separated {I : Type} (ι : I ↪ RegularPiece F red circle n)
    (hι : ∀ i, AvoidsCircles F red circle other n (ι i))
    (hsep : ∀ a b, next F red circle n (ι a).val ≠ (ι b).val) (a b : I) :
    next F red (jointWholeCircles red circle other h)
      (restrictedMarks red circle (jointWholeCircles red circle other h)
        (range_subset_jointWholeCircles_left red circle other h) n)
      (jointWholeCircleIntervals red circle other h F n ι hι a).val ≠
      (jointWholeCircleIntervals red circle other h F n ι hι b).val :=
  restrictedSelection_separated F red circle (jointWholeCircles red circle other h)
    (range_subset_jointWholeCircles_left red circle other h) n ι
    (fun i => avoids_jointWholeCircles red circle other h F n (ι i) (hι i)) hsep a b

/-- The second original interval selection avoids the joint whole-circle
family as soon as it avoids the first family (BHPW l.597–620). -/
theorem avoids_jointWholeCircles_right
    (m : Regular red other → ℕ) (x : RegularPiece F red other m)
    (hx : AvoidsCircles F red other circle m x) :
    AvoidsCircles F red other (jointWholeCircles red circle other h) m x := by
  intro c hc hm
  exact ((mem_jointWholeCircles red circle other h c.val).mp hm).elim (hx c hc) c.property

/-- Restrict the independently marked second selection to exactly the
same joint regular-component domain as the first (BHPW l.597–620). -/
def jointWholeCircleIntervalsRight (m : Regular red other → ℕ) {J : Type}
    (ι : J ↪ RegularPiece F red other m)
    (hι : ∀ i, AvoidsCircles F red other circle m (ι i)) :
    J ↪ RegularPiece F red (jointWholeCircles red circle other h)
      (restrictedMarks red other (jointWholeCircles red circle other h)
        (range_subset_jointWholeCircles_right red circle other h) m) :=
  restrictedSelection F red other (jointWholeCircles red circle other h)
    (range_subset_jointWholeCircles_right red circle other h) m ι
    (fun i => avoids_jointWholeCircles_right red circle other h F m (ι i) (hι i))

/-- Both endpoints of every independently marked second interval survive
whole-circle reconciliation (BHPW Figure 1, l.478–487, l.616–620). -/
theorem jointWholeCircleIntervalsRight_endpoint (m : Regular red other → ℕ) {J : Type}
    (ι : J ↪ RegularPiece F red other m)
    (hι : ∀ i, AvoidsCircles F red other circle m (ι i)) (i : J) (b : Bool) :
    endpoint F red (jointWholeCircles red circle other h)
      (restrictedMarks red other (jointWholeCircles red circle other h)
        (range_subset_jointWholeCircles_right red circle other h) m)
      (jointWholeCircleIntervalsRight red circle other h F m ι hι i) b =
      endpoint F red other m (ι i) b :=
  restrictedSelection_endpoint F red other (jointWholeCircles red circle other h)
    (range_subset_jointWholeCircles_right red circle other h) m ι
    (fun i => avoids_jointWholeCircles_right red circle other h F m (ι i) (hι i)) i b

/-- Separation of the second family is retained on the same common
whole-circle presentation (BHPW l.616–620). -/
theorem jointWholeCircleIntervalsRight_separated (m : Regular red other → ℕ) {J : Type}
    (ι : J ↪ RegularPiece F red other m)
    (hι : ∀ i, AvoidsCircles F red other circle m (ι i))
    (hsep : ∀ a b, next F red other m (ι a).val ≠ (ι b).val) (a b : J) :
    next F red (jointWholeCircles red circle other h)
      (restrictedMarks red other (jointWholeCircles red circle other h)
        (range_subset_jointWholeCircles_right red circle other h) m)
      (jointWholeCircleIntervalsRight red circle other h F m ι hι a).val ≠
      (jointWholeCircleIntervalsRight red circle other h F m ι hι b).val :=
  restrictedSelection_separated F red other (jointWholeCircles red circle other h)
    (range_subset_jointWholeCircles_right red circle other h) m ι
    (fun i => avoids_jointWholeCircles_right red circle other h F m (ι i) (hι i)) hsep a b

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
