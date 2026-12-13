module

public import ExoticS4.Lib.Gl2.Blanchet.CommonEndpointRefinementData
public import ExoticS4.Lib.Gl2.Blanchet.CommonMarkedSewing

/-!
# Restored refinements of the actual common marked sewings

Both the original sewing and its independently constructed common marking
admit the computed refinements to the restored endpoint set. Every actual
selected interval survives; neither a proposed extra count nor a proposed
selected-label comparison is supplied as an assumption
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary IntervalCommonRefinement

variable {α : Type} [LinearOrder α] {W V : BicoloredWeb}
  {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}

section Left

variable (D : MarkedSewing F G red) (m : Regular red D.circleLeft → ℕ)
  (s t : Regular red D.circleLeft → Finset α)
  (hn : ∀ r, (s r).card = D.marksLeft r + 2) (hm : ∀ r, (t r).card = m r + 2)
  {M : Type} (κ : M ↪ RegularPiece F red D.circleLeft m)
  (lo hi : Regular red D.circleLeft → α)
  (hs : ∀ r, Extremes (s r) (lo r) (hi r)) (ht : ∀ r, Extremes (t r) (lo r) (hi r))
  (hdisj : ∀ r i j, i ≠ j →
    (joint (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft r)
      (componentSelection F red D.circleLeft m t hm κ r) i).2 <
      (joint (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft r)
        (componentSelection F red D.circleLeft m t hm κ r) j).1 ∨
    (joint (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft r)
      (componentSelection F red D.circleLeft m t hm κ r) j).2 <
      (joint (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft r)
        (componentSelection F red D.circleLeft m t hm κ r) i).1)
  (hwrap : ∀ c i j, (joint (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft
    (.inr c)) (componentSelection F red D.circleLeft m t hm κ (.inr c)) i).2 = hi (.inr c) →
    (joint (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft (.inr c))
      (componentSelection F red D.circleLeft m t hm κ (.inr c)) j).1 ≠ lo (.inr c))

/-- The original first-side marking refines to the common endpoint set
with precisely its suppressed original marks restored (BHPW l.616–620). -/
def originalLeftRefinement : EndpointRefinement α red D.circleLeft D.marksLeft :=
  restoredOriginalLeft red D.circleLeft D.marksLeft s t hn
    (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft)
    (componentSelection F red D.circleLeft m t hm κ) lo hi hs ht

/-- The actual common re-marked sewing refines to that same restored
endpoint set (BHPW (2.19), l.616–620). -/
def commonLeftRefinement : EndpointRefinement α red
    (D.commonRemarkLeft m s t hn hm κ lo hi hs ht hdisj hwrap).circleLeft
    (D.commonRemarkLeft m s t hn hm κ lo hi hs ht hdisj hwrap).marksLeft :=
  restoredJointLeft red D.circleLeft s t
    (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft)
    (componentSelection F red D.circleLeft m t hm κ) lo hi hs ht

/-- The two actual refinements have the same target marking count, even
when common marking suppressed original interior marks (BHPW l.616–620). -/
theorem commonLeftRefinement_marks :
    (D.originalLeftRefinement m s t hn hm κ lo hi hs ht).marks =
      (D.commonLeftRefinement m s t hn hm κ lo hi hs ht hdisj hwrap).marks := rfl

/-- Every original first-side sewing interval survives the actual
restored refinement (BHPW (2.19), l.616–620). -/
theorem originalLeftRefinement_preserves (i : D.Interval) :
    (D.originalLeftRefinement m s t hn hm κ lo hi hs ht).Preserves F (D.intervalLeft i) := by
  let q := (componentSelectionEquiv F red D.circleLeft D.marksLeft s hn D.intervalLeft).symm i
  have he := endpointSelection_original F red D.circleLeft D.marksLeft s hn D.intervalLeft q
  have hq : componentSelectionEquiv F red D.circleLeft D.marksLeft s hn D.intervalLeft q = i :=
    (componentSelectionEquiv F red D.circleLeft D.marksLeft s hn D.intervalLeft).apply_symm_apply i
  rw [hq] at he
  rw [← he]
  exact restoredOriginalLeft_preserves red D.circleLeft D.marksLeft s t hn
    (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft)
    (componentSelection F red D.circleLeft m t hm κ) lo hi hs ht F q.1 q.2

/-- Every interval of the actual common re-marked sewing also survives
its constructed restored refinement, with its original label
(BHPW (2.19), l.616–620). -/
theorem commonLeftRefinement_preserves (i : D.Interval) :
    (D.commonLeftRefinement m s t hn hm κ lo hi hs ht hdisj hwrap).Preserves F
      ((D.commonRemarkLeft m s t hn hm κ lo hi hs ht hdisj hwrap).intervalLeft i) := by
  let q := (componentSelectionEquiv F red D.circleLeft D.marksLeft s hn D.intervalLeft).symm i
  have hq : independentSelectionLabels F red D.circleLeft D.marksLeft m s t hn hm
      D.intervalLeft κ ⟨q.1, .inl q.2⟩ = .inl i := by
    change Sum.inl (componentSelectionEquiv F red D.circleLeft D.marksLeft s hn
      D.intervalLeft q) = Sum.inl i
    exact congrArg Sum.inl
      ((componentSelectionEquiv F red D.circleLeft D.marksLeft s hn
        D.intervalLeft).apply_symm_apply i)
  change (D.commonLeftRefinement m s t hn hm κ lo hi hs ht hdisj hwrap).Preserves F
    (globalCommonSelection F red D.circleLeft s t
      (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft)
      (componentSelection F red D.circleLeft m t hm κ) lo hi hs ht hdisj
      ((independentSelectionLabels F red D.circleLeft D.marksLeft m s t hn hm
        D.intervalLeft κ).symm (.inl i)))
  rw [← hq, Equiv.symm_apply_apply]
  exact restoredJointLeft_preserves red D.circleLeft s t
    (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft)
    (componentSelection F red D.circleLeft m t hm κ) lo hi hs ht F hdisj q.1 q.2

/-- The two independently constructed sewing presentations select exactly
the same target occurrence after the restored refinements, for each
original interval label (BHPW (2.19), l.616–620). -/
theorem commonLeftRefinement_targetPiece (i : D.Interval) :
    (D.originalLeftRefinement m s t hn hm κ lo hi hs ht).targetPiece F
      (D.intervalLeft i)
      (D.originalLeftRefinement_preserves m s t hn hm κ lo hi hs ht i) =
    (D.commonLeftRefinement m s t hn hm κ lo hi hs ht hdisj hwrap).targetPiece F
      ((D.commonRemarkLeft m s t hn hm κ lo hi hs ht hdisj hwrap).intervalLeft i)
      (D.commonLeftRefinement_preserves m s t hn hm κ lo hi hs ht hdisj hwrap i) := by
  let q := (componentSelectionEquiv F red D.circleLeft D.marksLeft s hn D.intervalLeft).symm i
  have he := endpointSelection_original F red D.circleLeft D.marksLeft s hn D.intervalLeft q
  have hlabel := (componentSelectionEquiv F red D.circleLeft D.marksLeft s hn
    D.intervalLeft).apply_symm_apply i
  change componentSelectionEquiv F red D.circleLeft D.marksLeft s hn D.intervalLeft q = i
    at hlabel
  rw [hlabel] at he
  have hq : independentSelectionLabels F red D.circleLeft D.marksLeft m s t hn hm
      D.intervalLeft κ ⟨q.1, .inl q.2⟩ = .inl i := by
    change Sum.inl (componentSelectionEquiv F red D.circleLeft D.marksLeft s hn
      D.intervalLeft q) = Sum.inl i
    exact congrArg Sum.inl hlabel
  have hnew : globalCommonSelection F red D.circleLeft s t
      (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft)
      (componentSelection F red D.circleLeft m t hm κ) lo hi hs ht hdisj ⟨q.1, .inl q.2⟩ =
      (D.commonRemarkLeft m s t hn hm κ lo hi hs ht hdisj hwrap).intervalLeft i := by
    change _ = globalCommonSelection F red D.circleLeft s t
      (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft)
      (componentSelection F red D.circleLeft m t hm κ) lo hi hs ht hdisj
      ((independentSelectionLabels F red D.circleLeft D.marksLeft m s t hn hm
        D.intervalLeft κ).symm (.inl i))
    rw [← hq, Equiv.symm_apply_apply]
  have hmid := restoredLeft_targetPiece red D.circleLeft D.marksLeft s t hn
    (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft)
    (componentSelection F red D.circleLeft m t hm κ) lo hi hs ht F hdisj q.1 q.2
  exact ((D.originalLeftRefinement m s t hn hm κ lo hi hs ht).targetPiece_congr F he
    _ (D.originalLeftRefinement_preserves m s t hn hm κ lo hi hs ht i)).symm.trans
      (hmid.trans ((D.commonLeftRefinement m s t hn hm κ lo hi hs ht hdisj hwrap).targetPiece_congr
         F hnew _
          (D.commonLeftRefinement_preserves m s t hn hm κ lo hi hs ht hdisj hwrap i)))

end Left

section Right

variable (D : MarkedSewing F G red) (m : Regular red D.circleRight → ℕ)
  (s t : Regular red D.circleRight → Finset α)
  (hn : ∀ r, (s r).card = D.marksRight r + 2) (hm : ∀ r, (t r).card = m r + 2)
  {M : Type} (κ : M ↪ RegularPiece G red D.circleRight m)
  (lo hi : Regular red D.circleRight → α)
  (hs : ∀ r, Extremes (s r) (lo r) (hi r)) (ht : ∀ r, Extremes (t r) (lo r) (hi r))
  (hdisj : ∀ r i j, i ≠ j →
    (joint (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight r)
      (componentSelection G red D.circleRight m t hm κ r) i).2 <
      (joint (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight r)
        (componentSelection G red D.circleRight m t hm κ r) j).1 ∨
    (joint (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight r)
      (componentSelection G red D.circleRight m t hm κ r) j).2 <
      (joint (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight r)
        (componentSelection G red D.circleRight m t hm κ r) i).1)
  (hwrap : ∀ c i j, (joint (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight
    (.inr c)) (componentSelection G red D.circleRight m t hm κ (.inr c)) i).2 = hi (.inr c) →
    (joint (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight (.inr c))
      (componentSelection G red D.circleRight m t hm κ (.inr c)) j).1 ≠ lo (.inr c))

/-- The original second-side marking refines to the common endpoint set
with precisely its suppressed original marks restored (BHPW l.616–620). -/
def originalRightRefinement : EndpointRefinement α red D.circleRight D.marksRight :=
  restoredOriginalLeft red D.circleRight D.marksRight s t hn
    (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight)
    (componentSelection G red D.circleRight m t hm κ) lo hi hs ht

/-- The actual common re-marked sewing refines to that same restored
endpoint set (BHPW (2.19), l.616–620). -/
def commonRightRefinement : EndpointRefinement α red
    (D.commonRemarkRight m s t hn hm κ lo hi hs ht hdisj hwrap).circleRight
    (D.commonRemarkRight m s t hn hm κ lo hi hs ht hdisj hwrap).marksRight :=
  restoredJointLeft red D.circleRight s t
    (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight)
    (componentSelection G red D.circleRight m t hm κ) lo hi hs ht

/-- The two actual refinements have the same target marking count, even
when common marking suppressed original interior marks (BHPW l.616–620). -/
theorem commonRightRefinement_marks :
    (D.originalRightRefinement m s t hn hm κ lo hi hs ht).marks =
      (D.commonRightRefinement m s t hn hm κ lo hi hs ht hdisj hwrap).marks := rfl

/-- Every original second-side sewing interval survives the actual
restored refinement (BHPW (2.19), l.616–620). -/
theorem originalRightRefinement_preserves (i : D.Interval) :
    (D.originalRightRefinement m s t hn hm κ lo hi hs ht).Preserves G (D.intervalRight i) := by
  let q := (componentSelectionEquiv G red D.circleRight D.marksRight s hn D.intervalRight).symm i
  have he := endpointSelection_original G red D.circleRight D.marksRight s hn D.intervalRight q
  have hq : componentSelectionEquiv G red D.circleRight D.marksRight s hn D.intervalRight q = i :=
    (componentSelectionEquiv G red D.circleRight D.marksRight s hn
      D.intervalRight).apply_symm_apply i
  rw [hq] at he
  rw [← he]
  exact restoredOriginalLeft_preserves red D.circleRight D.marksRight s t hn
    (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight)
    (componentSelection G red D.circleRight m t hm κ) lo hi hs ht G q.1 q.2

/-- Every interval of the actual common re-marked sewing also survives
its constructed restored refinement, with its original label
(BHPW (2.19), l.616–620). -/
theorem commonRightRefinement_preserves (i : D.Interval) :
    (D.commonRightRefinement m s t hn hm κ lo hi hs ht hdisj hwrap).Preserves G
      ((D.commonRemarkRight m s t hn hm κ lo hi hs ht hdisj hwrap).intervalRight i) := by
  let q := (componentSelectionEquiv G red D.circleRight D.marksRight s hn D.intervalRight).symm i
  have hq : independentSelectionLabels G red D.circleRight D.marksRight m s t hn hm
      D.intervalRight κ ⟨q.1, .inl q.2⟩ = .inl i := by
    change Sum.inl (componentSelectionEquiv G red D.circleRight D.marksRight s hn
      D.intervalRight q) = Sum.inl i
    exact congrArg Sum.inl
      ((componentSelectionEquiv G red D.circleRight D.marksRight s hn
        D.intervalRight).apply_symm_apply i)
  change (D.commonRightRefinement m s t hn hm κ lo hi hs ht hdisj hwrap).Preserves G
    (globalCommonSelection G red D.circleRight s t
      (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight)
      (componentSelection G red D.circleRight m t hm κ) lo hi hs ht hdisj
      ((independentSelectionLabels G red D.circleRight D.marksRight m s t hn hm
        D.intervalRight κ).symm (.inl i)))
  rw [← hq, Equiv.symm_apply_apply]
  exact restoredJointLeft_preserves red D.circleRight s t
    (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight)
    (componentSelection G red D.circleRight m t hm κ) lo hi hs ht G hdisj q.1 q.2

/-- The two independently constructed sewing presentations select exactly
the same target occurrence after the restored refinements, for each
original interval label (BHPW (2.19), l.616–620). -/
theorem commonRightRefinement_targetPiece (i : D.Interval) :
    (D.originalRightRefinement m s t hn hm κ lo hi hs ht).targetPiece G
      (D.intervalRight i)
      (D.originalRightRefinement_preserves m s t hn hm κ lo hi hs ht i) =
    (D.commonRightRefinement m s t hn hm κ lo hi hs ht hdisj hwrap).targetPiece G
      ((D.commonRemarkRight m s t hn hm κ lo hi hs ht hdisj hwrap).intervalRight i)
      (D.commonRightRefinement_preserves m s t hn hm κ lo hi hs ht hdisj hwrap i) := by
  let q := (componentSelectionEquiv G red D.circleRight D.marksRight s hn D.intervalRight).symm i
  have he := endpointSelection_original G red D.circleRight D.marksRight s hn D.intervalRight q
  have hlabel := (componentSelectionEquiv G red D.circleRight D.marksRight s hn
    D.intervalRight).apply_symm_apply i
  change componentSelectionEquiv G red D.circleRight D.marksRight s hn D.intervalRight q = i
    at hlabel
  rw [hlabel] at he
  have hq : independentSelectionLabels G red D.circleRight D.marksRight m s t hn hm
      D.intervalRight κ ⟨q.1, .inl q.2⟩ = .inl i := by
    change Sum.inl (componentSelectionEquiv G red D.circleRight D.marksRight s hn
      D.intervalRight q) = Sum.inl i
    exact congrArg Sum.inl hlabel
  have hnew : globalCommonSelection G red D.circleRight s t
      (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight)
      (componentSelection G red D.circleRight m t hm κ) lo hi hs ht hdisj ⟨q.1, .inl q.2⟩ =
      (D.commonRemarkRight m s t hn hm κ lo hi hs ht hdisj hwrap).intervalRight i := by
    change _ = globalCommonSelection G red D.circleRight s t
      (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight)
      (componentSelection G red D.circleRight m t hm κ) lo hi hs ht hdisj
      ((independentSelectionLabels G red D.circleRight D.marksRight m s t hn hm
        D.intervalRight κ).symm (.inl i))
    rw [← hq, Equiv.symm_apply_apply]
  have hmid := restoredLeft_targetPiece red D.circleRight D.marksRight s t hn
    (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight)
    (componentSelection G red D.circleRight m t hm κ) lo hi hs ht G hdisj q.1 q.2
  exact ((D.originalRightRefinement m s t hn hm κ lo hi hs ht).targetPiece_congr G he
    _ (D.originalRightRefinement_preserves m s t hn hm κ lo hi hs ht i)).symm.trans
      (hmid.trans ((D.commonRightRefinement m s t hn hm κ lo hi hs ht hdisj hwrap).targetPiece_congr
         G hnew _
          (D.commonRightRefinement_preserves m s t hn hm κ lo hi hs ht hdisj hwrap i)))

end Right

end ExoticS4.Gl2.Blanchet.MarkedSewing
