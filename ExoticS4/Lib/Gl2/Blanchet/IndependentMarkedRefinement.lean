module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedEndpointPresentations
public import ExoticS4.Lib.Gl2.Blanchet.MarkedEndpointTransport

/-!
# Common selection for two independently marked boundaries

Re-express both existing marked interval families in ordered endpoint
coordinates and construct a common marked selection with the original
labels. The whole-circle selection is fixed throughout. Original closed
interval disjointness, including cyclic endpoint disjointness, is required;
separation of the constructed marked selection is derived
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open IntervalCommonRefinement

variable {α : Type} [LinearOrder α] {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n m : Regular red circle → ℕ)
  (s t : Regular red circle → Finset α)
  (hn : ∀ r, (s r).card = n r + 2) (hm : ∀ r, (t r).card = m r + 2)
  {L M : Type} (ι : L ↪ RegularPiece F red circle n) (κ : M ↪ RegularPiece F red circle m)


/-- The common componentwise labels are exactly the original two disjoint
families of interval labels (BHPW (2.19), l.616–620). -/
def independentSelectionLabels : ((r : Regular red circle) × ((ComponentSelection F red circle n s
  hn ι) r ⊕ (ComponentSelection F red circle m t hm κ) r)) ≃ L ⊕ M :=
  (Equiv.sigmaSumDistrib (ComponentSelection F red circle n s hn ι) (ComponentSelection F red
    circle m t hm κ)).trans (Equiv.sumCongr
    (componentSelectionEquiv F red circle n s hn ι)
    (componentSelectionEquiv F red circle m t hm κ))

variable (lo hi : Regular red circle → α)
  (hs : ∀ r, Extremes (s r) (lo r) (hi r)) (ht : ∀ r, Extremes (t r) (lo r) (hi r))
  (hdisj : ∀ r i j, i ≠ j →
    (joint ((componentSelection F red circle n s hn ι) r) ((componentSelection F red circle m t hm
      κ) r) i).2 < (joint ((componentSelection F red circle n s hn ι) r) ((componentSelection F
      red circle m t hm κ) r) j).1 ∨
    (joint ((componentSelection F red circle n s hn ι) r) ((componentSelection F red circle m t hm
      κ) r) j).2 < (joint ((componentSelection F red circle n s hn ι) r) ((componentSelection F
      red circle m t hm κ) r) i).1)

/-- An actual common marked selection for independently marked original
families, retaining every original interval label (BHPW l.616–620). -/
def independentCommonSelection : (L ⊕ M) ↪ RegularPiece F red circle (commonMarks red circle s t
  (componentSelection F red circle n s hn ι)
        (componentSelection F red circle m t hm κ)) :=
  (independentSelectionLabels F red circle n m s t hn hm ι κ).symm.toEmbedding.trans
    (globalCommonSelection F red circle s t (componentSelection F red circle n s hn ι)
      (componentSelection F red circle m t hm κ) lo hi hs ht hdisj)

/-- Its separation follows from the original closed endpoints, including
last-to-first continuation on every original circle (BHPW l.616–620). -/
theorem independentCommonSelection_separated
    (hwrap : ∀ c i j, (joint ((componentSelection F red circle n s hn ι) (.inr c))
      ((componentSelection F red circle m t hm κ) (.inr c)) i).2 = hi (.inr c) →
      (joint ((componentSelection F red circle n s hn ι) (.inr c)) ((componentSelection F red
        circle m t hm κ) (.inr c)) j).1 ≠ lo (.inr c)) (a b : L ⊕ M) :
    next F red circle (commonMarks red circle s t (componentSelection F red circle n s hn ι)
        (componentSelection F red circle m t hm κ))
        (independentCommonSelection F red circle n m s t hn hm ι κ lo hi hs ht hdisj a).val ≠
      (independentCommonSelection F red circle n m s t hn hm ι κ lo hi hs ht hdisj b).val :=
  globalCommonSelection_separated F red circle s t (componentSelection F red circle n s hn ι)
    (componentSelection F red circle m t hm κ) lo hi hs ht hdisj hwrap _ _

/-- In common component coordinates, the original selected occurrence on
its original side of the independent marking pair (BHPW l.616–620). -/
def originalSelectionEndpoint (x : (r : Regular red circle) × ((ComponentSelection F red circle n
  s hn ι) r ⊕ (ComponentSelection F red circle m t hm κ) r)) (b : Bool) :
    Option (W.Edge × Bool) :=
  match x with
  | ⟨r, .inl p⟩ => endpoint F red circle n
      (ι (componentSelectionEquiv F red circle n s hn ι ⟨r, p⟩)) b
  | ⟨r, .inr q⟩ => endpoint F red circle m
      (κ (componentSelectionEquiv F red circle m t hm κ ⟨r, q⟩)) b

/-- Original endpoint incidence agrees with the corresponding original
interval label after the componentwise reindexing (BHPW l.478–487, 616–620). -/
theorem originalSelectionEndpoint_labels
    (x : (r : Regular red circle) ×
      (ComponentSelection F red circle n s hn ι r ⊕
        ComponentSelection F red circle m t hm κ r)) (b : Bool) :
    originalSelectionEndpoint F red circle n m s t hn hm ι κ x b =
      Sum.elim (fun l => endpoint F red circle n (ι l) b)
        (fun l => endpoint F red circle m (κ l) b)
        (independentSelectionLabels F red circle n m s t hn hm ι κ x) := by
  rcases x with ⟨r, p | q⟩ <;> rfl

/-- The componentwise label bijection retains the original regular
component of each selected interval (BHPW l.616–620). -/
theorem originalSelection_component
    (x : (r : Regular red circle) ×
      (ComponentSelection F red circle n s hn ι r ⊕
        ComponentSelection F red circle m t hm κ r)) :
    x.1 = Sum.elim
      (fun l => (regularPieceEquiv F red circle n (ι l)).1)
      (fun l => (regularPieceEquiv F red circle m (κ l)).1)
      (independentSelectionLabels F red circle n m s t hn hm ι κ x) := by
  rcases x with ⟨r, p | q⟩
  · exact (endpointSelection_component F red circle n s hn
      (componentSelection F red circle n s hn ι) ⟨r, p⟩).symm.trans
        (congrArg (fun z => (regularPieceEquiv F red circle n z).1)
          (endpointSelection_original F red circle n s hn ι ⟨r, p⟩))
  · exact (endpointSelection_component F red circle m t hm
      (componentSelection F red circle m t hm κ) ⟨r, q⟩).symm.trans
        (congrArg (fun z => (regularPieceEquiv F red circle m z).1)
          (endpointSelection_original F red circle m t hm κ ⟨r, q⟩))

/-- The common marked presentation preserves both full original endpoint
incidences, rather than just detecting regular ports (BHPW l.478–487, 616–620). -/
theorem independentCommonSelection_endpoint
    (x : (r : Regular red circle) × ((ComponentSelection F red circle n s hn ι) r ⊕
      (ComponentSelection F red circle m t hm κ) r)) (b : Bool) :
    endpoint F red circle (commonMarks red circle s t (componentSelection F red circle n s hn ι)
        (componentSelection F red circle m t hm κ))
      (globalCommonSelection F red circle s t (componentSelection F red circle n s hn ι)
        (componentSelection F red circle m t hm κ) lo hi hs ht hdisj x) b =
      originalSelectionEndpoint F red circle n m s t hn hm ι κ x b := by
  rcases x with ⟨r, p | q⟩
  · refine (endpoint_pieceEmbedding_eq F red circle _ n r _ (s r)
      (commonMarks_card red circle s t
        (componentSelection F red circle n s hn ι)
        (componentSelection F red circle m t hm κ) lo hi hs ht r) (hn r)
      (lo r) (hi r)
      (common_extremes red circle s t
        (componentSelection F red circle n s hn ι)
        (componentSelection F red circle m t hm κ) lo hi hs ht r) (hs r)
      _ p.val rfl b).trans ?_
    exact congrArg (fun z => endpoint F red circle n z b)
      (endpointSelection_original F red circle n s hn ι ⟨r, p⟩)
  · refine (endpoint_pieceEmbedding_eq F red circle _ m r _ (t r)
      (commonMarks_card red circle s t
        (componentSelection F red circle n s hn ι)
        (componentSelection F red circle m t hm κ) lo hi hs ht r) (hm r)
      (lo r) (hi r)
      (common_extremes red circle s t
        (componentSelection F red circle n s hn ι)
        (componentSelection F red circle m t hm κ) lo hi hs ht r) (ht r)
      _ q.val rfl b).trans ?_
    exact congrArg (fun z => endpoint F red circle m z b)
      (endpointSelection_original F red circle m t hm κ ⟨r, q⟩)

/-- Every original label retains both original endpoint incidences in the
common marking, with independent original counts (BHPW l.478–487, 616–620). -/
theorem independentCommonSelection_originalEndpoints (z : L ⊕ M) (b : Bool) :
    endpoint F red circle
      (commonMarks red circle s t (componentSelection F red circle n s hn ι)
        (componentSelection F red circle m t hm κ))
      (independentCommonSelection F red circle n m s t hn hm ι κ lo hi hs ht hdisj z) b =
      Sum.elim (fun l => endpoint F red circle n (ι l) b)
        (fun l => endpoint F red circle m (κ l) b) z :=
  (independentCommonSelection_endpoint F red circle n m s t hn hm ι κ lo hi hs ht hdisj
    ((independentSelectionLabels F red circle n m s t hn hm ι κ).symm z) b).trans
    ((originalSelectionEndpoint_labels F red circle n m s t hn hm ι κ _ b).trans
      (congrArg (Sum.elim (fun l => endpoint F red circle n (ι l) b)
        (fun l => endpoint F red circle m (κ l) b))
        ((independentSelectionLabels F red circle n m s t hn hm ι κ).apply_symm_apply z)))

/-- Each original interval label stays on its original regular component
in the common marking (BHPW (2.19), l.616–620). -/
theorem independentCommonSelection_component (z : L ⊕ M) :
    (regularPieceEquiv F red circle
      (commonMarks red circle s t (componentSelection F red circle n s hn ι)
        (componentSelection F red circle m t hm κ))
      (independentCommonSelection F red circle n m s t hn hm ι κ lo hi hs ht hdisj z)).1 =
      Sum.elim (fun l => (regularPieceEquiv F red circle n (ι l)).1)
        (fun l => (regularPieceEquiv F red circle m (κ l)).1) z :=
  (globalCommonSelection_component F red circle s t
    (componentSelection F red circle n s hn ι)
    (componentSelection F red circle m t hm κ) lo hi hs ht hdisj
    ((independentSelectionLabels F red circle n m s t hn hm ι κ).symm z)).trans
    ((originalSelection_component F red circle n m s t hn hm ι κ _).trans
      (congrArg (Sum.elim (fun l => (regularPieceEquiv F red circle n (ι l)).1)
        (fun l => (regularPieceEquiv F red circle m (κ l)).1))
        ((independentSelectionLabels F red circle n m s t hn hm ι κ).apply_symm_apply z)))

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
