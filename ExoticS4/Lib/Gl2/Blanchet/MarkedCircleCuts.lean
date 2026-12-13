module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedRegularCircles

/-!
# Cuts outside the complementary support on original circles

Every original circle outside the whole complementary-circle selection
contains an actual unselected marked piece. Rotating that piece to zero
provides the cut needed for interval contraction without a new cut
hypothesis (BHPW l.430–432, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X : Type} [Finite X] (p : Equiv.Perm X) (R : X → Prop)

omit [Finite X] in
/-- A path of selected pieces lies on one original boundary circle
(BHPW l.616–620, 774). -/
theorem path_sameCycle {x y : Piece R} (h : Path p R x y) : p.SameCycle x.val y.val := by
  induction h with
  | refl => exact Equiv.Perm.SameCycle.rfl
  | tail h hstep ih => exact hstep ▸ ih.apply_right

/-- If every piece of an original boundary circle is selected, it is
an actual whole selected component (BHPW l.430–432, 616–620). -/
def loopOfSameCycle (x : X) (h : ∀ y, p.SameCycle x y → R y) :
    (suppressionNext p R).traceLoop :=
  (loopEquivOutside p R).symm ⟨⟨x, h x Equiv.Perm.SameCycle.rfl⟩, by
    rintro ⟨a, ha⟩
    exact a.property (h _ (path_sameCycle p R ha).symm.symm_apply_right)⟩

end ExoticS4.Gl2.Blanchet.RegularContinuation

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance circleCutSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.616–627). -/
local instance circleCutCornerFintype : Fintype (F.intervals.Segment red) := Fintype.ofFinite _
/-- Finite remaining original circles (BHPW l.430–432, 616–627). -/
local instance circleCutRemainingFintype : Fintype (UnselectedCircle red circle) :=
  Fintype.ofFinite _

/-- An original vertex-free circle contains only its own marked
positions in the actual cut-boundary permutation (BHPW l.430–432, 616–620). -/
theorem sameCycle_circle_position (c : UnselectedCircle red circle)
    (i : Fin (n (.inr c) + 1)) (y : Segment F red circle n)
    (h : (next F red circle n).SameCycle ⟨.inr c, i⟩ y) :
    ∃ j : Fin (n (.inr c) + 1), y = ⟨.inr c, j⟩ := by
  have he := congrArg (originalCircleIndex F red circle n) (Quotient.sound h)
  rcases y with ⟨((s | e) | d), j⟩
  · simp [originalCircleIndex, baseCircleEquiv] at he
  · simp [originalCircleIndex, baseCircleEquiv] at he
  · have hcd : c = d := by simpa [originalCircleIndex, baseCircleEquiv] using he
    subst d
    exact ⟨j, rfl⟩

/-- An entirely selected original circle belongs to the constructed
whole-circle selection (BHPW l.430–432, 616–620, 774). -/
theorem mem_regularCircleEmbedding_of_support (c : UnselectedCircle red circle)
    (hc : ∀ i : Fin (n (.inr c) + 1), R ⟨.inr c, i⟩) :
    c ∈ Set.range (regularCircleEmbedding F red circle n R hR) := by
  let u := loopOfSameCycle (next F red circle n) R (Sigma.mk (.inr c) 0)
    (fun y hy => (sameCycle_circle_position F red circle n c 0 y hy).elim
      (fun j hj => hj.symm ▸ hc j))
  refine ⟨⟦u⟧, Sum.inl.inj
    ((regularCircleEmbedding_boundary F red circle n R hR ⟦u⟧).symm.trans ?_)⟩
  simp [originalCircleIndex, baseCircleEquiv, u, loopOfSameCycle, loopEquivOutside]

/-- Reflection keeps the original circle and reverses every finite
position (BHPW (2.20), l.621–627). -/
theorem reverseSegment_circle (c : UnselectedCircle red circle)
    (i : Fin (n (.inr c) + 1)) :
    reverseSegment F red circle n ⟨.inr c, i⟩ = ⟨.inr c, i.rev⟩ := rfl

/-- The inverse reflection also keeps the original circle and reverses
every finite position (BHPW (2.20), l.621–627). -/
theorem reverseSegment_symm_circle (c : UnselectedCircle red circle)
    (i : Fin (n (.inr c) + 1)) :
    (reverseSegment F red circle n).symm ⟨.inr c, i⟩ = ⟨.inr c, i.rev⟩ := by
  apply (Equiv.symm_apply_eq _).mpr
  simp only [reverseSegment_circle, Fin.rev_rev]

/-- Whole-component membership is equivalent to complete original
circle support (BHPW l.430–432, 616–627, 774). -/
theorem mem_regularCircleEmbedding_iff (c : UnselectedCircle red circle) :
    c ∈ Set.range (regularCircleEmbedding F red circle n R hR) ↔
      ∀ i : Fin (n (.inr c) + 1), R ⟨.inr c, i⟩ :=
  ⟨fun ⟨u, hu⟩ i => by
    subst c
    exact regularCircleEmbedding_support F red circle n R hR u i,
    mem_regularCircleEmbedding_of_support F red circle n R hR c⟩

/-- The actual whole complementary-circle selection on the original
web (BHPW l.430–432, 616–627, 774). -/
def wholeCircleSelection : Circle (next F red circle n) R ↪ W.CircleOf red :=
  (regularCircleEmbedding F red circle n R hR).trans (Function.Embedding.subtype _)

/-- Membership of an original unselected circle in the whole-circle
selection retains its actual original subtype (BHPW l.430–432, 616–627). -/
theorem mem_wholeCircleSelection_iff (c : UnselectedCircle red circle) :
    c.val ∈ Set.range (wholeCircleSelection F red circle n R hR) ↔
      c ∈ Set.range (regularCircleEmbedding F red circle n R hR) :=
  ⟨fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩,
    fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩⟩

/-- Every circle outside the actual whole-component selection has an
unselected position. No cut hypothesis is supplied (BHPW l.616–627, 774). -/
theorem exists_circleCut (c : UnselectedCircle red circle)
    (hc : c ∉ Set.range (regularCircleEmbedding F red circle n R hR)) :
    ∃ i : Fin (n (.inr c) + 1), ¬ R ⟨.inr c, i⟩ :=
  Classical.not_forall.mp (fun hs => hc
    (mem_regularCircleEmbedding_of_support F red circle n R hR c hs))

/-- Choose an actual unselected original piece for the circle cut
(BHPW l.616–627, 774). -/
def circleCut (c : UnselectedCircle red circle)
    (hc : c ∉ Set.range (regularCircleEmbedding F red circle n R hR)) :
    Fin (n (.inr c) + 1) := (exists_circleCut F red circle n R hR c hc).choose

/-- The constructed cut lies outside the complementary support
(BHPW l.616–627, 774). -/
theorem circleCut_not_selected (c : UnselectedCircle red circle)
    (hc : c ∉ Set.range (regularCircleEmbedding F red circle n R hR)) :
    ¬ R ⟨.inr c, circleCut F red circle n R hR c hc⟩ :=
  (exists_circleCut F red circle n R hR c hc).choose_spec

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
