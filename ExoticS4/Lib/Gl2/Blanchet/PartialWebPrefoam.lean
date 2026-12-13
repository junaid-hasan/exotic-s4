module

public import ExoticS4.Lib.Gl2.Blanchet.ExternalCornerCycles

/-!
# The output web prefoam of partial-boundary composition

The corner-contraction equivalence reindexes the unconditional sewn cut
surfaces by the boundary circles of the actual external web. This assembles
the output prefoam, retaining all ordered binding attachments, genera and
dots (BHPW Figure 1, l.458–487, 597–627, 728–740;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace BicoloredWeb.Embedding

variable {W V : BicoloredWeb} (ι : W.Embedding V)

/-- For a circle of a prescribed color, selection in the underlying
web is equivalent to selection among circles of that color
(BHPW l.458–487, 597–627). -/
theorem circleOf_mem_range_iff (red : Bool) (c : V.CircleOf red) :
    c ∈ Set.range (ι.circleOf red) ↔ c.val ∈ Set.range ι.circle := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d.val, rfl⟩
  · rintro ⟨d, hd⟩
    have hc : W.redCircle d = red := (ι.red_circle d).symm.trans (hd ▸ c.property)
    exact ⟨⟨d, hc⟩, Subtype.ext hd⟩

end BicoloredWeb.Embedding

namespace PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)

/-- The reduced sewn cut boundary is finite (BHPW l.458–487, 728–740). -/
local instance (red : Bool) : Fintype (BindingBoundary F G ι κ red) := Fintype.ofFinite _
/-- The original sewn cut boundary is finite (BHPW l.458–487, 728–740). -/
local instance (red : Bool) : Fintype (Boundary F G ι κ red) := Fintype.ofFinite _

/-- External regular circles are precisely the two sets of unselected
original regular circles (BHPW l.458–487, 597–627). -/
def externalCircleEquiv (red : Bool) :
    (externalWeb ι κ).CircleOf red ≃
      {c : V.CircleOf red // c ∉ Set.range (ι.circleOf red)} ⊕
      {c : U.CircleOf red // c ∉ Set.range (κ.circleOf red)} where
  toFun c := match c with
    | ⟨.inl c, hc⟩ => .inl ⟨⟨c.val, hc⟩,
        fun h => c.property ((ι.circleOf_mem_range_iff red _).mp h)⟩
    | ⟨.inr c, hc⟩ => .inr ⟨⟨c.val, hc⟩,
        fun h => c.property ((κ.circleOf_mem_range_iff red _).mp h)⟩
  invFun := Sum.elim
    (fun c => ⟨.inl ⟨c.val.val, fun h => c.property ((ι.circleOf_mem_range_iff red _).mpr h)⟩,
      c.val.property⟩)
    (fun c => ⟨.inr ⟨c.val.val, fun h => c.property ((κ.circleOf_mem_range_iff red _).mpr h)⟩,
      c.val.property⟩)
  left_inv c := by rcases c with ⟨c | c, hc⟩ <;> rfl
  right_inv c := by cases c <;> rfl

/-- Reorder old circular sides, newly closed sides, regular circles and
corner cycles without identifying any boundary components
(BHPW Figure 1, l.478–487, 597–627, 728–740). -/
def boundaryReorder (A B D L R S T : Type) :
    ((A ⊕ (B ⊕ D)) × S) ⊕ ((L ⊕ R) ⊕ T) ≃
      (((A × S) ⊕ L) ⊕ ((B × S) ⊕ R)) ⊕ ((D × S) ⊕ T) where
  toFun x := match x with
    | .inl (.inl a, s) => .inl (.inl (.inl (a, s)))
    | .inl (.inr (.inl b), s) => .inl (.inr (.inl (b, s)))
    | .inl (.inr (.inr d), s) => .inr (.inl (d, s))
    | .inr (.inl (.inl l)) => .inl (.inl (.inr l))
    | .inr (.inl (.inr r)) => .inl (.inr (.inr r))
    | .inr (.inr t) => .inr (.inr t)
  invFun x := match x with
    | .inl (.inl (.inl (a, s))) => .inl (.inl a, s)
    | .inl (.inr (.inl (b, s))) => .inl (.inr (.inl b), s)
    | .inr (.inl (d, s)) => .inl (.inr (.inr d), s)
    | .inl (.inl (.inr l)) => .inr (.inl (.inl l))
    | .inl (.inr (.inr r)) => .inr (.inl (.inr r))
    | .inr (.inr t) => .inr (.inr t)
  left_inv x := by
    rcases x with ⟨(a | b | d), s⟩ | ((l | r) | t) <;> rfl
  right_inv x := by
    rcases x with (((⟨a, s⟩ | l) | (⟨b, s⟩ | r)) | (⟨d, s⟩ | t)) <;> rfl

/-- The full cut boundary of the actual external web is bijective with
the previously computed sewn cut boundary. The equivalence retains old
circular sides and circles and uses the proved corner contraction on
external cycles (BHPW Figure 1, l.458–487, 597–627, 728–740). -/
def compositeBoundaryEquiv (h : Compatible F G ι κ) (red : Bool) :
    (externalCorners F G ι κ red).Boundary (CompositeBindingCircle F G ι κ) ≃
      BindingBoundary F G ι κ red :=
  (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (externalCircleEquiv ι κ red) (Equiv.refl _))).trans
      ((boundaryReorder _ _ _ _ _ _ _).trans
        (Equiv.sumCongr (Equiv.refl _)
          ((Equiv.sumCongr (Equiv.refl _) (externalCornerCycleEquiv F G ι κ h red)).trans
            (reducedExternalCyclePartition F G ι κ h red))))

/-- The output of general partial-boundary foam composition along
closed-web embeddings. The original binding intervals may meet the
external boundary and the input prefoams may be distinct. No genus or
candidate-output condition is assumed
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219, 1272–1283). -/
def webPrefoam (h : Compatible F G ι κ) : WebPrefoam (externalWeb ι κ) where
  intervals := externalIntervals F G ι κ
  BindingCircle := CompositeBindingCircle F G ι κ
  fintypeBindingCircle := Fintype.ofFinite _
  corners := externalCorners F G ι κ
  surface red := (bindingSurface F G ι κ red).reindexBoundary
    (compositeBoundaryEquiv F G ι κ h red)
  dots := dots F G ι κ

/-- Reindexing retains every actual sewn facet and its genus
(BHPW l.458–487, 597–627, 728–740). -/
theorem webPrefoam_genus (h : Compatible F G ι κ) (red : Bool)
    (K : Facet F G ι κ red) :
    ((webPrefoam F G ι κ h).surface red).genus K = (bindingSurface F G ι κ red).genus K := rfl

/-- The assembled output satisfies the full componentwise Euler
formula of the unconditional partial sewing
(BHPW (2.18), l.597–613; F l.1213–1219). -/
theorem webPrefoam_eulerChar (h : Compatible F G ι κ) (red : Bool)
    (K : Facet F G ι κ red) :
    ((webPrefoam F G ι κ h).surface red).toNilPreFoam.eulerChar K =
      eulerChar F G ι κ red K :=
  (((bindingSurface F G ι κ red).reindexBoundary_eulerChar
    (compositeBoundaryEquiv F G ι κ h red) K).trans (bindingSurface_eulerChar F G ι κ red K))

/-- The blue dots on each output facet are the sum of the original
blue dots on that actual sewn facet (BHPW l.458–464, 597–613). -/
theorem webPrefoam_dots (h : Compatible F G ι κ) (K : Facet F G ι κ false) :
    (webPrefoam F G ι κ h).dots K = dots F G ι κ K := rfl

/-- Newly closed bindings retain their distinct ordered circular sides
and actual facet attachments in the output
(BHPW Figure 1, l.478–487, 597–627, 728–740). -/
theorem webPrefoam_boundary_closed (h : Compatible F G ι κ) (red : Bool)
    (c : ClosedContinuedBinding F G ι κ) (s : FacetSide red) :
    ((webPrefoam F G ι κ h).surface red).boundary (.inl (.inr (.inr c), s)) =
      continuedAttachment F G ι κ h red s c.val :=
  bindingSurface_reducedExternalCyclePartition_closed F G ι κ h red c s

/-- External continued sides retain the actual facet attachment on
that ordered side, even if several open bindings share a corner cycle
(BHPW Figure 1, l.478–487, 597–627). -/
theorem webPrefoam_boundary_side (h : Compatible F G ι κ) (red : Bool)
    (c : OpenContinuedBinding F G ι κ) (s : FacetSide red) :
    ((webPrefoam F G ι κ h).surface red).boundary (.inr (.inr ⟦Sum.inl (c, s)⟧)) =
      continuedAttachment F G ι κ h red s c.val :=
  bindingSurface_continuedCycle F G ι κ h red s c.val

/-- External regular edges retain their original sewn facet attachment
under the corner-contraction comparison and output assembly
(BHPW l.458–487, 597–627; F l.1213–1219). -/
theorem webPrefoam_boundary_edge (h : Compatible F G ι κ) (red : Bool)
    (e : {e : (externalWeb ι κ).Edge // (externalWeb ι κ).redEdge e = red}) :
    ((webPrefoam F G ι κ h).surface red).boundary (.inr (.inr ⟦Sum.inr e⟧)) =
      boundary F G ι κ red (.inr (segmentCycle F G ι κ red
        (externalSegment F G ι κ red e))) := by
  change boundary F G ι κ red
    (.inr ((bindingCycleEquiv F G ι κ red).symm
      (bindingCycleEquiv F G ι κ red (segmentCycle F G ι κ red
        (externalSegment F G ι κ red e))))) = _
  rw [Equiv.symm_apply_apply]

/-- Every old first-side circular binding retains its facet attachment
(BHPW Figure 1, l.478–487, 728–740). -/
theorem webPrefoam_boundary_old_left (h : Compatible F G ι κ) (red : Bool)
    (b : F.BindingCircle) (s : FacetSide red) :
    ((webPrefoam F G ι κ h).surface red).boundary (.inl (.inl b, s)) =
      facetClass F G ι κ red (.inl ((F.surface red).boundary (.inl (b, s)))) := rfl

/-- Every old second-side circular binding retains its facet attachment
(BHPW Figure 1, l.478–487, 728–740). -/
theorem webPrefoam_boundary_old_right (h : Compatible F G ι κ) (red : Bool)
    (b : G.BindingCircle) (s : FacetSide red) :
    ((webPrefoam F G ι κ h).surface red).boundary (.inl (.inr (.inl b), s)) =
      facetClass F G ι κ red (.inr ((G.surface red).boundary (.inl (b, s)))) := rfl

/-- External vertex-free regular circles retain their original facet
attachments along with the boundary circles formed at corners
(BHPW l.458–487, 597–627, 728–740). -/
theorem webPrefoam_boundary_circle (h : Compatible F G ι κ) (red : Bool)
    (c : (externalWeb ι κ).CircleOf red) :
    ((webPrefoam F G ι κ h).surface red).boundary (.inr (.inl c)) =
      boundary F G ι κ red (.inl (Sum.elim (fun c => .inl (.inr c))
        (fun c => .inr (.inr c)) (externalCircleEquiv ι κ red c))) := by
  rcases c with ⟨c | c, hc⟩ <;> rfl

end PartialComposition

end ExoticS4.Gl2.Blanchet
