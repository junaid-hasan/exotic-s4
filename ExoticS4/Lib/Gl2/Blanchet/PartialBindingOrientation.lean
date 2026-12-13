module

public import ExoticS4.Lib.Gl2.Blanchet.PartialBindings
public import ExoticS4.Lib.Gl2.Blanchet.BindingContinuation

/-!
# Oriented external endpoints after partial foam composition

Reflecting the second prefoam reverses its external binding orientations.
Continuation through common vertices is a finite trace. It preserves the
continued binding component and exchanges initial and terminal external
endpoints (BHPW Figure 1, l.458–487, 597–627; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.Embedding U)

/-- Common vertices have the same original endpoint orientation
before reflecting the second prefoam (BHPW l.458–487, 597–627). -/
theorem terminalAt_common (v : W.Vertex) :
    F.intervals.terminalAt (ι.vertex v) = G.intervals.terminalAt (κ.vertex v) := by
  rw [F.intervals.terminalAt_eq_orientation, G.intervals.terminalAt_eq_orientation,
    ι.map_ends, κ.map_ends]

open Classical in
/-- Separate a selected finite boundary subset from its complement.
(BHPW l.458–487, 597–627). -/
def complementPartition {A B : Type} (e : A ↪ B) :
    {b : B // b ∉ Set.range e} ⊕ A ≃ B :=
  (Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun b => b ∈ Set.range e)))

/-- Reorder the external vertices and the two occurrences of the common
vertices into the two original boundaries (BHPW l.458–487, 597–627). -/
def vertexPartition : ExternalVertex ι κ ⊕ (W.Vertex ⊕ W.Vertex) ≃ V.Vertex ⊕ U.Vertex :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr (complementPartition ι.vertex) (complementPartition κ.vertex))

/-- The original binding orientation on the first boundary and the
reflected orientation on the second boundary (BHPW l.458–487, 597–627). -/
def endpointOrientation : V.Vertex ⊕ U.Vertex → Bool :=
  Sum.elim F.intervals.terminalAt (fun v => !G.intervals.terminalAt v)

/-- The orientation of each retained external vertex.
(BHPW l.458–487, 597–627). -/
def externalOrientation : ExternalVertex ι κ → Bool :=
  Sum.elim (fun v => F.intervals.terminalAt v.val)
    (fun v => !G.intervals.terminalAt v.val)

/-- Follow the original binding interval on either boundary.
(BHPW l.458–487, 597–627). -/
def originalPairing : Equiv.Perm (V.Vertex ⊕ U.Vertex) :=
  Equiv.sumCongr F.intervals.pairing G.intervals.pairing

/-- Following an original binding reverses its endpoint orientation,
including on the reflected side (BHPW Figure 1, l.478–487). -/
theorem orientation_originalPairing (a : V.Vertex ⊕ U.Vertex) :
    endpointOrientation F G (originalPairing F G a) = !endpointOrientation F G a := by
  cases a <;> simp [endpointOrientation, originalPairing, BindingIntervals.terminalAt_pairing]

/-- Original binding intervals preserve their continued binding
component (BHPW l.458–487, 597–627). -/
theorem vertexBinding_originalPairing (a : V.Vertex ⊕ U.Vertex) :
    vertexBinding F G ι κ (originalPairing F G a) = vertexBinding F G ι κ a := by
  cases a <;> simp [originalPairing, vertexBinding, BindingIntervals.intervalAt,
    BindingIntervals.pairing]

/-- An external vertex retains its original occurrence in the two
boundary vertex sets.
(BHPW l.458–487, 597–627). -/
theorem vertexPartition_external (a : ExternalVertex ι κ) :
    vertexPartition ι κ (.inl a) = Sum.map Subtype.val Subtype.val a := by
  cases a <;> rfl

/-- The first occurrence of a common vertex lies on the first boundary.
(BHPW l.458–487, 597–627). -/
theorem vertexPartition_common_left (v : W.Vertex) :
    vertexPartition ι κ (.inr (.inl v)) = .inl (ι.vertex v) := rfl

/-- The second occurrence lies on the second boundary.
(BHPW l.458–487, 597–627). -/
theorem vertexPartition_common_right (v : W.Vertex) :
    vertexPartition ι κ (.inr (.inr v)) = .inr (κ.vertex v) := rfl

/-- Exchange the common vertex occurrences and fix external vertices.
(BHPW l.458–487, 597–627). -/
def vertexExchange : Equiv.Perm (ExternalVertex ι κ ⊕ (W.Vertex ⊕ W.Vertex)) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)

/-- One continuation step crosses a common vertex, if present, and
then follows the next original interval (BHPW l.458–487, 597–627). -/
def bindingStep : ExternalVertex ι κ ⊕ (W.Vertex ⊕ W.Vertex) ≃
    ExternalVertex ι κ ⊕ (W.Vertex ⊕ W.Vertex) :=
  (vertexExchange ι κ).trans ((vertexPartition ι κ).trans
    ((originalPairing F G).trans (vertexPartition ι κ).symm))

/-- Continue until the next external endpoint. Finiteness of the common
vertex set proves that every path from an external endpoint exits
(BHPW l.458–487, 597–627). -/
def externalPairing : Equiv.Perm (ExternalVertex ι κ) := (bindingStep F G ι κ).trace

/-- The orientation induced at external vertices agrees with its
original or reflected boundary orientation.
(BHPW l.458–487, 597–627). -/
theorem orientation_partition_external (a : ExternalVertex ι κ) :
    endpointOrientation F G (vertexPartition ι κ (.inl a)) = externalOrientation F G ι κ a := by
  cases a <;> rfl

/-- The component of an external endpoint is its existing continued
binding component.
(BHPW l.458–487, 597–627). -/
theorem binding_partition_external (a : ExternalVertex ι κ) :
    vertexBinding F G ι κ (vertexPartition ι κ (.inl a)) = externalBinding F G ι κ a := by
  cases a <;> rfl

/-- After the common-vertex exchange, following an interval reverses
the orientation only at an external starting endpoint.
(BHPW l.458–487, 597–627). -/
theorem orientation_bindingStep (a : ExternalVertex ι κ ⊕ (W.Vertex ⊕ W.Vertex)) :
    endpointOrientation F G (vertexPartition ι κ (bindingStep F G ι κ a)) =
      Sum.elim (fun v => !externalOrientation F G ι κ v)
        (fun v => endpointOrientation F G (vertexPartition ι κ (.inr v))) a := by
  rcases a with a | v | v <;>
    simp [bindingStep, vertexExchange, Equiv.trans_apply, orientation_originalPairing,
      orientation_partition_external, vertexPartition_common_left, vertexPartition_common_right]
  all_goals simp [endpointOrientation, terminalAt_common F G ι κ]

/-- The common-vertex exchange preserves the continued binding
component, including intervals meeting the external boundary.
(BHPW l.458–487, 597–627). -/
theorem vertexBinding_exchange (a : ExternalVertex ι κ ⊕ (W.Vertex ⊕ W.Vertex)) :
    vertexBinding F G ι κ (vertexPartition ι κ (vertexExchange ι κ a)) =
      vertexBinding F G ι κ (vertexPartition ι κ a) := by
  rcases a with a | v | v <;>
    simp [vertexExchange, vertexPartition_common_left, vertexPartition_common_right,
      vertexBinding, bindingClass_common]

/-- Each continuation step stays on its actual continued binding.
(BHPW l.458–487, 597–627). -/
theorem vertexBinding_bindingStep (a : ExternalVertex ι κ ⊕ (W.Vertex ⊕ W.Vertex)) :
    vertexBinding F G ι κ (vertexPartition ι κ (bindingStep F G ι κ a)) =
      vertexBinding F G ι κ (vertexPartition ι κ a) := by
  simp only [bindingStep, Equiv.trans_apply, Equiv.apply_symm_apply,
    vertexBinding_originalPairing, vertexBinding_exchange]

/-- Continuing through the common web exchanges the initial and
terminal external orientations (BHPW Figure 1, l.478–487, 597–627). -/
theorem orientation_externalPairing (a : ExternalVertex ι κ) :
    externalOrientation F G ι κ (externalPairing F G ι κ a) =
      !externalOrientation F G ι κ a := by
  have h := (bindingStep F G ι κ).apply_inl_trace
    (Sum.elim (fun v => !externalOrientation F G ι κ v)
      (fun v => endpointOrientation F G (vertexPartition ι κ (.inr v))))
    (fun x => endpointOrientation F G (vertexPartition ι κ x))
    (orientation_bindingStep F G ι κ) (fun _ => rfl) a
  simpa only [externalPairing, orientation_partition_external, Sum.elim_inl] using h

/-- The other external endpoint lies on the same actual continued
binding component (BHPW l.458–487, 597–627). -/
theorem externalBinding_externalPairing (a : ExternalVertex ι κ) :
    externalBinding F G ι κ (externalPairing F G ι κ a) = externalBinding F G ι κ a := by
  have h := (bindingStep F G ι κ).apply_inl_trace
    (fun x => vertexBinding F G ι κ (vertexPartition ι κ x))
    (fun x => vertexBinding F G ι κ (vertexPartition ι κ x))
    (vertexBinding_bindingStep F G ι κ) (fun _ => rfl) a
  simpa only [externalPairing, binding_partition_external] using h

/-- External endpoints of one continued interval binding.
(BHPW l.458–487, 597–627). -/
abbrev EndpointFiber (c : OpenContinuedBinding F G ι κ) :=
  {a : ExternalVertex ι κ // externalBinding F G ι κ a = c.val}

/-- A continued interval has exactly two actual external endpoints
(BHPW l.458–487, 597–627). -/
theorem card_endpointFiber (c : OpenContinuedBinding F G ι κ) :
    Nat.card (EndpointFiber F G ι κ c) = 2 := c.property

/-- Each continued interval has an initial and a terminal endpoint,
with the second boundary reflected (BHPW Figure 1, l.478–487, 597–627). -/
theorem externalOrientation_surjective (c : OpenContinuedBinding F G ι κ) :
    Function.Surjective (fun a : EndpointFiber F G ι κ c => externalOrientation F G ι κ a.val) := by
  have hn : Nonempty (EndpointFiber F G ι κ c) :=
    Finite.card_pos_iff.mp (by rw [card_endpointFiber]; decide)
  obtain ⟨a⟩ := hn
  intro b
  by_cases h : externalOrientation F G ι κ a.val = b
  · exact ⟨a, h⟩
  · refine ⟨⟨externalPairing F G ι κ a.val,
      (externalBinding_externalPairing F G ι κ a.val).trans a.property⟩, ?_⟩
    simp only [orientation_externalPairing]
    cases ht : externalOrientation F G ι κ a.val <;> cases b <;> simp_all

/-- The endpoint orientation bijectively parametrizes the two external
endpoints of each continued interval (BHPW Figure 1, l.478–487, 597–627). -/
theorem externalOrientation_bijective (c : OpenContinuedBinding F G ι κ) :
    Function.Bijective (fun a : EndpointFiber F G ι κ c => externalOrientation F G ι κ a.val) :=
  (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨externalOrientation_surjective F G ι κ c, (card_endpointFiber F G ι κ c).trans (by simp)⟩

/-- The initial and terminal endpoints of an actual continued interval
are uniquely determined by the reflected boundary orientations.
(BHPW l.458–487, 597–627). -/
def orientedEndpointEquiv (c : OpenContinuedBinding F G ι κ) :
    Bool ≃ EndpointFiber F G ι κ c :=
  (Equiv.ofBijective (fun a => externalOrientation F G ι κ a.val)
    (externalOrientation_bijective F G ι κ c)).symm

/-- The chosen endpoint has the specified initial or terminal
orientation (BHPW Figure 1, l.478–487). -/
theorem orientation_orientedEndpointEquiv (c : OpenContinuedBinding F G ι κ) (b : Bool) :
    externalOrientation F G ι κ (orientedEndpointEquiv F G ι κ c b).val = b :=
  (Equiv.ofBijective (fun a : EndpointFiber F G ι κ c => externalOrientation F G ι κ a.val)
    (externalOrientation_bijective F G ι κ c)).apply_symm_apply b

/-- Any external endpoint belongs to an interval component, since it
cannot belong to a continued component with no external endpoints.
(BHPW l.458–487, 597–627). -/
def openBindingAt (a : ExternalVertex ι κ) : OpenContinuedBinding F G ι κ :=
  ⟨externalBinding F G ι κ a, by
    have hpos : 0 < externalEndpointCount F G ι κ (externalBinding F G ι κ a) :=
      Finite.card_pos_iff.mpr ⟨⟨a, rfl⟩⟩
    exact (externalEndpointCount_eq_two_iff F G ι κ _).mpr (Nat.ne_of_gt hpos)⟩

/-- Every external vertex is exactly one oriented endpoint of an actual
continued interval. This supplies the full endpoint parametrization,
including intervals joining the two different external boundaries
(BHPW Figure 1, l.478–487, 597–627; F l.1213–1219). -/
def intervalEndpoints : OpenContinuedBinding F G ι κ × Bool ≃ ExternalVertex ι κ where
  toFun x := (orientedEndpointEquiv F G ι κ x.1 x.2).val
  invFun a := (openBindingAt F G ι κ a, externalOrientation F G ι κ a)
  left_inv x := Prod.ext (Subtype.ext (orientedEndpointEquiv F G ι κ x.1 x.2).property)
    (orientation_orientedEndpointEquiv F G ι κ x.1 x.2)
  right_inv a := congrArg Subtype.val
    ((Equiv.ofBijective (fun v : EndpointFiber F G ι κ (openBindingAt F G ι κ a) =>
      externalOrientation F G ι κ v.val)
      (externalOrientation_bijective F G ι κ (openBindingAt F G ι κ a))).symm_apply_apply ⟨a, rfl⟩)

/-- Each parametrized endpoint lies on the specified continued binding.
(BHPW l.458–487, 597–627). -/
theorem binding_intervalEndpoints (c : OpenContinuedBinding F G ι κ) (b : Bool) :
    externalBinding F G ι κ (intervalEndpoints F G ι κ (c, b)) = c.val :=
  (orientedEndpointEquiv F G ι κ c b).property

/-- The parametrization retains the actual initial or terminal
orientation (BHPW Figure 1, l.478–487). -/
theorem orientation_intervalEndpoints (c : OpenContinuedBinding F G ι κ) (b : Bool) :
    externalOrientation F G ι κ (intervalEndpoints F G ι κ (c, b)) = b :=
  orientation_orientedEndpointEquiv F G ι κ c b

/-- Continuation exchanges the two parametrized endpoints of the same
actual interval (BHPW Figure 1, l.478–487, 597–627). -/
theorem externalPairing_intervalEndpoints (c : OpenContinuedBinding F G ι κ) (b : Bool) :
    externalPairing F G ι κ (intervalEndpoints F G ι κ (c, b)) =
      intervalEndpoints F G ι κ (c, !b) := by
  have hv : externalBinding F G ι κ
      (externalPairing F G ι κ (intervalEndpoints F G ι κ (c, b))) = c.val :=
    (externalBinding_externalPairing F G ι κ _).trans (binding_intervalEndpoints F G ι κ c b)
  have he : (⟨externalPairing F G ι κ (intervalEndpoints F G ι κ (c, b)), hv⟩ :
      EndpointFiber F G ι κ c) = orientedEndpointEquiv F G ι κ c (!b) :=
    (externalOrientation_bijective F G ι κ c).injective
      ((orientation_externalPairing F G ι κ _).trans
        ((congrArg Bool.not (orientation_intervalEndpoints F G ι κ c b)).trans
          (orientation_orientedEndpointEquiv F G ι κ c (!b)).symm))
  exact congrArg Subtype.val he

/-- Continuing twice returns to the original external endpoint
(BHPW Figure 1, l.478–487, 597–627). -/
theorem externalPairing_externalPairing (a : ExternalVertex ι κ) :
    externalPairing F G ι κ (externalPairing F G ι κ a) = a := by
  obtain ⟨⟨c, b⟩, rfl⟩ := (intervalEndpoints F G ι κ).surjective a
  simp only [externalPairing_intervalEndpoints, Bool.not_not]

end PartialComposition

end ExoticS4.Gl2.Blanchet
