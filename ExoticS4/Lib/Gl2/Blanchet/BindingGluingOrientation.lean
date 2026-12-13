module

public import ExoticS4.Lib.Gl2.Blanchet.BindingGluing

/-!
# Oriented bindings continued through common open-web vertices

The common vertex matching preserves original orientations. Reflection of
the second prefoam then makes each continued interval have exactly one
initial and one terminal external endpoint. This generalizes the closed-web
construction using the same finite trace, including newly closed bindings
(BHPW Figure 1, l.458–487, (2.18)–(2.20), l.597–627;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BindingGluing

variable {W V : BicoloredWeb.{0}} (I : BindingIntervals W) (J : BindingIntervals V)
  {K : Type} [Finite K] (ι : K ↪ W.Vertex) (κ : K ↪ V.Vertex)
  (hcommon : ∀ v, I.terminalAt (ι v) = J.terminalAt (κ v))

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
def vertexPartition : ExternalVertex ι κ ⊕ (K ⊕ K) ≃ W.Vertex ⊕ V.Vertex :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr (complementPartition ι) (complementPartition κ))

/-- The original binding orientation on the first boundary and the
reflected orientation on the second boundary (BHPW l.458–487, 597–627). -/
def endpointOrientation : W.Vertex ⊕ V.Vertex → Bool :=
  Sum.elim I.terminalAt (fun v => !J.terminalAt v)

/-- The orientation of each retained external vertex.
(BHPW l.458–487, 597–627). -/
def externalOrientation : ExternalVertex ι κ → Bool :=
  Sum.elim (fun v => I.terminalAt v.val)
    (fun v => !J.terminalAt v.val)

/-- Follow the original binding interval on either boundary.
(BHPW l.458–487, 597–627). -/
def originalPairing : Equiv.Perm (W.Vertex ⊕ V.Vertex) :=
  Equiv.sumCongr I.pairing J.pairing

/-- Following an original binding reverses its endpoint orientation,
including on the reflected side (BHPW Figure 1, l.478–487). -/
theorem orientation_originalPairing (a : W.Vertex ⊕ V.Vertex) :
    endpointOrientation I J (originalPairing I J a) = !endpointOrientation I J a := by
  cases a <;> simp [endpointOrientation, originalPairing, BindingIntervals.terminalAt_pairing]

omit [Finite K] in
/-- Original binding intervals preserve their continued binding
component (BHPW l.458–487, 597–627). -/
theorem vertexBinding_originalPairing (a : W.Vertex ⊕ V.Vertex) :
    vertexBinding I J ι κ (originalPairing I J a) = vertexBinding I J ι κ a := by
  cases a <;> simp [originalPairing, vertexBinding, BindingIntervals.intervalAt,
    BindingIntervals.pairing]

omit [Finite K] in
/-- An external vertex retains its original occurrence in the two
boundary vertex sets.
(BHPW l.458–487, 597–627). -/
theorem vertexPartition_external (a : ExternalVertex ι κ) :
    vertexPartition ι κ (.inl a) = Sum.map Subtype.val Subtype.val a := by
  cases a <;> rfl

omit [Finite K] in
/-- The first occurrence of a common vertex lies on the first boundary.
(BHPW l.458–487, 597–627). -/
theorem vertexPartition_common_left (v : K) :
    vertexPartition ι κ (.inr (.inl v)) = .inl (ι v) := rfl

omit [Finite K] in
/-- The second occurrence lies on the second boundary.
(BHPW l.458–487, 597–627). -/
theorem vertexPartition_common_right (v : K) :
    vertexPartition ι κ (.inr (.inr v)) = .inr (κ v) := rfl

/-- Exchange the common vertex occurrences and fix external vertices.
(BHPW l.458–487, 597–627). -/
def vertexExchange : Equiv.Perm (ExternalVertex ι κ ⊕ (K ⊕ K)) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)

/-- One continuation step crosses a common vertex, if present, and
then follows the next original interval (BHPW l.458–487, 597–627). -/
def bindingStep : ExternalVertex ι κ ⊕ (K ⊕ K) ≃
    ExternalVertex ι κ ⊕ (K ⊕ K) :=
  (vertexExchange ι κ).trans ((vertexPartition ι κ).trans
    ((originalPairing I J).trans (vertexPartition ι κ).symm))

/-- Continue until the next external endpoint. Finiteness of the common
vertex set proves that every path from an external endpoint exits
(BHPW l.458–487, 597–627). -/
def externalPairing : Equiv.Perm (ExternalVertex ι κ) := (bindingStep I J ι κ).trace

omit [Finite K] in
/-- The orientation induced at external vertices agrees with its
original or reflected boundary orientation.
(BHPW l.458–487, 597–627). -/
theorem orientation_partition_external (a : ExternalVertex ι κ) :
    endpointOrientation I J (vertexPartition ι κ (.inl a)) = externalOrientation I J ι κ a := by
  cases a <;> rfl

omit [Finite K] in
/-- The component of an external endpoint is its existing continued
binding component.
(BHPW l.458–487, 597–627). -/
theorem binding_partition_external (a : ExternalVertex ι κ) :
    vertexBinding I J ι κ (vertexPartition ι κ (.inl a)) = externalBinding I J ι κ a := by
  cases a <;> rfl

include hcommon in
omit [Finite K] in
/-- After the common-vertex exchange, following an interval reverses
the orientation only at an external starting endpoint.
(BHPW l.458–487, 597–627). -/
theorem orientation_bindingStep (a : ExternalVertex ι κ ⊕ (K ⊕ K)) :
    endpointOrientation I J (vertexPartition ι κ (bindingStep I J ι κ a)) =
      Sum.elim (fun v => !externalOrientation I J ι κ v)
        (fun v => endpointOrientation I J (vertexPartition ι κ (.inr v))) a := by
  rcases a with a | v | v <;>
    simp [bindingStep, vertexExchange, Equiv.trans_apply, orientation_originalPairing,
      orientation_partition_external, vertexPartition_common_left, vertexPartition_common_right]
  all_goals simp [endpointOrientation, hcommon]

omit [Finite K] in
/-- The common-vertex exchange preserves the continued binding
component, including intervals meeting the external boundary.
(BHPW l.458–487, 597–627). -/
theorem vertexBinding_exchange (a : ExternalVertex ι κ ⊕ (K ⊕ K)) :
    vertexBinding I J ι κ (vertexPartition ι κ (vertexExchange ι κ a)) =
      vertexBinding I J ι κ (vertexPartition ι κ a) := by
  rcases a with a | v | v <;>
    simp [vertexExchange, vertexPartition_common_left, vertexPartition_common_right,
      vertexBinding, bindingClass_common]

omit [Finite K] in
/-- Each continuation step stays on its actual continued binding.
(BHPW l.458–487, 597–627). -/
theorem vertexBinding_bindingStep (a : ExternalVertex ι κ ⊕ (K ⊕ K)) :
    vertexBinding I J ι κ (vertexPartition ι κ (bindingStep I J ι κ a)) =
      vertexBinding I J ι κ (vertexPartition ι κ a) := by
  simp only [bindingStep, Equiv.trans_apply, Equiv.apply_symm_apply,
    vertexBinding_originalPairing, vertexBinding_exchange]

include hcommon in
/-- Continuing through the common web exchanges the initial and
terminal external orientations (BHPW Figure 1, l.478–487, 597–627). -/
theorem orientation_externalPairing (a : ExternalVertex ι κ) :
    externalOrientation I J ι κ (externalPairing I J ι κ a) =
      !externalOrientation I J ι κ a := by
  have h := (bindingStep I J ι κ).apply_inl_trace
    (Sum.elim (fun v => !externalOrientation I J ι κ v)
      (fun v => endpointOrientation I J (vertexPartition ι κ (.inr v))))
    (fun x => endpointOrientation I J (vertexPartition ι κ x))
    (orientation_bindingStep I J ι κ hcommon) (fun _ => rfl) a
  simpa only [externalPairing, orientation_partition_external, Sum.elim_inl] using h

/-- The other external endpoint lies on the same actual continued
binding component (BHPW l.458–487, 597–627). -/
theorem externalBinding_externalPairing (a : ExternalVertex ι κ) :
    externalBinding I J ι κ (externalPairing I J ι κ a) = externalBinding I J ι κ a := by
  have h := (bindingStep I J ι κ).apply_inl_trace
    (fun x => vertexBinding I J ι κ (vertexPartition ι κ x))
    (fun x => vertexBinding I J ι κ (vertexPartition ι κ x))
    (vertexBinding_bindingStep I J ι κ) (fun _ => rfl) a
  simpa only [externalPairing, binding_partition_external] using h

/-- External endpoints of one continued interval binding.
(BHPW l.458–487, 597–627). -/
abbrev EndpointFiber (c : OpenContinuedBinding I J ι κ) :=
  {a : ExternalVertex ι κ // externalBinding I J ι κ a = c.val}

omit [Finite K] in
/-- A continued interval has exactly two actual external endpoints
(BHPW l.458–487, 597–627). -/
theorem card_endpointFiber (c : OpenContinuedBinding I J ι κ) :
    Nat.card (EndpointFiber I J ι κ c) = 2 := c.property

include hcommon in
/-- Each continued interval has an initial and a terminal endpoint,
with the second boundary reflected (BHPW Figure 1, l.478–487, 597–627). -/
theorem externalOrientation_surjective (c : OpenContinuedBinding I J ι κ) :
    Function.Surjective (fun a : EndpointFiber I J ι κ c => externalOrientation I J ι κ a.val) := by
  have hn : Nonempty (EndpointFiber I J ι κ c) :=
    Finite.card_pos_iff.mp (by rw [card_endpointFiber]; decide)
  obtain ⟨a⟩ := hn
  intro b
  by_cases h : externalOrientation I J ι κ a.val = b
  · exact ⟨a, h⟩
  · refine ⟨⟨externalPairing I J ι κ a.val,
      (externalBinding_externalPairing I J ι κ a.val).trans a.property⟩, ?_⟩
    simp only [orientation_externalPairing I J ι κ hcommon]
    cases ht : externalOrientation I J ι κ a.val <;> cases b <;> simp_all

include hcommon in
/-- The endpoint orientation bijectively parametrizes the two external
endpoints of each continued interval (BHPW Figure 1, l.478–487, 597–627). -/
theorem externalOrientation_bijective (c : OpenContinuedBinding I J ι κ) :
    Function.Bijective (fun a : EndpointFiber I J ι κ c => externalOrientation I J ι κ a.val) :=
  (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨externalOrientation_surjective I J ι κ hcommon c,
      (card_endpointFiber I J ι κ c).trans (by simp)⟩

include hcommon in
/-- The initial and terminal endpoints of an actual continued interval
are uniquely determined by the reflected boundary orientations.
(BHPW l.458–487, 597–627). -/
def orientedEndpointEquiv (c : OpenContinuedBinding I J ι κ) :
    Bool ≃ EndpointFiber I J ι κ c :=
  (Equiv.ofBijective (fun a => externalOrientation I J ι κ a.val)
    (externalOrientation_bijective I J ι κ hcommon c)).symm

include hcommon in
/-- The chosen endpoint has the specified initial or terminal
orientation (BHPW Figure 1, l.478–487). -/
theorem orientation_orientedEndpointEquiv (c : OpenContinuedBinding I J ι κ) (b : Bool) :
    externalOrientation I J ι κ (orientedEndpointEquiv I J ι κ hcommon c b).val = b :=
  (Equiv.ofBijective (fun a : EndpointFiber I J ι κ c => externalOrientation I J ι κ a.val)
    (externalOrientation_bijective I J ι κ hcommon c)).apply_symm_apply b

/-- Any external endpoint belongs to an interval component, since it
cannot belong to a continued component with no external endpoints.
(BHPW l.458–487, 597–627). -/
def openBindingAt (a : ExternalVertex ι κ) : OpenContinuedBinding I J ι κ :=
  ⟨externalBinding I J ι κ a, by
    have hpos : 0 < externalEndpointCount I J ι κ (externalBinding I J ι κ a) :=
      Finite.card_pos_iff.mpr ⟨⟨a, rfl⟩⟩
    exact (externalEndpointCount_eq_two_iff I J ι κ _).mpr (Nat.ne_of_gt hpos)⟩

include hcommon in
/-- Every external vertex is exactly one oriented endpoint of an actual
continued interval. This supplies the full endpoint parametrization,
including intervals joining the two different external boundaries
(BHPW Figure 1, l.478–487, 597–627; F l.1213–1219). -/
def intervalEndpoints : OpenContinuedBinding I J ι κ × Bool ≃ ExternalVertex ι κ where
  toFun x := (orientedEndpointEquiv I J ι κ hcommon x.1 x.2).val
  invFun a := (openBindingAt I J ι κ a, externalOrientation I J ι κ a)
  left_inv x := Prod.ext (Subtype.ext (orientedEndpointEquiv I J ι κ hcommon x.1 x.2).property)
    (orientation_orientedEndpointEquiv I J ι κ hcommon x.1 x.2)
  right_inv a := congrArg Subtype.val
    ((Equiv.ofBijective (fun v : EndpointFiber I J ι κ (openBindingAt I J ι κ a) =>
      externalOrientation I J ι κ v.val)
      (externalOrientation_bijective I J ι κ hcommon
        (openBindingAt I J ι κ a))).symm_apply_apply ⟨a, rfl⟩)

include hcommon in
/-- Each parametrized endpoint lies on the specified continued binding.
(BHPW l.458–487, 597–627). -/
theorem binding_intervalEndpoints (c : OpenContinuedBinding I J ι κ) (b : Bool) :
    externalBinding I J ι κ (intervalEndpoints I J ι κ hcommon (c, b)) = c.val :=
  (orientedEndpointEquiv I J ι κ hcommon c b).property

include hcommon in
/-- The parametrization retains the actual initial or terminal
orientation (BHPW Figure 1, l.478–487). -/
theorem orientation_intervalEndpoints (c : OpenContinuedBinding I J ι κ) (b : Bool) :
    externalOrientation I J ι κ (intervalEndpoints I J ι κ hcommon (c, b)) = b :=
  orientation_orientedEndpointEquiv I J ι κ hcommon c b

include hcommon in
/-- Continuation exchanges the two parametrized endpoints of the same
actual interval (BHPW Figure 1, l.478–487, 597–627). -/
theorem externalPairing_intervalEndpoints (c : OpenContinuedBinding I J ι κ) (b : Bool) :
    externalPairing I J ι κ (intervalEndpoints I J ι κ hcommon (c, b)) =
      intervalEndpoints I J ι κ hcommon (c, !b) := by
  have hv : externalBinding I J ι κ
      (externalPairing I J ι κ (intervalEndpoints I J ι κ hcommon (c, b))) = c.val :=
    (externalBinding_externalPairing I J ι κ _).trans
      (binding_intervalEndpoints I J ι κ hcommon c b)
  have he : (⟨externalPairing I J ι κ (intervalEndpoints I J ι κ hcommon (c, b)), hv⟩ :
      EndpointFiber I J ι κ c) = orientedEndpointEquiv I J ι κ hcommon c (!b) :=
    (externalOrientation_bijective I J ι κ hcommon c).injective
      ((orientation_externalPairing I J ι κ hcommon _).trans
        ((congrArg Bool.not (orientation_intervalEndpoints I J ι κ hcommon c b)).trans
          (orientation_orientedEndpointEquiv I J ι κ hcommon c (!b)).symm))
  exact congrArg Subtype.val he

include hcommon in
/-- Continuing twice returns to the original external endpoint
(BHPW Figure 1, l.478–487, 597–627). -/
theorem externalPairing_externalPairing (a : ExternalVertex ι κ) :
    externalPairing I J ι κ (externalPairing I J ι κ a) = a := by
  obtain ⟨⟨c, b⟩, rfl⟩ := (intervalEndpoints I J ι κ hcommon).surjective a
  simp only [externalPairing_intervalEndpoints I J ι κ hcommon, Bool.not_not]

end ExoticS4.Gl2.Blanchet.BindingGluing
