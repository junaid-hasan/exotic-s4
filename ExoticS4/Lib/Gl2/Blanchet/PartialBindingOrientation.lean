module

public import ExoticS4.Lib.Gl2.Blanchet.PartialBindings
public import ExoticS4.Lib.Gl2.Blanchet.BindingGluingOrientation

/-!
# Oriented external endpoints after partial foam composition

The common boundary occurrences have opposite induced orientations.
The external binding orientations of both inputs are retained.
Continuation through common vertices is a finite trace. It preserves the
continued binding component and exchanges initial and terminal external
endpoints (BHPW Figure 1, l.458–487, 597–627; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)

/-- Common vertices have opposite induced endpoint orientations (BHPW l.458–487, 597–627). -/
theorem terminalAt_common (v : W.Vertex) :
    F.intervals.terminalAt (ι.vertex v) = !G.intervals.terminalAt (κ.vertex v) := by
  rw [F.intervals.terminalAt_eq_orientation, G.intervals.terminalAt_eq_orientation,
    ι.map_ends, κ.map_ends]
  exact (Bool.not_not _).symm

/-- The second common endpoint has the opposite induced direction
(BHPW l.601–603). -/
theorem terminalAt_common_right (v : W.Vertex) :
    G.intervals.terminalAt (κ.vertex v) = !F.intervals.terminalAt (ι.vertex v) := by
  simpa only [Bool.not_not] using (congrArg Bool.not (terminalAt_common F G ι κ v)).symm

open Classical in
/-- Separate a selected finite boundary subset from its complement.
(BHPW l.458–487, 597–627). -/
def complementPartition {A B : Type} (e : A ↪ B) :
    {b : B // b ∉ Set.range e} ⊕ A ≃ B :=
  BindingGluing.complementPartition e

/-- Reorder the external vertices and the two occurrences of the common
vertices into the two original boundaries (BHPW l.458–487, 597–627). -/
def vertexPartition : ExternalVertex ι κ ⊕ (W.Vertex ⊕ W.Vertex) ≃ V.Vertex ⊕ U.Vertex :=
  BindingGluing.vertexPartition ι.vertex κ.vertex

/-- The original binding orientation on the first boundary and the
original orientation on the second boundary (BHPW l.458–487, 597–627). -/
def endpointOrientation : V.Vertex ⊕ U.Vertex → Bool :=
  BindingGluing.endpointOrientation F.intervals G.intervals

/-- The orientation of each retained external vertex.
(BHPW l.458–487, 597–627). -/
def externalOrientation : ExternalVertex ι κ → Bool :=
  Sum.elim (fun v => F.intervals.terminalAt v.val)
    (fun v => G.intervals.terminalAt v.val)

/-- Follow the original binding interval on either boundary.
(BHPW l.458–487, 597–627). -/
def originalPairing : Equiv.Perm (V.Vertex ⊕ U.Vertex) :=
  BindingGluing.originalPairing F.intervals G.intervals

/-- Following an original binding reverses its endpoint orientation,
on either input (BHPW Figure 1, l.478–487). -/
theorem orientation_originalPairing (a : V.Vertex ⊕ U.Vertex) :
    endpointOrientation F G (originalPairing F G a) = !endpointOrientation F G a :=
  BindingGluing.orientation_originalPairing F.intervals G.intervals a

/-- Original binding intervals preserve their continued binding
component (BHPW l.458–487, 597–627). -/
theorem vertexBinding_originalPairing (a : V.Vertex ⊕ U.Vertex) :
    vertexBinding F G ι κ (originalPairing F G a) = vertexBinding F G ι κ a :=
  BindingGluing.vertexBinding_originalPairing F.intervals G.intervals ι.vertex κ.vertex a

/-- An external vertex retains its original occurrence in the two
boundary vertex sets.
(BHPW l.458–487, 597–627). -/
theorem vertexPartition_external (a : ExternalVertex ι κ) :
    vertexPartition ι κ (.inl a) = Sum.map Subtype.val Subtype.val a :=
  BindingGluing.vertexPartition_external ι.vertex κ.vertex a

/-- The first occurrence of a common vertex lies on the first boundary.
(BHPW l.458–487, 597–627). -/
theorem vertexPartition_common_left (v : W.Vertex) :
    vertexPartition ι κ (.inr (.inl v)) = .inl (ι.vertex v) :=
  BindingGluing.vertexPartition_common_left ι.vertex κ.vertex v

/-- The second occurrence lies on the second boundary.
(BHPW l.458–487, 597–627). -/
theorem vertexPartition_common_right (v : W.Vertex) :
    vertexPartition ι κ (.inr (.inr v)) = .inr (κ.vertex v) :=
  BindingGluing.vertexPartition_common_right ι.vertex κ.vertex v

/-- Exchange the common vertex occurrences and fix external vertices.
(BHPW l.458–487, 597–627). -/
def vertexExchange : Equiv.Perm (ExternalVertex ι κ ⊕ (W.Vertex ⊕ W.Vertex)) :=
  BindingGluing.vertexExchange ι.vertex κ.vertex

/-- One continuation step crosses a common vertex, if present, and
then follows the next original interval (BHPW l.458–487, 597–627). -/
def bindingStep : ExternalVertex ι κ ⊕ (W.Vertex ⊕ W.Vertex) ≃
    ExternalVertex ι κ ⊕ (W.Vertex ⊕ W.Vertex) :=
  BindingGluing.bindingStep F.intervals G.intervals ι.vertex κ.vertex

/-- Continue until the next external endpoint. Finiteness of the common
vertex set proves that every path from an external endpoint exits
(BHPW l.458–487, 597–627). -/
def externalPairing : Equiv.Perm (ExternalVertex ι κ) :=
  BindingGluing.externalPairing F.intervals G.intervals ι.vertex κ.vertex

/-- The orientation induced at external vertices agrees with its
original boundary orientation.
(BHPW l.458–487, 597–627). -/
theorem orientation_partition_external (a : ExternalVertex ι κ) :
    endpointOrientation F G (vertexPartition ι κ (.inl a)) = externalOrientation F G ι κ a :=
  BindingGluing.orientation_partition_external F.intervals G.intervals ι.vertex κ.vertex a

/-- The component of an external endpoint is its existing continued
binding component.
(BHPW l.458–487, 597–627). -/
theorem binding_partition_external (a : ExternalVertex ι κ) :
    vertexBinding F G ι κ (vertexPartition ι κ (.inl a)) = externalBinding F G ι κ a :=
  BindingGluing.binding_partition_external F.intervals G.intervals ι.vertex κ.vertex a

/-- After the common-vertex exchange, following an interval reverses
the orientation only at an external starting endpoint.
(BHPW l.458–487, 597–627). -/
theorem orientation_bindingStep (a : ExternalVertex ι κ ⊕ (W.Vertex ⊕ W.Vertex)) :
    endpointOrientation F G (vertexPartition ι κ (bindingStep F G ι κ a)) =
      Sum.elim (fun v => !externalOrientation F G ι κ v)
        (fun v => endpointOrientation F G (vertexPartition ι κ (.inr v))) a :=
  BindingGluing.orientation_bindingStep F.intervals G.intervals ι.vertex κ.vertex
    (terminalAt_common F G ι κ) a

/-- The common-vertex exchange preserves the continued binding
component, including intervals meeting the external boundary.
(BHPW l.458–487, 597–627). -/
theorem vertexBinding_exchange (a : ExternalVertex ι κ ⊕ (W.Vertex ⊕ W.Vertex)) :
    vertexBinding F G ι κ (vertexPartition ι κ (vertexExchange ι κ a)) =
      vertexBinding F G ι κ (vertexPartition ι κ a) :=
  BindingGluing.vertexBinding_exchange F.intervals G.intervals ι.vertex κ.vertex a

/-- Each continuation step stays on its actual continued binding.
(BHPW l.458–487, 597–627). -/
theorem vertexBinding_bindingStep (a : ExternalVertex ι κ ⊕ (W.Vertex ⊕ W.Vertex)) :
    vertexBinding F G ι κ (vertexPartition ι κ (bindingStep F G ι κ a)) =
      vertexBinding F G ι κ (vertexPartition ι κ a) :=
  BindingGluing.vertexBinding_bindingStep F.intervals G.intervals ι.vertex κ.vertex a

/-- Continuing through the common web exchanges the initial and
terminal external orientations (BHPW Figure 1, l.478–487, 597–627). -/
theorem orientation_externalPairing (a : ExternalVertex ι κ) :
    externalOrientation F G ι κ (externalPairing F G ι κ a) =
      !externalOrientation F G ι κ a :=
  BindingGluing.orientation_externalPairing F.intervals G.intervals ι.vertex κ.vertex
    (terminalAt_common F G ι κ) a

/-- The other external endpoint lies on the same actual continued
binding component (BHPW l.458–487, 597–627). -/
theorem externalBinding_externalPairing (a : ExternalVertex ι κ) :
    externalBinding F G ι κ (externalPairing F G ι κ a) = externalBinding F G ι κ a :=
  BindingGluing.externalBinding_externalPairing F.intervals G.intervals ι.vertex κ.vertex a

/-- External endpoints of one continued interval binding.
(BHPW l.458–487, 597–627). -/
abbrev EndpointFiber (c : OpenContinuedBinding F G ι κ) :=
  BindingGluing.EndpointFiber F.intervals G.intervals ι.vertex κ.vertex c

/-- A continued interval has exactly two actual external endpoints
(BHPW l.458–487, 597–627). -/
theorem card_endpointFiber (c : OpenContinuedBinding F G ι κ) :
    Nat.card (EndpointFiber F G ι κ c) = 2 :=
  BindingGluing.card_endpointFiber F.intervals G.intervals ι.vertex κ.vertex c

/-- Each continued interval has an initial and a terminal endpoint,
with both original boundary orientations retained (BHPW Figure 1, l.478–487, 597–627). -/
theorem externalOrientation_surjective (c : OpenContinuedBinding F G ι κ) :
    Function.Surjective (fun a : EndpointFiber F G ι κ c => externalOrientation F G ι κ a.val) :=
  BindingGluing.externalOrientation_surjective F.intervals G.intervals ι.vertex κ.vertex
    (terminalAt_common F G ι κ) c

/-- The endpoint orientation bijectively parametrizes the two external
endpoints of each continued interval (BHPW Figure 1, l.478–487, 597–627). -/
theorem externalOrientation_bijective (c : OpenContinuedBinding F G ι κ) :
    Function.Bijective (fun a : EndpointFiber F G ι κ c => externalOrientation F G ι κ a.val) :=
  BindingGluing.externalOrientation_bijective F.intervals G.intervals ι.vertex κ.vertex
    (terminalAt_common F G ι κ) c

/-- The initial and terminal endpoints of an actual continued interval
are uniquely determined by the original boundary orientations.
(BHPW l.458–487, 597–627). -/
def orientedEndpointEquiv (c : OpenContinuedBinding F G ι κ) :
    Bool ≃ EndpointFiber F G ι κ c :=
  BindingGluing.orientedEndpointEquiv F.intervals G.intervals ι.vertex κ.vertex
    (terminalAt_common F G ι κ) c

/-- The chosen endpoint has the specified initial or terminal
orientation (BHPW Figure 1, l.478–487). -/
theorem orientation_orientedEndpointEquiv (c : OpenContinuedBinding F G ι κ) (b : Bool) :
    externalOrientation F G ι κ (orientedEndpointEquiv F G ι κ c b).val = b :=
  BindingGluing.orientation_orientedEndpointEquiv F.intervals G.intervals ι.vertex κ.vertex
    (terminalAt_common F G ι κ) c b

/-- Any external endpoint belongs to an interval component, since it
cannot belong to a continued component with no external endpoints.
(BHPW l.458–487, 597–627). -/
def openBindingAt (a : ExternalVertex ι κ) : OpenContinuedBinding F G ι κ :=
  ⟨externalBinding F G ι κ a,
    (BindingGluing.openBindingAt F.intervals G.intervals ι.vertex κ.vertex a).property⟩

/-- Every external vertex is exactly one oriented endpoint of an actual
continued interval. This supplies the full endpoint parametrization,
including intervals joining the two different external boundaries
(BHPW Figure 1, l.478–487, 597–627; F l.1213–1219). -/
def intervalEndpoints : OpenContinuedBinding F G ι κ × Bool ≃ ExternalVertex ι κ :=
  BindingGluing.intervalEndpoints F.intervals G.intervals ι.vertex κ.vertex
    (terminalAt_common F G ι κ)

/-- Each parametrized endpoint lies on the specified continued binding.
(BHPW l.458–487, 597–627). -/
theorem binding_intervalEndpoints (c : OpenContinuedBinding F G ι κ) (b : Bool) :
    externalBinding F G ι κ (intervalEndpoints F G ι κ (c, b)) = c.val :=
  BindingGluing.binding_intervalEndpoints F.intervals G.intervals ι.vertex κ.vertex
    (terminalAt_common F G ι κ) c b

/-- The parametrization retains the actual initial or terminal
orientation (BHPW Figure 1, l.478–487). -/
theorem orientation_intervalEndpoints (c : OpenContinuedBinding F G ι κ) (b : Bool) :
    externalOrientation F G ι κ (intervalEndpoints F G ι κ (c, b)) = b :=
  BindingGluing.orientation_intervalEndpoints F.intervals G.intervals ι.vertex κ.vertex
    (terminalAt_common F G ι κ) c b

/-- Continuation exchanges the two parametrized endpoints of the same
actual interval (BHPW Figure 1, l.478–487, 597–627). -/
theorem externalPairing_intervalEndpoints (c : OpenContinuedBinding F G ι κ) (b : Bool) :
    externalPairing F G ι κ (intervalEndpoints F G ι κ (c, b)) =
      intervalEndpoints F G ι κ (c, !b) :=
  BindingGluing.externalPairing_intervalEndpoints F.intervals G.intervals ι.vertex κ.vertex
    (terminalAt_common F G ι κ) c b

/-- Continuing twice returns to the original external endpoint
(BHPW Figure 1, l.478–487, 597–627). -/
theorem externalPairing_externalPairing (a : ExternalVertex ι κ) :
    externalPairing F G ι κ (externalPairing F G ι κ a) = a :=
  BindingGluing.externalPairing_externalPairing F.intervals G.intervals ι.vertex κ.vertex
    (terminalAt_common F G ι κ) a

end PartialComposition

end ExoticS4.Gl2.Blanchet
