module

public import ExoticS4.Lib.Gl2.Blanchet.PartialComposition
public import ExoticS4.Lib.Gl2.Blanchet.BindingGluing

/-!
# External endpoints of partially composed bindings

Bindings may connect common and external boundary vertices. Under partial
gluing each continued binding has either zero or two external endpoints.
We prove this for arbitrary distinct prefoams, without a genus condition
or a restriction on their binding intervals (BHPW l.458–487, 597–627;
F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialComposition

variable {W V U : BicoloredWeb.{0}} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)

/-- Continued binding components form a finite type (BHPW l.458–487). -/
local instance partialContinuedBindingFintype
    : Fintype (ContinuedBinding F G ι κ) := Fintype.ofFinite _
/-- The two sets of original intervals are finite (BHPW l.458–487). -/
local instance partialOriginalIntervalFintype
    : Fintype (F.intervals.Interval ⊕ G.intervals.Interval) := Fintype.ofFinite _

/-- The binding component of each original interval (BHPW l.458–487). -/
def bindingClass : F.intervals.Interval ⊕ G.intervals.Interval → ContinuedBinding F G ι κ :=
  Quot.mk _

/-- At a common vertex the original intervals continue into one another
(BHPW l.458–487, 597–627). -/
theorem bindingClass_common (v : W.Vertex) :
    bindingClass F G ι κ (.inl (F.intervals.intervalAt (ι.vertex v))) =
      bindingClass F G ι κ (.inr (G.intervals.intervalAt (κ.vertex v))) :=
  BindingGluing.bindingClass_common F.intervals G.intervals ι.vertex κ.vertex v

/-- Every original boundary vertex belongs to its actual continued
binding (BHPW l.458–487, 597–627). -/
def vertexBinding : V.Vertex ⊕ U.Vertex → ContinuedBinding F G ι κ :=
  Sum.elim (fun v => bindingClass F G ι κ (.inl (F.intervals.intervalAt v)))
    (fun v => bindingClass F G ι κ (.inr (G.intervals.intervalAt v)))

/-- All original endpoint occurrences, not just endpoints in the common
web, are retained (BHPW l.458–487, 597–627). -/
def bindingEndpoints : (F.intervals.Interval ⊕ G.intervals.Interval) × Bool ≃ V.Vertex ⊕ U.Vertex :=
  (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr F.intervals.endpoint G.intervals.endpoint)

/-- Endpoint reconstruction retains the attached binding component
(BHPW l.458–487, 597–627). -/
theorem vertexBinding_endpoint (x : (F.intervals.Interval ⊕ G.intervals.Interval) × Bool) :
    vertexBinding F G ι κ (bindingEndpoints F G x) = bindingClass F G ι κ x.1 :=
  BindingGluing.vertexBinding_endpoint F.intervals G.intervals ι.vertex κ.vertex x

/-- Original interval components in one continued binding (BHPW l.458–487). -/
def intervalComponentCount (c : ContinuedBinding F G ι κ) : ℕ :=
  Nat.card {i // bindingClass F G ι κ i = c}

/-- Common vertices traversed by one continued binding (BHPW l.458–487). -/
def commonVertexCount (c : ContinuedBinding F G ι κ) : ℕ :=
  Nat.card {v : W.Vertex // bindingClass F G ι κ (.inl (F.intervals.intervalAt (ι.vertex v))) = c}

/-- External endpoints of one continued binding (BHPW l.458–487). -/
def externalEndpointCount (c : ContinuedBinding F G ι κ) : ℕ :=
  Nat.card {v // externalBinding F G ι κ v = c}

/-- Each original interval contributes both of its endpoints to the
same continued binding (BHPW l.458–487, 597–627). -/
theorem originalEndpointCount (c : ContinuedBinding F G ι κ) :
    Nat.card {v // vertexBinding F G ι κ v = c} = 2 * intervalComponentCount F G ι κ c :=
  BindingGluing.originalEndpointCount F.intervals G.intervals ι.vertex κ.vertex c

/-- Each selected vertex uses two original endpoints; all other
original endpoints stay on the external boundary
(BHPW l.458–487, 597–627). -/
theorem endpointCount_split (c : ContinuedBinding F G ι κ) :
    Nat.card {v // vertexBinding F G ι κ v = c} =
      externalEndpointCount F G ι κ c + 2 * commonVertexCount F G ι κ c :=
  BindingGluing.endpointCount_split F.intervals G.intervals ι.vertex κ.vertex c

/-- Connectedness bounds the number of original intervals by the
number of common vertices plus one. Parallel common vertices are
counted separately (BHPW l.458–487, 597–627). -/
theorem intervalComponentCount_le (c : ContinuedBinding F G ι κ) :
    intervalComponentCount F G ι κ c ≤ commonVertexCount F G ι κ c + 1 :=
  BindingGluing.intervalComponentCount_le F.intervals G.intervals ι.vertex κ.vertex c

/-- External endpoints are the endpoints of original intervals not
used by common vertices, component by component
(BHPW l.458–487, 597–627). -/
theorem externalEndpointCount_add_common (c : ContinuedBinding F G ι κ) :
    externalEndpointCount F G ι κ c + 2 * commonVertexCount F G ι κ c =
      2 * intervalComponentCount F G ι κ c :=
  BindingGluing.externalEndpointCount_add_common F.intervals G.intervals ι.vertex κ.vertex c

/-- In the general partial-boundary case each binding component is
closed or has exactly two external endpoints. This is proved without
a genus condition, without restricting bindings to the common web,
and without assuming the two prefoams coincide
(BHPW l.458–487, 597–627; F l.1213–1219). -/
theorem externalEndpointCount_eq_zero_or_two (c : ContinuedBinding F G ι κ) :
    externalEndpointCount F G ι κ c = 0 ∨ externalEndpointCount F G ι κ c = 2 :=
  BindingGluing.externalEndpointCount_eq_zero_or_two F.intervals G.intervals ι.vertex κ.vertex c

/-- Continued bindings that close to circles under partial composition
(BHPW l.458–487, 597–627). -/
abbrev ClosedContinuedBinding :=
  {c : ContinuedBinding F G ι κ // externalEndpointCount F G ι κ c = 0}

/-- Continued bindings retaining two external endpoints
(BHPW l.458–487, 597–627). -/
abbrev OpenContinuedBinding :=
  {c : ContinuedBinding F G ι κ // externalEndpointCount F G ι κ c = 2}

/-- A continued binding has two external endpoints precisely when it
is not closed (BHPW l.458–487, 597–627). -/
theorem externalEndpointCount_eq_two_iff (c : ContinuedBinding F G ι κ) :
    externalEndpointCount F G ι κ c = 2 ↔ ¬externalEndpointCount F G ι κ c = 0 := by
  have h := externalEndpointCount_eq_zero_or_two F G ι κ c
  omega

open Classical in
/-- The computed continued bindings split into circles and intervals,
without any supplied classification hypothesis. This includes intervals
joining the two different external boundaries
(BHPW l.458–487, 597–627; F l.1213–1219). -/
def continuedBindingPartition : ClosedContinuedBinding F G ι κ ⊕ OpenContinuedBinding F G ι κ ≃
    ContinuedBinding F G ι κ :=
  (Equiv.sumCongr (Equiv.refl _)
    (Equiv.subtypeEquivRight (externalEndpointCount_eq_two_iff F G ι κ))).trans
      (Equiv.sumCompl (fun c => externalEndpointCount F G ι κ c = 0))

/-- All circular bindings of the partial composite, including the two
sets of old circles and precisely the newly closed components
(BHPW l.458–487, 597–627, 728–740). -/
abbrev CompositeBindingCircle :=
  F.BindingCircle ⊕ (G.BindingCircle ⊕ ClosedContinuedBinding F G ι κ)

/-- Separate the actual circular and interval bindings while retaining
every original component and its existing ordered attachments
(BHPW Figure 1, l.478–487, 597–627). -/
def bindingPartition : CompositeBindingCircle F G ι κ ⊕ OpenContinuedBinding F G ι κ ≃
    Binding F G ι κ :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumAssoc _ _ _).trans
      (Equiv.sumCongr (Equiv.refl _) (continuedBindingPartition F G ι κ))))

end ExoticS4.Gl2.Blanchet.PartialComposition
