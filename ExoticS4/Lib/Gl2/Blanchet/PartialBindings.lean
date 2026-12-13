module

public import ExoticS4.Lib.Gl2.Blanchet.PartialComposition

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
  (ι : W.Embedding V) (κ : W.Embedding U)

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
  Quot.sound ⟨v, rfl, rfl⟩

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
    vertexBinding F G ι κ (bindingEndpoints F G x) = bindingClass F G ι κ x.1 := by
  rcases x with ⟨i | j, b⟩ <;>
    simp only [bindingEndpoints, Equiv.trans_apply, Equiv.sumProdDistrib_apply_left,
      Equiv.sumProdDistrib_apply_right,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, vertexBinding, Sum.elim_inl,
      Sum.elim_inr, BindingIntervals.intervalAt_endpoint]

/-- Original interval components in one continued binding (BHPW l.458–487). -/
def intervalComponentCount (c : ContinuedBinding F G ι κ) : ℕ :=
  Nat.card {i // bindingClass F G ι κ i = c}

/-- Common vertices traversed by one continued binding (BHPW l.458–487). -/
def commonVertexCount (c : ContinuedBinding F G ι κ) : ℕ :=
  Nat.card {v : W.Vertex // bindingClass F G ι κ (.inl (F.intervals.intervalAt (ι.vertex v))) = c}

/-- External endpoints of one continued binding (BHPW l.458–487). -/
def externalEndpointCount (c : ContinuedBinding F G ι κ) : ℕ :=
  Nat.card {v // externalBinding F G ι κ v = c}

private def endpointFiberEquiv (c : ContinuedBinding F G ι κ) :
    {x : (F.intervals.Interval ⊕ G.intervals.Interval) × Bool // bindingClass F G ι κ x.1 = c} ≃
      {v // vertexBinding F G ι κ v = c} :=
  Equiv.subtypeEquiv (bindingEndpoints F G) (fun x => by rw [vertexBinding_endpoint])

/-- Each original interval contributes both of its endpoints to the
same continued binding (BHPW l.458–487, 597–627). -/
theorem originalEndpointCount (c : ContinuedBinding F G ι κ) :
    Nat.card {v // vertexBinding F G ι κ v = c} = 2 * intervalComponentCount F G ι κ c := by
  rw [intervalComponentCount, ← Nat.card_congr (endpointFiberEquiv F G ι κ c),
    Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (β := Bool)
      (p := fun i => bindingClass F G ι κ i = c)), Nat.card_prod,
    (show Nat.card Bool = 2 by simp), Nat.mul_comm]

open Classical in
private def selectedPartition {A B : Type} (e : A ↪ B) :
    A ⊕ {b : B // b ∉ Set.range e} ≃ B :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun b => b ∈ Set.range e))

private theorem selectedPartition_left {A B : Type} (e : A ↪ B) (a : A) :
    selectedPartition e (.inl a) = e a := rfl

private theorem selectedPartition_right {A B : Type} (e : A ↪ B)
    (b : {b : B // b ∉ Set.range e}) : selectedPartition e (.inr b) = b.val := rfl

private theorem card_subtype_sum {A B : Type} [Finite A] [Finite B] (p : A ⊕ B → Prop) :
    Nat.card {x // p x} = Nat.card {a // p (.inl a)} + Nat.card {b // p (.inr b)} :=
  (Nat.card_congr Equiv.subtypeSum).trans Nat.card_sum

/-- Each selected vertex uses two original endpoints; all other
original endpoints stay on the external boundary
(BHPW l.458–487, 597–627). -/
theorem endpointCount_split (c : ContinuedBinding F G ι κ) :
    Nat.card {v // vertexBinding F G ι κ v = c} =
      externalEndpointCount F G ι κ c + 2 * commonVertexCount F G ι κ c := by
  have h := Nat.card_congr (Equiv.subtypeEquiv
    (Equiv.sumCongr (selectedPartition ι.vertex) (selectedPartition κ.vertex))
    (p := fun x => vertexBinding F G ι κ
      ((Equiv.sumCongr (selectedPartition ι.vertex) (selectedPartition κ.vertex)) x) = c)
    (q := fun v => vertexBinding F G ι κ v = c) (fun _ => Iff.rfl))
  simp only [card_subtype_sum, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    selectedPartition_left, selectedPartition_right, vertexBinding, Sum.elim_inl, Sum.elim_inr,
    ← bindingClass_common, externalEndpointCount, externalBinding, commonVertexCount] at h ⊢
  simp only [bindingClass] at h ⊢
  omega

/-- Connectedness bounds the number of original intervals by the
number of common vertices plus one. Parallel common vertices are
counted separately (BHPW l.458–487, 597–627). -/
theorem intervalComponentCount_le (c : ContinuedBinding F G ι κ) :
    intervalComponentCount F G ι κ c ≤ commonVertexCount F G ι κ c + 1 :=
  FacetGraph.card_vertex_le_card_circle_add_one
    (fun v : W.Vertex => F.intervals.intervalAt (ι.vertex v))
    (fun v : W.Vertex => G.intervals.intervalAt (κ.vertex v)) c

/-- External endpoints are the endpoints of original intervals not
used by common vertices, component by component
(BHPW l.458–487, 597–627). -/
theorem externalEndpointCount_add_common (c : ContinuedBinding F G ι κ) :
    externalEndpointCount F G ι κ c + 2 * commonVertexCount F G ι κ c =
      2 * intervalComponentCount F G ι κ c :=
  (endpointCount_split F G ι κ c).symm.trans (originalEndpointCount F G ι κ c)

/-- In the general partial-boundary case each binding component is
closed or has exactly two external endpoints. This is proved without
a genus condition, without restricting bindings to the common web,
and without assuming the two prefoams coincide
(BHPW l.458–487, 597–627; F l.1213–1219). -/
theorem externalEndpointCount_eq_zero_or_two (c : ContinuedBinding F G ι κ) :
    externalEndpointCount F G ι κ c = 0 ∨ externalEndpointCount F G ι κ c = 2 := by
  have h := externalEndpointCount_add_common F G ι κ c
  have hle := intervalComponentCount_le F G ι κ c
  omega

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
