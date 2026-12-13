module

public import ExoticS4.Lib.Gl2.Blanchet.ClosedBindings
public import ExoticS4.Lib.Gl2.Blanchet.FacetGraph

/-!
# Binding continuation through a selected set of vertices

The common vertices need not form a closed web. The proof uses only their
injective occurrences in the original boundaries, so it also applies when
regular edges end at boundary points of the common web. This generalizes
`PartialBindings` without changing the graph or its component counts
(BHPW Figure 1, l.458–487, (2.18)–(2.19), l.597–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BindingGluing

variable {W V : BicoloredWeb.{0}} (I : BindingIntervals W) (J : BindingIntervals V)
  {K : Type} [Finite K] (ι : K ↪ W.Vertex) (κ : K ↪ V.Vertex)

/-- Identify original intervals exactly at the common vertices
(BHPW Figure 1, l.458–487). -/
def Identification (a b : I.Interval ⊕ J.Interval) : Prop :=
  ∃ v : K, a = .inl (I.intervalAt (ι v)) ∧ b = .inr (J.intervalAt (κ v))

/-- Actual connected binding curves, including intervals and circles
(BHPW Figure 1, l.458–487). -/
abbrev ContinuedBinding := Quot (Identification I J ι κ)

/-- Original vertices outside the common vertex set
(BHPW l.458–487, 597–620). -/
abbrev ExternalVertex :=
  {v : W.Vertex // v ∉ Set.range ι} ⊕ {v : V.Vertex // v ∉ Set.range κ}

/-- The actual continued binding at every external vertex
(BHPW Figure 1, l.458–487). -/
def externalBinding : ExternalVertex ι κ → ContinuedBinding I J ι κ :=
  Sum.elim (fun v => Quot.mk _ (.inl (I.intervalAt v.val)))
    (fun v => Quot.mk _ (.inr (J.intervalAt v.val)))

/-- The binding component of each original interval (BHPW l.458–487). -/
def bindingClass : I.Interval ⊕ J.Interval → ContinuedBinding I J ι κ :=
  Quot.mk _

omit [Finite K] in
/-- At a common vertex the original intervals continue into one another
(BHPW l.458–487, 597–627). -/
theorem bindingClass_common (v : K) :
    bindingClass I J ι κ (.inl (I.intervalAt (ι v))) =
      bindingClass I J ι κ (.inr (J.intervalAt (κ v))) :=
  Quot.sound ⟨v, rfl, rfl⟩

/-- Every original boundary vertex belongs to its actual continued
binding (BHPW l.458–487, 597–627). -/
def vertexBinding : W.Vertex ⊕ V.Vertex → ContinuedBinding I J ι κ :=
  Sum.elim (fun v => bindingClass I J ι κ (.inl (I.intervalAt v)))
    (fun v => bindingClass I J ι κ (.inr (J.intervalAt v)))

/-- All original endpoint occurrences, not just endpoints in the common
web, are retained (BHPW l.458–487, 597–627). -/
def bindingEndpoints : (I.Interval ⊕ J.Interval) × Bool ≃ W.Vertex ⊕ V.Vertex :=
  (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr I.endpoint J.endpoint)

omit [Finite K] in
/-- Endpoint reconstruction retains the attached binding component
(BHPW l.458–487, 597–627). -/
theorem vertexBinding_endpoint (x : (I.Interval ⊕ J.Interval) × Bool) :
    vertexBinding I J ι κ (bindingEndpoints I J x) = bindingClass I J ι κ x.1 := by
  rcases x with ⟨i | j, b⟩ <;>
    simp only [bindingEndpoints, Equiv.trans_apply, Equiv.sumProdDistrib_apply_left,
      Equiv.sumProdDistrib_apply_right,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, vertexBinding, Sum.elim_inl,
      Sum.elim_inr, BindingIntervals.intervalAt_endpoint]

/-- Original interval components in one continued binding (BHPW l.458–487). -/
def intervalComponentCount (c : ContinuedBinding I J ι κ) : ℕ :=
  Nat.card {i // bindingClass I J ι κ i = c}

/-- Common vertices traversed by one continued binding (BHPW l.458–487). -/
def commonVertexCount (c : ContinuedBinding I J ι κ) : ℕ :=
  Nat.card {v : K // bindingClass I J ι κ (.inl (I.intervalAt (ι v))) = c}

/-- External endpoints of one continued binding (BHPW l.458–487). -/
def externalEndpointCount (c : ContinuedBinding I J ι κ) : ℕ :=
  Nat.card {v // externalBinding I J ι κ v = c}

private def endpointFiberEquiv (c : ContinuedBinding I J ι κ) :
    {x : (I.Interval ⊕ J.Interval) × Bool // bindingClass I J ι κ x.1 = c} ≃
      {v // vertexBinding I J ι κ v = c} :=
  Equiv.subtypeEquiv (bindingEndpoints I J) (fun x => by rw [vertexBinding_endpoint])

omit [Finite K] in
/-- Each original interval contributes both of its endpoints to the
same continued binding (BHPW l.458–487, 597–627). -/
theorem originalEndpointCount (c : ContinuedBinding I J ι κ) :
    Nat.card {v // vertexBinding I J ι κ v = c} = 2 * intervalComponentCount I J ι κ c := by
  rw [intervalComponentCount, ← Nat.card_congr (endpointFiberEquiv I J ι κ c),
    Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (β := Bool)
      (p := fun i => bindingClass I J ι κ i = c)), Nat.card_prod,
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
theorem endpointCount_split (c : ContinuedBinding I J ι κ) :
    Nat.card {v // vertexBinding I J ι κ v = c} =
      externalEndpointCount I J ι κ c + 2 * commonVertexCount I J ι κ c := by
  have h := Nat.card_congr (Equiv.subtypeEquiv
    (Equiv.sumCongr (selectedPartition ι) (selectedPartition κ))
    (p := fun x => vertexBinding I J ι κ
      ((Equiv.sumCongr (selectedPartition ι) (selectedPartition κ)) x) = c)
    (q := fun v => vertexBinding I J ι κ v = c) (fun _ => Iff.rfl))
  simp only [card_subtype_sum, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    selectedPartition_left, selectedPartition_right, vertexBinding, Sum.elim_inl, Sum.elim_inr,
    ← bindingClass_common, externalEndpointCount, externalBinding, commonVertexCount] at h ⊢
  simp only [bindingClass] at h ⊢
  omega

/-- Connectedness bounds the number of original intervals by the
number of common vertices plus one. Parallel common vertices are
counted separately (BHPW l.458–487, 597–627). -/
theorem intervalComponentCount_le (c : ContinuedBinding I J ι κ) :
    intervalComponentCount I J ι κ c ≤ commonVertexCount I J ι κ c + 1 :=
  FacetGraph.card_vertex_le_card_circle_add_one
    (fun v : K => I.intervalAt (ι v))
    (fun v : K => J.intervalAt (κ v)) c

/-- External endpoints are the endpoints of original intervals not
used by common vertices, component by component
(BHPW l.458–487, 597–627). -/
theorem externalEndpointCount_add_common (c : ContinuedBinding I J ι κ) :
    externalEndpointCount I J ι κ c + 2 * commonVertexCount I J ι κ c =
      2 * intervalComponentCount I J ι κ c :=
  (endpointCount_split I J ι κ c).symm.trans (originalEndpointCount I J ι κ c)

/-- In the general partial-boundary case each binding component is
closed or has exactly two external endpoints. This is proved without
a genus condition, without restricting bindings to the common web,
and without assuming the two prefoams coincide
(BHPW l.458–487, 597–627; F l.1213–1219). -/
theorem externalEndpointCount_eq_zero_or_two (c : ContinuedBinding I J ι κ) :
    externalEndpointCount I J ι κ c = 0 ∨ externalEndpointCount I J ι κ c = 2 := by
  have h := externalEndpointCount_add_common I J ι κ c
  have hle := intervalComponentCount_le I J ι κ c
  omega

/-- Continued bindings that close to circles under partial composition
(BHPW l.458–487, 597–627). -/
abbrev ClosedContinuedBinding :=
  {c : ContinuedBinding I J ι κ // externalEndpointCount I J ι κ c = 0}

/-- Continued bindings retaining two external endpoints
(BHPW l.458–487, 597–627). -/
abbrev OpenContinuedBinding :=
  {c : ContinuedBinding I J ι κ // externalEndpointCount I J ι κ c = 2}

/-- A continued binding has two external endpoints precisely when it
is not closed (BHPW l.458–487, 597–627). -/
theorem externalEndpointCount_eq_two_iff (c : ContinuedBinding I J ι κ) :
    externalEndpointCount I J ι κ c = 2 ↔ ¬externalEndpointCount I J ι κ c = 0 := by
  have h := externalEndpointCount_eq_zero_or_two I J ι κ c
  omega

open Classical in
/-- The computed continued bindings split into circles and intervals,
without any supplied classification hypothesis. This includes intervals
joining the two different external boundaries
(BHPW l.458–487, 597–627; F l.1213–1219). -/
def continuedBindingPartition : ClosedContinuedBinding I J ι κ ⊕ OpenContinuedBinding I J ι κ ≃
    ContinuedBinding I J ι κ :=
  (Equiv.sumCongr (Equiv.refl _)
    (Equiv.subtypeEquivRight (externalEndpointCount_eq_two_iff I J ι κ))).trans
      (Equiv.sumCompl (fun c => externalEndpointCount I J ι κ c = 0))

end ExoticS4.Gl2.Blanchet.BindingGluing
