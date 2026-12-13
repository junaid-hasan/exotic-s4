module

public import ExoticS4.Lib.Gl2.Blanchet.BlueGraphConnected

/-!
# Connected-component formula for blue regular-circle sewing

The contraction on each actual quotient component of the sewing graph
is the blue trace with the first Betti number of that component as handle
exponent (BHPW l.710–714, 728–747; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra

namespace FacetGraph

variable {A B E : Type} (f : E → A) (g : E → B)

/-- The source facet of a circle in one actual sewing component
(BHPW l.728–747). -/
def circleSource (K : Component f g) (e : Circle f g K) : Vertex f g K :=
  ⟨.inl (f e.val), e.property⟩

/-- The target facet of a circle in one actual sewing component
(BHPW l.728–747). -/
def circleTarget (K : Component f g) (e : Circle f g K) : Vertex f g K :=
  ⟨.inr (g e.val), (component_circle f g e.val).symm.trans e.property⟩

private theorem connected_identifications (K : Component f g)
    {x y : A ⊕ B} (h : Relation.EqvGen (Identification f g) x y) :
    ∀ (hx : component f g x = K) (hy : component f g y = K),
      Relation.EqvGen (BlueGraph.Identification (circleSource f g K) (circleTarget f g K))
        ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | rel x y h =>
    rintro hx hy
    obtain ⟨e, rfl, rfl⟩ := h
    exact .rel _ _ ⟨⟨e, hx⟩, rfl, Subtype.ext rfl⟩
  | refl x => exact fun _ _ => .refl _
  | symm x y _ ih => exact fun hx hy => .symm _ _ (ih hy hx)
  | trans x y z hxy _ ihxy ihyz =>
    exact fun hx hz => .trans _ _ _
      (ihxy hx ((Quot.eqvGen_sound hxy).symm.trans hx))
      (ihyz ((Quot.eqvGen_sound hxy).symm.trans hx) hz)

/-- The actual facets and circles in one quotient component form a
connected multigraph (BHPW l.728–747). -/
theorem circleGraph_connected (K : Component f g) :
    BlueGraph.Connected (circleSource f g K) (circleTarget f g K) :=
  fun x y => connected_identifications f g K
    (Quot.eqvGen_exact (x.property.trans y.property.symm)) x.property y.property

variable (R : Type*) [CommRing R]

open Classical in
private theorem prod_incidence_restrict {V D : Type} [Fintype D]
    (p : D → Prop) (q : D → V) (v : V) (z : D → Blue R)
    (hp : ∀ d, q d = v → p d) :
    (∏ d : {d // p d}, BlueGraph.incidence R (q d.val) v (z d.val)) =
      ∏ d, BlueGraph.incidence R (q d) v (z d) := by
  have h (d : {d // ¬p d}) : BlueGraph.incidence R (q d.val) v (z d.val) = 1 := by
    exact ite_eq_right (fun he => d.property (hp d.val he))
  simpa only [h, Finset.prod_const_one, mul_one] using
    Fintype.prod_subtype_mul_prod_subtype p (fun d => BlueGraph.incidence R (q d) v (z d))

open Classical in
private theorem incidence_subtype {V : Type} {p : V → Prop}
    (x y : Subtype p) (z : Blue R) :
    BlueGraph.incidence R x y z = BlueGraph.incidence R x.val y.val z := by
  simp only [BlueGraph.incidence, Subtype.ext_iff]

open Classical in
private theorem factors_component [Fintype E] (K : Component f g)
    (k : Circle f g K → Fin 2 × Fin 2) (v : Vertex f g K) :
    BlueGraph.factors R (circleSource f g K) (circleTarget f g K) k v =
      BlueGraph.factors R (Sum.inl ∘ f) (Sum.inr ∘ g) (extendIndices f g K k) v.val := by
  simp only [BlueGraph.factors, incidence_subtype, circleSource, circleTarget]
  refine congrArg₂ (· * ·) ?_ ?_
  · simpa only [extendIndices_apply, Function.comp_apply] using
      prod_incidence_restrict R (fun e => component f g (.inl (f e)) = K)
        (Sum.inl ∘ f) v.val (fun e => blueDual R (extendIndices f g K k e).1)
        (fun e he => (congrArg (component f g) he).trans v.property)
  · simpa only [extendIndices_apply, Function.comp_apply] using
      prod_incidence_restrict R (fun e => component f g (.inl (f e)) = K)
        (Sum.inr ∘ g) v.val (fun e => blueDual R (extendIndices f g K k e).2)
        (fun e he => (component_circle f g e).trans
          ((congrArg (component f g) he).trans v.property))

open Classical in
private theorem prod_incidence {V D : Type} [Fintype D]
    (q : D → V) (z : D → Blue R) (v : V) :
    (∏ d, BlueGraph.incidence R (q d) v (z d)) = ∏ d : {d // q d = v}, z d.val := by
  simp only [BlueGraph.incidence, ← Finset.prod_filter]
  exact Finset.prod_subtype _ (by simp) z

open Classical in
private theorem graph_vertexWeight [Fintype E]
    (a : A → Blue R) (b : B → Blue R) (k : E → Fin 2 × Fin 2) (v : A ⊕ B) :
    blueTrace R (Sum.elim a b v * BlueGraph.factors R (Sum.inl ∘ f) (Sum.inr ∘ g) k v) =
      blueVertexWeight f g R a b k v := by
  cases v <;> simp only [BlueGraph.factors, BlueGraph.incidence, Function.comp_apply,
    blueVertexWeight, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false,
    Finset.prod_const_one, mul_one, one_mul]
  · rename_i v
    congr 2
    simpa only [BlueGraph.incidence, Sum.inl.injEq] using
      prod_incidence R f (fun e => blueDual R (k e).1) v
  · rename_i v
    congr 2
    simpa only [BlueGraph.incidence, Sum.inr.injEq] using
      prod_incidence R g (fun e => blueDual R (k e).2) v

open Classical in
/-- The existing component contraction equals the independent contraction
on its actual facets and sewing circles (BHPW l.728–747). -/
theorem blueComponentContraction_eq_graph [Fintype A] [Fintype B] [Fintype E]
    (a : A → Blue R) (b : B → Blue R) (K : Component f g) :
    blueComponentContraction f g R a b K =
      BlueGraph.contraction R (circleSource f g K) (circleTarget f g K)
        (fun v => Sum.elim a b v.val) := by
  unfold blueComponentContraction BlueGraph.contraction
  simp only [BlueGraph.pairing]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun k _ => congrArg ((∏ e : Circle f g K,
    bluePair R (RankTwo.basis R (k e).1) (RankTwo.basis R (k e).2)) * ·) ?_
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [factors_component, graph_vertexWeight]

open Classical in
/-- The connected blue formula for any number of facets, including an
isolated facet. The handle exponent is the first Betti number of the
actual sewing multigraph (BHPW l.710–714, 728–747; F l.1213–1219). -/
theorem blueComponentContraction_eq_trace [Fintype A] [Fintype B] [Fintype E]
    (a : A → Blue R) (b : B → Blue R) (K : Component f g) :
    blueComponentContraction f g R a b K =
      blueTrace R ((∏ v : Vertex f g K, Sum.elim a b v.val) *
        blueHandle R ^ (Nat.card (Circle f g K) + 1 - Nat.card (Vertex f g K))) := by
  let : Nonempty (Vertex f g K) :=
    Quot.ind (β := fun K => Nonempty (Vertex f g K)) (fun v => ⟨⟨v, rfl⟩⟩) K
  rw [blueComponentContraction_eq_graph]
  simpa only [Nat.card_eq_fintype_card] using
    BlueGraph.contraction_connected R (circleSource f g K) (circleTarget f g K)
      (fun v => Sum.elim a b v.val) (circleGraph_connected f g K)

open Classical in
/-- The independent contraction of an arbitrary disconnected blue sewing
graph is the product of the connected surface traces. Isolated facets,
parallel circles and empty sewing families are all included
(BHPW l.710–714, 728–747; F l.1213–1219). -/
theorem blueContraction_eq_prod_traces [Fintype A] [Fintype B] [Fintype E]
    (a : A → Blue R) (b : B → Blue R) :
    blueContraction f g R a b = ∏ K : Component f g,
      blueTrace R ((∏ v : Vertex f g K, Sum.elim a b v.val) *
        blueHandle R ^ (Nat.card (Circle f g K) + 1 - Nat.card (Vertex f g K))) :=
  (blueContraction_eq_prod_components f g R a b).trans
    (Finset.prod_congr rfl fun K _ => blueComponentContraction_eq_trace f g R a b K)

end FacetGraph

namespace FacetSurface

open Classical in
/-- The independent blue sewing of arbitrary facet surfaces is the
product of the connected trace formulas on the actual sewn components.
Every external boundary index, original genus and dot is retained in
the original vertex decorations (BHPW l.710–714, 728–747; F l.1213–1219). -/
theorem sewBlueCircles_eq_prod_traces {B C E : Type}
    [Fintype B] [Fintype C] [Fintype E]
    (S : FacetSurface (B ⊕ E)) (T : FacetSurface (C ⊕ E))
    (R : Type*) [CommRing R] (dots : S.Component → ℕ) (dots' : T.Component → ℕ)
    (k : B ⊕ C → Fin 2) :
    sewBlueCircles R (S.blueState R dots) (T.blueState R dots') k =
      ∏ K : S.SewnComponent T,
        blueTrace R ((∏ v : {v // S.sewnComponent T v = K},
          Sum.elim
            (S.blueExternalDecoration R dots (fun b => k (.inl b)))
            (T.blueExternalDecoration R dots' (fun c => k (.inr c))) v.val) *
          blueHandle R ^ (S.sewingCircleCount T K + 1 - S.originalComponentCount T K)) :=
  (S.sewBlueCircles_eq_graphContraction T R dots dots' k).trans
    (FacetGraph.blueContraction_eq_prod_traces _ _ R _ _)

end FacetSurface

end ExoticS4.Gl2.Blanchet
