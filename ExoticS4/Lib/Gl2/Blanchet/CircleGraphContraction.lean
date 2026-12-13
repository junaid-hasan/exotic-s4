module

public import ExoticS4.Lib.Gl2.Blanchet.DisconnectedCircleSewing

/-!
# Decomposition of the blue sewing contraction by connected components

The independent Frobenius contraction of a finite sewing multigraph factors
as the product of contractions of its actual connected components. Isolated
facets contribute their traces. All remaining boundary factors, dots and
genera can be included in the vertex decorations
(BHPW l.710–714, 728–747; F l.1213–1219).

This decomposition does not compute the contraction of a connected graph
with more than two vertices. In particular it does not yet identify the
blue contraction with `FacetSurface.sew` for every sewing graph.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra

namespace FacetGraph

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  (f : E → A) (g : E → B)

instance componentFintype : Fintype (Component f g) := Fintype.ofFinite _

omit [Fintype A] [Fintype B] [Fintype E] in
open Classical in
/-- Extend basis indices from the circles of one connected sewing
component. The indices outside that component will never enter its vertex
traces (BHPW l.728–747; F l.1213–1219). -/
def extendIndices (K : Component f g) (k : Circle f g K → Fin 2 × Fin 2)
    (e : E) : Fin 2 × Fin 2 :=
  if h : component f g (.inl (f e)) = K then k ⟨e, h⟩ else (0, 0)

omit [Fintype A] [Fintype B] [Fintype E] in
/-- Indices on the component being evaluated are unchanged by extension
(BHPW l.728–747). -/
@[simp] theorem extendIndices_apply (K : Component f g)
    (k : Circle f g K → Fin 2 × Fin 2) (e : Circle f g K) :
    extendIndices f g K k e.val = k e := by
  classical
  simp [extendIndices, e.property]

variable (R : Type*) [CommRing R]

omit [Fintype A] [Fintype B] in
open Classical in
/-- The trace at one original blue facet, with arbitrary remaining
multiplicative decoration. Circle incidences are retained separately,
including parallel circles (BHPW l.728–747; F l.1213–1219). -/
def blueVertexWeight (a : A → Blue R) (b : B → Blue R)
    (k : E → Fin 2 × Fin 2) : A ⊕ B → Coeff R :=
  Sum.elim
    (fun v => blueTrace R (a v * ∏ e : {e // f e = v}, blueDual R (k e.val).1))
    (fun v => blueTrace R (b v * ∏ e : {e // g e = v}, blueDual R (k e.val).2))

omit [Fintype A] [Fintype B] in
/-- A vertex trace depends only on indices of circles in its actual
connected component (BHPW l.728–747; F l.1213–1219). -/
theorem blueVertexWeight_local (a : A → Blue R) (b : B → Blue R)
    (K : Component f g) (v : Vertex f g K) (k l : E → Fin 2 × Fin 2)
    (h : ∀ e, component f g (.inl (f e)) = K → k e = l e) :
    blueVertexWeight f g R a b k v.val = blueVertexWeight f g R a b l v.val := by
  classical
  rcases v with ⟨v | v, hv⟩
  · dsimp [blueVertexWeight]
    congr 2
    apply Finset.prod_congr rfl
    intro e _
    rw [h e.val ((congrArg (fun x => component f g (.inl x)) e.property).trans hv)]
  · dsimp [blueVertexWeight]
    congr 2
    apply Finset.prod_congr rfl
    intro e _
    rw [h e.val ((component_circle f g e.val).trans
      ((congrArg (fun x => component f g (.inr x)) e.property).trans hv))]

open Classical in
/-- The independent blue Frobenius tensor contraction on a finite sewing
multigraph. Decorations may include all genera, dots and external dual
basis vectors (BHPW l.710–714, 728–747; F l.1213–1219). -/
def blueContraction (a : A → Blue R) (b : B → Blue R) : Coeff R :=
  ∑ k : E → Fin 2 × Fin 2,
    (∏ e, bluePair R (RankTwo.basis R (k e).1) (RankTwo.basis R (k e).2)) *
      ∏ v, blueVertexWeight f g R a b k v

open Classical in
/-- Contract only the sewing circles and original blue facets in one
actual connected component. A component with no circle still retains its
original closed or externally bounded facet (BHPW l.728–747). -/
def blueComponentContraction (a : A → Blue R) (b : B → Blue R)
    (K : Component f g) : Coeff R :=
  ∑ k : Circle f g K → Fin 2 × Fin 2,
    (∏ e : Circle f g K,
      bluePair R (RankTwo.basis R (k e).1) (RankTwo.basis R (k e).2)) *
      ∏ v : Vertex f g K,
        blueVertexWeight f g R a b (extendIndices f g K k) v.val

/-- The independently defined blue contraction factors over the actual
quotient components of an arbitrary disconnected sewing multigraph.
This includes all isolated facets and the empty graph
(BHPW l.710–714, 728–747; F l.1213–1219). -/
theorem blueContraction_eq_prod_components (a : A → Blue R) (b : B → Blue R) :
    blueContraction f g R a b = ∏ K, blueComponentContraction f g R a b K := by
  classical
  unfold blueContraction blueComponentContraction
  rw [Fintype.prod_sum]
  let u : (E → Fin 2 × Fin 2) ≃
      ((K : Component f g) → Circle f g K → Fin 2 × Fin 2) :=
    Equiv.piCongrFiberwise (fun _ => Equiv.refl _)
  refine Fintype.sum_equiv u _ _ fun k => ?_
  have indices (K : Component f g) (v : Vertex f g K) :
      blueVertexWeight f g R a b (extendIndices f g K (u k K)) v.val =
        blueVertexWeight f g R a b k v.val := by
    apply blueVertexWeight_local
    intro e he
    simpa only [u, Equiv.piCongrFiberwise_apply, Equiv.refl_apply] using
      extendIndices_apply f g K (u k K) ⟨e, he⟩
  simp_rw [indices]
  simp only [u, Equiv.piCongrFiberwise_apply, Equiv.refl_apply]
  rw [Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·)
    (Fintype.prod_fiberwise (fun e => component f g (.inl (f e)))
      (fun e => bluePair R (RankTwo.basis R (k e).1) (RankTwo.basis R (k e).2))).symm
    (Fintype.prod_fiberwise (component f g) (blueVertexWeight f g R a b k)).symm

end FacetGraph

namespace FacetSurface

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  (S : FacetSurface (B ⊕ E)) (T : FacetSurface (C ⊕ E))
  (R : Type*) [CommRing R]

open Classical in
/-- The remaining boundary circles give a multiplicative decoration at
each original blue facet. No boundary circle is omitted
(BHPW l.728–747; F l.1213–1219). -/
def blueExternalDecoration (dots : S.Component → ℕ) (k : B → Fin 2)
    (v : S.Component) : Blue R :=
  blueHandle R ^ S.genus v * RankTwo.x R ^ dots v *
    ∏ b : {b // S.boundary (.inl b) = v}, blueDual R (k b.val)

open Classical in
/-- Separating the external and sewn boundary factors in the actual blue
surface state retains every component, including isolated facets
(BHPW l.728–747; F l.1213–1219). -/
theorem blueState_split (dots : S.Component → ℕ) (k : B → Fin 2) (l : E → Fin 2) :
    S.blueState R dots (Sum.elim k l) =
      ∏ v, blueTrace R (S.blueExternalDecoration R dots k v *
        ∏ e : {e // S.boundary (.inr e) = v}, blueDual R (l e.val)) := by
  classical
  refine Finset.prod_congr rfl fun v _ => ?_
  change blueTrace R (_ * _ * _) = _
  have h :
      (∏ x : {x // S.boundary x = v}, blueDual R (Sum.elim k l x.val)) =
        (∏ b : {b // S.boundary (.inl b) = v}, blueDual R (k b.val)) *
        ∏ e : {e // S.boundary (.inr e) = v}, blueDual R (l e.val) := by
    rw [← Equiv.prod_comp Equiv.subtypeSum.symm, Fintype.prod_sum_type]
    rfl
  rw [h]
  simp only [blueExternalDecoration, mul_assoc]

/-- The independent contraction of arbitrary disconnected surface states
is precisely the blue tensor contraction on the actual sewing graph,
with genus, dots and all external indices in the vertex decorations
(BHPW l.710–714, 728–747; F l.1213–1219). -/
theorem sewBlueCircles_eq_graphContraction
    (dots : S.Component → ℕ) (dots' : T.Component → ℕ) (k : B ⊕ C → Fin 2) :
    sewBlueCircles R (S.blueState R dots) (T.blueState R dots') k =
      FacetGraph.blueContraction (fun e => S.boundary (.inr e))
        (fun e => T.boundary (.inr e)) R
        (S.blueExternalDecoration R dots (fun b => k (.inl b)))
        (T.blueExternalDecoration R dots' (fun c => k (.inr c))) := by
  classical
  unfold sewBlueCircles FacetGraph.blueContraction
  simp only [blueState_split, Fintype.prod_sum_type, FacetGraph.blueVertexWeight,
    Sum.elim_inl, Sum.elim_inr, mul_assoc]

/-- Decompose the independent sewing of arbitrary disconnected blue
surfaces over the actual components of the sewn surface. The remaining
connected-graph comparison with the computed genus is separate
(BHPW l.728–747; F l.1213–1219). -/
theorem sewBlueCircles_eq_prod_components
    (dots : S.Component → ℕ) (dots' : T.Component → ℕ) (k : B ⊕ C → Fin 2) :
    sewBlueCircles R (S.blueState R dots) (T.blueState R dots') k =
      ∏ K : S.SewnComponent T,
        FacetGraph.blueComponentContraction (fun e => S.boundary (.inr e))
          (fun e => T.boundary (.inr e)) R
          (S.blueExternalDecoration R dots (fun b => k (.inl b)))
          (T.blueExternalDecoration R dots' (fun c => k (.inr c))) K :=
  (S.sewBlueCircles_eq_graphContraction T R dots dots' k).trans
    (FacetGraph.blueContraction_eq_prod_components _ _ R _ _)

end FacetSurface

end ExoticS4.Gl2.Blanchet
