module

public import ExoticS4.Lib.Gl2.Blanchet.ConnectedCircleSewing
public import ExoticS4.Lib.Gl2.Blanchet.ClosedEvalCongr
public import ExoticS4.Lib.Gl2.Blanchet.FiberCounting

/-!
# Surface states under arbitrary regular-circle sewing

The connected-graph trace formula is the blue state of the actual sewn
surface, including its external boundary fibers, genera and dots. This
rewrites the graph contraction without a connectedness restriction
(BHPW l.710–714, 728–747; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.FacetSurface

open TauCeti.CircleAlgebra

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  (S : FacetSurface (B ⊕ E)) (T : FacetSurface (C ⊕ E))
  (R : Type*) [CommRing R]

open Classical in
/-- Dots on a circularly sewn facet are the sum of all original dots
on that actual quotient component (BHPW l.458–464, 728–747). -/
def sewnDots (d : S.Component → ℕ) (d' : T.Component → ℕ)
    (K : S.SewnComponent T) : ℕ :=
  ∑ v : {v // S.sewnComponent T v = K}, Sum.elim d d' v.val

open Classical in
/-- The external factors of each original decoration are exactly its
unsewn boundary circles in the disjoint union of the two inputs
(BHPW l.728–747). -/
theorem blueExternalDecoration_sum (d : S.Component → ℕ) (d' : T.Component → ℕ)
    (k : B ⊕ C → Fin 2) (v : S.Component ⊕ T.Component) :
    Sum.elim (S.blueExternalDecoration R d (fun b => k (.inl b)))
      (T.blueExternalDecoration R d' (fun c => k (.inr c))) v =
        blueHandle R ^ Sum.elim S.genus T.genus v * RankTwo.x R ^ Sum.elim d d' v *
          ∏ c : {c // Sum.map (fun b => S.boundary (.inl b))
            (fun c => T.boundary (.inl c)) c = v}, blueDual R (k c.val) := by
  rw [FiberCounting.prod_sumMap (fun b => S.boundary (.inl b))
    (fun c => T.boundary (.inl c)) (fun c => blueDual R (k c)) v]
  cases v <;> rfl

open Classical in
/-- On each actual sewn facet, the product of all original decorations
retains the sum of genera, the sum of dots and exactly the remaining
boundary factors (BHPW l.728–747). -/
theorem prod_blueExternalDecoration (d : S.Component → ℕ) (d' : T.Component → ℕ)
    (k : B ⊕ C → Fin 2) (K : S.SewnComponent T) :
    (∏ v : {v // S.sewnComponent T v = K},
      Sum.elim (S.blueExternalDecoration R d (fun b => k (.inl b)))
        (T.blueExternalDecoration R d' (fun c => k (.inr c))) v.val) =
      blueHandle R ^ S.originalGenus T K * RankTwo.x R ^ S.sewnDots T d d' K *
        ∏ c : {c // S.sewnBoundary T c = K}, blueDual R (k c.val) := by
  simp only [blueExternalDecoration_sum, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  refine congrArg ((blueHandle R ^ S.originalGenus T K *
    RankTwo.x R ^ S.sewnDots T d d' K) * ·)
      ((FiberCounting.prod_comp (Sum.map (fun b => S.boundary (.inl b))
        (fun c => T.boundary (.inl c))) (S.sewnComponent T) (fun c => blueDual R (k c)) K).trans ?_)
  exact (Equiv.subtypeEquivRight (fun c : B ⊕ C =>
    show S.sewnComponent T (Sum.map (fun b => S.boundary (.inl b))
      (fun c => T.boundary (.inl c)) c) = K ↔ S.sewnBoundary T c = K from
      by cases c <;> rfl)).prod_comp
    (fun c => blueDual R (k c.val))

/-- Independent blue Frobenius contraction equals the blue state of the
actual circularly sewn surface. This includes disconnected surfaces,
isolated facets, empty sewing families and arbitrary external indices,
genera and dots (BHPW l.710–714, 728–747; F l.1213–1219). -/
theorem blueState_sew (d : S.Component → ℕ) (d' : T.Component → ℕ)
    (k : B ⊕ C → Fin 2) :
    sewBlueCircles R (S.blueState R d) (T.blueState R d') k =
      (S.sew T).blueState R (S.sewnDots T d d') k := by
  rw [sewBlueCircles_eq_prod_traces]
  refine Finset.prod_congr rfl fun K _ => ?_
  rw [prod_blueExternalDecoration]
  dsimp only [blueStateCoefficient, sew, sewnGenus]
  rw [pow_add]
  congr 1
  ring_nf
  rfl

end ExoticS4.Gl2.Blanchet.FacetSurface
