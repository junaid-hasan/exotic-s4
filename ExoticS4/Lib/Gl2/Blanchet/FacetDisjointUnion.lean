module

public import ExoticS4.Lib.Gl2.Blanchet.WholeWebSewingStates

/-!
# Frobenius states of disjoint facet surfaces

The finite surface states are multiplicative under disjoint union,
including closed components and empty surfaces
(BHPW l.710–714, 728–747).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.FacetSurface

variable {B C : Type} [Fintype B] [Fintype C]
  (S : FacetSurface B) (T : FacetSurface C)

/-- Disjoint union retains each component and its boundary attachments
(BHPW l.710–714, 728–747). -/
abbrev disjointUnion : FacetSurface (B ⊕ C) where
  Component := S.Component ⊕ T.Component
  genus := Sum.elim S.genus T.genus
  boundary := Sum.map S.boundary T.boundary

/-- The boundary count of each component is its original count
(BHPW l.710–714, 728–747). -/
theorem disjointUnion_boundaryCount (K : (S.disjointUnion T).Component) :
    (S.disjointUnion T).boundaryCount K = Sum.elim S.boundaryCount T.boundaryCount K :=
  FiberCounting.card_sumMap S.boundary T.boundary K

variable (R : Type*) [CommRing R]

/-- The red state is multiplicative on disjoint unions
(BHPW l.710–714, 728–747). -/
theorem disjointUnion_redState :
    (S.disjointUnion T).redState R = S.redState R * T.redState R := by
  dsimp only [redState]
  simp_rw [disjointUnion_boundaryCount]
  rw [Fintype.prod_sum_type]
  rfl

open Classical in
/-- The blue state is multiplicative on disjoint unions, with all
boundary indices and dots retained (BHPW l.710–714, 728–747). -/
theorem disjointUnion_blueState (d : S.Component → ℕ) (d' : T.Component → ℕ)
    (k : B ⊕ C → Fin 2) :
    (S.disjointUnion T).blueState R (Sum.elim d d') k =
      S.blueState R d (k ∘ Sum.inl) * T.blueState R d' (k ∘ Sum.inr) := by
  let : DecidableEq (S.Component ⊕ T.Component) := Classical.decEq _
  have hb (K : S.Component ⊕ T.Component) :
      (∏ z : {z // (S.disjointUnion T).boundary z = K}, blueDual R (k z.val)) =
        Sum.elim (fun K => ∏ z : {z // S.boundary z = K}, blueDual R (k (.inl z.val)))
          (fun K => ∏ z : {z // T.boundary z = K}, blueDual R (k (.inr z.val))) K :=
    by
      refine Eq.trans ?_ (FiberCounting.prod_sumMap S.boundary T.boundary
        (fun z => blueDual R (k z)) K)
      exact Finset.prod_congr (Finset.ext (fun _ => by simp)) (fun _ _ => rfl)
  dsimp only [blueState]
  rw [Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun K _ => ?_))
    (Finset.prod_congr rfl (fun K _ => ?_))
  · exact congrArg (fun z => blueTrace R (blueHandle R ^ S.genus K *
      TauCeti.CircleAlgebra.RankTwo.x R ^ d K * z)) (hb (.inl K))
  · exact congrArg (fun z => blueTrace R (blueHandle R ^ T.genus K *
      TauCeti.CircleAlgebra.RankTwo.x R ^ d' K * z)) (hb (.inr K))

end ExoticS4.Gl2.Blanchet.FacetSurface
