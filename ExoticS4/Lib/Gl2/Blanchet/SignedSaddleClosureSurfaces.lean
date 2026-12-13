module

public import ExoticS4.Lib.Gl2.Blanchet.SignedSaddleFacets

/-!
# Decorated cut surfaces of canonical saddle closures

The genus, Euler characteristic and decoration calculations of BHPW
(2.10), l.514–523, retain every facet in an elementary closure. The red
annulus contributes its negative Frobenius coefficient; it cannot be
replaced by a red disk before contracting the ordered bindings
(BHPW l.710–747, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SignedSaddle

/-- Use the finite cut boundary of each local prefoam (BHPW l.458–487). -/
local instance saddleClosureBoundaryFintype (s c red : Bool) :
    Fintype (((foam s c).corners red).Boundary (foam s c).BindingCircle) :=
  ((foam s c).corners red).instFintypeBoundaryOfFinite _

/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance saddleClosureSegmentFintype (s c red : Bool) : Fintype ((foam s c).intervals.Segment
  red) :=
  Fintype.ofFinite _
/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance saddleClosureUnsewnFintype (s c red : Bool) : Fintype ((foam s c).UnsewnCircle (.refl
  web) red) :=
  Fintype.ofFinite _
/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance saddleClosureCircleFintype (red : Bool) : Fintype (web.CircleOf red) :=
  Fintype.ofFinite _

/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance saddleClosureReverseUnsewnFintype (s c red : Bool) :
    Fintype ((foam s c).reverse.UnsewnCircle (.refl web.reverse) red) := Fintype.ofFinite _
/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance saddleClosureReverseCircleFintype (red : Bool) : Fintype (web.reverse.CircleOf red)
  := Fintype.ofFinite _

/-- An elementary canonical closing prefoam with an independent circle
basis decoration on each of its three blue disks
(BHPW l.514–523, 710–714, 728–747). -/
def decoratedFoam (t c : Bool) (d : Fin 3 → Fin 2) : WebPrefoam web :=
  { foam t c with dots := fun K => (d (diskFacetEquiv t c false K)).val }

/-- Independent decorations preserve the ordered corner compatibility
(BHPW Figure 1, l.478–487, 514–523). -/
theorem decorated_compatible (s t c : Bool) (d : Fin 3 → Fin 2) :
    (foam s c).BlueCornersCompatible (decoratedFoam t c d) :=
  foam_blueCornersCompatible s t c

/-- The computed blue decoration sum on each sewn component
(BHPW l.458–464, 514–523, 597–613). -/
def sewnDotCount (s t : Bool) (d : Fin 3 → Fin 2) (k : SewnIndex s t false) : ℕ :=
  ∑ v : {v : DiskIndex s false ⊕ DiskIndex t false // sewnLabel s t false v = k},
    Sum.elim (fun _ => 0) (fun a => (d a).val) v.val

/-- Equal matchings retain one independently decorated right disk on
each component; unequal matchings combine its two outer disks
(BHPW (2.10), l.514–523). -/
theorem sewnDotCount_eq (s t : Bool) (d : Fin 3 → Fin 2) (k : SewnIndex s t false) :
    sewnDotCount s t d k =
      if h : s = t then (d ⟨k.val, by simpa [SewnIndex, h] using k.isLt⟩).val
      else if k.val = 0 then (d 1).val + (d 2).val else (d 0).val := by
  cases s <;> cases t <;> decide +revert

/-- The dots on the actual closed elementary sewing are exactly the
computed sums on the corresponding original disks. Nothing is
inferred from the saddle relation (BHPW l.458–464, 514–523, 597–613). -/
theorem closed_decorated_dots (s t c : Bool) (d : Fin 3 → Fin 2)
    (K : PartialComposition.Facet (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse)
      false) :
    ((foam s c).closedWebComposite (decoratedFoam t c d)
      (decorated_compatible s t c d)).dots K =
      sewnDotCount s t d (sewnFacetEquiv s t c false K) := by
  classical
  change (∑ v : {v // PartialComposition.facetClass (foam s c) (foam t c).reverse
    (.refl web) (.refl web.reverse) false v = K},
      Sum.elim (fun _ => 0) (fun a => (d (diskFacetEquiv t c false a)).val) v.val) = _
  refine Fintype.sum_equiv (originalDiskFiberEquiv s t c false K) _ _ ?_
  rintro ⟨v | v, _⟩ <;> rfl

/-- The actual closed blue facets have genus zero even with arbitrary
elementary closing decorations (BHPW (2.10), l.514–523). -/
theorem closed_decorated_blue_genus (s t c : Bool) (d : Fin 3 → Fin 2)
    (K : PartialComposition.Facet (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse)
      false) :
    ((foam s c).closedWebComposite (decoratedFoam t c d)
      (decorated_compatible s t c d)).blue.genus K = 0 :=
  sewnGenus_zero s t c false K

/-- The actual closed red facets have genus zero, including the red
annulus in the saddle–saddle closure (BHPW (2.10), l.514–523). -/
theorem closed_decorated_red_genus (s t c : Bool) (d : Fin 3 → Fin 2)
    (K : PartialComposition.Facet (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse)
      true) :
    ((foam s c).closedWebComposite (decoratedFoam t c d)
      (decorated_compatible s t c d)).red.genus K = 0 :=
  sewnGenus_zero s t c true K

variable (R : Type*) [CommRing R]

/-- The actual red sewing coefficient is negative exactly when both
matchings are saddles, producing a red annulus. The other red facets
are disks with coefficient one (BHPW l.514–523, 710–714, 728–747). -/
theorem closed_decorated_redState (s t c : Bool) (d : Fin 3 → Fin 2) :
    ((foam s c).closedWebComposite (decoratedFoam t c d)
      (decorated_compatible s t c d)).red.redState R =
      if s && t then -1 else 1 := by
  rw [WebPrefoam.closedWebComposite_red_eq, FacetSurface.redState_reindexBoundary]
  change (PartialComposition.surface (foam s c) (foam t c).reverse
    (.refl web) (.refl web.reverse) true).redState R = _
  unfold FacetSurface.redState
  have hb (K : PartialComposition.Facet (foam s c) (foam t c).reverse
      (.refl web) (.refl web.reverse) true) :
      (PartialComposition.surface (foam s c) (foam t c).reverse
        (.refl web) (.refl web.reverse) true).boundaryCount K =
        if s && t then 2 else 1 := by
    have he := sewnBoundaryCount_eq s t c true K
    rw [originalDiskCount_eq, sewingIntervalCount_eq] at he
    change (PartialComposition.boundaryCount (foam s c) (foam t c).reverse
      (.refl web) (.refl web.reverse) true K) = _
    cases s <;> cases t <;> simp_all; omega
  have hf (K : PartialComposition.Facet (foam s c) (foam t c).reverse
      (.refl web) (.refl web.reverse) true) :
      redStateCoefficient R
        ((PartialComposition.surface (foam s c) (foam t c).reverse
          (.refl web) (.refl web.reverse) true).genus K)
        ((PartialComposition.surface (foam s c) (foam t c).reverse
          (.refl web) (.refl web.reverse) true).boundaryCount K) =
        if s && t then -1 else 1 := by
    rw [sewnGenus_zero, hb, redStateCoefficient]
    cases s <;> cases t <;> norm_num
  refine Eq.trans (Finset.prod_congr rfl (fun K _ => hf K)) ?_
  by_cases hst : (s && t) = true
  · simp only [ite_eq_left hst, Finset.prod_const, Finset.card_univ]
    have hs : s = true ∧ t = true := by cases s <;> cases t <;> simp_all
    obtain ⟨rfl, rfl⟩ := hs
    have hc : Fintype.card (PartialComposition.Facet (foam true c) (foam true c).reverse
        (.refl web) (.refl web.reverse) true) = 1 := by
      simpa [Nat.card_eq_fintype_card] using Nat.card_congr (sewnFacetEquiv true true c true)
    change (-1 : Coeff R) ^ Fintype.card (PartialComposition.Facet (foam true c) (foam true
      c).reverse
      (.refl web) (.refl web.reverse) true) = -1
    rw [hc, pow_one]
  · simp only [ite_eq_right hst, Finset.prod_const_one]

end ExoticS4.Gl2.Blanchet.SignedSaddle
