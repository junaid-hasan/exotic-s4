module

public import ExoticS4.Lib.Gl2.Blanchet.SignedSaddleClosureTests
public import ExoticS4.Lib.Gl2.Blanchet.FacetGraphRelabeling

/-!
# Sewn facets of the elementary saddle closures

Compute the actual facet quotient and componentwise Euler characteristic
for both matchings in BHPW (2.10), l.514–523. The cut disks are indexed
by their proved boundary cycles, rather than by assumed components.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SignedSaddle

/-- Use the finite cut boundary of the constructed prefoam (BHPW l.458–487). -/
local instance saddleFacetBoundaryFintype (s c red : Bool) :
    Fintype (((foam s c).corners red).Boundary (foam s c).BindingCircle) :=
  ((foam s c).corners red).instFintypeBoundaryOfFinite _

/-- Finite segment and unsewn-circle sets for actual sewing
(BHPW l.458–487, 597–613). -/
local instance saddleFacetSegmentFintype (s c red : Bool) : Fintype ((foam s c).intervals.Segment
  red) :=
  Fintype.ofFinite _
/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance saddleFacetUnsewnFintype (s c red : Bool) : Fintype ((foam s c).UnsewnCircle (.refl
  web) red) :=
  Fintype.ofFinite _
/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance saddleFacetCircleFintype (red : Bool) : Fintype (web.CircleOf red) :=
  Fintype.ofFinite _

/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance saddleFacetSideFintype (red : Bool) : Fintype (FacetSide red) :=
  match red with
  | false => inferInstanceAs (Fintype (Fin 2))
  | true => inferInstanceAs (Fintype Unit)

/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance saddleFacetReverseUnsewnFintype (s c red : Bool) :
    Fintype ((foam s c).reverse.UnsewnCircle (.refl web.reverse) red) := Fintype.ofFinite _
/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance saddleFacetReverseCircleFintype (red : Bool) : Fintype (web.reverse.CircleOf red) :=
  Fintype.ofFinite _

/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance saddleFacetReverseBoundaryFintype (s c red : Bool) :
    Fintype (((foam s c).reverse.corners red).Boundary (foam s c).reverse.BindingCircle) :=
  ((foam s c).reverse.corners red).instFintypeBoundaryOfFinite _

/-- The disk indices of each color, with the red saddle joining two
disks into one (BHPW (2.10), l.514–523). -/
abbrev DiskIndex (saddle red : Bool) :=
  Fin (if red then (if saddle then 1 else 2) else 3)

/-- Enumerate the original actual disk facets by their boundary cycles
(BHPW l.458–487, 514–523). -/
def diskFacetEquiv (saddle centralPositive red : Bool) :
    ((foam saddle centralPositive).surface red).Component ≃ DiskIndex saddle red :=
  match red with
  | false => (boundaryEquiv saddle centralPositive false).trans
      (blueCircleEquiv saddle centralPositive)
  | true => (boundaryEquiv saddle centralPositive true).trans (redCircleEquiv saddle)

/-- Reflection preserves the actual disk components, while reversing
their boundary traversal (BHPW l.514–523, 621–627). -/
def reversedDiskFacetEquiv (s c red : Bool) :
    ((foam s c).reverse.surface red).Component ≃ DiskIndex s red := diskFacetEquiv s c red

/-- The disk incident to a specified regular edge (BHPW l.514–523). -/
def edgeDisk (saddle red : Bool) (e : {e : web.Edge // web.redEdge e = red}) :
    DiskIndex saddle red :=
  match red with
  | false => blueLabel saddle false (.inr e)
  | true => redLabel saddle (.inr e)

/-- Edge attachments use their actual corner cycles. The choice of
ordered blue sides changes no regular-edge disk label
(BHPW Figure 1, l.478–487, (2.10), l.514–523). -/
theorem diskFacetEquiv_regular (saddle centralPositive red : Bool)
    (e : {e : web.Edge // web.redEdge e = red}) :
    diskFacetEquiv saddle centralPositive red
      ((foam saddle centralPositive).regularFacet red (.inl e)) = edgeDisk saddle red e := by
  cases red <;> rfl

/-- The finite sewing graph on the enumerated original disks
(BHPW l.458–487, 597–613). -/
abbrev DiskComponent (s t red : Bool) :=
  FacetGraph.Component (edgeDisk s red) (edgeDisk t red)

/-- Removing the empty regular-circle summand and enumerating the
original disks gives a bijection of the actual sewn facets
(BHPW l.458–487, 514–523, 597–613). -/
def sewnDiskEquiv (s t centralPositive red : Bool) :
    PartialComposition.Facet (foam s centralPositive) (foam t centralPositive).reverse
      (.refl web) (.refl web.reverse) red ≃ DiskComponent s t red :=
  FacetGraph.relabel (diskFacetEquiv s centralPositive red)
    (reversedDiskFacetEquiv t centralPositive red) (Equiv.sumEmpty _ _)
    (by
      rintro (e | c)
      · exact diskFacetEquiv_regular s centralPositive red e
      · exact c.val.elim)
    (by
      rintro (e | c)
      · exact diskFacetEquiv_regular t centralPositive red e
      · exact c.val.elim)

/-- Labels for the sewn blue or red facets. Equal local matchings leave
three blue components; unequal matchings leave two. The red sewing has
two components only when both matchings are straight
(BHPW (2.10), l.514–523). -/
abbrev SewnIndex (s t red : Bool) :=
  Fin (if red then (if s || t then 1 else 2) else (if s = t then 3 else 2))

/-- The component containing each original disk
(BHPW (2.10), l.514–523). -/
def sewnLabel (s t red : Bool) : DiskIndex s red ⊕ DiskIndex t red → SewnIndex s t red :=
  match red with
  | true => Sum.elim
      (fun k => ⟨if s || t then 0 else k.val, by cases s <;> cases t <;> simp_all; omega⟩)
      (fun k => ⟨if s || t then 0 else k.val, by cases s <;> cases t <;> simp_all; omega⟩)
  | false => if h : s = t then Sum.elim (fun k => ⟨k.val, by simp [h]⟩)
      (fun k => ⟨k.val, by simp [h]⟩)
    else Sum.elim (fun k => ⟨if k = 0 then 0 else 1, by by_cases hk : k = 0 <;> simp [h, hk]⟩)
      (fun k => ⟨if k = 0 then 1 else 0, by by_cases hk : k = 0 <;> simp [h, hk]⟩)

/-- The label is unchanged along every actual regular sewing interval
(BHPW (2.10), l.514–523). -/
theorem sewnLabel_edge (s t red : Bool) (e : {e : web.Edge // web.redEdge e = red}) :
    sewnLabel s t red (.inl (edgeDisk s red e)) =
      sewnLabel s t red (.inr (edgeDisk t red e)) := by
  cases s <;> cases t <;> cases red <;> decide +revert

/-- An original disk representing each sewn component
(BHPW (2.10), l.514–523). -/
def sewnRepresentative (s t red : Bool) (k : SewnIndex s t red) :
    DiskIndex s red ⊕ DiskIndex t red :=
  match red with
  | true => if hs : s then .inl ⟨0, by simp [hs]⟩
    else .inl ⟨k.val, by cases s <;> cases t <;> simp_all; omega⟩
  | false => .inl ⟨k.val, by cases s <;> cases t <;> simp_all <;> omega⟩

/-- Each representative has its prescribed label
(BHPW (2.10), l.514–523). -/
theorem sewnLabel_representative (s t red : Bool) (k : SewnIndex s t red) :
    sewnLabel s t red (sewnRepresentative s t red k) = k := by
  cases s <;> cases t <;> cases red <;> decide +revert

/-- A single graph step can be a regular sewing interval in either
direction or a constant step (BHPW l.458–487, 597–613). -/
def DiskStep (s t red : Bool) (v w : DiskIndex s red ⊕ DiskIndex t red) : Prop :=
  v = w ∨ (∃ e : {e : web.Edge // web.redEdge e = red},
    v = .inl (edgeDisk s red e) ∧ w = .inr (edgeDisk t red e)) ∨
    (∃ e : {e : web.Edge // web.redEdge e = red},
    w = .inl (edgeDisk s red e) ∧ v = .inr (edgeDisk t red e))

instance (s t red : Bool) (v w : DiskIndex s red ⊕ DiskIndex t red) :
    Decidable (DiskStep s t red v w) := by
  cases red <;> unfold DiskStep <;> infer_instance

/-- Every disk is at most three steps from the representative of its
actual connected component. This finite witness proves that no sewn
component is omitted (BHPW (2.10), l.514–523). -/
theorem sewnRepresentative_path (s t red : Bool) (v : DiskIndex s red ⊕ DiskIndex t red) :
    ∃ u w, DiskStep s t red (sewnRepresentative s t red (sewnLabel s t red v)) u ∧
      DiskStep s t red u w ∧ DiskStep s t red w v := by
  cases s <;> cases t <;> cases red <;> decide +revert

/-- Each graph step retains its actual quotient component
(BHPW l.458–487, 597–613). -/
theorem diskStep_component {s t red : Bool} {v w : DiskIndex s red ⊕ DiskIndex t red}
    (h : DiskStep s t red v w) :
    FacetGraph.component (edgeDisk s red) (edgeDisk t red) v =
      FacetGraph.component (edgeDisk s red) (edgeDisk t red) w := by
  rcases h with rfl | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · rfl
  · exact FacetGraph.component_circle _ _ e
  · exact (FacetGraph.component_circle _ _ e).symm

/-- The actual finite sewing graph has precisely the stated components,
with a quotient map constructed from its identifications
(BHPW (2.10), l.514–523). -/
def diskComponentEquiv (s t red : Bool) : DiskComponent s t red ≃ SewnIndex s t red where
  toFun := Quot.lift (sewnLabel s t red) (by
    rintro _ _ ⟨e, rfl, rfl⟩; exact sewnLabel_edge s t red e)
  invFun k := FacetGraph.component _ _ (sewnRepresentative s t red k)
  left_inv := by
    intro K
    induction K using Quot.ind with
    | mk v =>
      obtain ⟨u, w, h₁, h₂, h₃⟩ := sewnRepresentative_path s t red v
      exact (diskStep_component h₁).trans ((diskStep_component h₂).trans (diskStep_component h₃))
  right_inv := sewnLabel_representative s t red

/-- All actual sewn facets of the elementary saddle closures, with no
assumed component count (BHPW (2.10), l.514–523). -/
def sewnFacetEquiv (s t centralPositive red : Bool) :
    PartialComposition.Facet (foam s centralPositive) (foam t centralPositive).reverse
      (.refl web) (.refl web.reverse) red ≃ SewnIndex s t red :=
  (sewnDiskEquiv s t centralPositive red).trans (diskComponentEquiv s t red)

/-- Enumerating the sewn facets retains every original disk class
(BHPW l.458–487, 514–523). -/
@[simp] theorem sewnFacetEquiv_class (s t c red : Bool)
    (v : ((foam s c).surface red).Component ⊕ ((foam t c).reverse.surface red).Component) :
    sewnFacetEquiv s t c red
      (PartialComposition.facetClass (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse)
        red v) =
      sewnLabel s t red
        ((Equiv.sumCongr (diskFacetEquiv s c red) (reversedDiskFacetEquiv t c red)) v) := rfl

/-- The original disks on each actual sewn facet are exactly the fiber
of its computed component label (BHPW l.458–487, 597–613). -/
def originalDiskFiberEquiv (s t c red : Bool)
    (K : PartialComposition.Facet (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse) red)
      :
    {v // PartialComposition.facetClass (foam s c) (foam t c).reverse (.refl web) (.refl
      web.reverse) red v = K} ≃
      {v // sewnLabel s t red v = sewnFacetEquiv s t c red K} :=
  Equiv.subtypeEquiv (Equiv.sumCongr (diskFacetEquiv s c red) (reversedDiskFacetEquiv t c red))
    (fun v => ((sewnFacetEquiv s t c red).injective.eq_iff).symm.trans
      (Iff.of_eq (congrArg (fun z => z = sewnFacetEquiv s t c red K)
        (sewnFacetEquiv_class s t c red v))))

/-- The disk count on a sewn facet uses the explicit finite incidence
model, rather than the noncomputable component quotient
(BHPW (2.10), l.514–523). -/
def originalDiskCount (s t red : Bool) (k : SewnIndex s t red) : ℕ :=
  Fintype.card {v // sewnLabel s t red v = k}

/-- Sewing intervals of either color have the finite enumerations of
the saddle web (BHPW l.514–523). -/
local instance saddleFacetEdgeFintype (red : Bool) : Fintype {e : web.Edge // web.redEdge e = red}
  :=
  match red with
  | false => inferInstanceAs (Fintype web.BlueEdge)
  | true => inferInstanceAs (Fintype web.RedEdge)

/-- Number of regular sewing intervals on the computed component
(BHPW (2.18), l.597–613). -/
def sewingIntervalCount (s t red : Bool) (k : SewnIndex s t red) : ℕ :=
  Fintype.card {e : {e : web.Edge // web.redEdge e = red} //
    sewnLabel s t red (.inl (edgeDisk s red e)) = k}

/-- Every interval retains its attachment under the actual facet
bijection (BHPW l.458–487, 514–523, 597–613). -/
theorem sewnFacetEquiv_edge (s t c red : Bool) (e : {e : web.Edge // web.redEdge e = red}) :
    sewnFacetEquiv s t c red
      (PartialComposition.facetClass (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse)
        red
        (.inl ((foam s c).regularFacet red (.inl e)))) =
      sewnLabel s t red (.inl (edgeDisk s red e)) := by
  rw [sewnFacetEquiv_class]
  change sewnLabel s t red (.inl (diskFacetEquiv s c red _)) = _
  rw [diskFacetEquiv_regular]

/-- The sewn facet consists of two disks when the matchings agree,
and three when they differ, except that the two straight red sheets
remain separate (BHPW (2.10), l.514–523). -/
theorem originalDiskCount_eq (s t red : Bool) (k : SewnIndex s t red) :
    originalDiskCount s t red k =
      if s = t then 2 else 3 := by
  cases s <;> cases t <;> cases red <;> decide +revert

/-- On equal blue matchings the middle disks are sewn along two edges;
all other sewn facets have one edge fewer than their original disks
(BHPW (2.10), l.514–523, (2.18), l.597–613). -/
theorem sewingIntervalCount_eq (s t red : Bool) (k : SewnIndex s t red) :
    sewingIntervalCount s t red k =
      if red then (if s && t then 2 else if s = t then 1 else 2)
      else (if s = t then (if k.val = 0 then 2 else 1) else 2) := by
  cases s <;> cases t <;> cases red <;> decide +revert

/-- The sewing intervals never outnumber the disks in one sewn
component of these local closures (BHPW (2.10), l.514–523). -/
theorem sewingIntervalCount_le_originalDiskCount (s t red : Bool) (k : SewnIndex s t red) :
    sewingIntervalCount s t red k ≤ originalDiskCount s t red k := by
  cases s <;> cases t <;> cases red <;> decide +revert

/-- The componentwise Euler characteristic is the original disk count
minus its actual regular sewing intervals. No genus is assigned by
hand (BHPW (2.18), l.597–613). -/
theorem sewnEulerChar_eq (s t c red : Bool)
    (K : PartialComposition.Facet (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse) red)
      :
    PartialComposition.eulerChar (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse) red K
      =
      (originalDiskCount s t red (sewnFacetEquiv s t c red K) : ℤ) -
        sewingIntervalCount s t red (sewnFacetEquiv s t c red K) := by
  classical
  have he (r : Bool) (a : ((foam r c).surface red).Component) :
      ((foam r c).partialCutSurface (.refl web) red).toNilPreFoam.eulerChar a = 1 :=
    (((foam r c).surface red).reindexBoundary_eulerChar _ a).trans
      (ThetaPrefoam.diskFacets_eulerChar a)
  have hv := Nat.card_congr (originalDiskFiberEquiv s t c red K)
  have hi := Nat.card_congr (Equiv.subtypeEquivRight (fun e =>
    ((sewnFacetEquiv s t c red).injective.eq_iff).symm.trans
      (Iff.of_eq (congrArg (fun v => v = sewnFacetEquiv s t c red K)
        (sewnFacetEquiv_edge s t c red e)))))
  have heR (a : ((foam t c).surface red).Component) :
      ((foam t c).reverse.partialCutSurface (.refl web.reverse) red).toNilPreFoam.eulerChar a = 1 :=
    (((foam t c).reverse.surface red).reindexBoundary_eulerChar _ a).trans
      (((foam t c).reverse_surface_eulerChar red a).trans (ThetaPrefoam.diskFacets_eulerChar a))
  have he' : Sum.elim
      ((foam s c).partialCutSurface (.refl web) red).toNilPreFoam.eulerChar
      ((foam t c).reverse.partialCutSurface (.refl web.reverse) red).toNilPreFoam.eulerChar =
        fun _ => (1 : ℤ) := funext (Sum.rec (he s) heR)
  change PartialSewing.facetSum _ _ _ _ _ _ K -
    (PartialSewing.intervalCount _ _ _ _ K : ℤ) = _
  unfold PartialSewing.facetSum PartialSewing.intervalCount
  dsimp only [FacetSurface.toNilPreFoam] at he' ⊢
  rw [he']
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card]
  exact congrArg₂ (fun x y : ℕ => (x : ℤ) - y)
    (hv.trans Nat.card_eq_fintype_card) (hi.trans Nat.card_eq_fintype_card)

/-- The disk incident to an original binding side (BHPW Figure 1,
l.478–487, (2.10), l.514–523). -/
def sideDisk (s c red : Bool) (z : Bool × FacetSide red) : DiskIndex s red :=
  match red with
  | false => blueLabel s c (.inl z)
  | true => redLabel s (.inl z)

/-- Every sewn facet contains an original binding side. Thus none of
the facets with Euler characteristic zero can be a closed torus
(BHPW (2.10), l.514–523). -/
theorem exists_sideDisk (s t c red : Bool) (k : SewnIndex s t red) :
    ∃ z : Bool × FacetSide red, sewnLabel s t red (.inl (sideDisk s c red z)) = k := by
  cases s <;> cases t <;> cases c <;> cases red <;> decide +revert

/-- Every actual sewn facet has a remaining boundary circle. The
circle is constructed from an original binding side, without assuming
a genus (BHPW l.458–487, 514–523, 597–613). -/
theorem sewnBoundaryCount_pos (s t c red : Bool)
    (K : PartialComposition.Facet (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse) red)
      :
    0 < PartialComposition.boundaryCount (foam s c) (foam t c).reverse
      (.refl web) (.refl web.reverse) red K := by
  obtain ⟨z, hz⟩ := exists_sideDisk s t c red (sewnFacetEquiv s t c red K)
  have ha : PartialComposition.boundary (foam s c) (foam t c).reverse
      (.refl web) (.refl web.reverse) red (.inr ⟦Sum.inl (Sum.inl z)⟧) = K := by
    apply (sewnFacetEquiv s t c red).injective
    change sewnFacetEquiv s t c red
      (PartialComposition.facetClass (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse)
        red
        (.inl ((foam s c).segmentFacet red (.inl z)))) = _
    rw [sewnFacetEquiv_class]
    cases red <;> exact hz
  exact Nat.card_pos_iff.mpr ⟨⟨⟨_, ha⟩⟩, inferInstance⟩

/-- Every cut facet in the elementary saddle closures has genus zero.
This follows from its computed Euler characteristic and an actual
remaining binding side, including the annular facets
(BHPW (2.10), l.514–523, (2.18), l.597–613). -/
theorem sewnGenus_zero (s t c red : Bool)
    (K : PartialComposition.Facet (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse) red)
      :
    (PartialComposition.surface (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse)
      red).genus K = 0 := by
  have hχ := sewnEulerChar_eq s t c red K
  have hl := sewingIntervalCount_le_originalDiskCount s t red (sewnFacetEquiv s t c red K)
  have hb := sewnBoundaryCount_pos s t c red K
  have he := (PartialComposition.compose (foam s c) (foam t c).reverse
    (.refl web) (.refl web.reverse)).genus_euler red K
  change PartialComposition.eulerChar (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse)
    red K =
    2 - 2 * ((PartialComposition.surface (foam s c) (foam t c).reverse
      (.refl web) (.refl web.reverse) red).genus K : ℤ) -
      PartialComposition.boundaryCount (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse)
        red K at he
  omega

/-- The computed number of remaining circles on each sewn facet is
exactly two minus its Euler characteristic; all genera have been
proved zero (BHPW (2.10), l.514–523, 597–613). -/
theorem sewnBoundaryCount_eq (s t c red : Bool)
    (K : PartialComposition.Facet (foam s c) (foam t c).reverse (.refl web) (.refl web.reverse) red)
      :
    (PartialComposition.boundaryCount (foam s c) (foam t c).reverse
      (.refl web) (.refl web.reverse) red K : ℤ) =
      2 - ((originalDiskCount s t red (sewnFacetEquiv s t c red K) : ℤ) -
        sewingIntervalCount s t red (sewnFacetEquiv s t c red K)) := by
  have he := (PartialComposition.compose (foam s c) (foam t c).reverse
    (.refl web) (.refl web.reverse)).genus_euler red K
  have hg := sewnGenus_zero s t c red K
  have hχ := sewnEulerChar_eq s t c red K
  change (PartialComposition.compose (foam s c) (foam t c).reverse
    (.refl web) (.refl web.reverse)).genus red K = 0 at hg
  rw [hg] at he
  omega

end ExoticS4.Gl2.Blanchet.SignedSaddle
