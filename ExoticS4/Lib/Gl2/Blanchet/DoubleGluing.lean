module

public import ExoticS4.Lib.Gl2.Blanchet.CornerCycles
public import ExoticS4.Lib.Gl2.Blanchet.CircleWebGluing

/-!
# Genera and closed prefoams for doubles with binding intervals

For a double, sew the whole cut-boundary circles and retain one additional
boundary circle for every binding side. This preserves the connected
facets and gives exactly the interval Euler correction. Thus both genus
conditions hold for doubles with arbitrary common web, not only for
vertex-free boundaries. Distinct prefoams and partial web composition
require further work (BHPW l.458–487, 597–627, 728–740; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

variable {W : BicoloredWeb} (F : WebPrefoam W)

/-- The ordered binding sides have their standard finite enumerations. -/
local instance (red : Bool) : Fintype (FacetSide red) :=
  match red with
  | false => inferInstanceAs (Fintype (Fin 2))
  | true => inferInstanceAs (Fintype Unit)
/-- The interval bindings form a finite set. -/
local instance : Fintype F.intervals.Interval := Fintype.ofFinite _
/-- All old and newly closed double bindings form a finite set. -/
local instance : Fintype (F.GluedBinding F) := Fintype.ofFinite _

/-- The compressed corner-boundary cycles form a finite set. -/
local instance (red : Bool) : Fintype (BoundaryCycles (F.corners red).regularNext) :=
  Fintype.ofFinite _

/-- Separate old circular binding sides from regular circles and
compressed corner-boundary cycles for the auxiliary circle sewing
(BHPW l.458–487, 728–740). -/
def doubleCutSurface (red : Bool) :
    FacetSurface ((F.BindingCircle × FacetSide red) ⊕
      (W.CircleOf red ⊕ BoundaryCycles (F.corners red).regularNext)) :=
  (F.surface red).reindexBoundary (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.refl _) (F.corners red).circleEquivRegular.symm))

/-- Sewing entire corner-boundary circles in a double gives the same
connected cut facets as sewing the regular web edges and circles.
Every corner circle contains a regular edge, and conversely each regular
edge lies on its original corner circle (BHPW l.458–487, 597–627). -/
def doubleFacetEquiv (red : Bool) :
    (F.doubleCutSurface red).SewnComponent (F.doubleCutSurface red) ≃ F.GluedFacet F red :=
  Quot.congrRight (fun a b => by
    constructor
    · rintro ⟨c | c, rfl, rfl⟩
      · exact ⟨.inr c, rfl, rfl⟩
      · obtain ⟨e, rfl⟩ := Quotient.exists_rep c
        exact ⟨.inl e, rfl, rfl⟩
    · rintro ⟨e | c, rfl, rfl⟩
      · exact ⟨.inr ⟦e⟧, rfl, rfl⟩
      · exact ⟨.inl c, rfl, rfl⟩)

/-- Both descriptions retain every original facet, including components
that do not meet the common web (BHPW l.458–487, 597–627). -/
@[simp] theorem doubleFacetEquiv_component (red : Bool)
    (v : (F.surface red).Component ⊕ (F.surface red).Component) :
    F.doubleFacetEquiv red ((F.doubleCutSurface red).sewnComponent (F.doubleCutSurface red) v) =
      F.facetClass F red v := rfl

/-- Remaining boundary sides in a double consist of both sets of old
circular binding sides and one circle per original interval side
(BHPW l.478–487, 728–740). -/
def doubleBindingEquiv (red : Bool) :
    ((F.BindingCircle × FacetSide red) ⊕ (F.BindingCircle × FacetSide red)) ⊕
      (F.intervals.Interval × FacetSide red) ≃ F.GluedBinding F × FacetSide red where
  toFun := fun b => match b with
    | .inl (.inl (k, s)) => (.inl k, s)
    | .inl (.inr (k, s)) => (.inr (.inl k), s)
    | .inr (i, s) => (.inr (.inr ⟦i⟧), s)
  invFun := fun (k, s) => match k with
    | .inl k => .inl (.inl (k, s))
    | .inr (.inl k) => .inl (.inr (k, s))
    | .inr (.inr c) => .inr (F.intervals.gluedCircleSelfEquiv c, s)
  left_inv := by
    rintro ((⟨k, s⟩ | ⟨k, s⟩) | ⟨i, s⟩) <;> rfl
  right_inv := by
    rintro ⟨k | (k | c), s⟩
    · rfl
    · rfl
    · exact congrArg (fun c => (Sum.inr (Sum.inr c), s))
        (F.intervals.gluedCircleSelfEquiv.left_inv c)

/-- The two original sets of circular binding sides retain their sewn
facet attachments (BHPW l.478–487, 728–740). -/
theorem doubleBindingEquiv_old (red : Bool)
    (b : (F.BindingCircle × FacetSide red) ⊕ (F.BindingCircle × FacetSide red)) :
    F.doubleBoundary red (F.doubleBindingEquiv red (.inl b)) =
      F.doubleFacetEquiv red
        (((F.doubleCutSurface red).sew (F.doubleCutSurface red)).boundary b) := by
  cases b <;> cases red <;> rfl

/-- Each additional circle attaches to the original interval side
(BHPW Figure 1, l.478–487, 728–740). -/
theorem doubleBindingEquiv_new (red : Bool) (i : F.intervals.Interval) (s : FacetSide red) :
    F.doubleBoundary red (F.doubleBindingEquiv red (.inr (i, s))) =
      F.facetClass F red (.inl (F.segmentFacet red (.inl (i, s)))) := by
  change F.doubleBoundary red (.inr (.inr ⟦i⟧), s) = _
  simpa only [BindingIntervals.circleAt, BindingIntervals.intervalAt_endpoint] using
    F.doubleBoundary_interval red i s

/-- The interval Euler correction counts the actual regular edges in
a glued component (BHPW (2.18), l.597–613). -/
theorem gluedEdgeCount_eq_card (G : WebPrefoam W) (red : Bool) (K : F.GluedFacet G red) :
    F.gluedEdgeCount G red K =
      Nat.card {e : {e : W.Edge // W.redEdge e = red} //
        F.facetClass G red (.inl (F.regularFacet red (.inl e))) = K} := by
  classical
  simp [gluedEdgeCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem card_subtype_sum {X Y : Type} [Finite X] [Finite Y]
    (p : X ⊕ Y → Prop) :
    Nat.card {x // p x} = Nat.card {x // p (.inl x)} + Nat.card {y // p (.inr y)} :=
  (Nat.card_congr Equiv.subtypeSum).trans Nat.card_sum

/-- Each interval side corresponds to exactly one regular edge on its
cut facet. This identifies the added boundary count with the Euler
correction componentwise (BHPW l.478–487, (2.18), l.597–613). -/
theorem double_intervalSideCount (red : Bool) (K : F.GluedFacet F red) :
    Nat.card {s : F.intervals.Interval × FacetSide red //
      F.facetClass F red (.inl (F.segmentFacet red (.inl s))) = K} =
        F.gluedEdgeCount F red K := by
  rw [F.gluedEdgeCount_eq_card F red K]
  exact Nat.card_congr (Equiv.subtypeEquiv (F.corners red).edgeAfterEquiv (fun s => by
    change _ ↔ F.facetClass F red (.inl (F.segmentFacet red
      (.inr ((F.corners red).edgeAfter s)))) = K
    rw [← F.segmentFacet_edgeAfter red s]))

/-- For each actual double facet, the boundary count is that of circle
sewing plus the number of regular interval identifications
(BHPW l.458–487, 597–627, 728–740). -/
theorem double_boundaryCount (red : Bool) (K : F.GluedFacet F red) :
    F.gluedBoundaryCount F F.blueCornersCompatible_self red K =
      ((F.doubleCutSurface red).sew (F.doubleCutSurface red)).boundaryCount
        ((F.doubleFacetEquiv red).symm K) + F.gluedEdgeCount F red K := by
  have hcard := Nat.card_congr (Equiv.subtypeEquiv (F.doubleBindingEquiv red)
    (p := fun b => F.doubleBoundary red (F.doubleBindingEquiv red b) = K)
    (q := fun b => F.doubleBoundary red b = K) (fun b => Iff.rfl))
  change Nat.card {b // F.doubleBoundary red b = K} = _
  rw [← hcard, card_subtype_sum]
  have hold : Nat.card {b : (F.BindingCircle × FacetSide red) ⊕
      (F.BindingCircle × FacetSide red) //
      F.doubleBoundary red (F.doubleBindingEquiv red (.inl b)) = K} =
      ((F.doubleCutSurface red).sew (F.doubleCutSurface red)).boundaryCount
        ((F.doubleFacetEquiv red).symm K) := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun b => by
      rw [F.doubleBindingEquiv_old]
      exact (F.doubleFacetEquiv red).eq_symm_apply.symm)
  have hnew : Nat.card {s : F.intervals.Interval × FacetSide red //
      F.doubleBoundary red (F.doubleBindingEquiv red (.inr s)) = K} =
      F.gluedEdgeCount F red K := by
    simpa only [F.doubleBindingEquiv_new] using F.double_intervalSideCount red K
  exact congrArg₂ (· + ·) hold hnew

open Classical in
/-- The genus of circle sewing realizes the interval Euler formula on
every double facet. Added boundary circles contribute precisely the
regular-edge correction (BHPW l.458–487, 597–627, 728–740). -/
theorem double_sewnGenus_euler (red : Bool) (K : F.GluedFacet F red) :
    F.gluedEulerChar F red K =
      2 - 2 * (((F.doubleCutSurface red).sew (F.doubleCutSurface red)).genus
        ((F.doubleFacetEquiv red).symm K) : ℤ) -
          F.gluedBoundaryCount F F.blueCornersCompatible_self red K := by
  classical
  have hsum := (Equiv.subtypeEquivRight (fun v =>
    (F.doubleFacetEquiv red).eq_symm_apply) :
      {v // (F.doubleCutSurface red).sewnComponent (F.doubleCutSurface red) v =
        (F.doubleFacetEquiv red).symm K} ≃ {v // F.facetClass F red v = K}).sum_comp
    (fun v => Sum.elim (F.surface red).toNilPreFoam.eulerChar
      (F.surface red).toNilPreFoam.eulerChar v.val)
  have hχ := (F.doubleCutSurface red).sew_eulerChar (F.doubleCutSurface red)
    ((F.doubleFacetEquiv red).symm K)
  have hb := F.double_boundaryCount red K
  have he := ((F.doubleCutSurface red).sew (F.doubleCutSurface red)).toNilPreFoam_eulerChar
    ((F.doubleFacetEquiv red).symm K)
  change (∑ v : {v // (F.doubleCutSurface red).sewnComponent (F.doubleCutSurface red) v =
    (F.doubleFacetEquiv red).symm K}, Sum.elim (F.surface red).toNilPreFoam.eulerChar
      (F.surface red).toNilPreFoam.eulerChar v.val) = F.facetSum F red _ _ K at hsum
  have hv : (F.doubleCutSurface red).toNilPreFoam.eulerChar =
      (F.surface red).toNilPreFoam.eulerChar :=
    funext ((F.surface red).reindexBoundary_eulerChar _)
  rw [hv] at hχ
  have hχ' := hχ.trans hsum
  unfold gluedEulerChar
  omega

/-- Both genus conditions hold for doubles of arbitrary prefoams,
including arbitrary binding intervals and circular bindings. Neither
condition is assumed (BHPW l.458–487, 597–627, 728–740). -/
theorem doubleGenus_conditions (red : Bool) (K : F.GluedFacet F red) :
    F.gluedEulerChar F red K +
      F.gluedBoundaryCount F F.blueCornersCompatible_self red K ≤ 2 ∧
    Even (F.gluedEulerChar F red K +
      F.gluedBoundaryCount F F.blueCornersCompatible_self red K) := by
  have he := F.double_sewnGenus_euler red K
  exact ⟨by omega, ⟨1 - (((F.doubleCutSurface red).sew (F.doubleCutSurface red)).genus
    ((F.doubleFacetEquiv red).symm K) : ℤ), by omega⟩⟩

/-- Each actual double facet has a unique nonnegative integral genus,
without a restriction on the common web vertices
(BHPW l.458–487, 597–627, 728–740). -/
theorem existsUnique_doubleGenus (red : Bool) (K : F.GluedFacet F red) :
    ∃! g : ℕ, F.gluedEulerChar F red K = 2 - 2 * (g : ℤ) -
      F.gluedBoundaryCount F F.blueCornersCompatible_self red K :=
  (F.existsUnique_gluedGenus_iff F F.blueCornersCompatible_self red K).mpr
    (F.doubleGenus_conditions red K)

/-- The constructed double cut surface retains the actual components
and ordered binding sides, with the genus established above
(BHPW l.458–487, 597–627, 728–740). -/
def doubleSurface (red : Bool) : FacetSurface (F.GluedBinding F × FacetSide red) where
  Component := F.GluedFacet F red
  genus K := (F.existsUnique_doubleGenus red K).exists.choose
  boundary := F.doubleBoundary red

/-- The double surface satisfies exactly the componentwise interval
Euler formula (BHPW (2.18), l.597–613, 728–740). -/
theorem doubleSurface_eulerChar (red : Bool) (K : F.GluedFacet F red) :
    (F.doubleSurface red).toNilPreFoam.eulerChar K = F.gluedEulerChar F red K :=
  ((F.doubleSurface red).toNilPreFoam_eulerChar K).trans
    (F.existsUnique_doubleGenus red K).exists.choose_spec.symm

/-- The closed abstract double, with all original genera, dots and
binding attachments retained through the proved Euler formula. This
does not assert embedded realization or compatibility with evaluation
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
def closedDouble : ClosedPrefoam where
  Binding := F.GluedBinding F
  blue := F.doubleSurface false
  red := (F.doubleSurface true).reindexBoundary (Equiv.prodPUnit _).symm
  dots := F.gluedDots F

/-- The blue surface of the closed double realizes the interval Euler
correction on every actual facet (BHPW l.597–613, 728–740). -/
theorem closedDouble_blue_eulerChar (K : F.GluedFacet F false) :
    F.closedDouble.blue.toNilPreFoam.eulerChar K = F.gluedEulerChar F false K :=
  F.doubleSurface_eulerChar false K

/-- The red surface of the closed double realizes the same Euler
correction (BHPW l.478–487, 597–613, 728–740). -/
theorem closedDouble_red_eulerChar (K : F.GluedFacet F true) :
    F.closedDouble.red.toNilPreFoam.eulerChar K = F.gluedEulerChar F true K :=
  ((F.doubleSurface true).reindexBoundary_eulerChar (Equiv.prodPUnit _).symm K).trans
    (F.doubleSurface_eulerChar true K)

/-- Every original dot occurs once on each side of the closed double
(BHPW l.458–464, 597–613). -/
theorem closedDouble_sum_dots :
    (∑ K, F.closedDouble.dots K) = 2 * ∑ a, F.dots a := by
  change (∑ K, F.gluedDots F K) = _
  rw [F.sum_gluedDots F]
  omega

/-- On vertex-free webs the interval construction specializes to the
regular-circle double, including the genera selected by uniqueness
(BHPW l.458–487, 728–740). -/
theorem closedDouble_eq_closedCircleComposite [IsEmpty W.Vertex] :
    F.closedDouble = F.closedCircleComposite F := by
  rfl

/-- Consequently the two constructions have exactly the same Blanchet
closed evaluation. This compares these doubles, not arbitrary complementary
closures (BHPW (2.23), l.728–740; F l.1213–1219). -/
theorem closedDouble_eval_eq_circle [IsEmpty W.Vertex] (R : Type*) [CommRing R] :
    F.closedDouble.eval R = (F.closedCircleComposite F).eval R :=
  congrArg (fun S : ClosedPrefoam => S.eval R) F.closedDouble_eq_closedCircleComposite

end ExoticS4.Gl2.Blanchet.WebPrefoam
