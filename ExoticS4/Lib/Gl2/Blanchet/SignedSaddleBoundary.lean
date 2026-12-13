module

public import ExoticS4.Lib.Gl2.Blanchet.BindingIntervalStates
public import ExoticS4.Lib.Gl2.Blanchet.CornerCycles

/-!
# The four local prefoams in the signed red saddle relation

The common boundary of BHPW (2.10), l.514–520, has four vertices,
four blue edges and two red edges. The two interval matchings give the
straight red sheets and the detached red saddle, respectively. The blue
sides are retained in their positive and negative order (Figure 1,
l.478–487). These are abstract cut surfaces, not embedded isotopy classes.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SignedSaddle

/-- Incidence of the common boundary in BHPW (2.10), l.514–520.
Slot zero is red; the second blue edge joins the two rows. -/
def ends : (Bool × Bool) × Fin 3 ≃ (Fin 3 × Bool) × Bool where
  toFun x := ((x.2, x.1.1 ^^ (decide (x.2 = 2) && x.1.2)),
    if x.2 = 0 then x.1.2 else !x.1.2)
  invFun y := ((y.1.2 ^^ (decide (y.1.1 = 2) &&
    (if y.1.1 = 0 then y.2 else !y.2)),
    if y.1.1 = 0 then y.2 else !y.2), y.1.1)
  left_inv := by decide
  right_inv := by decide

/-- The four-vertex boundary of the saddle replacement
(BHPW (2.10), l.514–520). Each red edge is parallel to a blue edge. -/
abbrev web : BicoloredWeb where
  Vertex := Bool × Bool
  Edge := Fin 3 × Bool
  Circle := Empty
  ends := ends
  orientation_one := by decide
  orientation_two := by decide
  redEdge e := decide (e.1 = 0)
  redCircle := Empty.elim
  red_ends := by decide

instance : Fintype web.BlueEdge :=
  inferInstanceAs (Fintype {e : Fin 3 × Bool // decide (e.1 = 0) = false})

instance : DecidableEq web.BlueEdge :=
  inferInstanceAs (DecidableEq {e : Fin 3 × Bool // decide (e.1 = 0) = false})

instance : Fintype web.RedEdge :=
  inferInstanceAs (Fintype {e : Fin 3 × Bool // decide (e.1 = 0) = true})

instance : DecidableEq web.RedEdge :=
  inferInstanceAs (DecidableEq {e : Fin 3 × Bool // decide (e.1 = 0) = true})

/-- `false` is the straight binding matching and `true` is the saddle
matching, with both orientations fixed by the common web
(BHPW (2.10), l.514–520). -/
abbrev intervals (saddle : Bool) : BindingIntervals web where
  Interval := Bool
  endpoint := (show (Bool × Bool) ≃ (Bool × Bool) from
    { toFun x := (x.1 ^^ (saddle && x.2), x.2)
      invFun x := (x.1 ^^ (saddle && x.2), x.2)
      left_inv := by decide +revert
      right_inv := by decide +revert })
  orientation := by decide +revert

instance : DecidableEq web.Vertex := inferInstanceAs (DecidableEq (Bool × Bool))

instance (saddle : Bool) : Fintype ((intervals saddle).Segment false) :=
  inferInstanceAs (Fintype ((Bool × Fin 2) ⊕ web.BlueEdge))

instance (saddle : Bool) : Fintype ((intervals saddle).Segment true) :=
  inferInstanceAs (Fintype ((Bool × Unit) ⊕ web.RedEdge))

instance (saddle : Bool) : DecidableEq ((intervals saddle).Segment false) :=
  inferInstanceAs (DecidableEq ((Bool × Fin 2) ⊕ web.BlueEdge))

instance (saddle : Bool) : DecidableEq ((intervals saddle).Segment true) :=
  inferInstanceAs (DecidableEq ((Bool × Unit) ⊕ web.RedEdge))

/-- The edge before a positive or negative blue binding side. The middle
blue disk of the straight diagram is positive exactly when
`centralPositive = true`, distinguishing the two versions of BHPW
(2.10), l.514–520 and Remark 2.7, l.518–523. -/
def blueBefore (centralPositive : Bool) : Bool × Fin 2 ≃ web.BlueEdge where
  toFun x := ⟨(if decide (x.2 = 1) ^^ centralPositive then 2 else 1, x.1), by
    decide +revert⟩
  invFun e := (e.val.2, if decide (e.val.1 = 2) ^^ centralPositive then 1 else 0)
  left_inv := by decide +revert
  right_inv := by decide +revert

/-- The edge after each blue binding side. The saddle changes its
terminal vertex, while preserving the side at every boundary vertex
(BHPW Figure 1, l.478–487, (2.10), l.514–520). -/
def blueAfter (saddle centralPositive : Bool) : Bool × Fin 2 ≃ web.BlueEdge where
  toFun x := ⟨(if decide (x.2 = 1) ^^ centralPositive then 2 else 1,
    (x.1 ^^ saddle) ^^ (decide (x.2 = 1) ^^ centralPositive)), by decide +revert⟩
  invFun e := ((e.val.2 ^^ decide (e.val.1 = 2)) ^^ saddle,
    if decide (e.val.1 = 2) ^^ centralPositive then 1 else 0)
  left_inv := by decide +revert
  right_inv := by decide +revert

/-- The unique red edge before each red binding side
(BHPW Figure 1, l.478–487, (2.10), l.514–520). -/
def redBefore (saddle : Bool) : Bool × Unit ≃ web.RedEdge where
  toFun x := ⟨(0, x.1 ^^ saddle), rfl⟩
  invFun e := (e.val.2 ^^ saddle, ())
  left_inv := by decide +revert
  right_inv := by decide +revert

/-- The unique red edge after each red binding side
(BHPW (2.10), l.514–520). -/
def redAfter : Bool × Unit ≃ web.RedEdge where
  toFun x := ⟨(0, x.1), rfl⟩
  invFun e := (e.val.2, ())
  left_inv := by decide
  right_inv := by decide

/-- A cut boundary alternates a binding side and a regular edge. The
before and after bijections specify its actual boundary permutation
(BHPW l.458–487). -/
def alternatingNext {A B : Type} (before after : A ≃ B) : Equiv.Perm (A ⊕ B) where
  toFun := Sum.elim (Sum.inr ∘ after) (Sum.inl ∘ before.symm)
  invFun := Sum.elim (Sum.inr ∘ before) (Sum.inl ∘ after.symm)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

/-- Blue corner cycles of the straight or saddle prefoam, with their
ordered sides (BHPW (2.10), l.514–520). -/
def blueCorners (saddle centralPositive : Bool) : FacetCorners web (intervals saddle) false where
  next := alternatingNext (blueBefore centralPositive) (blueAfter saddle centralPositive)
  junction := by
    simp only [BindingIntervals.vertex, TauCeti.ClosedWeb.incident_def]
    decide +revert

/-- Red corner cycles: two disks before detachment and one disk after
it (BHPW (2.10), l.514–520). -/
def redCorners (saddle : Bool) : FacetCorners web (intervals saddle) true where
  next := alternatingNext (redBefore saddle) redAfter
  junction := by
    simp only [BindingIntervals.vertex, TauCeti.ClosedWeb.incident_def]
    decide +revert

/-- The three blue disks are distinguished by the regular boundary
edges they contain (BHPW (2.10), l.514–520). -/
def blueLabel (saddle centralPositive : Bool) : (intervals saddle).Segment false → Fin 3 :=
  Sum.elim (fun x : Bool × Fin 2 =>
    if (decide (x.2 = 1) ^^ centralPositive) = !saddle then 0 else if x.1 then 2 else 1)
    (fun e : web.BlueEdge => if e.val.1 = (if saddle then 1 else 2) then 0
      else if e.val.2 then 2 else 1)

/-- One regular boundary edge on each blue disk
(BHPW (2.10), l.514–520). -/
def blueRepresentative (saddle : Bool) (c : Fin 3) :
    (intervals saddle).Segment false :=
  .inr ⟨(if c = 0 then (if saddle then 1 else 2) else (if saddle then 2 else 1),
    decide (c = 2)), by decide +revert⟩

/-- The disk label is constant on each actual blue boundary walk
(BHPW l.458–487, (2.10), l.514–520). -/
theorem blueLabel_next (saddle centralPositive : Bool) (a : (intervals saddle).Segment false) :
    blueLabel saddle centralPositive ((blueCorners saddle centralPositive).next a) =
      blueLabel saddle centralPositive a := by decide +revert

/-- A bounded power supplies a same-cycle witness without computing
an infinite orbit (BHPW l.458–487). -/
theorem sameCycle_of_fin_power {A : Type} (p : Equiv.Perm A) (a b : A)
    (h : ∃ i : Fin 4, (p ^ i.val) a = b) : p.SameCycle a b :=
  h.elim (fun i hi => ⟨(i.val : ℤ), by simpa using hi⟩)

/-- Every blue boundary segment belongs to its specified disk, with an
explicit orbit of at most four segments (BHPW (2.10), l.514–520). -/
theorem blueRepresentative_sameCycle (saddle centralPositive : Bool)
    (a : (intervals saddle).Segment false) :
    (blueCorners saddle centralPositive).next.SameCycle
      (blueRepresentative saddle (blueLabel saddle centralPositive a)) a :=
  sameCycle_of_fin_power _ _ _ (by decide +revert)

/-- The actual blue corner cycles are the three disks in either local
prefoam. No facet count is assumed (BHPW (2.10), l.514–520). -/
def blueCircleEquiv (saddle centralPositive : Bool) :
    (blueCorners saddle centralPositive).Circle ≃ Fin 3 where
  toFun := BoundaryCycles.lift _ (blueLabel saddle centralPositive)
    (blueLabel_next saddle centralPositive)
  invFun c := ⟦blueRepresentative saddle c⟧
  left_inv c := Quotient.inductionOn c (fun a =>
    Quotient.sound (blueRepresentative_sameCycle saddle centralPositive a))
  right_inv := by decide +revert

/-- Red disk labels before and after the saddle
(BHPW (2.10), l.514–520). -/
def redLabel (saddle : Bool) : (intervals saddle).Segment true → Fin (if saddle then 1 else 2) :=
  Sum.elim (fun x : Bool × Unit =>
    ⟨if saddle then 0 else if x.1 then 1 else 0, by decide +revert⟩)
    (fun e : web.RedEdge =>
      ⟨if saddle then 0 else if e.val.2 then 1 else 0, by decide +revert⟩)

/-- A regular edge on every actual red disk
(BHPW (2.10), l.514–520). -/
def redRepresentative (saddle : Bool) (c : Fin (if saddle then 1 else 2)) :
    (intervals saddle).Segment true := .inr ⟨(0, decide (c.val = 1)), rfl⟩

/-- The red disk label is constant on the actual boundary walk
(BHPW (2.10), l.514–520). -/
theorem redLabel_next (saddle : Bool) (a : (intervals saddle).Segment true) :
    redLabel saddle ((redCorners saddle).next a) = redLabel saddle a := by decide +revert

/-- The red disk representatives account for all boundary segments
(BHPW (2.10), l.514–520). -/
theorem redRepresentative_sameCycle (saddle : Bool) (a : (intervals saddle).Segment true) :
    (redCorners saddle).next.SameCycle (redRepresentative saddle (redLabel saddle a)) a :=
  sameCycle_of_fin_power _ _ _ (by decide +revert)

/-- The actual red corner cycles are two disks before the saddle and
one disk afterward (BHPW (2.10), l.514–520). -/
def redCircleEquiv (saddle : Bool) :
    (redCorners saddle).Circle ≃ Fin (if saddle then 1 else 2) where
  toFun := BoundaryCycles.lift _ (redLabel saddle) (redLabel_next saddle)
  invFun c := ⟦redRepresentative saddle c⟧
  left_inv c := Quotient.inductionOn c (fun a =>
    Quotient.sound (redRepresentative_sameCycle saddle a))
  right_inv := by decide +revert

/-- The blue cut boundary contains precisely three circles, with the
actual cycles rather than an assigned count (BHPW (2.10), l.514–520). -/
theorem card_blueCircle (saddle centralPositive : Bool) :
    Nat.card (blueCorners saddle centralPositive).Circle = 3 :=
  (Nat.card_congr (blueCircleEquiv saddle centralPositive)).trans (Nat.card_fin 3)

/-- The saddle joins the two actual red disks into one
(BHPW (2.10), l.514–520). -/
theorem card_redCircle (saddle : Bool) :
    Nat.card (redCorners saddle).Circle = if saddle then 1 else 2 :=
  (Nat.card_congr (redCircleEquiv saddle)).trans (Nat.card_fin _)

/-- The next blue edge is exactly the explicitly specified edge,
including its positive or negative side (BHPW l.478–487, 514–520). -/
theorem blue_edgeAfter (saddle centralPositive : Bool) (s : Bool × Fin 2) :
    (blueCorners saddle centralPositive).edgeAfter s = blueAfter saddle centralPositive s :=
  Sum.inr_injective ((blueCorners saddle centralPositive).next_edgeAfter s).symm

/-- The preceding blue edge is exactly the explicitly specified edge
(BHPW l.478–487, 514–520). -/
theorem blue_edgeBefore (saddle centralPositive : Bool) (s : Bool × Fin 2) :
    (blueCorners saddle centralPositive).edgeBefore s = blueBefore centralPositive s := by
  apply (blueBefore centralPositive).symm.injective
  exact (@Sum.inl_injective (Bool × Fin 2) web.BlueEdge _ _
    ((blueCorners saddle centralPositive).next_edgeBefore s)).trans
      ((blueBefore centralPositive).symm_apply_apply s).symm

/-- Both colors of the cut-boundary data of BHPW (2.10), l.514–520. -/
def corners (saddle centralPositive : Bool) : (red : Bool) → FacetCorners web (intervals saddle) red
  | false => blueCorners saddle centralPositive
  | true => redCorners saddle

/-- The four actual local prefoams in the cut-surface model. All facets
are undotted disks, and there are no circular bindings. The two flags
choose the saddle replacement and the ordered blue sides, respectively
(BHPW (2.10), l.514–520). -/
def foam (saddle centralPositive : Bool) : WebPrefoam web where
  intervals := intervals saddle
  BindingCircle := Empty
  corners := corners saddle centralPositive
  surface red := @ThetaPrefoam.diskFacets ((corners saddle centralPositive red).Boundary Empty)
    ((corners saddle centralPositive red).instFintypeBoundaryOfFinite Empty)
  dots _ := 0

/-- There are no circular bindings or vertex-free circles in a local
saddle diagram. Its cut boundary consists exactly of the corner cycles
(BHPW (2.10), l.514–520). -/
def boundaryEquiv (saddle centralPositive red : Bool) :
    (corners saddle centralPositive red).Boundary Empty ≃
      (corners saddle centralPositive red).Circle :=
  (Equiv.emptySum _ _).trans (Equiv.emptySum _ _)

/-- Use the cut-boundary enumeration of the local prefoam on both colors
(BHPW l.458–487, 514–520). -/
local instance (saddle centralPositive red : Bool) :
    Fintype (((foam saddle centralPositive).corners red).Boundary
      (foam saddle centralPositive).BindingCircle) :=
  ((foam saddle centralPositive).corners red).instFintypeBoundaryOfFinite _

/-- The three actual blue facet components are disks; the count follows
from their complete boundary cycles (BHPW (2.10), l.514–520). -/
theorem card_blueComponent (saddle centralPositive : Bool) :
    Nat.card ((foam saddle centralPositive).surface false).Component = 3 :=
  (Nat.card_congr ((boundaryEquiv saddle centralPositive false).trans
    (blueCircleEquiv saddle centralPositive))).trans (Nat.card_fin 3)

/-- The actual red facet components are two disks before the saddle
and one disk afterward (BHPW (2.10), l.514–520). -/
theorem card_redComponent (saddle centralPositive : Bool) :
    Nat.card ((foam saddle centralPositive).surface true).Component = if saddle then 1 else 2 :=
  (Nat.card_congr ((boundaryEquiv saddle centralPositive true).trans
    (redCircleEquiv saddle))).trans (Nat.card_fin _)

/-- The adjacent blue edge at a boundary vertex, with its actual
ordered side. It is independent of the binding matching
(BHPW Figure 1, l.478–487, (2.10), l.514–520). -/
def adjacentEdge (centralPositive : Bool) (v : Bool × Bool) (s : Fin 2) : web.BlueEdge :=
  ⟨(if decide (s = 1) ^^ centralPositive then 2 else 1,
    v.1 ^^ (v.2 && (decide (s = 1) ^^ centralPositive))), by decide +revert⟩

/-- Each local prefoam has the specified positive and negative blue
edge at every boundary vertex (BHPW l.478–487, 514–520). -/
theorem foam_blueEdgeAt (saddle centralPositive : Bool) (v : Bool × Bool) (s : Fin 2) :
    (foam saddle centralPositive).blueEdgeAt v s = adjacentEdge centralPositive v s := by
  simp only [WebPrefoam.blueEdgeAt, foam, corners]
  simp only [blue_edgeAfter, blue_edgeBefore]
  decide +revert

/-- The saddle replacement preserves the ordered blue boundary at all
four vertices. Thus either local prefoam can be closed against exactly
the same prefoams (BHPW (2.10), l.514–520, l.774). -/
theorem foam_blueCornersCompatible (saddle saddle' centralPositive : Bool) :
    (foam saddle centralPositive).BlueCornersCompatible (foam saddle' centralPositive) :=
  fun v s => (foam_blueEdgeAt saddle centralPositive v s).trans
    (foam_blueEdgeAt saddle' centralPositive v s).symm

/-- Compatibility with any closing prefoam is unchanged by the saddle
replacement (BHPW (2.10), l.514–520, l.774). -/
theorem compatible_iff (centralPositive : Bool) (G : WebPrefoam web) :
    (foam false centralPositive).BlueCornersCompatible G ↔
      (foam true centralPositive).BlueCornersCompatible G := by
  simp only [WebPrefoam.BlueCornersCompatible, foam_blueEdgeAt]

end ExoticS4.Gl2.Blanchet.SignedSaddle
