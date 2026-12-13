module

public import ExoticS4.Lib.Gl2.Blanchet.ClosedBindings
public import ExoticS4.Lib.Gl2.Blanchet.FacetIdentifications

/-!
# Cut-facet components under whole-boundary gluing

Identify the regular edges and circles of two prefoams with the same web
boundary, reflecting the second prefoam. Connected cut-facet components are
the quotient of the original components by these identifications. Bindings
are boundary curves of the cut surfaces, so they do not identify facets.
This is the facet incidence part of BHPW l.458–487, 597–627, 728–740 and
the foam category used in F l.1213–1219, 1272–1283.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace BicoloredWeb

/-- Regular intervals and vertex-free circles of one color, along which
cut surfaces are identified (BHPW l.458–487, 597–603). -/
abbrev Regular (W : BicoloredWeb) (red : Bool) :=
  {e : W.Edge // W.redEdge e = red} ⊕ W.CircleOf red

instance (W : BicoloredWeb) (red : Bool) : Fintype {e : W.Edge // W.redEdge e = red} :=
  Fintype.ofFinite _

instance (W : BicoloredWeb) (red : Bool) : Fintype (W.Regular red) := Fintype.ofFinite _

/-- The unique red edge incident to a web vertex
(BHPW l.393–403, 478–487). -/
def redEdgeAt (W : BicoloredWeb) (v : W.Vertex) : W.RedEdge :=
  ⟨(W.ends (v, 0)).1, by simpa using W.red_ends v 0⟩

/-- A red edge is the distinguished edge at either endpoint, even when
the web has loops or multiple edges (BHPW l.393–403, 478–487). -/
theorem redEdgeAt_incident (W : BicoloredWeb) (e : W.RedEdge) (b : Bool) :
    W.redEdgeAt (W.toClosedWeb.incident (e.val, b)) = e := by
  obtain ⟨i, hi⟩ := (W.toClosedWeb.incident_eq_iff (e.val, b)
    (W.toClosedWeb.incident (e.val, b))).mp rfl
  have h0 : i = 0 := of_decide_eq_true
    ((W.red_ends _ i).symm.trans
      ((congrArg (fun p => W.redEdge p.1) hi).trans e.property))
  exact Subtype.ext (congrArg Prod.fst (h0 ▸ hi))

end BicoloredWeb

namespace FacetCorners

variable {W : BicoloredWeb} {I : BindingIntervals W} {red : Bool}
  (C : FacetCorners W I red)

/-- Passing a corner stays on the same cut-boundary circle
(BHPW l.458–487). -/
theorem circle_next (a : I.Segment red) :
    (⟦C.next a⟧ : C.Circle) = ⟦a⟧ :=
  Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (x := a))

end FacetCorners

namespace WebPrefoam

variable {W : BicoloredWeb} (F G : WebPrefoam W) (red : Bool)

/-- The cut facet containing a boundary segment, through its boundary
cycle (BHPW l.458–487). -/
def segmentFacet (a : F.intervals.Segment red) : (F.surface red).Component :=
  (F.surface red).boundary (.inr (.inr ⟦a⟧))

/-- Consecutive boundary segments belong to the same cut facet
(BHPW l.458–487). -/
theorem segmentFacet_next (a : F.intervals.Segment red) :
    F.segmentFacet red ((F.corners red).next a) = F.segmentFacet red a :=
  congrArg (fun c => (F.surface red).boundary (.inr (.inr c)))
    ((F.corners red).circle_next a)

/-- The cut facet incident to a regular gluing interval or circle
(BHPW l.458–487, 597–603). -/
def regularFacet : W.Regular red → (F.surface red).Component :=
  Sum.elim (fun e => F.segmentFacet red (.inr e))
    (fun c => (F.surface red).boundary (.inr (.inl c)))

/-- Only the two facets incident to the same regular web component are
identified. In particular no identification is made across a binding
(BHPW l.458–487, 597–603). -/
def FacetIdentification
    (a b : (F.surface red).Component ⊕ (G.surface red).Component) : Prop :=
  ∃ e : W.Regular red, a = .inl (F.regularFacet red e) ∧ b = .inr (G.regularFacet red e)

/-- Facet identifications along regular web intervals
(BHPW l.458–487, 597–603). -/
def FacetIntervalIdentification
    (a b : (F.surface red).Component ⊕ (G.surface red).Component) : Prop :=
  ∃ e : {e : W.Edge // W.redEdge e = red},
    a = .inl (F.regularFacet red (.inl e)) ∧ b = .inr (G.regularFacet red (.inl e))

/-- Facet identifications along vertex-free web circles
(BHPW l.458–487, 597–603). -/
def FacetCircleIdentification
    (a b : (F.surface red).Component ⊕ (G.surface red).Component) : Prop :=
  ∃ c : W.CircleOf red,
    a = .inl (F.regularFacet red (.inr c)) ∧ b = .inr (G.regularFacet red (.inr c))

/-- Interval and circle identifications exhaust the actual regular
boundary components (BHPW l.458–487, 597–603). -/
theorem facetIdentification_iff
    (a b : (F.surface red).Component ⊕ (G.surface red).Component) :
    F.FacetIdentification G red a b ↔
      F.FacetIntervalIdentification G red a b ∨ F.FacetCircleIdentification G red a b :=
  ⟨fun ⟨e, h⟩ => match e with
    | .inl e => Or.inl ⟨e, h⟩
    | .inr c => Or.inr ⟨c, h⟩,
    fun h => h.elim (fun ⟨e, h⟩ => ⟨.inl e, h⟩) (fun ⟨c, h⟩ => ⟨.inr c, h⟩)⟩

/-- Connected cut facets after gluing the whole boundary web to the
reflected second prefoam. Closed components without regular boundary
remain separate (BHPW l.458–487, 597–603, 728–740). -/
abbrev GluedFacet := Quot (F.FacetIdentification G red)

instance : Finite (F.GluedFacet G red) := inferInstance

instance : Fintype (F.GluedFacet G red) := Fintype.ofFinite _

/-- The image of an original cut facet in the glued surface
(BHPW l.458–487, 597–603). -/
def facetClass : (F.surface red).Component ⊕ (G.surface red).Component → F.GluedFacet G red :=
  Quot.mk _

/-- Identifying regular intervals and then regular circles constructs
the same cut-facet components as whole-boundary gluing. This is the
component part of successive gluing, with all identifications retained
(BHPW l.458–487, 597–627; F l.1213–1219). -/
def facetStages : F.GluedFacet G red ≃
    Quot (FacetIdentifications.remaining (F.FacetIntervalIdentification G red)
      (F.FacetCircleIdentification G red)) :=
  (Quot.congrRight (F.facetIdentification_iff G red)).trans
    (FacetIdentifications.successiveEquivUnion
      (F.FacetIntervalIdentification G red) (F.FacetCircleIdentification G red)).symm

/-- The equivalence for successive gluing preserves every original
cut facet (BHPW l.458–487, 597–627). -/
@[simp] theorem facetStages_facetClass
    (a : (F.surface red).Component ⊕ (G.surface red).Component) :
    F.facetStages G red (F.facetClass G red a) =
      Quot.mk _ (Quot.mk (F.FacetIntervalIdentification G red) a) := rfl

/-- The two original facets on a regular web component have the same
glued component (BHPW l.458–487, 597–603). -/
theorem facetClass_regular (e : W.Regular red) :
    F.facetClass G red (.inl (F.regularFacet red e)) =
      F.facetClass G red (.inr (G.regularFacet red e)) :=
  Quot.sound ⟨e, rfl, rfl⟩

/-- Two original facets lie in the same glued component precisely when
regular boundary identifications join them (BHPW l.458–487, 597–603). -/
theorem facetClass_eq_iff (a b : (F.surface red).Component ⊕ (G.surface red).Component) :
    F.facetClass G red a = F.facetClass G red b ↔
      Relation.EqvGen (F.FacetIdentification G red) a b :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- Maps agreeing on every actual regular edge and circle descend to
the glued cut facets (BHPW l.458–487, 597–603). -/
def liftFacet {X : Type*} (f : (F.surface red).Component → X)
    (g : (G.surface red).Component → X)
    (h : ∀ e, f (F.regularFacet red e) = g (G.regularFacet red e)) :
    F.GluedFacet G red → X :=
  Quot.lift (Sum.elim f g) (fun _ _ ⟨e, ha, hb⟩ => ha ▸ hb ▸ h e)

/-- Exchanging the two prefoams preserves the glued cut-facet components
(BHPW l.458–487, 597–627). -/
def swapFacet : F.GluedFacet G red → G.GluedFacet F red :=
  F.liftFacet G red (fun a => G.facetClass F red (.inr a))
    (fun b => G.facetClass F red (.inl b))
    (fun e => (G.facetClass_regular F red e).symm)

/-- Interchanging the original prefoams gives an equivalence of the
constructed cut-facet components (BHPW l.458–487, 597–627). -/
def gluedFacetSwap : F.GluedFacet G red ≃ G.GluedFacet F red where
  toFun := F.swapFacet G red
  invFun := G.swapFacet F red
  left_inv := Quot.ind (fun a => match a with
    | .inl _ => rfl
    | .inr _ => rfl)
  right_inv := Quot.ind (fun a => match a with
    | .inl _ => rfl
    | .inr _ => rfl)

/-- A red boundary segment and the red web edge at its terminal vertex
belong to the same cut facet (BHPW Figure 1, l.478–487). -/
theorem segmentFacet_red_terminal (a : F.intervals.Segment true) :
    F.segmentFacet true a = F.regularFacet true
      (.inl (W.redEdgeAt (F.intervals.vertex true a true))) := by
  cases a with
  | inl s =>
    have ha := (F.corners true).next_alternates (.inl s)
    cases hn : (F.corners true).next (.inl s) with
    | inl t => simp [hn] at ha
    | inr e =>
      have hj : W.redEdgeAt (F.intervals.vertex true (.inl s) true) = e :=
        (congrArg W.redEdgeAt ((F.corners true).junction (.inl s)).symm).trans
          (by simpa only [hn, BindingIntervals.vertex] using W.redEdgeAt_incident e false)
      simpa only [hn, hj, regularFacet, Sum.elim_inl] using (F.segmentFacet_next true (.inl s)).symm
  | inr e =>
    exact congrArg (fun e => F.segmentFacet true (.inr e))
      (W.redEdgeAt_incident e true).symm

/-- The same red cut facet meets the initial vertex of a boundary segment
(BHPW Figure 1, l.478–487). -/
theorem segmentFacet_red_initial (a : F.intervals.Segment true) :
    F.segmentFacet true a = F.regularFacet true
      (.inl (W.redEdgeAt (F.intervals.vertex true a false))) := by
  simpa only [← (F.corners true).junction ((F.corners true).next.symm a),
    Equiv.apply_symm_apply] using
    (F.segmentFacet_next true ((F.corners true).next.symm a)).trans
      (F.segmentFacet_red_terminal ((F.corners true).next.symm a))

/-- The red facet at a vertex is unchanged by following its interval
binding (BHPW Figure 1, l.478–487). -/
theorem regularFacet_red_pairing (v : W.Vertex) :
    F.regularFacet true (.inl (W.redEdgeAt (F.intervals.pairing v))) =
      F.regularFacet true (.inl (W.redEdgeAt v)) := by
  obtain ⟨⟨i, b⟩, rfl⟩ := F.intervals.endpoint.surjective v
  have h := (F.segmentFacet_red_initial (.inl (i, ()))).symm.trans
    (F.segmentFacet_red_terminal (.inl (i, ())))
  cases b with
  | false => simpa only [BindingIntervals.pairing_endpoint, BindingIntervals.vertex,
      Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false] using h
  | true => simpa only [BindingIntervals.pairing_endpoint, BindingIntervals.vertex,
      Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false] using h.symm

/-- The glued red facet incident to a vertex of the common web
(BHPW Figure 1, l.478–487). -/
def redFacetAt (v : W.Vertex) : F.GluedFacet G true :=
  F.facetClass G true (.inl (F.regularFacet true (.inl (W.redEdgeAt v))))

/-- Exchanging prefoams retains the glued red facet at every vertex
(BHPW Figure 1, l.478–487). -/
theorem redFacetAt_swap (v : W.Vertex) :
    F.gluedFacetSwap G true (F.redFacetAt G v) = G.redFacetAt F v :=
  (G.facetClass_regular F true (.inl (W.redEdgeAt v))).symm

/-- Following a first-side binding does not change its attached red
facet (BHPW Figure 1, l.478–487). -/
theorem redFacetAt_pairing_left (v : W.Vertex) :
    F.redFacetAt G (F.intervals.pairing v) = F.redFacetAt G v :=
  congrArg (fun K => F.facetClass G true (.inl K)) (F.regularFacet_red_pairing v)

/-- Following a reflected second-side binding does not change its
attached red facet (BHPW Figure 1, l.478–487). -/
theorem redFacetAt_pairing_right (v : W.Vertex) :
    F.redFacetAt G (G.intervals.pairing v) = F.redFacetAt G v :=
  (F.facetClass_regular G true (.inl (W.redEdgeAt (G.intervals.pairing v)))).trans
    ((congrArg (fun K => F.facetClass G true (.inr K)) (G.regularFacet_red_pairing v)).trans
      (F.facetClass_regular G true (.inl (W.redEdgeAt v))).symm)

/-- Each connected circular binding obtained from intervals has a
well-defined attached red cut facet (BHPW l.458–487, 728–740). -/
def redComponentAttachment : F.intervals.GluedComponent G.intervals → F.GluedFacet G true :=
  Quot.lift (F.redFacetAt G) (fun v _ h =>
    h.elim
      (fun h => (F.redFacetAt_pairing_left G v).symm.trans (congrArg (F.redFacetAt G) h))
      (fun h => (F.redFacetAt_pairing_right G v).symm.trans (congrArg (F.redFacetAt G) h)))

/-- The attachment of a newly closed binding uses its constructed
connected component, without choosing a vertex (BHPW l.458–487, 728–740). -/
def newRedAttachment (c : F.intervals.GluedCircle G.intervals) : F.GluedFacet G true :=
  F.redComponentAttachment G (F.intervals.circleToComponent G.intervals c)

/-- The new attachment agrees with the incident red facet at every
vertex of the circular binding (BHPW Figure 1, l.478–487, (2.23), l.728–740). -/
theorem newRedAttachment_circleAt (v : W.Vertex) :
    F.newRedAttachment G (F.intervals.circleAt G.intervals v) = F.redFacetAt G v :=
  congrArg (F.redComponentAttachment G) (F.intervals.componentAt_initial G.intervals v)

/-- The red attachment of each newly closed binding is independent
of which prefoam supplies its initial intervals
(BHPW Figure 1, l.478–487, (2.23), l.728–740). -/
theorem newRedAttachment_swap (c : F.intervals.GluedCircle G.intervals) :
    G.newRedAttachment F (F.intervals.gluedCircleSwap G.intervals c) =
      F.gluedFacetSwap G true (F.newRedAttachment G c) := by
  induction c using Quotient.inductionOn with
  | h i =>
    have h := (F.redFacetAt_swap G (F.intervals.endpoint (i, false))).symm
    have hi : F.intervals.circleAt G.intervals (F.intervals.endpoint (i, false)) =
        (⟦i⟧ : F.intervals.GluedCircle G.intervals) := by
      simp only [BindingIntervals.circleAt, BindingIntervals.intervalAt_endpoint]
    simpa only [← hi, BindingIntervals.gluedCircleSwap_circleAt,
      newRedAttachment_circleAt] using h

/-- Red boundary attachments for all old and new circular bindings
after whole-boundary gluing (BHPW l.458–487, 728–740). -/
def gluedRedBoundary : F.GluedBinding G → F.GluedFacet G true :=
  Sum.elim (fun k => F.facetClass G true (.inl ((F.surface true).boundary (.inl (k, ())))))
    (Sum.elim (fun k => F.facetClass G true (.inr ((G.surface true).boundary (.inl (k, ())))))
      (F.newRedAttachment G))

/-- Exchanging the prefoams preserves all red boundary attachments,
including old circular bindings on both sides and the new interval
circles (BHPW l.458–487, 728–740). -/
theorem gluedRedBoundary_swap (k : F.GluedBinding G) :
    G.gluedRedBoundary F (F.gluedBindingSwap G k) =
      F.gluedFacetSwap G true (F.gluedRedBoundary G k) :=
  match k with
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr c) => F.newRedAttachment_swap G c

/-- The new red boundary attachment retains the actual facet on each
first-side binding interval (BHPW Figure 1, l.478–487, (2.23), l.728–740). -/
theorem gluedRedBoundary_interval (i : F.intervals.Interval) :
    F.gluedRedBoundary G
      (.inr (.inr (F.intervals.circleAt G.intervals (F.intervals.endpoint (i, false))))) =
      F.facetClass G true (.inl (F.segmentFacet true (.inl (i, ())))) := by
  exact (F.newRedAttachment_circleAt G _).trans
    (congrArg (fun K => F.facetClass G true (.inl K))
      (F.segmentFacet_red_terminal (.inl (i, ()))).symm)

open Classical in
/-- Sum an additive decoration over the original facets in a glued
component. This constructs dot counts and the original Euler contribution
without additional gluing data (BHPW l.458–487, 597–613, 728–740). -/
def facetSum {M : Type*} [AddCommMonoid M]
    (f : (F.surface red).Component → M) (g : (G.surface red).Component → M)
    (K : F.GluedFacet G red) : M :=
  ∑ a : {a // F.facetClass G red a = K}, Sum.elim f g a.val

/-- Gluing does not create or discard any additive facet decoration
(BHPW l.458–487, 597–613). -/
theorem sum_facetSum {M : Type*} [AddCommMonoid M]
    (f : (F.surface red).Component → M) (g : (G.surface red).Component → M) :
    ∑ K, F.facetSum G red f g K = ∑ a, f a + ∑ b, g b := by
  classical
  exact (Fintype.sum_fiberwise (F.facetClass G red) (Sum.elim f g)).trans
    (Fintype.sum_sum_type (Sum.elim f g))

/-- Dots on each glued blue facet are exactly the dots on its original
components (BHPW l.458–464, 597–613). -/
def gluedDots : F.GluedFacet G false → ℕ := F.facetSum G false F.dots G.dots

/-- The total number of dots is additive under whole-boundary gluing
(BHPW l.458–464, 597–613). -/
theorem sum_gluedDots : ∑ K, F.gluedDots G K = ∑ a, F.dots a + ∑ b, G.dots b :=
  F.sum_facetSum G false F.dots G.dots

open Classical in
/-- Regular intervals identified in a given glued cut facet. Each
interval contributes one to the Euler correction; regular circles
contribute zero (BHPW l.458–487, (2.18), l.597–613). -/
def gluedEdgeCount (K : F.GluedFacet G red) : ℕ :=
  ∑ e : {e : W.Edge // W.redEdge e = red},
    if F.facetClass G red (.inl (F.regularFacet red (.inl e))) = K then 1 else 0

/-- Every regular gluing interval is counted exactly once
(BHPW l.458–487, (2.18), l.597–613). -/
theorem sum_gluedEdgeCount : ∑ K, F.gluedEdgeCount G red K =
    Nat.card {e : W.Edge // W.redEdge e = red} := by
  classical
  simp only [gluedEdgeCount, Finset.sum_comm, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

/-- The Euler characteristic prescribed by cellular gluing on each
constructed component: add the original cut-facet Euler characteristics
and subtract the number of glued regular intervals. Circle gluing has
Euler correction zero. Realizing this integer by the genera of all
remaining boundary cycles is a further step (BHPW l.458–487, (2.18),
l.597–613; F l.1213–1219). -/
def gluedEulerChar (K : F.GluedFacet G red) : ℤ :=
  F.facetSum G red (F.surface red).toNilPreFoam.eulerChar
    (G.surface red).toNilPreFoam.eulerChar K - F.gluedEdgeCount G red K

/-- The total Euler characteristic for gluing retains every cut-facet
and every regular interval, with no correction for regular circles
(BHPW (2.18), l.597–613; F l.1213–1219). -/
theorem sum_gluedEulerChar : ∑ K, F.gluedEulerChar G red K =
    (∑ a : (F.surface red).Component, (F.surface red).toNilPreFoam.eulerChar a) +
      (∑ b : (G.surface red).Component, (G.surface red).toNilPreFoam.eulerChar b) -
      Nat.card {e : W.Edge // W.redEdge e = red} := by
  simp only [gluedEulerChar, Finset.sum_sub_distrib,
    ← Nat.cast_sum, F.sum_gluedEdgeCount]
  exact congrArg (fun z : ℤ => z - Nat.card {e : W.Edge // W.redEdge e = red})
    (F.sum_facetSum G red (F.surface red).toNilPreFoam.eulerChar
      (G.surface red).toNilPreFoam.eulerChar)

end WebPrefoam

end ExoticS4.Gl2.Blanchet
