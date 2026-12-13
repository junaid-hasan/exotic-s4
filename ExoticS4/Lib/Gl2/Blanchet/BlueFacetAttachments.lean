module

public import ExoticS4.Lib.Gl2.Blanchet.GluedFacets

/-!
# Blue cut-facet attachments under gluing

The positive and negative blue sides of a binding must agree at the
identified web vertices. We express this as equality of the actual regular
edge adjacent to each side at each vertex, not as a supplied glued facet.
Under this local compatibility the new binding circles attach to both blue
cut facets. Doubles satisfy compatibility automatically. Arbitrary corner
permutations in `WebPrefoam` do not assert compatibility with the web cyclic
order (BHPW Figure 1, l.478–487). This construction supplies attachments,
not the genera or the embedded foam composition of F l.1213–1219.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace FacetCorners

variable {W : BicoloredWeb} {I : BindingIntervals W} {red : Bool}
  (C : FacetCorners W I red)

/-- The segment after a binding side is a regular web edge
(BHPW Figure 1, l.478–487). -/
theorem exists_edgeAfter (s : I.Interval × FacetSide red) :
    ∃ e : {e : W.Edge // W.redEdge e = red}, C.next (.inl s) = .inr e := by
  have h := C.next_alternates (.inl s)
  cases hn : C.next (.inl s) with
  | inl _ => simp [hn] at h
  | inr e => exact ⟨e, rfl⟩

/-- The segment before a binding side is also a regular web edge
(BHPW Figure 1, l.478–487). -/
theorem exists_edgeBefore (s : I.Interval × FacetSide red) :
    ∃ e : {e : W.Edge // W.redEdge e = red}, C.next.symm (.inl s) = .inr e := by
  have h := C.next_alternates (C.next.symm (.inl s))
  simp only [Equiv.apply_symm_apply, Sum.isLeft_inl] at h
  cases hn : C.next.symm (.inl s) with
  | inl _ => simp [hn] at h
  | inr e => exact ⟨e, rfl⟩

/-- The actual regular edge following a binding side in the cut-boundary
permutation (BHPW Figure 1, l.478–487). -/
def edgeAfter (s : I.Interval × FacetSide red) : {e : W.Edge // W.redEdge e = red} :=
  (C.exists_edgeAfter s).choose

/-- The actual regular edge preceding a binding side in the cut-boundary
permutation (BHPW Figure 1, l.478–487). -/
def edgeBefore (s : I.Interval × FacetSide red) : {e : W.Edge // W.redEdge e = red} :=
  (C.exists_edgeBefore s).choose

/-- The edge after a binding side occurs at its prescribed corner
(BHPW Figure 1, l.478–487). -/
theorem next_edgeAfter (s : I.Interval × FacetSide red) :
    C.next (.inl s) = .inr (C.edgeAfter s) := (C.exists_edgeAfter s).choose_spec

/-- The edge before a binding side occurs at its prescribed corner
(BHPW Figure 1, l.478–487). -/
theorem next_edgeBefore (s : I.Interval × FacetSide red) :
    C.next (.inr (C.edgeBefore s)) = .inl s :=
  (congrArg C.next (C.exists_edgeBefore s).choose_spec).symm.trans (C.next.apply_symm_apply _)

/-- The regular edge after a binding side begins at its terminal vertex
(BHPW Figure 1, l.478–487). -/
theorem edgeAfter_vertex (s : I.Interval × FacetSide red) :
    I.vertex red (.inr (C.edgeAfter s)) false = I.vertex red (.inl s) true :=
  (congrArg (fun a => I.vertex red a false) (C.next_edgeAfter s).symm).trans (C.junction _)

/-- The regular edge before a binding side ends at its initial vertex
(BHPW Figure 1, l.478–487). -/
theorem edgeBefore_vertex (s : I.Interval × FacetSide red) :
    I.vertex red (.inr (C.edgeBefore s)) true = I.vertex red (.inl s) false :=
  (C.junction (.inr (C.edgeBefore s))).symm.trans
    (congrArg (fun a => I.vertex red a false) (C.next_edgeBefore s))

end FacetCorners

namespace WebPrefoam

variable {W : BicoloredWeb} (F G : WebPrefoam W)

/-- A binding side and its following regular edge belong to the same
cut facet (BHPW Figure 1, l.478–487). -/
theorem segmentFacet_edgeAfter (red : Bool) (s : F.intervals.Interval × FacetSide red) :
    F.segmentFacet red (.inl s) = F.segmentFacet red (.inr ((F.corners red).edgeAfter s)) :=
  (F.segmentFacet_next red (.inl s)).symm.trans
    (congrArg (F.segmentFacet red) ((F.corners red).next_edgeAfter s))

/-- A binding side and its preceding regular edge belong to the same
cut facet (BHPW Figure 1, l.478–487). -/
theorem segmentFacet_edgeBefore (red : Bool) (s : F.intervals.Interval × FacetSide red) :
    F.segmentFacet red (.inl s) = F.segmentFacet red (.inr ((F.corners red).edgeBefore s)) :=
  (congrArg (F.segmentFacet red) ((F.corners red).next_edgeBefore s)).symm.trans
    (F.segmentFacet_next red _)

open Classical in
/-- The regular web edge adjacent to a given positive or negative blue
side at a specified vertex. The endpoint orientation selects the edge
before or after that side in the cut-boundary permutation
(BHPW Figure 1, l.478–487). -/
def blueEdgeAt (v : W.Vertex) (s : Fin 2) : W.BlueEdge :=
  if F.intervals.terminalAt v then
    (F.corners false).edgeAfter (F.intervals.intervalAt v, s)
  else (F.corners false).edgeBefore (F.intervals.intervalAt v, s)

/-- The selected blue edge belongs to the cut facet on the prescribed
binding side (BHPW Figure 1, l.478–487). -/
theorem segmentFacet_blueEdgeAt (v : W.Vertex) (s : Fin 2) :
    F.segmentFacet false (.inl (F.intervals.intervalAt v, s)) =
      F.regularFacet false (.inl (F.blueEdgeAt v s)) := by
  unfold blueEdgeAt
  split
  · exact F.segmentFacet_edgeAfter false _
  · exact F.segmentFacet_edgeBefore false _

/-- The adjacent blue edge is incident at the specified vertex, with
the orientation opposite to the binding endpoint
(BHPW Figure 1, l.478–487). -/
theorem blueEdgeAt_incident (v : W.Vertex) (s : Fin 2) :
    W.toClosedWeb.incident ((F.blueEdgeAt v s).val, !F.intervals.terminalAt v) = v := by
  cases h : F.intervals.terminalAt v with
  | false =>
    simpa only [blueEdgeAt, h, Bool.false_eq_true, ite_false, Bool.not_false,
      BindingIntervals.vertex, Bool.xor_false] using
      ((F.corners false).edgeBefore_vertex (F.intervals.intervalAt v, s)).trans
        (by simpa only [BindingIntervals.vertex, Bool.xor_false, h] using
          F.intervals.endpoint_at v)
  | true =>
    simpa only [blueEdgeAt, h, ite_true, Bool.not_true,
      BindingIntervals.vertex, Bool.xor_false] using
      ((F.corners false).edgeAfter_vertex (F.intervals.intervalAt v, s)).trans
        (by simpa only [BindingIntervals.vertex, Bool.xor_false, h] using
          F.intervals.endpoint_at v)

/-- The positive and negative blue sides meet the same regular web edge
at each identified vertex. This is a condition on the original corner
permutations, not on the proposed glued components
(BHPW Figure 1, l.478–487). -/
def BlueCornersCompatible : Prop := ∀ v s, F.blueEdgeAt v s = G.blueEdgeAt v s

/-- A prefoam has compatible corners with itself; in particular the
construction applies to doubles without an additional hypothesis
(BHPW l.597–627). -/
theorem blueCornersCompatible_self : F.BlueCornersCompatible F := fun _ _ => rfl

/-- Either side of compatible blue corners may be listed first
(BHPW Figure 1, l.478–487). -/
theorem BlueCornersCompatible.symm (h : F.BlueCornersCompatible G) :
    G.BlueCornersCompatible F := fun v s => (h v s).symm

/-- A blue side stays on its original facet along a binding interval
(BHPW Figure 1, l.478–487). -/
theorem segmentFacet_blue_pairing (v : W.Vertex) (s : Fin 2) :
    F.segmentFacet false (.inl (F.intervals.intervalAt (F.intervals.pairing v), s)) =
      F.segmentFacet false (.inl (F.intervals.intervalAt v, s)) := by
  simp only [BindingIntervals.intervalAt, BindingIntervals.pairing, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_fst, Equiv.refl_apply]

/-- The glued blue facet on a specified binding side at a web vertex
(BHPW Figure 1, l.478–487). -/
def blueFacetAt (s : Fin 2) (v : W.Vertex) : F.GluedFacet G false :=
  F.facetClass G false (.inl (F.segmentFacet false (.inl (F.intervals.intervalAt v, s))))

/-- Compatible corners identify the facets on the same blue side
through an actual common regular web edge
(BHPW Figure 1, l.478–487, l.597–603). -/
theorem blueFacetAt_other (h : F.BlueCornersCompatible G) (s : Fin 2) (v : W.Vertex) :
    F.blueFacetAt G s v =
      F.facetClass G false (.inr (G.segmentFacet false (.inl (G.intervals.intervalAt v, s)))) :=
  (congrArg (fun K => F.facetClass G false (.inl K)) (F.segmentFacet_blueEdgeAt v s)).trans
    ((F.facetClass_regular G false (.inl (F.blueEdgeAt v s))).trans
      ((congrArg (fun e => F.facetClass G false (.inr (G.regularFacet false (.inl e))))
        (h v s)).trans
        (congrArg (fun K => F.facetClass G false (.inr K)) (G.segmentFacet_blueEdgeAt v s)).symm))

/-- Exchanging compatible prefoams preserves the positive and negative
blue attachments at every vertex (BHPW Figure 1, l.478–487). -/
theorem blueFacetAt_swap (h : F.BlueCornersCompatible G) (s : Fin 2) (v : W.Vertex) :
    F.gluedFacetSwap G false (F.blueFacetAt G s v) = G.blueFacetAt F s v :=
  (G.blueFacetAt_other F (BlueCornersCompatible.symm F G h) s v).symm

/-- Following a first-side interval preserves each attached blue facet
(BHPW Figure 1, l.478–487). -/
theorem blueFacetAt_pairing_left (s : Fin 2) (v : W.Vertex) :
    F.blueFacetAt G s (F.intervals.pairing v) = F.blueFacetAt G s v :=
  congrArg (fun K => F.facetClass G false (.inl K)) (F.segmentFacet_blue_pairing v s)

/-- Following a reflected second-side interval preserves the attached
positive and negative blue facets when the original corners agree
(BHPW Figure 1, l.478–487). -/
theorem blueFacetAt_pairing_right (h : F.BlueCornersCompatible G) (s : Fin 2) (v : W.Vertex) :
    F.blueFacetAt G s (G.intervals.pairing v) = F.blueFacetAt G s v :=
  (F.blueFacetAt_other G h s (G.intervals.pairing v)).trans
    ((congrArg (fun K => F.facetClass G false (.inr K)) (G.segmentFacet_blue_pairing v s)).trans
      (F.blueFacetAt_other G h s v).symm)

/-- Each blue side descends along the connected interval bindings when
the corner orders agree (BHPW Figure 1, l.478–487, l.728–740). -/
def blueComponentAttachment (h : F.BlueCornersCompatible G) (s : Fin 2) :
    F.intervals.GluedComponent G.intervals → F.GluedFacet G false :=
  Quot.lift (F.blueFacetAt G s) (fun v _ hv =>
    hv.elim
      (fun hv => (F.blueFacetAt_pairing_left G s v).symm.trans
        (congrArg (F.blueFacetAt G s) hv))
      (fun hv => (F.blueFacetAt_pairing_right G h s v).symm.trans
        (congrArg (F.blueFacetAt G s) hv)))

/-- The two blue attachments of a newly closed binding are constructed
through its connected component (BHPW Figure 1, l.478–487, (2.23), l.728–740). -/
def newBlueAttachment (h : F.BlueCornersCompatible G)
    (c : F.intervals.GluedCircle G.intervals) (s : Fin 2) : F.GluedFacet G false :=
  F.blueComponentAttachment G h s (F.intervals.circleToComponent G.intervals c)

/-- At every vertex the constructed blue attachment is the actual
facet on the prescribed side (BHPW Figure 1, l.478–487). -/
theorem newBlueAttachment_circleAt (h : F.BlueCornersCompatible G) (s : Fin 2) (v : W.Vertex) :
    F.newBlueAttachment G h (F.intervals.circleAt G.intervals v) s = F.blueFacetAt G s v :=
  congrArg (F.blueComponentAttachment G h s) (F.intervals.componentAt_initial G.intervals v)

/-- New blue attachments commute with exchanging the two compatible
prefoams (BHPW Figure 1, l.478–487, (2.23), l.728–740). -/
theorem newBlueAttachment_swap (h : F.BlueCornersCompatible G)
    (c : F.intervals.GluedCircle G.intervals) (s : Fin 2) :
    G.newBlueAttachment F (BlueCornersCompatible.symm F G h)
      (F.intervals.gluedCircleSwap G.intervals c) s =
      F.gluedFacetSwap G false (F.newBlueAttachment G h c s) := by
  induction c using Quotient.inductionOn with
  | h i =>
    have hv := (F.blueFacetAt_swap G h s (F.intervals.endpoint (i, false))).symm
    have hi : F.intervals.circleAt G.intervals (F.intervals.endpoint (i, false)) =
        (⟦i⟧ : F.intervals.GluedCircle G.intervals) := by
      simp only [BindingIntervals.circleAt, BindingIntervals.intervalAt_endpoint]
    simpa only [← hi, BindingIntervals.gluedCircleSwap_circleAt,
      newBlueAttachment_circleAt] using hv

/-- All old and new blue boundary attachments of the glued cut facets,
with positive and negative sides retained (BHPW Figure 1, l.478–487,
(2.23), l.728–740). -/
def gluedBlueBoundary (h : F.BlueCornersCompatible G) :
    F.GluedBinding G × Fin 2 → F.GluedFacet G false :=
  fun (k, s) =>
    match k with
    | .inl k => F.facetClass G false (.inl ((F.surface false).boundary (.inl (k, s))))
    | .inr (.inl k) => F.facetClass G false (.inr ((G.surface false).boundary (.inl (k, s))))
    | .inr (.inr c) => F.newBlueAttachment G h c s

/-- Old and new blue attachments commute with exchanging compatible
prefoams, retaining their ordered sides (BHPW l.478–487, 728–740). -/
theorem gluedBlueBoundary_swap (h : F.BlueCornersCompatible G) (k : F.GluedBinding G)
    (s : Fin 2) :
    G.gluedBlueBoundary F (BlueCornersCompatible.symm F G h) (F.gluedBindingSwap G k, s) =
      F.gluedFacetSwap G false (F.gluedBlueBoundary G h (k, s)) :=
  match k with
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr c) => F.newBlueAttachment_swap G h c s

/-- Every new blue attachment retains its original facet on each
first-side interval (BHPW Figure 1, l.478–487, (2.23), l.728–740). -/
theorem gluedBlueBoundary_interval (h : F.BlueCornersCompatible G)
    (i : F.intervals.Interval) (s : Fin 2) :
    F.gluedBlueBoundary G h
      (.inr (.inr (F.intervals.circleAt G.intervals (F.intervals.endpoint (i, false)))), s) =
      F.facetClass G false (.inl (F.segmentFacet false (.inl (i, s)))) := by
  simpa only [gluedBlueBoundary, blueFacetAt, BindingIntervals.intervalAt_endpoint] using
    F.newBlueAttachment_circleAt G h s (F.intervals.endpoint (i, false))

/-- Both colors of glued cut-facet attachments, constructed from the
regular boundary identifications and the closed binding circles.
No genus or foam-composition field is supplied
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
def gluedBoundary (h : F.BlueCornersCompatible G) : (red : Bool) →
    F.GluedBinding G × FacetSide red → F.GluedFacet G red
  | false => F.gluedBlueBoundary G h
  | true => fun (k, _) => F.gluedRedBoundary G k

/-- For a double both blue sides and the red side have constructed
attachments with no compatibility assumption
(BHPW l.597–627, (2.23), l.728–740). -/
def doubleBoundary : (red : Bool) → F.GluedBinding F × FacetSide red → F.GluedFacet F red :=
  F.gluedBoundary F F.blueCornersCompatible_self

/-- The full boundary attachment construction recovers the original
facet on every interval binding, in both colors
(BHPW Figure 1, l.478–487, (2.23), l.728–740). -/
theorem gluedBoundary_interval (h : F.BlueCornersCompatible G) (red : Bool)
    (i : F.intervals.Interval) (s : FacetSide red) :
    F.gluedBoundary G h red
      (.inr (.inr (F.intervals.circleAt G.intervals (F.intervals.endpoint (i, false)))), s) =
      F.facetClass G red (.inl (F.segmentFacet red (.inl (i, s)))) := by
  cases red with
  | false => exact F.gluedBlueBoundary_interval G h i s
  | true =>
    cases s
    exact F.gluedRedBoundary_interval G i

/-- Both colors of cut-facet attachments commute with exchanging the
compatible prefoams (BHPW l.458–487, 597–627, 728–740). -/
theorem gluedBoundary_swap (h : F.BlueCornersCompatible G) (red : Bool)
    (k : F.GluedBinding G) (s : FacetSide red) :
    G.gluedBoundary F (BlueCornersCompatible.symm F G h) red (F.gluedBindingSwap G k, s) =
      F.gluedFacetSwap G red (F.gluedBoundary G h red (k, s)) :=
  match red with
  | false => F.gluedBlueBoundary_swap G h k s
  | true => F.gluedRedBoundary_swap G k

/-- In a double, every newly closed binding side attaches to the image
of its original facet, for both colors
(BHPW Figure 1, l.478–487, l.597–627, (2.23), l.728–740). -/
theorem doubleBoundary_interval (red : Bool) (i : F.intervals.Interval) (s : FacetSide red) :
    F.doubleBoundary red
      (.inr (.inr (F.intervals.circleAt F.intervals (F.intervals.endpoint (i, false)))), s) =
      F.facetClass F red (.inl (F.segmentFacet red (.inl (i, s)))) :=
  F.gluedBoundary_interval F F.blueCornersCompatible_self red i s

/-- The number of constructed boundary circles on a glued cut-facet
component. These are the actual old and newly closed binding sides,
used together with `gluedEulerChar` to determine genus
(BHPW l.458–487, 728–740). -/
def gluedBoundaryCount (h : F.BlueCornersCompatible G) (red : Bool)
    (K : F.GluedFacet G red) : ℕ :=
  Nat.card {b // F.gluedBoundary G h red b = K}

/-- Every old and new binding side appears on exactly one cut facet
(BHPW Figure 1, l.478–487, (2.23), l.728–740). -/
theorem sum_gluedBoundaryCount (h : F.BlueCornersCompatible G) (red : Bool) :
    ∑ K, F.gluedBoundaryCount G h red K =
      Nat.card (F.GluedBinding G) * Nat.card (FacetSide red) := by
  classical
  let _ : Fintype (F.GluedBinding G) := Fintype.ofFinite _
  let _ : Fintype (FacetSide red) := Fintype.ofFinite _
  simpa only [gluedBoundaryCount, Nat.card_eq_fintype_card, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_prod] using
    Fintype.sum_fiberwise (F.gluedBoundary G h red) (fun _ => (1 : ℕ))

/-- The boundary count of a double includes two copies of every old
binding and one closed circle per interval, with two blue sides and
one red side per binding (BHPW l.478–487, 597–627, 728–740). -/
theorem sum_doubleBoundaryCount (red : Bool) :
    ∑ K, F.gluedBoundaryCount F F.blueCornersCompatible_self red K =
      (2 * Nat.card F.BindingCircle + Nat.card F.intervals.Interval) *
        Nat.card (FacetSide red) := by
  simpa only [F.card_gluedBinding_self] using
    F.sum_gluedBoundaryCount F F.blueCornersCompatible_self red

private theorem existsUnique_genus_iff (χ : ℤ) (b : ℕ) :
    (∃! g : ℕ, χ = 2 - 2 * (g : ℤ) - b) ↔ χ + b ≤ 2 ∧ Even (χ + b) := by
  constructor
  · rintro ⟨g, hg, _⟩
    exact ⟨by omega, ⟨1 - (g : ℤ), by omega⟩⟩
  · rintro ⟨hle, n, hn⟩
    refine ⟨(1 - n).toNat, ?_, ?_⟩
    · omega
    · omega

/-- Exact remaining condition for a unique nonnegative genus on a
constructed glued facet: its Euler characteristic plus its actual
boundary-circle count must be even and at most two. The criterion does
not assert these conditions for arbitrary corner data; proving them is
the next surface-construction step
(BHPW l.458–487, (2.18), l.597–613, (2.23), l.728–740). -/
theorem existsUnique_gluedGenus_iff (h : F.BlueCornersCompatible G) (red : Bool)
    (K : F.GluedFacet G red) :
    (∃! g : ℕ, F.gluedEulerChar G red K =
      2 - 2 * (g : ℤ) - F.gluedBoundaryCount G h red K) ↔
      F.gluedEulerChar G red K + F.gluedBoundaryCount G h red K ≤ 2 ∧
        Even (F.gluedEulerChar G red K + F.gluedBoundaryCount G h red K) :=
  existsUnique_genus_iff _ _


end WebPrefoam

end ExoticS4.Gl2.Blanchet
