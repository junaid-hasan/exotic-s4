module

public import ExoticS4.Lib.Gl2.Blanchet.ExternalBindingCycles

/-!
# Corners at external continued bindings

The initial and terminal external endpoints identify the ordered sides of
open continued bindings with adjacent unsewn regular edges. These are the
actual corners after contracting original binding intervals
(BHPW Figure 1, l.458–487, 597–627; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace FacetCorners

variable {W V : BicoloredWeb} {I : BindingIntervals V} {red : Bool}
  (C : FacetCorners V I red)

/-- The adjacent edge at the initial or terminal binding corner
(BHPW Figure 1, l.478–487). -/
def edgeAtEquiv (terminal : Bool) :
    (I.Interval × FacetSide red) ≃ {e : V.Edge // V.redEdge e = red} :=
  if terminal then C.edgeAfterEquiv else C.edgeBeforeEquiv

/-- The adjacent edge meets the specified oriented binding endpoint
(BHPW Figure 1, l.478–487). -/
theorem edgeAtEquiv_vertex (terminal : Bool) (s : I.Interval × FacetSide red) :
    V.toClosedWeb.incident ((C.edgeAtEquiv terminal s).val, !terminal) =
      I.endpoint (s.1, terminal ^^ red) := by
  cases terminal
  · simpa only [edgeAtEquiv, Bool.false_eq_true, ite_false, Bool.not_false,
      BindingIntervals.vertex, Bool.false_xor, edgeBeforeEquiv, Equiv.coe_fn_mk] using
      C.edgeBefore_vertex s
  · simpa only [edgeAtEquiv, ite_true, Bool.not_true,
      BindingIntervals.vertex, Bool.true_xor, edgeAfterEquiv, Equiv.coe_fn_mk] using
      C.edgeAfter_vertex s

/-- Restrict the corner bijection to endpoints and edges outside a
selected closed web (BHPW l.458–487, 597–627). -/
def externalEdgeAtEquiv (ι : W.Embedding V) (terminal : Bool) :
    {s : I.Interval × FacetSide red //
      I.endpoint (s.1, terminal ^^ red) ∉ Set.range ι.vertex} ≃
    {e : {e : V.Edge // V.redEdge e = red} // e.val ∉ Set.range ι.edge} :=
  (C.edgeAtEquiv terminal).subtypeEquiv (fun s => by
    rw [← C.edgeAtEquiv_vertex terminal s, ι.incident_mem_range_iff])

end FacetCorners

namespace BicoloredWeb.Embedding

variable {W V : BicoloredWeb} (ι : W.Embedding V)

/-- The complementary web includes with its full original incidence
(BHPW l.393–403, 458–487, 597–627). -/
def complementInclusion : ι.complementWeb.Embedding V where
  vertex := ⟨Subtype.val, Subtype.val_injective⟩
  edge := ⟨Subtype.val, Subtype.val_injective⟩
  circle := ⟨Subtype.val, Subtype.val_injective⟩
  map_ends _ _ := rfl
  red_edge _ := rfl
  red_circle _ := rfl

end BicoloredWeb.Embedding

namespace PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.Embedding U)

/-- Original ordered sides whose specified endpoint is external. The
second prefoam has the opposite boundary orientation
(BHPW Figure 1, l.478–487, 597–627). -/
abbrev ExternalOriginalSide (red terminal : Bool) :=
  {s : F.intervals.Interval × FacetSide red //
    F.intervals.endpoint (s.1, terminal ^^ red) ∉ Set.range ι.vertex} ⊕
  {s : G.intervals.Interval × FacetSide red //
    G.intervals.endpoint (s.1, (!terminal) ^^ red) ∉ Set.range κ.vertex}

/-- The original external vertex belonging to an ordered side
(BHPW Figure 1, l.478–487). -/
def originalSideEndpoint (red terminal : Bool)
    (x : ExternalOriginalSide F G ι κ red terminal) : ExternalVertex ι κ :=
  match x with
  | .inl s => .inl ⟨F.intervals.endpoint (s.val.1, terminal ^^ red), s.property⟩
  | .inr s => .inr ⟨G.intervals.endpoint (s.val.1, (!terminal) ^^ red), s.property⟩

/-- Its external orientation is the specified binding-side endpoint
(BHPW Figure 1, l.478–487). -/
theorem orientation_originalSideEndpoint (red terminal : Bool)
    (x : ExternalOriginalSide F G ι κ red terminal) :
    externalOrientation F G ι κ (originalSideEndpoint F G ι κ red terminal x) =
      (terminal ^^ red) := by
  cases x <;> simp only [originalSideEndpoint, externalOrientation, Sum.elim_inl,
    Sum.elim_inr, BindingIntervals.terminalAt_endpoint]
  cases terminal <;> cases red <;> rfl

/-- Retain the positive or negative side at the original endpoint
(BHPW Figure 1, l.478–487). -/
def originalSideOrder (red terminal : Bool)
    (x : ExternalOriginalSide F G ι κ red terminal) : FacetSide red :=
  Sum.elim (fun s => s.val.2) (fun s => s.val.2) x

/-- An open continued side is uniquely determined by its oriented
external endpoint and ordered side (BHPW Figure 1, l.478–487, 597–627). -/
def externalSideAt (red terminal : Bool) :
    ExternalOriginalSide F G ι κ red terminal →
      OpenContinuedBinding F G ι κ × FacetSide red :=
  fun x => (openBindingAt F G ι κ (originalSideEndpoint F G ι κ red terminal x),
    originalSideOrder F G ι κ red terminal x)

/-- The continued side reconstructs its actual original external
endpoint (BHPW Figure 1, l.478–487, 597–627). -/
theorem endpoint_externalSideAt (red terminal : Bool)
    (x : ExternalOriginalSide F G ι κ red terminal) :
    intervalEndpoints F G ι κ ((externalSideAt F G ι κ red terminal x).1, terminal ^^ red) =
      originalSideEndpoint F G ι κ red terminal x := by
  have h := (intervalEndpoints F G ι κ).apply_symm_apply
    (originalSideEndpoint F G ι κ red terminal x)
  change intervalEndpoints F G ι κ
    (openBindingAt F G ι κ (originalSideEndpoint F G ι κ red terminal x),
      externalOrientation F G ι κ (originalSideEndpoint F G ι κ red terminal x)) = _ at h
  rw [orientation_originalSideEndpoint] at h
  exact h

/-- Every open side has exactly one original side at each external
endpoint; internal original intervals have been contracted
(BHPW Figure 1, l.478–487, 597–627). -/
theorem externalSideAt_bijective (red terminal : Bool) :
    Function.Bijective (externalSideAt F G ι κ red terminal) := by
  constructor
  · intro x y h
    have hv : originalSideEndpoint F G ι κ red terminal x =
        originalSideEndpoint F G ι κ red terminal y := by
      rw [← endpoint_externalSideAt, ← endpoint_externalSideAt, congrArg Prod.fst h]
    have hs := congrArg Prod.snd h
    change originalSideOrder F G ι κ red terminal x =
      originalSideOrder F G ι κ red terminal y at hs
    rcases x with x | x <;> rcases y with y | y
    · have he := congrArg (fun a => F.intervals.endpoint.symm a) (congrArg Subtype.val
        (Sum.inl.inj hv))
      simp only [Equiv.symm_apply_apply] at he
      have hi : x.val.1 = y.val.1 := congrArg (fun z : F.intervals.Interval × Bool => z.1) he
      exact congrArg Sum.inl (Subtype.ext (Prod.ext hi hs))
    · cases hv
    · cases hv
    · have he := congrArg (fun a => G.intervals.endpoint.symm a) (congrArg Subtype.val
        (Sum.inr.inj hv))
      simp only [Equiv.symm_apply_apply] at he
      have hi : x.val.1 = y.val.1 := congrArg (fun z : G.intervals.Interval × Bool => z.1) he
      exact congrArg Sum.inr (Subtype.ext (Prod.ext hi hs))
  · rintro ⟨c, s⟩
    have hb := binding_intervalEndpoints F G ι κ c (terminal ^^ red)
    have ho := orientation_intervalEndpoints F G ι κ c (terminal ^^ red)
    rcases ha : intervalEndpoints F G ι κ (c, terminal ^^ red) with v | v
    · have ht : F.intervals.terminalAt v.val = (terminal ^^ red) := by
        simpa only [ha, externalOrientation, Sum.elim_inl] using ho
      have he : F.intervals.endpoint (F.intervals.intervalAt v.val, terminal ^^ red) = v.val := by
        rw [← ht, F.intervals.endpoint_at]
      refine ⟨.inl ⟨(F.intervals.intervalAt v.val, s), he.symm ▸ v.property⟩, ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        simpa only [ha, externalSideAt, openBindingAt, originalSideEndpoint, he] using hb
      · rfl
    · have ht : G.intervals.terminalAt v.val = ((!terminal) ^^ red) := by
        have hh : Bool.not (G.intervals.terminalAt v.val) = (terminal ^^ red) := by
          simpa only [ha, externalOrientation, Sum.elim_inr] using ho
        cases terminal <;> cases red <;> cases h : G.intervals.terminalAt v.val <;> simp_all
      have he : G.intervals.endpoint
          (G.intervals.intervalAt v.val, (!terminal) ^^ red) = v.val := by
        rw [← ht, G.intervals.endpoint_at]
      refine ⟨.inr ⟨(G.intervals.intervalAt v.val, s), he.symm ▸ v.property⟩, ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        simpa only [ha, externalSideAt, openBindingAt, originalSideEndpoint, he] using hb
      · rfl

/-- Identify unsewn colored edges with the actual edges of the external
web (BHPW l.458–487, 597–627). -/
def externalColoredEdgeEquiv (red : Bool) :
    ({e : {e : V.Edge // V.redEdge e = red} // e.val ∉ Set.range ι.edge} ⊕
      {e : {e : U.Edge // U.redEdge e = red} // e.val ∉ Set.range κ.edge}) ≃
    {e : (externalWeb ι κ).Edge // (externalWeb ι κ).redEdge e = red} where
  toFun := Sum.elim (fun e => ⟨.inl ⟨e.val.val, e.property⟩, e.val.property⟩)
    (fun e => ⟨.inr ⟨e.val.val, e.property⟩, e.val.property⟩)
  invFun e := match e with
    | ⟨.inl e, h⟩ => .inl ⟨⟨e.val, h⟩, e.property⟩
    | ⟨.inr e, h⟩ => .inr ⟨⟨e.val, h⟩, e.property⟩
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with ⟨e | e, h⟩ <;> rfl

/-- Ordered sides of the open continued bindings correspond bijectively
to their adjacent external edges at either endpoint
(BHPW Figure 1, l.478–487, 597–627). -/
def externalEdgeEquiv (red terminal : Bool) :
    (OpenContinuedBinding F G ι κ × FacetSide red) ≃
      {e : (externalWeb ι κ).Edge // (externalWeb ι κ).redEdge e = red} :=
  (Equiv.ofBijective (externalSideAt F G ι κ red terminal)
    (externalSideAt_bijective F G ι κ red terminal)).symm.trans
      ((Equiv.sumCongr ((F.corners red).externalEdgeAtEquiv ι terminal)
        ((G.corners red).externalEdgeAtEquiv κ (!terminal))).trans
          (externalColoredEdgeEquiv ι κ red))

/-- The external edge bijection retains the adjacent original edge at
every original external corner (BHPW Figure 1, l.478–487, 597–627). -/
theorem externalEdgeEquiv_sideAt (red terminal : Bool)
    (x : ExternalOriginalSide F G ι κ red terminal) :
    externalEdgeEquiv F G ι κ red terminal (externalSideAt F G ι κ red terminal x) =
      externalColoredEdgeEquiv ι κ red
        ((Equiv.sumCongr ((F.corners red).externalEdgeAtEquiv ι terminal)
          ((G.corners red).externalEdgeAtEquiv κ (!terminal))) x) := by
  change externalColoredEdgeEquiv ι κ red
    ((Equiv.sumCongr ((F.corners red).externalEdgeAtEquiv ι terminal)
      ((G.corners red).externalEdgeAtEquiv κ (!terminal)))
        ((Equiv.ofBijective (externalSideAt F G ι κ red terminal)
          (externalSideAt_bijective F G ι κ red terminal)).symm
            ((Equiv.ofBijective (externalSideAt F G ι κ red terminal)
              (externalSideAt_bijective F G ι κ red terminal)) x))) = _
  rw [Equiv.symm_apply_apply]

/-- At an original external side the adjacent retained edge meets its
original vertex, including reflection of the second boundary
(BHPW Figure 1, l.478–487, 597–627). -/
theorem externalOriginalEdge_vertex (red terminal : Bool)
    (x : ExternalOriginalSide F G ι κ red terminal) :
    (externalWeb ι κ).toClosedWeb.incident
      ((externalColoredEdgeEquiv ι κ red
        ((Equiv.sumCongr ((F.corners red).externalEdgeAtEquiv ι terminal)
          ((G.corners red).externalEdgeAtEquiv κ (!terminal))) x)).val, !terminal) =
      originalSideEndpoint F G ι κ red terminal x := by
  rcases x with x | x
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, externalColoredEdgeEquiv,
      Equiv.coe_fn_mk, Sum.elim_inl]
    change (ι.complementWeb.toClosedWeb.sum κ.complementWeb.toClosedWeb.reverse).incident
      (.inl ⟨((F.corners red).edgeAtEquiv terminal x.val).val, _⟩, !terminal) = _
    erw [TauCeti.ClosedWeb.incident_sum_inl]
    change Sum.inl (ι.complementWeb.toClosedWeb.incident
      (⟨((F.corners red).edgeAtEquiv terminal x.val).val, _⟩, !terminal)) = _
    apply congrArg Sum.inl
    apply Subtype.ext
    exact ((ι.complementInclusion.incident _ (!terminal)).symm.trans
      ((F.corners red).edgeAtEquiv_vertex terminal x.val))
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, externalColoredEdgeEquiv,
      Equiv.coe_fn_mk, Sum.elim_inr]
    change (ι.complementWeb.toClosedWeb.sum κ.complementWeb.toClosedWeb.reverse).incident
      (.inr ⟨((G.corners red).edgeAtEquiv (!terminal) x.val).val, _⟩, !terminal) = _
    erw [TauCeti.ClosedWeb.incident_sum_inr]
    change Sum.inr (κ.complementWeb.toClosedWeb.reverse.incident
      (⟨((G.corners red).edgeAtEquiv (!terminal) x.val).val, _⟩, !terminal)) = _
    rw [TauCeti.ClosedWeb.incident_reverse]
    apply congrArg Sum.inr
    apply Subtype.ext
    exact ((κ.complementInclusion.incident _ (!(!terminal))).symm.trans
      ((G.corners red).edgeAtEquiv_vertex (!terminal) x.val))

/-- The two local bijections meet precisely the actual external
endpoints of the continued interval (BHPW Figure 1, l.478–487, 597–627). -/
theorem externalEdgeEquiv_vertex (red terminal : Bool)
    (s : OpenContinuedBinding F G ι κ × FacetSide red) :
    (externalWeb ι κ).toClosedWeb.incident
      ((externalEdgeEquiv F G ι κ red terminal s).val, !terminal) =
      intervalEndpoints F G ι κ (s.1, terminal ^^ red) := by
  obtain ⟨x, rfl⟩ := (externalSideAt_bijective F G ι κ red terminal).surjective s
  rw [endpoint_externalSideAt]
  change (externalWeb ι κ).toClosedWeb.incident
    ((externalColoredEdgeEquiv ι κ red
      ((Equiv.sumCongr ((F.corners red).externalEdgeAtEquiv ι terminal)
        ((G.corners red).externalEdgeAtEquiv κ (!terminal)))
          ((Equiv.ofBijective (externalSideAt F G ι κ red terminal)
            (externalSideAt_bijective F G ι κ red terminal)).symm
              ((Equiv.ofBijective (externalSideAt F G ι κ red terminal)
                (externalSideAt_bijective F G ι κ red terminal)) x)))).val, !terminal) = _
  simpa only [Equiv.symm_apply_apply] using
      externalOriginalEdge_vertex F G ι κ red terminal x

/-- The actual external corner permutation, obtained by contracting
chains of original binding intervals while retaining the ordered sides
(BHPW Figure 1, l.458–487, 597–627; F l.1213–1219). -/
def externalCorners (red : Bool) :
    FacetCorners (externalWeb ι κ) (externalIntervals F G ι κ) red where
  next := (Equiv.sumCongr (externalEdgeEquiv F G ι κ red true)
    (externalEdgeEquiv F G ι κ red false).symm).trans (Equiv.sumComm _ _)
  junction a := by
    cases a with
    | inl s => exact externalEdgeEquiv_vertex F G ι κ red true s
    | inr e =>
      have h := externalEdgeEquiv_vertex F G ι κ red false
        ((externalEdgeEquiv F G ι κ red false).symm e)
      change intervalEndpoints F G ι κ
        (((externalEdgeEquiv F G ι κ red false).symm e).1, false ^^ red) =
          (externalWeb ι κ).toClosedWeb.incident (e.val, true)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm

/-- A continued side is followed by its actual terminal external edge
(BHPW Figure 1, l.478–487, 597–627). -/
theorem externalCorners_next_side (red : Bool)
    (s : OpenContinuedBinding F G ι κ × FacetSide red) :
    (externalCorners F G ι κ red).next (.inl s) =
      .inr (externalEdgeEquiv F G ι κ red true s) := rfl

/-- An external edge is followed by its actual initial continued side
(BHPW Figure 1, l.478–487, 597–627). -/
theorem externalCorners_next_edge (red : Bool)
    (e : {e : (externalWeb ι κ).Edge // (externalWeb ι κ).redEdge e = red}) :
    (externalCorners F G ι κ red).next (.inr e) =
      .inl ((externalEdgeEquiv F G ι κ red false).symm e) := rfl

/-- Equal terminal and initial adjacent edges give the same external
corner cycle (BHPW Figure 1, l.478–487, 597–627). -/
theorem externalCorners_circle_eq (red : Bool)
    (a b : OpenContinuedBinding F G ι κ × FacetSide red)
    (h : externalEdgeEquiv F G ι κ red true a =
      externalEdgeEquiv F G ι κ red false b) :
    (⟦Sum.inl a⟧ : (externalCorners F G ι κ red).Circle) = ⟦Sum.inl b⟧ := by
  have ha := (externalCorners F G ι κ red).circle_next (.inl a)
  have hb := (externalCorners F G ι κ red).circle_next
    (.inr (externalEdgeEquiv F G ι κ red false b))
  rw [externalCorners_next_side, h] at ha
  rw [externalCorners_next_edge, Equiv.symm_apply_apply] at hb
  exact ha.symm.trans hb.symm

end PartialComposition

end ExoticS4.Gl2.Blanchet
