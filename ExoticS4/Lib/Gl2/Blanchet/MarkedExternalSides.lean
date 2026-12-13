module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedExternalInterface

/-!
# Ordered sides of continued open bindings

The oriented external endpoints identify every ordered side of an open
continued binding with exactly one original external side at each end
(BHPW Figure 1, l.478–487, 597–627; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- The open continued binding incident to an external vertex
(BHPW Figure 1, l.478–487). -/
def openBindingAt (v : D.ExternalVertex) : D.OpenContinuedBinding :=
  BindingGluing.openBindingAt F.intervals G.intervals D.vertexLeft D.vertexRight v

/-- The original external vertex belonging to an ordered side
(BHPW Figure 1, l.478–487). -/
def originalSideEndpoint (red terminal : Bool)
    (x : ExternalOriginalSide D red terminal) : D.ExternalVertex :=
  match x with
  | .inl s => .inl ⟨F.intervals.endpoint (s.val.1, terminal ^^ red), s.property⟩
  | .inr s => .inr ⟨G.intervals.endpoint (s.val.1, (!terminal) ^^ red), s.property⟩

/-- Its external orientation is the specified binding-side endpoint
(BHPW Figure 1, l.478–487). -/
theorem orientation_originalSideEndpoint (red terminal : Bool)
    (x : ExternalOriginalSide D red terminal) :
    externalOrientation D (originalSideEndpoint D red terminal x) =
      (terminal ^^ red) := by
  cases x <;> simp only [originalSideEndpoint, externalOrientation,
    BindingGluing.externalOrientation, Sum.elim_inl,
    Sum.elim_inr, BindingIntervals.terminalAt_endpoint]
  cases terminal <;> cases red <;> rfl

/-- Retain the positive or negative side at the original endpoint
(BHPW Figure 1, l.478–487). -/
def originalSideOrder (red terminal : Bool)
    (x : ExternalOriginalSide D red terminal) : FacetSide red :=
  Sum.elim (fun s => s.val.2) (fun s => s.val.2) x

/-- An open continued side is uniquely determined by its oriented
external endpoint and ordered side (BHPW Figure 1, l.478–487, 597–627). -/
def externalSideAt (red terminal : Bool) :
    ExternalOriginalSide D red terminal →
      OpenContinuedBinding D × FacetSide red :=
  fun x => (openBindingAt D (originalSideEndpoint D red terminal x),
    originalSideOrder D red terminal x)

/-- The continued side reconstructs its actual original external
endpoint (BHPW Figure 1, l.478–487, 597–627). -/
theorem endpoint_externalSideAt (red terminal : Bool)
    (x : ExternalOriginalSide D red terminal) :
    intervalEndpoints D ((externalSideAt D red terminal x).1, terminal ^^ red) =
      originalSideEndpoint D red terminal x := by
  have h := (intervalEndpoints D).apply_symm_apply
    (originalSideEndpoint D red terminal x)
  change intervalEndpoints D
    (openBindingAt D (originalSideEndpoint D red terminal x),
      externalOrientation D (originalSideEndpoint D red terminal x)) = _ at h
  rw [orientation_originalSideEndpoint] at h
  exact h

/-- Every open side has exactly one original side at each external
endpoint; internal original intervals have been contracted
(BHPW Figure 1, l.478–487, 597–627). -/
theorem externalSideAt_bijective (red terminal : Bool) :
    Function.Bijective (externalSideAt D red terminal) := by
  constructor
  · intro x y h
    have hv : originalSideEndpoint D red terminal x =
        originalSideEndpoint D red terminal y := by
      rw [← endpoint_externalSideAt, ← endpoint_externalSideAt, congrArg Prod.fst h]
    have hs := congrArg Prod.snd h
    change originalSideOrder D red terminal x =
      originalSideOrder D red terminal y at hs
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
    have hb := binding_intervalEndpoints D c (terminal ^^ red)
    have ho := orientation_intervalEndpoints D c (terminal ^^ red)
    rcases ha : intervalEndpoints D (c, terminal ^^ red) with v | v
    · have ht : F.intervals.terminalAt v.val = (terminal ^^ red) := by
        simpa only [ha, externalOrientation, BindingGluing.externalOrientation, Sum.elim_inl]
          using ho
      have he : F.intervals.endpoint (F.intervals.intervalAt v.val, terminal ^^ red) = v.val := by
        rw [← ht, F.intervals.endpoint_at]
      refine ⟨.inl ⟨(F.intervals.intervalAt v.val, s), he.symm ▸ v.property⟩, ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        simpa only [ha, externalSideAt, openBindingAt, originalSideEndpoint, he,
          BindingGluing.openBindingAt,
          externalBinding, BindingGluing.externalBinding, Sum.elim_inl, Sum.elim_inr] using hb
      · rfl
    · have ht : G.intervals.terminalAt v.val = ((!terminal) ^^ red) := by
        have hh : Bool.not (G.intervals.terminalAt v.val) = (terminal ^^ red) := by
          simpa only [ha, externalOrientation, BindingGluing.externalOrientation, Sum.elim_inr]
            using ho
        cases terminal <;> cases red <;> cases h : G.intervals.terminalAt v.val <;> simp_all
      have he : G.intervals.endpoint
          (G.intervals.intervalAt v.val, (!terminal) ^^ red) = v.val := by
        rw [← ht, G.intervals.endpoint_at]
      refine ⟨.inr ⟨(G.intervals.intervalAt v.val, s), he.symm ▸ v.property⟩, ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        simpa only [ha, externalSideAt, openBindingAt, originalSideEndpoint, he,
          BindingGluing.openBindingAt,
          externalBinding, BindingGluing.externalBinding, Sum.elim_inl, Sum.elim_inr] using hb
      · rfl

/-- Each ordered continued side has precisely one original external
side at either endpoint (BHPW Figure 1, l.478–487, 597–627). -/
def externalSideEquiv (red terminal : Bool) :
    D.ExternalOriginalSide red terminal ≃ (D.OpenContinuedBinding × FacetSide red) :=
  Equiv.ofBijective (D.externalSideAt red terminal) (D.externalSideAt_bijective red terminal)

/-- Outgoing ordered continued sides parametrize the actual regular
intervals (BHPW Figure 1, l.478–487, 616–620). -/
def initialSideEquiv (red : Bool) :
    (D.OpenContinuedBinding × FacetSide red) ≃ (D.sewing red).RegularInitial :=
  (D.externalSideEquiv red true).symm.trans (D.regularInitialEquiv red)

/-- Incoming ordered continued sides parametrize the actual terminal
regular pieces (BHPW Figure 1, l.478–487, 616–620). -/
def terminalSideEquiv (red : Bool) :
    (D.OpenContinuedBinding × FacetSide red) ≃ (D.sewing red).RegularTerminal :=
  (D.externalSideEquiv red false).symm.trans (D.regularTerminalEquiv red)


/-- The actual continued component and order of an original side
(BHPW Figure 1, l.478–487). -/
def originalSideClass (red : Bool) :
    (D.sewing red).OriginalSide → D.ContinuedBinding × FacetSide red :=
  Sum.elim (fun s => (D.bindingClass (.inl s.1), s.2))
    (fun s => (D.bindingClass (.inr s.1), s.2))

/-- Passing to the continued external side retains its binding component
and its positive or negative order (BHPW Figure 1, l.478–487, 616–620). -/
theorem externalSideAt_component (red terminal : Bool)
    (x : D.ExternalOriginalSide red terminal) :
    ((D.externalSideAt red terminal x).1.val, (D.externalSideAt red terminal x).2) =
      D.originalSideClass red ((D.externalOriginalSideEquiv red terminal x).val) := by
  cases x <;>
    simp only [externalSideAt, originalSideEndpoint, openBindingAt,
      BindingGluing.openBindingAt, BindingGluing.externalBinding,
      Sum.elim_inl, Sum.elim_inr, BindingIntervals.intervalAt_endpoint,
      originalSideOrder, originalSideClass, externalOriginalSideEquiv, Equiv.coe_fn_mk,
      bindingClass, BindingGluing.bindingClass]

/-- Following each actual regular interval from its outgoing to its
incoming continued binding side (BHPW Figure 1, l.478–487, 616–620). -/
def regularSideEndpoints (red : Bool) :
    Equiv.Perm (D.OpenContinuedBinding × FacetSide red) :=
  (D.initialSideEquiv red).trans
    ((D.sewing red).regularEndpoints.trans (D.terminalSideEquiv red).symm)

/-- The continued-side permutation is the proved actual external regular
continuation (BHPW Figure 1, l.478–487, 616–620). -/
theorem regularSideEndpoints_external (red : Bool) (x : D.ExternalOriginalSide red true) :
    D.regularSideEndpoints red (D.externalSideAt red true x) =
      D.externalSideAt red false (D.regularExternalEndpoints red x) := by
  change (D.externalSideEquiv red false)
    ((D.regularTerminalEquiv red).symm
      ((D.sewing red).regularEndpoints
        ((D.regularInitialEquiv red) ((D.externalSideEquiv red true).symm
          ((D.externalSideEquiv red true) x))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
