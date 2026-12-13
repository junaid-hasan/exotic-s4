module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingChains
public import ExoticS4.Lib.Gl2.Blanchet.MarkedOrderedBlueTransport
public import ExoticS4.Lib.Gl2.Blanchet.RegularIntervalReachability

/-!
# Oriented endpoints of actual binding-side chains

Maximal directed chains of retained original binding-side pieces have
precisely the two external endpoints of their continued binding interval,
with the same ordered side at both ends
(BHPW Figure 1, l.478–487, 597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- The first original side of a binding chain follows an actual regular
piece (BHPW Figure 1, l.478–487, 616–627). -/
abbrev BindingInitial := RegularContinuation.Initial (D.sewing red).remainingNext
  (fun x => ¬ (D.sewing red).IsRegular x)

/-- The last original side of a binding chain precedes an actual regular
piece (BHPW Figure 1, l.478–487, 616–627). -/
abbrev BindingTerminal := RegularContinuation.Terminal (D.sewing red).remainingNext
  (fun x => ¬ (D.sewing red).IsRegular x)

/-- Actual incoming external sides are exactly initial binding-chain
pieces. No endpoint comparison is assumed (BHPW l.478–487, 616–627). -/
def bindingInitialEquiv : D.ExternalOriginalSide red false ≃ D.BindingInitial red :=
  (D.externalOriginalSideEquiv red false).trans
    ((D.sewing red).originalBindingEquiv.subtypeEquiv
      (fun s => (D.regular_prev_binding_iff red s).symm.trans not_not.symm))

/-- Actual outgoing external sides are exactly terminal binding-chain
pieces (BHPW Figure 1, l.478–487, 616–627). -/
def bindingTerminalEquiv : D.ExternalOriginalSide red true ≃ D.BindingTerminal red :=
  (D.externalOriginalSideEquiv red true).trans
    ((D.sewing red).originalBindingEquiv.subtypeEquiv
      (fun s => (D.regular_next_binding_iff red s).symm.trans not_not.symm))

/-- The initial interface retains its original occurrence
(BHPW Figure 1, l.478–487). -/
@[simp] theorem bindingInitialEquiv_val (x : D.ExternalOriginalSide red false) :
    (D.bindingInitialEquiv red x).val =
      (D.sewing red).originalBindingPiece ((D.externalOriginalSideEquiv red false x).val) := by
  rfl

/-- The terminal interface retains its original occurrence
(BHPW Figure 1, l.478–487). -/
@[simp] theorem bindingTerminalEquiv_val (x : D.ExternalOriginalSide red true) :
    (D.bindingTerminalEquiv red x).val =
      (D.sewing red).originalBindingPiece ((D.externalOriginalSideEquiv red true x).val) := by
  rfl

/-- A directed path through binding pieces preserves its component and
ordered side at every step (BHPW Figure 1, l.478–487). -/
theorem bindingSideClass_path (h : D.Compatible)
    {a b : (D.sewing red).BindingPiece}
    (hp : RegularContinuation.Path (D.sewing red).remainingNext
      (fun x => ¬ (D.sewing red).IsRegular x) a b) :
    D.bindingSideClass red a = D.bindingSideClass red b := by
  induction hp with
  | refl => rfl
  | tail hp hab ih => exact ih.trans (D.bindingSideClass_step red h hab)

/-- The actual terminal piece of each maximal binding interval has the
same continued binding and ordered side as its actual initial piece
(BHPW Figure 1, l.478–487, 616–627). -/
theorem bindingSideClass_endpoints (h : D.Compatible) (a : D.BindingInitial red) :
    D.bindingSideClass red
      (RegularContinuation.endpoints (D.sewing red).remainingNext
        (fun x => ¬ (D.sewing red).IsRegular x) a).val =
      D.bindingSideClass red a.val :=
  (D.bindingSideClass_path red h (RegularContinuation.endpoints_path
    (D.sewing red).remainingNext (fun x => ¬ (D.sewing red).IsRegular x) a)).symm

/-- Every open continued ordered side has exactly one actual initial
binding-chain piece (BHPW Figure 1, l.478–487, 616–627). -/
def bindingIntervalInitial :
    (D.OpenContinuedBinding × FacetSide red) ≃ D.BindingInitial red :=
  (D.externalSideEquiv red false).symm.trans (D.bindingInitialEquiv red)

/-- Every open continued ordered side has exactly one actual terminal
binding-chain piece (BHPW Figure 1, l.478–487, 616–627). -/
def bindingIntervalTerminal :
    (D.OpenContinuedBinding × FacetSide red) ≃ D.BindingTerminal red :=
  (D.externalSideEquiv red true).symm.trans (D.bindingTerminalEquiv red)

/-- The initial binding-chain piece retains the open binding and side
used to parametrize it (BHPW Figure 1, l.478–487). -/
@[simp] theorem bindingIntervalInitial_class (x : D.OpenContinuedBinding × FacetSide red) :
    D.bindingSideClass red (D.bindingIntervalInitial red x).val = (x.1.val, x.2) := by
  simpa only [bindingIntervalInitial, Equiv.trans_apply, bindingInitialEquiv_val,
    bindingSideClass_original, ← externalSideEquiv_apply, Equiv.apply_symm_apply] using
    (D.externalSideAt_component red false ((D.externalSideEquiv red false).symm x)).symm

/-- The terminal binding-chain piece retains the same open binding and
ordered side (BHPW Figure 1, l.478–487). -/
@[simp] theorem bindingIntervalTerminal_class (x : D.OpenContinuedBinding × FacetSide red) :
    D.bindingSideClass red (D.bindingIntervalTerminal red x).val = (x.1.val, x.2) := by
  simpa only [bindingIntervalTerminal, Equiv.trans_apply, bindingTerminalEquiv_val,
    bindingSideClass_original, ← externalSideEquiv_apply, Equiv.apply_symm_apply] using
    (D.externalSideAt_component red true ((D.externalSideEquiv red true).symm x)).symm

/-- The binding component and ordered side uniquely determine the actual
terminal chain interface (BHPW Figure 1, l.478–487). -/
theorem bindingTerminal_class_injective : Function.Injective
    (fun a : D.BindingTerminal red => D.bindingSideClass red a.val) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := (D.bindingIntervalTerminal red).surjective a
  obtain ⟨y, rfl⟩ := (D.bindingIntervalTerminal red).surjective b
  exact congrArg (D.bindingIntervalTerminal red)
    (Prod.ext (Subtype.ext (congrArg Prod.fst
      ((D.bindingIntervalTerminal_class red x).symm.trans
        (hab.trans (D.bindingIntervalTerminal_class red y)))))
      (congrArg (fun z : D.ContinuedBinding × FacetSide red => z.2)
        ((D.bindingIntervalTerminal_class red x).symm.trans
        (hab.trans (D.bindingIntervalTerminal_class red y)))))

/-- Following the actual directed binding chain reaches the other
external interface of exactly the same ordered continued side. This
compares the finite path itself, not only its connected component
(BHPW Figure 1, l.478–487, 616–627). -/
theorem bindingInterval_endpoints (h : D.Compatible)
    (x : D.OpenContinuedBinding × FacetSide red) :
    RegularContinuation.endpoints (D.sewing red).remainingNext
      (fun a => ¬ (D.sewing red).IsRegular a) (D.bindingIntervalInitial red x) =
        D.bindingIntervalTerminal red x := by
  apply D.bindingTerminal_class_injective red
  exact (D.bindingSideClass_endpoints red h _).trans
    ((D.bindingIntervalInitial_class red x).trans
      (D.bindingIntervalTerminal_class red x).symm)

/-- Every original side on an open continued binding occurs in the
actual directed chain from its incoming external interface
(BHPW Figure 1, l.478–487, 616–627). -/
theorem bindingInterval_path (h : D.Compatible)
    (x : D.OpenContinuedBinding × FacetSide red) (a : (D.sewing red).BindingPiece)
    (ha : D.bindingSideClass red a = (x.1.val, x.2)) :
    RegularContinuation.Path (D.sewing red).remainingNext
      (fun z => ¬ (D.sewing red).IsRegular z) (D.bindingIntervalInitial red x).val a :=
  RegularContinuation.path_of_component_eq (D.sewing red).remainingNext
    (fun z => ¬ (D.sewing red).IsRegular z) (D.bindingIntervalInitial red x) a
    ((D.bindingChain_eq_iff red h _ _).mpr
      ((D.bindingIntervalInitial_class red x).trans ha.symm))

/-- An original binding piece lies in a maximal directed interval
precisely when its continued binding has two external endpoints
(BHPW Figure 1, l.478–487, 616–627). -/
theorem bindingPiece_interval_iff (h : D.Compatible) (a : (D.sewing red).BindingPiece) :
    (∃ b : D.BindingInitial red, RegularContinuation.Path (D.sewing red).remainingNext
      (fun z => ¬ (D.sewing red).IsRegular z) b.val a) ↔
        D.externalEndpointCount (D.bindingSideClass red a).1 = 2 := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨x, rfl⟩ := (D.bindingIntervalInitial red).surjective b
    exact (congrArg (fun z : D.ContinuedBinding × FacetSide red =>
      D.externalEndpointCount z.1) ((D.bindingSideClass_path red h hb).symm.trans
        (D.bindingIntervalInitial_class red x))).trans x.1.property
  · intro ha
    exact ⟨D.bindingIntervalInitial red (⟨_, ha⟩, (D.bindingSideClass red a).2),
      D.bindingInterval_path red h _ a rfl⟩

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
