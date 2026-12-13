/-
Scalar base change for framed movies, `Gl2DiskTheory`, and `FunctorialGl2Theory`.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramBaseChange

/-!
# Base change for `FunctorialGl2Theory`

Using the diagram and Morse base-change layer in `DiagramBaseChange`, this module constructs
scalar base change for framed diagrams, local movie templates, framed movies, `Gl2DiskTheory`,
and `FunctorialGl2Theory`, together with natural `L`-linear equivalences
`L ⊗[K] T.linkHomology ℓ ≃ₗ[L] (T.baseChange L).linkHomology ℓ`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.BaseChange

open CategoryTheory TensorProduct Equiv
open scoped ExoticS4.Gl2.Tangle.BaseChange Web

set_option backward.isDefEq.respectTransparency false

variable (K L : Type) [Field K] [Field L] [Algebra K L]
variable {R : Type} [CommRing R] [Algebra K R] [Invertible (2 : R)]
variable (P : Pigments R)

/-! ### Framed diagrams, templates, and movies -/

/-- Two framed diagrams are equal when their underlying diagrams are equal and their decorations
are heterogeneously equal. -/
theorem framedDiagram_eq {R' k' : Type} [CommRing R'] {P' : Pigments R'} {C : Type}
    {B : Movie.DiagramBoundary C} {D₁ D₂ : Movie.FramedDiagram P' k' B}
    (hd : D₁.diagram = D₂.diagram) (hdec : HEq D₁.decoration D₂.decoration) : D₁ = D₂ := by
  rcases D₁ with ⟨d₁, dec₁⟩
  rcases D₂ with ⟨d₂, dec₂⟩
  dsimp only at hd hdec
  subst hd
  subst hdec
  rfl

/-- Two framed contexts are equal when their algebraic contexts are equal and their decoration
maps are heterogeneously equal. -/
theorem framedContext_eq {R' k' : Type} [CommRing R'] {P' : Pigments R'} {C C' : Type}
    {B : Movie.DiagramBoundary C} {B' : Movie.DiagramBoundary C'}
    {H₁ H₂ : Movie.FramedContext P' k' B B'}
    (ha : H₁.algebra = H₂.algebra)
    (hd : ∀ D, HEq (H₁.decorate D) (H₂.decorate D)) : H₁ = H₂ := by
  rcases H₁ with ⟨a₁, d₁⟩
  rcases H₂ with ⟨a₂, d₂⟩
  dsimp only at ha hd
  subst ha
  congr 1
  funext D
  exact eq_of_heq (hd D)

/-- Transport a diagram decoration along scalar base change. -/
def decorationBC {C : Type} {B : Movie.DiagramBoundary C} {D : Diagram P K C}
    (d : Movie.DiagramDecoration B D) : Movie.DiagramDecoration B (diagramBC K L P D) where
  components := d.components
  boundaryComponent := d.boundaryComponent
  boundary_shape := d.boundary_shape
  overComponent i := d.overComponent (i.cast (diagramBC_crossings K L P D))
  underComponent i := d.underComponent (i.cast (diagramBC_crossings K L P D))
  correction := d.correction

/-- Inverse phantom transport of a diagram decoration back to `K`. -/
def decorationUnBC {C : Type} {B : Movie.DiagramBoundary C} {D : Diagram (P.baseChange K L) L C}
    (d : Movie.DiagramDecoration B D) : Movie.DiagramDecoration B (diagramUnBC K L P D) where
  components := d.components
  boundaryComponent := d.boundaryComponent
  boundary_shape := d.boundary_shape
  overComponent i := d.overComponent (i.cast (diagramUnBC_crossings K L P D))
  underComponent i := d.underComponent (i.cast (diagramUnBC_crossings K L P D))
  correction := d.correction

omit [Invertible (2 : R)] in
theorem decorationBC_selfWrithe {C : Type} {B : Movie.DiagramBoundary C} {D : Diagram P K C}
    (d : Movie.DiagramDecoration B D) (i : Fin d.components) :
    (decorationBC K L P d).selfWrithe i = d.selfWrithe i := by
  unfold Movie.DiagramDecoration.selfWrithe Movie.DiagramDecoration.crossingContribution
  let e : Fin (diagramBC K L P D).crossings ≃ Fin D.crossings :=
    finCongr (diagramBC_crossings K L P D)
  refine Fintype.sum_equiv e _ _ fun x => ?_
  change (if d.overComponent (e x) = i ∧ d.underComponent (e x) = i then
      (Movie.Diagram.crossingSign (diagramBC K L P D) x).value else 0) =
    if d.overComponent (e x) = i ∧ d.underComponent (e x) = i then
      (Movie.Diagram.crossingSign D (e x)).value else 0
  rw [diagramBC_crossingSign K L P D x]
  rfl

omit [Invertible (2 : R)] in
theorem decorationUnBC_selfWrithe {C : Type} {B : Movie.DiagramBoundary C}
    {D : Diagram (P.baseChange K L) L C} (d : Movie.DiagramDecoration B D) (i : Fin d.components) :
    (decorationUnBC K L P d).selfWrithe i = d.selfWrithe i := by
  unfold Movie.DiagramDecoration.selfWrithe Movie.DiagramDecoration.crossingContribution
  let e : Fin (diagramUnBC K L P D).crossings ≃ Fin D.crossings :=
    finCongr (diagramUnBC_crossings K L P D)
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have h1 : ∀ {D₁ D₂ : Diagram (P.baseChange K L) L C} (h : D₁ = D₂)
      (y : Fin D₂.crossings),
      Movie.Diagram.crossingSign D₁ (y.cast (by rw [h])) = Movie.Diagram.crossingSign D₂ y := by
    rintro _ _ rfl _; rfl
  have hsign : Movie.Diagram.crossingSign D (e x) =
      Movie.Diagram.crossingSign (diagramUnBC K L P D) x := by
    have hD := diagramBC_diagramUnBC K L P D
    have h := diagramBC_crossingSign K L P (diagramUnBC K L P D) ((e x).cast (by rw [hD]))
    rw [h1 hD (e x)] at h
    exact h.trans (by congr 1)
  change (if d.overComponent (e x) = i ∧ d.underComponent (e x) = i then
      (Movie.Diagram.crossingSign (diagramUnBC K L P D) x).value else 0) =
    if d.overComponent (e x) = i ∧ d.underComponent (e x) = i then
      (Movie.Diagram.crossingSign D (e x)).value else 0
  rw [hsign]

/-- Transport a framed diagram along scalar base change. -/
def framedDiagramBC {C : Type} {B : Movie.DiagramBoundary C} (D : Movie.FramedDiagram P K B) :
    Movie.FramedDiagram (P.baseChange K L) L B where
  diagram := diagramBC K L P D.diagram
  decoration := decorationBC K L P D.decoration

/-- Inverse phantom transport of a framed diagram back to `K`. -/
def framedDiagramUnBC {C : Type} {B : Movie.DiagramBoundary C}
    (D : Movie.FramedDiagram (P.baseChange K L) L B) : Movie.FramedDiagram P K B where
  diagram := diagramUnBC K L P D.diagram
  decoration := decorationUnBC K L P D.decoration

omit [Invertible (2 : R)] in
theorem decorationUnBC_decorationBC {C : Type} {B : Movie.DiagramBoundary C} {D : Diagram P K C}
    (d : Movie.DiagramDecoration B D) :
    HEq (decorationUnBC K L P (decorationBC K L P d)) d := by
  have hD : diagramUnBC K L P (diagramBC K L P D) = D := diagramUnBC_diagramBC K L P D
  have hcast : ∀ {D' : Diagram P K C} (h : D' = D) (hc : D'.crossings = D.crossings)
      (ov un : Fin D'.crossings → Fin d.components)
      (hov : ∀ i, ov i = d.overComponent (i.cast hc))
      (hun : ∀ i, un i = d.underComponent (i.cast hc)),
      HEq (Movie.DiagramDecoration.mk (B := B) (D := D') d.components d.boundaryComponent
        d.boundary_shape ov un d.correction) d := by
    rintro D' rfl hc ov un hov hun
    have hov' : ov = d.overComponent := funext fun i => hov i
    have hun' : un = d.underComponent := funext fun i => hun i
    subst hov'; subst hun'
    exact HEq.rfl
  exact hcast hD (by rw [hD]) _ _ (fun _ => rfl) (fun _ => rfl)

omit [Invertible (2 : R)] in
theorem decorationBC_decorationUnBC {C : Type} {B : Movie.DiagramBoundary C}
    {D : Diagram (P.baseChange K L) L C} (d : Movie.DiagramDecoration B D) :
    HEq (decorationBC K L P (decorationUnBC K L P d)) d := by
  have hD : diagramBC K L P (diagramUnBC K L P D) = D := diagramBC_diagramUnBC K L P D
  have hcast : ∀ {D' : Diagram (P.baseChange K L) L C} (h : D' = D)
      (hc : D'.crossings = D.crossings)
      (ov un : Fin D'.crossings → Fin d.components)
      (hov : ∀ i, ov i = d.overComponent (i.cast hc))
      (hun : ∀ i, un i = d.underComponent (i.cast hc)),
      HEq (Movie.DiagramDecoration.mk (B := B) (D := D') d.components d.boundaryComponent
        d.boundary_shape ov un d.correction) d := by
    rintro D' rfl hc ov un hov hun
    have hov' : ov = d.overComponent := funext fun i => hov i
    have hun' : un = d.underComponent := funext fun i => hun i
    subst hov'; subst hun'
    exact HEq.rfl
  exact hcast hD (by rw [hD]) _ _ (fun _ => rfl) (fun _ => rfl)

omit [Invertible (2 : R)] in
theorem framedDiagramUnBC_framedDiagramBC {C : Type} {B : Movie.DiagramBoundary C}
    (D : Movie.FramedDiagram P K B) :
    framedDiagramUnBC K L P (framedDiagramBC K L P D) = D :=
  framedDiagram_eq (diagramUnBC_diagramBC K L P D.diagram)
    (decorationUnBC_decorationBC K L P D.decoration)

omit [Invertible (2 : R)] in
theorem framedDiagramBC_framedDiagramUnBC {C : Type} {B : Movie.DiagramBoundary C}
    (D : Movie.FramedDiagram (P.baseChange K L) L B) :
    framedDiagramBC K L P (framedDiagramUnBC K L P D) = D :=
  framedDiagram_eq (diagramBC_diagramUnBC K L P D.diagram)
    (decorationBC_decorationUnBC K L P D.decoration)

/-- Transport additional framing bookkeeping along scalar base change. -/
def framingBC {C : Type} {B : Movie.DiagramBoundary C} {Label : Type}
    {kind : Movie.AdditionalKind Label} {D E : Movie.FramedDiagram P K B} :
    Movie.AdditionalFraming kind D E →
      Movie.AdditionalFraming kind (framedDiagramBC K L P D) (framedDiagramBC K L P E) :=
  match kind with
  | .planarIsotopy => fun h =>
    { component := h.component, boundary := h.boundary, correction := h.correction
      writhe := fun i => by
        change (decorationBC K L P E.decoration).selfWrithe (h.component i) =
          (decorationBC K L P D.decoration).selfWrithe i
        rw [decorationBC_selfWrithe, decorationBC_selfWrithe]; exact h.writhe i }
  | .reidemeisterOne _ _ => fun h =>
    { component := h.component, boundary := h.boundary, active := h.active
      correction := h.correction
      writhe := fun i => by
        change (decorationBC K L P E.decoration).selfWrithe (h.component i) =
          (decorationBC K L P D.decoration).selfWrithe i + _
        rw [decorationBC_selfWrithe, decorationBC_selfWrithe]; exact h.writhe i }
  | .reidemeisterTwo _ _ => fun h =>
    { component := h.component, boundary := h.boundary, correction := h.correction
      writhe := fun i => by
        change (decorationBC K L P E.decoration).selfWrithe (h.component i) =
          (decorationBC K L P D.decoration).selfWrithe i
        rw [decorationBC_selfWrithe, decorationBC_selfWrithe]; exact h.writhe i }
  | .reidemeisterThree => fun h =>
    { component := h.component, boundary := h.boundary, correction := h.correction
      writhe := fun i => by
        change (decorationBC K L P E.decoration).selfWrithe (h.component i) =
          (decorationBC K L P D.decoration).selfWrithe i
        rw [decorationBC_selfWrithe, decorationBC_selfWrithe]; exact h.writhe i }
  | .coupon _ => fun _ => ()

/-- Inverse transport of additional framing bookkeeping back to `K`. -/
def framingUnBC {C : Type} {B : Movie.DiagramBoundary C} {Label : Type}
    {kind : Movie.AdditionalKind Label} {D E : Movie.FramedDiagram (P.baseChange K L) L B} :
    Movie.AdditionalFraming kind D E →
      Movie.AdditionalFraming kind (framedDiagramUnBC K L P D) (framedDiagramUnBC K L P E) :=
  match kind with
  | .planarIsotopy => fun h =>
    { component := h.component, boundary := h.boundary, correction := h.correction
      writhe := fun i => by
        change (decorationUnBC K L P E.decoration).selfWrithe (h.component i) =
          (decorationUnBC K L P D.decoration).selfWrithe i
        rw [decorationUnBC_selfWrithe, decorationUnBC_selfWrithe]; exact h.writhe i }
  | .reidemeisterOne _ _ => fun h =>
    { component := h.component, boundary := h.boundary, active := h.active
      correction := h.correction
      writhe := fun i => by
        change (decorationUnBC K L P E.decoration).selfWrithe (h.component i) =
          (decorationUnBC K L P D.decoration).selfWrithe i + _
        rw [decorationUnBC_selfWrithe, decorationUnBC_selfWrithe]; exact h.writhe i }
  | .reidemeisterTwo _ _ => fun h =>
    { component := h.component, boundary := h.boundary, correction := h.correction
      writhe := fun i => by
        change (decorationUnBC K L P E.decoration).selfWrithe (h.component i) =
          (decorationUnBC K L P D.decoration).selfWrithe i
        rw [decorationUnBC_selfWrithe, decorationUnBC_selfWrithe]; exact h.writhe i }
  | .reidemeisterThree => fun h =>
    { component := h.component, boundary := h.boundary, correction := h.correction
      writhe := fun i => by
        change (decorationUnBC K L P E.decoration).selfWrithe (h.component i) =
          (decorationUnBC K L P D.decoration).selfWrithe i
        rw [decorationUnBC_selfWrithe, decorationUnBC_selfWrithe]; exact h.writhe i }
  | .coupon _ => fun _ => ()

/-- Transport a framed one-hole context along scalar base change. -/
def framedContextBC {C C' : Type} {B : Movie.DiagramBoundary C} {B' : Movie.DiagramBoundary C'}
    (H : Movie.FramedContext P K B B') :
    Movie.FramedContext (P.baseChange K L) L B B' where
  algebra := contextBC K L P H.algebra
  decorate D' :=
    (contextBC_plug_unBC K L P H.algebra D'.diagram) ▸
      decorationBC K L P (H.decorate (framedDiagramUnBC K L P D'))

/-- Inverse phantom transport of a framed one-hole context back to `K`. -/
def framedContextUnBC {C C' : Type} {B : Movie.DiagramBoundary C} {B' : Movie.DiagramBoundary C'}
    (H : Movie.FramedContext (P.baseChange K L) L B B') : Movie.FramedContext P K B B' where
  algebra := contextUnBC K L P H.algebra
  decorate D :=
    (show diagramUnBC K L P (H.algebra.plug (diagramBC K L P D.diagram)) =
        (contextUnBC K L P H.algebra).plug D.diagram by
      have h := contextBC_plug K L P (contextUnBC K L P H.algebra) D.diagram
      rw [contextBC_contextUnBC] at h
      rw [h, diagramUnBC_diagramBC]) ▸
      decorationUnBC K L P (H.decorate (framedDiagramBC K L P D))

omit [Invertible (2 : R)] in
theorem framedContextUnBC_framedContextBC {C C' : Type} {B : Movie.DiagramBoundary C}
    {B' : Movie.DiagramBoundary C'} (H : Movie.FramedContext P K B B') :
    framedContextUnBC K L P (framedContextBC K L P H) = H := by
  apply framedContext_eq (contextUnBC_contextBC K L P H.algebra)
  intro D
  dsimp only [framedContextUnBC, framedContextBC]
  refine (eqRec_heq _ _).trans ?_
  have h1 : ∀ {D₁ D₂ : Diagram (P.baseChange K L) L C'} (h : D₁ = D₂)
      (d : Movie.DiagramDecoration B' D₁),
      HEq (decorationUnBC K L P (h ▸ d)) (decorationUnBC K L P d) := by
    rintro _ _ rfl _; exact HEq.rfl
  refine (h1 _ _).trans ((decorationUnBC_decorationBC K L P _).trans ?_)
  have hcong : ∀ {X₁ X₂ : Movie.FramedDiagram P K B} (h : X₁ = X₂),
      HEq (H.decorate X₁) (H.decorate X₂) := by
    rintro _ _ rfl; exact HEq.rfl
  exact hcong (framedDiagramUnBC_framedDiagramBC K L P D)

omit [Invertible (2 : R)] in
theorem framedContextBC_plug {C C' : Type} {B : Movie.DiagramBoundary C}
    {B' : Movie.DiagramBoundary C'} (H : Movie.FramedContext P K B B')
    (D : Movie.FramedDiagram P K B) :
    (framedContextBC K L P H).plug (framedDiagramBC K L P D) =
      framedDiagramBC K L P (H.plug D) := by
  apply framedDiagram_eq (contextBC_plug K L P H.algebra D.diagram)
  dsimp only [Movie.FramedContext.plug, framedContextBC]
  refine (eqRec_heq _ _).trans ?_
  have hcong : ∀ {X₁ X₂ : Movie.FramedDiagram P K B} (h : X₁ = X₂),
      HEq (decorationBC K L P (H.decorate X₁)) (decorationBC K L P (H.decorate X₂)) := by
    rintro _ _ rfl; exact HEq.rfl
  exact hcong (framedDiagramUnBC_framedDiagramBC K L P D)

/-- Transport local movie templates along scalar base change. -/
def templatesBC {Label : Type} (T : Movie.LocalTemplates P K Label) :
    Movie.LocalTemplates (P.baseChange K L) L Label where
  additional B kind D E :=
    T.additional B kind (framedDiagramUnBC K L P D) (framedDiagramUnBC K L P E)
  morse B D E m :=
    T.morse B (framedDiagramUnBC K L P D) (framedDiagramUnBC K L P E) (morseUnBC K L P m)
  exterior H := T.exterior (framedContextUnBC K L P H)

/-- Transport an additional template along scalar base change. -/
def additionalTemplateBC {Label C : Type} {T : Movie.LocalTemplates P K Label}
    {B : Movie.DiagramBoundary C} {kind : Movie.AdditionalKind Label}
    {D E : Movie.FramedDiagram P K B} (M : Movie.AdditionalTemplate T B kind D E) :
    Movie.AdditionalTemplate (templatesBC K L P T) B kind
      (framedDiagramBC K L P D) (framedDiagramBC K L P E) where
  framing := framingBC K L P M.framing
  model := show T.additional B kind
      (framedDiagramUnBC K L P (framedDiagramBC K L P D))
      (framedDiagramUnBC K L P (framedDiagramBC K L P E)) from
    (framedDiagramUnBC_framedDiagramBC K L P D).symm ▸
      (framedDiagramUnBC_framedDiagramBC K L P E).symm ▸ M.model

/-- Inverse transport of an additional template back to `K`. -/
def additionalTemplateUnBC {Label C : Type} {T : Movie.LocalTemplates P K Label}
    {B : Movie.DiagramBoundary C} {kind : Movie.AdditionalKind Label}
    {D E : Movie.FramedDiagram (P.baseChange K L) L B}
    (M : Movie.AdditionalTemplate (templatesBC K L P T) B kind D E) :
    Movie.AdditionalTemplate T B kind
      (framedDiagramUnBC K L P D) (framedDiagramUnBC K L P E) where
  framing := framingUnBC K L P M.framing
  model := M.model

/-- Transport a template event along scalar base change. -/
def templateEventBC {Label C : Type} {T : Movie.LocalTemplates P K Label}
    {D E : Diagram P K C} :
    Movie.TemplateEvent T D E →
      Movie.TemplateEvent (templatesBC K L P T) (diagramBC K L P D) (diagramBC K L P E)
  | .additional kind M => .additional kind (additionalTemplateBC K L P M)

/-- Transport a formal movie along scalar base change. -/
def movieBC {Label C : Type} {T : Movie.LocalTemplates P K Label}
    {D E : Diagram P K C} :
    Movie (Movie.TemplateEvent T) D E →
      Movie (Movie.TemplateEvent (templatesBC K L P T)) (diagramBC K L P D) (diagramBC K L P E)
  | .identity D => .identity (diagramBC K L P D)
  | .morse m => .morse (morseBC K L P m)
  | .event e => .event (templateEventBC K L P e)
  | .then m n => .then (movieBC m) (movieBC n)
  | .inContext H m =>
    (contextBC_plug K L P H _) ▸ (contextBC_plug K L P H _) ▸
      (.inContext (contextBC K L P H) (movieBC m))

/-- Transport a signed evaluator on local templates along scalar base change. -/
def signedEvaluatorBC {Label : Type} {T : Movie.LocalTemplates P K Label}
    (ev : T.SignedEvaluator) : (templatesBC K L P T).SignedEvaluator :=
  fun {_ _ _ D E} M =>
    let φ := ev (additionalTemplateUnBC K L P M)
    let hD : diagramBC K L P (framedDiagramUnBC K L P D).diagram = D.diagram :=
      diagramBC_diagramUnBC K L P D.diagram
    let hE : diagramBC K L P (framedDiagramUnBC K L P E).diagram = E.diagram :=
      diagramBC_diagramUnBC K L P E.diagram
    (eqToIso (congrArg Diagram.complex hD)).inv ≫ bcMap K L P φ ≫
      (eqToIso (congrArg Diagram.complex hE)).hom

omit [Invertible (2 : R)] in
theorem additionalTemplateUnBC_BC {Label C : Type} {T : Movie.LocalTemplates P K Label}
    {B : Movie.DiagramBoundary C} {kind : Movie.AdditionalKind Label}
    {D E : Movie.FramedDiagram P K B} (M : Movie.AdditionalTemplate T B kind D E) :
    HEq (additionalTemplateUnBC K L P (additionalTemplateBC K L P M)) M := by
  have hD : framedDiagramUnBC K L P (framedDiagramBC K L P D) = D :=
    framedDiagramUnBC_framedDiagramBC K L P D
  have hE : framedDiagramUnBC K L P (framedDiagramBC K L P E) = E :=
    framedDiagramUnBC_framedDiagramBC K L P E
  have haux : ∀ {D' E' : Movie.FramedDiagram P K B} (hD' : D' = D) (hE' : E' = E)
      (fr : Movie.AdditionalFraming kind D' E') (mod : T.additional B kind D' E')
      (hfr : HEq fr M.framing) (hmod : HEq mod M.model),
      HEq (Movie.AdditionalTemplate.mk (T := T) (B := B) (kind := kind) (D := D') (E := E')
        fr mod) M := by
    rintro _ _ rfl rfl fr mod hfr hmod
    have hfr' := eq_of_heq hfr
    have hmod' := eq_of_heq hmod
    cases M; dsimp only at hfr' hmod'; subst hfr'; subst hmod'; exact HEq.rfl
  refine haux hD hE _ _ ?_ ?_
  · have hbb : ∀ {D' E' : Movie.FramedDiagram P K B} (hD' : D' = D) (hE' : E' = E)
        (fr : Movie.BlackboardTransport D E) (fr' : Movie.BlackboardTransport D' E'),
        HEq fr'.component fr.component → HEq fr' fr := by
      rintro _ _ rfl rfl ⟨⟨c, _⟩, _, _⟩ ⟨⟨c', _⟩, _, _⟩ hc'
      have hc'' := eq_of_heq hc'; subst hc''; exact HEq.rfl
    cases kind with
    | planarIsotopy => exact hbb hD hE M.framing _ HEq.rfl
    | reidemeisterTwo _ _ => exact hbb hD hE M.framing _ HEq.rfl
    | reidemeisterThree => exact hbb hD hE M.framing _ HEq.rfl
    | coupon _ => exact HEq.rfl
    | reidemeisterOne sign dir =>
      have hc : ∀ {D' E' : Movie.FramedDiagram P K B} (hD' : D' = D) (hE' : E' = E)
          (fr : Movie.CurlTransport D E sign dir) (fr' : Movie.CurlTransport D' E' sign dir),
          HEq fr'.component fr.component → HEq fr'.active fr.active → HEq fr' fr := by
        rintro _ _ rfl rfl ⟨⟨c, _⟩, a, _, _⟩ ⟨⟨c', _⟩, a', _, _⟩ hc' ha'
        have hc'' := eq_of_heq hc'; have ha'' := eq_of_heq ha'
        subst hc''; subst ha''; exact HEq.rfl
      exact hc hD hE M.framing _ HEq.rfl HEq.rfl
  · have hmod : ∀ {D' E' : Movie.FramedDiagram P K B} (hD' : D = D') (hE' : E = E')
        (x : T.additional B kind D E),
        HEq (show T.additional B kind D' E' from hD' ▸ hE' ▸ x) x := by
      rintro _ _ rfl rfl _; exact HEq.rfl
    exact hmod hD.symm hE.symm M.model

theorem signedEvaluatorBC_eventMap {Label C : Type} {T : Movie.LocalTemplates P K Label}
    (ev : T.SignedEvaluator) {D E : Diagram P K C} (e : Movie.TemplateEvent T D E) :
    Movie.LocalTemplates.SignedEvaluator.eventMap (signedEvaluatorBC K L P ev)
        (templateEventBC K L P e) =
      bcMap K L P (Movie.LocalTemplates.SignedEvaluator.eventMap ev e) := by
  cases e with
  | @additional B D E kind M =>
    change (eqToIso (congrArg Diagram.complex
        (diagramBC_diagramUnBC K L P (diagramBC K L P D.diagram)))).inv ≫
      bcMap K L P (ev (additionalTemplateUnBC K L P (additionalTemplateBC K L P M))) ≫
      (eqToIso (congrArg Diagram.complex
        (diagramBC_diagramUnBC K L P (diagramBC K L P E.diagram)))).hom =
      bcMap K L P (ev M)
    have haux : ∀ {D' E' : Movie.FramedDiagram P K B} (hD' : D' = D) (hE' : E' = E)
        (M' : Movie.AdditionalTemplate T B kind D' E') (hM' : HEq M' M)
        (hd1 : diagramBC K L P D'.diagram = diagramBC K L P D.diagram)
        (hd2 : diagramBC K L P E'.diagram = diagramBC K L P E.diagram),
        (eqToIso (congrArg Diagram.complex hd1)).inv ≫
          bcMap K L P (ev M') ≫
          (eqToIso (congrArg Diagram.complex hd2)).hom = bcMap K L P (ev M) := by
      rintro _ _ rfl rfl M' hM' _ _
      have hM'' := eq_of_heq hM'
      subst hM''
      simp
    exact haux (framedDiagramUnBC_framedDiagramBC K L P D)
      (framedDiagramUnBC_framedDiagramBC K L P E) _ (additionalTemplateUnBC_BC K L P M)
      (diagramBC_diagramUnBC K L P (diagramBC K L P D.diagram))
      (diagramBC_diagramUnBC K L P (diagramBC K L P E.diagram))

theorem movie_map_eqRec {R' k' : Type} [CommRing R'] [CommRing k'] [Algebra k' R']
    [Invertible (2 : R')] {P' : Pigments R'} {C : Type}
    {Ev : {C : Type} → Diagram P' k' C → Diagram P' k' C → Type*}
    (ev : ∀ {C : Type} {X Y : Diagram P' k' C}, Ev X Y → (X.complex ⟶ Y.complex))
    {D₁ D₂ E₁ E₂ : Diagram P' k' C} (hD : D₁ = D₂) (hE : E₁ = E₂) (m : Movie Ev D₁ E₁) :
    (hD ▸ hE ▸ m : Movie Ev D₂ E₂).map ev =
      (eqToIso (congrArg Diagram.complex hD)).inv ≫ m.map ev ≫
        (eqToIso (congrArg Diagram.complex hE)).hom := by
  subst hD; subst hE; simp

theorem movieBC_map {Label C : Type} {T : Movie.LocalTemplates P K Label}
    (ev : T.SignedEvaluator) {D E : Diagram P K C} (m : Movie (Movie.TemplateEvent T) D E) :
    (movieBC K L P m).map
        (Movie.LocalTemplates.SignedEvaluator.eventMap (signedEvaluatorBC K L P ev)) =
      bcMap K L P (m.map (Movie.LocalTemplates.SignedEvaluator.eventMap ev)) := by
  induction m with
  | identity D => exact (bcMap_id K L P D).symm
  | morse m => exact morseBC_map K L P m
  | event e => exact signedEvaluatorBC_eventMap K L P ev e
  | «then» m n ihm ihn =>
    change (movieBC K L P m).map _ ≫ (movieBC K L P n).map _ = bcMap K L P (_ ≫ _)
    rw [ihm, ihn, bcMap_comp]
  | inContext H m ih =>
    dsimp only [movieBC]
    rw [movie_map_eqRec]
    dsimp only [Movie.map]
    rw [ih, ← contextBC_map K L P H
      (m.map (Movie.LocalTemplates.SignedEvaluator.eventMap ev))]
    simp [Category.assoc]

/-- Transport a Morse template certificate along equalities of endpoints and events. -/
def morseModelTransport {Label C : Type} {T : Movie.LocalTemplates P K Label}
    {B : Movie.DiagramBoundary C} {D D' E E' : Movie.FramedDiagram P K B}
    (hD : D' = D) (hE : E' = E) {m : Morse D.diagram E.diagram}
    {m' : Morse D'.diagram E'.diagram} (hm : HEq m' m) (model : T.morse B D E m) :
    T.morse B D' E' m' := by
  subst hD; subst hE
  cases eq_of_heq hm
  exact model

/-- Transport a framed movie along scalar base change. -/
def framedMovieBC {Label C : Type} {T : Movie.LocalTemplates P K Label}
    {B : Movie.DiagramBoundary C} {D E : Movie.FramedDiagram P K B} :
    Movie.FramedMovie T D E →
      Movie.FramedMovie (templatesBC K L P T) (framedDiagramBC K L P D) (framedDiagramBC K L P E)
  | .identity D => .identity (framedDiagramBC K L P D)
  | .morse m model =>
    .morse (morseBC K L P m)
      (morseModelTransport K P (framedDiagramUnBC_framedDiagramBC K L P D)
        (framedDiagramUnBC_framedDiagramBC K L P E) (morseUnBC_morseBC K L P m) model)
  | .additional kind M => .additional kind (additionalTemplateBC K L P M)
  | .then m n => .then (framedMovieBC m) (framedMovieBC n)
  | .inContext H hH m =>
    (framedContextBC_plug K L P H _) ▸ (framedContextBC_plug K L P H _) ▸
      (.inContext (framedContextBC K L P H) (by
        change T.exterior (framedContextUnBC K L P (framedContextBC K L P H))
        rw [framedContextUnBC_framedContextBC]
        exact hH) (framedMovieBC m))

theorem framedMovie_toAlgebra_eqRec {R' k' Label : Type} [CommRing R']
    {P' : Pigments R'} {T' : Movie.LocalTemplates P' k' Label} {C : Type}
    {B : Movie.DiagramBoundary C} {D₁ D₂ E₁ E₂ : Movie.FramedDiagram P' k' B}
    (hD : D₁ = D₂) (hE : E₁ = E₂) (m : Movie.FramedMovie T' D₁ E₁) :
    (hD ▸ hE ▸ m : Movie.FramedMovie T' D₂ E₂).toAlgebra =
      (congrArg Movie.FramedDiagram.diagram hD) ▸
        (congrArg Movie.FramedDiagram.diagram hE) ▸ m.toAlgebra := by
  subst hD; subst hE; rfl

omit [Invertible (2 : R)] in
theorem framedMovieBC_toAlgebra {Label C : Type} {T : Movie.LocalTemplates P K Label}
    {B : Movie.DiagramBoundary C} {D E : Movie.FramedDiagram P K B}
    (m : Movie.FramedMovie T D E) :
    (framedMovieBC K L P m).toAlgebra = movieBC K L P m.toAlgebra := by
  induction m with
  | identity D => rfl
  | morse m model => rfl
  | additional kind M => rfl
  | «then» m n ihm ihn => simp [framedMovieBC, Movie.FramedMovie.toAlgebra, movieBC, ihm, ihn]
  | inContext H hH m ih =>
    dsimp only [framedMovieBC]
    rw [framedMovie_toAlgebra_eqRec]
    dsimp only [Movie.FramedMovie.toAlgebra, movieBC]
    rw [ih]
    rfl

theorem framedMovieBC_rawMap {Label C : Type} {T : Movie.LocalTemplates P K Label}
    (ev : T.SignedEvaluator) {B : Movie.DiagramBoundary C} {D E : Movie.FramedDiagram P K B}
    (m : Movie.FramedMovie T D E) :
    (framedMovieBC K L P m).rawMap
        (Movie.LocalTemplates.SignedEvaluator.eventMap (signedEvaluatorBC K L P ev)) =
      bcMap K L P (m.rawMap (Movie.LocalTemplates.SignedEvaluator.eventMap ev)) := by
  rw [Movie.FramedMovie.rawMap, framedMovieBC_toAlgebra, movieBC_map]
  rfl

/-! ### Sweep-around, spherical geometry, and signed movies -/

/-- Transport a sweep-around transfer pair along scalar base change. -/
def transferPairBC {Label : Type} {T : Movie.LocalTemplates P K Label}
    (S : SweepAround.TransferPair (Movie.TemplateEvent T)) :
    SweepAround.TransferPair (Movie.TemplateEvent (templatesBC K L P T)) where
  right := diagramBC K L P S.right
  left := diagramBC K L P S.left
  front := movieBC K L P S.front
  back := movieBC K L P S.back
  undoBack := movieBC K L P S.undoBack

theorem transferPairBC_identityLaw {Label : Type} {T : Movie.LocalTemplates P K Label}
    (ev : T.SignedEvaluator) (S : SweepAround.TransferPair (Movie.TemplateEvent T))
    (h : S.IdentityLaw (Movie.LocalTemplates.SignedEvaluator.eventMap ev)) :
    (transferPairBC K L P S).IdentityLaw
      (Movie.LocalTemplates.SignedEvaluator.eventMap (signedEvaluatorBC K L P ev)) := by
  change Cx.Homotopic
      (((movieBC K L P S.front).then (movieBC K L P S.undoBack)).map
        (Movie.LocalTemplates.SignedEvaluator.eventMap (signedEvaluatorBC K L P ev)))
      (𝟙 (diagramBC K L P S.right).complex)
  rw [Movie.map_then, movieBC_map, movieBC_map, ← bcMap_comp, ← bcMap_id]
  exact bcMap_homotopic K L P h

/-- Transport a spherical sweep comparison along scalar base change. -/
def sweepComparisonBC {Label : Type} {T : Movie.LocalTemplates P K Label}
    {B : Movie.DiagramBoundary Empty} {D E : Movie.FramedDiagram P K B}
    {ev : T.SignedEvaluator} {m n : Movie.FramedMovie T D E}
    (S : Movie.SphericalSweepComparison
      (Movie.LocalTemplates.SignedEvaluator.eventMap ev) m n) :
    Movie.SphericalSweepComparison
      (Movie.LocalTemplates.SignedEvaluator.eventMap (signedEvaluatorBC K L P ev))
      (framedMovieBC K L P m) (framedMovieBC K L P n) where
  collar := diagramBC K L P S.collar
  turn := movieBC K L P S.turn
  before := movieBC K L P S.before
  after := movieBC K L P S.after
  withTurn := by
    rw [framedMovieBC_rawMap, Movie.map_then, Movie.map_then, movieBC_map, movieBC_map,
      movieBC_map, ← bcMap_comp, ← bcMap_comp]
    exact bcMap_homotopic K L P S.withTurn
  withoutTurn := by
    rw [framedMovieBC_rawMap, Movie.map_then, movieBC_map, movieBC_map, ← bcMap_comp]
    exact bcMap_homotopic K L P S.withoutTurn
  pair := transferPairBC K L P S.pair
  endpoint := bcHEquiv K L P S.endpoint
  realizes_sweep := by
    rw [movieBC_map]
    change Cx.Homotopic
      (bcMap K L P (S.turn.map (Movie.LocalTemplates.SignedEvaluator.eventMap ev)))
      (bcMap K L P S.endpoint.hom ≫
        ((movieBC K L P S.pair.front).then (movieBC K L P S.pair.undoBack)).map
          (Movie.LocalTemplates.SignedEvaluator.eventMap (signedEvaluatorBC K L P ev)) ≫
        bcMap K L P S.endpoint.inv)
    rw [Movie.map_then, movieBC_map, movieBC_map, ← bcMap_comp, ← bcMap_comp, ← bcMap_comp]
    exact bcMap_homotopic K L P S.realizes_sweep
  k7 := transferPairBC_identityLaw K L P ev S.pair S.k7

/-- Whole-diagram local move packaging two framed movies over `L`. -/
def trivialLocalMove {Label : Type} {T : Movie.LocalTemplates P K Label}
    {B : Movie.DiagramBoundary Empty} {D E : Movie.FramedDiagram P K B}
    (m n : Movie.FramedMovie (templatesBC K L P T)
      (framedDiagramBC K L P D) (framedDiagramBC K L P E)) :
    Movie.SphericalLocalMove m n where
  Port := Empty
  exterior := .hole
  source := (framedDiagramBC K L P D).diagram
  target := (framedDiagramBC K L P E).diagram
  left := m.toAlgebra
  right := n.toAlgebra
  before := .identity (framedDiagramBC K L P D).diagram
  after := .identity (framedDiagramBC K L P E).diagram
  left_word evaluate := by
    change m.toAlgebra.map evaluate = 𝟙 _ ≫ (m.toAlgebra.map evaluate ≫ 𝟙 _)
    simp only [Category.id_comp, Category.comp_id]
  right_word evaluate := by
    change n.toAlgebra.map evaluate = 𝟙 _ ≫ (n.toAlgebra.map evaluate ≫ 𝟙 _)
    simp only [Category.id_comp, Category.comp_id]

/-- Transport spherical movie geometry along scalar base change. -/
def sphericalGeometryBC {Label : Type} {T : Movie.LocalTemplates P K Label}
    {B : Movie.DiagramBoundary Empty}
    {realizesLink : Movie.SphericalLinkRealization P K B}
    (G : Movie.SphericalMovieGeometry T B realizesLink) :
    Movie.SphericalMovieGeometry (templatesBC K L P T) B
      (fun ℓ pole D => realizesLink ℓ pole (framedDiagramUnBC K L P D)) where
  pole := G.pole
  diagram ℓ := framedDiagramBC K L P (G.diagram ℓ)
  diagram_represents ℓ := by
    rw [framedDiagramUnBC_framedDiagramBC]
    exact G.diagram_represents ℓ
  quantumDegree := G.quantumDegree
  quantumDegree_isotopic := G.quantumDegree_isotopic
  shiftedTarget ℓ q := framedDiagramBC K L P (G.shiftedTarget ℓ q)
  targetNormalization ℓ q :=
    (diagramComplexIso K L P (G.shiftedTarget ℓ q).diagram).trans
      (((cxBC K L P Empty).mapIso (G.targetNormalization ℓ q)).trans
        ((FoamCat.shiftCx q).mapIso (diagramComplexIso K L P (G.diagram ℓ).diagram).symm))
  Presentation := G.Presentation
  film m := framedMovieBC K L P (G.film m)
  represents := G.represents
  represents_degree := G.represents_degree
  move := G.move
  localMove _ _ := trivialLocalMove K L P _ _
  presents := G.presents
  complete := G.complete

/-- Transport signed spherical movies along scalar base change. -/
def signedSphericalMoviesBC {Label : Type} {T : Movie.LocalTemplates P K Label}
    {B : Movie.DiagramBoundary Empty}
    {realizesLink : Movie.SphericalLinkRealization P K B}
    {G : Movie.SphericalMovieGeometry T B realizesLink}
    (M : Movie.SignedSphericalMovies G) :
    Movie.SignedSphericalMovies (sphericalGeometryBC K L P G) where
  evaluator := signedEvaluatorBC K L P M.evaluator
  localComparison notSweep h := by
    change Cx.Homotopic
      ((framedMovieBC K L P (G.film _)).rawMap
        (Movie.LocalTemplates.SignedEvaluator.eventMap (signedEvaluatorBC K L P M.evaluator)))
      ((framedMovieBC K L P (G.film _)).rawMap
        (Movie.LocalTemplates.SignedEvaluator.eventMap (signedEvaluatorBC K L P M.evaluator)))
    rw [framedMovieBC_rawMap, framedMovieBC_rawMap]
    exact bcMap_homotopic K L P ((G.localMove notSweep h).homotopic (M.localComparison notSweep h))
  sweepAround h :=
    let ⟨S⟩ := M.sweepAround h
    ⟨sweepComparisonBC K L P S⟩

end ExoticS4.Gl2.Tangle.BaseChange

namespace ExoticS4

open CategoryTheory TensorProduct Gl2.Tangle Gl2.Tangle.BaseChange
open scoped ExoticS4.Gl2.Tangle.BaseChange

/-- Scalar base change of a `Gl2DiskTheory` along a field extension `K → L`. -/
def Gl2DiskTheory.baseChange {K : Type} [Field K] (T : Gl2DiskTheory K)
    (L : Type) [Field L] [Algebra K L] : Gl2DiskTheory L where
  disk m := (T.disk m).baseChange L
  web a := T.web a
  hom_h m a b h q hh := GComplex.Hdeg_baseChange_eq_bot (L := L) (T.hom_h m a b h q hh)
  hom_finite m a b q := by
    have := T.hom_finite m a b q
    exact GComplex.finite_Hdeg_baseChange (L := L)
  hom_rank m a b q := by
    have := T.hom_finite m a b q
    exact (GComplex.finrank_Hdeg_baseChange L _ 0 q).trans (T.hom_rank m a b q)
  generate m := (T.generate m).baseChange (L := L)

/-- Transport a `DGFunctor` into `FoamCat.Reduced.dgCatOn` along pointwise complex equalities. -/
def dgCatOnTransport {L R' : Type} [Field L] [CommRing R'] [Algebra L R'] [Invertible (2 : R')]
    {P' : Gl2.Pigments R'} {C I : Type} {F G : I → Cx (FoamCat P' L C)} (h : F = G) :
    DGCat.DGFunctor (FoamCat.Reduced.dgCatOn F) (FoamCat.Reduced.dgCatOn G) :=
  h ▸ DGCat.DGFunctor.id (FoamCat.Reduced.dgCatOn F)

theorem dgCatOnTransport_ff {L R' : Type} [Field L] [CommRing R'] [Algebra L R']
    [Invertible (2 : R')] {P' : Gl2.Pigments R'} {C I : Type}
    {F G : I → Cx (FoamCat P' L C)} (h : F = G) :
    (dgCatOnTransport h).IsQuasiFullyFaithful := by
  subst h
  intro a b
  change Function.Bijective ((DGCat.DGFunctor.id (FoamCat.Reduced.dgCatOn F)).map a b).mapH
  have hid : ((DGCat.DGFunctor.id (FoamCat.Reduced.dgCatOn F)).map a b).mapH = LinearMap.id := by
    refine LinearMap.ext fun ξ => ?_
    obtain ⟨x, hx, rfl⟩ := ((FoamCat.Reduced.dgCatOn F).Hom a b).exists_cls ξ
    rfl
  rw [hid]
  exact Function.bijective_id

theorem dgFunctor_comp_ff {L : Type} [Field L] {C D E : DGCat L}
    {F : DGCat.DGFunctor C D} {G : DGCat.DGFunctor D E}
    (hF : F.IsQuasiFullyFaithful) (hG : G.IsQuasiFullyFaithful) :
    (F.comp G).IsQuasiFullyFaithful := by
  intro a b
  change Function.Bijective ((F.comp G).map a b).mapH
  have hcomp : ((F.comp G).map a b).mapH =
      (G.map (F.obj a) (F.obj b)).mapH.comp (F.map a b).mapH := by
    refine LinearMap.ext fun ξ => ?_
    obtain ⟨x, hx, rfl⟩ := (C.Hom a b).exists_cls ξ
    rfl
  rw [hcomp]
  exact (hG (F.obj a) (F.obj b)).comp (hF a b)

/-- Scalar base change of a `FunctorialGl2Theory` along a field extension `K → L`. -/
def FunctorialGl2Theory.baseChange {K : Type} [Field K] (T : FunctorialGl2Theory.{u, v, w} K)
    (L : Type) [Field L] [Algebra K L] : FunctorialGl2Theory.{u, v, w} L where
  toGl2DiskTheory := T.toGl2DiskTheory.baseChange L
  R := L ⊗[K] T.R
  commRing := inferInstance
  algebra := inferInstance
  invertibleTwo := Gl2.invertibleTwoBaseChange K L T.R
  pigments := T.pigments.baseChange K L
  tee_transcendental := by
    rw [baseChange_teeVal T.pigments]
    exact transcendental_baseChange (K := K) (L := L) T.tee_transcendental
  vacuumComparison :=
    ((T.vacuumComparison.baseChange L).comp
      (dgCatOnFunctor K L T.pigments Empty
        (fun _ : Unit => Diagram.vacuum (P := T.pigments) (k := K)))).comp
      (dgCatOnTransport (funext fun _ => (vacuum_eq K L T.pigments).symm))
  vacuum_fullyFaithful :=
    dgFunctor_comp_ff
      (dgFunctor_comp_ff (T.vacuum_fullyFaithful.baseChange (L := L))
        (dgCatOnFunctor_ff K L T.pigments Empty _))
      (dgCatOnTransport_ff _)
  Label := T.Label
  templates := templatesBC K L T.pigments T.templates
  closedBoundary := T.closedBoundary
  realizesLink ℓ pole D := T.realizesLink ℓ pole (framedDiagramUnBC K L T.pigments D)
  spherical := sphericalGeometryBC K L T.pigments T.spherical
  signedMovies := signedSphericalMoviesBC K L T.pigments T.signedMovies

namespace FunctorialGl2Theory

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- Linear equivalence transporting reduced Hom cohomology along equalities of complexes. -/
def reducedHomCohCongr {R' k' : Type} [CommRing R'] [CommRing k'] [Algebra k' R']
    [Invertible (2 : R')] {P' : Gl2.Pigments R'} {C : Type}
    {K₁ K₁' K₂ K₂' : Cx (FoamCat P' k' C)} (h₁ : K₁ = K₁') (h₂ : K₂ = K₂') :
    (FoamCat.Reduced.homComplex K₁ K₂).H ≃ₗ[k'] (FoamCat.Reduced.homComplex K₁' K₂').H := by
  subst h₁; subst h₂
  exact LinearEquiv.refl k' _

theorem reducedHomCohCongr_map_Hdeg {R' k' : Type} [CommRing R'] [CommRing k'] [Algebra k' R']
    [Invertible (2 : R')] {P' : Gl2.Pigments R'} {C : Type}
    {K₁ K₁' K₂ K₂' : Cx (FoamCat P' k' C)} (h₁ : K₁ = K₁') (h₂ : K₂ = K₂') (h q : ℤ) :
    ((FoamCat.Reduced.homComplex K₁ K₂).Hdeg h q).map (reducedHomCohCongr h₁ h₂).toLinearMap =
      (FoamCat.Reduced.homComplex K₁' K₂').Hdeg h q := by
  subst h₁; subst h₂
  exact Submodule.map_id _

theorem reducedHomCohCongr_map_homologicalPiece {R' k' : Type} [CommRing R'] [CommRing k']
    [Algebra k' R'] [Invertible (2 : R')] {P' : Gl2.Pigments R'} {C : Type}
    {K₁ K₁' K₂ K₂' : Cx (FoamCat P' k' C)} (h₁ : K₁ = K₁') (h₂ : K₂ = K₂') (h : ℤ) :
    ((FoamCat.Reduced.homComplex K₁ K₂).homologicalPiece h).map
        (reducedHomCohCongr h₁ h₂).toLinearMap =
      (FoamCat.Reduced.homComplex K₁' K₂').homologicalPiece h := by
  subst h₁; subst h₂
  exact Submodule.map_id _

/-- Natural `L`-linear equivalence on spherical link homology under scalar base change. -/
def linkHomologyBaseChangeEquiv (T : FunctorialGl2Theory.{u, v, w} K) (L : Type)
    [Field L] [Algebra K L] (ℓ : FramedLink) :
    (L ⊗[K] T.linkHomology ℓ) ≃ₗ[L] (T.baseChange L).linkHomology ℓ :=
  (homComplexCohEquiv K L T.pigments Empty Diagram.vacuum
      (T.spherical.diagram ℓ).diagram.complex).trans
    (reducedHomCohCongr (vacuum_eq K L T.pigments).symm
      (diagramBC_complex K L T.pigments (T.spherical.diagram ℓ).diagram).symm)

/-- Natural `L`-linear equivalence on the vacuum complex homology. -/
def vacuumComplexBaseChangeEquiv (T : FunctorialGl2Theory.{u, v, w} K) (L : Type)
    [Field L] [Algebra K L] :
    (L ⊗[K] T.vacuumComplex.H) ≃ₗ[L] (T.baseChange L).vacuumComplex.H :=
  (homComplexCohEquiv K L T.pigments Empty Diagram.vacuum Diagram.vacuum).trans
    (reducedHomCohCongr (vacuum_eq K L T.pigments).symm (vacuum_eq K L T.pigments).symm)

theorem linkHomologyBaseChangeEquiv_map_Hdeg (T : FunctorialGl2Theory.{u, v, w} K) (L : Type)
    [Field L] [Algebra K L] (ℓ : FramedLink) (h q : ℤ) :
    (LinearMap.range (((T.linkComplex ℓ).Hdeg h q).subtype.baseChange L)).map
        (T.linkHomologyBaseChangeEquiv L ℓ).toLinearMap =
      ((T.baseChange L).linkComplex ℓ).Hdeg h q := by
  change Submodule.map
      ((reducedHomCohCongr (vacuum_eq K L T.pigments).symm
          (diagramBC_complex K L T.pigments (T.spherical.diagram ℓ).diagram).symm).toLinearMap.comp
        (homComplexCohEquiv K L T.pigments Empty Diagram.vacuum
          (T.spherical.diagram ℓ).diagram.complex).toLinearMap)
      (LinearMap.range (((FoamCat.Reduced.homComplex Diagram.vacuum
        (T.spherical.diagram ℓ).diagram.complex).Hdeg h q).subtype.baseChange L)) =
    (FoamCat.Reduced.homComplex Diagram.vacuum
      (diagramBC K L T.pigments (T.spherical.diagram ℓ).diagram).complex).Hdeg h q
  rw [Submodule.map_comp, homComplexCohEquiv_map_Hdeg, reducedHomCohCongr_map_Hdeg]

theorem linkHomologyBaseChangeEquiv_map_linkGrade (T : FunctorialGl2Theory.{u, v, w} K) (L : Type)
    [Field L] [Algebra K L] (ℓ : FramedLink) (h : ℤ) :
    (LinearMap.range ((T.linkGrade ℓ h).subtype.baseChange L)).map
        (T.linkHomologyBaseChangeEquiv L ℓ).toLinearMap =
      (T.baseChange L).linkGrade ℓ h := by
  change Submodule.map
      ((reducedHomCohCongr (vacuum_eq K L T.pigments).symm
          (diagramBC_complex K L T.pigments (T.spherical.diagram ℓ).diagram).symm).toLinearMap.comp
        (homComplexCohEquiv K L T.pigments Empty Diagram.vacuum
          (T.spherical.diagram ℓ).diagram.complex).toLinearMap)
      (LinearMap.range (((FoamCat.Reduced.homComplex Diagram.vacuum
        (T.spherical.diagram ℓ).diagram.complex).homologicalPiece h).subtype.baseChange L)) =
    (FoamCat.Reduced.homComplex Diagram.vacuum
      (diagramBC K L T.pigments (T.spherical.diagram ℓ).diagram).complex).homologicalPiece h
  rw [Submodule.map_comp, homComplexCohEquiv_map_homologicalPiece,
    reducedHomCohCongr_map_homologicalPiece]

theorem reducedHomCohCongr_mapFromShift {R' k' : Type} [CommRing R'] [CommRing k'] [Algebra k' R']
    [Invertible (2 : R')] {P' : Gl2.Pigments R'} {C : Type}
    {vac vac' K₁ K₁' K₂ K₂' : Cx (FoamCat P' k' C)}
    (hvac : vac = vac') (h₁ : K₁ = K₁') (h₂ : K₂ = K₂') (q : ℤ)
    (ψ : K₁ ⟶ (FoamCat.shiftCx q).obj K₂) (y : (FoamCat.Reduced.homComplex vac K₁).H) :
    reducedHomCohCongr hvac h₂ (FoamCat.Reduced.mapFromShift vac q ψ y) =
      FoamCat.Reduced.mapFromShift vac' q
        ((eqToIso h₁).inv ≫ ψ ≫ (FoamCat.shiftCx q).map (eqToIso h₂).hom)
        (reducedHomCohCongr hvac h₁ y) := by
  subst hvac; subst h₁; subst h₂
  simp [reducedHomCohCongr]

theorem linkHomologyBaseChangeEquiv_cobordismMap (T : FunctorialGl2Theory.{u, v, w} K) (L : Type)
    [Field L] [Algebra K L] {ℓ ℓ' : FramedLink} (S : Movie.SphericalCobordism ℓ ℓ')
    (c : L) (x : T.linkHomology ℓ) :
    T.linkHomologyBaseChangeEquiv L ℓ' (c ⊗ₜ[K] T.cobordismMap S x) =
      (T.baseChange L).cobordismMap S (T.linkHomologyBaseChangeEquiv L ℓ (c ⊗ₜ[K] x)) := by
  let m := (T.spherical.presents ℓ ℓ' S).choose
  let q := T.spherical.quantumDegree S
  let φ : (T.spherical.diagram ℓ).diagram.complex ⟶
      (FoamCat.shiftCx q).obj (T.spherical.diagram ℓ').diagram.complex :=
    (T.spherical.film m).rawMap T.signedMovies.eventMap ≫
      (T.spherical.targetNormalization ℓ' q).hom
  let ψ : (cxBC K L T.pigments Empty).obj (T.spherical.diagram ℓ).diagram.complex ⟶
      (FoamCat.shiftCx q).obj
        ((cxBC K L T.pigments Empty).obj (T.spherical.diagram ℓ').diagram.complex) :=
    (cxBC K L T.pigments Empty).map φ
  have hφ :
      ((T.baseChange L).spherical.film m).rawMap (T.baseChange L).signedMovies.eventMap ≫
        ((T.baseChange L).spherical.targetNormalization ℓ' q).hom =
      (eqToIso (diagramBC_complex K L T.pigments (T.spherical.diagram ℓ).diagram).symm).inv ≫
        ψ ≫
        (FoamCat.shiftCx q).map
          (eqToIso
            (diagramBC_complex K L T.pigments (T.spherical.diagram ℓ').diagram).symm).hom := by
    change (framedMovieBC K L T.pigments (T.spherical.film m)).rawMap
        (Movie.LocalTemplates.SignedEvaluator.eventMap
          (signedEvaluatorBC K L T.pigments T.signedMovies.evaluator)) ≫
      ((diagramComplexIso K L T.pigments (T.spherical.shiftedTarget ℓ' q).diagram).hom ≫
        (cxBC K L T.pigments Empty).map (T.spherical.targetNormalization ℓ' q).hom ≫
        (FoamCat.shiftCx q).map
          (diagramComplexIso K L T.pigments (T.spherical.diagram ℓ').diagram).inv) = _
    rw [framedMovieBC_rawMap]
    dsimp only [bcMap, φ, ψ, framedDiagramBC, q]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [CategoryTheory.Functor.map_comp]
    exact congrArg ((diagramComplexIso K L T.pigments (T.spherical.diagram ℓ).diagram).hom ≫ ·)
      (Category.assoc _ _ _).symm
  change reducedHomCohCongr (vacuum_eq K L T.pigments).symm
      (diagramBC_complex K L T.pigments (T.spherical.diagram ℓ').diagram).symm
      (homComplexCohEquiv K L T.pigments Empty Diagram.vacuum
        (T.spherical.diagram ℓ').diagram.complex
        (c ⊗ₜ[K] FoamCat.Reduced.mapFromShift Diagram.vacuum q φ x)) =
    FoamCat.Reduced.mapFromShift Diagram.vacuum q
      (((T.baseChange L).spherical.film m).rawMap (T.baseChange L).signedMovies.eventMap ≫
        ((T.baseChange L).spherical.targetNormalization ℓ' q).hom)
      (reducedHomCohCongr (vacuum_eq K L T.pigments).symm
        (diagramBC_complex K L T.pigments (T.spherical.diagram ℓ).diagram).symm
        (homComplexCohEquiv K L T.pigments Empty Diagram.vacuum
          (T.spherical.diagram ℓ).diagram.complex (c ⊗ₜ[K] x)))
  rw [hφ, homComplexCohEquiv_mapFromShift]
  exact reducedHomCohCongr_mapFromShift (vacuum_eq K L T.pigments).symm
    (diagramBC_complex K L T.pigments (T.spherical.diagram ℓ).diagram).symm
    (diagramBC_complex K L T.pigments (T.spherical.diagram ℓ').diagram).symm q ψ _

theorem vacuumComplexBaseChangeEquiv_vacuumClass (T : FunctorialGl2Theory.{u, v, w} K) (L : Type)
    [Field L] [Algebra K L] :
    T.vacuumComplexBaseChangeEquiv L ((1 : L) ⊗ₜ[K] T.vacuumClass) =
      (T.baseChange L).vacuumClass := by
  change reducedHomCohCongr (vacuum_eq K L T.pigments).symm (vacuum_eq K L T.pigments).symm
      (homComplexCohEquiv K L T.pigments Empty Diagram.vacuum Diagram.vacuum
        ((1 : L) ⊗ₜ[K] FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum))) =
    FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum)
  rw [homComplexCohEquiv_chainClass, CategoryTheory.Functor.map_id]
  have haux : ∀ {V₁ V₂ : Cx (FoamCat (T.pigments.baseChange K L) L Empty)} (h : V₁ = V₂),
      reducedHomCohCongr h h (FoamCat.Reduced.chainClass (𝟙 V₁)) =
        FoamCat.Reduced.chainClass (𝟙 V₂) := by
    rintro _ _ rfl
    rfl
  exact haux (vacuum_eq K L T.pigments).symm

theorem empty_reference_baseChange (T : FunctorialGl2Theory.{u, v, w} K) (L : Type)
    [Field L] [Algebra K L]
    (h : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    ((T.baseChange L).spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum := by
  change (diagramBC K L T.pigments (T.spherical.diagram FramedLink.empty).diagram).complex =
    Diagram.vacuum
  rw [diagramBC_complex, h, ← vacuum_eq]

theorem emptyLinkEquivVacuum_eq_congr_aux
    {R' k' : Type} [CommRing R'] [CommRing k'] [Algebra k' R'] [Invertible (2 : R')]
    {P' : Gl2.Pigments R'} {K₀ : Cx (FoamCat P' k' Empty)} (h₀ : K₀ = Diagram.vacuum) :
    (by rw [h₀] : (FoamCat.Reduced.homComplex Diagram.vacuum K₀).H ≃ₗ[k']
        (FoamCat.Reduced.homComplex Diagram.vacuum Diagram.vacuum).H) =
      reducedHomCohCongr rfl h₀ := by
  subst h₀
  rfl

theorem emptyLinkEquivVacuum_eq_congr (T : FunctorialGl2Theory.{u, v, w} K)
    (h : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    T.emptyLinkEquivVacuum h = reducedHomCohCongr rfl h :=
  emptyLinkEquivVacuum_eq_congr_aux h

theorem linkHomologyBaseChangeEquiv_emptyLinkEquivVacuum_aux
    {R : Type} [CommRing R] [Algebra K R] [Invertible (2 : R)] (P : Gl2.Pigments R)
    {K₀ : Cx (FoamCat P K Empty)} {K₁ : Cx (FoamCat (P.baseChange K L) L Empty)}
    (h₀ : K₀ = Diagram.vacuum)
    (hdiag : K₁ = (cxBC K L P Empty).obj K₀)
    (h₁ : K₁ = Diagram.vacuum)
    (z : L ⊗[K] (FoamCat.Reduced.homComplex Diagram.vacuum K₀).H) :
    reducedHomCohCongr rfl h₁
        (reducedHomCohCongr (vacuum_eq K L P).symm hdiag.symm
          (homComplexCohEquiv K L P Empty Diagram.vacuum K₀ z)) =
      reducedHomCohCongr (vacuum_eq K L P).symm (vacuum_eq K L P).symm
        (homComplexCohEquiv K L P Empty Diagram.vacuum Diagram.vacuum
          (LinearMap.baseChange L (reducedHomCohCongr rfl h₀).toLinearMap z)) := by
  subst h₀
  subst h₁
  have hlin :
      (reducedHomCohCongr (rfl : Diagram.vacuum (P := P) (k := K) = Diagram.vacuum)
        (rfl : Diagram.vacuum (P := P) (k := K) = Diagram.vacuum)).toLinearMap =
      LinearMap.id := rfl
  rw [hlin, LinearMap.baseChange_id, LinearMap.id_apply]
  rfl

theorem linkHomologyBaseChangeEquiv_emptyLinkEquivVacuum (T : FunctorialGl2Theory.{u, v, w} K)
    (L : Type) [Field L] [Algebra K L]
    (h : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (z : L ⊗[K] T.linkHomology FramedLink.empty) :
    (T.baseChange L).emptyLinkEquivVacuum (T.empty_reference_baseChange L h)
        (T.linkHomologyBaseChangeEquiv L FramedLink.empty z) =
      T.vacuumComplexBaseChangeEquiv L
        (LinearMap.baseChange L (T.emptyLinkEquivVacuum h).toLinearMap z) := by
  rw [emptyLinkEquivVacuum_eq_congr (T.baseChange L) (T.empty_reference_baseChange L h),
    emptyLinkEquivVacuum_eq_congr T h]
  exact linkHomologyBaseChangeEquiv_emptyLinkEquivVacuum_aux T.pigments h
    (diagramBC_complex K L T.pigments (T.spherical.diagram FramedLink.empty).diagram)
    (T.empty_reference_baseChange L h) z

end FunctorialGl2Theory

end ExoticS4
