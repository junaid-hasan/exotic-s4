module

public import ExoticS4.Lib.Gl2.Blanchet.ResidualRightOpenWebSewing
public import ExoticS4.Lib.Gl2.Blanchet.BindingComponentAssociativity

/-!
# Original binding quotients for actual open composites

The circular and interval bindings of an actual marked open-web composite
are precisely the original binding components identified at common
trivalent vertices. Regular ports impose no binding identification.
The second induced sewing has its original middle-input attachment in
this quotient (BHPW Figure 1, l.478–487, 597–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- The original first-input binding incident to a common vertex,
among all circular and interval bindings (BHPW l.478–487, 597–620). -/
def selectedBindingLeft (v : D.Vertex) : F.AllBinding :=
  .inr (F.intervals.intervalAt (D.vertexLeft v))

/-- The original second-input binding incident to a common vertex
(BHPW l.478–487, 597–620). -/
def selectedBindingRight (v : D.Vertex) : G.AllBinding :=
  .inr (G.intervals.intervalAt (D.vertexRight v))

/-- The actual output binding curves, including newly closed circles,
are the quotient of the original binding curves at precisely the common
vertices (BHPW l.478–487, 597–620). -/
def allBindingQuotient (h : D.Compatible) :
    (D.webPrefoam h).AllBinding ≃
      FacetGraph.Component D.selectedBindingLeft D.selectedBindingRight :=
  D.bindingPartition.trans
    (FacetGraph.separateIsolated
      (fun v => F.intervals.intervalAt (D.vertexLeft v))
      (fun v => G.intervals.intervalAt (D.vertexRight v))).symm

/-- Each actual external vertex retains its original binding class
in the full quotient, independently of regular boundary points
(BHPW l.478–487, 597–620). -/
theorem allBindingQuotient_vertex (h : D.Compatible) (v : D.ExternalVertex) :
    D.allBindingQuotient h (.inr ((D.webPrefoam h).intervals.intervalAt v)) =
      Sum.elim
        (fun v => FacetGraph.component D.selectedBindingLeft D.selectedBindingRight
          (.inl (.inr (F.intervals.intervalAt v.val))))
        (fun v => FacetGraph.component D.selectedBindingLeft D.selectedBindingRight
          (.inr (.inr (G.intervals.intervalAt v.val)))) v := by
  cases v <;> rfl

end ExoticS4.Gl2.Blanchet.MarkedWebSewing

namespace ExoticS4.Gl2.Blanchet.ResidualRightOpenWebSewing

variable {W V U : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {H : WebPrefoam U}
  {D : MarkedWebSewing F G} (E : ResidualRightOpenWebSewing D H)

/-- The additional common vertex lies on its original middle-input
binding, with no intermediate binding attachment assumed
(BHPW l.478–487, 597–620). -/
theorem induced_selectedBinding (h : D.Compatible) (v : E.Vertex) :
    D.allBindingQuotient h ((E.induced h).selectedBindingLeft v) =
      FacetGraph.component D.selectedBindingLeft D.selectedBindingRight
        (.inr (.inr (G.intervals.intervalAt (E.vertexLeft v)))) :=
  D.allBindingQuotient_vertex h (E.outputVertex v)

/-- The actual iterated open composite's binding curves normalize to
the successive quotient of the original three sets of bindings
(BHPW l.478–487, 597–620). -/
def leftBindingNormalization (h : D.Compatible) (hE : E.Compatible) :
    (E.iteratedPrefoam h hE).AllBinding ≃
      FacetGraph.LeftAssociated D.selectedBindingLeft D.selectedBindingRight
        (fun v => Sum.inr (G.intervals.intervalAt (E.vertexLeft v)))
        (fun v => (Sum.inr (H.intervals.intervalAt (E.vertexRight v)) : H.AllBinding)) :=
  ((E.induced h).allBindingQuotient (E.induced_compatible h hE)).trans
    (FacetGraph.congr (D.allBindingQuotient h) (Equiv.refl _)
      (E.induced_selectedBinding h) (fun _ => rfl))

/-- Reassociate the actual iterated composite's full binding quotient
to the other successive quotient on original bindings. This concerns
all actual bindings, including closed components (BHPW l.478–487, 597–620). -/
def reassociateBindingQuotient (h : D.Compatible) (hE : E.Compatible) :
    (E.iteratedPrefoam h hE).AllBinding ≃
      FacetGraph.RightAssociated D.selectedBindingLeft D.selectedBindingRight
        (fun v => Sum.inr (G.intervals.intervalAt (E.vertexLeft v)))
        (fun v => (Sum.inr (H.intervals.intervalAt (E.vertexRight v)) : H.AllBinding)) :=
  (E.leftBindingNormalization h hE).trans (FacetGraph.assoc _ _ _ _)

end ExoticS4.Gl2.Blanchet.ResidualRightOpenWebSewing
