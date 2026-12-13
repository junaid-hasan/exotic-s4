module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryOutputFlags

/-!
# Recovery of the entire original complementary input web

Recover all original trivalent vertices, maximal regular edges and
vertex-free circles, preserving both oriented ends and every cyclic
slot. The result is an actual oriented-web isomorphism, rather than
only an identification of cut-boundary circles
(BHPW l.430–432, 478–487, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb)

/-- The complete uncolored regular-edge bijection, retaining its
original color on every edge (BHPW l.478–487, 616–627, 774). -/
def complementaryInputEdgeEquiv : W.Edge ≃ (D.complementaryMarkedWebSewing h H).outputWeb.Edge :=
  (Equiv.sigmaFiberEquiv W.redEdge).symm.trans
    ((Equiv.sigmaCongrRight (D.complementaryOutputEdgeEquiv h H)).trans
      (Equiv.sigmaFiberEquiv (D.complementaryMarkedWebSewing h H).outputWeb.redEdge))

/-- The edge bijection uses the actual original initial flag piece
(BHPW l.478–487, 616–627, 774). -/
@[simp] theorem complementaryInputEdgeEquiv_apply (e : W.Edge) :
    D.complementaryInputEdgeEquiv h H e =
      ⟨W.redEdge e, D.complementaryInitialEquiv h H (W.redEdge e)
        (originalInitialEquiv F (W.redEdge e) (D.sewing (W.redEdge e)).circleLeft
          (D.sewing (W.redEdge e)).marksLeft ⟨e, rfl⟩)⟩ := rfl

/-- All original vertex-free circles, in both colors, are recovered
(BHPW l.430–432, 616–627, 774). -/
def complementaryInputCircleEquiv :
    W.Circle ≃ (D.complementaryMarkedWebSewing h H).outputWeb.Circle :=
  (Equiv.sigmaFiberEquiv W.redCircle).symm.trans
    ((Equiv.sigmaCongrRight (D.complementaryOutputCircleEquiv h H)).trans
      (Equiv.sigmaFiberEquiv (D.complementaryMarkedWebSewing h H).outputWeb.redCircle))

/-- Both ends and every original cyclic slot are preserved by the
complete edge and vertex bijections (BHPW l.478–487, 616–627, 774). -/
theorem complementaryOutputEnds (x : W.Vertex × Fin 3) :
    (D.complementaryMarkedWebSewing h H).outputWeb.ends
        ((D.complementaryOutputVertexEquiv h H).symm x.1, x.2) =
      (D.complementaryInputEdgeEquiv h H (W.ends x).1, (W.ends x).2) := by
  obtain ⟨f, hf, hv⟩ := D.complementaryFlag_exists h H (W.redEdge (W.ends x).1)
    ⟨(W.ends x).1, rfl⟩ (W.ends x).2
  simp only [Prod.eta, Equiv.symm_apply_apply] at hv
  have hz := (Equiv.eq_symm_apply
    ((D.complementaryOutputVertexEquiv h H).prodCongr (Equiv.refl (Fin 3)))).mpr hv
  have he := (D.complementaryMarkedWebSewing h H).output_ends_external
    (W.redEdge (W.ends x).1) (W.ends x).2 f
  rw [hz, D.complementaryFlag_regularEnd h H (W.redEdge (W.ends x).1)
    ⟨(W.ends x).1, rfl⟩ (W.ends x).2 f hf] at he
  exact he

/-- The actual second complementary output is the original oriented
input web, with all cyclic slots and all regular circles retained
(BHPW l.430–432, 478–487, 616–627, 774). -/
def complementaryInputWebIso :
    W.toClosedWeb.Iso (D.complementaryMarkedWebSewing h H).outputWeb.toClosedWeb where
  vertex := (D.complementaryOutputVertexEquiv h H).symm
  edge := D.complementaryInputEdgeEquiv h H
  circle := D.complementaryInputCircleEquiv h H
  map_ends := D.complementaryOutputEnds h H

/-- The input-to-output isomorphism retains every original edge color
(BHPW l.478–487, 616–627, 774). -/
@[simp] theorem complementaryInputWebIso_redEdge (e : W.Edge) :
    (D.complementaryMarkedWebSewing h H).outputWeb.redEdge
        ((D.complementaryInputWebIso h H).edge e) = W.redEdge e := rfl

/-- The input-to-output isomorphism retains every original circle color
(BHPW l.430–432, 616–627, 774). -/
@[simp] theorem complementaryInputWebIso_redCircle (c : W.Circle) :
    (D.complementaryMarkedWebSewing h H).outputWeb.redCircle
        ((D.complementaryInputWebIso h H).circle c) = W.redCircle c := rfl

/-- The recovered complementary output web is the entire original
input, as an oriented web with cyclic slots
(BHPW l.430–432, 478–487, 616–627, 774). -/
def complementaryOutputWebIso :
    (D.complementaryMarkedWebSewing h H).outputWeb.toClosedWeb.Iso W.toClosedWeb :=
  (D.complementaryInputWebIso h H).symm

/-- The input edge bijection retains the actual edge at every
recovered vertex and every cyclic slot (BHPW l.478–487, 616–627, 774). -/
theorem complementaryInputEdge_at
    (v : (D.complementaryMarkedWebSewing h H).outputWeb.Vertex) (k : Fin 3) :
    D.complementaryInputEdgeEquiv h H (W.ends (D.complementaryOutputVertexEquiv h H v, k)).1 =
      ((D.complementaryMarkedWebSewing h H).outputWeb.ends (v, k)).1 := by
  have he := D.complementaryOutputEnds h H (D.complementaryOutputVertexEquiv h H v, k)
  simpa only [Equiv.symm_apply_apply] using (congrArg Prod.fst he).symm

/-- The recovered output-to-input web isomorphism retains every edge
color (BHPW l.478–487, 616–627, 774). -/
@[simp] theorem complementaryOutputWebIso_redEdge
    (e : (D.complementaryMarkedWebSewing h H).outputWeb.Edge) :
    W.redEdge ((D.complementaryOutputWebIso h H).edge e) =
      (D.complementaryMarkedWebSewing h H).outputWeb.redEdge e := by
  simpa only [complementaryOutputWebIso, TauCeti.ClosedWeb.Iso.symm_edge] using
    (D.complementaryInputWebIso_redEdge h H
      ((D.complementaryInputWebIso h H).edge.symm e)).symm.trans
    (congrArg (D.complementaryMarkedWebSewing h H).outputWeb.redEdge
      ((D.complementaryInputWebIso h H).edge.apply_symm_apply e))

/-- The recovered output-to-input web isomorphism retains every circle
color (BHPW l.430–432, 616–627, 774). -/
@[simp] theorem complementaryOutputWebIso_redCircle
    (c : (D.complementaryMarkedWebSewing h H).outputWeb.Circle) :
    W.redCircle ((D.complementaryOutputWebIso h H).circle c) =
      (D.complementaryMarkedWebSewing h H).outputWeb.redCircle c := by
  simpa only [complementaryOutputWebIso, TauCeti.ClosedWeb.Iso.symm_circle] using
    (D.complementaryInputWebIso_redCircle h H
    ((D.complementaryInputWebIso h H).circle.symm c)).symm.trans
      (congrArg (D.complementaryMarkedWebSewing h H).outputWeb.redCircle
        ((D.complementaryInputWebIso h H).circle.apply_symm_apply c))

/-- The output web isomorphism uses the constructed original vertex
bijection (BHPW l.478–487, 616–627, 774). -/
@[simp] theorem complementaryOutputWebIso_vertex
    (v : (D.complementaryMarkedWebSewing h H).outputWeb.Vertex) :
    (D.complementaryOutputWebIso h H).vertex v = D.complementaryOutputVertexEquiv h H v := by
  simp only [complementaryOutputWebIso, TauCeti.ClosedWeb.Iso.symm_vertex,
    complementaryInputWebIso, Equiv.symm_symm]

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
