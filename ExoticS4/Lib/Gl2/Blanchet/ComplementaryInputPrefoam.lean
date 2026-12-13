module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryOutputWeb
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryGlobalBoundaryFacets
public import ExoticS4.Lib.Gl2.Blanchet.WebPrefoamTransport

/-!
# The actual complementary prefoam on the original input web

Transport the entire second complementary prefoam through the proved
oriented input-web isomorphism. Bindings, ordered facet attachments,
genera and dots are retained. The original ordered blue corners provide
an actual compatible closing test (BHPW l.478–487, 616–627, 728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb)
  (hH : (D.webPrefoam h).BlueCornersCompatible H)

/-- The complete actual complementary prefoam, now on the entire
original input web (BHPW l.478–487, 616–627, 728–774). -/
def complementaryPrefoam : WebPrefoam W :=
  WebPrefoam.Transport.prefoam (D.complementarySewnPrefoam h H hH)
    (D.complementaryOutputWebIso h H) (D.complementaryOutputWebIso_redEdge h H)
    (D.complementaryOutputWebIso_redCircle h H)

/-- Transport retains the full actual sewn prefoam, including ordered
bindings, every original genus and every blue dot
(BHPW l.478–487, 616–627, 728–774). -/
def complementaryPrefoamIso :
    (D.complementarySewnPrefoam h H hH).Iso (D.complementaryPrefoam h H hH) :=
  WebPrefoam.Transport.iso (D.complementarySewnPrefoam h H hH)
    (D.complementaryOutputWebIso h H) (D.complementaryOutputWebIso_redEdge h H)
    (D.complementaryOutputWebIso_redCircle h H)

/-- The recovered edge and vertex maps retain the original ordering
of the two blue sides at every original input vertex
(BHPW Figure 1, l.478–487, 616–627, 774). -/
theorem complementaryInput_blueEdgeAt
    (v : (D.complementaryMarkedWebSewing h H).outputWeb.Vertex) (s : Fin 2) :
    D.complementaryInputEdgeEquiv h H
        (F.blueEdgeAt (D.complementaryOutputVertexEquiv h H v) s).val =
      ((D.complementarySewnPrefoam h H hH).blueEdgeAt v s).val := by
  unfold complementarySewnPrefoam
  rcases v with v | ⟨v | v, hv⟩
  · obtain ⟨k, _hc, hF, hG⟩ := h (ComplementaryWeb.doubleComplement D.vertexRight v) s
    rw [show D.vertexRight (ComplementaryWeb.doubleComplement D.vertexRight v) = v.val from
      ComplementaryWeb.doubleComplement_apply D.vertexRight v] at hG
    have hA := (D.complementaryMarkedWebSewing h H).blueEdgeAt_left_flag
      (D.complementaryMarkedWebSewing_compatible h H hH) v s k
      ((congrArg V.redEdge hG.symm).trans (G.blueEdgeAt v.val s).property)
      ((congrArg Subtype.val (G.reverse_blueEdgeAt v.val s)).trans hG)
    have he := D.complementaryInputEdge_at h H (.inl v) k
    rw [D.complementaryOutputVertexEquiv_left] at he ⊢
    exact (congrArg (D.complementaryInputEdgeEquiv h H) hF).trans (he.trans hA.symm)
  · obtain ⟨k, hk⟩ := (W.toClosedWeb.incident_eq_iff
      ((F.blueEdgeAt v.val s).val, !F.intervals.terminalAt v.val) v.val).mp
        (F.blueEdgeAt_incident v.val s)
    have hF : (F.blueEdgeAt v.val s).val = (W.ends (v.val, k)).1 :=
      (congrArg Prod.fst hk).symm
    have hcF := (congrArg W.redEdge hF.symm).trans (F.blueEdgeAt v.val s).property
    have hOut := D.blueEdgeAt_left_flag h v s k hcF hF
    have hHOut := (congrArg Subtype.val (hH (.inl v) s)).symm.trans hOut
    have hcH := (congrArg D.outputWeb.redEdge hHOut.symm).trans
      (H.blueEdgeAt (.inl v) s).property
    have hA := (D.complementaryMarkedWebSewing h H).blueEdgeAt_right_flag
      (D.complementaryMarkedWebSewing_compatible h H hH) ⟨.inl v, hv⟩ s k hcH hHOut
    have he := D.complementaryInputEdge_at h H (.inr ⟨.inl v, hv⟩) k
    rw [D.complementaryOutputVertexEquiv_right h H v hv] at he ⊢
    rw [hF, he, hA]
  · exact (hv ⟨v, rfl⟩).elim

/-- The transported complementary prefoam is an actual compatible
closing test for the original input, with no blue-side matching
hypothesis supplied (BHPW l.478–487, 728–774). -/
theorem complementaryPrefoam_blueCornersCompatible :
    F.BlueCornersCompatible (D.complementaryPrefoam h H hH) := by
  intro v s
  obtain ⟨v, rfl⟩ := (D.complementaryOutputWebIso h H).vertex.surjective v
  refine Eq.trans ?_ ((D.complementaryPrefoamIso h H hH).toIncidenceIso.blueEdgeAt v s)
  apply Subtype.ext
  change (F.blueEdgeAt ((D.complementaryOutputWebIso h H).vertex v) s).val =
    (D.complementaryOutputWebIso h H).edge
      ((D.complementarySewnPrefoam h H hH).blueEdgeAt v s).val
  rw [D.complementaryOutputWebIso_vertex]
  rw [complementaryOutputWebIso, TauCeti.ClosedWeb.Iso.symm_edge]
  exact (Equiv.eq_symm_apply (D.complementaryInputEdgeEquiv h H)).mpr
    (D.complementaryInput_blueEdgeAt h H hH v s)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
