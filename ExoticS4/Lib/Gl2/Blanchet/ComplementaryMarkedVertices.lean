module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryMarkedWeb
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryWeb

/-!
# Recovering the original trivalent vertices

After complementary marked sewing the external vertices are precisely
those of the original input web, with every cyclic slot and induced
endpoint direction retained. Recovery of entire regular intervals and
circles remains a separate comparison (BHPW Figure 1, l.478–487,
l.616–627, 728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible) (H : WebPrefoam D.outputWeb)

/-- Complementary sewing retains exactly the original input vertices
(BHPW Figure 1, l.478–487, 616–627, 774). -/
def complementaryOutputVertexEquiv :
    (D.complementaryMarkedWebSewing h H).outputWeb.Vertex ≃ W.Vertex :=
  (Equiv.sumCongr (ComplementaryWeb.doubleComplement D.vertexRight)
    (ComplementaryWeb.complementInr _ _)).trans (ComplementaryWeb.partition D.vertexLeft)

/-- Recovered first-side exterior vertices use their original
common-vertex label (BHPW l.478–487, 616–627). -/
theorem complementaryOutputVertexEquiv_left (v) :
    D.complementaryOutputVertexEquiv h H (.inl v) =
      D.vertexLeft (ComplementaryWeb.doubleComplement D.vertexRight v) := rfl

/-- Every retained unsewn first-input vertex is recovered exactly
(BHPW l.478–487, 616–627). -/
theorem complementaryOutputVertexEquiv_right (v)
    (hv : (Sum.inl v : D.outputWeb.Vertex) ∉ Set.range D.complementaryVertexRight) :
    D.complementaryOutputVertexEquiv h H (.inr ⟨.inl v, hv⟩) = v.val := rfl

/-- The recovered original vertices retain every original cyclic
slot's induced endpoint direction (BHPW Figure 1, l.478–487, 616–627). -/
theorem complementaryOutputVertex_direction
    (v : (D.complementaryMarkedWebSewing h H).outputWeb.Vertex) (k : Fin 3) :
    ((D.complementaryMarkedWebSewing h H).outputWeb.ends (v, k)).2 =
      (W.ends (D.complementaryOutputVertexEquiv h H v, k)).2 := by
  rcases v with v | ⟨v | v, hv⟩
  · change (!(V.ends (v.val, k)).2) =
      (W.ends (D.vertexLeft (ComplementaryWeb.doubleComplement D.vertexRight v), k)).2
    exact (congrArg (fun w => !(V.ends (w, k)).2)
      (ComplementaryWeb.doubleComplement_apply D.vertexRight v)).symm.trans
        (D.ends_orientation (ComplementaryWeb.doubleComplement D.vertexRight v) k).symm
  · change (D.outputWeb.ends (.inl v, k)).2 = (W.ends (v.val, k)).2
    exact D.regularEnds_left_direction v k
  · exact (hv ⟨v, rfl⟩).elim

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
