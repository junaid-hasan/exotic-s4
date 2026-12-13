module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryTrivalentFlags

/-!
# The actual common complementary web

Construct its common trivalent vertices, all three cyclically ordered
flags, and both global regular-port conditions from the complete actual
coarsened interval selections. No common vertex or flag matching is
assumed (BHPW Figure 1, l.478–487, (2.19)–(2.20), l.616–627, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible) (H : WebPrefoam D.outputWeb)

/-- Common complementary vertices are precisely the original exterior
vertices outside the first common web (BHPW l.478–487, 616–627). -/
abbrev ComplementaryVertex := {v : V.Vertex // v ∉ Set.range D.vertexRight}

/-- Their actual occurrences on the reflected exterior
(BHPW l.478–487, 621–627). -/
def complementaryVertexLeft : D.ComplementaryVertex ↪ V.reverse.Vertex :=
  Function.Embedding.subtype _

/-- Their actual occurrences on the closing output boundary
(BHPW l.478–487, 616–627). -/
def complementaryVertexRight : D.ComplementaryVertex ↪ D.outputWeb.Vertex where
  toFun := Sum.inr
  inj' := Sum.inr_injective

/-- The complementary interval end at one actual external oriented
exterior end (BHPW Figure 1, l.478–487, 616–627). -/
def complementaryFlagAtEnd (e : V.Edge × Bool)
    (hv : V.toClosedWeb.incident e ∉ Set.range D.vertexRight) :
    Σ red, D.ComplementaryInterval red × Bool :=
  ⟨V.redEdge e.1, D.complementaryFlagInterval _ ⟨e.1, rfl⟩ e.2 hv, !e.2⟩

/-- All three common flags at each complementary vertex, indexed by
its actual original cyclic slot (BHPW Figure 1, l.478–487, 616–627). -/
def complementaryFlags (x : D.ComplementaryVertex × Fin 3) :
    Σ red, D.ComplementaryInterval red × Bool :=
  D.complementaryFlagAtEnd (V.ends (x.1.val, x.2))
    (by simpa only [V.toClosedWeb.incident_ends] using x.1.property)

/-- Actual reflected exterior incidence of an arbitrary complementary
interval end (BHPW l.478–487, 621–627). -/
def complementaryExteriorEndpoint (p : Σ red, D.ComplementaryInterval red × Bool) :=
  endpoint G.reverse p.1 (D.complementaryExteriorCircle p.1)
    (D.complementaryExteriorCoarsenedMarks p.1) (D.complementaryExteriorSelection p.1 p.2.1)
    p.2.2

/-- The constructed flags have their complete original reflected
incidence, independently of a closing filling (BHPW l.478–487, 621–627). -/
theorem complementaryFlags_original (x : D.ComplementaryVertex × Fin 3) :
    D.complementaryExteriorEndpoint (D.complementaryFlags x) =
      some (V.reverse.ends (D.complementaryVertexLeft x.1, x.2)) :=
  D.complementaryExteriorSelection_flag _ _ _ _

/-- Every common flag has its exact original reflected exterior
incidence (BHPW Figure 1, l.478–487, 621–627). -/
theorem complementaryFlags_left (v : D.ComplementaryVertex) (k : Fin 3) :
    (D.complementaryMarkedSewing h H (D.complementaryFlags (v, k)).1).endpointLeft
      (D.complementaryFlags (v, k)).2.1 (D.complementaryFlags (v, k)).2.2 =
      some (V.reverse.ends (D.complementaryVertexLeft v, k)) :=
  D.complementaryExteriorSelection_flag _ _ _ _

/-- The closing incidence has the same actual cyclic slot and the
opposite induced endpoint direction (BHPW l.478–487, 616–627). -/
theorem complementaryFlags_right (v : D.ComplementaryVertex) (k : Fin 3) :
    (D.complementaryMarkedSewing h H (D.complementaryFlags (v, k)).1).endpointRight
      (D.complementaryFlags (v, k)).2.1 (D.complementaryFlags (v, k)).2.2 =
      some (D.outputWeb.ends (D.complementaryVertexRight v, k)) := by
  change endpoint H _ _ _ _ (!(!(V.ends (v.val, k)).2)) = _
  rw [Bool.not_not]
  exact (D.complementaryClosingSelection_flag h H _ _ _ _).trans
    (congrArg (fun x => some (D.outputWeb.ends x))
      (D.externalFlagEquiv.symm_apply_apply (.inr v, k)))

/-- A common flag determines its original vertex and cyclic slot
(BHPW Figure 1, l.478–487, 616–627). -/
theorem complementaryFlags_injective : Function.Injective D.complementaryFlags := by
  intro x y he
  have hf := V.reverse.ends.injective (Option.some.inj
    ((D.complementaryFlags_original x).symm.trans
      ((congrArg D.complementaryExteriorEndpoint he).trans (D.complementaryFlags_original y))))
  exact Prod.ext ((D.complementaryVertexLeft).injective (congrArg Prod.fst hf))
    (congrArg (fun z : V.reverse.Vertex × Fin 3 => z.2) hf)

/-- Every original trivalent complementary interval end occurs among
exactly the constructed common flags (BHPW l.478–487, 616–627). -/
theorem complementaryFlags_range (red : Bool) (a : D.ComplementaryInterval red) (b : Bool)
    (e : {e : V.Edge // V.redEdge e = red})
    (hx : endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight
      (D.complementaryEndPiece red a b) b = some (e.val, b)) :
    (⟨red, a, !b⟩ : Σ red, D.ComplementaryInterval red × Bool) ∈
      Set.range D.complementaryFlags := by
  have hv := D.complementaryEnd_external red a b (e.val, b) hx
  obtain ⟨k, hk⟩ := (V.toClosedWeb.incident_eq_iff (e.val, b)
    (V.toClosedWeb.incident (e.val, b))).mp rfl
  refine ⟨(⟨V.toClosedWeb.incident (e.val, b), hv⟩, k), ?_⟩
  simp only [complementaryFlags, hk]
  rcases e with ⟨e, rfl⟩
  exact congrArg (fun c : D.ComplementaryInterval (V.redEdge e) =>
    (⟨V.redEdge e, c, !b⟩ : Σ red, D.ComplementaryInterval red × Bool))
      (D.complementaryFlagInterval_unique (V.redEdge e) a b ⟨e, rfl⟩ hv hx).symm

/-- Any complementary end meeting an original trivalent vertex is
one of the constructed common flags (BHPW l.478–487, 616–627). -/
theorem complementaryFlags_mem_of_endpoint
    (p : Σ red, D.ComplementaryInterval red × Bool)
    (hp : endpoint G p.1 (D.sewing p.1).circleRight (D.sewing p.1).marksRight
      (D.complementaryEndPiece p.1 p.2.1 (!p.2.2)) (!p.2.2) ≠ none) :
    p ∈ Set.range D.complementaryFlags := by
  rcases p with ⟨red, a, b⟩
  cases he : endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight
    (D.complementaryEndPiece red a (!b)) (!b) with
  | none => exact False.elim (hp he)
  | some e =>
    have hc := endpoint_color G red (D.sewing red).circleRight (D.sewing red).marksRight he
    simpa only [Bool.not_not] using
      D.complementaryFlags_range red a (!b) ⟨e.1, hc.1⟩
        (he.trans (congrArg some (Prod.ext rfl hc.2)))

/-- Every flag outside the common trivalent family is an original
regular port (BHPW l.478–487, 616–627). -/
theorem complementaryOriginal_port (p : Σ red, D.ComplementaryInterval red × Bool)
    (hp : p ∉ Set.range D.complementaryFlags) :
    endpoint G p.1 (D.sewing p.1).circleRight (D.sewing p.1).marksRight
      (D.complementaryEndPiece p.1 p.2.1 (!p.2.2)) (!p.2.2) = none :=
  Classical.byContradiction (fun hn => hp (D.complementaryFlags_mem_of_endpoint p hn))

/-- The actual coarsened reflected boundary has no unrecorded
trivalent endpoint (BHPW Figure 1, l.478–487, 621–627). -/
theorem complementaryPorts_left (p : Σ red, D.ComplementaryInterval red × Bool)
    (hp : p ∉ Set.range D.complementaryFlags) :
    (D.complementaryMarkedSewing h H p.1).endpointLeft p.2.1 p.2.2 = none := by
  change D.complementaryExteriorEndpoint p = none
  simp only [complementaryExteriorEndpoint, D.complementaryExteriorSelection_endpoint,
    D.complementaryOriginal_port p hp, Option.map_none]

/-- The closing boundary has exactly the same remaining regular
ports (BHPW Figure 1, l.478–487, 616–627). -/
theorem complementaryPorts_right (p : Σ red, D.ComplementaryInterval red × Bool)
    (hp : p ∉ Set.range D.complementaryFlags) :
    (D.complementaryMarkedSewing h H p.1).endpointRight p.2.1 p.2.2 = none :=
  (D.complementaryClosingSelection_port_iff h H p.1 p.2.1 (!p.2.2)).mpr
    (D.complementaryOriginal_port p hp)

/-- The complete actual complementary common web. Both colors share
all three flags of each trivalent vertex; every other end is a regular
port on both actual boundaries (BHPW l.478–487, 616–627, 774). -/
def complementaryMarkedWebSewing : MarkedWebSewing G.reverse H where
  sewing := D.complementaryMarkedSewing h H
  Vertex := D.ComplementaryVertex
  vertexLeft := D.complementaryVertexLeft
  vertexRight := D.complementaryVertexRight
  ends := ⟨D.complementaryFlags, D.complementaryFlags_injective⟩
  ends_left := D.complementaryFlags_left h H
  ends_right := D.complementaryFlags_right h H
  ports_left := D.complementaryPorts_left h H
  ports_right := D.complementaryPorts_right h H

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
