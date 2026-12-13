module

public import ExoticS4.Lib.Gl2.Blanchet.PartialBindingOrientation

/-!
# External web of a partial foam composite

An included closed web is a union of graph components: every edge at one
of its vertices belongs to the selected web. Its complement therefore
retains an oriented bicolored web. The external boundary of partial foam
composition is the first complement together with the orientation reversal
of the second. Its actual interval bindings are the oriented continued
bindings (BHPW l.393–403, 458–487, 597–627; F l.1213–1219).

Webs with nonempty boundary point sets require subdivisions and a further
adapter. This module does not assert that comparison or the corner and
surface data of an output prefoam.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace BicoloredWeb

/-- Reverse edge orientations, retaining colors and cyclic orders
(BHPW l.597–627). -/
def reverse (W : BicoloredWeb) : BicoloredWeb where
  toClosedWeb := W.toClosedWeb.reverse
  redEdge := W.redEdge
  redCircle := W.redCircle
  red_ends := W.red_ends

namespace Embedding

variable {W V : BicoloredWeb} (ι : W.Embedding V)

/-- An edge at a selected vertex is selected, and a selected edge has
both ends at selected vertices. The complete trivalent incidence is
preserved (BHPW l.393–403, 458–487, 597–627). -/
theorem edge_mem_range_iff (v : V.Vertex) (k : Fin 3) :
    (V.ends (v, k)).1 ∈ Set.range ι.edge ↔ v ∈ Set.range ι.vertex := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨W.toClosedWeb.incident (e, (V.ends (v, k)).2),
      (ι.incident e (V.ends (v, k)).2).symm.trans
        ((congrArg (fun d => V.toClosedWeb.incident (d, (V.ends (v, k)).2)) he).trans
          (V.toClosedWeb.incident_ends v k))⟩
  · rintro ⟨w, rfl⟩
    exact ⟨(W.ends (w, k)).1, (congrArg Prod.fst (ι.map_ends w k)).symm⟩

/-- The full oriented incidence restricts to the complement of the
selected closed web (BHPW l.393–403, 458–487, 597–627). -/
def externalEnds : {v : V.Vertex // v ∉ Set.range ι.vertex} × Fin 3 ≃
    {e : V.Edge // e ∉ Set.range ι.edge} × Bool :=
  (Equiv.prodSubtypeFstEquivSubtypeProd (β := Fin 3)
    (p := fun v => v ∉ Set.range ι.vertex)).symm.trans
    ((Equiv.subtypeEquiv V.ends
      (p := fun x => x.1 ∉ Set.range ι.vertex) (q := fun x => x.1 ∉ Set.range ι.edge)
      (fun x => (not_congr (ι.edge_mem_range_iff x.1 x.2)).symm)).trans
        (Equiv.prodSubtypeFstEquivSubtypeProd (β := Bool)
          (p := fun e => e ∉ Set.range ι.edge)))

/-- The complementary web retains every unselected vertex, interval,
circle, orientation and cyclic order (BHPW l.393–403, 458–487, 597–627). -/
def complementWeb : BicoloredWeb where
  Vertex := {v : V.Vertex // v ∉ Set.range ι.vertex}
  Edge := {e : V.Edge // e ∉ Set.range ι.edge}
  Circle := {c : V.Circle // c ∉ Set.range ι.circle}
  ends := externalEnds ι
  orientation_one v := V.orientation_one v.val
  orientation_two v := V.orientation_two v.val
  redEdge e := V.redEdge e.val
  redCircle c := V.redCircle c.val
  red_ends v k := V.red_ends v.val k

end Embedding

end BicoloredWeb

namespace PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.Embedding U)

/-- The actual external boundary web of partial composition: retain the
first complement and reflect the second (BHPW l.458–487, 597–627). -/
def externalWeb : BicoloredWeb := ι.complementWeb.sum κ.complementWeb.reverse

/-- The external web has exactly the reflected endpoint orientations
used by interval continuation (BHPW Figure 1, l.478–487, 597–627). -/
theorem externalWeb_orientation (a : ExternalVertex ι κ) :
    ((externalWeb ι κ).ends (a, 0)).2 = externalOrientation F G ι κ a :=
  match a with
  | .inl v => (F.intervals.terminalAt_eq_orientation v.val).symm
  | .inr v => congrArg Bool.not (G.intervals.terminalAt_eq_orientation v.val).symm

/-- The actual oriented interval bindings of the external web. Every
external vertex occurs once, with no chosen pairing or orientation
supplied by the caller (BHPW Figure 1, l.478–487, 597–627;
F l.1213–1219). -/
def externalIntervals : BindingIntervals (externalWeb ι κ) where
  Interval := OpenContinuedBinding F G ι κ
  endpoint := intervalEndpoints F G ι κ
  orientation c b := (externalWeb_orientation F G ι κ _).trans
    (orientation_intervalEndpoints F G ι κ c b)

end PartialComposition

end ExoticS4.Gl2.Blanchet
